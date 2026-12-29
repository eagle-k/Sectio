// A small benchmark runner for every Fable target, in the style of Scriptorium.Quill.
// It lives here until Scriptorium has one, and must not depend on Sectio.
namespace Scriptorium.Hourglass

// Passing () to the emit functions of Fable.Core is reported in projects with nullness checks.
#nowarn 3261

open Scriptorium

type BenchCase = {
    Name: string
    IsBaseline: bool
    /// Runs the body this many times, at least once, and returns the last result.
    Run: int -> obj
}

type BenchList = {
    Name: string
    Benches: BenchCase list
}

/// What differs between the targets.
module internal Host =
#if FABLE_COMPILER_PYTHON
    let platform = "Python"

    let now () : float =
        Fable.Core.PyInterop.emitPyExpr () "__import__('time').perf_counter() * 1000.0"

    let collectGarbage () : unit =
        Fable.Core.PyInterop.emitPyStatement () "__import__('gc').collect()"

    let allocatedBytes () : float option = None
    let initTerminal () : unit = ()
#else
#if FABLE_COMPILER_BEAM
    let platform = "BEAM"

    let now () : float =
        Fable.Core.BeamInterop.emitErlExpr () "(erlang:monotonic_time(nanosecond) / 1000000)"

    let collectGarbage () : unit =
        Fable.Core.BeamInterop.emitErlStatement () "erlang:garbage_collect()"

    let allocatedBytes () : float option = None
    // Under `erl -noshell`, standard_io defaults to latin1.
    let initTerminal () : unit =
        Fable.Core.BeamInterop.emitErlStatement () "io:setopts(standard_io, [{encoding, unicode}])"
#else
#if FABLE_COMPILER
    let platform =
        if Fable.Core.Compiler.isTypeScript then
            "TypeScript"
        else
            "JavaScript"

    let now () : float =
        Fable.Core.JsInterop.emitJsExpr () "performance.now()"
    // Node only offers this under --expose-gc.
    let collectGarbage () : unit =
        Fable.Core.JsInterop.emitJsStatement () "globalThis.gc?.()"

    let allocatedBytes () : float option = None
    let initTerminal () : unit = ()
#else
    let platform = ".NET"

    let now () : float =
        float (System.Diagnostics.Stopwatch.GetTimestamp()) * 1000.0
        / float System.Diagnostics.Stopwatch.Frequency

    let collectGarbage () : unit =
        System.GC.Collect()
        System.GC.WaitForPendingFinalizers()
        System.GC.Collect()

    /// The total allocated by this thread so far. The other targets have no such counter.
    let allocatedBytes () : float option =
        Some(float (System.GC.GetAllocatedBytesForCurrentThread()))

    let initTerminal () : unit = ()
#endif
#endif
#endif

type internal Measurement = {
    /// The median time of one run, in milliseconds.
    Time: float
    /// The median distance of the samples from Time, as a fraction of Time.
    Spread: float
    /// Allocated by one run, where the target can tell.
    Bytes: float option
}

module internal Measurement =
    let private warmupMs = 1000.0
    let private sampleMs = 50.0
    let private maxSamples = 20
    let private minSamples = 10
    /// Slow benches get fewer samples, but never fewer than minSamples.
    let private budgetMs = 5000.0

    let private median (xs: float list) : float =
        let sorted = xs |> List.sort |> List.toArray
        let middle = sorted.Length / 2

        if sorted.Length % 2 = 1 then
            sorted[middle]
        else
            (sorted[middle - 1] + sorted[middle]) / 2.0

    let private timed (bench: BenchCase) (runs: int) : float =
        let start = Host.now ()
        bench.Run runs |> ignore
        Host.now () - start

    /// Runs the bench until just-in-time compilers have settled.
    /// Returns how many runs fill a sample, so that short ones are not lost in the resolution of the clock.
    let private warmUp (bench: BenchCase) : int =
        let start = Host.now ()

        let rec loop runs =
            let elapsed = timed bench runs
            let isLongEnough = elapsed >= sampleMs

            if isLongEnough && Host.now () - start >= warmupMs then
                max 1 (int (ceil (float runs * sampleMs / elapsed)))
            else
                loop (if isLongEnough then runs else runs * 2)

        loop 1

    let private allocated (bench: BenchCase) (runs: int) : float option =
        let before = Host.allocatedBytes ()
        bench.Run runs |> ignore

        Option.map2 (fun before after -> (after - before) / float runs) before (Host.allocatedBytes ())

    let summarize (samples: float list) (bytes: float option) : Measurement =
        let time = median samples

        {
            Time = time
            Spread = median (samples |> List.map (fun x -> abs (x - time))) / time
            Bytes = bytes
        }

    /// One sample of each bench, as the time of one run.
    let private takeRound (warm: (BenchCase * int) list) : float list =
        warm
        |> List.map (fun (bench, runs) ->
            Host.collectGarbage ()
            timed bench runs / float runs)

    /// Takes the samples in turns, so that a slowdown of the machine affects all benches alike.
    let measure (benches: BenchCase list) : Measurement list =
        let warm = benches |> List.map (fun bench -> bench, warmUp bench)
        let firstRound = takeRound warm

        let slowest =
            List.max (List.map2 (fun time (_, runs) -> time * float runs) firstRound warm)

        let count = int (budgetMs / slowest) |> max minSamples |> min maxSamples

        let rounds = firstRound :: [ for _ in 2..count -> takeRound warm ]

        warm
        |> List.mapi (fun i (bench, runs) ->
            summarize (rounds |> List.map (fun round -> round[i])) (allocated bench runs))

module internal Report =
    /// About three significant digits.
    let private digits (x: float) : string =
        if x >= 99.95 then sprintf "%.0f" x
        elif x >= 9.995 then sprintf "%.1f" x
        else sprintf "%.2f" x

    let formatTime (ms: float) : string =
        if ms >= 1000.0 then digits (ms / 1000.0) + " s"
        elif ms >= 1.0 then digits ms + " ms"
        elif ms >= 0.001 then digits (ms * 1000.0) + " µs"
        else digits (ms * 1000000.0) + " ns"

    let formatBytes (bytes: float) : string =
        if bytes >= 1048576.0 then
            digits (bytes / 1048576.0) + " MB"
        elif bytes >= 1024.0 then
            digits (bytes / 1024.0) + " KB"
        else
            sprintf "%.0f B" bytes

    /// The text and its color. A difference that the spreads could explain is not reported as one.
    let compare (baseline: Measurement) (m: Measurement) : string * (string -> string) =
        let ratio = baseline.Time / m.Time

        if
            abs (baseline.Time - m.Time)
            <= baseline.Time * baseline.Spread + m.Time * m.Spread
        then
            "about the same", id
        elif ratio >= 1.0 then
            digits ratio + "x faster", Ink.green
        else
            digits (1.0 / ratio) + "x slower", Ink.red

    let rows (results: (BenchCase * Measurement) list) : string list =
        let baseline = results |> List.tryFind (fun (bench, _) -> bench.IsBaseline)

        let comparison (bench: BenchCase, m) =
            match baseline with
            | None -> "", id
            | Some _ when bench.IsBaseline -> "baseline", Ink.dim
            | Some(_, b) -> compare b m

        // Each column is padded before it is colored, because color codes count as characters.
        let column (pad: int -> string -> string) (cells: (string * (string -> string)) list) =
            let width = cells |> List.map (fun (text, _) -> text.Length) |> List.max
            cells |> List.map (fun (text, color) -> color (pad width text))

        let left width (s: string) = s.PadRight width
        let right width (s: string) = s.PadLeft width

        let plain f =
            List.map (fun result -> f result, id) results

        let columns = [
            column left (plain (fun (bench, _) -> bench.Name))
            column right (plain (fun (_, m) -> formatTime m.Time))
            column
                right
                (results
                 |> List.map (fun (_, m) -> sprintf "±%.1f%%" (m.Spread * 100.0), Ink.dim))
            if baseline.IsSome then
                column left (List.map comparison results)
            if results |> List.exists (fun (_, m) -> m.Bytes.IsSome) then
                column right (plain (fun (_, m) -> m.Bytes |> Option.map formatBytes |> Option.defaultValue ""))
        ]

        List.transpose columns
        |> List.map (fun cells -> "  " + String.concat "   " cells)

    let print (line: string) : unit =
        if Ink.supportsColor Ink.StandardStream.Output then
            printfn "%s" line
        else
            printfn "%s" (Ink.stripStyles line)

type Bench =

    static member private create(name: string, isBaseline: bool, body: unit -> 'a) : BenchCase = {
        Name = name
        IsBaseline = isBaseline
        Run =
            fun runs ->
                // Returning a result stops compilers from removing a body whose result is unused.
                // Not a ref: on BEAM its contents would stay in the process dictionary after every sample.
                let mutable result = body ()

                for _ in 2..runs do
                    result <- body ()

                box result
    }

    /// Measures how long body takes. Its result is ignored, but should depend on all the work to be measured.
    static member bench(name: string, body: unit -> 'a) : BenchCase = Bench.create (name, false, body)

    /// A bench that the others in the same list are compared with.
    static member baseline(name: string, body: unit -> 'a) : BenchCase = Bench.create (name, true, body)

    /// Benches that are measured together and reported as one table. At most one of them can be the baseline.
    static member benchList(name: string, benches: BenchCase list) : BenchList =
        if List.isEmpty benches then
            invalidArg (nameof benches) $"\"{name}\" has no benches."

        if (benches |> List.filter _.IsBaseline |> List.length) > 1 then
            invalidArg (nameof benches) $"\"{name}\" has more than one baseline."

        { Name = name; Benches = benches }

type Runner =

    /// Runs the lists one after another and prints a table for each. Returns the exit code for main.
    /// An exception from a bench ends the run.
    static member runBenches(lists: BenchList list) : int =
        Host.initTerminal ()

        for list in lists do
            Report.print $"{Ink.bold list.Name}  [{Host.platform}]"

            for row in Report.rows (List.zip list.Benches (Measurement.measure list.Benches)) do
                Report.print row

            Report.print ""

        0
