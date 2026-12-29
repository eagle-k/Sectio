/// A JSON grammar, written once with Sectio and once with the reference implementation.
/// Both copies must stay the same, combinator by combinator, or the comparison is not fair.
module Sectio.Bench.JsonGrammar

open Sectio

type Json =
    | Null
    | Bool of bool
    | Number of int
    | String of Scalar list
    | Array of Json list
    | Object of (Scalar list * Json) list

let private isChar (c: char) (scalar: Scalar) = Scalar.value scalar = int c

let private isSpace scalar =
    match Scalar.value scalar with
    | 0x20
    | 0x0A
    | 0x0D
    | 0x09 -> true
    | _ -> false

let private isDigit scalar =
    let n = Scalar.value scalar
    0x30 <= n && n <= 0x39

let private isPlain scalar =
    not (isChar '"' scalar || isChar '\\' scalar)

let private toNumber digits =
    digits |> List.fold (fun n digit -> n * 10 + Scalar.value digit - 0x30) 0

module WithSectio =
    open Sectio.Parser

    let private space = quiet (skipMany (satisfy "white space" isSpace))
    let private char (c: char) = satisfy (string c) (isChar c)
    let private symbol c = keepLeft (char c) space

    let private word (s: string) value =
        let all =
            List.foldBack (fun c rest -> keepRight (char c) rest) (List.ofSeq s) (succeed value)

        keepLeft all space

    let private text =
        let escaped = keepRight (char '\\') item
        keepLeft (between (char '"') (char '"') (many (orElse (satisfy "character" isPlain) escaped))) space

    let private number = keepLeft (map toNumber (some (satisfy "digit" isDigit))) space

    /// Builds the grammar once. The function it returns only parses.
    let createParser () : Scalar[] -> Result<Json, ParseError> =
        // The grammar contains itself, so it refers to a cell that is filled in afterwards.
        let cell = ref empty<Scalar, Json>
        let value = delay (fun () -> cell.Value)
        let field = map2 (fun name x -> name, x) (keepLeft text (symbol ':')) value

        cell.Value <-
            choice [
                word "null" Null
                word "true" (Bool true)
                word "false" (Bool false)
                map Number number
                map String text
                map Array (between (symbol '[') (symbol ']') (sepBy value (symbol ',')))
                map Object (between (symbol '{') (symbol '}') (sepBy field (symbol ',')))
            ]

        let json = keepRight space value
        fun input -> runAll json input

module WithReference =
    open Sectio.Reference

    let private space = quiet (skipMany (satisfy "white space" isSpace))
    let private char (c: char) = satisfy (string c) (isChar c)
    let private symbol c = keepLeft (char c) space

    let private word (s: string) value =
        let all =
            List.foldBack (fun c rest -> keepRight (char c) rest) (List.ofSeq s) (succeed value)

        keepLeft all space

    let private text =
        let escaped = keepRight (char '\\') item
        keepLeft (between (char '"') (char '"') (many (orElse (satisfy "character" isPlain) escaped))) space

    let private number = keepLeft (map toNumber (some (satisfy "digit" isDigit))) space

    /// Builds the grammar once. The function it returns only parses.
    let createParser () : Scalar[] -> Result<Json, ParseError> =
        // The grammar contains itself, so it refers to a cell that is filled in afterwards.
        let cell = ref empty<Scalar, Json>
        let value = delay (fun () -> cell.Value)
        let field = map2 (fun name x -> name, x) (keepLeft text (symbol ':')) value

        cell.Value <-
            choice [
                word "null" Null
                word "true" (Bool true)
                word "false" (Bool false)
                map Number number
                map String text
                map Array (between (symbol '[') (symbol ']') (sepBy value (symbol ',')))
                map Object (between (symbol '{') (symbol '}') (sepBy field (symbol ',')))
            ]

        let json = keepRight space value
        fun input -> runAll json input

/// An array of 50 records, about 7,400 characters.
let input: Scalar[] =
    let record i =
        $"""{{ "id": {i}, "name": "user {i}", "active": {if i % 2 = 0 then "true" else "false"}, "parent": null,
    "tags": ["parser", "a \"quoted\" word"], "position": {{ "x": {i * 7}, "y": {i * 13} }} }}"""

    let text = "[" + String.concat ",\n  " (List.map record [ 1..50 ]) + "]"

    match Scalar.tryOfString text with
    | Some scalars -> scalars
    | None -> failwith "the input is well-formed"
