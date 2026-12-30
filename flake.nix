{
  description = "Sectio development environment";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";
  # Only for Lean, whose stable releases reach nixos-26.11 late.
  inputs.nixpkgs-unstable.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs, nixpkgs-unstable }: let
    system = "x86_64-linux";
    pkgs = import nixpkgs { inherit system; };
    pkgs-unstable = import nixpkgs-unstable { inherit system; };
    fsharp = [
      pkgs.dotnet-sdk_10
      # Runtimes for the Fable targets
      pkgs.nodejs
      pkgs.tsx
      pkgs.python3
      pkgs.uv
      pkgs.beamPackages.erlang
      pkgs.beamPackages.rebar3
    ];
    proofs = [
      pkgs-unstable.lean4
      # Sandbox for `lake check`
      pkgs.bubblewrap
    ];
  in {
    devShells.${system} = {
      default = pkgs.mkShell { packages = fsharp ++ proofs; };
      # CI uses these two, so that no job downloads the tools of the other side.
      fsharp = pkgs.mkShell { packages = fsharp; };
      proofs = pkgs.mkShell { packages = proofs; };
    };
  };
}
