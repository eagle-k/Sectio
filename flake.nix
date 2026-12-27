{
  description = "Sectio development environment";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";

  outputs = { self, nixpkgs }: let
    system = "x86_64-linux";
    pkgs = import nixpkgs { inherit system; };
  in {
    devShells.${system}.default = pkgs.mkShell {
      packages = [
        pkgs.dotnet-sdk_10
        # Runtimes for the Fable targets
        pkgs.nodejs
        pkgs.tsx
        pkgs.python3
        pkgs.uv
        pkgs.beamPackages.erlang
        pkgs.beamPackages.rebar3
      ];
    };
  };
}