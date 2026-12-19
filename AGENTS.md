# Working on WoofWare.PrattParser

Add parser regression cases in `PrattParser.Test`. Keep `PrattParser.Example` building when changing the public parser API.

Run these checks from the repository root.

```sh
nix develop -c dotnet build
nix develop -c dotnet test
```
