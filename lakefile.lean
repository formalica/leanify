import Lake

open System Lake DSL

package Leanify where
  version := v!"0.1.0"
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, 3⟩]

require "leanprover-community" / "mathlib" @ git "v4.36.0-rc2"

target flintObject pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "GenExpr" / "Checkers" / "RealArithmetic" / "flint.c")
  let cflags ← IO.Process.output { cmd := "pkg-config", args := #["--cflags", "flint"] }
  if cflags.exitCode != 0 then error "RealArithmetic needs FLINT 3 development headers and pkg-config"
  let flags := (cflags.stdout.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
  let args := #["-I", (← getLeanIncludeDir).toString] ++ flags.toArray
  buildO (pkg.buildDir / "flint.o") src args #["-fPIC", "-O2"] (extraDepTrace := getLeanTrace)

target flintLibrary pkg : Dynlib := do
  let obj ← flintObject.fetch
  let dirs ← IO.Process.output { cmd := "pkg-config", args := #["--libs-only-L", "flint"] }
  if dirs.exitCode != 0 then error "RealArithmetic needs FLINT 3 and pkg-config"
  let flags := (dirs.stdout.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
  let name := "leanify_flint"
  buildLeanSharedLib name (pkg.buildDir / "lib" / nameToSharedLib name) #[obj] #[]
    (traceArgs := flags.toArray ++ #["-lflint"])

@[default_target]
lean_lib GenExpr where
  globs := #[.one `GenExpr, .one `GenExpr.Api, .andSubmodules `GenExpr.Functions,
    .one `GenExpr.Checkers.Arithmetic, .one `GenExpr.Checkers.Compiled]

@[default_target]
lean_lib GenExpr.Funcs

lean_lib GenExpr.Checkers.RealArithmetic where
  globs := #[.andSubmodules `GenExpr.Checkers.RealArithmetic]
  moreLinkLibs := #[flintLibrary]
  precompileModules := true

@[default_target]
lean_lib GenExprTests where
  globs := #[.one `GenExprTests, .submodules `GenExprTests]

lean_exe «genexpr-test» where
  root := `GenExprTests.Main
  supportInterpreter := true
