module

namespace GenExpr.Compiled
public section

inductive Result where
  | pass | mismatch | unknown
  deriving BEq

private def rssMb (pid : UInt32) : IO Nat := do
  try
    let status ← IO.FS.readFile s!"/proc/{pid}/status"
    let some line := (status.splitOn "\n").find? (·.startsWith "RssAnon:") | return 0
    let kb := ((line.drop 8).trimAscii.toString.splitOn " ").headD "0"
    return kb.toNat?.getD 0 / 1024
  catch _ => return 0

/-- Run one Lean value test in a process that can be stopped even during evaluation. -/
def check (imports : Array String) (definition test : String)
    (timeoutMs : Nat := 3000) (memoryMb : Nat := 768) : IO Result := do
  IO.FS.withTempFile fun file path => do
    let header := String.join (imports.toList.map fun name =>
      s!"import {name}\nmeta import {name}\n")
    file.putStr ("module\n" ++ header ++ "\npublic section\n" ++
      "\nnamespace GenExprCheck\n" ++ definition ++ "\n" ++
      s!"#eval IO.println (if {test} then \"genexpr check pass\" else \"genexpr check mismatch\")\n" ++
      "end GenExprCheck\n\nend\n")
    file.flush
    let child ← IO.Process.spawn {
      cmd := "lean", args := #["-j", "1", "-M", toString memoryMb, path.toString]
      stdout := .piped, stderr := .null, setsid := true
    }
    let start ← IO.monoMsNow
    repeat
      if let some status ← child.tryWait then
        if status != 0 then return .unknown
        let lines := (← child.stdout.readToEnd).splitOn "\n"
        if lines.contains "genexpr check pass" then return .pass
        if lines.contains "genexpr check mismatch" then return .mismatch
        return .unknown
      if (← IO.monoMsNow) - start >= timeoutMs || (← rssMb child.pid) > memoryMb then
        try child.kill catch _ => pure ()
        discard child.wait
        return .unknown
      IO.sleep 20
    return .unknown

end
end GenExpr.Compiled
