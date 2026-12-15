import CDEBot.Statements.Surface.Checker

/- One word per process. The timer includes equality on the result, excludes file
   input, expected-end parsing and conversion from byte arrays to lists. -/
open CDEBot CDEBot.Surface

def main (args : List String) : IO Unit := do
  let [label] := args | throw (IO.userError "supply a generated word label")
  let path := "research/cde-16/generated/" ++ label
  let w := (← IO.FS.readBinFile (path ++ ".word")).toList
  let e := (← IO.FS.readBinFile (path ++ ".formula")).toList
  let some f := readFormulaAll e | throw (IO.userError "bad expected formula")
  unless f.encode == e do throw (IO.userError "noncanonical end")
  let start ← IO.monoNanosNow
  let ok := decode w .falsum [] false == some f
  let stop ← IO.monoNanosNow
  unless ok do throw (IO.userError ("refused or wrong end: " ++ label))
  IO.println s!"PASS {label} bytes={w.length} decodeNs={stop - start}"
