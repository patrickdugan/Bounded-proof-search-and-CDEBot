import CDEBot.Statements.Surface.Checker

open CDEBot CDEBot.Surface CDEBot.Surface.Wire

/- Small isolating controls. All payload tests go through the actual upstream
   record loop. A payload for 0=0 alone is not a certificate for its graph. -/
def controls : IO Unit := do
  let ref := b!"A101.1." ++ xfield b!"1" ++ xfield b!"011"
  let rule := b!"DF" ++ xfield b!"T" ++ xfield b!"0?0.?0."
  let line := b!"A101.1." ++ xfield b!"1" ++ xfield b!"~0.1"
  let target := Formula.eq .zero .zero
  unless payload ref target && payload (rule ++ line) target do
    throw (IO.userError "positive controls failed")
  for (label,bad) in [
      ("wrong declaration sort", b!"DF" ++ xfield b!"F" ++ xfield b!"0?0.?0." ++ line),
      ("forward reference", line ++ rule),
      ("missing argument",rule ++ b!"A101.1." ++ xfield b!"1" ++ xfield b!"~0."),
      ("wrong scheme output",b!"A101.1." ++ xfield b!"1" ++ xfield b!"0121"),
      ("no earlier line",b!"G0.0." ++ xfield b!"6011"),
      ("nonimplication",ref ++ b!"M0.0." ++ xfield b!"011")] do
    unless (Payload.lines bad (bad.length+1) [] [] 0).isNone do
      throw (IO.userError label)
    IO.println ("PASS reject " ++ label)
  let ds : List Decl := [⟨84, [], .inl (.var 0)⟩, ⟨70, b!"T", .inr (.eq (.param 0) (.param 0))⟩]
  unless readFormulaAll b!"6~1.00." ds == some (.all (.eq (.var 0) (.var 0))) &&
      readFormulaAll b!"6~1.~0." ds == some (.all (.eq (.var 1) (.var 1))) do
    throw (IO.userError "binder depth")
  let fake := b!"0" ++ xfield target.encode ++ xfield ref
  let w := (← IO.FS.readBinFile "research/cde-16/smoke/signed-objective.word").toList
  let some e := decode w .falsum [] false | throw (IO.userError "smoke refused")
  unless (decode fake .falsum [] false).isNone && (decode (w ++ [46]) .falsum [] false).isNone &&
      (decode (w.dropLast) .falsum [] false).isNone && e != target do
    throw (IO.userError "graph, length or wrong goal")
  IO.println "PASS two payloads, two binder controls, graph mismatch, trailing, truncated, wrong goal"

#eval controls
