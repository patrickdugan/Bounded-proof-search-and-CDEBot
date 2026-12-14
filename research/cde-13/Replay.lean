import CDEBot.Install.GroundCertificate

/-! Candidate native replay harness. Generate words first with export-words.mjs.
    Ordinary terms and tags 0–3 only; dummy verifier/registry are unused in
    these specific branches. No native Lean run was possible here. -/

open CDEBot CDEBot.Surface
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def replayWord (label : String) : IO Unit := do
  let root := "research/cde-13/generated/"
  let w ← IO.FS.readFile (root ++ label ++ ".word")
  let e ← IO.FS.readFile (root ++ label ++ ".formula")
  let wb : Bytes := w.toUTF8.toList
  let eb : Bytes := e.toUTF8.toList
  match readFormulaAll eb with
  | none => throw (IO.userError ("bad expected formula: " ++ label))
  | some f =>
    if decode wb .falsum [] false == some f then
      IO.println ("PASS " ++ label ++ " bytes=" ++ toString wb.length)
    else
      throw (IO.userError ("actual upstream decoder refused " ++ label))

#eval do
  for label in ["refl", "add-zero-right", "add-succ-right", "mul-zero-right",
    "mul-succ-right", "add-zero-left", "mul-zero-left", "add-succ-left",
    "add-assoc", "add-comm", "mul-one-right", "lt-succ", "lt-add-succ",
    "lt-comm-succ", "nested-expression", "eq-sym", "eq-add-cong",
    "mp-add-8", "mp-sym-8", "mp-add-128", "mp-sym-128"] do
    replayWord label
