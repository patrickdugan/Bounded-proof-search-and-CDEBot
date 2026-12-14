import CDEBot.Install.GroundCertificate

/-! Candidate actual upstream decoder replay. Ordinary tags 0–2, unpadded.
    These branches do not consult the verifier or ground-symbol registry. -/
open CDEBot CDEBot.Surface
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def replayWord (label : String) : IO Unit := do
  let root := "research/cde-16/smoke/"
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
  for label in ["signed-objective","homogeneous-signed","empty-zero"] do
    replayWord label
