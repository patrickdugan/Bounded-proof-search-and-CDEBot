import CDEBot.Install.GroundCertificate

/-! Candidate native decoder qualification. Export words first. No fresh
Lean execution was available during CDE-14. Ordinary tags 0–2 only. -/
open CDEBot CDEBot.Surface
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def unaryTerm : Nat → Term
  | 0 => .zero
  | n+1 => .succ (unaryTerm n)

def fractionalGoal : Formula :=
  let x := Term.var 0
  let y := Term.var 1
  let two := unaryTerm 2
  let six := unaryTerm 6
  let five := unaryTerm 5
  .all (.all (.imp (.lt (.add (.mul two x) y) six)
    (.imp (.lt (.add x (.mul two y)) six) (.lt (.add x y) five))))

def replayWord (label : String) : IO Unit := do
  let root := "research/cde-14/generated/"
  let w ← IO.FS.readFile (root ++ label ++ ".word")
  let e ← IO.FS.readFile (root ++ label ++ ".formula")
  let wb : Bytes := w.toUTF8.toList
  let eb : Bytes := e.toUTF8.toList
  match readFormulaAll eb with
  | none => throw (IO.userError ("bad expected formula: " ++ label))
  | some f =>
    if label == "fractional" && f != fractionalGoal then
      throw (IO.userError "fractional target mismatch")
    if decode wb .falsum [] false == some f then
      IO.println ("PASS " ++ label ++ " bytes=" ++ toString wb.length)
    else
      throw (IO.userError ("actual upstream decoder refused " ++ label))

#eval do
  for label in ["eq-sym", "eq-add-cong", "eq-composite-sym", "le-add",
    "le-trans", "le-add-right", "lt-add", "lt-trans", "lt-add-right",
    "le-scale", "lt-scale-positive", "le-cancel-right", "lt-cancel-right",
    "mp-lt-add-right-128", "mp-le-add-right-128", "fractional", "mp-fractional-1-2"] do
    replayWord label
