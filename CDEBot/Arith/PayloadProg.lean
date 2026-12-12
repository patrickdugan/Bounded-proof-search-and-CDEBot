import CDEBot.Arith.TrProg
import Mathlib.Tactic.IntervalCases

/-!
# The payload calculus as a program (M20c)

`payload w L` reads the records of `w` one at a time: a declaration, or a proof line whose
expected formula comes from a scheme instance, modus ponens or generalization. The loop is tail
recursive, so the program iterates one record step `|w|` times on a packed state.

* `PayloadProg.argOneP`, `PayloadProg.argsP`: one scheme argument, and the arguments of a scheme;
* `PayloadProg.schemeP`: the fourteen schemes on argument codes;
* `PayloadProg.recDP`, `PayloadProg.recLP`: a declaration record and a line record;
* `PayloadProg.payloadP`: base acceptance.

## Main results

* `PayloadProg.payloadP_nat`: `payloadP` computes `payload` on codes.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open InstProg (encL b2n ifEq ifEq₂ ltP c256 wordC varCodeP)
open SubstProg (nthP fsubstP generalP ffreesP fordP tordP)
open WireProg (byteAt optN optNN optNB hexFieldP numFieldP numfieldP)
open ReadProg (pushP lookP revP readTermAllP readFormulaAllP readSynAllP optW optS declCode
  dsCode)

namespace PayloadProg

/-! ## The payload loop, restated -/

section Restate

open Payload

/-- One scheme argument of sort `s` at `p`. -/
def argOne (w : Bytes) (ds : List Decl) (s : UInt8) (p : ℕ) : Option (ℕ × SArg) :=
  (hexField w p).bind fun x =>
    (if s = 86 then (numfield x.2).map SArg.var
      else match readSynAll x.2 s ds with
        | some (.inl t) => if t.ordinary then some (SArg.tm t) else none
        | some (.inr f) => if f.ordinary then some (SArg.fm f) else none
        | none => none).map fun a => (x.1, a)

theorem readSArgs_cons (w : Bytes) (ds : List Decl) (s : UInt8) (sig : Bytes) (p : ℕ) :
    readSArgs w ds (s :: sig) p =
      (argOne w ds s p).bind fun x => (readSArgs w ds sig x.1).map fun y => (y.1, x.2 :: y.2) := by
  simp only [readSArgs, argOne, Option.bind_eq_bind]
  rcases hexField w p with _ | ⟨q, e⟩
  · rfl
  · simp only [Option.bind_some]
    by_cases h86 : s = 86
    · simp only [h86, ↓reduceIte]
      rcases numfield e with _ | n
      · rfl
      · simp only [Option.map_some, Option.bind_some]
        rcases readSArgs w ds sig q with _ | ⟨q', r⟩ <;> rfl
    · simp only [h86, ↓reduceIte]
      rcases readSynAll e s ds with _ | (t | f)
      · rfl
      · by_cases ht : t.ordinary <;> simp only [ht, ↓reduceIte]
        · simp only [Option.map_some, Option.bind_some]
          rcases readSArgs w ds sig q with _ | ⟨q', r⟩ <;> rfl
        · rfl
      · by_cases hf : f.ordinary <;> simp only [hf, ↓reduceIte]
        · simp only [Option.map_some, Option.bind_some]
          rcases readSArgs w ds sig q with _ | ⟨q', r⟩ <;> rfl
        · rfl

theorem readSArgs_snoc (w : Bytes) (ds : List Decl) : ∀ (sig : Bytes) (s : UInt8) (p : ℕ),
    readSArgs w ds (sig ++ [s]) p =
      (readSArgs w ds sig p).bind fun x => (argOne w ds s x.1).map fun y => (y.1, x.2 ++ [y.2])
  | [], s, p => by
    rw [List.nil_append, readSArgs_cons]
    simp only [readSArgs, Option.bind_some, List.nil_append]
    rcases argOne w ds s p with _ | ⟨q, a⟩ <;> rfl
  | c :: sig, s, p => by
    rw [List.cons_append, readSArgs_cons, readSArgs_cons]
    rcases argOne w ds c p with _ | ⟨q, a⟩
    · rfl
    · simp only [Option.bind_some, readSArgs_snoc w ds sig s q]
      rcases readSArgs w ds sig q with _ | ⟨q', r⟩
      · rfl
      · simp only [Option.bind_some, Option.map_some]
        rcases argOne w ds s q' with _ | ⟨q'', b⟩ <;> rfl

/-- A declaration record at `p`: the declarations after it and the position. -/
def recD (w : Bytes) (ds : List Decl) (p : ℕ) : Option (List Decl × ℕ) :=
  (w[p + 1]?).bind fun sort =>
    if sort ≠ 70 ∧ sort ≠ 84 then none
    else (hexField w (p + 2)).bind fun x =>
      if x.2.any (fun c => c ≠ 70 && c ≠ 84) then none
      else (hexField w x.1).bind fun y =>
        (readSynAll y.2 sort ds x.2).map fun t => (ds ++ [⟨sort, x.2, t⟩], y.1)

/-- The expected formula of a line record of kind `kind` with fields `j`, `h`, the arguments
of a scheme instance starting at `q`. -/
def expect (w : Bytes) (ds : List Decl) (ls : List Formula) (kind : UInt8) (j h q : ℕ) :
    Option (ℕ × Formula) :=
  if kind = 65 then
    (schematypes[j]?).bind fun sig =>
      if sig.length ≠ h then none
      else (readSArgs w ds sig q).bind fun x => (scheme j x.2).map fun e => (x.1, e)
  else if kind = 77 then
    (ls[j]?).bind fun imp' => (ls[h]?).bind fun prem =>
      match imp' with
      | .imp a b => if a = prem then some (q, b) else none
      | _ => none
  else if kind = 71 then (ls[j]?).map fun l => (q, l.general h)
  else none

/-- A line record at `p` of kind `kind`: the lines after it and the position. -/
def recL (w : Bytes) (ds : List Decl) (ls : List Formula) (p : ℕ) (kind : UInt8) :
    Option (List Formula × ℕ) :=
  (numField w (p + 1)).bind fun x => (numField w x.1).bind fun y =>
    (expect w ds ls kind x.2 y.2 y.1).bind fun z => (hexField w z.1).bind fun u =>
      (readFormulaAll u.2 ds).bind fun actual =>
        if actual = z.2 ∧ actual.ordinary then some (ls ++ [actual], u.1) else none

/-- **One record of the payload loop.** -/
theorem lines_succ (w : Bytes) (fuel : ℕ) (ds : List Decl) (ls : List Formula) (p : ℕ) :
    lines w (fuel + 1) ds ls p =
      match w[p]? with
      | none => some ls
      | some kind =>
        if kind = 68 then (recD w ds p).bind fun r => lines w fuel r.1 ls r.2
        else (recL w ds ls p kind).bind fun r => lines w fuel ds r.1 r.2 := by
  have tail : ∀ (q : ℕ) (e : Formula),
      ((hexField w q).bind fun x => (readFormulaAll x.2 ds).bind fun actual =>
        if actual = e ∧ actual.ordinary = true then lines w fuel ds (ls ++ [actual]) x.1
        else none) =
      ((hexField w q).bind fun u => (readFormulaAll u.2 ds).bind fun actual =>
        if actual = e ∧ actual.ordinary = true then some (ls ++ [actual], u.1) else none).bind
        fun a => lines w fuel ds a.1 a.2 := by
    intro q e
    rcases hexField w q with _ | ⟨q4, u⟩
    · rfl
    · simp only [Option.bind_some]
      rcases readFormulaAll u ds with _ | a
      · rfl
      · simp only [Option.bind_some]
        split_ifs <;> rfl
  rw [lines]
  rcases w[p]? with _ | kind
  · rfl
  · simp only
    by_cases h68 : kind = 68
    · simp only [h68, ↓reduceIte, recD, Option.bind_eq_bind]
      rcases w[p + 1]? with _ | sort
      · rfl
      · simp only [Option.bind_some]
        split_ifs
        · rfl
        · rcases hexField w (p + 2) with _ | ⟨q, sig⟩
          · rfl
          · simp only [Option.bind_some]
            split_ifs
            · rfl
            · rcases hexField w q with _ | ⟨q', body⟩
              · rfl
              · simp only [Option.bind_some]
                rcases readSynAll body sort ds sig with _ | t <;> rfl
    · simp only [h68, ↓reduceIte, recL, expect, Option.bind_eq_bind]
      rcases numField w (p + 1) with _ | ⟨q, j⟩
      · rfl
      · simp only [Option.bind_some]
        rcases numField w q with _ | ⟨q2, hh⟩
        · rfl
        · simp only [Option.bind_some]
          by_cases h65 : kind = 65
          · simp only [h65, ↓reduceIte]
            rcases schematypes[j]? with _ | sig
            · rfl
            · simp only [Option.bind_some]
              split_ifs
              · rfl
              · rcases readSArgs w ds sig q2 with _ | ⟨q3, args⟩
                · rfl
                · simp only [Option.bind_some]
                  rcases scheme j args with _ | e
                  · rfl
                  · simp only [Option.bind_some, Option.map_some, Option.pure_def]
                    exact tail _ _
          · simp only [h65, ↓reduceIte]
            by_cases h77 : kind = 77
            · simp only [h77, ↓reduceIte]
              rcases ls[j]? with _ | imp'
              · rfl
              · rcases ls[hh]? with _ | prem
                · rfl
                · simp only [Option.bind_some]
                  cases imp' with
                  | imp a b =>
                    simp only
                    split_ifs
                    · simp only [Option.bind_some, Option.pure_def]
                      exact tail _ _
                    · rfl
                  | _ => rfl
            · simp only [h77, ↓reduceIte]
              by_cases h71 : kind = 71
              · simp only [h71, ↓reduceIte]
                rcases ls[j]? with _ | l
                · rfl
                · simp only [Option.bind_some, Option.map_some, Option.pure_def]
                  exact tail _ _
              · simp only [h71, ↓reduceIte]
                rfl

/-- The sort byte of a scheme argument. -/
def _root_.CDEBot.Surface.SArg.sortB : SArg → UInt8
  | .var _ => 86
  | .tm _ => 84
  | .fm _ => 70

theorem argOne_sort {w : Bytes} {ds : List Decl} {s : UInt8} {p q : ℕ} {a : SArg}
    (h : argOne w ds s p = some (q, a)) : a.sortB = s := by
  unfold argOne at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨q1, e⟩, -, a', ha, -, rfl⟩ := h
  by_cases h86 : s = 86
  · simp only [h86, ↓reduceIte, Option.map_eq_some_iff] at ha
    obtain ⟨n, -, rfl⟩ := ha
    exact h86.symm
  · simp only [h86, ↓reduceIte, readSynAll] at ha
    by_cases h84 : s = 84
    · subst h84
      rcases hr : readTermAll e ds with _ | t
      · simp [hr] at ha
      · simp only [hr, Option.map_some, ↓reduceIte, Option.ite_none_right_eq_some,
          Option.some.injEq] at ha
        rw [← ha.2]
        rfl
    · by_cases h70 : s = 70
      · subst h70
        rcases hr : readFormulaAll e ds with _ | f
        · simp [hr] at ha
        · simp only [hr, Option.map_some, show (70 : UInt8) ≠ 84 by decide, ↓reduceIte,
            Option.ite_none_right_eq_some, Option.some.injEq] at ha
          rw [← ha.2]
          rfl
      · simp [h84, h70] at ha

/-- The arguments of a scheme instance have the sorts of its signature. -/
theorem readSArgs_sorts (w : Bytes) (ds : List Decl) : ∀ (sig : Bytes) (p q : ℕ)
    (args : List SArg), readSArgs w ds sig p = some (q, args) → args.map SArg.sortB = sig
  | [], p, q, args, h => by
    simp only [readSArgs, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | s :: sig, p, q, args, h => by
    rw [readSArgs_cons] at h
    obtain ⟨⟨q1, a⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨q2, rest⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    simp [argOne_sort ha, readSArgs_sorts w ds sig _ _ _ hr]

end Restate

/-! ## Programs -/

section Programs

variable {k : ℕ}

/-! ### Codes of syntax -/

/-- The code of `p → q` from the codes of `p` and `q`. -/
def impC (x y : Fn k) : Fn k := .cat (wordC [51]) (.cat x y)
/-- The code of `⊥`. -/
def falsumC : Fn k := wordC [50]
/-- The code of `¬p`. -/
def negC (x : Fn k) : Fn k := impC x falsumC
/-- The code of `s = t`. -/
def eqC (s t : Fn k) : Fn k := .cat (wordC [48]) (.cat s t)
/-- The code of `0`. -/
def zeroC : Fn k := wordC [49]
/-- The code of `S t`. -/
def succC (t : Fn k) : Fn k := .cat (wordC [50]) t
/-- The code of `s + t`. -/
def addC (s t : Fn k) : Fn k := .cat (wordC [51]) (.cat s t)
/-- The code of `s · t`. -/
def mulC (s t : Fn k) : Fn k := .cat (wordC [52]) (.cat s t)
/-- The code of `∀x_v h`. -/
def genC (h v : Fn k) : Fn k := .call₂ generalP h v
/-- The code of `h[t/v]`. -/
def subC (h v t : Fn k) : Fn k := .call₃ fsubstP h v (.pr t .zero)
/-- The code of `p ∧ q` as `¬(p → ¬q)`. -/
def lconjC (p q : Fn k) : Fn k := negC (impC p (negC q))

/-- Optional results: `0 ↦ 0` and `c + 1 ↦ ⟪n, c⟫ + 1`. -/
def tagRes (n : ℕ) (r : Fn k) : Fn k := .ite r (.add (.pr (.num n) (.sub r .one)) .one) .zero

/-! ### Scheme arguments -/

/-- **One scheme argument** (inputs `s`, `p`, `⟪a, ds⟫`). -/
def argOneP : Fn 3 :=
  let hf : Fn 3 := .call₂ hexFieldP (.fst (.var 2)) (.var 1)
  let q : Fn 3 := .fst (.sub hf .one)
  let e : Fn 3 := .snd (.sub hf .one)
  let nf : Fn 3 := .call₁ numfieldP e
  let rt : Fn 3 := .call₃ readTermAllP e (.snd (.var 2)) (wordC [])
  let rf : Fn 3 := .call₃ readFormulaAllP e (.snd (.var 2)) (wordC [])
  .ite hf
    (ifEq (.var 0) 86 (.ite nf (.add (.pr q (.sub nf .one)) .one) .zero)
      (ifEq (.var 0) 84
        (.ite rt (.ite (.call₁ tordP (.sub rt .one)) (.add (.pr q (.sub rt .one)) .one) .zero)
          .zero)
        (ifEq (.var 0) 70
          (.ite rf (.ite (.call₁ fordP (.sub rf .one)) (.add (.pr q (.sub rf .one)) .one) .zero)
            .zero)
          .zero)))
    .zero

/-- One step of the argument loop (inputs: the state, `j`, `⟪sig, ⟪p, y⟫⟫`). -/
def argsStep : Fn 3 :=
  let st : Fn 3 := .sub (.var 0) .one
  let r : Fn 3 :=
    .call₃ argOneP (byteAt (.fst (.var 2)) (.var 1)) (.fst st) (.snd (.snd (.var 2)))
  .ite (.var 0)
    (.ite r (.add (.pr (.fst (.sub r .one)) (pushP (.snd (.sub r .one)) (.snd st))) .one) .zero)
    .zero

/-- The argument loop (inputs `j`, `⟪sig, ⟪p, y⟫⟫`): the arguments of sorts `sig[0..j)`, as
`⟪end, reversed stack of codes⟫ + 1`, or `0`. -/
def argsG : Fn 2 := .prec (.add (.pr (.fst (.snd (.var 0))) .zero) .one) argsStep

/-- **The arguments of sorts `sig`** (inputs `sig`, `p`, `⟪a, ds⟫`). -/
def argsP : Fn 3 := .call₂ argsG (.len (.var 0)) (.pr (.var 0) (.pr (.var 1) (.var 2)))

/-! ### The schemes -/

/-- Argument `i` of the stack `A` (input `1`). -/
def argI (i : ℕ) : Fn 2 := .call₂ nthP (.num i) (.var 1)

/-- **The fourteen schemes** (inputs `j` and the stack of the argument codes): the code of the
conclusion plus one, or `0`. -/
def schemeP : Fn 2 :=
  let a0 : Fn 2 := argI 0
  let a1 : Fn 2 := argI 1
  let a2 : Fn 2 := argI 2
  let a3 : Fn 2 := argI 3
  ifEq (.var 0) 0 (.add (impC a0 (impC a1 a0)) .one) <|
  ifEq (.var 0) 1 (.add (impC (impC a0 (impC a1 a2)) (impC (impC a0 a1) (impC a0 a2))) .one) <|
  ifEq (.var 0) 2 (.add (impC (impC (negC a1) (negC a0)) (impC a0 a1)) .one) <|
  ifEq (.var 0) 3 (.add (impC (genC a1 a0) (subC a1 a0 a2)) .one) <|
  ifEq (.var 0) 4
    (.ite (.call₂ ffreesP a1 a0) .zero
      (.add (impC (genC (impC a1 a2) a0) (impC a1 (genC a2 a0))) .one)) <|
  ifEq (.var 0) 5 (.add (eqC a0 a0) .one) <|
  ifEq (.var 0) 6 (.add (impC (eqC a2 a3) (impC (subC a1 a0 a2) (subC a1 a0 a3))) .one) <|
  ifEq (.var 0) 7 (.add (impC (eqC (succC a0) (succC a1)) (eqC a0 a1)) .one) <|
  ifEq (.var 0) 8 (.add (negC (eqC (succC a0) zeroC)) .one) <|
  ifEq (.var 0) 9 (.add (eqC (addC a0 zeroC) a0) .one) <|
  ifEq (.var 0) 10 (.add (eqC (addC a0 (succC a1)) (succC (addC a0 a1))) .one) <|
  ifEq (.var 0) 11 (.add (eqC (mulC a0 zeroC) zeroC) .one) <|
  ifEq (.var 0) 12 (.add (eqC (mulC a0 (succC a1)) (addC (mulC a0 a1) a0)) .one) <|
  ifEq (.var 0) 13
    (.add (impC (lconjC (subC a1 a0 zeroC)
      (genC (impC a1 (subC a1 a0 (succC (.call₁ varCodeP a0)))) a0)) (genC a1 a0)) .one)
  .zero

/-- The signatures from entry `n` on. -/
def sigsFrom : List Bytes → ℕ → Fn 1
  | [], _ => .zero
  | s :: ss, n => ifEq (.var 0) n (wordC s) (sigsFrom ss (n + 1))

/-- **The signature of scheme `j`**, `0` past the last scheme. -/
def sigOfP : Fn 1 := sigsFrom schematypes 0

/-! ### Records -/

/-- Whether some byte among the first `j` of the word coded by `c` is neither `F` nor `T`
(inputs `j`, `c`). -/
def sigBadG : Fn 2 :=
  let b : Fn 3 := byteAt (.var 2) (.var 1)
  .prec .zero (.ite (.var 0) .one (ifEq b 70 .zero (ifEq b 84 .zero .one)))

/-- **A byte other than `F` and `T`** (input `c`). -/
def sigBadP : Fn 1 := .call₂ sigBadG (.len (.var 0)) (.var 0)

/-- The position of the packed state `⟪p, ⟪#ds, ⟪ds reversed, ⟪#ls, ls reversed⟫⟫⟫⟫` (input `0`). -/
def sP : Fn 2 := .fst (.var 0)
/-- The number of declarations. -/
def sND : Fn 2 := .fst (.snd (.var 0))
/-- The declarations, reversed. -/
def sRD : Fn 2 := .fst (.snd (.snd (.var 0)))
/-- The number of lines. -/
def sNL : Fn 2 := .fst (.snd (.snd (.snd (.var 0))))
/-- The lines, reversed. -/
def sRL : Fn 2 := .snd (.snd (.snd (.snd (.var 0))))
/-- The declarations in order. -/
def sFD : Fn 2 := .call₂ revP sND sRD
/-- The lines in order. -/
def sFL : Fn 2 := .call₂ revP sNL sRL

/-- A packed state, plus one. -/
def newSt (p nd rd nl rl : Fn k) : Fn k := .add (.pr p (.pr nd (.pr rd (.pr nl rl)))) .one

/-- The sort byte of a declaration record. -/
def dSc : Fn 2 := byteAt (.var 1) (.add sP .one)
/-- Its signature field. -/
def dH1 : Fn 2 := .call₂ hexFieldP (.var 1) (.add sP (.num 2))
/-- The signature. -/
def dSig : Fn 2 := .snd (.sub dH1 .one)
/-- Its body field. -/
def dH2 : Fn 2 := .call₂ hexFieldP (.var 1) (.fst (.sub dH1 .one))
/-- The body. -/
def dBody : Fn 2 := .snd (.sub dH2 .one)
/-- The body read at the sort with the signature as template arguments. -/
def dR : Fn 2 :=
  ifEq dSc 84 (tagRes 0 (.call₃ readTermAllP dBody sFD dSig))
    (ifEq dSc 70 (tagRes 1 (.call₃ readFormulaAllP dBody sFD dSig)) .zero)

/-- **A declaration record** (inputs: the state, `a`). -/
def recDP : Fn 2 :=
  .ite (ltP (.add sP .one) (.len (.var 1)))
    (.ite dH1
      (.ite (.call₁ sigBadP dSig) .zero
        (.ite dH2
          (.ite dR (newSt (.fst (.sub dH2 .one)) (.add sND .one)
            (pushP (.pr dSc (.pr dSig (.sub dR .one))) sRD) sNL sRL) .zero)
          .zero))
      .zero)
    .zero

/-- The kind byte of a line record. -/
def lKind : Fn 2 := byteAt (.var 1) sP
/-- The first numeric field. -/
def lN1 : Fn 2 := .call₂ numFieldP (.var 1) (.add sP .one)
/-- Its value `j`. -/
def lJ : Fn 2 := .snd (.sub lN1 .one)
/-- The second numeric field. -/
def lN2 : Fn 2 := .call₂ numFieldP (.var 1) (.fst (.sub lN1 .one))
/-- Its end. -/
def lQ2 : Fn 2 := .fst (.sub lN2 .one)
/-- Its value `h`. -/
def lH : Fn 2 := .snd (.sub lN2 .one)
/-- The signature of scheme `j`. -/
def lSig : Fn 2 := .call₁ sigOfP lJ
/-- The scheme arguments. -/
def lAr : Fn 2 := .call₃ argsP lSig lQ2 (.pr (.var 1) sFD)
/-- The scheme instance. -/
def lSr : Fn 2 := .call₂ schemeP lJ (.call₂ revP lH (.snd (.sub lAr .one)))
/-- Line `j`. -/
def lLj : Fn 2 := .call₂ nthP lJ sFL
/-- Line `h`. -/
def lLh : Fn 2 := .call₂ nthP lH sFL
/-- The formula field of the record. -/
def lHf : Fn 2 := .call₂ hexFieldP (.var 1) (ifEq lKind 65 (.fst (.sub lAr .one)) lQ2)
/-- The formula of the record read with the declarations. -/
def lRa : Fn 2 := .call₃ readFormulaAllP (.snd (.sub lHf .one)) sFD (wordC [])
/-- Its code. -/
def lAct : Fn 2 := .sub lRa .one
/-- The fields of the record are well formed for its kind. -/
def lHead : Fn 2 :=
  ifEq lKind 65 (.mul lSig (.mul (ifEq₂ (.len lSig) lH .one .zero) (.mul lAr lSr)))
    (ifEq lKind 77 (.mul (ltP lJ sNL) (ltP lH sNL)) (ifEq lKind 71 (ltP lJ sNL) .zero))
/-- The formula of the record is the expected one. -/
def lChk : Fn 2 :=
  ifEq lKind 65 (ifEq₂ lAct (.sub lSr .one) .one .zero)
    (ifEq lKind 77 (ifEq₂ lLj (impC lLh lAct) .one .zero) (ifEq₂ lAct (genC lLj lH) .one .zero))

/-- The formula field of a line record, read and tested, and the state after it. -/
def lTail : Fn 2 :=
  .ite lHf
    (.ite lRa
      (.ite (.mul lChk (.call₁ fordP lAct))
        (newSt (.fst (.sub lHf .one)) sND sRD (.add sNL .one) (pushP lAct sRL)) .zero)
      .zero)
    .zero

/-- **A line record** (inputs: the state, `a`). -/
def recLP : Fn 2 := .ite lN1 (.ite lN2 (.ite lHead lTail .zero) .zero) .zero

/-- **One step of the records loop** (inputs: the state plus one or `0`, the round, `a`): a
state at the end of the word is final. -/
def stepL : Fn 3 :=
  let s : Fn 3 := .sub (.var 0) .one
  .ite (.var 0)
    (.ite (ltP (.fst s) (.len (.var 2)))
      (ifEq (byteAt (.var 2) (.fst s)) 68 (.call₂ recDP s (.var 2)) (.call₂ recLP s (.var 2)))
      (.var 0))
    .zero

/-- **The records loop** (inputs `f`, `a`): `f` steps from the empty state at `0`. -/
def linesG : Fn 2 := .prec (newSt .zero .zero .zero .zero .zero) stepL

/-- **Base acceptance** (inputs `a`, the code of the target). -/
def payloadP : Fn 2 :=
  let st : Fn 2 := .call₂ linesG (.len (.var 0)) (.var 0)
  let s : Fn 2 := .sub st .one
  let R : Fn 2 := .snd (.snd (.snd (.snd s)))
  .ite st
    (.ite (ltP (.fst s) (.len (.var 0))) .zero
      (.ite R (ifEq₂ (.fst (.sub R .one)) (.var 1) .one .zero) .zero))
    .zero

end Programs

/-! ## Values in ℕ -/

section Nat

open TrialC InstProg

variable {k : ℕ}

/-! ### Codes -/

@[simp] theorem eval_impC (x y : Fn k) (v : Fin k → ℕ) :
    (impC x y).eval v = catCode (wordnum [51]) (catCode (x.eval v) (y.eval v)) := by
  simp [impC, eval_wordC_nat, wcat_nat]

@[simp] theorem eval_falsumC (v : Fin k → ℕ) : (falsumC : Fn k).eval v = wordnum [50] := by
  simp [falsumC, eval_wordC_nat]

@[simp] theorem eval_negC (x : Fn k) (v : Fin k → ℕ) :
    (negC x).eval v = catCode (wordnum [51]) (catCode (x.eval v) (wordnum [50])) := by
  simp [negC]

@[simp] theorem eval_eqC (x y : Fn k) (v : Fin k → ℕ) :
    (eqC x y).eval v = catCode (wordnum [48]) (catCode (x.eval v) (y.eval v)) := by
  simp [eqC, eval_wordC_nat, wcat_nat]

@[simp] theorem eval_zeroC (v : Fin k → ℕ) : (zeroC : Fn k).eval v = wordnum [49] := by
  simp [zeroC, eval_wordC_nat]

@[simp] theorem eval_succC (x : Fn k) (v : Fin k → ℕ) :
    (succC x).eval v = catCode (wordnum [50]) (x.eval v) := by
  simp [succC, eval_wordC_nat, wcat_nat]

@[simp] theorem eval_addC (x y : Fn k) (v : Fin k → ℕ) :
    (addC x y).eval v = catCode (wordnum [51]) (catCode (x.eval v) (y.eval v)) := by
  simp [addC, eval_wordC_nat, wcat_nat]

@[simp] theorem eval_mulC (x y : Fn k) (v : Fin k → ℕ) :
    (mulC x y).eval v = catCode (wordnum [52]) (catCode (x.eval v) (y.eval v)) := by
  simp [mulC, eval_wordC_nat, wcat_nat]

@[simp] theorem eval_genC (h i : Fn k) (v : Fin k → ℕ) :
    (genC h i).eval v = generalP.eval ![h.eval v, i.eval v] := by
  simp [genC]

@[simp] theorem eval_subC (h i t : Fn k) (v : Fin k → ℕ) :
    (subC h i t).eval v = fsubstP.eval ![h.eval v, i.eval v, pair (t.eval v) 0] := by
  simp [subC]

@[simp] theorem eval_lconjC (x y : Fn k) (v : Fin k → ℕ) :
    (lconjC x y).eval v = (negC (impC x (negC y))).eval v := rfl

theorem fc_imp (a b : Formula) : wordnum (Formula.imp a b).encode =
    catCode (wordnum [51]) (catCode (wordnum a.encode) (wordnum b.encode)) := by
  simp [Formula.encode, catCode_wordnum]

theorem fc_eq (a b : Term) : wordnum (Formula.eq a b).encode =
    catCode (wordnum [48]) (catCode (wordnum a.encode) (wordnum b.encode)) := by
  simp [Formula.encode, catCode_wordnum]

theorem fc_falsum : wordnum Formula.falsum.encode = wordnum [50] := rfl

theorem tc_zero : wordnum Term.zero.encode = wordnum [49] := rfl

/-- `S t` with the code of `⊥` for the tag `2` (simp normal form after `fc_falsum`). -/
theorem tc_succ' (a : Term) : catCode (wordnum Formula.falsum.encode) (wordnum a.encode) =
    wordnum (Term.succ a).encode := by
  simp [Term.encode, Formula.encode, catCode_wordnum]

theorem tc_succ (a : Term) : wordnum (Term.succ a).encode =
    catCode (wordnum [50]) (wordnum a.encode) := by
  simp [Term.encode, catCode_wordnum]

theorem tc_add (a b : Term) : wordnum (Term.add a b).encode =
    catCode (wordnum [51]) (catCode (wordnum a.encode) (wordnum b.encode)) := by
  simp [Term.encode, catCode_wordnum]

theorem tc_mul (a b : Term) : wordnum (Term.mul a b).encode =
    catCode (wordnum [52]) (catCode (wordnum a.encode) (wordnum b.encode)) := by
  simp [Term.encode, catCode_wordnum]

/-! ### Scheme arguments -/

/-- The code of a scheme argument: the index of a variable, the code of a term or formula. -/
noncomputable def sargCode : SArg → ℕ
  | .var i => i
  | .tm t => wordnum t.encode
  | .fm f => wordnum f.encode

/-- The code of one argument read. -/
noncomputable def optA : Option (ℕ × SArg) → ℕ
  | none => 0
  | some (q, a) => pair q (sargCode a) + 1

/-- The code of the arguments read. -/
noncomputable def optAs : Option (ℕ × List SArg) → ℕ
  | none => 0
  | some (q, as) => pair q (encL (as.reverse.map sargCode)) + 1

theorem argOneP_nat (w : Bytes) (ds : List Decl) (s : UInt8) (q : ℕ) :
    argOneP.eval ![s.toNat, q, pair (wordnum w) (dsCode ds)] =
      optA (PayloadProg.argOne w ds s q) := by
  have hf : (Fn.call₂ hexFieldP (.fst (.var 2)) (.var 1) : Fn 3).eval
      ![s.toNat, q, pair (wordnum w) (dsCode ds)] = optNB (hexField w q) := by
    simp [WireProg.hexFieldP_nat]
  unfold argOne
  simp only [argOneP, Fn.eval_ite, eval_ifEq_nat, Fn.eval_add, Fn.eval_pr, Fn.eval_fst,
    Fn.eval_snd, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_call₁, Fn.eval_call₃,
    Fn.eval_var, eval_wordC_nat, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hf, fsub_nat, pi₂_pair]
  rcases hexField w q with _ | ⟨q1, e⟩
  · simp [optNB, optA]
  · simp only [optNB, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pi₁_pair, pi₂_pair,
      Option.bind_some]
    by_cases h86 : s = 86
    · subst h86
      simp only [show (86 : UInt8).toNat = 86 from rfl, ↓reduceIte, WireProg.numfieldP_nat]
      rcases numfield e with _ | n <;> simp [optN, optA, sargCode]
    · have h86' : s.toNat ≠ 86 := fun h => h86 (UInt8.toNat_inj.mp (by rw [h]; rfl))
      simp only [h86', h86, ↓reduceIte, readSynAll]
      by_cases h84 : s = 84
      · subst h84
        simp only [show (84 : UInt8).toNat = 84 from rfl, ↓reduceIte,
          ReadProg.readTermAllP_nat]
        rcases readTermAll e ds with _ | t
        · simp [optW, optA]
        · by_cases ht : t.ordinary <;> simp [optW, optA, sargCode, SubstProg.tordP_nat, ht]
      · have h84' : s.toNat ≠ 84 := fun h => h84 (UInt8.toNat_inj.mp (by rw [h]; rfl))
        simp only [h84', h84, ↓reduceIte]
        by_cases h70 : s = 70
        · subst h70
          simp only [show (70 : UInt8).toNat = 70 from rfl, ↓reduceIte,
            ReadProg.readFormulaAllP_nat]
          rcases readFormulaAll e ds with _ | f
          · simp [optW, optA]
          · by_cases hf : f.ordinary <;> simp [optW, optA, sargCode, SubstProg.fordP_nat, hf]
        · have h70' : s.toNat ≠ 70 := fun h => h70 (UInt8.toNat_inj.mp (by rw [h]; rfl))
          simp [h70', h70, optA]

theorem argsG_nat (w : Bytes) (ds : List Decl) (sig : Bytes) (q : ℕ) :
    ∀ j ≤ sig.length,
      argsG.eval ![j, pair (wordnum sig) (pair q (pair (wordnum w) (dsCode ds)))] =
        optAs (Payload.readSArgs w ds (sig.take j) q)
  | 0, _ => by simp [argsG, optAs, Payload.readSArgs, encL]
  | j + 1, hj => by
    have ih : (Fn.prec (.add (.pr (.fst (.snd (.var 0))) .zero) .one) argsStep).eval
        ![j, pair (wordnum sig) (pair q (pair (wordnum w) (dsCode ds)))] =
        optAs (Payload.readSArgs w ds (sig.take j) q) := argsG_nat w ds sig q j (by omega)
    have hb : ∀ y, (byteAt (.fst (.var 2)) (.var 1) : Fn 3).eval
        ![y, j, pair (wordnum sig) (pair q (pair (wordnum w) (dsCode ds)))] =
        (sig[j]'(by omega)).toNat := fun y =>
      WireProg.byteAt_nat sig (by omega) _ _ _ (by simp) (by simp)
    rw [argsG, Fn.eval_prec_succ, ih, List.take_succ_eq_append_getElem (by omega),
      readSArgs_snoc]
    rcases Payload.readSArgs w ds (sig.take j) q with _ | ⟨q1, as⟩
    · simp [argsStep, optAs]
    · have ha := argOneP_nat w ds (sig[j]'(by omega)) q1
      simp only [argsStep, Fn.eval_ite, Fn.eval_add, Fn.eval_pr, Fn.eval_fst, Fn.eval_snd,
        Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_call₃, Fn.eval_var, pushP, hb,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, optAs,
        Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pi₁_pair, pi₂_pair, fsub_nat,
        Option.bind_some, ha]
      rcases argOne w ds (sig[j]'(by omega)) q1 with _ | ⟨q2, a⟩
      · simp [optA]
      · simp [optA, encL]

theorem argsP_nat (w : Bytes) (ds : List Decl) (sig : Bytes) (q : ℕ) :
    argsP.eval ![wordnum sig, q, pair (wordnum w) (dsCode ds)] =
      optAs (Payload.readSArgs w ds sig q) := by
  have h := argsG_nat w ds sig q sig.length le_rfl
  rw [List.take_length] at h
  simpa [argsP, wlen_wordnum] using h

/-! ### The schemes -/

theorem argI_nat (i : ℕ) (l : List ℕ) (j : ℕ) : (argI i).eval ![j, encL l] = l.getD i 0 := by
  simp [argI, TableProg.nthP_getD]

theorem sargs_two {args : List SArg} {s0 s1 : UInt8} (h : args.map SArg.sortB = [s0, s1]) :
    ∃ a0 a1, args = [a0, a1] ∧ a0.sortB = s0 ∧ a1.sortB = s1 := by
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, args⟩⟩⟩
  · simp at h
  · simp at h
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact ⟨a0, a1, rfl, h⟩
  · simp at h

theorem optW_ite {α : Type} (enc : α → Bytes) (c : Prop) [Decidable c] (x : α) :
    optW enc (if c then none else some x) = if c then 0 else wordnum (enc x) + 1 := by
  split <;> rfl

theorem ite_bool_false (b : Bool) (x y : ℕ) :
    (if b = false then x else y) = if b = true then y else x := by
  cases b <;> rfl

set_option maxHeartbeats 1000000 in
-- fourteen cases, each a normalization of codes
theorem schemeP_nat (j : ℕ) (args : List SArg) (sig : Bytes) (hs : schematypes[j]? = some sig)
    (ha : args.map SArg.sortB = sig) :
    schemeP.eval ![j, encL (args.map sargCode)] = optW Formula.encode (scheme j args) := by
  have hj : j < 14 := by
    by_contra h
    rw [List.getElem?_eq_none (by simp [schematypes]; omega)] at hs
    cases hs
  subst ha
  interval_cases j <;>
    simp only [schematypes, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hs <;>
    (rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, args⟩⟩⟩⟩⟩ <;>
      simp only [List.map_nil, List.map_cons, List.cons.injEq, and_false, List.nil_eq,
        List.cons_ne_nil] at hs) <;>
    (cases a0) <;> (try cases a1) <;> (try cases a2) <;> (try cases a3) <;>
    simp only [SArg.sortB] at hs <;> (try exact absurd hs (by decide)) <;>
    simp only [schemeP, argI_nat, eval_ifEq_nat, sargCode, List.map_cons, List.map_nil,
      Fn.eval_add, Fn.eval_one, Fn.eval_ite, Fn.eval_zero, eval_impC, eval_genC, eval_negC,
      eval_eqC, eval_succC, eval_addC, eval_mulC, eval_zeroC, eval_subC,
      eval_lconjC, Fn.eval_call₁, Fn.eval_call₂,
      List.getD_cons_zero, List.getD_cons_succ] <;>
    simp (config := { decide := true }) only [SubstProg.ffreesP_nat, ← fc_imp,
      ← fc_eq, ← fc_falsum, tc_succ', ← tc_zero, ← tc_add, ← tc_mul, SubstProg.generalP_nat,
      SubstProg.fsubstP_nat, varCodeP_nat] <;>
    unfold scheme <;> simp only [optW_ite] <;>
    simp only [optW, b2n, Formula.neg, Formula.lconj] <;> simp_all [ite_bool_false]

/-! ### Signatures and states -/

theorem sigsFrom_nat : ∀ (l : List Bytes) (n j : ℕ), n ≤ j →
    (sigsFrom l n).eval ![j] = ((l[j - n]?).map wordnum).getD 0
  | [], n, j, _ => by simp [sigsFrom]
  | s :: ss, n, j, h => by
    simp only [sigsFrom, eval_ifEq_nat, Fn.eval_var, Matrix.cons_val_zero, eval_wordC_nat]
    by_cases hj : j = n
    · subst hj
      simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hj), sigsFrom_nat ss (n + 1) j (by omega),
        show j - n = (j - (n + 1)) + 1 by omega]
      simp

theorem sigOfP_nat (j : ℕ) : sigOfP.eval ![j] = ((schematypes[j]?).map wordnum).getD 0 := by
  have h := sigsFrom_nat schematypes 0 j (Nat.zero_le _)
  rw [Nat.sub_zero] at h
  exact h

/-- A byte of a signature that is neither `F` nor `T`. -/
def badB (c : UInt8) : Bool := c ≠ 70 && c ≠ 84

theorem sigBadG_nat (u : Bytes) : ∀ j ≤ u.length,
    sigBadG.eval ![j, wordnum u] = b2n ((u.take j).any badB)
  | 0, _ => by simp [sigBadG]
  | j + 1, hj => by
    have ih := sigBadG_nat u j (by omega)
    have hb : ∀ y, (byteAt (.var 2) (.var 1) : Fn 3).eval ![y, j, wordnum u] = (u[j]).toNat :=
      fun y => WireProg.byteAt_nat u (i := j) (by omega) (.var 2) (.var 1) _ (by simp) (by simp)
    rw [sigBadG, Fn.eval_prec_succ]
    rw [sigBadG] at ih
    simp only [Fn.eval_ite, Fn.eval_one, eval_ifEq_nat, Fn.eval_zero]
    rw [ih, hb, List.take_succ_eq_append_getElem (by omega), List.any_append]
    have h70 : (u[j]).toNat = 70 ↔ u[j] = 70 := ⟨fun e => UInt8.toNat_inj.mp e, fun e => by
      rw [e]; rfl⟩
    have h84 : (u[j]).toNat = 84 ↔ u[j] = 84 := ⟨fun e => UInt8.toNat_inj.mp e, fun e => by
      rw [e]; rfl⟩
    by_cases ha : (u.take j).any badB <;> simp only [ha, b2n] <;>
      by_cases c70 : u[j] = 70 <;> by_cases c84 : u[j] = 84 <;>
      simp_all [badB]

theorem sigBadP_nat (u : Bytes) : sigBadP.eval ![wordnum u] = b2n (u.any badB) := by
  have h := sigBadG_nat u u.length le_rfl
  rw [List.take_length] at h
  simpa [sigBadP, wlen_wordnum] using h

/-! ### The packed state -/

/-- The code of a line. -/
noncomputable def fcode (f : Formula) : ℕ := wordnum f.encode

/-- **The packed state** of the records loop: position, declarations and lines, the lists
reversed with their lengths. -/
noncomputable def stC (ds : List Decl) (ls : List Formula) (p : ℕ) : ℕ :=
  pair p (pair ds.length (pair (encL (ds.reverse.map declCode))
    (pair ls.length (encL (ls.reverse.map fcode)))))

theorem revP_rev (l : List ℕ) : revP.eval ![l.length, encL l.reverse] = encL l := by
  have h := ReadProg.revP_nat l.reverse
  rwa [List.length_reverse, List.reverse_reverse] at h

section State

variable (ds : List Decl) (ls : List Formula) (p a : ℕ)

theorem sP_nat : sP.eval ![stC ds ls p, a] = p := by simp [sP, stC]
theorem sND_nat : sND.eval ![stC ds ls p, a] = ds.length := by simp [sND, stC]
theorem sRD_nat : sRD.eval ![stC ds ls p, a] = encL (ds.reverse.map declCode) := by
  simp [sRD, stC]
theorem sNL_nat : sNL.eval ![stC ds ls p, a] = ls.length := by simp [sNL, stC]
theorem sRL_nat : sRL.eval ![stC ds ls p, a] = encL (ls.reverse.map fcode) := by
  simp [sRL, stC]
theorem sFD_nat : sFD.eval ![stC ds ls p, a] = dsCode ds := by
  simp only [sFD, Fn.eval_call₂, sND_nat, sRD_nat, dsCode]
  simpa using revP_rev (ds.map declCode)
theorem sFL_nat : sFL.eval ![stC ds ls p, a] = encL (ls.map fcode) := by
  simp only [sFL, Fn.eval_call₂, sNL_nat, sRL_nat]
  simpa using revP_rev (ls.map fcode)

end State

/-! ### Declarations -/

theorem synR_nat (ds : List Decl) (body sig : Bytes) (sort : UInt8) {v : Fin 2 → ℕ}
    {sc bd sg fd : Fn 2} (hsc : sc.eval v = sort.toNat) (hbd : bd.eval v = wordnum body)
    (hsg : sg.eval v = wordnum sig) (hfd : fd.eval v = dsCode ds) :
    (ifEq sc 84 (tagRes 0 (.call₃ readTermAllP bd fd sg))
      (ifEq sc 70 (tagRes 1 (.call₃ readFormulaAllP bd fd sg)) .zero)).eval v =
      optS (readSynAll body sort ds sig) := by
  simp only [eval_ifEq_nat, tagRes, Fn.eval_ite, Fn.eval_call₃, Fn.eval_add, Fn.eval_pr,
    Fn.eval_sub, Fn.eval_one, Fn.eval_zero, eval_num_nat, hsc, hbd, hsg, hfd,
    ReadProg.readTermAllP_nat, ReadProg.readFormulaAllP_nat, fsub_nat]
  unfold readSynAll
  by_cases h1 : sort = 84
  · subst h1
    simp only [show (84 : UInt8).toNat = 84 from rfl, ↓reduceIte]
    rcases readTermAll body ds sig with _ | t <;> simp [optW, optS, SubstProg.synCode]
  · have h1' : sort.toNat ≠ 84 := fun h => h1 (UInt8.toNat_inj.mp (by rw [h]; rfl))
    by_cases h2 : sort = 70
    · subst h2
      simp only [show (70 : UInt8).toNat = 70 from rfl, ↓reduceIte]
      rcases readFormulaAll body ds sig with _ | g <;> simp [optW, optS, SubstProg.synCode]
    · have h2' : sort.toNat ≠ 70 := fun h => h2 (UInt8.toNat_inj.mp (by rw [h]; rfl))
      simp [h1, h2, h1', h2', optS]

/-- The code of a record result for the declarations. -/
noncomputable def optD (ls : List Formula) : Option (List Decl × ℕ) → ℕ
  | none => 0
  | some (ds', q) => stC ds' ls q + 1

theorem recDP_nat (w : Bytes) (ds : List Decl) (ls : List Formula) (p : ℕ) :
    recDP.eval ![stC ds ls p, wordnum w] = optD ls (recD w ds p) := by
  unfold recD
  by_cases hp : p + 1 < w.length
  swap
  · have hc : w[p + 1]? = none := List.getElem?_eq_none (by omega)
    simp [recDP, eval_ltP_nat, sP_nat, wlen_wordnum, hp, optD]
  have hc : w[p + 1]? = some (w[p + 1]) := List.getElem?_eq_getElem hp
  have hsc : dSc.eval ![stC ds ls p, wordnum w] = (w[p + 1]).toNat :=
    WireProg.byteAt_nat w hp (.var 1) (.add sP .one) _ (by simp) (by simp [sP_nat])
  have hlt : (ltP (.add sP .one) (.len (.var 1)) : Fn 2).eval ![stC ds ls p, wordnum w] = 1 := by
    simp [eval_ltP_nat, sP_nat, wlen_wordnum, hp]
  have h1 : dH1.eval ![stC ds ls p, wordnum w] = optNB (hexField w (p + 2)) := by
    simp [dH1, sP_nat, WireProg.hexFieldP_nat]
  simp only [hc, Option.bind_some]
  rcases hh1 : hexField w (p + 2) with _ | ⟨q1, sig⟩
  · rw [hh1] at h1
    simp only [recDP, Fn.eval_ite, hlt, h1, optNB, Nat.one_ne_zero, ↓reduceIte, Fn.eval_zero]
    split_ifs <;> rfl
  rw [hh1] at h1
  have hsg : dSig.eval ![stC ds ls p, wordnum w] = wordnum sig := by
    simp [dSig, h1, optNB]
  have hbad : (Fn.call₁ sigBadP dSig : Fn 2).eval ![stC ds ls p, wordnum w] =
      b2n (sig.any badB) := by
    simp [hsg, sigBadP_nat]
  simp only [Option.bind_some]
  by_cases hb : sig.any badB
  · have hb' : sig.any (fun c => c ≠ 70 && c ≠ 84) = true := by simpa [badB] using hb
    simp only [recDP, Fn.eval_ite, hlt, h1, hbad, hb, b2n, optNB,
      Nat.add_one_ne_zero, ↓reduceIte, Fn.eval_zero, hb']
    split_ifs <;> rfl
  have hb' : sig.any (fun c => c ≠ 70 && c ≠ 84) = false := by simpa [badB] using hb
  have h2 : dH2.eval ![stC ds ls p, wordnum w] = optNB (hexField w q1) := by
    simp [dH2, h1, optNB, WireProg.hexFieldP_nat]
  rcases hh2 : hexField w q1 with _ | ⟨q2, body⟩
  · rw [hh2] at h2
    simp only [recDP, Fn.eval_ite, hlt, h1, hbad, hb, h2, b2n, optNB,
      Nat.add_one_ne_zero, ↓reduceIte, Fn.eval_zero, hb', Bool.false_eq_true]
    split_ifs <;> rfl
  rw [hh2] at h2
  have hbd : dBody.eval ![stC ds ls p, wordnum w] = wordnum body := by
    simp [dBody, h2, optNB]
  have hr : dR.eval ![stC ds ls p, wordnum w] = optS (readSynAll body (w[p + 1]) ds sig) :=
    synR_nat ds body sig _ hsc hbd hsg (sFD_nat ds ls p _)
  have hq2 : (Fn.fst (.sub dH2 .one) : Fn 2).eval ![stC ds ls p, wordnum w] = q2 := by
    simp [h2, optNB]
  simp only [recDP, Fn.eval_ite, hlt, h1, hbad, hb, h2, hr, b2n, optNB,
    Nat.add_one_ne_zero, ↓reduceIte, Fn.eval_zero, hb', Bool.false_eq_true, Option.bind_some]
  by_cases hs : w[p + 1] ≠ 70 ∧ w[p + 1] ≠ 84
  · have : readSynAll body (w[p + 1]) ds sig = none := by
      unfold readSynAll
      simp [hs.1, hs.2]
    simp [this, optS, hs, optD]
  simp only [hs, ↓reduceIte]
  rcases hsy : readSynAll body (w[p + 1]) ds sig with _ | t
  · rw [hsy] at hr
    simp [optS, optD]
  · rw [hsy] at hr
    simp only [optS, Nat.add_one_ne_zero, ↓reduceIte, newSt, pushP, Fn.eval_add, Fn.eval_pr,
      Fn.eval_sub, Fn.eval_one, fsub_nat, Nat.add_sub_cancel, Fn.eval_fst, h2, optNB, pi₁_pair,
      sND_nat, sRD_nat, sNL_nat, sRL_nat, hsc, hsg, hr, Option.map_some, optD]
    simp [stC, declCode, encL]

/-! ### Lines, restated -/

/-- The formula field of a line record at `q`, read and tested by `c`. -/
def tailR (w : Bytes) (ds : List Decl) (ls : List Formula) (q : ℕ) (c : Formula → Bool) :
    Option (List Formula × ℕ) :=
  (hexField w q).bind fun u => (readFormulaAll u.2 ds).bind fun actual =>
    if c actual = true ∧ actual.ordinary = true then some (ls ++ [actual], u.1) else none

/-- The head of a line record: the position of its formula field and the test of the
formula. -/
def head (w : Bytes) (ds : List Decl) (ls : List Formula) (kind : UInt8) (j h q : ℕ) :
    Option (ℕ × (Formula → Bool)) :=
  if kind = 65 then
    (schematypes[j]?).bind fun sig =>
      if sig.length ≠ h then none
      else (Payload.readSArgs w ds sig q).bind fun x =>
        (scheme j x.2).map fun e => (x.1, fun a => decide (a = e))
  else if kind = 77 then
    match ls[j]?, ls[h]? with
    | some lj, some lh => some (q, fun a => decide (lj = .imp lh a))
    | _, _ => none
  else if kind = 71 then (ls[j]?).map fun l => (q, fun a => decide (a = l.general h))
  else none

theorem tailR_false (w : Bytes) (ds : List Decl) (ls : List Formula) (q : ℕ)
    {c : Formula → Bool} (hc : ∀ a, c a = false) : tailR w ds ls q c = none := by
  unfold tailR
  rcases hexField w q with _ | ⟨q', u⟩
  · rfl
  · simp only [Option.bind_some]
    rcases readFormulaAll u ds with _ | a
    · rfl
    · simp [hc]

/-- **A line record through its head.** -/
theorem recL_eq (w : Bytes) (ds : List Decl) (ls : List Formula) (p : ℕ) (kind : UInt8) :
    recL w ds ls p kind = (numField w (p + 1)).bind fun x => (numField w x.1).bind fun y =>
      (head w ds ls kind x.2 y.2 y.1).bind fun z => tailR w ds ls z.1 z.2 := by
  have tl : ∀ q e, ((hexField w q).bind fun u => (readFormulaAll u.2 ds).bind fun actual =>
      if actual = e ∧ actual.ordinary = true then some (ls ++ [actual], u.1) else none) =
      tailR w ds ls q (fun a => decide (a = e)) := by
    intro q e
    simp only [tailR, decide_eq_true_eq]
  unfold recL expect head
  rcases numField w (p + 1) with _ | ⟨q, j⟩
  · rfl
  simp only [Option.bind_some]
  rcases numField w q with _ | ⟨q2, hh⟩
  · rfl
  simp only [Option.bind_some]
  by_cases h65 : kind = 65
  · simp only [h65, ↓reduceIte]
    rcases schematypes[j]? with _ | sig
    · rfl
    simp only [Option.bind_some]
    split_ifs
    · rfl
    rcases Payload.readSArgs w ds sig q2 with _ | ⟨q3, args⟩
    · rfl
    simp only [Option.bind_some]
    rcases scheme j args with _ | e
    · rfl
    simp only [Option.map_some, Option.bind_some]
    exact tl q3 e
  simp only [h65, ↓reduceIte]
  by_cases h77 : kind = 77
  · simp only [h77, ↓reduceIte]
    rcases ls[j]? with _ | imp'
    · rfl
    rcases ls[hh]? with _ | prem
    · rfl
    simp only [Option.bind_some]
    cases imp' with
    | imp a b =>
      simp only
      by_cases hab : a = prem
      · subst hab
        simp only [↓reduceIte, Option.bind_some, tl]
        congr 1
        funext x
        simp only [Formula.imp.injEq, true_and, decide_eq_decide]
        exact eq_comm
      · simp only [hab, ↓reduceIte, Option.bind_none]
        exact (tailR_false w ds ls q2 fun x => by simp [hab]).symm
    | _ => exact (tailR_false w ds ls q2 fun x => by simp).symm
  simp only [h77, ↓reduceIte]
  by_cases h71 : kind = 71
  · simp only [h71, ↓reduceIte]
    rcases ls[j]? with _ | l
    · rfl
    simp only [Option.map_some, Option.bind_some]
    exact tl q2 _
  simp [h71]

/-! ### Lines -/

/-- The code of a record result for the lines. -/
noncomputable def optL (ds : List Decl) : Option (List Formula × ℕ) → ℕ
  | none => 0
  | some (ls', q) => stC ds ls' q + 1

theorem fcode_inj {a b : Formula} : wordnum a.encode = wordnum b.encode ↔ a = b :=
  ⟨fun h => Syn.fencode_injective (wordnum_injective h), fun h => h ▸ rfl⟩

theorem lTail_nat (w : Bytes) (ds : List Decl) (ls : List Formula) (p : ℕ) {qe : ℕ}
    {c : Formula → Bool}
    (hqe : (ifEq lKind 65 (.fst (.sub lAr .one)) lQ2).eval ![stC ds ls p, wordnum w] = qe)
    (hchk : ∀ act : Formula, lAct.eval ![stC ds ls p, wordnum w] = wordnum act.encode →
      lChk.eval ![stC ds ls p, wordnum w] = b2n (c act)) :
    lTail.eval ![stC ds ls p, wordnum w] = optL ds (tailR w ds ls qe c) := by
  have hf : lHf.eval ![stC ds ls p, wordnum w] = optNB (hexField w qe) := by
    simp only [lHf, Fn.eval_call₂, Fn.eval_var, Matrix.cons_val_one, Matrix.cons_val_zero, hqe]
    exact WireProg.hexFieldP_nat w qe
  unfold tailR
  rcases hh : hexField w qe with _ | ⟨q4, eb⟩
  · rw [hh] at hf
    simp [lTail, hf, optNB, optL]
  rw [hh] at hf
  have hra : lRa.eval ![stC ds ls p, wordnum w] = optW Formula.encode (readFormulaAll eb ds) := by
    simp only [lRa, Fn.eval_call₃, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, hf, optNB, fsub_nat,
      Nat.add_sub_cancel, pi₂_pair, sFD_nat, eval_wordC_nat, ReadProg.readFormulaAllP_nat]
  simp only [Option.bind_some]
  rcases hr : readFormulaAll eb ds with _ | act
  · rw [hr] at hra
    simp [lTail, hf, hra, optNB, optW, optL]
  rw [hr] at hra
  have hact : lAct.eval ![stC ds ls p, wordnum w] = wordnum act.encode := by
    simp [lAct, hra, optW]
  have hc := hchk act hact
  simp only [lTail, Fn.eval_ite, Fn.eval_mul, Fn.eval_call₁, hf, hra, hc, hact, optNB, optW,
    Nat.add_one_ne_zero, ↓reduceIte, SubstProg.fordP_nat, Fn.eval_zero, Option.bind_some]
  have hns : (newSt (.fst (.sub lHf .one)) sND sRD (.add sNL .one) (pushP lAct sRL) : Fn 2).eval
      ![stC ds ls p, wordnum w] = stC ds (ls ++ [act]) q4 + 1 := by
    simp only [newSt, pushP, Fn.eval_add, Fn.eval_pr, Fn.eval_fst, Fn.eval_sub, Fn.eval_one, hf,
      optNB, sND_nat, sRD_nat, sNL_nat, sRL_nat, hact]
    simp [stC, fcode, encL]
  rw [hns]
  by_cases h1 : c act = true <;> by_cases h2 : act.ordinary = true <;> simp [h1, h2, b2n, optL]

theorem lN1_nat (w : Bytes) (ds : List Decl) (ls : List Formula) (p : ℕ) :
    lN1.eval ![stC ds ls p, wordnum w] = optNN (numField w (p + 1)) := by
  simp [lN1, sP_nat, WireProg.numFieldP_nat]

theorem lN2_nat (w : Bytes) (ds : List Decl) (ls : List Formula) (p q j : ℕ)
    (h : numField w (p + 1) = some (q, j)) :
    lN2.eval ![stC ds ls p, wordnum w] = optNN (numField w q) := by
  simp [lN2, lN1_nat, h, optNN, WireProg.numFieldP_nat]

set_option maxHeartbeats 1000000 in
-- the four kinds of line records
theorem recLP_nat (w : Bytes) (ds : List Decl) (ls : List Formula) (p : ℕ) {kind : UInt8}
    (hk : w[p]? = some kind) :
    recLP.eval ![stC ds ls p, wordnum w] = optL ds (recL w ds ls p kind) := by
  have hp : p < w.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hk
    cases hk
  have hkw : w[p] = kind := by
    rw [List.getElem?_eq_getElem hp] at hk
    exact Option.some.inj hk
  have hK : lKind.eval ![stC ds ls p, wordnum w] = kind.toNat := by
    rw [← hkw]
    exact WireProg.byteAt_nat w hp (.var 1) sP _ (by simp) (by simp [sP_nat])
  rw [recL_eq]
  have h1 := lN1_nat w ds ls p
  rcases hn1 : numField w (p + 1) with _ | ⟨q1, j⟩
  · rw [hn1] at h1
    simp [recLP, h1, optNN, optL]
  have h2 := lN2_nat w ds ls p q1 j hn1
  rw [hn1] at h1
  have hJ : lJ.eval ![stC ds ls p, wordnum w] = j := by simp [lJ, h1, optNN]
  simp only [Option.bind_some]
  rcases hn2 : numField w q1 with _ | ⟨q2, hh⟩
  · rw [hn2] at h2
    simp [recLP, h1, h2, optNN, optL]
  rw [hn2] at h2
  have hQ2 : lQ2.eval ![stC ds ls p, wordnum w] = q2 := by simp [lQ2, h2, optNN]
  have hH : lH.eval ![stC ds ls p, wordnum w] = hh := by simp [lH, h2, optNN]
  have hpre : recLP.eval ![stC ds ls p, wordnum w] =
      if lHead.eval ![stC ds ls p, wordnum w] = 0 then 0
      else lTail.eval ![stC ds ls p, wordnum w] := by
    simp [recLP, h1, h2, optNN]
  simp only [Option.bind_some]
  rw [hpre]
  unfold head
  by_cases h65 : kind = 65
  · rw [ite_eq_left h65]
    have hK' : lKind.eval ![stC ds ls p, wordnum w] = 65 := by rw [hK, h65]; rfl
    have hSig : lSig.eval ![stC ds ls p, wordnum w] = ((schematypes[j]?).map wordnum).getD 0 := by
      simp only [lSig, Fn.eval_call₁, hJ, sigOfP_nat]
    rcases hs : schematypes[j]? with _ | sig
    · rw [hs] at hSig
      have hd : lHead.eval ![stC ds ls p, wordnum w] = 0 := by
        simp [lHead, eval_ifEq_nat, hK', hSig]
      simp [hd, optL]
    rw [hs] at hSig
    simp only [Option.map_some, Option.getD_some] at hSig
    simp only [Option.bind_some]
    have hw0 : wordnum sig ≠ 0 := by have := one_le_wordnum sig; omega
    by_cases hlen : sig.length = hh
    swap
    · have hd : lHead.eval ![stC ds ls p, wordnum w] = 0 := by
        simp [lHead, eval_ifEq_nat, eval_ifEq₂_nat, hK', hSig, wlen_wordnum, hH, hlen]
      simp [hd, hlen, optL]
    simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte]
    have hAr : lAr.eval ![stC ds ls p, wordnum w] = optAs (Payload.readSArgs w ds sig q2) := by
      simp only [lAr, Fn.eval_call₃, Fn.eval_pr, Fn.eval_var, Matrix.cons_val_one,
        Matrix.cons_val_zero, hSig, hQ2, sFD_nat]
      exact argsP_nat w ds sig q2
    rcases hra : Payload.readSArgs w ds sig q2 with _ | ⟨q3, args⟩
    · rw [hra] at hAr
      have hd : lHead.eval ![stC ds ls p, wordnum w] = 0 := by
        simp [lHead, eval_ifEq_nat, eval_ifEq₂_nat, hK', hSig, wlen_wordnum, hH, hlen, hAr, optAs]
      simp [hd, optL]
    rw [hra] at hAr
    simp only [Option.bind_some]
    have hsorts := readSArgs_sorts w ds sig q2 q3 args hra
    have hlenA : args.length = hh := by rw [← hlen, ← hsorts, List.length_map]
    have hSr : lSr.eval ![stC ds ls p, wordnum w] = optW Formula.encode (scheme j args) := by
      simp only [lSr, Fn.eval_call₂, hJ, hH, Fn.eval_snd, Fn.eval_sub, Fn.eval_one, hAr, optAs,
        fsub_nat, Nat.add_sub_cancel, pi₂_pair]
      rw [← hlenA, show args.length = (args.reverse.map sargCode).length by simp,
        ReadProg.revP_nat, List.map_reverse, List.reverse_reverse]
      exact schemeP_nat j args sig hs hsorts
    rcases hsc : scheme j args with _ | e
    · rw [hsc] at hSr
      have hd : lHead.eval ![stC ds ls p, wordnum w] = 0 := by
        simp [lHead, eval_ifEq_nat, eval_ifEq₂_nat, hK', hSig, wlen_wordnum, hH, hlen, hAr, hSr,
          optAs, optW]
      simp [hd, optL]
    rw [hsc] at hSr
    simp only [Option.map_some, Option.bind_some]
    have hd : lHead.eval ![stC ds ls p, wordnum w] ≠ 0 := by
      simp [lHead, eval_ifEq_nat, eval_ifEq₂_nat, hK', hSig, wlen_wordnum, hH, hlen, hAr, hSr,
        optAs, optW, hw0]
    simp only [hd, ↓reduceIte]
    apply lTail_nat
    · simp [eval_ifEq_nat, hK', hAr, optAs]
    · intro act hact
      by_cases he : act = e <;>
        simp [lChk, eval_ifEq_nat, eval_ifEq₂_nat, hK', hact, hSr, optW, fcode_inj, he]
  have h65' : kind.toNat ≠ 65 := fun e => h65 (UInt8.toNat_inj.mp (by rw [e]; rfl))
  have hqe : (ifEq lKind 65 (.fst (.sub lAr .one)) lQ2).eval ![stC ds ls p, wordnum w] = q2 := by
    simp [eval_ifEq_nat, hK, h65', hQ2]
  rw [ite_eq_right h65]
  have hLj : lLj.eval ![stC ds ls p, wordnum w] = (ls.map fcode).getD j 0 := by
    simp only [lLj, Fn.eval_call₂, hJ, sFL_nat, TableProg.nthP_getD]
  have hLh : lLh.eval ![stC ds ls p, wordnum w] = (ls.map fcode).getD hh 0 := by
    simp only [lLh, Fn.eval_call₂, hH, sFL_nat, TableProg.nthP_getD]
  by_cases h77 : kind = 77
  · rw [ite_eq_left h77]
    have hK' : lKind.eval ![stC ds ls p, wordnum w] = 77 := by rw [hK, h77]; rfl
    rcases hj : ls[j]? with _ | lj
    · have hjl : ¬ j < ls.length := fun h => by rw [List.getElem?_eq_getElem h] at hj; cases hj
      have hd : lHead.eval ![stC ds ls p, wordnum w] = 0 := by
        simp [lHead, eval_ifEq_nat, eval_ltP_nat, hK', hJ, hH, sNL_nat, hjl]
      simp [hd, optL]
    rcases hhh : ls[hh]? with _ | lh
    · have hhl : ¬ hh < ls.length := fun h => by rw [List.getElem?_eq_getElem h] at hhh; cases hhh
      have hd : lHead.eval ![stC ds ls p, wordnum w] = 0 := by
        simp [lHead, eval_ifEq_nat, eval_ltP_nat, hK', hJ, hH, sNL_nat, hhl]
      simp [hd, optL]
    have hjl : j < ls.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    have hhl : hh < ls.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hhh; cases hhh
    have hd : lHead.eval ![stC ds ls p, wordnum w] ≠ 0 := by
      simp [lHead, eval_ifEq_nat, eval_ltP_nat, hK', hJ, hH, sNL_nat, hjl, hhl]
    simp only [hd, ↓reduceIte, Option.bind_some]
    apply lTail_nat _ _ _ _ hqe
    intro act hact
    have e1 : (ls.map fcode).getD j 0 = wordnum lj.encode := by simp [hj, fcode]
    have e2 : (ls.map fcode).getD hh 0 = wordnum lh.encode := by simp [hhh, fcode]
    rw [e1] at hLj
    rw [e2] at hLh
    by_cases he : lj = lh.imp act <;>
      simp only [lChk, eval_ifEq_nat, eval_ifEq₂_nat, hK', hact, hLj, hLh, eval_impC, ← fc_imp,
        fcode_inj, he, Fn.eval_one, Fn.eval_zero, b2n] <;> simp
  have h77' : kind.toNat ≠ 77 := fun e => h77 (UInt8.toNat_inj.mp (by rw [e]; rfl))
  rw [ite_eq_right h77]
  by_cases h71 : kind = 71
  · rw [ite_eq_left h71]
    have hK' : lKind.eval ![stC ds ls p, wordnum w] = 71 := by rw [hK, h71]; rfl
    rcases hj : ls[j]? with _ | lj
    · have hjl : ¬ j < ls.length := fun h => by rw [List.getElem?_eq_getElem h] at hj; cases hj
      have hd : lHead.eval ![stC ds ls p, wordnum w] = 0 := by
        simp [lHead, eval_ifEq_nat, eval_ltP_nat, hK', hJ, sNL_nat, hjl]
      simp [hd, optL]
    have hjl : j < ls.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    have hd : lHead.eval ![stC ds ls p, wordnum w] ≠ 0 := by
      simp [lHead, eval_ifEq_nat, eval_ltP_nat, hK', hJ, sNL_nat, hjl]
    simp only [hd, ↓reduceIte, Option.map_some, Option.bind_some]
    apply lTail_nat _ _ _ _ hqe
    intro act hact
    have e1 : (ls.map fcode).getD j 0 = wordnum lj.encode := by simp [hj, fcode]
    rw [e1] at hLj
    by_cases he : act = lj.general hh <;>
      simp [lChk, eval_ifEq_nat, eval_ifEq₂_nat, hK', hact, hLj, hH, SubstProg.generalP_nat,
        fcode_inj, he]
  have h71' : kind.toNat ≠ 71 := fun e => h71 (UInt8.toNat_inj.mp (by rw [e]; rfl))
  have hd : lHead.eval ![stC ds ls p, wordnum w] = 0 := by
    simp [lHead, eval_ifEq_nat, hK, h65', h77', h71']
  rw [ite_eq_right h71]
  simp [hd, optL]

/-! ### The loop -/

/-- A state of the records loop: declarations, lines and position; `none` on failure. -/
abbrev LState := Option (List Decl × List Formula × ℕ)

/-- The code of a loop state. -/
noncomputable def stO : LState → ℕ
  | none => 0
  | some (ds, ls, p) => stC ds ls p + 1

/-- One step of the records loop, restated: a state at the end of the word is final. -/
def stepS (w : Bytes) : LState → LState
  | none => none
  | some (ds, ls, p) =>
    match w[p]? with
    | none => some (ds, ls, p)
    | some kind =>
      if kind = 68 then (recD w ds p).map fun r => (r.1, ls, r.2)
      else (recL w ds ls p kind).map fun r => (ds, r.1, r.2)

theorem stepS_none (w : Bytes) : ∀ n, (stepS w)^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact stepS_none w n

theorem stepS_fix (w : Bytes) (ds : List Decl) (ls : List Formula) {p : ℕ} (hp : w.length ≤ p) :
    ∀ n, (stepS w)^[n] (some (ds, ls, p)) = some (ds, ls, p)
  | 0 => rfl
  | n + 1 => by
    have h : stepS w (some (ds, ls, p)) = some (ds, ls, p) := by
      simp [stepS, List.getElem?_eq_none hp]
    rw [Function.iterate_succ_apply, h]
    exact stepS_fix w ds ls hp n

/-- **The records loop as an iteration** of its step. -/
theorem lines_iter (w : Bytes) : ∀ (n : ℕ) (ds : List Decl) (ls : List Formula) (p : ℕ),
    Payload.lines w (n + 1) ds ls p = ((stepS w)^[n] (some (ds, ls, p))).bind
      fun s => if w.length ≤ s.2.2 then some s.2.1 else none
  | 0, ds, ls, p => by
    rw [lines_succ]
    rcases hw : w[p]? with _ | kind
    · have : w.length ≤ p := List.getElem?_eq_none_iff.mp hw
      simp [this]
    · have : ¬ w.length ≤ p := fun h => by rw [List.getElem?_eq_none h] at hw; cases hw
      simp only [Function.iterate_zero, id, Option.bind_some, this, ↓reduceIte]
      split_ifs
      · rcases recD w ds p with _ | _ <;> rfl
      · rcases recL w ds ls p kind with _ | _ <;> rfl
  | n + 1, ds, ls, p => by
    rw [lines_succ, Function.iterate_succ_apply]
    rcases hw : w[p]? with _ | kind
    · have hp : w.length ≤ p := List.getElem?_eq_none_iff.mp hw
      have h : stepS w (some (ds, ls, p)) = some (ds, ls, p) := by simp [stepS, hw]
      rw [h, stepS_fix w ds ls hp]
      simp [hp]
    · have h : stepS w (some (ds, ls, p)) = if kind = 68 then
          (recD w ds p).map (fun r => (r.1, ls, r.2))
          else (recL w ds ls p kind).map (fun r => (ds, r.1, r.2)) := by
        simp [stepS, hw]
      rw [h]
      dsimp only
      split_ifs
      · rcases recD w ds p with _ | ⟨ds', q⟩
        · simp [stepS_none]
        · simp only [Option.map_some, Option.bind_some]
          exact lines_iter w n ds' ls q
      · rcases recL w ds ls p kind with _ | ⟨ls', q⟩
        · simp [stepS_none]
        · simp only [Option.map_some, Option.bind_some]
          exact lines_iter w n ds ls' q

theorem stO_mapD (ls : List Formula) (o : Option (List Decl × ℕ)) :
    stO (o.map fun r => (r.1, ls, r.2)) = optD ls o := by
  rcases o with _ | ⟨_, _⟩ <;> rfl

theorem stO_mapL (ds : List Decl) (o : Option (List Formula × ℕ)) :
    stO (o.map fun r => (ds, r.1, r.2)) = optL ds o := by
  rcases o with _ | ⟨_, _⟩ <;> rfl

theorem stepL_nat (w : Bytes) (s : LState) (i : ℕ) :
    stepL.eval ![stO s, i, wordnum w] = stO (stepS w s) := by
  rcases s with _ | ⟨ds, ls, p⟩
  · simp [stepL, stO, stepS]
  have hv0 : stO (some (ds, ls, p)) ≠ 0 := by simp [stO]
  have hs : (Fn.sub (.var 0) .one : Fn 3).eval ![stO (some (ds, ls, p)), i, wordnum w] =
      stC ds ls p := by simp [stO]
  have hp1 : π₁ (stC ds ls p) = p := by simp [stC]
  have hpre : stepL.eval ![stO (some (ds, ls, p)), i, wordnum w] =
      if p < w.length then
        (if (byteAt (.var 2) (.fst (.sub (.var 0) .one)) : Fn 3).eval
            ![stO (some (ds, ls, p)), i, wordnum w] = 68
          then recDP.eval ![stC ds ls p, wordnum w] else recLP.eval ![stC ds ls p, wordnum w])
      else stO (some (ds, ls, p)) := by
    simp only [stepL, Fn.eval_ite, Fn.eval_var, Matrix.cons_val_zero, hv0, ↓reduceIte,
      eval_ltP_nat, Fn.eval_fst, hs, hp1, Fn.eval_len, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, wlen_wordnum, eval_ifEq_nat, Fn.eval_call₂]
    by_cases hp : p < w.length <;> simp [hp]
  rw [hpre]
  by_cases hp : p < w.length
  · have hw : w[p]? = some w[p] := List.getElem?_eq_getElem hp
    have hb : (byteAt (.var 2) (.fst (.sub (.var 0) .one)) : Fn 3).eval
        ![stO (some (ds, ls, p)), i, wordnum w] = w[p].toNat :=
      WireProg.byteAt_nat w hp _ _ _ (by simp) (by simp only [Fn.eval_fst, hs, hp1])
    simp only [hp, ↓reduceIte, hb, stepS, hw]
    by_cases h68 : w[p] = 68
    · have h68' : w[p].toNat = 68 := by rw [h68]; rfl
      simp only [h68, show UInt8.toNat 68 = 68 from rfl, ↓reduceIte, recDP_nat, stO_mapD]
    · have h68' : w[p].toNat ≠ 68 := fun e => h68 (UInt8.toNat_inj.mp (by rw [e]; rfl))
      simp only [h68', ↓reduceIte, h68, recLP_nat w ds ls p hw, stO_mapL]
  · have hw : w[p]? = none := List.getElem?_eq_none (by omega)
    simp [hp, stepS]

theorem linesG_nat (w : Bytes) :
    ∀ n, linesG.eval ![n, wordnum w] = stO ((stepS w)^[n] (some ([], [], 0)))
  | 0 => by simp [linesG, newSt, stO, stC, encL]
  | n + 1 => by
    have ih := linesG_nat w n
    rw [linesG] at ih
    rw [linesG, Fn.eval_prec_succ, ih, stepL_nat, Function.iterate_succ_apply']

/-- **Base acceptance as a program.** -/
theorem payloadP_nat (w : Bytes) (L : Formula) :
    payloadP.eval ![wordnum w, wordnum L.encode] = b2n (payload w L) := by
  have hst : (Fn.call₂ linesG (.len (.var 0)) (.var 0) : Fn 2).eval
      ![wordnum w, wordnum L.encode] = stO ((stepS w)^[w.length] (some ([], [], 0))) := by
    simp only [Fn.eval_call₂, Fn.eval_len, Fn.eval_var, Matrix.cons_val_zero, wlen_wordnum]
    exact linesG_nat w w.length
  unfold payload
  rw [lines_iter w w.length [] [] 0]
  simp only [payloadP, Fn.eval_ite, Fn.eval_sub, Fn.eval_one, Fn.eval_snd, Fn.eval_fst,
    eval_ltP_nat, eval_ifEq₂_nat, Fn.eval_len, Fn.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, wlen_wordnum, hst, Fn.eval_zero]
  rcases (stepS w)^[w.length] (some ([], [], 0)) with _ | ⟨ds', ls', p'⟩
  · simp [stO]
  simp only [stO, Nat.add_one_ne_zero, ↓reduceIte, fsub_nat, Nat.add_sub_cancel, Option.bind_some]
  by_cases hp : w.length ≤ p'
  · have hp' : ¬ p' < w.length := by omega
    simp only [stC, pi₁_pair, pi₂_pair, hp', ↓reduceIte, hp]
    rcases List.eq_nil_or_concat ls' with h | ⟨l, x, h⟩
    · subst h
      simp [encL]
    · subst h
      by_cases hx : x = L <;> simp [encL, fcode, fcode_inj, hx, b2n]
  · have hp' : p' < w.length := by omega
    simp [stC, hp, hp']

end Nat

end PayloadProg

end CDEBot.Arith
