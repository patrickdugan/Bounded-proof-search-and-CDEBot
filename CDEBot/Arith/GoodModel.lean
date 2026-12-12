import CDEBot.Arith.ParseRootModel
import CDEBot.Arith.Registry

/-!
# Recognizer consequences at arbitrary model inputs (M22b)

Success of the installed `good` program exposes both the installed canonical parse and the tests
of its first two rows and its fallback. The input word and the stack may have model length.
-/

namespace CDEBot.Arith.GoodProg

open CDEBot.Bytes CDEBot.Claims CDEBot.Guest
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC
open InstProg (eval_cast₁ eval_cast₂ wordTestP)
open MenuProg (wordsCode)
open TextProg (lenLP)
open SubstProg (dropM nthM)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open Classical in
/-- The word test accepts precisely the word codes in any model. -/
theorem wordTestP_model (t : V) : wordTestP.eval ![t] = (if IsWord t then t else 0) := by
  classical
  by_cases ht : IsWord t
  · simp [wordTestP, ht, wcat_one_right ht]
  · simp [wordTestP, wcat, ht]

/-- The canonical parser data that `good` inspects for a successful input. -/
structure GoodRows (m : List Bytes) (i : ℕ) (k t : V) where
  id : V
  rows : V
  source : IsWord t
  parse : ParseProg.parseTextP.eval ![(wordsCode m : V), t] = pair id rows + 1
  guard : nthM 0 rows = pair 1 (pair 1 (pair k (wordnum (act m i) : V)))
  leaf : nthM 1 rows = pair 0 (pair 2 (wordnum (act m i) : V))
  separator : nthM 2 rows = pair 2 1
  fallback : (MenuProg.allTailP fallbackTestP).eval
    ![dropM 3 rows, pair k (wordsCode (m.drop i) : V)] ≠ 0

/-- A recognized source retains the canonical parser's identifier check. -/
theorem GoodRows.validid {m : List Bytes} {i : ℕ} {k t : V} (g : GoodRows m i k t) :
    MenuProg.valididP.eval ![g.id, (wordsCode m : V)] ≠ 0 :=
  ParseProg.parseTextP_validid g.parse

/-- A successful `good` call exposes the root and positive leaf with the budget and label fixed
by the inputs. -/
theorem goodP_rows {m : List Bytes} (hm : Installed.menugood m = true) {i : ℕ}
    (hi : 1 ≤ i) (hil : i < m.length) (k t : V)
    (h : goodP.eval ![(Installed.menucode m : V), (i : V), k, t] = 1) :
    Nonempty (GoodRows m i k t) := by
  have hmenu : MenuProg.getmenuP.eval ![(Installed.menucode m : V)] = (wordsCode m : V) + 1 := by
    rw [← eval_cast₁, MenuProg.getmenuP_nat, Installed.getmenu_menucode hm]
    simp [MenuProg.optWords]
  have ht : IsWord t := by
    by_contra ht
    simp [goodP, goodCore, hmenu, WireProg.decodeP, wordTestP_model, ht] at h
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos (one_le_of_isWord ht))
  have hdec : WireProg.decodeP.eval ![t] = t + 1 := by
    simp [WireProg.decodeP, wordTestP_model, ht, ht0]
  have hg : MenuProg.menugoodP.eval ![(wordsCode m : V)] = 1 := by
    rw [← eval_cast₁, MenuProg.menugoodP_nat, hm]
    simp
  have hl : lenLP.eval ![(wordsCode m : V)] = (m.length : V) := by
    rw [← eval_cast₁]
    simp [TextProg.lenLP_nat, wordsCode]
  have hip : (0 : V) < (i : V) := by exact_mod_cast (show 0 < i by omega)
  have hil' : (i : V) < (m.length : V) := by exact_mod_cast hil
  have hraw : goodTextP.eval ![(wordsCode m : V), (i : V), pair k t] = 1 := by
    simpa [goodP, goodCore, hmenu, hdec] using h
  let r := ParseProg.parseTextP.eval ![(wordsCode m : V), t]
  have hs : (if r = 0 then 0 else
      goodShapeP.eval ![(wordsCode m : V), (i : V), pair k (π₂ (r - 1))]) = 1 := by
    simpa [goodTextP, hg, hl, hip, hil'] using hraw
  have hr : r ≠ 0 := by intro hz; simp [hz] at hs
  let p := π₁ (r - 1)
  let rows := π₂ (r - 1)
  have hparse : r = pair p rows + 1 := by
    dsimp only [p, rows]
    rw [pair_unpair, tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hr))]
  have ha : nthM ((i : V) - 1) (wordsCode m : V) = (wordnum (act m i) : V) := by
    have he : (i : V) - 1 = ((i - 1 : ℕ) : V) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      simp [add_comm]
    rw [he, nthM, ← eval_cast₂]
    simp [TableProg.nthP_getD, wordsCode, act, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 1 < m.length by omega)]
  have hd : dropM (i : V) (wordsCode m : V) = (wordsCode (m.drop i) : V) := by
    rw [dropM, ← eval_cast₂]
    simp [TableProg.dropP_all, wordsCode, List.map_drop]
  have hs' : goodShapeP.eval ![(wordsCode m : V), (i : V), pair k rows] = 1 := by
    simpa [hr, rows] using hs
  have e : (if nthM 0 rows = pair 1 (pair 1 (pair k (wordnum (act m i) : V))) then
      if nthM 1 rows = pair 0 (pair 2 (wordnum (act m i) : V)) then
        (MenuProg.allTailP fallbackTestP).eval ![dropM 3 rows, pair k (wordsCode (m.drop i) : V)]
      else 0 else 0) = 1 := by
    simpa [goodShapeP, nthP_eval_eq_nthM, dropP_eval_eq_dropM, ha, hd] using hs'
  split at e
  · rename_i hguard
    split at e
    · rename_i hleaf
      have he := ParseProg.parseTextP_else hparse hguard hleaf
      exact ⟨⟨p, rows, ht, hparse, hguard, hleaf, he, by simp [e]⟩⟩
    · simp at e
  · simp at e

end CDEBot.Arith.GoodProg
