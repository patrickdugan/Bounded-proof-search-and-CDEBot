import CDEBot.Arith.GoodRangeModel
import CDEBot.Arith.LadderRun
import CDEBot.Arith.RecognizedOpaque
import CDEBot.Arith.TreeRun

/-!
# Entry into the contextual calls (M22b)

The accepted rows fix the ladder's earliest enabled action as well as the tree's root and
positive branch. The entry equations retain the actual query and continuation codes.
-/

namespace CDEBot.Arith.RunProg

open CDEBot.Abstract (act_eq act_mem)
open CDEBot.Bytes CDEBot.Claims CDEBot.Guest CDEBot.Interpreter
open CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open GoodProg (GoodRows)
open MenuProg (wordsCode memP)
open LadderProg (ladderP)
open SubstProg (nthM)
open LiteralProg (retP guardQueryP queryRowsP oppQueryP)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The ladder skips every earlier action and arrives at the query for the recognized action. -/
theorem iterM_good_ladder_entry (vf r : Formula) (gs : List Formula) {m : List Bytes}
    (hm : Installed.menugood m = true) {i : ℕ} (hi : 1 ≤ i) (hil : i < m.length) {k t : V}
    (g : GoodRows m i k t) :
    let s := ladderP.eval ![k, (wordsCode m : V)]
    let ctx := returnDataM vf gs m (wordnum r.encode : V) s t
    iterM .contextual ((↑(i - 1 : ℕ) : V) + 2) ctx (pair 0 0) =
      scanConfig (wordnum (jointQuery b!"L_k" (act m i)) : V) k 0
        (pair 5 (Installed.aid (act m i) : V)) (pair 1 (i : V)) (wordnum b!"L_k" : V) := by
  have hidx : i - 1 + 1 < m.length := by omega
  have hskip (j : ℕ) (hj : j < i - 1) :
      memP.eval ![(wordnum m[j] : V), retP.eval ![(wordsCode m : V), t]] = 0 := by
    have hj' : j < (m.take (i - 1)).length := by simp; omega
    have hmem : m[j] ∈ m.take (i - 1) := by
      simpa only [List.getElem_take] using List.getElem_mem hj'
    obtain ⟨hn, hdrop⟩ := earlier_action hm hi hil hmem
    by_contra h
    exact g.no_leaf_of_not_mem hn hdrop ((g.ret_mem (List.mem_of_mem_take hmem)).mp h)
  have hsel : memP.eval ![(wordnum m[i - 1] : V), retP.eval ![(wordsCode m : V), t]] ≠ 0 := by
    rw [← act_eq hi hil.le]
    exact (g.ret_mem (act_mem hi hil.le)).mpr g.returns_selected
  have hcast : (↑(i - 1 : ℕ) : V) + 1 = (i : V) := by
    exact_mod_cast (show i - 1 + 1 = i by omega)
  simpa only [← act_eq hi hil.le, hcast] using
    iterM_ladder_entry .contextual vf r gs m m (List.Perm.refl m) hm k t (i - 1) hidx hskip hsel

/-- The recognized tree reaches its root test and a success advances to the selected return. -/
theorem iterM_good_tree_entry (vf r : Formula) (gs : List Formula) {m : List Bytes} {i : ℕ}
    {k s t : V} (g : GoodRows m i k t) :
    let ctx := returnDataM vf gs m (wordnum r.encode : V) t s
    let q := oppQueryP.eval ![g.id, (wordnum (act m i) : V)]
    ∃ fail, iterM .contextual 2 ctx (pair 0 0) =
        scanConfig q k 0 (pair 2 1) (pair 2 fail) g.id ∧
      stepM .contextual ctx (pair 2 1) = pair 5 (Installed.aid (act m i) : V) := by
  have hL : LadderProg.ladreadP.eval ![t] = 0 := by
    by_contra h
    have he := g.parse
    rw [parseTextP_of_ladreadP h] at he
    exact (ne_of_gt (lt_of_lt_of_le one_pos le_add_self)) he.symm
  let rows := queryRowsP.eval ![g.id, g.rows]
  have h₁ := g.leaf_in_bounds
  have hg : nthM 0 rows = pair 1 (pair 1 (pair k (oppQueryP.eval ![g.id,
      (wordnum (act m i) : V)]))) := by
    rw [nthM_queryRows _ _ (lt_trans one_pos h₁), g.guard]
    simp [guardQueryP]
  have hf : nthM 1 rows = pair 0 (pair 2 (wordnum (act m i) : V)) := by
    rw [nthM_queryRows _ _ h₁, g.leaf]
    simp [guardQueryP]
  exact iterM_tree_entry .contextual vf r gs m t s g.id rows k _ (act m i) hL g.treeview hg hf

/-- An accepted contextual source determines both initial calls and the tree's positive return. -/
theorem goodP_call_entries (vf r : Formula) (gs : List Formula) {m : List Bytes}
    (hm : Installed.menugood m = true) {i : ℕ} (hi : 1 ≤ i) (hil : i < m.length) (k t : V)
    (h : GoodProg.goodP.eval ![(Installed.menucode m : V), (i : V), k, t] = 1) :
    let s := ladderP.eval ![k, (wordsCode m : V)]
    let left := returnDataM vf gs m (wordnum r.encode : V) s t
    let right := returnDataM vf gs m (wordnum r.encode : V) t s
    let a := act m i
    let halt := pair 5 (Installed.aid a : V)
    iterM .contextual ((↑(i - 1 : ℕ) : V) + 2) left (pair 0 0) =
        scanConfig (wordnum (jointQuery b!"L_k" a) : V) k 0 halt
          (pair 1 (i : V)) (wordnum b!"L_k" : V) ∧
      ∃ p fail, iterM .contextual 2 right (pair 0 0) =
          scanConfig (oppQueryP.eval ![p, (wordnum a : V)]) k 0 (pair 2 1) (pair 2 fail) p ∧
        stepM .contextual right (pair 2 1) = halt := by
  obtain ⟨g⟩ := GoodProg.goodP_rows hm hi hil k t h
  obtain ⟨fail, hR, hhalt⟩ := iterM_good_tree_entry vf r gs (s := ladderP.eval ![k,
    (wordsCode m : V)]) g
  exact ⟨iterM_good_ladder_entry vf r gs hm hi hil g, g.id, fail, hR, hhalt⟩

end CDEBot.Arith.RunProg
