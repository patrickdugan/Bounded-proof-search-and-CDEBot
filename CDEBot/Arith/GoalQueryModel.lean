import CDEBot.Arith.GoalModel
import CDEBot.Arith.IdentifierModel
import CDEBot.Arith.LiteralProg
import CDEBot.Arith.TemplateText

/-!
# The canonical root query with a model identifier (M22b)

The printed guard uses the other port even when the caller's identifier has nonstandard length.
The reserved-word check separates the two port syntaxes, and the menu label follows a fixed suffix.
-/

namespace CDEBot.Arith.GoalProg

open CDEBot.Bytes CDEBot.Surface
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open TrialA (Fn)
open TrialC
open TextModel (prefM_at_join sepM_open_at_join wcat_suffix_inj valididP_word
  byte_property_cast)
open WireProg (sepM)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem byte0_cast_cons (b : UInt8) (bs : Bytes) :
    byteM (wordnum (b :: bs) : V) 0 = (b.toNat : V) := by
  change byteM (wordnum (b :: bs) : V) ((0 : ℕ) : V) = (b.toNat : V)
  rw [byteM_cast (V := V) (b :: bs) (i := 0) (by simp)]
  rfl

private theorem length_pos_cast_cons (b : UInt8) (bs : Bytes) :
    0 < wlen (wordnum (b :: bs) : V) := by
  rw [(isWord_cast (V := V) _).2, List.length_cons]
  exact_mod_cast (Nat.succ_pos bs.length)

private theorem ownP_word (p : V) (b : Bytes) :
    (ownP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum b : V)] =
      wcat p (wordnum (b!"(opp.source) == " ++ b) : V) := by
  simp [ownP, InstProg.eval_wordC, wcat_cast]

private noncomputable def otherTail (p : V) (b : Bytes) :=
  wcat p (wordnum (b!".source) == " ++ b) : V)

private theorem otherTail_word {p : V} (hp : IsWord p) (b : Bytes) :
    IsWord (otherTail p b) := isWord_wcat hp (isWord_cast _).1

private theorem otherP_word (p : V) (b : Bytes) :
    (otherP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum b : V)] =
      wcat (wordnum b!"opp(" : V) (otherTail p b) := by
  simp [otherP, otherTail, InstProg.eval_wordC, wcat_cast]

private theorem otherP_sep {p : V} (hp : IsWord p) (a : Bytes) :
    sepM ((otherP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum a : V)]) 0 40 =
      wlen (wordnum b!"opp" : V) := by
  let o := (wordnum b!"opp" : V)
  let b := (wordnum b!"(" : V)
  let t := otherTail p a
  have ho : IsWord o := (isWord_cast _).1
  have hb : IsWord b := (isWord_cast _).1
  have ht : IsWord t := otherTail_word hp a
  have htail : 0 < wlen (wcat b t) := by
    rw [wlen_wcat hb ht]
    exact lt_of_lt_of_le (length_pos_cast_cons 40 []) le_self_add
  have hstart : byteM (wcat b t) 0 = 40 := by
    rw [byteM_wcat_left hb ht (length_pos_cast_cons 40 [])]
    exact byte0_cast_cons 40 []
  have hclear : ∀ i < wlen o, byteM o i ≠ 40 := by
    apply byte_property_cast b!"opp" (P := fun n : V => n ≠ 40)
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num
  rw [otherP_word, ← show wcat o b = (wordnum b!"opp(" : V) from wcat_cast _ _,
    wcat_assoc ho hb ht]
  exact sepM_open_at_join ho (isWord_wcat hb ht) htail hstart hclear

private theorem otherP_ne_own {p : V} (hp : IsWord p) (hne : p ≠ (wordnum b!"opp" : V))
    (hclear : ∀ i < wlen p, byteM p i ≠ 40) (a b : Bytes) :
    (otherP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum a : V)] ≠
      (ownP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum b : V)] := by
  let o := (wordnum b!"opp" : V)
  let lhs := wcat (wordnum b!"(" : V) (otherTail p a)
  let rhs := (wordnum (b!"(opp.source) == " ++ b) : V)
  have hO := (isWord_cast (V := V) b!"opp").1
  have hB := (isWord_cast (V := V) b!"(").1
  have hL : IsWord lhs := isWord_wcat hB (otherTail_word hp a)
  have hR : IsWord rhs := (isWord_cast _).1
  have hleft : (otherP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum a : V)] =
      wcat o lhs := by
    rw [otherP_word, ← wcat_assoc hO hB (otherTail_word hp a), wcat_cast]
    rfl
  have hright : (ownP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum b : V)] =
      wcat p rhs := ownP_word p b
  have hRsep : sepM (wcat p rhs) 0 40 = wlen p :=
    sepM_open_at_join hp hR (length_pos_cast_cons 40 _) (byte0_cast_cons 40 _) hclear
  intro he
  have hlen := congrArg (fun w : V => sepM w 0 40) he
  change sepM _ 0 40 = sepM _ 0 40 at hlen
  rw [otherP_sep hp a, hright, hRsep] at hlen
  apply hne
  calc
    p = prefM (wcat p rhs) (wlen p) := (prefM_at_join hp hR).symm
    _ = prefM (wcat o lhs) (wlen o) := by rw [← hright, ← hleft, he, hlen]
    _ = o := prefM_at_join hO hL

private theorem otherP_eq_other {p : V} (hp : IsWord p) (a b : Bytes) :
    (otherP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum a : V)] =
      (otherP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum b : V)] ↔ b = a := by
  refine ⟨fun he => ?_, fun he => he ▸ rfl⟩
  rw [otherP_word, otherP_word] at he
  have hh := wcat_suffix_inj (isWord_cast _).1 (otherTail_word hp a) (otherTail_word hp b) he
  have h := wcat_suffix_inj hp (isWord_cast _).1 (isWord_cast _).1 hh
  have h' : wordnum (b!".source) == " ++ a) = wordnum (b!".source) == " ++ b) := by
    exact_mod_cast h
  exact (List.append_cancel_left (wordnum_injective h')).symm

private theorem otherP_ne_joint {p : V} (hp : IsWord p) (a b : Bytes) :
    (otherP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum a : V)] ≠
      (jointQueryP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum b : V)] := by
  let j := wcat p (wordnum (b!"(opp.source) == " ++ b) : V)
  let r := wcat (wordnum b!"opp(" : V) (otherTail p b)
  let c := wcat j (wcat (wordnum b!") and (" : V) (wcat r (wordnum b!")" : V)))
  have hj : IsWord j := isWord_wcat hp (isWord_cast _).1
  have hr : IsWord r := isWord_wcat (isWord_cast _).1 (otherTail_word hp b)
  have hc : IsWord c := isWord_wcat hj
    (isWord_wcat (isWord_cast _).1 (isWord_wcat hr (isWord_cast _).1))
  have hJ : (jointQueryP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum b : V)] =
      wcat (wordnum b!"(" : V) c := by
    simp [jointQueryP, ownP, otherP, j, r, c, otherTail, InstProg.eval_wordC, wcat_cast]
  intro he
  rw [otherP_word, hJ] at he
  have hByte := congrArg (fun w : V => byteM w 0) he
  change byteM _ 0 = byteM _ 0 at hByte
  rw [byteM_wcat_left (isWord_cast _).1 (otherTail_word hp a) (length_pos_cast_cons 111 _),
    byteM_wcat_left (isWord_cast _).1 hc (length_pos_cast_cons 40 _)] at hByte
  simp [byte0_cast_cons] at hByte

/-- A root guard from a canonical parse asks for the other port in the actual model frame. -/
theorem eventgoalP_oppQuery_model {m : List Bytes} {a : Bytes} (ha : a ∈ m) {p : V}
    (hp : MenuProg.valididP.eval ![p, (MenuProg.wordsCode m : V)] ≠ 0) (r s t : V) :
    eventgoalP.eval ![pair r (pair s t), (MenuProg.wordsCode m : V),
      pair (LiteralProg.oppQueryP.eval ![p, (wordnum a : V)]) p] =
      queryXP.eval ![r, pair t s, (Installed.aid a : V)] + 1 := by
  obtain ⟨hpw, hne, hclear⟩ := valididP_word hp
  let q := (otherP (.var 0) (.var 1) : Fn 2).eval ![p, (wordnum a : V)]
  have h := selectedP_other_model ha q p
    (fun b _ => otherP_ne_own hpw hne hclear a b)
    (fun b _ => otherP_eq_other hpw a b)
    (fun b _ => otherP_ne_joint hpw a b)
  exact eventgoalP_other_of_selected r s t _ p _ h

end CDEBot.Arith.GoalProg
