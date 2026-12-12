import CDEBot.Arith.TemplateModel
import CDEBot.Arith.TransportModel
import CDEBot.Arith.VerifierModel
import CDEBot.Lob.HalfBudget

/-!
# The node equations of the checker table inside a model

In every model of `IΣ₁`, the entry of the checker table at a node that a certificate scheme prints
is computed from the fields of the node and from the entries of its children. The budget `k` and
the positions may be nonstandard. A node prints its end `G(k̄)` as the template `G` with the code
of the numeral `k̄` in its slot `0` (`atM`), as `Claims.formulaPrinter` does.

* `atM`, `acceptM_atM`, `instM_atM_zero`: a printed end passes the acceptance test of the machine
  and is closed, by the template principle of `TemplateModel`;
* `nthM_tabM_succ_node`: one round of the table at a node whose end field holds such a formula;
* `b50P_fwd`, `b51P_fwd`, `b52P_fwd`: the specialization, comparison and bounded quotation
  constructors on the values of their fields and the entries of their children;
* **the node equations** `mp_node`, `spec_node`, `cmp_node`, `qhole_node`: the entry of a node
  after `f + 1` rounds, from its fields and from the entries of its children after `f` rounds;
* **the leaves** `word_leaf` and `input_leaf`: the entry of a standard certificate in its own
  table is the cast of its entry in ℕ, and a word the checker program accepts at `(v, w, y)` has
  the entry `(|w|, y)` in its own table. In a model of PA, `input_leaf_verifier` reads it off the
  verifier.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)
open TrialC
open TrProg (gsCode)

namespace CertProg

open WireProg HexProg SubstProg TableProg InstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Printed ends -/

/-- **The code of `G(k̄)`** in a model: the template `G` printed with the code of the numeral `k̄`
in its slot `0`. -/
noncomputable def atM (G : Formula) (k : V) : V := fPrintM [some (numcodeM k)] 0 G

/-- One block in slot `0`. -/
theorem blockSlots_single {c : V} (hc : IsBlock c) : BlockSlots [some c] :=
  blockSlots_fillFirst blockSlots_nil hc

theorem isWord_atM (G : Formula) (k : V) : IsWord (atM G k) := by
  exact isWord_fPrintM (blockSlots_single (isBlock_numcodeM k)).wordSlots 0 G

/-- A printed end passes the acceptance test of the instance machine. -/
theorem acceptM_atM {G : Formula} (hG : G.noParam = true) (k : V) : acceptM (atM G k) = 1 := by
  exact acceptAtP_fPrintM (blockSlots_single (isBlock_numcodeM k)) (fNoParam_of_noParam hG)

/-- A printed end with at most one free slot is closed: its instance at `0̄` is itself. -/
theorem instM_atM_zero {G : Formula} (hG : G.noParam = true) (hs : G.scope ≤ 1) (k : V) :
    instM (atM G k) 0 = atM G k := by
  exact instM_fPrintM_closed (isBlock_numcodeM k) (fNoParam_of_noParam hG) hs

/-- The instance machine at the code of a formula prints its end. -/
theorem instM_cast_atM {G : Formula} (hG : G.noParam = true) (k : V) :
    instM ((wordnum G.encode : ℕ) : V) k = atM G k := by
  exact instM_cast_formula (fNoParam_of_noParam hG) k

/-- A closed formula prints as its own code. -/
theorem atM_closed {G : Formula} (hs : G.scope = 0) (k : V) :
    atM G k = ((wordnum G.encode : ℕ) : V) := by
  have h := fPrintM_append_of_scope (V := V) [] [some (numcodeM k)] (n := 0) (G := G)
    (hs.trans_le (Nat.zero_le _))
  rw [List.nil_append] at h
  rw [atM, h, fPrintM_nil]

theorem atM_imp (H F : Formula) (k : V) : atM (.imp H F) k = impM (atM H k) (atM F k) := by
  rfl

theorem atM_all (H : Formula) (k : V) :
    atM (.all H) k = wcat ((wordnum b!"6" : ℕ) : V) (fPrintM [some (numcodeM k)] 1 H) := by
  rfl

/-- A term inside its scope prints as its own code, whatever the slots hold. -/
theorem tPrintM_of_scope (L : List (Option V)) {n : ℕ} {t : Term} (ht : t.scope ≤ n) :
    tPrintM L n t = ((wordnum t.encode : ℕ) : V) := by
  have h := tPrintM_append [] L (n := n) (t := t) (by simpa using ht)
  rw [List.nil_append] at h
  rw [h, tPrintM_nil]

/-- The code of a numeral at a standard value. -/
theorem numcodeM_natCast (j : ℕ) : numcodeM (j : V) = ((wordnum (Term.num j).encode : ℕ) : V) := by
  rw [numcodeM, ← eval_cast₁, numcodeP_nat]

/-- `numer` at the code of a standard numeral. -/
theorem numerM_natCast (j : ℕ) : numerM ((wordnum (Term.num j).encode : ℕ) : V) = (j : V) + 1 := by
  rw [numerM, ← eval_cast₁, numerP_nat, Term.numer_num]
  simp only [optN, Nat.cast_add, Nat.cast_one]

theorem atM_lt_num (j : ℕ) (k : V) : atM (.lt (Term.num j) (.var 0)) k =
    wcat ((wordnum [49] : ℕ) : V) (wcat ((wordnum (Term.num j).encode : ℕ) : V) (numcodeM k)) := by
  have h1 : tPrintM [some (numcodeM k)] 0 (Term.num j) = ((wordnum (Term.num j).encode : ℕ) : V) :=
    tPrintM_of_scope _ (by simp)
  have h2 : tPrintM [some (numcodeM k)] 0 (.var 0) = numcodeM k := by
    change varM [some (numcodeM k)] 0 0 = numcodeM k
    exact varM_some le_rfl rfl
  change wcat _ (wcat (tPrintM [some (numcodeM k)] 0 (Term.num j))
    (tPrintM [some (numcodeM k)] 0 (.var 0))) = _
  rw [h1, h2]

/-! ## One round at a node -/

/-- A field read inside a word starts inside it. -/
theorem lt_wlen_of_hexFieldM {a p : V} (h : hexFieldM a p ≠ 0) : p < wlen a := by
  have hc : chunkM a p ≠ 0 := fun hc => h (by rw [hexFieldM_eq, ite_eq_left hc])
  have hs : sepM a p 46 ≠ wlen a := fun hs => hc (by rw [chunkM_eq, ite_eq_left hs])
  have hlt := lt_of_le_of_ne (sepM_le a p 46) hs
  exact lt_of_le_of_lt (sepM_spec hlt).1 hlt

/-- **One round of the table at a node** whose end field holds a closed formula that the machine
accepts: the constructor of its tag on the table one round earlier. -/
theorem nthM_tabM_succ_node {W r f e t c : V} (hH : hexFieldM W (e + 1) = ⟪t, c⟫ + 1)
    (hlo : 48 ≤ byteM W e) (hhi : byteM W e ≤ 53) (hacc : acceptM c ≠ 0) (hcl : instM c 0 = c) :
    nthM e (tabM (f + 1) ⟪W, r⟫) = dispM ⟪W, r⟫ (tabM f ⟪W, r⟫) ⟪byteM W e, ⟪c, t⟫⟫ := by
  have he1 : e + 1 < wlen W := lt_wlen_of_hexFieldM (by rw [hH]; exact succ_ne_zero_model _)
  have he : e < wlen W := lt_trans (lt_add_one e) he1
  rw [tabM_succ (by rw [pi₁_pair]; exact he),
    stepCM_field (t := t) (c := c) (by rw [pi₁_pair]; exact hH)]
  simp only [pi₁_pair]
  exact ite_eq_left ⟨he, not_lt.mpr hlo, not_lt.mpr hhi, hacc, hcl⟩

theorem dispM_50 (x T y : V) : dispM x T ⟪50, y⟫ = b50P.eval ![x, T, y] := by
  simp [dispM, dispP]

theorem dispM_51 (x T y : V) : dispM x T ⟪51, y⟫ = b51P.eval ![x, T, y] := by
  simp [dispM, dispP]

theorem dispM_52 (x T y : V) : dispM x T ⟪52, y⟫ = b52P.eval ![x, T, y] := by
  simp [dispM, dispP]

/-! ## The constructors -/

/-! ### Reading the inputs of a constructor -/

theorem rta_eval_num {k : ℕ} {v : Fin k → V} (a : Fn k) {x : V} (ha : a.eval v = x)
    (hn : numerM x ≠ 0) : (rta a).eval v = x + 1 := by
  simp only [rta, Fn.eval_ite, Fn.eval_call₁, Fn.eval_add, Fn.eval_one, ha]
  exact ite_eq_right hn

theorem rfa_eval_acc {k : ℕ} {v : Fin k → V} (a : Fn k) {x : V} (ha : a.eval v = x)
    (hn : acceptM x ≠ 0) : (rfa a).eval v = x + 1 := by
  simp only [rfa, Fn.eval_ite, Fn.eval_call₁, Fn.eval_add, Fn.eval_one, ha]
  exact ite_eq_right hn

theorem ev_snd_pred {k : ℕ} {v : Fin k → V} (f : Fn k) {a b : V} (h : f.eval v = ⟪a, b⟫ + 1) :
    (Fn.snd (.sub f .one)).eval v = b := by
  rw [Fn.eval_snd, Fn.eval_sub, Fn.eval_one, h, add_tsub_cancel_right, pi₂_pair]

theorem ev_fst_pred {k : ℕ} {v : Fin k → V} (f : Fn k) {a b : V} (h : f.eval v = ⟪a, b⟫ + 1) :
    (Fn.fst (.sub f .one)).eval v = a := by
  rw [Fn.eval_fst, Fn.eval_sub, Fn.eval_one, h, add_tsub_cancel_right, pi₁_pair]

theorem ev_bH1 (v : Fin 3 → V) : bH1.eval v = hexFieldM (π₁ (v 0)) (π₂ (v 2)) := by
  simp only [bH1, bW, bP, Fn.eval_call₂, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, hexFieldM]

theorem ev_bH2 (v : Fin 3 → V) : bH2.eval v = hexFieldM (π₁ (v 0)) (π₁ (bH1.eval v - 1)) := by
  simp only [bH2, bW, Fn.eval_call₂, Fn.eval_fst, Fn.eval_var, Fn.eval_sub, Fn.eval_one, hexFieldM]

theorem ev_b52H3 (v : Fin 3 → V) :
    b52H3.eval v = hexFieldM (π₁ (v 0)) (π₁ (bH2.eval v - 1)) := by
  simp only [b52H3, bW, Fn.eval_call₂, Fn.eval_fst, Fn.eval_var, Fn.eval_sub, Fn.eval_one,
    hexFieldM]

theorem ev_child (pos : Fn 3) (v : Fin 3 → V) : (child pos).eval v = nthM (pos.eval v) (v 1) :=
  rfl

/-- **A specialization node at a numeral**, on the entry of its child: the body of the child's end
instantiated by the instance machine at the value of the numeral. -/
theorem b50P_fwd {W r T F p t' a q E : V} (hH1 : hexFieldM W p = ⟪t', a⟫ + 1)
    (hN : numerM a ≠ 0) (hB : nthM t' T = ⟪q, E⟫ + 1) (h54 : byteM E 0 = 54)
    (hI : instM (sliceM E 1 (wlen E)) (numerM a - 1) = F) :
    b50P.eval ![⟪W, r⟫, T, ⟪F, p⟫] = ⟪q, F⟫ + 1 := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → V, v = ![⟪W, r⟫, T, ⟪F, p⟫] := ⟨_, rfl⟩
  rw [← hv]
  have hW : π₁ (v 0) = W := by subst hv; exact pi₁_pair _ _
  have hT : v 1 = T := by subst hv; rfl
  have hF : bF.eval v = F := by subst hv; exact pi₁_pair _ _
  have hp : π₂ (v 2) = p := by subst hv; exact pi₂_pair _ _
  have e1 : bH1.eval v = ⟪t', a⟫ + 1 := by rw [ev_bH1, hW, hp, hH1]
  have e3 : b50T.eval v = a + 1 :=
    rta_eval_num (Fn.snd (.sub bH1 .one)) (ev_snd_pred bH1 e1) hN
  have e4 : b50N.eval v = numerM a := by
    change numerP.eval ![b50T.eval v - 1] = numerP.eval ![a]
    rw [e3, add_tsub_cancel_right]
  have e5 : b50B.eval v = ⟪q, E⟫ + 1 := by
    rw [b50B, ev_child, ev_fst_pred bH1 e1, hT, hB]
  have e6 : b50E.eval v = E := ev_snd_pred b50B e5
  have e7 : (byteAt b50E Fn.zero).eval v = ((54 : ℕ) : V) := by
    change byteM (b50E.eval v) 0 = _
    rw [e6, h54, Nat.cast_ofNat]
  have e8 : b50H.eval v = sliceM E 1 (wlen E) := by
    change sliceM (b50E.eval v) 1 (wlen (b50E.eval v)) = _
    rw [e6]
  have e9 : b50I.eval v = F := by
    rw [b50I, Fn.eval_ite, e4, ite_eq_right hN]
    change instM (b50H.eval v) (b50N.eval v - 1) = F
    rw [e8, e4]
    exact hI
  have eR : (resC (.fst (.sub b50B .one)) bF : Fn 3).eval v = ⟪q, F⟫ + 1 := by
    rw [resC, Fn.eval_add, Fn.eval_pr, ev_fst_pred b50B e5, hF, Fn.eval_one]
  simp only [b50P, Fn.eval_ite, eval_ifEq, eval_ifEq₂, Fn.eval_one, e1, e3, e4, hN, e5, e7, e9,
    hF, eR, succ_ne_zero_model, _root_.one_ne_zero, ↓reduceIte]

/-- **A comparison node** on the values of its two numerals. -/
theorem b51P_fwd {W r T F p t2 t3 X Y : V} (hH1 : hexFieldM W p = ⟪t2, X⟫ + 1)
    (hH2 : hexFieldM W t2 = ⟪t3, Y⟫ + 1) (hX : numerM X ≠ 0) (hY : numerM Y ≠ 0)
    (hlt : numerM X - 1 < numerM Y - 1) (hF : F = wcat ((wordnum [49] : ℕ) : V) (wcat X Y)) :
    b51P.eval ![⟪W, r⟫, T, ⟪F, p⟫] = ⟪t3, F⟫ + 1 := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → V, v = ![⟪W, r⟫, T, ⟪F, p⟫] := ⟨_, rfl⟩
  rw [← hv]
  have hW : π₁ (v 0) = W := by subst hv; exact pi₁_pair _ _
  have hF' : bF.eval v = F := by subst hv; exact pi₁_pair _ _
  have hp : π₂ (v 2) = p := by subst hv; exact pi₂_pair _ _
  have e1 : bH1.eval v = ⟪t2, X⟫ + 1 := by rw [ev_bH1, hW, hp, hH1]
  have e2 : bH2.eval v = ⟪t3, Y⟫ + 1 := by
    rw [ev_bH2, hW, e1, add_tsub_cancel_right, pi₁_pair, hH2]
  have eX : b51X.eval v = X + 1 :=
    rta_eval_num (Fn.snd (.sub bH1 .one)) (ev_snd_pred bH1 e1) hX
  have eY : b51Y.eval v = Y + 1 :=
    rta_eval_num (Fn.snd (.sub bH2 .one)) (ev_snd_pred bH2 e2) hY
  have eM : b51M.eval v = numerM X := by
    change numerP.eval ![b51X.eval v - 1] = numerP.eval ![X]
    rw [eX, add_tsub_cancel_right]
  have eN : b51N.eval v = numerM Y := by
    change numerP.eval ![b51Y.eval v - 1] = numerP.eval ![Y]
    rw [eY, add_tsub_cancel_right]
  have eL : (ltC (.sub b51X .one) (.sub b51Y .one) : Fn 3).eval v = F := by
    rw [hF]
    simp only [ltC, Fn.eval_cat, eval_wordC, Fn.eval_sub, Fn.eval_one, eX, eY,
      add_tsub_cancel_right]
  have eR : (resC (.fst (.sub bH2 .one)) bF : Fn 3).eval v = ⟪t3, F⟫ + 1 := by
    rw [resC, Fn.eval_add, Fn.eval_pr, ev_fst_pred bH2 e2, hF', Fn.eval_one]
  simp only [b51P, Fn.eval_ite, eval_ltP, eval_ifEq₂, Fn.eval_sub, Fn.eval_one, e1, e2, eX, eY,
    eM, eN, hX, hY, hlt, hF', eL, eR, succ_ne_zero_model, _root_.one_ne_zero, ↓reduceIte]

/-- **A bounded quotation node** with the instruction `1` (a quotient bound), on the entry of its
child; its prescribed end is left as a hypothesis. -/
theorem b52P_fwd {W vfc gsc T F p t2 t3 p5 q Φ Kc IB E : V}
    (hH1 : hexFieldM W p = ⟪t2, Φ⟫ + 1) (hH2 : hexFieldM W t2 = ⟪t3, Kc⟫ + 1)
    (hacc : acceptM Φ ≠ 0) (hsc : fscopeLeP.eval ![Φ, 1] ≠ 0) (hK : numerM Kc ≠ 0)
    (hH3 : hexFieldM W t3 = ⟪p5, IB⟫ + 1) (hIB : wlen IB ≠ 0) (hins : byteM IB 0 = 49)
    (hM : numerM (sliceM IB 1 (wlen IB)) ≠ 0) (hD : numerM (sliceM IB 1 (wlen IB)) - 1 ≠ 0)
    (hC : nthM p5 T = ⟪q, E⟫ + 1)
    (hbd : q - p5 ≤ (numerM Kc - 1) / (numerM (sliceM IB 1 (wlen IB)) - 1))
    (hE : E = instM Φ (numerM Kc - 1))
    (hEnd : b52End.eval ![⟪W, ⟪vfc, gsc⟫⟫, T, ⟪F, p⟫] = F) :
    b52P.eval ![⟪W, ⟪vfc, gsc⟫⟫, T, ⟪F, p⟫] = ⟪q, F⟫ + 1 := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → V, v = ![⟪W, ⟪vfc, gsc⟫⟫, T, ⟪F, p⟫] := ⟨_, rfl⟩
  rw [← hv] at hEnd ⊢
  have hW : π₁ (v 0) = W := by subst hv; exact pi₁_pair _ _
  have hT : v 1 = T := by subst hv; rfl
  have hF : bF.eval v = F := by subst hv; exact pi₁_pair _ _
  have hp : π₂ (v 2) = p := by subst hv; exact pi₂_pair _ _
  have e1 : bH1.eval v = ⟪t2, Φ⟫ + 1 := by rw [ev_bH1, hW, hp, hH1]
  have e2 : bH2.eval v = ⟪t3, Kc⟫ + 1 := by
    rw [ev_bH2, hW, e1, add_tsub_cancel_right, pi₁_pair, hH2]
  have e3 : b52Phi.eval v = Φ + 1 :=
    rfa_eval_acc (Fn.snd (.sub bH1 .one)) (ev_snd_pred bH1 e1) hacc
  have e4 : (Fn.call₂ fscopeLeP (.sub b52Phi .one) .one : Fn 3).eval v =
      fscopeLeP.eval ![Φ, 1] := by
    rw [Fn.eval_call₂, Fn.eval_sub, e3, Fn.eval_one, add_tsub_cancel_right]
  have e5 : b52T.eval v = Kc + 1 :=
    rta_eval_num (Fn.snd (.sub bH2 .one)) (ev_snd_pred bH2 e2) hK
  have e6 : b52K.eval v = numerM Kc := by
    change numerP.eval ![b52T.eval v - 1] = numerP.eval ![Kc]
    rw [e5, add_tsub_cancel_right]
  have e7 : b52H3.eval v = ⟪p5, IB⟫ + 1 := by
    rw [ev_b52H3, hW, e2, add_tsub_cancel_right, pi₁_pair, hH3]
  have eIB : b52IB.eval v = IB := ev_snd_pred b52H3 e7
  have eP5 : b52P5.eval v = p5 := ev_fst_pred b52H3 e7
  have eSl : (Fn.call₃ sliceP b52IB .one (.len b52IB) : Fn 3).eval v = sliceM IB 1 (wlen IB) := by
    change sliceM (b52IB.eval v) 1 (wlen (b52IB.eval v)) = _
    rw [eIB]
  have e8 : b52T2.eval v = sliceM IB 1 (wlen IB) + 1 :=
    rta_eval_num (Fn.call₃ sliceP b52IB .one (.len b52IB)) eSl hM
  have eIns : b52Ins.eval v = ((49 : ℕ) : V) := by
    rw [b52Ins, Fn.eval_ite, Fn.eval_len, eIB, ite_eq_right hIB]
    change byteM (b52IB.eval v) 0 = _
    rw [eIB, hins, Nat.cast_ofNat]
  have h4948 : ((49 : ℕ) : V) ≠ ((48 : ℕ) : V) := Nat.cast_injective.ne (by decide)
  have eSel : (ifEq b52Ins 48 .one (ifEq b52Ins 49 .one .zero) : Fn 3).eval v = 1 := by
    simp only [eval_ifEq, eIns, h4948, Fn.eval_one, ↓reduceIte]
  have e9 : b52M.eval v = numerM (sliceM IB 1 (wlen IB)) := by
    change numerP.eval ![b52T2.eval v - 1] = numerP.eval ![sliceM IB 1 (wlen IB)]
    rw [e8, add_tsub_cancel_right]
  have eGuard : (ifEq b52Ins 49 (.sub b52M .one) .one : Fn 3).eval v =
      numerM (sliceM IB 1 (wlen IB)) - 1 := by
    simp only [eval_ifEq, eIns, Fn.eval_sub, Fn.eval_one, e9, ↓reduceIte]
  have eC : b52C.eval v = ⟪q, E⟫ + 1 := by rw [b52C, ev_child, eP5, hT, hC]
  have eBd : b52Bd.eval v = (numerM Kc - 1) / (numerM (sliceM IB 1 (wlen IB)) - 1) := by
    simp only [b52Bd, eval_ifEq, eIns, Fn.eval_div, Fn.eval_sub, Fn.eval_one, e6, e9, ↓reduceIte]
  have eLt : (ltP b52Bd (.sub (.fst (.sub b52C .one)) b52P5) : Fn 3).eval v = 0 := by
    simp only [eval_ltP, eBd, Fn.eval_sub, Fn.eval_fst, Fn.eval_one, eC, eP5,
      add_tsub_cancel_right, pi₁_pair, not_lt.mpr hbd, ↓reduceIte]
  have hE' : instP.eval ![Φ, numerM Kc - 1] = E := hE.symm
  have eFin : b52Fin.eval v = ⟪q, F⟫ + 1 := by
    simp only [b52Fin, resC, eval_ifEq₂, Fn.eval_snd, Fn.eval_fst, Fn.eval_sub, Fn.eval_call₂,
      Fn.eval_one, Fn.eval_add, Fn.eval_pr, eC, e3, e6, add_tsub_cancel_right, pi₁_pair, pi₂_pair,
      hE', hEnd, hF, ↓reduceIte]
  simp only [b52P, Fn.eval_ite, e1, e2, e3, e4, e5, e6, e7, e8, eSel, e9, eGuard, eC, eLt, eFin,
    hsc, hK, hM, hD, succ_ne_zero_model, _root_.one_ne_zero, ↓reduceIte]

/-- The template `boxT v φ L` built from codes, in a model: at standard codes, the cast of its
code. -/
theorem boxTP_cast {n : ℕ} {v : Fin n → V} (vfF phF ltF : Fn n) (vf φ : Formula) (L : Term)
    (h1 : vfF.eval v = ((wordnum vf.encode : ℕ) : V))
    (h2 : phF.eval v = ((wordnum φ.encode : ℕ) : V))
    (h3 : ltF.eval v = ((wordnum L.encode : ℕ) : V)) :
    (boxTP vfF phF ltF).eval v = ((wordnum (Lob.boxT vf φ L).encode : ℕ) : V) := by
  have key : (boxTP vfF phF ltF).eval v =
      (boxTP (.var 0) (.var 1) (.var 2) : Fn 3).eval ![vfF.eval v, phF.eval v, ltF.eval v] := by
    simp only [boxTP, ltC, pair2, Fn.eval_cat, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_pr,
      Fn.eval_add, Fn.eval_var, Fn.eval_zero, Fn.eval_one, Fn.eval_num, eval_wordC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have hv : (![((wordnum vf.encode : ℕ) : V), ((wordnum φ.encode : ℕ) : V),
      ((wordnum L.encode : ℕ) : V)] : Fin 3 → V) =
      fun i => ((![wordnum vf.encode, wordnum φ.encode, wordnum L.encode] i : ℕ) : V) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) i
      <;> rfl
  rw [key, h1, h2, h3, hv, ← eval_cast,
    boxTP_nat (v := ![wordnum vf.encode, wordnum φ.encode, wordnum L.encode]) (Fn.var 0)
      (Fn.var 1) (Fn.var 2) vf φ L rfl rfl rfl]

/-! ### Standard words in the fields of a bounded quotation node -/

theorem acceptAtP_cast {G : Formula} (hG : G.noParam = true) :
    acceptAtP.eval ![((wordnum G.encode : ℕ) : V)] = 1 := by
  rw [← eval_cast₁, acceptAtP_nat, ite_eq_left ((accepts_encode G).mpr hG), Nat.cast_one]

theorem acceptM_cast_ne {G : Formula} (hG : G.noParam = true) :
    acceptM ((wordnum G.encode : ℕ) : V) ≠ 0 := by
  rw [acceptM, acceptAtP_cast hG]
  exact _root_.one_ne_zero

theorem fscopeLeP_cast {G : Formula} {s : ℕ} (hs : G.scope ≤ s) :
    fscopeLeP.eval ![((wordnum G.encode : ℕ) : V), (s : V)] = 1 := by
  rw [← eval_cast₂, fscopeLeP_nat, ite_eq_left hs, Nat.cast_one]

theorem sliceM_wcat_one {a b : V} (ha : IsWord a) (hb : IsWord b) (hl : wlen a = 1) :
    sliceM (wcat a b) 1 (wlen (wcat a b)) = b := by
  have key := sliceM_hasAt hb (hasAt_wcat_right ha hb)
  rw [hl] at key
  rw [wlen_wcat ha hb, hl, key]

theorem wlen_insWord (D : ℕ) : wlen ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V) ≠ 0 := by
  rw [(isWord_cast (V := V) _).2, Nat.cast_ne_zero]
  simp

theorem byteM_insWord (D : ℕ) :
    byteM ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V) 0 = 49 := by
  simpa using byteM_cast (V := V) (b!"1" ++ (Term.num D).encode) (i := 0) (by simp)

theorem sliceM_insWord (D : ℕ) :
    sliceM ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V) 1
      (wlen ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V)) =
      ((wordnum (Term.num D).encode : ℕ) : V) := by
  rw [← wcat_cast]
  exact sliceM_wcat_one (isWord_cast _).1 (isWord_cast _).1
    (by rw [(isWord_cast (V := V) _).2]; simp)

/-- **The prescribed end of a bounded quotation node** with the quotient bound `⌊·/D⌋`: the
instance machine at `boxDiv v φ D`. -/
theorem b52End_eval {W gsc T F p t2 t3 p5 Kc : V} {vf φ : Formula} {D : ℕ}
    (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2) (hφ : φ.noParam = true)
    (hH1 : hexFieldM W p = ⟪t2, ((wordnum φ.encode : ℕ) : V)⟫ + 1)
    (hH2 : hexFieldM W t2 = ⟪t3, Kc⟫ + 1) (hK : numerM Kc ≠ 0)
    (hH3 : hexFieldM W t3 = ⟪p5, ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V)⟫ + 1) :
    b52End.eval ![⟪W, ⟪((wordnum vf.encode : ℕ) : V), gsc⟫⟫, T, ⟪F, p⟫] =
      instM ((wordnum (Claims.boxDiv vf φ D).encode : ℕ) : V) (numerM Kc - 1) := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → V,
      v = ![⟪W, ⟪((wordnum vf.encode : ℕ) : V), gsc⟫⟫, T, ⟪F, p⟫] := ⟨_, rfl⟩
  rw [← hv]
  have hv0 : v 0 = ⟪W, ⟪((wordnum vf.encode : ℕ) : V), gsc⟫⟫ := by subst hv; rfl
  have hW : π₁ (v 0) = W := by rw [hv0, pi₁_pair]
  have hp : π₂ (v 2) = p := by subst hv; exact pi₂_pair _ _
  have hVF : bVF.eval v = ((wordnum vf.encode : ℕ) : V) := by
    rw [bVF, Fn.eval_fst, Fn.eval_snd, Fn.eval_var, hv0, pi₂_pair, pi₁_pair]
  have e1 : bH1.eval v = ⟪t2, ((wordnum φ.encode : ℕ) : V)⟫ + 1 := by rw [ev_bH1, hW, hp, hH1]
  have e2 : bH2.eval v = ⟪t3, Kc⟫ + 1 := by
    rw [ev_bH2, hW, e1, add_tsub_cancel_right, pi₁_pair, hH2]
  have ePhi : b52Phi.eval v = ((wordnum φ.encode : ℕ) : V) + 1 :=
    rfa_eval_acc (Fn.snd (.sub bH1 .one)) (ev_snd_pred bH1 e1) (acceptM_cast_ne hφ)
  have eT : b52T.eval v = Kc + 1 :=
    rta_eval_num (Fn.snd (.sub bH2 .one)) (ev_snd_pred bH2 e2) hK
  have eK : b52K.eval v = numerM Kc := by
    change numerP.eval ![b52T.eval v - 1] = numerP.eval ![Kc]
    rw [eT, add_tsub_cancel_right]
  have e7 : b52H3.eval v = ⟪p5, ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V)⟫ + 1 := by
    rw [ev_b52H3, hW, e2, add_tsub_cancel_right, pi₁_pair, hH3]
  have eIB : b52IB.eval v = ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V) :=
    ev_snd_pred b52H3 e7
  have eSl : (Fn.call₃ sliceP b52IB .one (.len b52IB) : Fn 3).eval v =
      ((wordnum (Term.num D).encode : ℕ) : V) := by
    change sliceM (b52IB.eval v) 1 (wlen (b52IB.eval v)) = _
    rw [eIB, sliceM_insWord]
  have eT2 : b52T2.eval v = ((wordnum (Term.num D).encode : ℕ) : V) + 1 :=
    rta_eval_num (Fn.call₃ sliceP b52IB .one (.len b52IB)) eSl
      (by rw [numerM_natCast]; exact succ_ne_zero_model _)
  have eIns : b52Ins.eval v = ((49 : ℕ) : V) := by
    rw [b52Ins, Fn.eval_ite, Fn.eval_len, eIB, ite_eq_right (wlen_insWord (V := V) D)]
    change byteM (b52IB.eval v) 0 = _
    rw [eIB, byteM_insWord, Nat.cast_ofNat]
  have hvc : varCodeP.eval ![(1 : V)] = ((wordnum (Term.var 1).encode : ℕ) : V) := by
    rw [← Nat.cast_one (R := V), ← eval_cast₁, varCodeP_nat]
  have eL : b52L.eval v = ((wordnum (Term.quot (Term.var 1) (Term.num D)).encode : ℕ) : V) := by
    simp only [b52L, eval_ifEq, eIns, Fn.eval_cat, eval_wordC, Fn.eval_call₁, Fn.eval_one,
      Fn.eval_sub, eT2, add_tsub_cancel_right, hvc, wcat_cast, ↓reduceIte]
    rfl
  have hG : b52G.eval v = 1 := by
    simp only [b52G, Fn.eval_ite, Fn.eval_call₁, Fn.eval_call₂, Fn.eval_num, hVF,
      acceptAtP_cast (V := V) hvf, fscopeLeP_cast (V := V) hvs, _root_.one_ne_zero, ↓reduceIte]
  have eBox : (boxTP bVF (.sub b52Phi .one) b52L).eval v =
      ((wordnum (Lob.boxT vf φ (Term.quot (Term.var 1) (Term.num D))).encode : ℕ) : V) :=
    boxTP_cast bVF (.sub b52Phi .one) b52L vf φ _ hVF
      (by rw [Fn.eval_sub, ePhi, Fn.eval_one, add_tsub_cancel_right]) eL
  have h10 : (1 : V) ≠ 0 := _root_.one_ne_zero
  rw [b52End, Fn.eval_ite, hG, ite_eq_right h10]
  change instP.eval ![(boxTP bVF (.sub b52Phi .one) b52L).eval v, b52K.eval v - 1] =
    instP.eval ![((wordnum (Lob.boxT vf φ (Term.quot (Term.var 1) (Term.num D))).encode : ℕ) : V),
      numerM Kc - 1]
  rw [eBox, eK]

/-! ## The node equations -/

theorem numerM_numcodeM_ne_zero (k : V) : numerM (numcodeM k) ≠ 0 := by
  intro h
  have h1 := le_numerM (rfl : numcodeM k = numcodeM k)
  rw [h] at h1
  exact succ_ne_zero_model k (le_antisymm h1 zero_le)

theorem byteM_atM_all (H : Formula) (k : V) : byteM (atM (.all H) k) 0 = 54 := by
  have h6 := isWord_cast (V := V) b!"6"
  have hb := isWord_fPrintM (blockSlots_single (isBlock_numcodeM k)).wordSlots 1 H
  rw [atM_all, byteM_wcat_left h6.1 hb (by rw [h6.2]; simp)]
  simpa using byteM_cast (V := V) b!"6" (i := 0) (by simp)

theorem sliceM_atM_all (H : Formula) (k : V) :
    sliceM (atM (.all H) k) 1 (wlen (atM (.all H) k)) = fPrintM [some (numcodeM k)] 1 H := by
  rw [atM_all]
  exact sliceM_wcat_one (isWord_cast _).1
    (isWord_fPrintM (blockSlots_single (isBlock_numcodeM k)).wordSlots 1 H)
    (by rw [(isWord_cast (V := V) _).2]; simp)

/-- **The modus ponens node**: from the entries `H → F` and `H` of its children. -/
theorem mp_node_code {W r f e t q1 q H F : V}
    (hF : acceptM F ≠ 0) (hs : instM F 0 = F) (htag : byteM W e = 49)
    (hend : hexFieldM W (e + 1) = ⟪t, F⟫ + 1)
    (hS : nthM t (tabM f ⟪W, r⟫) = ⟪q1, impM H F⟫ + 1)
    (hT : nthM q1 (tabM f ⟪W, r⟫) = ⟪q, H⟫ + 1) :
    nthM e (tabM (f + 1) ⟪W, r⟫) = ⟪q, F⟫ + 1 := by
  rw [nthM_tabM_succ_node hend (by rw [htag]; norm_num) (by rw [htag]; norm_num) hF hs,
    htag, dispM_49]
  exact b49P_fwd hS hT rfl

/-- Modus ponens at the instances of two fixed formulas. -/
theorem mp_node {W r f e t q1 q k : V} {H F : Formula} (hF : F.noParam = true)
    (hs : F.scope ≤ 1) (htag : byteM W e = 49)
    (hend : hexFieldM W (e + 1) = ⟪t, atM F k⟫ + 1)
    (hS : nthM t (tabM f ⟪W, r⟫) = ⟪q1, atM (.imp H F) k⟫ + 1)
    (hT : nthM q1 (tabM f ⟪W, r⟫) = ⟪q, atM H k⟫ + 1) :
    nthM e (tabM (f + 1) ⟪W, r⟫) = ⟪q, atM F k⟫ + 1 := by
  exact mp_node_code (by rw [acceptM_atM hF]; exact _root_.one_ne_zero)
    (instM_atM_zero hF hs k) htag hend hS hT

/-- A specialization node at a model numeral with an arbitrary closed instance code. -/
theorem spec_node_code {W r f e t t' q n E F : V}
    (hF : acceptM F ≠ 0) (hs : instM F 0 = F) (htag : byteM W e = 50)
    (hend : hexFieldM W (e + 1) = ⟪t, F⟫ + 1)
    (hnum : hexFieldM W t = ⟪t', n⟫ + 1) (hn : numerM n ≠ 0)
    (hS : nthM t' (tabM f ⟪W, r⟫) = ⟪q, E⟫ + 1) (hE : byteM E 0 = 54)
    (hInst : instM (sliceM E 1 (wlen E)) (numerM n - 1) = F) :
    nthM e (tabM (f + 1) ⟪W, r⟫) = ⟪q, F⟫ + 1 := by
  rw [nthM_tabM_succ_node hend (by rw [htag]; norm_num) (by rw [htag]; norm_num) hF hs,
    htag, dispM_50]
  exact b50P_fwd hnum hn hS hE hInst

/-- **The specialization node** at the budget numeral: from the entry `∀H` of its child, it ends
in `H(x/x)` printed at `k̄`. -/
theorem spec_node {W r f e t t' q k : V} {H : Formula} (hH : H.noParam = true)
    (hs : (H.instantiate (.var 0)).scope ≤ 1) (htag : byteM W e = 50)
    (hend : hexFieldM W (e + 1) = ⟪t, atM (H.instantiate (.var 0)) k⟫ + 1)
    (hnum : hexFieldM W t = ⟪t', numcodeM k⟫ + 1)
    (hS : nthM t' (tabM f ⟪W, r⟫) = ⟪q, atM (.all H) k⟫ + 1) :
    nthM e (tabM (f + 1) ⟪W, r⟫) = ⟪q, atM (H.instantiate (.var 0)) k⟫ + 1 := by
  have hHi : (H.instantiate (.var 0)).noParam = true := Lob.Formula.noParam_instantiate hH rfl
  refine spec_node_code (by rw [acceptM_atM hHi]; exact _root_.one_ne_zero)
    (instM_atM_zero hHi hs k) htag hend hnum (numerM_numcodeM_ne_zero k) hS
    (byteM_atM_all H k) ?_
  rw [sliceM_atM_all]
  exact instM_specBody k _ (numerM_spec (numerM_numcodeM_ne_zero k)) (fNoParam_of_noParam hH)

/-- **The comparison node** `j̄ < k̄`, for `j < k`. -/
theorem cmp_node {W r f e t t2 t3 k : V} {j : ℕ} (hjk : (j : V) < k) (htag : byteM W e = 51)
    (hend : hexFieldM W (e + 1) = ⟪t, atM (.lt (Term.num j) (.var 0)) k⟫ + 1)
    (hX : hexFieldM W t = ⟪t2, ((wordnum (Term.num j).encode : ℕ) : V)⟫ + 1)
    (hY : hexFieldM W t2 = ⟪t3, numcodeM k⟫ + 1) :
    nthM e (tabM (f + 1) ⟪W, r⟫) = ⟪t3, atM (.lt (Term.num j) (.var 0)) k⟫ + 1 := by
  have hG : (Formula.lt (Term.num j) (.var 0)).noParam = true := by
    simp [Formula.noParam, Term.noParam]
  have hGs : (Formula.lt (Term.num j) (.var 0)).scope ≤ 1 := by
    simp [Formula.scope, Term.scope]
  rw [nthM_tabM_succ_node hend (by rw [htag]; norm_num) (by rw [htag]; norm_num)
    (by rw [acceptM_atM hG]; exact _root_.one_ne_zero) (instM_atM_zero hG hGs k), htag, dispM_51]
  refine b51P_fwd hX hY (by rw [numerM_natCast]; exact succ_ne_zero_model _)
    (numerM_numcodeM_ne_zero k) ?_ (atM_lt_num j k)
  rw [numerM_natCast, add_tsub_cancel_right]
  exact lt_of_lt_of_le hjk
    (le_tsub_of_add_le_right (le_numerM (rfl : numcodeM k = numcodeM k)))

/-- **The bounded quotation node** `Q_{φ,⌊·/D⌋,k}`: from the entry `φ(k̄)` of the input word, of
length at most `⌊k/D⌋`, it ends in `□*_{⌊k/D⌋} φ(k)`. -/
theorem qhole_node {W f e t t2 t3 p5 q k gsc : V} {vf φ : Formula} {D : ℕ}
    (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2) (hφ : φ.noParam = true) (hφs : φ.scope ≤ 1)
    (hD : 1 ≤ D) (htag : byteM W e = 52)
    (hend : hexFieldM W (e + 1) = ⟪t, atM (Claims.boxDiv vf φ D) k⟫ + 1)
    (hphi : hexFieldM W t = ⟪t2, ((wordnum φ.encode : ℕ) : V)⟫ + 1)
    (hnum : hexFieldM W t2 = ⟪t3, numcodeM k⟫ + 1)
    (hins : hexFieldM W t3 = ⟪p5, ((wordnum (b!"1" ++ (Term.num D).encode) : ℕ) : V)⟫ + 1)
    (hin : nthM p5 (tabM f ⟪W, ⟪((wordnum vf.encode : ℕ) : V), gsc⟫⟫) = ⟪q, atM φ k⟫ + 1)
    (hlen : q - p5 ≤ k / (D : V)) :
    nthM e (tabM (f + 1) ⟪W, ⟪((wordnum vf.encode : ℕ) : V), gsc⟫⟫) =
      ⟪q, atM (Claims.boxDiv vf φ D) k⟫ + 1 := by
  have hB := Lob.boxDiv_noParam hvf φ D
  have hBs := Lob.boxDiv_scope hvs φ D
  rw [nthM_tabM_succ_node hend (by rw [htag]; norm_num) (by rw [htag]; norm_num)
    (by rw [acceptM_atM hB]; exact _root_.one_ne_zero) (instM_atM_zero hB hBs k), htag, dispM_52]
  have hN := numerM_numcodeM_ne_zero k
  have hk' : numcodeM (numerM (numcodeM k) - 1) = numcodeM k := numerM_spec hN
  have hatM : ∀ G : Formula, atM G (numerM (numcodeM k) - 1) = atM G k := fun G => by
    unfold atM
    rw [hk']
  have hsc : fscopeLeP.eval ![((wordnum φ.encode : ℕ) : V), 1] ≠ 0 := by
    have h1 := fscopeLeP_cast (V := V) hφs
    rw [Nat.cast_one] at h1
    rw [h1]
    exact _root_.one_ne_zero
  have hE : atM φ k = instM ((wordnum φ.encode : ℕ) : V) (numerM (numcodeM k) - 1) :=
    ((instM_cast_atM hφ (numerM (numcodeM k) - 1)).trans (hatM φ)).symm
  have hEnd := (b52End_eval (gsc := gsc) (T := tabM f ⟪W, ⟪((wordnum vf.encode : ℕ) : V), gsc⟫⟫)
    (F := atM (Claims.boxDiv vf φ D) k) hvf hvs hφ hphi hnum hN hins).trans
    ((instM_cast_atM hB (numerM (numcodeM k) - 1)).trans (hatM (Claims.boxDiv vf φ D)))
  exact b52P_fwd hphi hnum (acceptM_cast_ne hφ) hsc hN hins (wlen_insWord D) (byteM_insWord D)
    (by rw [sliceM_insWord, numerM_natCast]; exact succ_ne_zero_model _)
    (by
      rw [sliceM_insWord, numerM_natCast, add_tsub_cancel_right]
      exact Nat.cast_ne_zero.mpr (by omega))
    hin
    (by
      rw [sliceM_insWord, numerM_natCast, add_tsub_cancel_right]
      exact le_trans hlen (div_monotone
        (le_tsub_of_add_le_right (le_numerM (rfl : numcodeM k = numcodeM k))) _))
    hE hEnd

/-! ## The leaves -/

/-- **A word leaf**: in a model, the entry of a standard certificate in its own table is the cast
of its entry in ℕ. -/
theorem word_leaf {e : Bytes} {vf F : Formula} {gs : List Formula}
    (h : decode e vf gs false = some F) :
    nthM 0 (tabM (wlen ((wordnum e : ℕ) : V) + 1)
      ⟪((wordnum e : ℕ) : V), ⟪((wordnum vf.encode : ℕ) : V), ((gsCode gs : ℕ) : V)⟫⟫) =
      ⟪wlen ((wordnum e : ℕ) : V), ((wordnum F.encode : ℕ) : V)⟫ + 1 := by
  have hc : cert e vf gs false (e.length + 1) 0 = some (e.length, F) := by
    unfold decode at h
    revert h
    cases cert e vf gs false (e.length + 1) 0 with
    | none => intro h; simp at h
    | some r =>
      obtain ⟨q, G⟩ := r
      intro h
      dsimp only at h
      by_cases hq : q = e.length
      · rw [ite_eq_left hq] at h
        rw [hq, Option.some.inj h]
      · rw [ite_eq_right hq] at h
        cases h
  have key := congrArg (Nat.cast : ℕ → V) (tabC_nat false e vf gs (e.length + 1) 0)
  rw [hc, eval_cast₂, eval_cast₂] at key
  simp only [optC, xC, Nat.cast_add, Nat.cast_one, Nat.cast_zero, nat_cast_pair] at key
  rw [(isWord_cast (V := V) e).2]
  exact key

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem ite_zero_eq {c a b : V} {d : Decidable (c = 0)} (h : @ite V (c = 0) d 0 a = b)
    (hb : b ≠ 0) : c ≠ 0 ∧ a = b := by
  by_cases hc : c = 0
  · rw [ite_eq_left hc] at h
    exact absurd h.symm hb
  · rw [ite_eq_right hc] at h
    exact ⟨hc, h⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem ite_else_zero {P : Prop} {d : Decidable P} {a b : V} (h : @ite V P d a 0 = b)
    (hb : b ≠ 0) : P ∧ a = b := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h
    exact ⟨hP, h⟩
  · rw [ite_eq_right hP] at h
    exact absurd h.symm hb

/-- The closed decoder at `(w, v, g)` returns `y + 1` only if the word `w` has the entry
`(|w|, y)` at its first position in its own table. -/
theorem decodeCP_eq_succ {w v g y : V} (h : (decodeCP false).eval ![⟪w, ⟪v, g⟫⟫] = y + 1) :
    nthM 0 (tabM (wlen w + 1) ⟪w, ⟪v, g⟫⟫) = ⟪wlen w, y⟫ + 1 := by
  obtain ⟨x, hx⟩ : ∃ x : Fin 1 → V, x = ![⟪w, ⟪v, g⟫⟫] := ⟨_, rfl⟩
  rw [← hx] at h
  have hx0 : x 0 = ⟪w, ⟪v, g⟫⟫ := by subst hx; rfl
  have er : (Fn.call₂ nthP .zero (.call₂ (tabC false) (.add (.len (.fst (.var 0))) .one) (.var 0)) :
      Fn 1).eval x = nthM 0 (tabM (wlen w + 1) ⟪w, ⟪v, g⟫⟫) := by
    change nthP.eval ![0, (tabC false).eval ![wlen (π₁ (x 0)) + 1, x 0]] =
      nthP.eval ![0, (tabC false).eval ![wlen w + 1, ⟪w, ⟪v, g⟫⟫]]
    rw [hx0, pi₁_pair]
  have el : (Fn.len (.fst (.var 0)) : Fn 1).eval x = wlen w := by
    change wlen (π₁ (x 0)) = wlen w
    rw [hx0, pi₁_pair]
  simp only [decodeCP, Fn.eval_ite, eval_ifEq₂, Fn.eval_zero, er, el, Fn.eval_fst, Fn.eval_snd,
    Fn.eval_sub, Fn.eval_add, Fn.eval_one] at h
  obtain ⟨hr, h⟩ := ite_zero_eq h (succ_ne_zero_model y)
  obtain ⟨hq, h⟩ := ite_else_zero h (succ_ne_zero_model y)
  have hy := add_right_cancel h
  calc nthM 0 (tabM (wlen w + 1) ⟪w, ⟪v, g⟫⟫)
      = ⟪π₁ (nthM 0 (tabM (wlen w + 1) ⟪w, ⟪v, g⟫⟫) - 1),
          π₂ (nthM 0 (tabM (wlen w + 1) ⟪w, ⟪v, g⟫⟫) - 1)⟫ + 1 := by
        rw [pair_unpair, tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hr))]
    _ = ⟪wlen w, y⟫ + 1 := by rw [hq, hy]

/-- **The input leaf**: a word that the checker program accepts at `(v, w, y)` has the entry
`(|w|, y)` at its first position, in its own table under the verifier code `v`. -/
theorem input_leaf {gsC : ℕ} {v w y : V} (h : (checkCP false gsC).eval ![v, w, y] = 1) :
    IsWord w ∧ nthM 0 (tabM (wlen w + 1) ⟪w, ⟪v, (gsC : V)⟫⟫) = ⟪wlen w, y⟫ + 1 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → V, u = ![v, w, y] := ⟨_, rfl⟩
  rw [← hu] at h
  have hu0 : u 0 = v := by subst hu; rfl
  have hu1 : u 1 = w := by subst hu; rfl
  have hu2 : u 2 = y := by subst hu; rfl
  simp only [checkCP, Fn.eval_ite, Fn.eval_zero] at h
  obtain ⟨-, h⟩ := ite_zero_eq h _root_.one_ne_zero
  obtain ⟨h2, h⟩ := ite_zero_eq h _root_.one_ne_zero
  obtain ⟨-, h⟩ := ite_zero_eq h _root_.one_ne_zero
  obtain ⟨h4, h⟩ := ite_zero_eq h _root_.one_ne_zero
  obtain ⟨-, h⟩ := ite_zero_eq h _root_.one_ne_zero
  obtain ⟨h6, h⟩ := ite_zero_eq h _root_.one_ne_zero
  simp only [eval_ifEq₂, Fn.eval_sub, Fn.eval_one, Fn.eval_zero, Fn.eval_var, hu2] at h
  obtain ⟨hy, -⟩ := ite_else_zero h _root_.one_ne_zero
  have hw : IsWord w := by
    by_contra hnw
    apply h2
    have h0 : wordTestP.eval ![w] = 0 := by
      change wcat w 1 = 0
      unfold wcat
      exact ite_eq_right (fun hab => hnw hab.1)
    simp only [Fn.eval_call₁, Fn.eval_var, hu1, decodeP, Fn.eval_ite, Matrix.cons_val_zero, h0,
      ↓reduceIte, Fn.eval_zero]
  have hacc : acceptM v ≠ 0 := by
    intro h0
    apply h4
    simp only [rfa, Fn.eval_ite, Fn.eval_call₁, Fn.eval_var, Fn.eval_zero, hu0]
    exact ite_eq_left h0
  have hrfa : (rfa (Fn.var 0) : Fn 3).eval u = v + 1 :=
    rfa_eval_acc (Fn.var 0) (by rw [Fn.eval_var, hu0]) hacc
  have hdec : (Fn.call₁ (decodeCP false)
      (.pr (.var 1) (.pr (.sub (rfa (.var 0)) .one) (.num gsC))) : Fn 3).eval u =
      (decodeCP false).eval ![⟪w, ⟪v, (gsC : V)⟫⟫] := by
    simp only [Fn.eval_call₁, Fn.eval_pr, Fn.eval_var, Fn.eval_sub, Fn.eval_one, Fn.eval_num, hu1,
      hrfa, add_tsub_cancel_right]
  rw [hdec] at h6 hy
  refine ⟨hw, decodeCP_eq_succ ?_⟩
  rw [← hy, tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h6))]

end CertProg

namespace Verifier

open CertProg SubstProg

/-- **The input leaf in a model of PA**: a pair at which the verifier holds gives the entry of
the word in its own table, under the code of the verifier. The code stays a symbolic cast. -/
theorem input_leaf_verifier {gs : List Formula} (hP : Claims.GraphProvider gs) {M : Type*}
    [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ρ : ℕ → M)
    (h : sat (provOps M gs) ρ (verifier false gs)) :
    IsWord (ρ 0) ∧ nthM 0 (tabM (wlen (ρ 0) + 1)
      ⟪ρ 0, ⟪((wordnum (verifier false gs).encode : ℕ) : M), ((gsCode gs : ℕ) : M)⟫⟫) =
      ⟪wlen (ρ 0), ρ 1⟫ + 1 := by
  exact input_leaf ((sat_verifier_iff hP false ρ).mp h)

end Verifier

end CDEBot.Arith
