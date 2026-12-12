import Mathlib.Data.List.Permutation
import CDEBot.Lob.Coordinate

/-!
# Logarithmic certificates in `S_*` (M14)

From the premise (8) of a joint goal at frames `x_k`, Lemma 17 gives a tail theorem for its
template `P = X ∧ Y`, and propositional logic the tail of the left conjunct `X(k) = Y_a(τx_k)`.
The instance words of payloads for the two tails (`premise_words`) are closed certificates of
`J_a(x_k)` and of `Y_a(τx_k)` of length `O(1 + ℓ(k))`; beyond the threshold `T_1` they are tried by
the scan at budget `k`. Hence:

* **Theorem 18**: the two certificates;
* **Corollary 19**: the first accepted words have length `Θ(ℓ(k))`: at most the certificates, and
  more than `ℓ(k)` since the queries hold the name of the ladder;
* **Theorem 2(2)**: against each recognized template the two scans succeed, so the encounter
  coordinates at `a_i`, with a common cutoff for finitely many templates;
* **Corollary 20**: two orders of the menu with a common first action `a` coordinate at `a`, with
  one cutoff for all pairs of orders.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract CDEBot.Interpreter CDEBot.Guest

/-! ## The certificates of a premise (8) -/

theorem instantiate_eq_and {f : Formula} {t : Term} {A B : Formula}
    (h : f.instantiate t = .and A B) :
    ∃ X Y, f = .and X Y ∧ X.instantiate t = A ∧ Y.instantiate t = B := by
  cases f <;> simp only [Formula.instantiate, Formula.subst, Formula.bind, reduceCtorEq,
    Formula.and.injEq] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem queryX_noParam {R : Formula} (hR : R.noParam = true) (x : Frame) (a : ℕ) :
    (queryX R x a).noParam = true :=
  Formula.noParam_many hR (by simp)

theorem taut_and_left (L X Y : Formula) : PropTaut (.imp (.imp L (.and X Y)) (.imp L X)) := by
  intro v
  simp only [propVal]
  cases propVal v L <;> cases propVal v X <;> cases propVal v Y <;> rfl

/-- **The certificates of a premise (8)**: closed certificates of the joint query and of the
root query, of length `A + B ℓ(k)`, tried by the scan at budget `k`, beyond a cutoff. -/
theorem premise_words {d : LobData} (hd : CertLaws d) {x : ℕ → Frame} {a : Bytes}
    (hP8 : Premise8 d d.ret x a) :
    ∃ K A B : ℕ, ∃ gen : ℕ → Bytes × Bytes, ∀ k, K < k →
      decode (gen k).1 d.vf d.gs false = some (queryJ d.ret (x k) (Installed.aid a)) ∧
      decode (gen k).2 d.vf d.gs false = some (queryY d.ret (x k).swap (Installed.aid a)) ∧
      (gen k).1.length ≤ A + B * ell k ∧ (gen k).2.length ≤ A + B * ell k ∧
      (gen k).1 ∈ searchWords k ∧ (gen k).2 ∈ searchWords k := by
  obtain ⟨-, -, hrp, -⟩ := hd.wf
  obtain ⟨P, K₀, ⟨hPs, hPk⟩, hP⟩ := hP8
  have hPp : P.noParam = true := noParam_of_instantiate (t := Term.num 0) (by
    rw [hPk 0]
    simp [queryJ, queryY, Formula.noParam, queryX_noParam hrp])
  obtain ⟨X, Y, rfl, -, -⟩ := instantiate_eq_and (hPk 0)
  have hXk : ∀ k, X.instantiate (Term.num k) = queryX d.ret (x k) (Installed.aid a) := by
    intro k
    have := hPk k
    simp only [Formula.instantiate, Formula.subst, Formula.bind, queryJ,
      Formula.and.injEq] at this
    exact this.1
  have hXs : X.scope ≤ 1 := by simp only [Formula.scope] at hPs; omega
  have hXp : X.noParam = true := by
    simp only [Formula.noParam, Bool.and_eq_true] at hPp
    exact hPp.1
  have hYp : Y.noParam = true := by
    simp only [Formula.noParam, Bool.and_eq_true] at hPp
    exact hPp.2
  obtain ⟨K, hT⟩ := halfBudget_tail hd hPs hPp hP
  have hTX : d.Thm (tailForm K X) :=
    hd.allMp (hd.taut (by simp only [Formula.scope, Term.scope] at hPs ⊢; simp; omega)
      (by simp [Formula.noParam, Term.noParam, hXp, hYp])
      (taut_and_left _ X Y)) hT
  obtain ⟨p₁, hp₁⟩ := hd.base (tailForm_scope hPs K) (tailForm_noParam hPp K) hT
  obtain ⟨p₂, hp₂⟩ := hd.base (tailForm_scope hXs K) (tailForm_noParam hXp K) hTX
  obtain ⟨A, hA⟩ : ∃ A, A = (tailPrinter (.and X Y) K p₁).lam.a + (tailPrinter X K p₂).lam.a :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (tailPrinter (.and X Y) K p₁).lam.d + (tailPrinter X K p₂).lam.d :=
    ⟨_, rfl⟩
  refine ⟨max K (Scheme.thresh 1 A B), A, B,
    fun k => (tailWord (.and X Y) K p₁ k, tailWord X K p₂ k), fun k hk => ?_⟩
  have hkK : K < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk64 : 64 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right K _) hk.le)
  have hd₁ := decode_tailWord (vf := d.vf) hPs hPp hp₁ hkK
  have hd₂ := decode_tailWord (vf := d.vf) hXs hXp hp₂ hkK
  rw [hPk k] at hd₁
  rw [hXk k] at hd₂
  have hl₁ := lengthRecursion (tailPrinter (.and X Y) K p₁) k []
  rw [tailPrinter_eval] at hl₁
  simp only [Cost.bound, tailPrinter_m, zero_mul, add_zero] at hl₁
  have hl₂ := lengthRecursion (tailPrinter X K p₂) k []
  rw [tailPrinter_eval] at hl₂
  simp only [Cost.bound, tailPrinter_m, zero_mul, add_zero] at hl₂
  have hth := thresholds 1 A B k le_rfl (le_trans (le_max_right _ _) hk.le)
  rw [Nat.div_one] at hth
  have hlen₁ : (tailWord (.and X Y) K p₁ k).length ≤ A + B * ell k := by
    rw [hA, hB, Nat.add_mul]
    omega
  have hlen₂ : (tailWord X K p₂ k).length ≤ A + B * ell k := by
    rw [hA, hB, Nat.add_mul]
    omega
  have hpos₁ := length_of_decode hd₁
  have hpos₂ := length_of_decode hd₂
  have hm₁ : tailWord (.and X Y) K p₁ k ∈ searchWords k :=
    mem_searchWords (by omega) (tailWord_printable _ _ _ _) (by omega) (by omega)
  have hm₂ : tailWord X K p₂ k ∈ searchWords k :=
    mem_searchWords (by omega) (tailWord_printable _ _ _ _) (by omega) (by omega)
  exact ⟨hd₁, hd₂, hlen₁, hlen₂, hm₁, hm₂⟩

/-! ## Theorem 18 and Corollary 19 -/

/-- **Theorem 18** (logarithmic certificates in `S_*`). -/
@[headline] theorem theorem18 : Theorem18 := by
  intro d m p i T hd _ _ hP8
  obtain ⟨K, A, B, gen, h⟩ := premise_words hd hP8
  exact ⟨K, A, B, gen, fun k hk =>
    let ⟨h1, h2, h3, h4, _, _⟩ := h k hk
    ⟨h1, h2, h3, h4⟩⟩

/-- The lengths of first accepted words depend only on the bounded premise and names. -/
theorem shortest_template_words {d : LobData} {m : List Bytes} {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes} (hd : CertLaws d)
    (hP8 : Premise8 d d.ret (templateFrame m p (act m i) T) (act m i)) :
    ∃ K c C : ℕ, 0 < c ∧ ∀ k, K < k →
      let x := templateFrame m p (act m i) T k
      ∃ w₁ w₂, search d.closedI x k (queryJ d.ret x (Installed.aid (act m i))) = some w₁ ∧
        search d.closedI x.swap k (queryY d.ret x.swap (Installed.aid (act m i))) = some w₂ ∧
        ell k ≤ c * w₁.length ∧ w₁.length ≤ C * ell k ∧
        ell k ≤ c * w₂.length ∧ w₂.length ≤ C * ell k := by
  obtain ⟨-, -, -, -, -, -, hr0, -⟩ := hd.wf
  obtain ⟨K, A, B, gen, h⟩ := premise_words hd hP8
  refine ⟨K, 1, A + B, by norm_num, fun k hk => ?_⟩
  intro x
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h k hk
  have hk0 : 0 < k := by omega
  obtain ⟨w₁, hw₁⟩ := Option.isSome_iff_exists.1 (search_of_mem (I := d.closedI) (x := x) h5 h1)
  obtain ⟨w₂, hw₂⟩ :=
    Option.isSome_iff_exists.1 (search_of_mem (I := d.closedI) (x := x.swap) h6 h2)
  have hl₁ := search_length_le hk0 hw₁ h5 h1
  have hl₂ := search_length_le hk0 hw₂ h6 h2
  have he₁ : 2 * (queryJ d.ret x (Installed.aid (act m i))).encode.length + 2 ≤ w₁.length :=
    length_of_decode (search_spec hw₁)
  have he₂ : 2 * (queryX d.ret x (Installed.aid (act m i))).encode.length + 2 ≤ w₂.length :=
    length_of_decode (search_spec hw₂)
  have hn := ell_lt_name_ladder k m
  have hq := name_le_queryX hr0 x (Installed.aid (act m i))
  have hJ : (queryX d.ret x (Installed.aid (act m i))).encode.length ≤
      (queryJ d.ret x (Installed.aid (act m i))).encode.length := by
    simp only [queryJ, Formula.encode, List.length_append, List.length_cons, List.length_nil]
    omega
  have hell := (two_pow_ell_le hk0).2
  have hx1 : x.1 = ladder k m := rfl
  rw [hx1] at hq
  refine ⟨w₁, w₂, hw₁, hw₂, by omega, ?_, by omega, ?_⟩
  · have : A ≤ A * ell k := Nat.le_mul_of_pos_right A hell
    nlinarith
  · have : A ≤ A * ell k := Nat.le_mul_of_pos_right A hell
    nlinarith

/-- **Corollary 19** (lengths of the first accepted words). -/
@[headline] theorem corollary19 : Corollary19 := by
  intro d m p i T hd _ _ hP8
  exact shortest_template_words hd hP8

/-- The first joint word has logarithmic length whenever its bounded premise holds
and the source in its first slot is a ladder at the current budget. -/
theorem shortest_joint_words {d : LobData} (hd : CertLaws d) {m : List Bytes}
    {x : ℕ → Frame} {a : Bytes} (hL : ∀ k, (x k).1 = ladder k m)
    (hP8 : Premise8 d d.ret x a) :
    ∃ K C : ℕ, ∀ k, K < k → ∃ w,
      search d.closedI (x k) k (queryJ d.ret (x k) (Installed.aid a)) = some w ∧
      ell k ≤ w.length ∧ w.length ≤ C * ell k := by
  obtain ⟨-, -, -, -, -, -, hr0, -⟩ := hd.wf
  obtain ⟨K, A, B, gen, h⟩ := premise_words hd hP8
  refine ⟨K, A + B, fun k hk => ?_⟩
  obtain ⟨hDec, _, hLen, _, hMem, _⟩ := h k hk
  have hk0 : 0 < k := by omega
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1
    (search_of_mem (I := d.closedI) (x := x k) hMem hDec)
  have hShort := search_length_le hk0 hw hMem hDec
  have hPrint := length_of_decode (search_spec hw)
  have hName := name_le_queryX hr0 (x k) (Installed.aid a)
  rw [hL k] at hName
  have hNum := ell_lt_name_ladder k m
  have hJoin : (queryX d.ret (x k) (Installed.aid a)).encode.length ≤
      (queryJ d.ret (x k) (Installed.aid a)).encode.length := by
    simp only [queryJ, Formula.encode, List.length_append, List.length_cons, List.length_nil]
    omega
  have hA := Nat.le_mul_of_pos_right A (two_pow_ell_le hk0).2
  refine ⟨w, hw, by omega, ?_⟩
  nlinarith

/-! ## Theorem 2(2) and Corollary 20 -/

theorem common_cutoff {α : Type} (S : List α) (P : α → ℕ → Prop)
    (h : ∀ c ∈ S, ∃ K, ∀ k, K < k → P c k) : ∃ K, ∀ k, K < k → ∀ c ∈ S, P c k := by
  induction S with
  | nil => exact ⟨0, fun _ _ c hc => absurd hc List.not_mem_nil⟩
  | cons c S ih =>
    obtain ⟨K₁, h₁⟩ := h c (by simp)
    obtain ⟨K₂, h₂⟩ := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    refine ⟨max K₁ K₂, fun k hk c' hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact h₁ k (lt_of_le_of_lt (le_max_left _ _) hk)
    · exact h₂ k (lt_of_le_of_lt (le_max_right _ _) hk) c' hc'

/-- **Theorem 2(2)**. -/
@[headline] theorem theorem2_2 : Theorem2_2 := by
  intro d m hd hm S hS
  refine common_cutoff S (fun c k => Coordinates d.closedI m (ladder k m)
    (opponent c.1 (act m c.2.1) c.2.2 k) (act m c.2.1)) fun c hc => ?_
  obtain ⟨hR, hP8⟩ := hS c hc
  obtain ⟨K, A, B, gen, h⟩ := premise_words hd hP8
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨h1, h2, -, -, h5, h6⟩ := h k hk
  exact coordinates_recognized hm (rejectsShort_closed d.vf d.gs d.ret false) hR
    (search_of_mem h5 h1) (search_of_mem h6 h2)

/-- **Corollary 20** (different priorities below a common first choice). -/
@[headline] theorem corollary20 : Corollary20 := by
  intro d m hd hm hm2 hP
  have hr := rejectsShort_closed d.vf d.gs d.ret false
  have hcut : ∀ c ∈ m.permutations.flatMap (fun m₁ => m.permutations.map fun m₂ => (m₁, m₂)),
      ∃ K, ∀ k, K < k → ∀ a, c.1.head? = some a → c.2.head? = some a →
        Coordinates d.closedI m (ladder k c.1) (ladder k c.2) a := by
    rintro ⟨m₁, m₂⟩ hc
    simp only [List.mem_flatMap, List.mem_map, List.mem_permutations, Prod.mk.injEq] at hc
    obtain ⟨n₁, h₁, n₂, h₂, rfl, rfl⟩ := hc
    by_cases hex : ∃ a, n₁.head? = some a ∧ n₂.head? = some a
    · obtain ⟨a, ha, hb⟩ := hex
      obtain ⟨K₁, _, _, gen₁, hg₁⟩ := premise_words hd (hP n₁ n₂ a h₁ h₂ ha hb)
      obtain ⟨K₂, _, _, gen₂, hg₂⟩ := premise_words hd (hP n₂ n₁ a h₂ h₁ hb ha)
      refine ⟨max K₁ K₂, fun k hk a' ha' _ => ?_⟩
      have e : a' = a := by
        change n₁.head? = some a' at ha'
        rw [ha] at ha'
        exact (Option.some.inj ha').symm
      subst e
      obtain ⟨g1, -, -, -, g5, -⟩ := hg₁ k (lt_of_le_of_lt (le_max_left _ _) hk)
      obtain ⟨g1', -, -, -, g5', -⟩ := hg₂ k (lt_of_le_of_lt (le_max_right _ _) hk)
      exact Prod.ext (returnSet_ladder_perm hm hm2 hr h₁ h₂ ha (search_of_mem g5 g1))
        (returnSet_ladder_perm hm hm2 hr h₂ h₁ hb (search_of_mem g5' g1'))
    · exact ⟨0, fun k _ a' ha' hb' => absurd ⟨a', ha', hb'⟩ hex⟩
  obtain ⟨K, hK⟩ := common_cutoff _ _ hcut
  refine ⟨K, fun k hk m₁ m₂ a h₁ h₂ ha₁ ha₂ => hK k hk (m₁, m₂) ?_ a ha₁ ha₂⟩
  exact List.mem_flatMap.2 ⟨m₁, List.mem_permutations.2 h₁,
    List.mem_map.2 ⟨m₂, List.mem_permutations.2 h₂, rfl⟩⟩

end CDEBot.Lob
