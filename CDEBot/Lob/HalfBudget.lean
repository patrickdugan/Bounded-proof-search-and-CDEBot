import CDEBot.Lob.Dovetail

/-!
# Closed half-budget lifting

Lemma 3.1 over the interface `CertLaws`. From
`⊢ ∀k > K₀ (□*_{⌊k/2⌋} F(k) → F(k))`:

1. `diag` gives `ψ(x)` with `⊢ ∀x (ψ(x) ↔ (□*_{⌊x/8⌋} ψ(x) → F(x)))` (`diagG`);
2. the scheme `MP(MP(spec(δ→), w), Q_{ψ,⌊·/8⌋,k}(w))` uses its input twice, so `uniform` at
   `D = 8`, `D' = 2` gives `⊢ ∀k > K₁ (□*_{⌊k/8⌋} ψ(k) → □*_{⌊k/2⌋} F(k))`;
3. with the premise and the fixed point, `⊢ ∀k > K' ψ(k)` (`tautA`);
4. the scheme `MP(spec(π), compare(K̄', k̄))` has no input, so `uniform` gives
   `⊢ ∀k > K₂ □*_{⌊k/8⌋} ψ(k)`;
5. with the fixed point, `⊢ ∀k > K F(k)` (`tautB`);
6. the closed certificates are the instance words `tail(p, K, k)` of a payload `p` for the tail
   (base encoding).
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract

/-! ## Substitution facts -/

theorem Formula.instantiate_var0 {f : Formula} (h : f.scope ≤ 1) : f.instantiate (.var 0) = f := by
  unfold Formula.instantiate Formula.subst
  rw [Formula.bind_congr (σ' := fun _ i => .var i) (πt' := fun _ j => .param j)
    (πf' := fun _ j => .param j) f 0 (fun m i _ hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl),
    Formula.bind_var_param]
  simp only [Formula.substVar]
  split_ifs <;> simp_all
  omega

theorem Formula.shift_instantiate (f : Formula) (t : Term) : (f.shift 1 0).instantiate t = f := by
  unfold Formula.shift Formula.instantiate Formula.subst
  rw [Formula.bind_bind]
  refine (Formula.bind_congr (σ' := fun _ i => .var i) (πt' := fun _ j => .param j)
    (πf' := fun _ j => .param j) f 0 (fun m i _ _ => ?_) (fun _ _ => rfl) (fun _ _ => rfl)).trans
    (Formula.bind_var_param f 0)
  simp only [Nat.add_zero, Nat.sub_zero]
  by_cases h : m ≤ i
  · simp [h, Term.bind, Formula.substVar, show ¬ i + 1 < m by omega, show i + 1 ≠ m by omega,
      show m < i + 1 by omega]
  · simp [h, Term.bind, Formula.substVar, show i < m by omega]

theorem Formula.scope_shift_one {f : Formula} : (f.shift 1 0).scope ≤ f.scope + 1 := by
  unfold Formula.shift
  refine Formula.scope_bind_le f 0 _ (fun j i hi => ?_) (fun _ _ => by simp [Term.scope])
    (fun _ _ => by simp [Formula.scope])
  simp only [Nat.zero_add]
  split <;> simp [Term.scope] <;> omega

theorem Formula.noParam_shift {f : Formula} (h : f.noParam = true) (b d : ℕ) :
    (f.shift b d).noParam = true :=
  Formula.noParam_bind f d h fun m i => by split <;> rfl

/-- The composition of `many` with a later substitution, slot by slot. -/
theorem many_bind_eq {vf : Formula} {args args' : List Term} (hvs : vf.scope ≤ args.length)
    (hlen : args'.length = args.length) {σ' : ℕ → ℕ → Term} {n' : ℕ}
    (hlow : ∀ m i, i < m → σ' (m + n') i = .var i)
    (harg : ∀ m j (hj : j < args.length),
      (args[j].shift m 0).bind (σ' (m + n')) .param = args'[j].shift m 0) :
    (vf.many args).bind σ' (fun _ j => .param j) (fun _ j => .param j) n' = vf.many args' := by
  unfold Formula.many
  rw [Formula.bind_bind]
  refine Formula.bind_congr vf 0 (fun m i _ hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Nat.sub_zero] at hi ⊢
  simp only [Formula.manyVar]
  split_ifs with h
  · exact hlow m i h
  · have h1 : i - m < args.length := by omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (by omega)]
    exact harg m (i - m) h1

/-! ## The boxes -/

theorem boxDiv_scope {vf : Formula} (hvs : vf.scope ≤ 2) (F : Formula) (D : ℕ) :
    (boxDiv vf F D).scope ≤ 1 := by
  have := Formula.scope_many_le (B := 2) (f := vf)
    (args := [.var 0, .inst (Term.num (wordnum F.encode)) (.var 1)]) (by simpa using hvs)
    (by simp [Term.scope])
  simp only [boxDiv, Formula.scope, Term.scope, Term.scope_num]
  omega

theorem boxDiv_noParam {vf : Formula} (hvf : vf.noParam = true) (F : Formula) (D : ℕ) :
    (boxDiv vf F D).noParam = true := by
  have := Formula.noParam_many (f := vf)
    (args := [.var 0, .inst (Term.num (wordnum F.encode)) (.var 1)]) hvf (by simp [Term.noParam])
  simp [boxDiv, Formula.noParam, Term.noParam, this]

/-! ## The diagonal template -/

/-- The diagonal template `G(u, x) = (∃z (len z < S⌊x/8⌋ ∧ V(z, inst(u, x)))) → F(x)`, with the
code `u` in slot `0` and the budget `x` in slot `1`. -/
def diagG (vf F : Formula) : Formula :=
  .imp (.ex (.and (.lt (.len (.var 0)) (.succ (.quot (.var 2) (Term.num 8))))
    (vf.many [.var 0, .inst (.var 1) (.var 2)]))) (F.shift 1 0)

theorem diagG_scope {vf F : Formula} (hvs : vf.scope ≤ 2) (hF : F.scope ≤ 1) :
    (diagG vf F).scope ≤ 2 := by
  have h1 := Formula.scope_many_le (B := 3) (f := vf) (args := [.var 0, .inst (.var 1) (.var 2)])
    (by simpa using hvs) (by simp [Term.scope])
  have h2 := Formula.scope_shift_one (f := F)
  simp only [diagG, Formula.scope, Term.scope, Term.scope_num]
  omega

theorem diagG_noParam {vf F : Formula} (hvf : vf.noParam = true) (hF : F.noParam = true) :
    (diagG vf F).noParam = true := by
  have := Formula.noParam_many (f := vf) (args := [.var 0, .inst (.var 1) (.var 2)]) hvf
    (by simp [Term.noParam])
  simp [diagG, Formula.noParam, Term.noParam, this, Formula.noParam_shift hF]

theorem diagG_instantiate {vf : Formula} (hvs : vf.scope ≤ 2) (F ψ : Formula) :
    (diagG vf F).instantiate (Term.num (wordnum ψ.encode)) = .imp (boxDiv vf ψ 8) F := by
  have hm : (vf.many [.var 0, .inst (.var 1) (.var 2)]).bind
      (Formula.substVar 0 (Term.num (wordnum ψ.encode)) 1) (fun _ j => .param j)
      (fun _ j => .param j) 1 = vf.many [.var 0, .inst (Term.num (wordnum ψ.encode)) (.var 1)] := by
    refine many_bind_eq (vf := vf) (args := [.var 0, .inst (.var 1) (.var 2)])
      (args' := [.var 0, .inst (Term.num (wordnum ψ.encode)) (.var 1)]) (by simpa using hvs) rfl
      (fun m i hi => ?_) (fun m j hj => ?_)
    · simp [Formula.substVar, show i < m + 1 by omega]
    · rcases (show j = 0 ∨ j = 1 by simp at hj; omega) with rfl | rfl
      · simp [Term.bind, Formula.substVar]
      · simp [Term.bind, Formula.substVar, Term.shift, Nat.add_comm 1 m,
          show 2 + m ≠ m + 1 by omega, show m + 1 < 2 + m by omega]
  have hs := Formula.shift_instantiate F (Term.num (wordnum ψ.encode))
  unfold diagG boxDiv
  simp only [Formula.instantiate, Formula.subst, Formula.bind, Term.bind, Nat.zero_add] at hs ⊢
  rw [hm, hs]
  simp [Formula.substVar]

/-! ## Propositional steps -/

theorem taut_iff_mp (A B : Formula) : PropTaut (.imp (iff A B) (.imp A B)) := by
  intro v
  simp only [propVal, iff]
  cases propVal v A <;> cases propVal v B <;> rfl

/-- Step 3: from `K' < x` to `ψ(x)`. -/
theorem tautA (L' L₀ L₁ bH F b8 ψ : Formula) :
    PropTaut (.imp (.imp L' L₀) (.imp (.imp L' L₁) (.imp (.imp L₀ (.imp bH F))
      (.imp (.imp L₁ (.imp b8 bH)) (.imp (iff ψ (.imp b8 F)) (.imp L' ψ)))))) := by
  intro v
  simp only [propVal, iff]
  cases propVal v L' <;> cases propVal v L₀ <;> cases propVal v L₁ <;> cases propVal v bH <;>
    cases propVal v F <;> cases propVal v b8 <;> cases propVal v ψ <;> rfl

/-- Step 5: from `K < x` to `F(x)`. -/
theorem tautB (L L' L₂ F b8 ψ : Formula) :
    PropTaut (.imp (.imp L L') (.imp (.imp L L₂) (.imp (.imp L' ψ)
      (.imp (.imp L₂ b8) (.imp (iff ψ (.imp b8 F)) (.imp L F)))))) := by
  intro v
  simp only [propVal, iff]
  cases propVal v L <;> cases propVal v L' <;> cases propVal v L₂ <;> cases propVal v F <;>
    cases propVal v b8 <;> cases propVal v ψ <;> rfl

/-- A tautology with five universally closed premises. -/
theorem thm_of_taut5 {d : LobData} (hd : CertLaws d) {C₁ C₂ C₃ C₄ C₅ G : Formula}
    (hs : (Formula.imp C₁ (.imp C₂ (.imp C₃ (.imp C₄ (.imp C₅ G))))).scope ≤ 1)
    (hp : (Formula.imp C₁ (.imp C₂ (.imp C₃ (.imp C₄ (.imp C₅ G))))).noParam = true)
    (ht : PropTaut (.imp C₁ (.imp C₂ (.imp C₃ (.imp C₄ (.imp C₅ G))))))
    (h₁ : d.Thm (.all C₁)) (h₂ : d.Thm (.all C₂)) (h₃ : d.Thm (.all C₃))
    (h₄ : d.Thm (.all C₄)) (h₅ : d.Thm (.all C₅)) : d.Thm (.all G) :=
  hd.allMp (hd.allMp (hd.allMp (hd.allMp (hd.allMp (hd.taut hs hp ht) h₁) h₂) h₃) h₄) h₅

theorem scope_lt_var (K : ℕ) : (Formula.lt (Term.num K) (.var 0)).scope = 1 := by
  simp [Formula.scope, Term.scope]

theorem noParam_lt_var (K : ℕ) : (Formula.lt (Term.num K) (.var 0)).noParam = true := by
  simp [Formula.noParam, Term.noParam]

/-! ## Half-budget lifting -/

/-- The closed certificates of a tail theorem: the instance words of a payload for the tail. -/
theorem tail_generator {d : LobData} (hd : CertLaws d) {F : Formula} {K : ℕ} (hF : F.scope ≤ 1)
    (hFp : F.noParam = true) (hT : d.Thm (tailForm K F)) :
    ∃ a b : ℕ, ∃ gen : ℕ → Bytes, ∀ k, K < k →
      decode (gen k) d.vf d.gs false = some (F.instantiate (Term.num k)) ∧
        (gen k).length ≤ a + b * ell k := by
  obtain ⟨p, hp⟩ := hd.base (tailForm_scope hF K) (tailForm_noParam hFp K) hT
  refine ⟨(tailPrinter F K p).lam.a, (tailPrinter F K p).lam.d, tailWord F K p,
    fun k hk => ⟨decode_tailWord hF hFp hp hk, ?_⟩⟩
  have h := lengthRecursion (tailPrinter F K p) k []
  rw [tailPrinter_eval] at h
  simpa [Cost.bound, tailPrinter_m] using h

/-- **Lemma 3.1**, the tail theorem: half-budget reflection on a tail lifts to a tail theorem. -/
@[headline] theorem halfBudget_tail {d : LobData} (hd : CertLaws d) {F : Formula} {K₀ : ℕ}
    (hF : F.scope ≤ 1) (hFp : F.noParam = true)
    (hP : d.Thm (tailForm K₀ (.imp (boxHalf d.vf F) F))) : ∃ K, d.Thm (tailForm K F) := by
  obtain ⟨hvp, hvs, -⟩ := hd.wf
  -- 1. the fixed point
  obtain ⟨ψ, hψ, hψp, hD⟩ := hd.diag (diagG d.vf F) (diagG_scope hvs hF)
    (diagG_noParam hvp hFp)
  rw [diagG_instantiate hvs] at hD
  have hb8 := boxDiv_scope hvs ψ 8
  have hb8p := boxDiv_noParam hvp ψ 8
  have hbH : (boxHalf d.vf F).scope ≤ 1 := boxDiv_scope hvs F 2
  have hbHp : (boxHalf d.vf F).noParam = true := boxDiv_noParam hvp F 2
  -- the direction `ψ → (□₈ψ → F)` as a closed word
  have hδ : d.Thm (.all (.imp ψ (.imp (boxDiv d.vf ψ 8) F))) :=
    hd.allMp (hd.taut (by simp [Formula.scope, iff]; omega)
      (by simp [Formula.noParam, iff, hψp, hb8p, hFp]) (taut_iff_mp _ _)) hD
  obtain ⟨p₁, hp₁⟩ := hd.base (by simp [Formula.scope]; omega)
    (by simp [Formula.noParam, hψp, hb8p, hFp]) hδ
  have hdec₁ := decode_baseWord (vf := d.vf) (by simp [Formula.scope]; omega)
    (by simp [Formula.noParam, hψp, hb8p, hFp]) hp₁
  -- 2. the first scheme, with input
  set S₁ : Scheme := .mp (.mp (.spec (.word (baseWord
    (.all (.imp ψ (.imp (boxDiv d.vf ψ 8) F))) p₁))) .hole) .qhole with hS₁
  have hty₁ : S₁.typed d.vf d.gs ψ 8 = some F := by
    simp [hS₁, Scheme.typed, hdec₁,
      Formula.instantiate_var0 (show (Formula.imp ψ (.imp (boxDiv d.vf ψ 8) F)).scope ≤ 1 by
        simp [Formula.scope]; omega)]
  have hm₁ : (S₁.printer d.vf d.gs ψ 8).lam.m = 2 := by
    simp [hS₁, Scheme.printer, Printer.lam, formulaPrinter_m]
  have hU₁ := hd.uniform (D := 8) (D' := 2) S₁ hψ hψp (by norm_num) (by norm_num)
    (by rw [hm₁]; norm_num) hty₁
  simp only [Scheme.internal, hm₁, OfNat.ofNat_ne_zero, ↓reduceIte] at hU₁
  -- 3. the tail of the fixed point
  set K₁ := S₁.cutoff d.vf d.gs ψ 8 2
  have hπ : d.Thm (tailForm (max K₀ K₁) ψ) :=
    thm_of_taut5 hd (by simp [Formula.scope, Term.scope, iff]; omega)
      (by simp [Formula.noParam, Term.noParam, iff, hψp, hb8p, hbHp, hFp])
      (tautA _ _ _ (boxHalf d.vf F) F _ ψ) (hd.ltMono (le_max_left K₀ K₁))
      (hd.ltMono (le_max_right K₀ K₁)) hP hU₁ hD
  -- 4. the second scheme, without input
  obtain ⟨p₂, hp₂⟩ := hd.base (tailForm_scope hψ _) (tailForm_noParam hψp _) hπ
  have hdec₂ := decode_baseWord (vf := d.vf) (tailForm_scope hψ _) (tailForm_noParam hψp _) hp₂
  set S₂ : Scheme :=
    .mp (.spec (.word (baseWord (tailForm (max K₀ K₁) ψ) p₂))) (.cmp (max K₀ K₁)) with hS₂
  have hty₂ : S₂.typed d.vf d.gs ψ 1 = some ψ := by
    simp only [hS₂, Scheme.typed, hdec₂]
    have h1 : (Formula.imp (.lt (Term.num (max K₀ K₁)) (.var 0)) ψ).scope ≤ 1 := by
      simp [Formula.scope, Term.scope]; omega
    simp [tailForm, Formula.instantiate_var0 h1]
  have hm₂ : (S₂.printer d.vf d.gs ψ 1).lam.m = 0 := by
    simp [hS₂, Scheme.printer, Printer.lam, formulaPrinter_m]
  have hU₂ := hd.uniform (D := 1) (D' := 8) S₂ hψ hψp le_rfl (by norm_num)
    (by rw [hm₂]; norm_num) hty₂
  simp only [Scheme.internal, hm₂, ↓reduceIte] at hU₂
  -- 5. the tail of `F`
  set K₂ := S₂.cutoff d.vf d.gs ψ 1 8
  exact ⟨max (max K₀ K₁) K₂,
    thm_of_taut5 hd (by simp [Formula.scope, Term.scope, iff]; omega)
      (by simp [Formula.noParam, Term.noParam, iff, hψp, hb8p, hFp])
      (tautB _ _ _ F _ ψ) (hd.ltMono (le_max_left _ K₂)) (hd.ltMono (le_max_right _ K₂)) hπ hU₂
      hD⟩

/-- **Lemma 3.1** (half-budget lifting). -/
@[headline] theorem halfBudgetLifting : HalfBudgetLiftingLaw := by
  intro d hd F K₀ hF hFp hP
  obtain ⟨K, hT⟩ := halfBudget_tail hd hF hFp hP
  exact ⟨K, hT, tail_generator hd hF hFp hT⟩

end CDEBot.Lob
