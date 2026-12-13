import CDEBot.Lob.Quotation

/-!
# The dovetailing printer

The search over pairs `(K, p)` in Section 3 halts on every formula with a tail theorem, since
base encoding gives an ordinary payload for that theorem. The instance words
`tail(p, K, k) = MP(spec(base(p), k̄), compare(K̄, k̄))` certify `F(k̄)` for `k > K`. They are
printed by a printer expression without hole (`tailPrinter`), so their length is `a + b ℓ(k)`.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract

/-! ## The search halts -/

theorem mem_bytesUpTo : ∀ (n : ℕ) (p : Bytes), p.length ≤ n → p ∈ bytesUpTo n
  | 0, p, h => by simp [bytesUpTo, List.length_eq_zero_iff.1 (by omega : p.length = 0)]
  | n + 1, [], _ => by simp [bytesUpTo]
  | n + 1, c :: p, h => by
    simp only [bytesUpTo, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    right
    refine ⟨c.toNat, by simpa using UInt8.toNat_lt c, p,
      mem_bytesUpTo n p (by simp at h; omega), by simp⟩

/-- **The dovetailing search halts** at stage `K + |p|` once `p` is a payload for the tail at
`K`, with a pair whose payload is a payload for its own tail. -/
@[headline] theorem dovetail_complete {gs : List Formula} {F : Formula} {K : ℕ} {p : Bytes}
    (h : payload p (tr gs (tailForm K F)).lower = true) :
    ∃ K' p', dovetail gs F (K + p.length) = some (K', p') ∧
      payload p' (tr gs (tailForm K' F)).lower = true := by
  unfold dovetail
  have hmem : (K, p) ∈ (List.range (K + p.length + 1)).flatMap fun N =>
      (List.range (N + 1)).flatMap fun K => (bytesUpTo (N - K)).map fun p => (K, p) := by
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    exact ⟨K + p.length, by omega, K, by omega, p,
      mem_bytesUpTo _ _ (by omega), rfl, rfl⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := fun c => payload c.2 (tr gs (tailForm c.1 F)).lower).2
      ⟨_, hmem, h⟩)
  have hpc := List.find?_some hc
  exact ⟨c.1, c.2, hc, hpc⟩

/-! ## The instance words -/

theorem tailForm_scope {F : Formula} (hF : F.scope ≤ 1) (K : ℕ) : (tailForm K F).scope = 0 := by
  simp [tailForm, Formula.scope, Term.scope]
  omega

theorem tailForm_noParam {F : Formula} (hF : F.noParam = true) (K : ℕ) :
    (tailForm K F).noParam = true := by
  simp [tailForm, Formula.noParam, Term.noParam, hF]

theorem instantiate_lt_var (K k : ℕ) :
    (Formula.lt (Term.num K) (.var 0)).instantiate (Term.num k) =
      .lt (Term.num K) (Term.num k) := by
  simp [Formula.instantiate, Formula.subst, Formula.bind, Term.bind, Formula.substVar]

theorem instantiate_tail_body (F : Formula) (K k : ℕ) :
    (Formula.imp (.lt (Term.num K) (.var 0)) F).instantiate (Term.num k) =
      .imp (.lt (Term.num K) (Term.num k)) (F.instantiate (Term.num k)) := by
  rw [← instantiate_lt_var]
  rfl

/-- The printer expression of `tail(p, K, k)`; it has no hole. -/
def tailPrinter (F : Formula) (K : ℕ) (p : Bytes) : Printer :=
  .cat (.str b!"1") (.cat (.hex (formulaPrinter 0 F))
    (.cat (.str b!"2") (.cat (.hex (formulaPrinter 0 (.imp (.lt (Term.num K) (.var 0)) F)))
      (.cat (.hex .numeral) (.cat (.str (baseWord (tailForm K F) p))
        (.cat (.str b!"3") (.cat (.hex (formulaPrinter 0 (.lt (Term.num K) (.var 0))))
          (.cat (.hex (.str (Term.num K).encode)) (.hex .numeral)))))))))

theorem tailPrinter_eval (F : Formula) (K : ℕ) (p : Bytes) (k : ℕ) (w : Bytes) :
    (tailPrinter F K p).eval k w = tailWord F K p k := by
  simp [tailPrinter, Printer.eval, formulaPrinter_eval, instantiate_tail_body,
    instantiate_lt_var, tailWord, mpWord, specWord, cmpWord]

theorem tailPrinter_m (F : Formula) (K : ℕ) (p : Bytes) : (tailPrinter F K p).lam.m = 0 := by
  simp [tailPrinter, Printer.lam, formulaPrinter_m]

/-- **The instance words certify the instances** beyond the cutoff of the tail. -/
@[headline]
theorem decode_tailWord {vf : Formula} {gs : List Formula} {F : Formula} {K k : ℕ} {p : Bytes}
    (hF : F.scope ≤ 1) (hFp : F.noParam = true)
    (hp : payload p (tr gs (tailForm K F)).lower = true) (hk : K < k) :
    decode (tailWord F K p k) vf gs false = some (F.instantiate (Term.num k)) := by
  have hFk : (F.instantiate (Term.num k)).scope = 0 :=
    Nat.le_zero.1 (Formula.scope_instantiate_le (B := 0) hF (Term.scope_num k))
  have hFkp := Formula.noParam_instantiate hFp (Term.noParam_num k)
  have hb : decode (baseWord (tailForm K F) p) vf gs false =
      some (.all (.imp (.lt (Term.num K) (.var 0)) F)) :=
    decode_baseWord (tailForm_scope hF K) (tailForm_noParam hFp K) hp
  have hs := decode_specWord (F := .imp (.lt (Term.num K) (Term.num k))
      (F.instantiate (Term.num k))) (by simp [Formula.scope, hFk])
    (by simp [Formula.noParam, hFkp]) (Term.ground_num k) hb (instantiate_tail_body F K k)
  exact decode_mpWord hFk hFkp hs (decode_cmpWord hk)

/-- **The dovetailing printer** (Section 3, dependence on the template). -/
@[headline] theorem dovetailPrinter : DovetailPrinter := by
  intro d hd F K hF hFp hT
  obtain ⟨p, hp⟩ := hd.base (tailForm_scope hF K) (tailForm_noParam hFp K) hT
  obtain ⟨K', p', hdv, hp'⟩ := dovetail_complete hp
  refine ⟨K + p.length, K', p', hdv, (tailPrinter F K' p').lam.a, (tailPrinter F K' p').lam.d,
    fun k hk => ⟨decode_tailWord hF hFp hp' hk, ?_⟩⟩
  have h := lengthRecursion (tailPrinter F K' p') k []
  rw [tailPrinter_eval] at h
  simpa [Cost.bound, tailPrinter_m] using h

end CDEBot.Lob
