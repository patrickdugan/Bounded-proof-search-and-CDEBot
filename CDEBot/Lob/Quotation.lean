import CDEBot.Lob.Certs

/-!
# Bounded and exact quotation (M13)

The external parts of Proposition 33 (`boundedQuotation`):

* the bounded quotation of an accepted `w : φ(k̄)` with `|w| ≤ t(k)` is printed by the printer
  expression `quotPrinter`, which uses its input once; by the length recursion its length is
  `|w| + a + b ℓ(k)`;
* the exact quotation of an accepted closed `w` has length linear in `|w|`, since the codes
  `⌜w⌝` and `⌜F⌝` have numerals of length `O(|w|)` and the verifier is fixed.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract

/-! ## Accepted ends -/

/-- **An accepted end is closed and has no template arguments.** -/
theorem end_of_cert {w : Bytes} {vf : Formula} {gs : List Formula} {pad : Bool} {fuel p q : ℕ}
    {e : Formula} (h : cert w vf gs pad fuel p = some (q, e)) :
    e.noParam = true ∧ e.scope = 0 := by
  cases fuel with
  | zero => simp [cert] at h
  | succ f =>
    rw [cert_succ] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨tag, -, h⟩ := h
    by_cases htg : tag < 48 ∨ 53 < tag
    · simp [htg] at h
    simp only [htg, ↓reduceIte, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, raw⟩, -, fend, hfend, h⟩ := h
    by_cases hsc : fend.scope ≠ 0
    · simp [hsc] at h
    simp only [hsc, ↓reduceIte] at h
    have hb : RecBound w (cert w vf gs pad f) := fun x y e hc => by
      have := cert_transport w vf gs pad f x y e hc
      exact ⟨by omega, this.2.1⟩
    obtain ⟨p2, h2⟩ : ∃ p2, certBody w vf gs (cert w vf gs pad f) tag fend p2 = some (q, e) := by
      split_ifs at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨p2, -, h⟩ := h
        exact ⟨p2, h⟩
      · exact ⟨_, h⟩
    obtain ⟨rfl, -⟩ := certBody_transport hb h2
    exact ⟨(Formula.noParam_iff _).2 (readFormulaAll_spec hfend).1, by simpa using hsc⟩

theorem end_of_decode {w : Bytes} {vf : Formula} {gs : List Formula} {pad : Bool} {e : Formula}
    (h : decode w vf gs pad = some e) : e.noParam = true ∧ e.scope = 0 :=
  end_of_cert (cert_of_decode h)

theorem noParam_of_instantiate {f : Formula} {t : Term} (h : (f.instantiate t).noParam = true) :
    f.noParam = true :=
  (Formula.noParam_iff f).2 (fNoParam_of_bind f (n := 0) ((Formula.noParam_iff _).1 h))

/-! ## The bounded box as a template -/

/-- The template `∃z (len(z) < S(L) ∧ V(z, inst(⌜φ⌝, x)))` with the bound `L` in the budget slot
(slot `1` under the binder). -/
def boxT (vf φ : Formula) (L : Term) : Formula :=
  .ex (.and (.lt (.len (.var 0)) (.succ L))
    (vf.many [.var 0, .inst (Term.num (wordnum φ.encode)) (.var 1)]))

theorem boxDiv_eq (vf φ : Formula) (D : ℕ) :
    boxDiv vf φ D = boxT vf φ (.quot (.var 1) (Term.num D)) := rfl

theorem many_slot_bind {vf : Formula} (hvs : vf.scope ≤ 2) {c : Term} (hc : c.scope = 0)
    (k : ℕ) :
    (vf.many [.var 0, .inst c (.var 1)]).bind (Formula.substVar 0 (Term.num k) 1)
        (fun _ j => .param j) (fun _ j => .param j) 1 =
      vf.many [.var 0, .inst c ((Term.num k).shift 1 0)] := by
  unfold Formula.many
  rw [Formula.bind_bind]
  refine Formula.bind_congr vf 0 (fun m i _ hi => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Nat.sub_zero] at hi ⊢
  rcases (show i < m ∨ i = m ∨ i = m + 1 by omega) with h | rfl | rfl
  · simp [Formula.manyVar, Formula.substVar, h, Term.bind, show i < m + 1 by omega]
  · simp [Formula.manyVar, Formula.substVar, Term.bind]
  · simp [Formula.manyVar, Formula.substVar, Term.bind, Term.shift, Term.bind_closed hc]
    omega

theorem boxT_instantiate {vf φ : Formula} (hvs : vf.scope ≤ 2) {L lim : Term} {k : ℕ}
    (hL : L.bind (Formula.substVar 0 (Term.num k) 1 1) Term.param = lim.shift 1 0) :
    (boxT vf φ L).instantiate (Term.num k) = boxend vf φ k lim := by
  have := many_slot_bind hvs (Term.scope_num (wordnum φ.encode)) k
  simp only [boxT, boxend, Formula.instantiate, Formula.subst, Formula.bind, Term.bind,
    Nat.zero_add] at this ⊢
  rw [this, hL]
  simp [Formula.substVar]

/-! ## The bounded quotation printer -/

/-- The printer expression of the bounded quotation `Q_{φ,t,k}(w)` with the template end `B` and
the budget instruction `ins`; it uses the input word once. -/
def quotPrinter (B φ : Formula) (ins : Bytes) : Printer :=
  .cat (.str b!"4") (.cat (.hex (formulaPrinter 0 B)) (.cat (.hex (.str φ.encode))
    (.cat (.hex .numeral) (.cat (.hex (.str ins)) .hole))))

theorem quotPrinter_eval (B φ : Formula) (ins : Bytes) (k : ℕ) (w : Bytes) :
    (quotPrinter B φ ins).eval k w = quotWord (B.instantiate (Term.num k)) φ k ins w := by
  simp [quotPrinter, Printer.eval, formulaPrinter_eval, quotWord]

theorem quotPrinter_m (B φ : Formula) (ins : Bytes) : (quotPrinter B φ ins).lam.m = 1 := by
  simp [quotPrinter, Printer.lam, formulaPrinter_m]

/-- The length of a bounded quotation: `|w| + a + b ℓ(k)` for the length vector of the printer. -/
theorem length_quot_le {B φ : Formula} {ins : Bytes} {k : ℕ} {w : Bytes} {E : Formula}
    (hB : B.instantiate (Term.num k) = E) :
    (quotWord E φ k ins w).length ≤
      w.length + (quotPrinter B φ ins).lam.a + (quotPrinter B φ ins).lam.d * ell k := by
  have h := lengthRecursion (quotPrinter B φ ins) k w
  rw [quotPrinter_eval, hB] at h
  simp only [Cost.bound, quotPrinter_m, one_mul] at h
  omega

/-! ## Lengths of codes -/

theorem foldl_wordnum_lt (w : Bytes) : ∀ a : ℕ,
    w.foldl (fun n c => 256 * n + c.toNat) a < (a + 1) * 256 ^ w.length := by
  induction w with
  | nil => intro a; simp
  | cons c w ih =>
    intro a
    have hc := UInt8.toNat_lt c
    have := ih (256 * a + c.toNat)
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    calc _ < (256 * a + c.toNat + 1) * 256 ^ w.length := this
      _ ≤ ((a + 1) * 256) * 256 ^ w.length := Nat.mul_le_mul_right _ (by norm_num at hc; omega)
      _ = (a + 1) * (256 ^ w.length * 256) := by ring

theorem ell_wordnum_le (w : Bytes) : ell (wordnum w) ≤ 8 * w.length + 8 := by
  have h := foldl_wordnum_lt w 1
  have h2 : wordnum w < 2 ^ (8 * w.length + 8) := by
    calc wordnum w < (1 + 1) * 256 ^ w.length := h
      _ ≤ 2 ^ (8 * w.length + 8) := by
        rw [show 8 * w.length + 8 = 8 * w.length + 1 + 7 by ring, pow_add, pow_add, pow_mul]
        norm_num
        nlinarith [Nat.one_le_two_pow (n := 8 * w.length), Nat.pow_le_pow_left
          (show 1 ≤ 256 by norm_num) w.length]
  unfold ell
  have := Nat.size_le.2 h2
  omega

theorem length_num_wordnum_le (w : Bytes) :
    (Term.num (wordnum w)).encode.length ≤ 56 * w.length + 57 := by
  have := num_encode_le_ell (wordnum w)
  have := ell_wordnum_le w
  omega

/-! ## Encodings of substitution instances -/

theorem Term.length_encode_bind_le {σ π : ℕ → Term} {M : ℕ} (hM : 1 ≤ M) : ∀ t : Term,
    t.noParam = true → (∀ i < t.scope, (σ i).encode.length ≤ M * (Term.var i).encode.length) →
      (t.bind σ π).encode.length ≤ M * t.encode.length := by
  intro t
  induction t with
  | var i => intro _ h; exact h i (by simp [Term.scope])
  | zero => intro _ _; simp [Term.bind, Term.encode]; omega
  | param j => intro h; simp [Term.noParam] at h
  | succ t ih | dec t ih | len t ih | d t ih | beta t ih =>
    intro hp h
    have := ih hp (fun i hi => h i (by simpa [Term.scope]))
    simp only [Term.bind, Term.encode, List.length_append, List.length_cons, List.length_nil]
    nlinarith
  | add t u iht ihu | mul t u iht ihu | cat t u iht ihu | quot t u iht ihu | inst t u iht ihu =>
    intro hp h
    simp only [Term.noParam, Bool.and_eq_true] at hp
    have h1 := iht hp.1 (fun i hi => h i (by simp [Term.scope]; omega))
    have h2 := ihu hp.2 (fun i hi => h i (by simp [Term.scope]; omega))
    simp only [Term.bind, Term.encode, List.length_append, List.length_cons, List.length_nil]
    nlinarith
  | good a b c e iha ihb ihc ihe =>
    intro hp h
    simp only [Term.noParam, Bool.and_eq_true] at hp
    have h1 := iha hp.1.1.1 (fun i hi => h i (by simp [Term.scope]; omega))
    have h2 := ihb hp.1.1.2 (fun i hi => h i (by simp [Term.scope]; omega))
    have h3 := ihc hp.1.2 (fun i hi => h i (by simp [Term.scope]; omega))
    have h4 := ihe hp.2 (fun i hi => h i (by simp [Term.scope]; omega))
    simp only [Term.bind, Term.encode, List.length_append, List.length_cons, List.length_nil]
    nlinarith

theorem Formula.length_encode_bind_le {σ πt : ℕ → ℕ → Term} {πf : ℕ → ℕ → Formula} {M : ℕ}
    (hM : 1 ≤ M) : ∀ (f : Formula) (n : ℕ), f.noParam = true →
      (∀ m i, n ≤ m → i < m - n + f.scope →
        (σ m i).encode.length ≤ M * (Term.var i).encode.length) →
      (f.bind σ πt πf n).encode.length ≤ M * f.encode.length := by
  intro f
  induction f with
  | eq a b | lt a b =>
    intro n hp h
    simp only [Formula.noParam, Bool.and_eq_true] at hp
    have h1 := Term.length_encode_bind_le (π := πt n) hM a hp.1
      (fun i hi => h n i le_rfl (by simp [Formula.scope]; omega))
    have h2 := Term.length_encode_bind_le (π := πt n) hM b hp.2
      (fun i hi => h n i le_rfl (by simp [Formula.scope]; omega))
    simp only [Formula.bind, Formula.encode, List.length_append, List.length_cons,
      List.length_nil]
    nlinarith
  | falsum => intro _ _ _; simp [Formula.bind, Formula.encode]; omega
  | param j => intro _ h; simp [Formula.noParam] at h
  | imp p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    intro n hp h
    simp only [Formula.noParam, Bool.and_eq_true] at hp
    have h1 := ihp n hp.1 (fun m i hm hi => h m i hm (by simp [Formula.scope]; omega))
    have h2 := ihq n hp.2 (fun m i hm hi => h m i hm (by simp [Formula.scope]; omega))
    simp only [Formula.bind, Formula.encode, List.length_append, List.length_cons,
      List.length_nil]
    nlinarith
  | all p ih | ex p ih =>
    intro n hp h
    have h1 := ih (n + 1) hp (fun m i hm hi => h m i (by omega) (by simp [Formula.scope]; omega))
    simp only [Formula.bind, Formula.encode, List.length_append, List.length_cons,
      List.length_nil]
    nlinarith

theorem length_var_pos (i : ℕ) : 1 ≤ (Term.var i).encode.length := by simp [Term.encode]

/-- The encoding of `V(a, b)` for closed `a, b` is at most `(1 + |a| + |b|) |V|` long. -/
theorem length_many_two_le {vf : Formula} (hvf : vf.noParam = true) (hvs : vf.scope ≤ 2)
    {a b : Term} (ha : a.scope = 0) (hb : b.scope = 0) :
    (vf.many [a, b]).encode.length ≤
      (1 + a.encode.length + b.encode.length) * vf.encode.length := by
  unfold Formula.many
  refine Formula.length_encode_bind_le (by omega) vf 0 hvf (fun m i _ hi => ?_)
  have hv := length_var_pos i
  simp only [Formula.manyVar]
  split_ifs with h
  · nlinarith
  · rcases (show i - m = 0 ∨ i - m = 1 by omega) with h0 | h0 <;>
      simp [h0, Term.shift_closed ha, Term.shift_closed hb] <;> nlinarith

/-! ## Proposition 33, external parts -/

/-- **Proposition 33**, external parts: bounded quotation with a quotient or a literal bound,
and exact quotation. -/
@[headline] theorem boundedQuotation : BoundedQuotation := by
  intro vf gs hvf hvs
  refine ⟨fun φ D hφ hD => ?_, fun φ n hφ => ?_, ?_⟩
  · refine ⟨(quotPrinter (boxDiv vf φ D) φ (b!"1" ++ (Term.num D).encode)).lam.a,
      (quotPrinter (boxDiv vf φ D) φ (b!"1" ++ (Term.num D).encode)).lam.d,
      fun k w hw hlen => ?_⟩
    have hφp := noParam_of_instantiate (end_of_decode hw).1
    refine ⟨_, decode_quotWord_div hvf hvs hφ hφp hD hw hlen, length_quot_le ?_⟩
    rw [boxDiv_eq]
    exact boxT_instantiate hvs (by simp [Term.bind, Formula.substVar, Term.shift])
  · refine ⟨(quotPrinter (boxT vf φ (Term.num n)) φ (b!"0" ++ (Term.num n).encode)).lam.a,
      (quotPrinter (boxT vf φ (Term.num n)) φ (b!"0" ++ (Term.num n).encode)).lam.d,
      fun k w hw hlen => ?_⟩
    have hφp := noParam_of_instantiate (end_of_decode hw).1
    exact ⟨_, decode_quotWord_lit hvf hvs hφ hφp hw hlen, length_quot_le
      (boxT_instantiate hvs (by simp))⟩
  · refine ⟨340 * vf.encode.length + 2, fun w F hw => ?_⟩
    refine ⟨_, decode_exactWord hvf hvs hw, ?_⟩
    have hw2 := length_of_decode hw
    have h1 := length_num_wordnum_le w
    have h2 := length_num_wordnum_le F.encode
    have hE := length_many_two_le hvf hvs (Term.scope_num (wordnum w))
      (Term.scope_num (wordnum F.encode))
    set V := vf.encode.length
    set E := vf.many [Term.num (wordnum w), Term.num (wordnum F.encode)]
    have hM : 1 + (Term.num (wordnum w)).encode.length +
        (Term.num (wordnum F.encode)).encode.length ≤ 170 * w.length := by omega
    have hEV : E.encode.length ≤ 170 * w.length * V :=
      hE.trans (Nat.mul_le_mul_right V hM)
    simp only [exactWord, List.length_append, length_xfield]
    simp only [List.length_cons, List.length_nil]
    nlinarith

end CDEBot.Lob
