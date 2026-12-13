import CDEBot.Statements.Claims.Calculus

/-!
# Statements over the abstract certificate calculus

The lifting statements use `LobData` for the installation and its provability predicate, and
`CertLaws` for the laws of its checker. `HalfBudgetPremise` describes the premise for a fixed
joint target.

`DovetailPrinter` formalizes the effective search for a tail proof and the printing of its
instances. Character-length thresholds turn those printers into encounter cutoffs.
-/

namespace CDEBot.Claims

open Bytes Surface Guest Guest.Canonical Interpreter

/-! ## Certificate-calculus interface and length calculus (external parts) -/

/-- **The length recursion**: a printer expression prints at most `a + d ℓ(k) + m |w|` bytes
for its length vector `λ = (a, d, m)`. -/
def LengthRecursion : Prop :=
  ∀ (U : Printer) (k : ℕ) (w : Bytes), (U.eval k w).length ≤ U.lam.bound k w

/-- **The thresholds `T_h(a, b)`** of inequality (3): `a + b ℓ(k) ≤ ⌊k/h⌋` once
`k ≥ max{64, 2ha, (2hb)²}`. -/
def Thresholds : Prop :=
  ∀ h a b k : ℕ, 1 ≤ h → Scheme.thresh h a b ≤ k → a + b * ell k ≤ k / h

/-- Bounded quotation takes a fixed `φ` and a quotient bound `t(k) = ⌊k/D⌋` or literal bound
`t(k) = n`. An accepted `w : φ(k̄)` with `|w| ≤ t(k)` gives a certificate of
`B^V_{t,φ}(k̄)` of length at most `|w| + a + b ℓ(k)`. Exact quotation: an accepted closed `w` of
end `F` gives a certificate of `V(⌜w⌝, ⌜F⌝)` of length at most `e_* |w|`. -/
def BoundedQuotation : Prop :=
  ∀ (vf : Formula) (gs : List Formula), vf.noParam = true → vf.scope ≤ 2 →
    (∀ (φ : Formula) (D : ℕ), φ.scope ≤ 1 → 0 < D → ∃ a b : ℕ, ∀ k w,
      decode w vf gs false = some (φ.instantiate (Term.num k)) → w.length ≤ k / D →
      ∃ q, decode q vf gs false = some (boxend vf φ k (.quot (Term.num k) (Term.num D))) ∧
        q.length ≤ w.length + a + b * ell k) ∧
    (∀ (φ : Formula) (n : ℕ), φ.scope ≤ 1 → ∃ a b : ℕ, ∀ k w,
      decode w vf gs false = some (φ.instantiate (Term.num k)) → w.length ≤ n →
      ∃ q, decode q vf gs false = some (boxend vf φ k (Term.num n)) ∧
        q.length ≤ w.length + a + b * ell k) ∧
    (∃ e : ℕ, ∀ w F, decode w vf gs false = some F →
      ∃ q, decode q vf gs false =
          some (vf.many [Term.num (wordnum w), Term.num (wordnum F.encode)]) ∧
        q.length ≤ e * w.length)

/-- The dovetailing printer of Section 3. For a formula with a tail theorem, the search
halts with a pair `(K, p)`. The instance words `tail(p, K, k)` certify
`F(k̄)` for `k > K` with length `O(1 + ℓ(k))`. -/
def DovetailPrinter : Prop :=
  ∀ d, CertLaws d → ∀ (F : Formula) (K : ℕ), F.scope ≤ 1 → F.noParam = true →
    d.Thm (tailForm K F) → ∃ n K' p, dovetail d.gs F n = some (K', p) ∧ ∃ a b : ℕ, ∀ k, K' < k →
      decode (tailWord F K' p k) d.vf d.gs false = some (F.instantiate (Term.num k)) ∧
        (tailWord F K' p k).length ≤ a + b * ell k

/-! ## Half-budget lifting and logarithmic certificates -/

/-- The conclusion of **Lemma 3.1** for the data `d`: from `⊢ ∀k > K₀ (□*_{⌊k/2⌋} F(k) → F(k))`,
a cutoff `K` with `⊢ ∀k > K F(k)` and closed `S_*` certificates of `[F]_k` of length at most
`a_F + b_F ℓ(k)` for `k > K`. -/
def HalfBudgetLifting (d : LobData) : Prop :=
  ∀ (F : Formula) (K₀ : ℕ), F.scope ≤ 1 → F.noParam = true →
    d.Thm (tailForm K₀ (.imp (boxHalf d.vf F) F)) →
    ∃ K, d.Thm (tailForm K F) ∧ ∃ a b : ℕ, ∃ gen : ℕ → Bytes, ∀ k, K < k →
      decode (gen k) d.vf d.gs false = some (F.instantiate (Term.num k)) ∧
        (gen k).length ≤ a + b * ell k

/-- **Lemma 3.1** (half-budget lifting) for every installation satisfying the interface. -/
def HalfBudgetLiftingLaw : Prop := ∀ d, CertLaws d → HalfBudgetLifting d

/-- The frames `x_k = (s_k, t_k)` of the ladder against the printed opponent. -/
def templateFrame (m : List Bytes) (p ai : Bytes) (T : Tree Bytes Bytes) (k : ℕ) : Frame :=
  (ladder k m, opponent p ai T k)

/-- **Common first action** (different priorities below a common first choice). Two orderings of an
installed menu of size at least two with common first action `a` give `(a, a)` on a tail, assuming
the half-budget premise of each ordered pair; one cutoff serves all such pairs. -/
def CommonFirstCutoff : Prop :=
  ∀ d m, CertLaws d → Installed.menugood m = true → 2 ≤ m.length →
    (∀ m₁ m₂ a, m₁.Perm m → m₂.Perm m → m₁.head? = some a → m₂.head? = some a →
      HalfBudgetPremise d d.ret (fun k => (ladder k m₁, ladder k m₂)) a) →
    ∃ K, ∀ k, K < k → ∀ m₁ m₂ a, m₁.Perm m → m₂.Perm m → m₁.head? = some a →
      m₂.head? = some a → Coordinates d.closedI m (ladder k m₁) (ladder k m₂) a

end CDEBot.Claims
