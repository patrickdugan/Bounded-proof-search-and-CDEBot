import CDEBot.Statements.Claims.Calculus

/-!
# Statements of Phase 3 (drafted in M6, revised and frozen at M13)

Each item of Phase 3 of `MILESTONES.md` (M13–M16) is stated here as a proposition
(`def … : Prop`); the milestone that proves it states `theorem … : Claims.X`. Nothing here is
proved.

The statements are written over `LobData` (`Claims/Lob.lean`): a provability predicate on
Foundation sentences and the formulas of an installation (decision D5). Their hypothesis is the
certificate-calculus interface `CertLaws` of `Claims/Calculus.lean`, which M13 checks against the
APIs planned for M18–M20. Lemmas 16 and 25 enter through their premise displays (`Premise8`,
`ContextualPremise`), as gate G2 requires.

**Effectivity** (decision D3, Appendix F.4) is stated once, separately: `DovetailPrinter` says
that the dovetailing search finds a tail proof of every formula that has one and prints its
instance words. Every cutoff and certificate generator of Phase 3 is the output of this printer
on a tail theorem that the corresponding proof derives, maximized with thresholds `T_h`.
-/

namespace CDEBot.Claims

open Bytes Surface Guest Guest.Canonical Interpreter

/-! ## M13. Certificate-calculus interface and length calculus (external parts) -/

/-- **The length recursion (17)**: a printer expression prints at most `a + d ℓ(k) + m |w|` bytes
for its length vector `λ = (a, d, m)`. -/
def LengthRecursion : Prop :=
  ∀ (U : Printer) (k : ℕ) (w : Bytes), (U.eval k w).length ≤ U.lam.bound k w

/-- **The numeral bounds** `ℓ(k) ≤ |k̄| ≤ c_num (1 + ℓ(k))` of the binary Horner printer. -/
def NumeralBounds : Prop :=
  ∀ k : ℕ, ell k ≤ (Term.num k).encode.length ∧
    (Term.num k).encode.length ≤ Printer.cnum * (1 + ell k)

/-- **The thresholds `T_h(a, b)`** of Appendix B.2: `a + b ℓ(k) ≤ ⌊k/h⌋` once
`k ≥ max{64, 2ha, (2hb)²}`. -/
def Thresholds : Prop :=
  ∀ h a b k : ℕ, 1 ≤ h → Scheme.thresh h a b ≤ k → a + b * ell k ≤ k / h

/-- **Proposition 33**, external parts (its PA-uniform form is the interface field
`CertLaws.uniform`). Bounded quotation: for a fixed `φ` and a quotient bound `t(k) = ⌊k/D⌋` or a
literal bound `t(k) = n`, an accepted `w : φ(k̄)` with `|w| ≤ t(k)` gives a certificate of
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

/-- **The dovetailing printer** (Appendix F.4, decision D3). For a formula with a tail theorem,
the dovetailing search halts with a pair `(K, p)`, and the instance words `tail(p, K, k)` certify
`F(k̄)` for `k > K` with length `O(1 + ℓ(k))`. -/
def DovetailPrinter : Prop :=
  ∀ d, CertLaws d → ∀ (F : Formula) (K : ℕ), F.scope ≤ 1 → F.noParam = true →
    d.Thm (tailForm K F) → ∃ n K' p, dovetail d.gs F n = some (K', p) ∧ ∃ a b : ℕ, ∀ k, K' < k →
      decode (tailWord F K' p k) d.vf d.gs false = some (F.instantiate (Term.num k)) ∧
        (tailWord F K' p k).length ≤ a + b * ell k

/-! ## M14. Half-budget lifting and logarithmic certificates -/

/-- The conclusion of **Lemma 17** for the data `d`: from `⊢ ∀k > K₀ (□*_{⌊k/2⌋} F(k) → F(k))`,
a cutoff `K` with `⊢ ∀k > K F(k)` and closed `S_*` certificates of `[F]_k` of length at most
`a_F + b_F ℓ(k)` for `k > K`. -/
def HalfBudgetLifting (d : LobData) : Prop :=
  ∀ (F : Formula) (K₀ : ℕ), F.scope ≤ 1 → F.noParam = true →
    d.Thm (tailForm K₀ (.imp (boxHalf d.vf F) F)) →
    ∃ K, d.Thm (tailForm K F) ∧ ∃ a b : ℕ, ∃ gen : ℕ → Bytes, ∀ k, K < k →
      decode (gen k) d.vf d.gs false = some (F.instantiate (Term.num k)) ∧
        (gen k).length ≤ a + b * ell k

/-- **Lemma 17** (closed half-budget lifting) for every installation satisfying the interface. -/
def Lemma17 : Prop := ∀ d, CertLaws d → HalfBudgetLifting d

/-- The frames `x_k = (s_k, t_k)` of the ladder against the printed opponent. -/
def templateFrame (m : List Bytes) (p ai : Bytes) (T : Tree Bytes Bytes) (k : ℕ) : Frame :=
  (ladder k m, opponent p ai T k)

/-- **Theorem 18** (logarithmic certificates in `S_*`). For a recognized template, assuming its
premise (8) (Lemma 16): closed certificates of the two installed calls, `J_{a_i}(x_k)` at `x_k`
and the root query `Y_{a_i}(τx_k)` at `τx_k`, of length `O(1 + ℓ(k))` on a tail. -/
def Theorem18 : Prop :=
  ∀ d m p i T, CertLaws d → Installed.menugood m = true → Recognized m p i T →
    Premise8 d d.ret (templateFrame m p (act m i) T) (act m i) →
    ∃ K a b : ℕ, ∃ gen : ℕ → Bytes × Bytes, ∀ k, K < k →
      let x := templateFrame m p (act m i) T k
      d.closedI.decode x (gen k).1 = some (queryJ d.ret x (Installed.aid (act m i))) ∧
      d.closedI.decode x.swap (gen k).2 =
        some (queryY d.ret x.swap (Installed.aid (act m i))) ∧
      (gen k).1.length ≤ a + b * ell k ∧ (gen k).2.length ≤ a + b * ell k

/-- **Corollary 19** (lengths of the first accepted words). Under the hypotheses of Theorem 18,
each of the two searches finds a first accepted word of length `Θ(ℓ(k))` on a tail. -/
def Corollary19 : Prop :=
  ∀ d m p i T, CertLaws d → Installed.menugood m = true → Recognized m p i T →
    Premise8 d d.ret (templateFrame m p (act m i) T) (act m i) →
    ∃ K c C : ℕ, 0 < c ∧ ∀ k, K < k →
      let x := templateFrame m p (act m i) T k
      ∃ w₁ w₂, search d.closedI x k (queryJ d.ret x (Installed.aid (act m i))) = some w₁ ∧
        search d.closedI x.swap k (queryY d.ret x.swap (Installed.aid (act m i))) = some w₂ ∧
        ell k ≤ c * w₁.length ∧ w₁.length ≤ C * ell k ∧
        ell k ≤ c * w₂.length ∧ w₂.length ≤ C * ell k

/-- **Theorem 2(2)**. In `S_*`, each recognized template whose premise (8) holds coordinates at
`a_i` beyond a cutoff; a finite collection of templates has a common cutoff. (The word lengths are
Corollary 19.) -/
def Theorem2_2 : Prop :=
  ∀ d m, CertLaws d → Installed.menugood m = true →
    ∀ (S : List (Bytes × ℕ × Tree Bytes Bytes)),
      (∀ c ∈ S, Recognized m c.1 c.2.1 c.2.2 ∧
        Premise8 d d.ret (templateFrame m c.1 (act m c.2.1) c.2.2) (act m c.2.1)) →
      ∃ K, ∀ k, K < k → ∀ c ∈ S,
        Coordinates d.closedI m (ladder k m) (opponent c.1 (act m c.2.1) c.2.2 k) (act m c.2.1)

/-- **Corollary 20** (different priorities below a common first choice). Two orderings of an
installed menu of size at least two with common first action `a` give `(a, a)` on a tail, assuming
the premise (8) of each ordered pair; one cutoff serves all such pairs. -/
def Corollary20 : Prop :=
  ∀ d m, CertLaws d → Installed.menugood m = true → 2 ≤ m.length →
    (∀ m₁ m₂ a, m₁.Perm m → m₂.Perm m → m₁.head? = some a → m₂.head? = some a →
      Premise8 d d.ret (fun k => (ladder k m₁, ladder k m₂)) a) →
    ∃ K, ∀ k, K < k → ∀ m₁ m₂ a, m₁.Perm m → m₂.Perm m → m₁.head? = some a →
      m₂.head? = some a → Coordinates d.closedI m (ladder k m₁) (ladder k m₂) a

/-! ## M15. Contextual installation -/

/-- **Lemma 26** (conservative elaboration), interface level. The converse: prefixing `@` to a
closed word of end `H` gives a contextual certificate of `H` at every frame. Erasure: under the
interface, every accepted contextual end is a theorem. (Primitive recursiveness is the executable
definition `elaborate`; soundness in ℕ is `CheckerSoundness`.) -/
def Lemma26 : Prop :=
  (∀ w s t vf gs, elaborate (64 :: w) s t vf gs = decode w vf gs false) ∧
  (∀ d, CertLaws d → ∀ x c H, d.contextualI.decode x c = some H → d.Thm H)

/-- **Theorem 27** (one contextual cutoff for all recognized trees), assuming the contextual
premise of each priority (Lemma 25 with the rank construction). There is `K_A` and, for each
`i < r`, a closed word `p_i` such that at every `k > K_A` and every `t` with `g_i(k, t) = 1` the
words `dadb@p_i` and `pdsdb@p_i` certify the two local queries and the encounter coordinates at
`a_i`; and for `r ≥ 2` the literal nondefault partners at each such `k` are infinitely many.
Reciprocation at every budget is Theorem 2(1). -/
def Theorem27 : Prop :=
  ∀ d m, CertLaws d → Installed.menugood m = true →
    (∀ i, 1 ≤ i → i < m.length → ContextualPremise d m i) →
    ∃ K : ℕ, ∃ pw : ℕ → Bytes, ∀ k, K < k →
      (∀ i t, 1 ≤ i → i < m.length → good m i k t = true →
        let x := (ladder k m, t)
        d.contextualI.decode x (b!"dadb@" ++ pw i) =
          some (queryJ d.retLoc x (Installed.aid (act m i))) ∧
        d.contextualI.decode x.swap (b!"pdsdb@" ++ pw i) =
          some (queryY d.retLoc x.swap (Installed.aid (act m i))) ∧
        Coordinates d.contextualI m (ladder k m) t (act m i)) ∧
      (2 ≤ m.length → (exceptions d.contextualI m k).Infinite)

/-- **Theorem 2(4)**. In the contextual installation one cutoff `K_A` works for every canonical
recognized tree of the menu, across all `i < r` and all `k > K_A`, with a fixed pair of submitted
words per priority. -/
def Theorem2_4 : Prop :=
  ∀ d m, CertLaws d → Installed.menugood m = true →
    (∀ i, 1 ≤ i → i < m.length → ContextualPremise d m i) →
    ∃ K : ℕ, ∃ w₁ w₂ : ℕ → Bytes, ∀ k, K < k → ∀ i p T, Recognized m p i T →
      let x := (ladder k m, opponent p (act m i) T k)
      d.contextualI.decode x (w₁ i) = some (queryJ d.retLoc x (Installed.aid (act m i))) ∧
      d.contextualI.decode x.swap (w₂ i) =
        some (queryY d.retLoc x.swap (Installed.aid (act m i))) ∧
      Coordinates d.contextualI m (ladder k m) (opponent p (act m i) T k) (act m i)

/-- **Section 9.3**, no uniform closed section: no common tail carries closed certificates within
budget of the joint queries for all combs at once (it would give infinitely many nondefault
partners at one budget, against Theorem 21). -/
def NoUniformClosedSection : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) → 2 ≤ m.length →
      ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        ¬ ∃ K, ∀ k, K < k → ∀ u, ∃ w, w.length ≤ k ∧
          let x := (ladder k m, combText p k (act m i) (dflt m) u)
          (Installation.closed vf gs R).decode x w = some (queryJ R x (Installed.aid (act m i)))

/-- **Proposition 29** (comparison at a fixed arithmetic endpoint). Closed evidence embeds in
contextual evidence at cost one character; under the interface, contextual evidence at a frame
transforms to closed evidence of the same end with a frame-dependent monotone grade map; for
`r ≥ 2`, beyond `K_A`, no single grade map works across all frames, even on the successful joint
queries of one fixed priority. -/
def Proposition29 : Prop :=
  (∀ (d : LobData) x w H, d.closedI.decode x w = some H →
    d.contextualI.decode x (64 :: w) = some H ∧ (64 :: w).length = w.length + 1) ∧
  (∀ d, CertLaws d → ∀ x, ∃ ρ : ℕ → ℕ, Monotone ρ ∧ ∀ c H, d.contextualI.decode x c = some H →
    ∃ e, d.closedI.decode x e = some H ∧ e.length ≤ ρ c.length) ∧
  (∀ d m, CertLaws d → Installed.menugood m = true → 2 ≤ m.length →
    (∀ i, 1 ≤ i → i < m.length → ContextualPremise d m i) →
    ∃ K, ∀ k, K < k → ∀ i, 1 ≤ i → i < m.length →
      ¬ ∃ ρ : ℕ → ℕ, ∀ t c, good m i k t = true →
        d.contextualI.decode (ladder k m, t) c =
            some (queryJ d.retLoc (ladder k m, t) (Installed.aid (act m i))) →
          ∃ e, d.closedI.decode (ladder k m, t) e =
              some (queryJ d.retLoc (ladder k m, t) (Installed.aid (act m i))) ∧
            e.length ≤ ρ c.length)

/-! ## M16. The padded checker (Lemma 34 is stated in `Claims/Compared.lean`) -/

/-- **Appendix C**, the padded checker, external parts. Exact quotation stays linear for a verifier
whose outer connective is not a conjunction (the manuscript's `V†` is an implication);
logarithmic specialization fails already for `T(x) = (x = x) ∧ (0 = 0)` (every word for `[T]_k`
is longer than `k`); the closed box at half budget is empty for `F(x) = (x ≠ x) ∧ (0 = 0)`; and
no nondefault joint goal succeeds at any positive budget, so `E_k = ∅`. -/
def PaddedChecker : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    (vf.noParam = true → vf.scope ≤ 2 → isConj vf = false →
      ∃ e : ℕ, ∀ w F, decode w vf gs true = some F →
        ∃ q, decode q vf gs true =
            some (vf.many [Term.num (wordnum w), Term.num (wordnum F.encode)]) ∧
          q.length ≤ e * w.length) ∧
    (∀ k w, 0 < k → decode w vf gs true =
        some (.and (.eq (Term.num k) (Term.num k)) (.eq .zero .zero)) → k < w.length) ∧
    (∀ k w, 0 < k → w.length ≤ k / 2 → decode w vf gs true ≠
        some (.and (.neg (.eq (Term.num k) (Term.num k))) (.eq .zero .zero))) ∧
    (StandardModel m true vf gs (.closed vf gs R true) → ∀ k, 0 < k →
      exceptions (.closed vf gs R true) m k = ∅)

end CDEBot.Claims
