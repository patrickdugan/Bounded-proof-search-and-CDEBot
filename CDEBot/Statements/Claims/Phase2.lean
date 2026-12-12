import CDEBot.Statements.Claims.Games
import Mathlib.Computability.Partrec

/-!
# Statements of Phase 2 (drafted in M6, frozen at gate G1)

Each item of Phase 2 of `MILESTONES.md` (M7–M12) is stated here as a proposition
(`def … : Prop`); the milestone that proves it states `theorem … : Claims.X`. Nothing here is
proved.

The statements are written against the executable interpreter of M5 for an arbitrary installation
built from a verifier formula, a ground registry and a return formula. Where a result needs
soundness, its hypotheses are the standard-model readings of (14) and (16) and correct ground
graphs (`StandardModel`); the PA-provable forms are Phase 5. Everything they use is defined in
M2–M5 or in `Claims/Support.lean` and `Claims/Games.lean`, so they are frozen at G1.

**Effectivity.** Following decision D4, finite listings and searches are executable definitions
(`listing`, `kmin`, the counterexample bound of Theorem 22). Proposition 15's tracking claim is a
`Nat.Partrec` statement on codes.
-/

namespace CDEBot.Claims

open Bytes Surface Guest Guest.Canonical Interpreter

/-! ## M7. Return-label analysis -/

/-- **Proposition 7** (source inspection distinguishes equal plays). For `|A| > 1`, `Ret` is a
function of the literal source but does not descend to observational classes: some two
observationally equal sources have different computed return sets. -/
def SourceInspection : Prop :=
  ∀ (I : Installation) (m : List Bytes), Installed.menugood m = true → 2 ≤ m.length →
    ∃ s s', ObsEq I m s s' ∧ ret m s ≠ ret m s'

/-- **Proposition 11** (leaf support). `supp : T_G ⇒ P_f` is the unique fold taking leaves to
singletons and guard nodes to binary union; its values are finite and inhabited; it preserves the
unit and the Kleisli extension, equation (2) (hence naturality and multiplication). -/
def LeafSupport : Prop :=
  ∀ (G X Y : Type),
    (∀ T : Tree G X, (Tree.supp T).Finite ∧ (Tree.supp T).Nonempty) ∧
    (∀ φ : Tree G X → Set X, (∀ a, φ (.leaf a) = {a}) →
      (∀ d b U V, φ (.node d b U V) = φ U ∪ φ V) → φ = Tree.supp) ∧
    (∀ a : X, Tree.supp (.leaf a : Tree G X) = {a}) ∧
    (∀ (T : Tree G X) (f : X → Tree G Y),
      Tree.supp (Tree.graft T f) = ⋃ x ∈ Tree.supp T, Tree.supp (f x))

/-- **Proposition 12** (soundness of the return-label wire), equation (3): every witnessed return
of `t`, against any argument, lies in `Ret(t)`. -/
def RetSoundness : Prop :=
  ∀ (I : Installation) (m : List Bytes), Installed.menugood m = true →
    ∀ t z, returnSet I m (t, z) ⊆ {a | a ∈ ret m t}

/-- **Proposition 13** (conservative support as a monad morphism). `H` is a monad; `α : T^?_G ⇒ H`
preserves the unit and grafting and lands in `P_f X + {⊤}`; `c_A ∘ α_A` after the source parser
computes exactly `Ret`; and concretization is laxly natural, `P(h) c_X(u) ⊆ c_Y(H(h)(u))`
(Section 4.2). -/
def ConservativeSupport : Prop :=
  (∀ (X Y : Type) (a : X) (f : X → HSet Y), (HSet.pure a).bind f = f a) ∧
  (∀ (X : Type) (u : HSet X), u.bind HSet.pure = u) ∧
  (∀ (X Y Z : Type) (u : HSet X) (f : X → HSet Y) (g : Y → HSet Z),
    (u.bind f).bind g = u.bind fun x => (f x).bind g) ∧
  (∀ (G X Y : Type) (T : OTree G X) (f : X → OTree G Y),
    alpha (T.graft f) = (alpha T).bind (alpha ∘ f)) ∧
  (∀ (G X : Type) (T : OTree G X), (alpha T).Finite) ∧
  (∀ (m : List Bytes) (t : Bytes), Installed.menugood m = true →
    concMenu m (alpha (parseOpaque m t)) = {a | a ∈ ret m t}) ∧
  (∀ (X Y : Type) (h : X → Y) (u : HSet X), h '' u.conc ⊆ (u.map h).conc)

/-! ## M8. Stage composition and adequacy -/

/-- **Proposition 14** (action adequacy at the installed name). At the ladder's own print the
computed return set is the singleton of the stage composite (5): `e(s_k, t) = {D_k(s_k, t)}`,
also against partial opponents. The hypothesis on short words matches the interpreter, which skips
them without decoding; both principal checkers satisfy it. -/
def ActionAdequacy : Prop :=
  ∀ (I : Installation) (m : List Bytes), Installed.menugood m = true → RejectsShort I →
    ∀ k t, returnSet I m (ladder k m, t) = {ladderMap I m k (ladder k m, t)}

/-- **Proposition 35** (trace adequacy). The writer-exception lift of (5) logs, at the installed
caller name, exactly the ordered transcript of the source's first-return trace at search
boundaries; erasing the log recovers (5) at every frame. -/
def TraceAdequacy : Prop :=
  ∀ (I : Installation) (m : List Bytes), Installed.menugood m = true → RejectsShort I →
    (∀ k t z a, Trace I m (ladder k m, t) z a →
      (liftedLadder I m k (ladder k m, t)).1 = transcript I m (ladder k m, t) z) ∧
    (∀ k x, (liftedLadder I m k x).2 = ladderMap I m k x)

/-! ## M9. Names and evidence wires -/

/-- **Proposition 8**, external parts. On literal byte strings `Q` evaluates back to the source
code, is injective, and has a computable inverse on its image; on a fixed ladder or printed
template its dependence on the budget is a fixed term context filled with `k̄` (the contexts `U`,
`V` of Section 2). The PA form `val ∘ name = id` is M21. -/
def LiteralRetraction : Prop :=
  (∀ s, (name s).evalWord = some (wordnum s)) ∧ Function.Injective name ∧
  (∀ s, unname (name s) = some s) ∧ (∀ u s, unname u = some s → name s = u) ∧
  (∀ m, Installed.menugood m = true →
    ∃ U : Term, ∀ k, name (ladder k m) = U.plug [.inl (Term.num k)]) ∧
  (∀ (p ai : Bytes) (T : Tree Bytes Bytes),
    ∃ V : Term, ∀ k, name (opponent p ai T k) = V.plug [.inl (Term.num k)])

/-- **Definition 9**, its two side conditions: in either installation the empty word is rejected,
and a word fixes its end at all larger grades (evidence wires are nested). -/
def EvidenceConventions : Prop :=
  (∀ vf gs R, ∀ I ∈ principal vf gs R, ∀ x, I.decode x [] = none) ∧
  (∀ (Γ : Type) (D : Decoder Γ) (H : Γ → Formula) (n n' : ℕ), n ≤ n' → Ev D n H ⊆ Ev D n' H)

/-- **Lemma 10** (change of source and budget). Reindexing the checker and the goal along
`v : Δ → Γ` gives the canonical isomorphism `θ_v(d, (v d, w)) = (d, w)`; being given by this
formula, it commutes with grade inclusions and further changes of source. -/
def ChangeOfSource : Prop :=
  ∀ (Γ Δ : Type) (D : Decoder Γ) (H : Γ → Formula) (v : Δ → Γ) (n : ℕ),
    ∃ θ : pullback v (Ev D n H) ≃ Ev (reindex D v) n (H ∘ v),
      ∀ q, (θ q : Δ × Bytes) = ((q : Δ × (Γ × Bytes)).1, (q : Δ × (Γ × Bytes)).2.2)

/-- **Section 3**, proof transformations: the identity is a proof transformation with the
identity grade function, and the composite of two proof transformations at a frame is one, with
the composite grade function and the composite maps on fibres. -/
def ProofTransformations : Prop :=
  (∀ (Γ : Type) (D : Decoder Γ) (H : Γ → Formula) (x : Γ),
    ∃ i : ProofTransformation D D H H x, i.ρ = id ∧ ∀ n w, (i.map n w : Bytes) = w) ∧
  (∀ (Γ : Type) (D D' D'' : Decoder Γ) (H H' H'' : Γ → Formula) (x : Γ)
    (f : ProofTransformation D D' H H' x) (g : ProofTransformation D' D'' H' H'' x),
    ∃ c : ProofTransformation D D'' H H'' x, c.ρ = g.ρ ∘ f.ρ ∧
      ∀ n w, (c.map n w : Bytes) = g.map (f.ρ n) (f.map n w))

/-- **Section 3**, closed evidence: for a single-end checker (closed or padded) the frame enters
the evidence wire only through the goal, `Ev_n(H) ≅ Γ ×_Sent Pr_n`, with `Pr_n` the words of
length at most `n` and their ends at any fixed frame `x₀`. -/
def ClosedEvidence : Prop :=
  ∀ (I : Installation), I.singleEnd = true → ∀ (x₀ : Frame) (n : ℕ) (H : Frame → Formula),
    Ev I.decode n H = {p | p.2.length ≤ n ∧ I.decode x₀ p.2 = some (H p.1)}

/-! ## M10. Soundness and protection -/

/-- **Soundness of both checkers in ℕ** (the semantic halves of Proposition 32 and Lemma 26): with
correct ground graphs and the verifier specification (16) in ℕ, every closed, padded or contextual
end is true. -/
def CheckerSoundness : Prop :=
  ∀ (pad : Bool) (vf R : Formula) (gs : List Formula), GroundSpec gs → VerifierSpec pad gs vf →
    Sound (.closed vf gs R pad) ∧ (pad = false → Sound (.contextual vf gs R))

/-- The trace code `⟨κ(c₀), …, κ(c_m)⟩` of a configuration sequence at the frame `x`. -/
def traceCode (x : Frame) (z : List Config) : ℕ :=
  Guest.listint (z.map (Config.code (wordnum x.1) (wordnum x.2)))

/-- **Proposition 15** (protection as a map to the trace wire), standard-model form. For both
checkers and every grade, joint evidence `∂^D(x, w) = J_a(x)` determines the first-return traces at
`(x, a)` and `(τx, a)`; one partial recursive operator on codes computes them on accepted inputs.
The traces are unique (`trace_unique`), so the map commutes with base change and grade
inclusions. -/
def Protection : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    ∀ I ∈ principal vf gs R, StandardModel m false vf gs I →
      ∃ f : ℕ →. ℕ, Nat.Partrec f ∧
        ∀ (x : Frame) (a : ℕ) (w : Bytes), I.decode x w = some (queryJ R x a) →
          ∃ z z', Trace I m x z a ∧ Trace I m x.swap z' a ∧
            f (Nat.pair (wordnum x.1) (Nat.pair (wordnum x.2) (Nat.pair a (wordnum w)))) =
              Part.some (Nat.pair (traceCode x z) (traceCode x.swap z'))

/-- **Theorem 2(1)** (protection). For every budget and opponent `q`, a return `a_h`, `h < r`, by
`L_k` entails a return `a_h` by `q` on the actual source of `L_k`, even when `q` may diverge. -/
def Theorem2_1 : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    ∀ I ∈ principal vf gs R, StandardModel m false vf gs I →
      ∀ k q a, a ∈ m.dropLast → a ∈ returnSet I m (ladder k m, q) →
        a ∈ returnSet I m (q, ladder k m)

/-! ## M11. Finite support and order of quantifiers -/

/-- **Theorem 21** (effective finite support). For a single-end (closed or padded) installation and
positive `k`, `|E_k| ≤ N_b(k)`; the total end decoder computes the table (9) of the exceptions with
their actions, uniformly in `k`; at `k = 0` the empty proof is rejected and `E_0 = ∅`. -/
def FiniteSupport : Prop :=
  ∀ (m : List Bytes) (pad : Bool) (vf R : Formula) (gs : List Formula),
    StandardModel m pad vf gs (.closed vf gs R pad) →
      (∀ k, 0 < k → (exceptions (.closed vf gs R pad) m k).Finite ∧
        (exceptions (.closed vf gs R pad) m k).ncard ≤ wordCount k) ∧
      (∀ k t a, (t, a) ∈ listing (.closed vf gs R pad) m k ↔
        t ∈ exceptions (.closed vf gs R pad) m k ∧
          a = ladderMap (.closed vf gs R pad) m k (ladder k m, t)) ∧
      (∀ x, (Installation.closed vf gs R pad).decode x [] = none) ∧
      exceptions (.closed vf gs R pad) m 0 = ∅

/-- **Theorem 22** (sharp order of quantifiers), its first two sentences, in `S_*`, for `r ≥ 2`
and `i < r`: at every `k > 0` some comb of depth `7(k + 1)` yields `(a_r, a_r)` (the explicit
counterexample search, `2^{7(k+1)} > N_b(k)`), so no finite cutoff is valid for all recognized
printed fallback trees; and at least `2^n - N_b(k)` of the depth-`n` combs yield `(a_r, a_r)`. The
third sentence, eventual `(a_i, a_i)` for each fixed comb, is Theorem 2(2) applied to the comb. -/
def SharpOrder : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) → 2 ≤ m.length →
      ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        (∀ k, 0 < k → ∃ u ∈ bitStrings (7 * (k + 1)),
          Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
            (dflt m)) ∧
        (¬ ∃ K, ∀ k, K < k → ∀ u,
          Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
            (act m i)) ∧
        (∀ k n, 0 < k → 2 ^ n - wordCount k ≤
          {u : List Bool | u.length = n ∧
            Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
              (dflt m)}.ncard)

/-- **Corollary 23** (computing the least cutoff for a given tree), in `S_*`. If `U` is an upper
cutoff for a recognized template, the finite search `kmin` below `U` computes the least
nonnegative cutoff for all positive common budgets; and across the combs these least cutoffs are
unbounded. -/
def LeastCutoff : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) →
      (∀ i p T U, Recognized m p i T →
        (∀ j, U < j → Coordinates (.closed vf gs R) m (ladder j m) (opponent p (act m i) T j)
          (act m i)) →
        IsLeast {K | ∀ j, K < j →
            Coordinates (.closed vf gs R) m (ladder j m) (opponent p (act m i) T j) (act m i)}
          (kmin (.closed vf gs R) m (opponent p (act m i) T) (act m i) U)) ∧
      (2 ≤ m.length → ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        ∀ K, ∃ u, ∃ j, K < j ∧
          ¬ Coordinates (.closed vf gs R) m (ladder j m) (combText p j (act m i) (dflt m) u)
            (act m i))

/-- **Proposition 24** (a direct lower bound for the printed combs), in `S_*`, with `n = |u| + 1`
guards: `64 n (n + 1) + 4 n ℓ(k) > k` forces `(a_r, a_r)` at every `k > 0`; hence every cutoff
`K` of the comb has `K ≥ 64 (m + 1)(m + 2)` and `K ≥ (m + 1) ℓ(m + 1)`. -/
def CombLowerBound : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) →
      ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        (∀ k u, 0 < k → k < 64 * (u.length + 1) * (u.length + 2) + 4 * (u.length + 1) * ell k →
          Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
            (dflt m)) ∧
        (∀ u K, (∀ j, K < j →
            Coordinates (.closed vf gs R) m (ladder j m) (combText p j (act m i) (dflt m) u)
              (act m i)) →
          64 * (u.length + 1) * (u.length + 2) ≤ K ∧ (u.length + 1) * ell (u.length + 1) ≤ K)

/-- **Section 8, unnumbered**: the proportion bound (at most `N_b(k)` of the `2^n` combs elicit a
nondefault commitment) and a failing template at any positive budget (`n = ⌊k / (2ℓ(k))⌋`). -/
def CombCounting : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) →
      ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        (∀ k n, 0 < k → {u : List Bool | u.length = n ∧
            ladderMap (.closed vf gs R) m k (ladder k m, combText p k (act m i) (dflt m) u) ≠
              dflt m}.ncard ≤ wordCount k) ∧
        (∀ k u, 0 < k → u.length = k / (2 * ell k) →
          Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
            (dflt m))

/-- **Theorem 2(3)**. In `S_*` only finitely many literal inputs yield a nondefault return at each
budget, and for `r ≥ 2` the least cutoffs are unbounded even with a fixed nondefault root and only
`a_r` at the fallback leaves (the combs). -/
def Theorem2_3 : Prop :=
  ∀ (m : List Bytes) (vf R : Formula) (gs : List Formula),
    StandardModel m false vf gs (.closed vf gs R) →
      (∀ k, (exceptions (.closed vf gs R) m k).Finite) ∧
      (2 ≤ m.length → ∀ i p, 1 ≤ i → i < m.length → validid p m = true →
        ∀ K, ∃ u, ∃ j, K < j ∧
          ¬ Coordinates (.closed vf gs R) m (ladder j m) (combText p j (act m i) (dflt m) u)
            (act m i))

/-! ## M12. Designer game and categorical packaging -/

/-- **Forward wires** (Definition 3 and Section 3): forward wires compose by composing their plays
and tensor by pairing them, and the best-response relation of the composite or tensor stays total;
representatives between discrete objects are exactly the functions, so the discrete objects
recover the forward maps. -/
def ForwardWires : Prop :=
  ∀ (X Y Z X' Y' : Type) (f : X → Y) (g : Y → Z) (f' : X' → Y'),
    (∀ σ x, ((OpenGame.fwd g).seq (OpenGame.fwd f)).play σ x = g (f x)) ∧
    (∀ x k σ σ', ((OpenGame.fwd g).seq (OpenGame.fwd f)).best x k σ σ') ∧
    (∀ σ x, ((OpenGame.fwd f).tensor (OpenGame.fwd f')).play σ x = (f x.1, f' x.2)) ∧
    (∀ x k σ σ', ((OpenGame.fwd f).tensor (OpenGame.fwd f')).best x k σ σ') ∧
    ∃ r : Annot.Rep (Annot.discrete X) (Annot.discrete Y), r.toFun = f

/-- **Proposition 5** (exposing an implementation). `Lit` is a functor on the nose and reflects
observational identification (the exposure laws), preserves products and the unit, carries a
comonad structure with identity counit and comultiplication (naturality, counit laws,
coassociativity), satisfies the quoting equation at points, and exposes a point `s : 1 → P_D` as
the byte string `s`. -/
def Exposure : Prop :=
  (∀ A : Annot, Annot.Lit.map (Annot.Rep.id A) = Annot.Rep.id (Annot.Lit A)) ∧
  (∀ (A B C : Annot) (f : Annot.Rep A B) (g : Annot.Rep B C),
    Annot.Lit.map (g.comp f) = (Annot.Lit.map g).comp (Annot.Lit.map f)) ∧
  (∀ (A B : Annot) (f g : Annot.Rep A B),
    (Annot.Lit.map f).ObsEq (Annot.Lit.map g) → f.ObsEq g) ∧
  (∀ A B : Annot, Annot.Lit (A.prod B) = (Annot.Lit A).prod (Annot.Lit B)) ∧
  Annot.Lit Annot.unit = Annot.unit ∧
  (∀ (A B : Annot) (f : Annot.Rep A B),
    f.comp (Annot.counit A) = (Annot.counit B).comp (Annot.Lit.map f) ∧
    (Annot.Lit.map (Annot.Lit.map f)).comp (Annot.comult A) =
      (Annot.comult B).comp (Annot.Lit.map f)) ∧
  (∀ A : Annot, (Annot.counit (Annot.Lit A)).comp (Annot.comult A) = Annot.Rep.id _ ∧
    (Annot.Lit.map (Annot.counit A)).comp (Annot.comult A) = Annot.Rep.id _ ∧
    (Annot.comult (Annot.Lit A)).comp (Annot.comult A) =
      (Annot.Lit.map (Annot.comult A)).comp (Annot.comult A)) ∧
  (∀ (A : Annot) (a : A.carrier),
    ((Annot.comult A).comp (Annot.Lit.map (Annot.point a))).toFun () =
      (Annot.Lit.map (Annot.Lit.map (Annot.point a))).toFun ()) ∧
  (∀ (I : Installation) (m : List Bytes) (s : Bytes),
    (Annot.Lit.map (Annot.point (A := sourceP I m) s)).toFun () = s)

/-- **Proposition 6** (the encounter). On an installed menu its values lie in `Z = Part(A)`
(distinct labels of a bad menu may share an identifier); it is the play of the forward open game
`(e × e)(id × τ)Δ`; and it is the unique swap-equivariant map with first projection `e`. -/
def Encounter : Prop :=
  ∀ (I : Installation) (m : List Bytes),
    (Installed.menugood m = true →
      ∀ x, (encounter I m x).1.Subsingleton ∧ (encounter I m x).2.Subsingleton) ∧
    (∀ σ x, ((OpenGame.fwd (Prod.map (returnSet I m) (returnSet I m))).seq
        ((OpenGame.fwd (Prod.map id Frame.swap)).seq (OpenGame.fwd fun x : Frame => (x, x)))).play
          σ x = encounter I m x) ∧
    (∀ F : Frame → Set Bytes × Set Bytes, (∀ x, F x.swap = (F x).swap) →
      (∀ x, (F x).1 = returnSet I m x) → F = encounter I m)

/-- **Definition 30**, the best-response relation (12) of the designer game:
`((s, t), (s', t'))` are related iff `s'` maximizes `v ↦ q₁(v, t)` and `t'` maximizes
`v ↦ q₂(s, v)`, with `q = u ∘ E`. -/
def DesignerBestResponse : Prop :=
  ∀ (I : Installation) (m : List Bytes) (u : Bytes × Bytes → ℝ × ℝ) (s t s' t' : total I m),
    (designerGame I m u).best () (fun _ => ()) (profile I m u s t) (profile I m u s' t') ↔
      (∀ v : total I m, (u (playE I m (v, t))).1 ≤ (u (playE I m (s', t))).1) ∧
      (∀ v : total I m, (u (playE I m (s, v))).2 ≤ (u (playE I m (s, t'))).2)

/-- **Proposition 31** (two different designer incentives), conditional on the two benchmark
outcomes. On the menu `C, D, E`, beyond a common cutoff for `Out(L_k, DU_k) = (C, C)` and
`Out(L_k, EU_k) = (D, D)`: the three programs are total, `(L_k, DU_k)` is a pure Nash profile for
CDR's payoffs, and the second designer has a strictly profitable deviation from `(L_k, EU_k)`.
Section 10 adds that the equilibrium is weak (the constant-`E` row program also earns `2`) and that
the row already plays a best response at `(L_k, EU_k)`. -/
def DesignerIncentives : Prop :=
  ∀ (vf R : Formula) (gs : List Formula) (pd pe pc : Bytes),
    let m := [b!"C", b!"D", b!"E"]
    ∀ I ∈ principal vf gs R, StandardModel m false vf gs I →
      validid pd m = true → validid pe m = true → validid pc m = true →
      let du := fun k => print pd (.node k b!"C" (.leaf b!"C") (.leaf b!"D"))
      let eu := fun k => print pe (.node k b!"D" (.leaf b!"D") (.leaf b!"E"))
      ∀ K, (∀ k, K < k → Coordinates I m (ladder k m) (du k) b!"C" ∧
          Coordinates I m (ladder k m) (eu k) b!"D") →
        ∀ k, K < k →
          ∃ (hl : ladder k m ∈ total I m) (hd : du k ∈ total I m) (he : eu k ∈ total I m)
            (hc : print pc (.leaf b!"E") ∈ total I m),
            PureNash I m cdrPayoff ⟨_, hl⟩ ⟨_, hd⟩ ∧
            (∃ v : total I m, (cdrPayoff (playE I m (⟨_, hl⟩, ⟨_, he⟩))).2 <
              (cdrPayoff (playE I m (⟨_, hl⟩, v))).2) ∧
            (cdrPayoff (playE I m (⟨_, hc⟩, ⟨_, hd⟩))).1 =
              (cdrPayoff (playE I m (⟨_, hl⟩, ⟨_, hd⟩))).1 ∧
            (∀ v : total I m, (cdrPayoff (playE I m (v, ⟨_, he⟩))).1 ≤
              (cdrPayoff (playE I m (⟨_, hl⟩, ⟨_, he⟩))).1)

end CDEBot.Claims
