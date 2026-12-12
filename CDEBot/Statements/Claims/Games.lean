import CDEBot.Statements.Claims.Support
import Mathlib.Basic.Real.Basic

/-!
# Open games, exposure and the designer game (Definitions 3 and 30, M6)

Plain structures with the universal properties the manuscript uses (decision 3 of `MILESTONES.md`
recommends plain structures first):

* `OpenGame X S Y R`: strategies, play, coplay and best response (Definition 3), with sequential
  composition `seq` and the tensor `tensor` of Ghani, Hedges, Winschel and Zahn, the forward wire
  `fwd f`, the utility-maximising decision `decision`, and the closing payoff box;
* annotated carriers `(X, ∼_X)` with representative maps, their observational equality, and the
  exposure `Lit (X, ∼) = (X, =)` (Proposition 5);
* the designer game of Definition 30 and its pure Nash profiles.
-/

namespace CDEBot.Claims

open Bytes Surface Guest Guest.Canonical Interpreter

/-! ## Open games -/

/-- An open game `G : (X, S) → (Y, R)`: a strategy set, play `Σ × X → Y`, coplay
`Σ × X × R → S`, and a best-response relation `B(x, k) ⊆ Σ²` for each state `x` and continuation
`k : Y → R` (Definition 3). -/
structure OpenGame (X S Y R : Type) where
  Strat : Type
  play : Strat → X → Y
  coplay : Strat → X → R → S
  best : X → (Y → R) → Strat → Strat → Prop

namespace OpenGame

variable {X S Y R Z Q X' S' Y' R' : Type}

/-- Sequential composition `H ∘ G`: the first game sees the continuation through the second. -/
def seq (H : OpenGame Y R Z Q) (G : OpenGame X S Y R) : OpenGame X S Z Q where
  Strat := G.Strat × H.Strat
  play σ x := H.play σ.2 (G.play σ.1 x)
  coplay σ x q := G.coplay σ.1 x (H.coplay σ.2 (G.play σ.1 x) q)
  best x k σ σ' :=
    G.best x (fun y => H.coplay σ.2 y (k (H.play σ.2 y))) σ.1 σ'.1 ∧
      H.best (G.play σ.1 x) k σ.2 σ'.2

/-- The symmetric tensor `G ⊗ H`: each game sees the continuation with the other's play fixed. -/
def tensor (G : OpenGame X S Y R) (H : OpenGame X' S' Y' R') :
    OpenGame (X × X') (S × S') (Y × Y') (R × R') where
  Strat := G.Strat × H.Strat
  play σ x := (G.play σ.1 x.1, H.play σ.2 x.2)
  coplay σ x r := (G.coplay σ.1 x.1 r.1, H.coplay σ.2 x.2 r.2)
  best x k σ σ' :=
    G.best x.1 (fun y => (k (y, H.play σ.2 x.2)).1) σ.1 σ'.1 ∧
      H.best x.2 (fun y' => (k (G.play σ.1 x.1, y')).2) σ.2 σ'.2

/-- The forward wire `f̂ : X⁺ → Y⁺`: one strategy, play `f`, the unique coplay and the total
best response. -/
def fwd (f : X → Y) : OpenGame X Unit Y Unit where
  Strat := Unit
  play _ := f
  coplay _ _ _ := ()
  best _ _ _ _ := True

/-- The utility-maximising decision `(1, 1) → (D, ℝ)`: strategies `D`, play the chosen element,
best replies to `v` the maximizers of `v`. -/
def decision (D : Type) : OpenGame Unit Unit D ℝ where
  Strat := D
  play σ _ := σ
  coplay _ _ _ := ()
  best _ v _ σ' := ∀ d, v d ≤ v σ'

/-- A one-strategy box with play `f`, identity coplay and total best response. -/
def lift (f : X → Y) : OpenGame X R Y R where
  Strat := Unit
  play _ := f
  coplay _ _ r := r
  best _ _ _ _ := True

/-- The unitor `(1, 1) → (1, 1) ⊗ (1, 1)`. -/
def unitor : OpenGame Unit Unit (Unit × Unit) (Unit × Unit) where
  Strat := Unit
  play _ _ := ((), ())
  coplay _ _ _ := ()
  best _ _ _ _ := True

/-- The closing payoff box `(A², ℝ²) → (1, 1)` with terminal play and coplay `a ↦ u(a)`. -/
def payoff (u : X → R) : OpenGame X R Unit Unit where
  Strat := Unit
  play _ _ := ()
  coplay _ x _ := u x
  best _ _ _ _ := True

end OpenGame

/-! ## Annotated carriers and exposure (Proposition 5) -/

/-- An annotated forward carrier `(X, ∼_X)`. -/
structure Annot where
  carrier : Type
  rel : Setoid carrier

namespace Annot

/-- A representative arrow: a function respecting the two relations. -/
structure Rep (A B : Annot) where
  toFun : A.carrier → B.carrier
  resp : ∀ a a', A.rel.r a a' → B.rel.r (toFun a) (toFun a')

variable {A B C : Annot}

/-- Observational identification of parallel representatives: pointwise `∼_Y`. -/
def Rep.ObsEq (f g : Rep A B) : Prop := ∀ a, B.rel.r (f.toFun a) (g.toFun a)

/-- The identity representative. -/
def Rep.id (A : Annot) : Rep A A := ⟨fun a => a, fun _ _ h => h⟩

/-- Composition of representatives. -/
def Rep.comp (g : Rep B C) (f : Rep A B) : Rep A C :=
  ⟨fun a => g.toFun (f.toFun a), fun _ _ h => g.resp _ _ (f.resp _ _ h)⟩

/-- The discrete annotation: equality. -/
def discrete (X : Type) : Annot :=
  ⟨X, ⟨(· = ·), ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩⟩⟩

/-- **The exposure** `Lit(X, ∼_X) = (X, =)`. -/
def Lit (A : Annot) : Annot := discrete A.carrier

/-- `Lit` on a representative: its underlying function. -/
def Lit.map (f : Rep A B) : Rep (Lit A) (Lit B) :=
  ⟨f.toFun, fun _ _ h => congrArg f.toFun h⟩

/-- The counit `ε_X : Lit X → X`, the identity on the carrier. -/
def counit (A : Annot) : Rep (Lit A) A :=
  ⟨fun a => a, fun a _ h => by
    change a = _ at h
    subst h
    exact A.rel.iseqv.refl a⟩

/-- The comultiplication `δ_X : Lit X → Lit² X`, the identity on the carrier. -/
def comult (A : Annot) : Rep (Lit A) (Lit (Lit A)) := ⟨fun a => a, fun _ _ h => h⟩

/-- The product annotation, componentwise. -/
def prod (A B : Annot) : Annot :=
  ⟨A.carrier × B.carrier,
    ⟨fun p q => A.rel.r p.1 q.1 ∧ B.rel.r p.2 q.2,
      ⟨fun _ => ⟨A.rel.iseqv.refl _, B.rel.iseqv.refl _⟩,
        fun h => ⟨A.rel.iseqv.symm h.1, B.rel.iseqv.symm h.2⟩,
        fun h h' => ⟨A.rel.iseqv.trans h.1 h'.1, B.rel.iseqv.trans h.2 h'.2⟩⟩⟩⟩

/-- The unit object. -/
def unit : Annot := discrete Unit

/-- A point `1 → A` with value `a`. -/
def point (a : A.carrier) : Rep unit A := ⟨fun _ => a, fun _ _ _ => A.rel.iseqv.refl _⟩

end Annot

/-- The source `P_D = (C, ≃_D)` with observational equality (Definition 4). -/
def sourceP (I : Installation) (m : List Bytes) : Annot :=
  ⟨Bytes, ⟨ObsEq I m, ⟨fun _ _ => rfl, fun h t => (h t).symm, fun h h' t => (h t).trans (h' t)⟩⟩⟩

/-! ## The encounter and the designer game (Proposition 6, Definition 30) -/

/-- The encounter `𝓔 = (e × e)(id × τ)Δ_Γ : Γ → Z²`. -/
def encounter (I : Installation) (m : List Bytes) (x : Frame) : Set Bytes × Set Bytes :=
  (returnSet I m x, returnSet I m x.swap)

open Classical in
/-- The action of the first return at `(s, t)`, for a total `s` (Section 10). -/
noncomputable def firstAction (I : Installation) (m : List Bytes) (s t : Bytes) : Bytes :=
  if h : ∃ a, Returns I m (s, t) a then actionOf m (Classical.choose h) else []

/-- The restricted encounter `E : 𝒟² → A²`. -/
noncomputable def playE (I : Installation) (m : List Bytes) (x : total I m × total I m) :
    Bytes × Bytes :=
  (firstAction I m x.1 x.2, firstAction I m x.2 x.1)

/-- **The designer game** `(1,1) → (𝒟², ℝ²) → (A², ℝ²) → (1,1)`, closed by the payoff `u`. -/
noncomputable def designerGame (I : Installation) (m : List Bytes) (u : Bytes × Bytes → ℝ × ℝ) :
    OpenGame Unit Unit Unit Unit :=
  (OpenGame.payoff u).seq
    ((OpenGame.lift (playE I m)).seq
      ((OpenGame.tensor (OpenGame.decision (total I m)) (OpenGame.decision (total I m))).seq
        OpenGame.unitor))

/-- The strategy profile `(s, t)` of the designer game (the boxes after the decisions have one
strategy each). -/
def profile (I : Installation) (m : List Bytes) (u : Bytes × Bytes → ℝ × ℝ)
    (s t : total I m) : (designerGame I m u).Strat :=
  ((((), (s, t)), ()), ())

/-- A pure Nash profile: related to itself by the best-response relation. -/
def PureNash (I : Installation) (m : List Bytes) (u : Bytes × Bytes → ℝ × ℝ)
    (s t : total I m) : Prop :=
  (designerGame I m u).best () (fun _ => ()) (profile I m u s t) (profile I m u s t)

/-- Critch, Dennis and Russell's payoffs on `C, D, E` (row, column); other pairs pay `0`. -/
def cdrPayoff (a : Bytes × Bytes) : ℝ × ℝ :=
  if a = (b!"C", b!"C") then (2, 2) else if a = (b!"C", b!"D") then (0, 3)
  else if a = (b!"C", b!"E") then (-2, 4) else if a = (b!"D", b!"C") then (3, 0)
  else if a = (b!"D", b!"D") then (1, 1) else if a = (b!"D", b!"E") then (-1, 2)
  else if a = (b!"E", b!"C") then (4, -2) else if a = (b!"E", b!"D") then (2, -1)
  else (0, 0)

end CDEBot.Claims
