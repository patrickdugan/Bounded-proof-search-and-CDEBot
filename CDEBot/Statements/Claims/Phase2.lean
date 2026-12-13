import CDEBot.Statements.Claims.Support
import Mathlib.Basic.Real.Basic
import Mathlib.Computability.Partrec

/-!
# Standard-model statements

These propositions use the executable interpreter for an installation built from a
verifier formula, a ground-symbol registry and a return formula. Results that require
soundness use `GroundSpec` and `VerifierSpec` to interpret the ground functions and the checker.
-/

namespace CDEBot.Claims

open Bytes Surface Guest Guest.Canonical Interpreter

/-! ## Return-label analysis -/

/-- Soundness of the return labels used in Lemma 1.5. Every witnessed return of `t`, against
any argument, lies in `Ret(t)`. -/
def RetSoundness : Prop :=
  ∀ (I : Installation) (m : List Bytes), Installed.menugood m = true →
    ∀ t z, returnSet I m (t, z) ⊆ {a | a ∈ ret m t}

/-! ## Stage composition and adequacy -/

/-- Action adequacy for Definition 1.3. At the ladder's own print the computed return set is
the singleton given by `ladderMap`,
also against partial opponents. The hypothesis on short words matches the interpreter, which skips
them without decoding; both principal checkers satisfy it. -/
def ActionAdequacy : Prop :=
  ∀ (I : Installation) (m : List Bytes), Installed.menugood m = true → RejectsShort I →
    ∀ k t, returnSet I m (ladder k m, t) = {ladderMap I m k (ladder k m, t)}

/-! ## Names and evidence wires -/

/-- On literal byte strings `Q` evaluates back to the source
code, is injective, and has a computable inverse on its image; on a fixed ladder or printed
template its dependence on the budget is a fixed term context filled with `k̄` (the contexts `U`,
`T` of Lemma 2.1). The PA form of the retraction is proved in `Arith/LiteralRetraction.lean`. -/
def LiteralRetraction : Prop :=
  (∀ s, (name s).evalWord = some (wordnum s)) ∧ Function.Injective name ∧
  (∀ s, unname (name s) = some s) ∧ (∀ u s, unname u = some s → name s = u) ∧
  (∀ m, Installed.menugood m = true →
    ∃ U : Term, ∀ k, name (ladder k m) = U.plug [.inl (Term.num k)]) ∧
  (∀ (p ai : Bytes) (T : Tree Bytes Bytes),
    ∃ V : Term, ∀ k, name (opponent p ai T k) = V.plug [.inl (Term.num k)])

/-! ## Soundness and protection -/

/-- With correct ground graphs and the verifier specification in ℕ, every accepted closed,
padded or contextual end is true. -/
def CheckerSoundness : Prop :=
  ∀ (pad : Bool) (vf R : Formula) (gs : List Formula), GroundSpec gs → VerifierSpec pad gs vf →
    Sound (.closed vf gs R pad) ∧ (pad = false → Sound (.contextual vf gs R))

end CDEBot.Claims
