import CDEBot.Arith.ReadProg
import CDEBot.Arith.WordModel

/-!
# Stacks and tables inside a model (M20b)

The pair stacks of M20a and the table programs `tableP Step Size` in an arbitrary model of
`IΣ₁`:

* `dropM`, `nthM` with `nthM_push_zero`, `nthM_push_succ`, `nthM_nil`: a stack is a list;
* `nthM_tableM_succ`, **the table equation**: entry `e` of the table after `f + 1` rounds is one
  step on the table after `f` rounds, for every `e` below the size;
* `nthM_tableM_ge`, `nthM_tableM_zero`: entries past the size, and all entries before the first
  round, are `0`.
-/

namespace CDEBot.Arith

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TrialA (Fn)

namespace SubstProg

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Stacks -/

/-- Drop `j` entries of a stack. -/
noncomputable def dropM (j L : V) : V := dropP.eval ![j, L]

/-- Entry `j` of a stack, `0` past its end. -/
noncomputable def nthM (j L : V) : V := nthP.eval ![j, L]

instance dropM_defined : 𝚺ᴬ₁-Function₂ (dropM : V → V → V) via dropP.graph :=
  Fn.defined₂ _ fun _ _ ↦ rfl

instance dropM_definable : 𝚺ᴬ₁-Function₂ (dropM : V → V → V) := dropM_defined.to_definable

@[simp] lemma dropM_zero (L : V) : dropM 0 L = L := by simp [dropM, dropP]

@[simp] lemma dropM_succ (j L : V) : dropM (j + 1) L = π₂ (dropM j L - 1) := by
  simp [dropM, dropP]

lemma nthM_eq (j L : V) : nthM j L = π₁ (dropM j L - 1) := by
  simp [nthM, dropM, nthP]

lemma pi₁_zero_model : π₁ (0 : V) = 0 := le_antisymm (pi₁_le_self 0) (by simp)

lemma pi₂_zero_model : π₂ (0 : V) = 0 := le_antisymm (pi₂_le_self 0) (by simp)

@[simp] lemma dropM_nil (j : V) : dropM j 0 = 0 := by
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ j ih => simp [ih, pi₂_zero_model]

lemma dropM_add (L i : V) : ∀ j, dropM (i + j) L = dropM j (dropM i L) := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ j ih => rw [← add_assoc, dropM_succ, dropM_succ, ih]

@[simp] lemma nthM_nil (j : V) : nthM j 0 = 0 := by simp [nthM_eq, pi₁_zero_model]

@[simp] lemma dropM_push (a S : V) : dropM 1 (⟪a, S⟫ + 1) = S := by
  simpa using dropM_succ (0 : V) (⟪a, S⟫ + 1)

@[simp] lemma nthM_push_zero (a S : V) : nthM 0 (⟪a, S⟫ + 1) = a := by simp [nthM_eq]

lemma nthM_push_succ (a S j : V) : nthM (j + 1) (⟪a, S⟫ + 1) = nthM j S := by
  rw [nthM_eq, nthM_eq, add_comm j 1, dropM_add, dropM_push]

end SubstProg

namespace TableProg

open SubstProg (dropM nthM dropM_zero dropM_succ nthM_eq pi₁_zero_model pi₂_zero_model
  dropM_nil dropM_add dropM_defined dropM_definable)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Rows and tables -/

section Table

variable (Step : Fn 3) (Size : Fn 1)

/-- The row after `j` steps. -/
noncomputable def rowGM (j T x : V) : V := (rowG Step Size).eval ![j, T, x]

/-- The number of entries. -/
noncomputable def sizeM (x : V) : V := Size.eval ![x]

/-- One entry. -/
noncomputable def stepM (e T x : V) : V := Step.eval ![e, T, x]

/-- A row. -/
noncomputable def rowM (T x : V) : V := (rowP Step Size).eval ![T, x]

/-- The table after `f` rounds. -/
noncomputable def tableM (f x : V) : V := (tableP Step Size).eval ![f, x]

instance rowGM_defined :
    𝚺ᴬ₁-Function₃ (rowGM Step Size : V → V → V → V) via (rowG Step Size).graph :=
  Fn.defined₃ _ fun _ _ _ ↦ rfl

instance rowGM_definable : 𝚺ᴬ₁-Function₃ (rowGM Step Size : V → V → V → V) :=
  (rowGM_defined Step Size).to_definable

@[simp] lemma rowGM_zero (T x : V) : rowGM Step Size 0 T x = 0 := by
  simp [rowGM, rowG]

lemma rowGM_succ (j T x : V) : rowGM Step Size (j + 1) T x =
    ⟪stepM Step (sizeM Size x - 1 - j) T x, rowGM Step Size j T x⟫ + 1 := by
  simp [rowGM, rowG, stepM, sizeM]

lemma dropM_rowGM (T x m : V) :
    ∀ j ≤ m, dropM j (rowGM Step Size m T x) = rowGM Step Size (m - j) T x := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simp
  case succ j ih =>
    intro hj
    have hjm : j < m := succ_le_iff_lt.mp hj
    rw [dropM_succ, ih (le_of_lt hjm)]
    obtain ⟨t, ht⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr hjm)
    have e1 : m - j = t + 1 := by
      rw [ht, show j + 1 + t = t + 1 + j by ring, add_tsub_cancel_right]
    have e2 : m - (j + 1) = t := by
      rw [ht, add_tsub_cancel_left]
    rw [e1, e2, rowGM_succ, add_tsub_cancel_right, pi₂_pair]

lemma rowM_eq (T x : V) : rowM Step Size T x = rowGM Step Size (sizeM Size x) T x := by
  simp [rowM, rowP, rowGM, sizeM]

theorem nthM_rowM_lt {T x e : V} (he : e < sizeM Size x) :
    nthM e (rowM Step Size T x) = stepM Step e T x := by
  rw [nthM_eq, rowM_eq, dropM_rowGM Step Size T x _ e (le_of_lt he)]
  obtain ⟨t, ht⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr he)
  have e1 : sizeM Size x - e = t + 1 := by
    rw [ht, show e + 1 + t = t + 1 + e by ring, add_tsub_cancel_right]
  have e2 : sizeM Size x - 1 - t = e := by
    rw [ht, show e + 1 + t = e + t + 1 by ring, add_tsub_cancel_right, add_tsub_cancel_right]
  rw [e1, rowGM_succ, add_tsub_cancel_right, pi₁_pair, e2]

theorem nthM_rowM_ge {T x e : V} (he : sizeM Size x ≤ e) : nthM e (rowM Step Size T x) = 0 := by
  obtain ⟨t, ht⟩ := le_iff_exists_add.mp he
  rw [nthM_eq, rowM_eq, ht, dropM_add, dropM_rowGM Step Size T x _ _ le_rfl, tsub_self,
    rowGM_zero, dropM_nil, zero_tsub]
  exact pi₁_zero_model

@[simp] lemma tableM_zero (x : V) : tableM Step Size 0 x = 0 := by
  simp [tableM, tableP]

lemma tableM_succ (f x : V) :
    tableM Step Size (f + 1) x = rowM Step Size (tableM Step Size f x) x := by
  simp [tableM, tableP, rowM]

/-- **The table equation**: an entry after one more round is one step on the table below. -/
theorem nthM_tableM_succ {f x e : V} (he : e < sizeM Size x) :
    nthM e (tableM Step Size (f + 1) x) = stepM Step e (tableM Step Size f x) x := by
  rw [tableM_succ, nthM_rowM_lt Step Size he]

/-- Past the last position every entry is `0`. -/
theorem nthM_tableM_ge {x e : V} (he : sizeM Size x ≤ e) (f : V) :
    nthM e (tableM Step Size f x) = 0 := by
  rcases zero_or_succ f with rfl | ⟨f, rfl⟩
  · simp
  · rw [tableM_succ, nthM_rowM_ge Step Size he]

@[simp] theorem nthM_tableM_zero (e x : V) : nthM e (tableM Step Size 0 x) = 0 := by simp

end Table

end TableProg

end CDEBot.Arith
