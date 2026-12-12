import CDEBot.Arith.OfFoundation
import CDEBot.Arith.Trial.HandWritten

/-!
# The graphs of `cat`, `dec`, `len` and `quot` (M17b)

Registry entries `0` to `3` (`GroundSpec`): each is the entry (`graphOf`) of a Σ₁ formula that
defines the operation in every model of `IΣ₁`. The word layer is the hand-written one of the
M17a trial (`Trial/HandWritten.lean`, decision 2), and division is Foundation's.

* `cat`: `wcat`, with `wcat_nat : wcat a b = catCode a b`;
* `dec`: `dec`, with `dec_nat : dec n = wordnum (decimal n)`;
* `len`: `wlen`, with `wlen_nat : wlen x = (numword x).length`;
* `quot`: Foundation's `divDef`.

Each entry is correct in ℕ (`catGraph_spec`, …) and meets every law `GraphProvider` asks of it
(`catGraph_laws`, …).
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Claims CDEBot.Interpreter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-! ## Concatenation of word codes in ℕ -/

theorem foldl_wordnum (w : Bytes) : ∀ n : ℕ,
    w.foldl (fun (n : ℕ) (c : UInt8) => 256 * n + c.toNat) n =
      n * 256 ^ w.length + w.foldl (fun (n : ℕ) (c : UInt8) => 256 * n + c.toNat) 0 := by
  induction w with
  | nil => intro n; simp
  | cons c w ih =>
    intro n
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (256 * n + c.toNat), ih (256 * 0 + c.toNat)]
    ring

/-- The code of a concatenation. -/
theorem wordnum_append (v w : Bytes) :
    wordnum (v ++ w) = (wordnum v - 1) * 256 ^ w.length + wordnum w := by
  have e1 : wordnum (v ++ w) = wordnum v * 256 ^ w.length +
      w.foldl (fun (n : ℕ) (c : UInt8) => 256 * n + c.toNat) 0 := by
    unfold wordnum
    rw [List.foldl_append, foldl_wordnum]
  have e2 : wordnum w = 256 ^ w.length +
      w.foldl (fun (n : ℕ) (c : UInt8) => 256 * n + c.toNat) 0 := by
    unfold wordnum
    rw [foldl_wordnum]
    ring
  obtain ⟨a, ha⟩ : ∃ a, wordnum v = a + 1 := ⟨wordnum v - 1, by have := one_le_wordnum v; omega⟩
  rw [e1, e2, ha, Nat.add_sub_cancel]
  ring

/-- **Ground operation `cat`**: `wcat` is `catCode` in ℕ. -/
theorem wcat_nat (a b : ℕ) : TrialC.wcat a b = catCode a b := by
  unfold TrialC.wcat catCode
  by_cases h : TrialC.IsWord a ∧ TrialC.IsWord b
  · obtain ⟨v, rfl⟩ := TrialC.isWord_nat_iff.mp h.1
    obtain ⟨w, rfl⟩ := TrialC.isWord_nat_iff.mp h.2
    simp only [h, and_self, ↓reduceIte, decodeWord_wordnum, TrialC.fsub_nat, TrialC.pow256_nat,
      TrialC.wlen_wordnum, wordnum_append]
  · simp only [h, ↓reduceIte]
    split
    · rename_i v w ha hb
      exact absurd ⟨TrialC.isWord_nat_iff.mpr ⟨v, wordnum_decodeWord ha⟩,
        TrialC.isWord_nat_iff.mpr ⟨w, wordnum_decodeWord hb⟩⟩ h
    · rfl

/-! ## Correctness in ℕ of an entry -/

/-- The entry of a defining formula holds in ℕ exactly at the graph of its function. -/
theorem holds_graphOf {k : ℕ} {φ : 𝚺ᴬ₁.Semisentence (k + 1)} {g : (Fin k → ℕ) → ℕ}
    (hφ : Defines φ g) (xs : List ℕ) (hxs : xs.length = k) (v : ℕ) :
    (graphOf φ).Holds (env (xs ++ [v])) ↔ v = g (fun i => xs.getD i 0) := by
  rw [holds_iff_sat (Ops.zero ℕ) _ _ (graphOf_props φ).1]
  exact (sat_graphOf_env (Ops.zero ℕ) φ xs hxs v).trans (hφ.nat _ v)

/-! ## The four definitions -/

/-- The graph of `wcat`, as a Σ₁ formula. -/
def catDef : 𝚺ᴬ₁.Semisentence 3 := TrialC.wcatDef.ofZero 𝚺ᴬ₁

/-- The graph of `wlen`, as a Σ₁ formula. -/
def lenDef : 𝚺ᴬ₁.Semisentence 2 := TrialC.wlenDef.ofZero 𝚺ᴬ₁

/-- The graph of division, as a Σ₁ formula. -/
def quotDef : 𝚺ᴬ₁.Semisentence 3 := divDef.ofZero 𝚺ᴬ₁

theorem catDefines : Defines catDef (fun u => catCode (u 0) (u 1)) :=
  Defines.of_eval (fun M _ _ => ⟨fun u => TrialC.wcat (u 0) (u 1),
      fun w => (TrialC.wcat_defined (V := M)).df w⟩)
    (fun w => ((TrialC.wcat_defined (V := ℕ)).df w).trans (by simp only [wcat_nat]))

theorem decDefines : Defines TrialC.decDef (fun u => wordnum (decimal (u 0))) :=
  Defines.of_eval (fun M _ _ => ⟨fun u => TrialC.dec (u 0),
      fun w => (TrialC.dec_defined (V := M)).df w⟩)
    (fun w => ((TrialC.dec_defined (V := ℕ)).df w).trans (by simp only [TrialC.dec_nat]))

theorem lenDefines : Defines lenDef (fun u => (numword (u 0)).length) :=
  Defines.of_eval (fun M _ _ => ⟨fun u => TrialC.wlen (u 0),
      fun w => (TrialC.wlen_defined (V := M)).df w⟩)
    (fun w => ((TrialC.wlen_defined (V := ℕ)).df w).trans (by simp only [TrialC.wlen_nat]))

theorem quotDefines : Defines quotDef (fun u => u 0 / u 1) :=
  Defines.of_eval (fun M _ _ => ⟨fun u => u 0 / u 1, fun w => (div_defined (V := M)).df w⟩)
    (fun w => ((div_defined (V := ℕ)).df w).trans (by simp only [TrialC.fdiv_nat]))

/-! ## The four entries -/

/-- Registry entry `0`: the graph of `cat`. -/
def catGraph : Formula := graphOf catDef

/-- Registry entry `1`: the graph of `dec`. -/
def decGraph : Formula := graphOf TrialC.decDef

/-- Registry entry `2`: the graph of `len`. -/
def lenGraph : Formula := graphOf lenDef

/-- Registry entry `3`: the graph of `quot`. -/
def quotGraph : Formula := graphOf quotDef

theorem catGraph_spec (a b v : ℕ) : catGraph.Holds (env [a, b, v]) ↔ v = catCode a b :=
  holds_graphOf catDefines [a, b] rfl v

theorem decGraph_spec (a v : ℕ) : decGraph.Holds (env [a, v]) ↔ v = wordnum (decimal a) :=
  holds_graphOf decDefines [a] rfl v

theorem lenGraph_spec (a v : ℕ) : lenGraph.Holds (env [a, v]) ↔ v = (numword a).length :=
  holds_graphOf lenDefines [a] rfl v

theorem quotGraph_spec (a b v : ℕ) : quotGraph.Holds (env [a, b, v]) ↔ v = a / b :=
  holds_graphOf quotDefines [a, b] rfl v

theorem catGraph_laws : EntryLaws 0 catGraph := entryLaws_graphOf rfl catDefines

theorem decGraph_laws : EntryLaws 1 decGraph := entryLaws_graphOf rfl decDefines

theorem lenGraph_laws : EntryLaws 2 lenGraph := entryLaws_graphOf rfl lenDefines

theorem quotGraph_laws : EntryLaws 3 quotGraph := entryLaws_graphOf rfl quotDefines

end CDEBot.Arith
