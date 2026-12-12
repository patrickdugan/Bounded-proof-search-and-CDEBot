import CDEBot.Abstract.Names
import CDEBot.Abstract.Parse
import CDEBot.Statements.Guest.RegisterBenchmark
import CDEBot.Statements.Guest.Selector

/-!
# Literal names of the selector and register sources
-/

namespace CDEBot.Guest

open CDEBot.Abstract CDEBot.Bytes CDEBot.Surface

private theorem splitOn_single {c : UInt8} {w : Bytes} (h : c ∉ w) : splitOn c w = [w] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitOn, Ne.symm h.1, ih h.2]

namespace Selector

open Canonical

/-- The selector name with a single budget hole. -/
def nameTemplate : Term := tmpl (Term.num 1) [] [.hole b!"SELECT(" b!")"]

theorem source_name (k : ℕ) :
    name (source k) = nameTemplate.plug [.inl (Term.num k)] := by
  have h : ∀ b ∈ ([.hole b!"SELECT(" b!")"] : List Block), b.Ok := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact ⟨⟨b!"SELECT", 40, rfl, by decide⟩, ⟨41, [], rfl, by decide⟩⟩
  simpa only [source, nameTemplate, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Block.inst] using name_flatMap _ h k

/-- The selector source is opaque to the ordinary tree readers. -/
theorem ret_source (m : List Bytes) (k : ℕ) : ret m (source k) = m := by
  have hPrintable : Printable (source k) :=
    Printable.append (by decide) (Printable.append (printable_decimal k) (by decide))
  have hCR : (13 : UInt8) ∉ source k := by
    intro h
    have hb := hPrintable 13 h
    simp at hb
  have hLF : newline ∉ source k := by
    intro h
    have hb := hPrintable newline h
    simp [newline] at hb
  have hLines := splitOn_single hLF
  have hCanon : parseText m (source k) = none := by simp [parseText, hLines]
  have hRaw : Literal.normrowsRaw m (source k) = none := by
    simp only [Literal.normrowsRaw, stripCR_of_not_mem hCR, hLines]
    split
    · simp [source, Literal.rawRows, Literal.isRest, Literal.rawHeader, isBlank, startsWith, stripPrefix]
    · rfl
  exact ret_of_treeview_none (by simp [treeview, hCanon, Literal.parseRaw, hRaw])

theorem source_of_readBudget {s : Bytes} {k : ℕ} (h : readBudget s = some k) : s = source k := by
  unfold readBudget at h
  cases hp : stripPrefix b!"SELECT(" s with
  | none => simp [hp] at h
  | some rest =>
    simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
    cases hk : readCanonical (rest.take (rest.length - 1)) with
    | none => simp [hk] at h
    | some j =>
      by_cases hj : s = source j
      · have he : j = k := by simpa [hk, hj] using h
        exact he ▸ hj
      · simp [hk, hj] at h

end Selector

namespace RegisterBenchmark

open Canonical

/-- A register source is opaque to both tree readers, including at budget zero. -/
theorem treeview_source (m : List Bytes) (program : List RMInstr) (k : ℕ) :
    treeview m (source program k) = none := by
  let n := programNumber program k
  have hPrintable : Printable (source program k) :=
    Printable.append (by decide) (printable_decimal n)
  have hCR : (13 : UInt8) ∉ source program k := by
    intro h
    have := hPrintable 13 h
    simp at this
  have hLF : newline ∉ source program k := by
    intro h
    have := hPrintable newline h
    simp [newline] at this
  have hLines := splitOn_single hLF
  have hCanon : parseText m (source program k) = none := by
    simp [parseText, hLines]
  have hRaw : Literal.normrowsRaw m (source program k) = none := by
    simp only [Literal.normrowsRaw, stripCR_of_not_mem hCR, hLines]
    split
    · simp [source, Literal.rawRows, Literal.isRest, Literal.rawHeader, isBlank, startsWith,
        stripPrefix, List.takeWhile]
    · rfl
  simp [treeview, hCanon, Literal.parseRaw, hRaw]

theorem ret_source (m : List Bytes) (program : List RMInstr) (k : ℕ) :
    ret m (source program k) = m :=
  ret_of_treeview_none (treeview_source m program k)

/-- Append the low `width` bits of `suffix` to an existing binary numeral. -/
def appendBits (t : Term) : ℕ → ℕ → Term
  | 0, _ => t
  | width + 1, suffix => .add (.mul Term.two (appendBits t width (suffix / 2)))
      (if suffix % 2 = 1 then .succ .zero else .zero)

theorem appendBits_num {k : ℕ} (hk : 0 < k) (width suffix : ℕ)
    (hs : suffix < 2 ^ width) :
    appendBits (Term.num k) width suffix = Term.num (2 ^ width * k + suffix) := by
  induction width generalizing suffix with
  | zero =>
    have hz : suffix = 0 := by simp at hs; omega
    simp [hz, appendBits]
  | succ width ih =>
    have hd : suffix / 2 < 2 ^ width := by
      rw [pow_succ] at hs
      omega
    have he : 2 ^ (width + 1) * k + suffix = 2 * (2 ^ width * k) + suffix := by
      rw [pow_succ]
      ring
    have hPos : 0 < 2 ^ width * k := Nat.mul_pos (Nat.two_pow_pos _) hk
    have hn : 2 * (2 ^ width * k) + suffix ≠ 0 := by omega
    rw [appendBits, he, ih _ hd]
    conv_rhs => rw [Term.num]
    rw [ite_eq_right hn,
      show (2 * (2 ^ width * k) + suffix) / 2 = 2 ^ width * k + suffix / 2 by omega,
      show (2 * (2 ^ width * k) + suffix) % 2 = suffix % 2 by omega]

theorem appendBits_plug (t : Term) (width suffix : ℕ) (args : List Syn) :
    (appendBits t width suffix).plug args = appendBits (t.plug args) width suffix := by
  induction width generalizing suffix with
  | zero => rfl
  | succ width ih =>
    rw [appendBits, appendBits, ← ih]
    split <;> rfl

/-- The register source name at a budget term. -/
def sourceTerm (program : List RMInstr) (budget : Term) : Term :=
  .cat (name b!"RM:") (.dec (appendBits budget (prefixBits program) (programNumber program 0)))

/-- The guard `0 < x ∧ v = T(x)`, with the rule's slots `v,u,x`. -/
def sourceGuard (program : List RMInstr) : Formula :=
  .and (.lt .zero (.var 2)) (.eq (.var 0) (sourceTerm program (.var 2)))

/-- The literal register source guard uses the selector's admitted guard syntax. -/
theorem sourceGuard_shape (program : List RMInstr) : Selector.guardShape (sourceGuard program) = true := by
  have hBits (width suffix : ℕ) : Selector.guardTerm (appendBits (.var 2) width suffix) = true := by
    induction width generalizing suffix with
    | zero => rfl
    | succ width ih =>
      simp only [appendBits, Selector.guardTerm, Term.two, ih, Bool.true_and]
      split <;> rfl
  have hNum (n : ℕ) : Selector.guardTerm (Term.num n) = true := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [Term.num]
      split
      · rfl
      · rename_i hn
        have hHalf := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide : 1 < 2)
        simp only [Selector.guardTerm, Term.two, ih (n / 2) hHalf, Bool.true_and]
        split <;> rfl
  have hChunk (c : Bytes) : Selector.guardTerm (chunk c) = true := by
    unfold chunk
    split <;> simp [Selector.guardTerm, hNum]
  have hFold (cs : List Bytes) (t : Term) (ht : Selector.guardTerm t = true) :
      Selector.guardTerm (cs.foldl (fun u c => .cat u (chunk c)) t) = true := by
    induction cs generalizing t with
    | nil => exact ht
    | cons c cs ih => exact ih _ (by simp [Selector.guardTerm, ht, hChunk])
  have hPrefix : Selector.guardTerm (name b!"RM:") = true := hFold _ _ (hNum 1)
  simp only [sourceGuard, sourceTerm, Selector.guardShape, Selector.guardTerm, hPrefix, hBits,
    show decide (2 < 3) = true by decide, show decide (0 < 3) = true by decide, Bool.and_self]

/-- The source name is literally the template instance at every positive budget. -/
theorem source_name (program : List RMInstr) {k : ℕ} (hk : 0 < k) :
    name (source program k) = (sourceTerm program (.param 0)).plug [.inl (Term.num k)] := by
  let n := programNumber program k
  have h : name (b!"RM:" ++ decimal n) = .cat (name b!"RM:") (.dec (Term.num n)) := by
    obtain ⟨digit, rest, hPrint, hDigit⟩ := decimal_head n
    rw [name, runs_append (u := b!"RM:") (v := decimal n) (c := 58) (d := digit)
      ⟨b!"RM", rfl⟩ ⟨rest, hPrint⟩
      (by rw [hDigit]; decide),
      runs_decimal]
    simp [name, chunk_decimal, List.foldl_append]
  change name (b!"RM:" ++ decimal n) = _
  rw [h]
  have hs := programNumber_zero_lt program
  have hBits := appendBits_num hk _ _ hs
  rw [← programNumber_affine] at hBits
  change _ = Term.cat ((name b!"RM:").plug _) (.dec ((appendBits (.param 0) _ _).plug _))
  rw [appendBits_plug]
  have hHole : (Term.param 0).plug [.inl (Term.num k)] = Term.num k := by
    simp [Term.plug, Term.bind, Term.shift, bind_num]
  have hPrefix : (name b!"RM:").plug [.inl (Term.num k)] = name b!"RM:" := by
    change (nameFrom (Term.num 1) (runs b!"RM:")).plug _ = nameFrom (Term.num 1) (runs b!"RM:")
    rw [plug_nameFrom, plug_num]
  rw [hPrefix, hHole, hBits]

end RegisterBenchmark

end CDEBot.Guest
