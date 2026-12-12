import CDEBot.Arith.Hilbert
import CDEBot.Lob.Certs

/-!
# Derivations as payloads (M19)

The converse of `hprov_of_payload`: every `HProv` derivation is printed as an accepted payload
(`payload_of_hprov`). A derivation is printed as a list of records (`recA`, `recM`, `recG`), one
per line, in the order of a post-order walk; the record of a modus ponens or a generalization
names its premises by their positions among the lines printed so far.
-/

namespace CDEBot.Arith

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire

theorem Formula.noParam_of_ordinary : ∀ {f : Formula}, f.ordinary = true → f.noParam = true
  | .eq a b, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [Formula.noParam, Term.noParam_of_ordinary h.1, Term.noParam_of_ordinary h.2]
  | .falsum, _ => rfl
  | .imp p q, h => by
    simp only [Formula.ordinary, Bool.and_eq_true] at h
    simp [Formula.noParam, Formula.noParam_of_ordinary h.1, Formula.noParam_of_ordinary h.2]
  | .all p, h => by simpa [Formula.noParam] using Formula.noParam_of_ordinary (f := p) h
  | .lt _ _, h | .and _ _, h | .or _ _, h | .ex _, h | .param _, h => by
    simp [Formula.ordinary] at h

theorem readFormulaAll_encode_of_ordinary {f : Formula} (hf : f.ordinary = true) :
    readFormulaAll f.encode = some f :=
  Abstract.readFormulaAll_encode ((Lob.Formula.noParam_iff f).1 (Formula.noParam_of_ordinary hf))

/-! ## Fields -/

theorem numField_ifield {W r : Bytes} {p n : ℕ} (h : W.drop p = ifield n ++ r) :
    numField W p = some (p + ((Term.binary n).length + 1), n) := by
  rw [Abstract.numField_eq_some]
  refine ⟨Term.binary n, Abstract.chunk_eq_some.2 ⟨r, ?_, Abstract.dot_not_mem_binary n, ?_⟩,
    Abstract.numfield_binary n⟩
  · rw [h, ifield]; simp
  · omega

/-- The bytes of a scheme argument inside its hexadecimal field. -/
def _root_.CDEBot.Surface.SArg.content : SArg → Bytes
  | .var i => Term.binary i
  | .tm t => t.encode
  | .fm f => f.encode

/-- The sort letter of a scheme argument. -/
def _root_.CDEBot.Surface.SArg.sort : SArg → UInt8
  | .var _ => 86
  | .tm _ => 84
  | .fm _ => 70

/-- The fields of a list of scheme arguments. -/
def argFields (args : List SArg) : Bytes := (args.map fun a => xfield a.content).flatten

theorem readSArgs_fields (W : Bytes) : ∀ (args : List SArg) (p : ℕ) (r : Bytes),
    (∀ a ∈ args, a.ord) → W.drop p = argFields args ++ r →
    Payload.readSArgs W [] (args.map SArg.sort) p = some (p + (argFields args).length, args)
  | [], p, r, _, _ => by simp [Payload.readSArgs, argFields]
  | a :: args, p, r, ha, hW => by
    have hW' : W.drop p = xfield a.content ++ (argFields args ++ r) := by
      simpa [argFields, List.append_assoc] using hW
    have h1 := Lob.hexField_xfield hW'
    have h2 := readSArgs_fields W args _ r (fun b hb => ha b (List.mem_cons_of_mem _ hb))
      (by simpa [Lob.length_xfield] using Abstract.drop_add_of_drop hW')
    have hord := ha a List.mem_cons_self
    have hlen : p + (argFields (a :: args)).length =
        p + (2 * a.content.length + 1) + (argFields args).length := by
      simp [argFields, Lob.length_xfield]; omega
    rw [hlen, List.map_cons, Payload.readSArgs, h1]
    cases a with
    | var i =>
      simp only [SArg.content] at h2
      simp [SArg.sort, SArg.content, Abstract.numfield_binary, h2]
    | tm t =>
      simp only [SArg.content] at h2
      simp only [SArg.ord] at hord
      simp [SArg.sort, SArg.content, readSynAll, Lob.readTermAll_encode
        (Term.noParam_of_ordinary hord), hord, h2]
    | fm f =>
      simp only [SArg.content] at h2
      simp only [SArg.ord] at hord
      simp [SArg.sort, SArg.content, readSynAll, readFormulaAll_encode_of_ordinary hord, hord, h2]

theorem schematypes_of_scheme {j : ℕ} {args : List SArg} {e : Formula}
    (h : scheme j args = some e) : schematypes[j]? = some (args.map SArg.sort) := by
  unfold scheme at h
  split at h <;> (try split at h) <;> first
    | (simp at h; done)
    | rfl

/-! ## Records -/

/-- The record `A I(j) I(h) X(b₁)⋯X(b_h) X(E)` of a scheme instance. -/
def recA (j : ℕ) (args : List SArg) (e : Formula) : Bytes :=
  [65] ++ (ifield j ++ (ifield args.length ++ (argFields args ++ xfield e.encode)))

/-- The record `M I(i) I(k) X(B)` of a modus ponens. -/
def recM (i k : ℕ) (b : Formula) : Bytes := [77] ++ (ifield i ++ (ifield k ++ xfield b.encode))

/-- The record `G I(i) I(v) X(E)` of a generalization. -/
def recG (i v : ℕ) (e : Formula) : Bytes := [71] ++ (ifield i ++ (ifield v ++ xfield e.encode))

theorem getElem?_of_drop {W r : Bytes} {p : ℕ} {c : UInt8} (h : W.drop p = c :: r) :
    W[p]? = some c := by
  have h1 : getElem? (W.drop p) 0 = some c := by rw [h]; rfl
  simpa [List.getElem?_drop] using h1

theorem lines_recA {W r : Bytes} {p fuel : ℕ} {ls : List Formula} {j : ℕ} {args : List SArg}
    {e : Formula} (ha : ∀ a ∈ args, a.ord) (he : scheme j args = some e)
    (hW : W.drop p = recA j args e ++ r) :
    Payload.lines W (fuel + 1) [] ls p =
      Payload.lines W fuel [] (ls ++ [e]) (p + (recA j args e).length) := by
  have ho := ordinary_scheme ha he
  have hW' : W.drop p = 65 :: (ifield j ++ (ifield args.length ++ (argFields args ++
      (xfield e.encode ++ r)))) := by rw [hW]; simp [recA]
  have h0 := getElem?_of_drop hW'
  have d1 := Abstract.drop_succ_of_drop hW'
  have h1 := numField_ifield d1
  have d2 := Abstract.drop_add_of_drop d1
  have h2 := numField_ifield d2
  have d3 := Abstract.drop_add_of_drop d2
  have h3 := readSArgs_fields W args _ _ ha d3
  have d4 := Abstract.drop_add_of_drop d3
  have h4 := Lob.hexField_xfield d4
  have hlen : p + (recA j args e).length = p + 1 + (ifield j).length + (ifield args.length).length
      + (argFields args).length + (2 * e.encode.length + 1) := by
    simp [recA, Lob.length_xfield]; omega
  rw [hlen]
  simp only [ifield, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    at h2 h3 h4 ⊢
  simp only [Payload.lines, h0, show (65 : UInt8) ≠ 68 by decide, ↓reduceIte, h1, h2,
    schematypes_of_scheme he, List.length_map, h3, he, h4, readFormulaAll_encode_of_ordinary ho,
    ho, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ne_eq, not_true_eq_false,
    and_self]

theorem lines_recM {W r : Bytes} {p fuel : ℕ} {ls : List Formula} {i k : ℕ} {a b : Formula}
    (hi : getElem? ls i = some (.imp a b)) (hk : getElem? ls k = some a) (hb : b.ordinary = true)
    (hW : W.drop p = recM i k b ++ r) :
    Payload.lines W (fuel + 1) [] ls p =
      Payload.lines W fuel [] (ls ++ [b]) (p + (recM i k b).length) := by
  have hW' : W.drop p = 77 :: (ifield i ++ (ifield k ++ (xfield b.encode ++ r))) := by
    rw [hW]; simp [recM]
  have h0 := getElem?_of_drop hW'
  have d1 := Abstract.drop_succ_of_drop hW'
  have h1 := numField_ifield d1
  have d2 := Abstract.drop_add_of_drop d1
  have h2 := numField_ifield d2
  have d3 := Abstract.drop_add_of_drop d2
  have h4 := Lob.hexField_xfield d3
  have hlen : p + (recM i k b).length =
      p + 1 + (ifield i).length + (ifield k).length + (2 * b.encode.length + 1) := by
    simp [recM, Lob.length_xfield]; omega
  rw [hlen]
  simp only [ifield, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    at h2 h4 ⊢
  simp only [Payload.lines, h0, show (77 : UInt8) ≠ 68 by decide, ↓reduceIte, h1, h2, hi, hk,
    show (77 : UInt8) ≠ 65 by decide, h4, readFormulaAll_encode_of_ordinary hb, hb,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, and_self]

theorem lines_recG {W r : Bytes} {p fuel : ℕ} {ls : List Formula} {i v : ℕ} {l : Formula}
    (hi : getElem? ls i = some l) (hl : (l.general v).ordinary = true)
    (hW : W.drop p = recG i v (l.general v) ++ r) :
    Payload.lines W (fuel + 1) [] ls p =
      Payload.lines W fuel [] (ls ++ [l.general v]) (p + (recG i v (l.general v)).length) := by
  have hW' : W.drop p = 71 :: (ifield i ++ (ifield v ++ (xfield (l.general v).encode ++ r))) := by
    rw [hW]; simp [recG]
  have h0 := getElem?_of_drop hW'
  have d1 := Abstract.drop_succ_of_drop hW'
  have h1 := numField_ifield d1
  have d2 := Abstract.drop_add_of_drop d1
  have h2 := numField_ifield d2
  have d3 := Abstract.drop_add_of_drop d2
  have h4 := Lob.hexField_xfield d3
  have hlen : p + (recG i v (l.general v)).length =
      p + 1 + (ifield i).length + (ifield v).length + (2 * (l.general v).encode.length + 1) := by
    simp [recG, Lob.length_xfield]; omega
  rw [hlen]
  simp only [ifield, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    at h2 h4 ⊢
  simp only [Payload.lines, h0, show (71 : UInt8) ≠ 68 by decide, ↓reduceIte, h1, h2, hi,
    show (71 : UInt8) ≠ 65 by decide, show (71 : UInt8) ≠ 77 by decide, h4,
    readFormulaAll_encode_of_ordinary hl, hl, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, and_self]

/-! ## Runs of records -/

/-- Reading the bytes `mid` from the lines `ls` adds the lines `out`, with at most one unit of fuel
per byte. -/
def Steps (ls : List Formula) (mid : Bytes) (out : List Formula) : Prop :=
  ∃ k ≤ mid.length, ∀ (W r : Bytes) (p fuel : ℕ), W.drop p = mid ++ r →
    Payload.lines W (fuel + k) [] ls p = Payload.lines W fuel [] (ls ++ out) (p + mid.length)

theorem Steps.trans {ls : List Formula} {m1 m2 : Bytes} {o1 o2 : List Formula}
    (h1 : Steps ls m1 o1) (h2 : Steps (ls ++ o1) m2 o2) : Steps ls (m1 ++ m2) (o1 ++ o2) := by
  obtain ⟨k1, hk1, h1⟩ := h1
  obtain ⟨k2, hk2, h2⟩ := h2
  refine ⟨k1 + k2, by simp; omega, fun W r p fuel hW => ?_⟩
  have hW1 : W.drop p = m1 ++ (m2 ++ r) := by simpa using hW
  rw [show fuel + (k1 + k2) = fuel + k2 + k1 by omega, h1 W _ p _ hW1,
    h2 W r _ fuel (Abstract.drop_add_of_drop hW1)]
  simp [List.append_assoc, Nat.add_assoc]

theorem steps_one {ls : List Formula} {m : Bytes} {e : Formula} (hm : m ≠ [])
    (h : ∀ (W r : Bytes) (p fuel : ℕ), W.drop p = m ++ r →
      Payload.lines W (fuel + 1) [] ls p = Payload.lines W fuel [] (ls ++ [e]) (p + m.length)) :
    Steps ls m [e] :=
  ⟨1, List.length_pos_iff.2 hm, h⟩

/-- **Every derivation can be printed** after any lines, adding lines that end with its
conclusion. -/
theorem HProv.steps {f : Formula} (h : HProv f) :
    ∀ ls : List Formula, ∃ mid out, Steps ls mid out ∧ out.getLast? = some f := by
  induction h with
  | ax ha he =>
    intro ls
    exact ⟨_, _, steps_one (by simp [recA]) fun W r p fuel hW => lines_recA ha he hW, rfl⟩
  | @mp a b hab _ ih1 ih2 =>
    intro ls
    obtain ⟨m1, o1, s1, l1⟩ := ih1 ls
    obtain ⟨m2, o2, s2, l2⟩ := ih2 (ls ++ o1)
    have hb : b.ordinary = true := (HProv.mp hab ‹_›).ordinary
    have ho1 : o1 ≠ [] := by rintro rfl; simp at l1
    have hi : getElem? (ls ++ o1 ++ o2) ((ls ++ o1).length - 1) = some (.imp a b) := by
      have := List.length_pos_iff.2 ho1
      rw [List.getElem?_append_left (by simp; omega), ← List.getLast?_eq_getElem?]
      simp [List.getLast?_append, l1]
    have hk : getElem? (ls ++ o1 ++ o2) ((ls ++ o1 ++ o2).length - 1) = some a := by
      rw [← List.getLast?_eq_getElem?]
      simp [List.getLast?_append, l2]
    refine ⟨m1 ++ m2 ++ recM ((ls ++ o1).length - 1) ((ls ++ o1 ++ o2).length - 1) b,
      o1 ++ o2 ++ [b], ?_, by simp⟩
    refine (s1.trans s2).trans ?_
    rw [← List.append_assoc]
    exact steps_one (by simp [recM]) fun W r p fuel hW => lines_recM hi hk hb hW
  | @gen l v hl ih =>
    intro ls
    obtain ⟨m1, o1, s1, l1⟩ := ih ls
    have hg : (l.general v).ordinary = true := (HProv.gen v hl).ordinary
    have hi : getElem? (ls ++ o1) ((ls ++ o1).length - 1) = some l := by
      rw [← List.getLast?_eq_getElem?]
      simp [List.getLast?_append, l1]
    refine ⟨m1 ++ recG ((ls ++ o1).length - 1) v (l.general v), o1 ++ [l.general v],
      s1.trans ?_, by simp⟩
    exact steps_one (by simp [recG]) fun W r p fuel hW => lines_recG hi hg hW

/-- **Every derivation is the end of an accepted payload.** -/
theorem payload_of_hprov {L : Formula} (h : HProv L) : ∃ w, payload w L = true := by
  obtain ⟨mid, out, ⟨k, hk, hs⟩, hl⟩ := h.steps []
  refine ⟨mid, ?_⟩
  have := hs mid [] 0 (mid.length + 1 - k) (by simp)
  unfold payload
  rw [show mid.length + 1 = mid.length + 1 - k + k by omega, this]
  obtain ⟨n, hn⟩ : ∃ n, mid.length + 1 - k = n + 1 := ⟨mid.length - k, by omega⟩
  rw [hn]
  simp [Payload.lines, hl]

end CDEBot.Arith
