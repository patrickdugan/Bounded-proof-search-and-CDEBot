import CDEBot.Abstract.Reader
import CDEBot.Meta.Headline

/-!
# Soundness of the checkers in ℕ (M10)

`cert_succ` restates one step of the certificate checker `cert` with explicit binds, one function
per node kind. A node reads only the bytes it consumes (`cert_transport`), so the slice of a child
decodes on its own to the child's end (`decode_slice`). By induction on the certificate every end
is true (`cert_true`), and the contextual instructions preserve truth (`elaborate_true`).
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire
  CDEBot.Interpreter CDEBot.Claims

/-! ## One step of the checker -/

section Step

variable (w : Bytes) (vf : Formula) (gs : List Formula) (rec : ℕ → Option (ℕ × Formula))

/-- Base node: an ordinary payload for the lowered translation. -/
def body48 (fend : Formula) (p : ℕ) : Option (ℕ × Formula) :=
  (hexField w p).bind fun y =>
    if payload y.2 (tr gs fend).lower = true then some (y.1, fend) else none

/-- Modus ponens. -/
def body49 (fend : Formula) (p : ℕ) : Option (ℕ × Formula) :=
  (rec p).bind fun y =>
    match y.2 with
    | .imp h f =>
      if f ≠ fend then none
      else (rec y.1).bind fun z => if z.2 = h then some (z.1, fend) else none
    | _ => none

/-- Exact quotation. -/
def body53 (fend : Formula) (p : ℕ) : Option (ℕ × Formula) :=
  (rec p).bind fun y =>
    if fend = vf.many [Term.num (wordnum (slice w p y.1)), Term.num (wordnum y.2.encode)] then
      some (y.1, fend)
    else none

/-- Specialization. -/
def body50 (fend : Formula) (p : ℕ) (a : Bytes) : Option (ℕ × Formula) :=
  (readTermAll a).bind fun term =>
    if term.scope ≠ 0 then none
    else (rec p).bind fun z =>
      match z.2 with
      | .all h => if h.instantiate term = fend then some (z.1, fend) else none
      | _ => none

/-- Comparison. -/
def body51 (fend : Formula) (p : ℕ) (a b : Bytes) : Option (ℕ × Formula) :=
  (readTermAll a).bind fun x => (readTermAll b).bind fun y => x.numer.bind fun m =>
    y.numer.bind fun n => if m < n ∧ fend = .lt x y then some (p, fend) else none

/-- Bounded quotation, after the budget instruction. -/
def body52tail (fend phi : Formula) (k p : ℕ) (bt : ℕ × Term) : Option (ℕ × Formula) :=
  (rec p).bind fun c =>
    if bt.1 < c.1 - p ∨ c.2 ≠ phi.instantiate (Term.num k) then none
    else if boxend vf phi k bt.2 = fend then some (c.1, fend) else none

/-- Bounded quotation. -/
def body52 (fend : Formula) (p : ℕ) (a b : Bytes) : Option (ℕ × Formula) :=
  (readFormulaAll a).bind fun phi =>
    if 1 < phi.scope then none
    else (readTermAll b).bind fun t => t.numer.bind fun k => (hexField w p).bind fun z =>
      (readTermAll (z.2.drop 1)).bind fun t' =>
        if z.2.headD 0 ≠ 48 ∧ z.2.headD 0 ≠ 49 then none
        else t'.numer.bind fun m =>
          if z.2.headD 0 = 49 then
            (if m = 0 then none else some (k / m, Term.quot (Term.num k) t')).bind
              (body52tail vf rec fend phi k z.1)
          else body52tail vf rec fend phi k z.1 (m, t')

/-- The node body after the end field and the padding, by tag. -/
def certBody (tag : UInt8) (fend : Formula) (p : ℕ) : Option (ℕ × Formula) :=
  if tag = 48 then body48 w gs fend p
  else if tag = 49 then body49 rec fend p
  else if tag = 53 then body53 w vf rec fend p
  else (hexField w p).bind fun y =>
    if tag = 50 then body50 rec fend y.1 y.2
    else (hexField w y.1).bind fun z =>
      if tag = 51 then body51 fend z.1 y.2 z.2 else body52 w vf rec fend z.1 y.2 z.2

end Step

/-- The padding test of the padded checker after the end field at `p`. -/
def padTest (w raw : Bytes) (p : ℕ) : Option ℕ :=
  if w.length < p + 2 ^ raw.length then none
  else if (slice w p (p + 2 ^ raw.length)).all (· == 48) = true then some (p + 2 ^ raw.length)
  else none

theorem cert_succ (w : Bytes) (vf : Formula) (gs : List Formula) (pad : Bool) (fuel p : ℕ) :
    cert w vf gs pad (fuel + 1) p =
      (w[p]?).bind fun tag =>
        if tag < 48 ∨ 53 < tag then none
        else (hexField w (p + 1)).bind fun x =>
          (readFormulaAll x.2).bind fun fend =>
            if fend.scope ≠ 0 then none
            else if (pad && isConj fend) = true then
              (padTest w x.2 x.1).bind (certBody w vf gs (cert w vf gs pad fuel) tag fend)
            else certBody w vf gs (cert w vf gs pad fuel) tag fend x.1 := by
  rfl

/-! ## Windows -/

/-- `w'` holds the bytes of `w` from `x` to `q` at position `x'`, followed by `r`. -/
def Win (w : Bytes) (q : ℕ) (w' : Bytes) (x x' : ℕ) (r : Bytes) : Prop :=
  w'.drop x' = (w.drop x).take (q - x) ++ r

theorem length_take_drop {w : Bytes} {x q : ℕ} (hq : q ≤ w.length) :
    ((w.drop x).take (q - x)).length = q - x := by
  simp only [List.length_take, List.length_drop]
  omega

theorem win_mono {w w' r : Bytes} {q x x' y : ℕ} (h : Win w q w' x x' r) (hxy : x ≤ y)
    (hyq : y ≤ q) (hq : q ≤ w.length) : Win w q w' y (x' + (y - x)) r := by
  unfold Win at h ⊢
  rw [← List.drop_drop, h, List.drop_append_of_le_length (by rw [length_take_drop hq]; omega),
    List.drop_take, List.drop_drop, show x + (y - x) = y by omega,
    show q - x - (y - x) = q - y by omega]

theorem win_sub {w w' r : Bytes} {q x x' y z : ℕ} (h : Win w q w' x x' r) (hxy : x ≤ y)
    (hyz : y ≤ z) (hzq : z ≤ q) (hq : q ≤ w.length) :
    Win w z w' y (x' + (y - x)) ((w.drop z).take (q - z) ++ r) := by
  have h' := win_mono h hxy (by omega) hq
  unfold Win at h' ⊢
  rw [h', ← List.append_assoc]
  congr 1
  rw [show q - y = (z - y) + (q - z) by omega, List.take_add, List.drop_drop]
  congr 3
  omega

theorem win_getElem {w w' r : Bytes} {q x x' : ℕ} (h : Win w q w' x x' r) (hxq : x < q)
    (hq : q ≤ w.length) : w'[x']? = w[x]? := by
  have h1 := congrArg List.head? h
  rw [List.head?_drop, List.head?_append, List.head?_take, List.head?_drop] at h1
  rw [h1]
  simp [show q - x ≠ 0 by omega, List.getElem?_eq_getElem (show x < w.length by omega)]

theorem chunk_bounds {w b : Bytes} {x x1 : ℕ} (h : Wire.chunk w x = some (x1, b)) :
    x1 = x + b.length + 1 ∧ x1 ≤ w.length := by
  obtain ⟨r, hd, -, rfl⟩ := chunk_eq_some.1 h
  refine ⟨rfl, ?_⟩
  have := congrArg List.length hd
  simp only [List.length_drop, List.length_append, List.length_cons] at this
  omega

theorem win_chunk {w w' r b : Bytes} {q x x' x1 : ℕ} (h : Win w q w' x x' r)
    (hc : Wire.chunk w x = some (x1, b)) (hx1 : x1 ≤ q) :
    Wire.chunk w' x' = some (x' + (x1 - x), b) := by
  obtain ⟨rr, hd, hb, rfl⟩ := chunk_eq_some.1 hc
  refine chunk_eq_some.2 ⟨rr.take (q - x - b.length - 1) ++ r, ?_, hb, by omega⟩
  unfold Win at h
  rw [h, hd, show q - x = b.length + 1 + (q - x - b.length - 1) by omega, List.take_append,
    List.take_of_length_le (by omega)]
  simp only [show b.length + 1 + (q - x - b.length - 1) - b.length =
    (q - x - b.length - 1) + 1 by omega, List.take_succ_cons, List.append_assoc, List.cons_append,
    Nat.add_sub_cancel]

theorem hexField_bounds {w b : Bytes} {x x1 : ℕ} (h : hexField w x = some (x1, b)) :
    x1 = x + 2 * b.length + 1 ∧ x1 ≤ w.length := by
  obtain ⟨c, hc, hb⟩ := hexField_eq_some.1 h
  have := chunk_bounds hc
  rw [length_of_hexbytes hb] at this
  exact this

theorem win_hexField {w w' r b : Bytes} {q x x' x1 : ℕ} (h : Win w q w' x x' r)
    (hc : hexField w x = some (x1, b)) (hx1 : x1 ≤ q) :
    hexField w' x' = some (x' + (x1 - x), b) := by
  obtain ⟨c, hc, hb⟩ := hexField_eq_some.1 hc
  exact hexField_eq_some.2 ⟨c, win_chunk h hc hx1, hb⟩

theorem win_slice {w w' r : Bytes} {q x x' a b : ℕ} (h : Win w q w' x x' r) (hxa : x ≤ a)
    (hab : a ≤ b) (hbq : b ≤ q) (hq : q ≤ w.length) :
    slice w' (x' + (a - x)) (x' + (b - x)) = slice w a b := by
  have h' := win_mono h hxa (by omega) hq
  unfold Win at h'
  unfold slice
  rw [h', show x' + (b - x) - (x' + (a - x)) = b - a by omega,
    List.take_append_of_le_length (by rw [length_take_drop hq]; omega), List.take_take]
  congr 1
  omega

theorem win_length {w w' r : Bytes} {q x x' : ℕ} (h : Win w q w' x x' r) (hxq : x < q)
    (hq : q ≤ w.length) : x' + (q - x) ≤ w'.length := by
  have := congrArg List.length h
  rw [List.length_drop, List.length_append, length_take_drop hq] at this
  omega

theorem padTest_bounds {w raw : Bytes} {x x2 : ℕ} (h : padTest w raw x = some x2) :
    x2 = x + 2 ^ raw.length ∧ x2 ≤ w.length := by
  unfold padTest at h
  split_ifs at h with h1 h2
  obtain rfl := Option.some.inj h
  exact ⟨rfl, by omega⟩

theorem win_padTest {w w' r raw : Bytes} {q x x' x2 : ℕ} (h : Win w q w' x x' r)
    (hp : padTest w raw x = some x2) (hx2 : x2 ≤ q) (hq : q ≤ w.length) :
    padTest w' raw x' = some (x' + (x2 - x)) := by
  obtain ⟨rfl, -⟩ := padTest_bounds hp
  have hpos : 0 < 2 ^ raw.length := Nat.two_pow_pos _
  have hl := win_length h (by omega) hq
  have hs := win_slice h (le_refl x) (show x ≤ x + 2 ^ raw.length by omega) hx2 hq
  unfold padTest at hp ⊢
  split_ifs at hp with h1 h2
  rw [Nat.sub_self, Nat.add_zero, show x + 2 ^ raw.length - x = 2 ^ raw.length by omega] at hs
  simp only [show ¬ w'.length < x' + 2 ^ raw.length by omega, ↓reduceIte, hs, h2,
    show x + 2 ^ raw.length - x = 2 ^ raw.length by omega]

theorem win_prefix {w w' r : Bytes} {q x x' y : ℕ} (h : Win w q w' x x' r) (hxy : x ≤ y)
    (hyq : y ≤ q) (hq : q ≤ w.length) : Win w y w' x x' ((w.drop y).take (q - y) ++ r) := by
  have := win_sub h le_rfl hxy hyq hq
  rwa [Nat.sub_self, Nat.add_zero] at this

theorem win_slice0 {w w' r : Bytes} {q x x' b : ℕ} (h : Win w q w' x x' r) (hxb : x ≤ b)
    (hbq : b ≤ q) (hq : q ≤ w.length) : slice w' x' (x' + (b - x)) = slice w x b := by
  have := win_slice h le_rfl hxb hbq hq
  rwa [Nat.sub_self, Nat.add_zero] at this

/-! ## Transport of the node bodies -/

section Bodies

variable {w : Bytes} {vf : Formula} {gs : List Formula} {rec : ℕ → Option (ℕ × Formula)}

/-- The recursive call consumes bytes and stays inside the word. -/
def RecBound (w : Bytes) (rec : ℕ → Option (ℕ × Formula)) : Prop :=
  ∀ x y e, rec x = some (y, e) → x < y ∧ y ≤ w.length

/-- The recursive call in `w'` repeats each call in `w` on windows inside `[p, q]`. -/
def RecMoves (w w' : Bytes) (rec rec' : ℕ → Option (ℕ × Formula)) (p q : ℕ) : Prop :=
  ∀ x y e, rec x = some (y, e) → p ≤ x → y ≤ q → ∀ x' r, Win w y w' x x' r →
    rec' x' = some (x' + (y - x), e)

theorem RecMoves.mono {w' : Bytes} {rec' : ℕ → Option (ℕ × Formula)} {p q p₁ : ℕ}
    (h : RecMoves w w' rec rec' p q) (hp : p ≤ p₁) : RecMoves w w' rec rec' p₁ q :=
  fun x y e hr hx hy => h x y e hr (by omega) hy

/-- What a successful parse from `p` to `q` with result `e` gives: the bounds, and the same parse
in every word holding the bytes from `p` to `q` (with a matching recursive call). -/
def Transports (w : Bytes) (G : Bytes → (ℕ → Option (ℕ × Formula)) → ℕ → Option (ℕ × Formula))
    (rec : ℕ → Option (ℕ × Formula)) (p q : ℕ) (e : Formula) : Prop :=
  p ≤ q ∧ q ≤ w.length ∧ ∀ w' rec', RecMoves w w' rec rec' p q → ∀ p' r, Win w q w' p p' r →
    G w' rec' p' = some (p' + (q - p), e)

theorem body48_transport {fend e : Formula} {p q : ℕ} (h : body48 w gs fend p = some (q, e)) :
    e = fend ∧ Transports w (fun w' _ => body48 w' gs fend) rec p q e := by
  unfold body48 at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨y1, pl⟩, hy, h⟩ := h
  split_ifs at h with hpl
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hb1, hb2⟩ := hexField_bounds hy
  refine ⟨rfl, by omega, hb2, fun w' rec' _ p' r hw => ?_⟩
  beta_reduce
  unfold body48
  rw [win_hexField hw hy le_rfl]
  simp [hpl]

theorem body49_transport {fend e : Formula} {p q : ℕ} (hb : RecBound w rec)
    (h : body49 rec fend p = some (q, e)) :
    e = fend ∧ Transports w (fun _ rec' => body49 rec' fend) rec p q e := by
  unfold body49 at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨y1, ea⟩, hy, h⟩ := h
  cases ea with
  | imp hh f =>
    simp only at h
    split_ifs at h with hf
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨z1, eb⟩, hz, h⟩ := h
    split_ifs at h with heb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hy1, hy2⟩ := hb _ _ _ hy
    obtain ⟨hz1, hz2⟩ := hb _ _ _ hz
    refine ⟨rfl, by omega, hz2, fun w' rec' hm p' r hw => ?_⟩
    beta_reduce
    unfold body49
    rw [hm _ _ _ hy le_rfl (by omega) p' _ (win_prefix hw (by omega) (by omega) hz2)]
    simp only [Option.bind_some, hf, ↓reduceIte]
    rw [hm _ _ _ hz (by omega) le_rfl _ _ (win_sub hw (by omega) (by omega) le_rfl hz2)]
    simp only [Option.bind_some]
    rw [ite_eq_left_of_eq_true _ _ (eq_true heb)]
    congr 2
    omega
  | _ => simp at h

theorem body53_transport {fend e : Formula} {p q : ℕ} (hb : RecBound w rec)
    (h : body53 w vf rec fend p = some (q, e)) :
    e = fend ∧ Transports w (fun w' rec' => body53 w' vf rec' fend) rec p q e := by
  unfold body53 at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨y1, ea⟩, hy, h⟩ := h
  split_ifs at h with hf
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hy1, hy2⟩ := hb _ _ _ hy
  refine ⟨rfl, by omega, hy2, fun w' rec' hm p' r hw => ?_⟩
  beta_reduce
  unfold body53
  rw [hm _ _ _ hy le_rfl le_rfl p' r hw]
  simp only [Option.bind_some, win_slice0 hw (by omega) le_rfl hy2]
  simp [← hf]

theorem body50_transport {fend e : Formula} {p q : ℕ} {a : Bytes} (hb : RecBound w rec)
    (h : body50 rec fend p a = some (q, e)) :
    e = fend ∧ Transports w (fun _ rec' p => body50 rec' fend p a) rec p q e := by
  unfold body50 at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨term, hterm, h⟩ := h
  split_ifs at h with hs
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨z1, eb⟩, hz, h⟩ := h
  cases eb with
  | all hh =>
    simp only at h
    split_ifs at h with hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hz1, hz2⟩ := hb _ _ _ hz
    refine ⟨rfl, by omega, hz2, fun w' rec' hm p' r hw => ?_⟩
    beta_reduce
    unfold body50
    simp only [hterm, Option.bind_some, hs, ↓reduceIte]
    rw [hm _ _ _ hz le_rfl le_rfl p' r hw]
    simp [hi]
  | _ => simp at h

theorem body51_transport {fend e : Formula} {p q : ℕ} {a b : Bytes} (hp : p ≤ w.length)
    (h : body51 fend p a b = some (q, e)) :
    e = fend ∧ Transports w (fun _ _ p => body51 fend p a b) rec p q e := by
  unfold body51 at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, m, hm, n, hn, h⟩ := h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, le_rfl, hp, fun w' rec' _ p' r hw => ?_⟩
  beta_reduce
  unfold body51
  simp [hx, hy, hm, hn, hc]

theorem body52tail_transport {fend phi e : Formula} {k p q : ℕ} {bt : ℕ × Term}
    (hb : RecBound w rec) (h : body52tail vf rec fend phi k p bt = some (q, e)) :
    e = fend ∧ Transports w (fun _ rec' p => body52tail vf rec' fend phi k p bt) rec p q e := by
  unfold body52tail at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨c1, ec⟩, hc, h⟩ := h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hc1, hc2⟩ := hb _ _ _ hc
  refine ⟨rfl, by omega, hc2, fun w' rec' hm p' r hw => ?_⟩
  beta_reduce
  unfold body52tail
  rw [hm _ _ _ hc le_rfl le_rfl p' r hw]
  simp only [Option.bind_some, Nat.add_sub_cancel_left, h1, ↓reduceIte, h2]

theorem body52_transport {fend e : Formula} {p q : ℕ} {a b : Bytes} (hb : RecBound w rec)
    (h : body52 w vf rec fend p a b = some (q, e)) :
    e = fend ∧ Transports w (fun w' rec' p => body52 w' vf rec' fend p a b) rec p q e := by
  unfold body52 at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨phi, hphi, h⟩ := h
  by_cases hs : 1 < phi.scope
  · simp [hs] at h
  simp only [hs, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, k, hk, ⟨z1, ib⟩, hz, t', ht', h⟩ := h
  by_cases hins : ib.headD 0 ≠ 48 ∧ ib.headD 0 ≠ 49
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hins)] at h
    simp at h
  simp only [hins, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨hz1, hz2⟩ := hexField_bounds hz
  by_cases h49 : ib.headD 0 = 49
  · simp only [h49, ↓reduceIte] at h
    by_cases hm0 : m = 0
    · simp [hm0] at h
    simp only [hm0, ↓reduceIte, Option.bind_some] at h
    obtain ⟨rfl, hq1, hq2, hmv⟩ := body52tail_transport hb h
    refine ⟨rfl, by omega, hq2, fun w' rec' hmo p' r hw => ?_⟩
    beta_reduce
    unfold body52
    simp only [hphi, Option.bind_some, hs, ↓reduceIte, ht, hk]
    rw [win_hexField hw hz (by omega)]
    simp only [Option.bind_some, ht', h49, show ¬ ((49 : UInt8) ≠ 48 ∧ (49 : UInt8) ≠ 49) by decide,
      ↓reduceIte, hm, hm0]
    have hmv' := hmv w' rec' (hmo.mono (by omega)) _ r (win_mono hw (by omega) hq1 hq2)
    beta_reduce at hmv'
    rw [hmv']
    congr 2
    omega
  · simp only [h49, ↓reduceIte] at h
    obtain ⟨rfl, hq1, hq2, hmv⟩ := body52tail_transport hb h
    refine ⟨rfl, by omega, hq2, fun w' rec' hmo p' r hw => ?_⟩
    beta_reduce
    unfold body52
    simp only [hphi, Option.bind_some, hs, ↓reduceIte, ht, hk]
    rw [win_hexField hw hz (by omega)]
    simp only [Option.bind_some, ht', hins, ↓reduceIte, hm, h49]
    have hmv' := hmv w' rec' (hmo.mono (by omega)) _ r (win_mono hw (by omega) hq1 hq2)
    beta_reduce at hmv'
    rw [hmv']
    congr 2
    omega

theorem certBody_transport {tag : UInt8} {fend e : Formula} {p q : ℕ} (hb : RecBound w rec)
    (h : certBody w vf gs rec tag fend p = some (q, e)) :
    e = fend ∧ Transports w (fun w' rec' => certBody w' vf gs rec' tag fend) rec p q e := by
  unfold certBody at h
  by_cases h48 : tag = 48
  · simp only [h48, ↓reduceIte] at h
    obtain ⟨rfl, hq1, hq2, hmv⟩ := body48_transport (rec := rec) h
    refine ⟨rfl, hq1, hq2, fun w' rec' hmo p' r hw => ?_⟩
    simp only [certBody, h48, ↓reduceIte]
    exact hmv w' rec' hmo p' r hw
  by_cases h49 : tag = 49
  · simp only [h49, ↓reduceIte] at h
    obtain ⟨rfl, hq1, hq2, hmv⟩ := body49_transport hb h
    refine ⟨rfl, hq1, hq2, fun w' rec' hmo p' r hw => ?_⟩
    simp only [certBody, h49, ↓reduceIte]
    exact hmv w' rec' hmo p' r hw
  by_cases h53 : tag = 53
  · simp only [h53, ↓reduceIte] at h
    obtain ⟨rfl, hq1, hq2, hmv⟩ := body53_transport hb h
    refine ⟨rfl, hq1, hq2, fun w' rec' hmo p' r hw => ?_⟩
    simp only [certBody, h53, ↓reduceIte]
    exact hmv w' rec' hmo p' r hw
  simp only [h48, h49, h53, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨⟨y1, a⟩, hy, h⟩ := h
  obtain ⟨hy1, hy2⟩ := hexField_bounds hy
  by_cases h50 : tag = 50
  · simp only [h50, ↓reduceIte] at h
    obtain ⟨rfl, hq1, hq2, hmv⟩ := body50_transport hb h
    refine ⟨rfl, by omega, hq2, fun w' rec' hmo p' r hw => ?_⟩
    simp only [certBody, h48, h49, h53, ↓reduceIte]
    rw [win_hexField hw hy (by omega)]
    simp only [Option.bind_some, h50, ↓reduceIte]
    have hmv' := hmv w' rec' (hmo.mono (by omega)) _ r (win_mono hw (by omega) hq1 hq2)
    beta_reduce at hmv'
    rw [hmv']
    congr 2
    omega
  simp only [h50, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨⟨z1, b⟩, hz, h⟩ := h
  obtain ⟨hz1, hz2⟩ := hexField_bounds hz
  by_cases h51 : tag = 51
  · simp only [h51, ↓reduceIte] at h
    obtain ⟨rfl, hq1, hq2, hmv⟩ := body51_transport (rec := rec) hz2 h
    refine ⟨rfl, by omega, hq2, fun w' rec' hmo p' r hw => ?_⟩
    simp only [certBody, h48, h49, h53, ↓reduceIte]
    rw [win_hexField hw hy (by omega)]
    simp only [Option.bind_some, h50, ↓reduceIte]
    rw [win_hexField (win_mono hw (by omega) (by omega) hq2) hz (by omega)]
    simp only [Option.bind_some, h51, ↓reduceIte]
    have hmv' := hmv w' rec' (hmo.mono (by omega)) _ r (win_mono hw (by omega) hq1 hq2)
    beta_reduce at hmv'
    rw [show p' + (y1 - p) + (z1 - y1) = p' + (z1 - p) by omega, hmv']
    congr 2
    omega
  simp only [h51, ↓reduceIte] at h
  obtain ⟨rfl, hq1, hq2, hmv⟩ := body52_transport hb h
  refine ⟨rfl, by omega, hq2, fun w' rec' hmo p' r hw => ?_⟩
  simp only [certBody, h48, h49, h53, ↓reduceIte]
  rw [win_hexField hw hy (by omega)]
  simp only [Option.bind_some, h50, ↓reduceIte]
  rw [win_hexField (win_mono hw (by omega) (by omega) hq2) hz (by omega)]
  simp only [Option.bind_some, h51, ↓reduceIte]
  have hmv' := hmv w' rec' (hmo.mono (by omega)) _ r (win_mono hw (by omega) hq1 hq2)
  beta_reduce at hmv'
  rw [show p' + (y1 - p) + (z1 - y1) = p' + (z1 - p) by omega, hmv']
  congr 2
  omega

end Bodies

/-! ## A node reads only the bytes it consumes -/

/-- **Transport.** A successful node from `p` to `q` consumes at least twice the length of its
end, plus two bytes; and any word holding the same bytes, with any fuel above `q - p`, gives the
same node. -/
theorem cert_transport (w : Bytes) (vf : Formula) (gs : List Formula) (pad : Bool) :
    ∀ (fuel p q : ℕ) (e : Formula), cert w vf gs pad fuel p = some (q, e) →
      p + 2 * e.encode.length + 2 ≤ q ∧ q ≤ w.length ∧
      ∀ (w' : Bytes) (p' : ℕ) (r : Bytes) (fuel' : ℕ), Win w q w' p p' r → q - p < fuel' →
        cert w' vf gs pad fuel' p' = some (p' + (q - p), e) := by
  intro fuel
  induction fuel with
  | zero => intro p q e h; simp [cert] at h
  | succ f ih =>
    intro p q e h
    rw [cert_succ] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨tag, htag, h⟩ := h
    by_cases htg : tag < 48 ∨ 53 < tag
    · simp [htg] at h
    simp only [htg, ↓reduceIte, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, raw⟩, hraw, fend, hfend, h⟩ := h
    by_cases hsc : fend.scope ≠ 0
    · simp [hsc] at h
    simp only [hsc, ↓reduceIte] at h
    obtain ⟨hp1, hp1w⟩ := hexField_bounds hraw
    have hlen : fend.encode.length ≤ raw.length := (readFormulaAll_spec hfend).2
    have hb : RecBound w (cert w vf gs pad f) := fun x y e hc => by
      have := ih x y e hc
      exact ⟨by omega, this.2.1⟩
    -- the position after the padding
    obtain ⟨p2, hp2, hbody, hw2⟩ : ∃ p2, p1 ≤ p2 ∧
        certBody w vf gs (cert w vf gs pad f) tag fend p2 = some (q, e) ∧
        ∀ (w' : Bytes) (p1' : ℕ) (r : Bytes) (rec' : ℕ → Option (ℕ × Formula)), q ≤ w.length →
          p2 ≤ q → Win w q w' p1 p1' r →
          (if (pad && isConj fend) = true then
              (padTest w' raw p1').bind (certBody w' vf gs rec' tag fend)
            else certBody w' vf gs rec' tag fend p1') =
            certBody w' vf gs rec' tag fend (p1' + (p2 - p1)) := by
      by_cases hpad : (pad && isConj fend) = true
      · simp only [hpad, ↓reduceIte, Option.bind_eq_some_iff] at h
        obtain ⟨p2, hp2, h⟩ := h
        obtain ⟨hp2e, -⟩ := padTest_bounds hp2
        have := Nat.two_pow_pos raw.length
        refine ⟨p2, by omega, h, fun w' p1' r rec' hq hq2 hw => ?_⟩
        simp only [hpad, ↓reduceIte]
        rw [win_padTest hw hp2 hq2 hq, Option.bind_some]
      · simp only [hpad, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨p1, le_rfl, h, fun w' p1' r rec' _ _ _ => ?_⟩
        simp only [hpad, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.add_zero]
    obtain ⟨rfl, hq1, hq2, hmv⟩ := certBody_transport hb hbody
    refine ⟨by omega, hq2, fun w' p' r fuel' hw hfuel => ?_⟩
    obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
    have hp : p < q := by omega
    rw [cert_succ]
    rw [win_getElem hw hp hq2, htag]
    simp only [Option.bind_some, htg, ↓reduceIte]
    have hw1 := win_mono hw (show p ≤ p + 1 by omega) (by omega) hq2
    rw [show p' + (p + 1 - p) = p' + 1 by omega] at hw1
    rw [win_hexField hw1 hraw (by omega)]
    simp only [Option.bind_some, hfend, hsc, ↓reduceIte]
    have hwp1 := win_mono hw (show p ≤ p1 by omega) (by omega) hq2
    rw [show p' + 1 + (p1 - (p + 1)) = p' + (p1 - p) by omega, hw2 w' _ r _ hq2 hq1 hwp1]
    have hmo : RecMoves w w' (cert w vf gs pad f) (cert w' vf gs pad f') p2 q :=
      fun x y e hc hx hy x' r' hwin => (ih x y e hc).2.2 w' x' r' f' hwin (by omega)
    have hwp2 := win_mono hw (show p ≤ p2 by omega) hq1 hq2
    rw [show p' + (p1 - p) + (p2 - p1) = p' + (p2 - p) by omega]
    exact (hmv w' _ hmo _ r hwp2).trans (by congr 2; omega)

theorem length_slice {w : Bytes} {p q : ℕ} (hq : q ≤ w.length) : (slice w p q).length = q - p := by
  unfold slice
  exact length_take_drop hq

/-- **The slice of a node decodes on its own to the node's end.** -/
theorem decode_slice {w : Bytes} {vf : Formula} {gs : List Formula} {pad : Bool} {fuel p q : ℕ}
    {e : Formula} (h : cert w vf gs pad fuel p = some (q, e)) :
    decode (slice w p q) vf gs pad = some e := by
  obtain ⟨hpq, hq, hmv⟩ := cert_transport w vf gs pad fuel p q e h
  have hl := length_slice (p := p) hq
  have := hmv (slice w p q) 0 [] ((slice w p q).length + 1)
    (by unfold Win slice; simp) (by omega)
  unfold decode
  rw [this]
  simp [hl]

theorem cert_of_decode {w : Bytes} {vf : Formula} {gs : List Formula} {pad : Bool} {e : Formula}
    (h : decode w vf gs pad = some e) : cert w vf gs pad (w.length + 1) 0 = some (w.length, e) := by
  unfold decode at h
  split at h
  · rename_i q e' hc
    split_ifs at h with hq
    obtain rfl := Option.some.inj h
    rw [hc, hq]
  · simp at h

/-- **An accepted closed word is more than twice as long as the encoding of its end.** -/
theorem length_of_decode {w : Bytes} {vf : Formula} {gs : List Formula} {pad : Bool}
    {e : Formula} (h : decode w vf gs pad = some e) : 2 * e.encode.length + 2 ≤ w.length := by
  have := (cert_transport w vf gs pad _ _ _ _ (cert_of_decode h)).1
  omega

/-! ## Every accepted end is true -/

section Truth

variable {w : Bytes} {vf : Formula} {gs : List Formula} {pad : Bool}

/-- The recursive call returns true ends whose slices decode to them. -/
def RecTrue (w : Bytes) (vf : Formula) (gs : List Formula) (pad : Bool)
    (rec : ℕ → Option (ℕ × Formula)) : Prop :=
  ∀ x y e, rec x = some (y, e) →
    e.True' ∧ decode (slice w x y) vf gs pad = some e ∧ x < y ∧ y ≤ w.length

theorem readFormulaAll_vf {vf : Formula} (h : fNoParam vf) :
    readFormulaAll vf.encode = some vf := readFormulaAll_encode h

/-- `v(⌜w₀⌝, ⌜F₀⌝)` holds for the slice `w₀` of an accepted child with end `F₀`. -/
theorem verifier_holds (hv : VerifierSpec pad gs vf) (hvp : fNoParam vf) {u : Bytes}
    {F₀ : Formula} (hd : decode u vf gs pad = some F₀) {f : ℕ}
    (hf : decodeWord f = some F₀.encode) : vf.Holds (env [wordnum u, f]) := by
  rw [hv.2]
  unfold checkC
  simp only [decodeWord_wordnum, hf, readFormulaAll_encode hvp, hv.1, ↓reduceIte, hd,
    beq_self_eq_true]

theorem certBody_true (hg : GroundSpec gs) (hv : VerifierSpec pad gs vf)
    {rec : ℕ → Option (ℕ × Formula)} (hr : RecTrue w vf gs pad rec) {tag : UInt8}
    {fend e : Formula} (hfp : fNoParam fend) {p q : ℕ}
    (h : certBody w vf gs rec tag fend p = some (q, e)) : e.True' := by
  unfold certBody at h
  by_cases h48 : tag = 48
  · simp only [h48, ↓reduceIte, body48, Option.bind_eq_some_iff] at h
    obtain ⟨⟨y1, pl⟩, -, h⟩ := h
    split_ifs at h with hpl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact true_of_payload hg hfp hpl _
  by_cases h49 : tag = 49
  · simp only [h49, show ¬ ((49 : UInt8) = 48) by decide, ↓reduceIte] at h
    unfold body49 at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨y1, ea⟩, hy, h⟩ := h
    cases ea with
    | imp hh f =>
      simp only at h
      split_ifs at h with hf
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨z1, eb⟩, hz, h⟩ := h
      split_ifs at h with heb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have h1 := (hr _ _ _ hy).1
      have h2 := (hr _ _ _ hz).1
      simp only at heb
      subst heb
      rw [not_not] at hf
      subst hf
      exact h1 h2
    | _ => simp at h
  by_cases h53 : tag = 53
  · simp only [h53, show ¬ ((53 : UInt8) = 48) by decide, show ¬ ((53 : UInt8) = 49) by decide,
      ↓reduceIte] at h
    unfold body53 at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨y1, ea⟩, hy, h⟩ := h
    split_ifs at h with hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨-, hd, -, -⟩ := hr _ _ _ hy
    have hvp : fNoParam vf := by rw [hf] at hfp; exact fNoParam_of_many hfp
    simp only at hf
    rw [hf, Formula.True', holds_many_env _ _ _ (by simpa using hv.1)]
    simpa using verifier_holds hv hvp hd (decodeWord_wordnum _)
  simp only [h48, h49, h53, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨⟨y1, a⟩, -, h⟩ := h
  by_cases h50 : tag = 50
  · simp only [h50, ↓reduceIte, body50, Option.bind_eq_some_iff] at h
    obtain ⟨term, -, h⟩ := h
    split_ifs at h with hs
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨z1, eb⟩, hz, h⟩ := h
    cases eb with
    | all hh =>
      simp only at h
      split_ifs at h with hi
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have h1 := (hr _ _ _ hz).1
      rw [← hi, Formula.True', holds_instantiate]
      exact h1 _
    | _ => simp at h
  simp only [h50, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨⟨z1, b⟩, -, h⟩ := h
  by_cases h51 : tag = 51
  · simp only [h51, ↓reduceIte, body51, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, m, hm, n, hn, h⟩ := h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rw [hc.2]
    simp only [Formula.True', Formula.Holds, value_of_numer _ hm, value_of_numer _ hn]
    exact hc.1
  simp only [h51, ↓reduceIte, body52, Option.bind_eq_some_iff] at h
  obtain ⟨phi, hphi, h⟩ := h
  by_cases hs : 1 < phi.scope
  · simp [hs] at h
  simp only [hs, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨t, -, k, -, ⟨z2, ib⟩, -, t', -, h⟩ := h
  by_cases hins : ib.headD 0 ≠ 48 ∧ ib.headD 0 ≠ 49
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hins)] at h
    simp at h
  simp only [hins, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, h⟩ := h
  -- the bound and its term agree in value
  obtain ⟨bt, hbt, h⟩ : ∃ bt : ℕ × Term, bt.2.value (fun _ => 0) = bt.1 ∧
      body52tail vf rec fend phi k z2 bt = some (q, e) := by
    by_cases h49 : ib.headD 0 = 49
    · simp only [h49, ↓reduceIte] at h
      by_cases hm0 : m = 0
      · simp [hm0] at h
      simp only [hm0, ↓reduceIte, Option.bind_some] at h
      exact ⟨_, by simp [Term.value, value_of_numer _ hm], h⟩
    · simp only [h49, ↓reduceIte] at h
      exact ⟨_, value_of_numer _ hm, h⟩
  unfold body52tail at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨c1, ec⟩, hc, h⟩ := h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨-, hd, -, hc2⟩ := hr _ _ _ hc
  simp only [not_or, not_lt, not_not] at h1
  obtain ⟨hbound, hec⟩ := h1
  have hpp : fNoParam phi := (readFormulaAll_spec hphi).1
  have hvp : fNoParam vf := by
    rw [← h2] at hfp
    exact fNoParam_of_many hfp.2
  rw [← h2]
  unfold boxend
  simp only [Formula.True', Formula.Holds]
  refine ⟨wordnum (slice w z2 c1), ?_, ?_⟩
  · simp only [Term.value, cons_zero, numword_wordnum, value_shift_one, hbt,
      length_slice hc2]
    omega
  · rw [holds_many_env _ _ _ (by simpa using hv.1)]
    have hinst : instcode (wordnum phi.encode) k =
        wordnum (phi.instantiate (Term.num k)).encode := by
      simp [instcode, readFormulaAll_encode hpp]
    have := verifier_holds hv hvp hd (f := instcode (wordnum phi.encode) k)
      (by rw [hinst, decodeWord_wordnum, hec])
    simpa [Term.value, value_shift_one] using this

/-- **Every end of an accepted node is true.** -/
theorem cert_true (hg : GroundSpec gs) (hv : VerifierSpec pad gs vf) :
    ∀ (fuel p q : ℕ) (e : Formula), cert w vf gs pad fuel p = some (q, e) → e.True' := by
  intro fuel
  induction fuel with
  | zero => intro p q e h; simp [cert] at h
  | succ f ih =>
    intro p q e h
    have hr : RecTrue w vf gs pad (cert w vf gs pad f) := fun x y e hc => by
      obtain ⟨h1, h2, -⟩ := cert_transport w vf gs pad f x y e hc
      exact ⟨ih x y e hc, decode_slice hc, by omega, h2⟩
    rw [cert_succ] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨tag, -, h⟩ := h
    by_cases htg : tag < 48 ∨ 53 < tag
    · simp [htg] at h
    simp only [htg, ↓reduceIte, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, raw⟩, -, fend, hfend, h⟩ := h
    have hfp := (readFormulaAll_spec hfend).1
    by_cases hsc : fend.scope ≠ 0
    · simp [hsc] at h
    simp only [hsc, ↓reduceIte] at h
    by_cases hpad : (pad && isConj fend) = true
    · simp only [hpad, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨p2, -, h⟩ := h
      exact certBody_true hg hv hr hfp h
    · simp only [hpad, Bool.false_eq_true, ↓reduceIte] at h
      exact certBody_true hg hv hr hfp h

theorem decode_true (hg : GroundSpec gs) (hv : VerifierSpec pad gs vf) {e : Formula}
    (h : decode w vf gs pad = some e) : e.True' :=
  cert_true hg hv _ _ _ _ (cert_of_decode h)

end Truth

/-! ## The contextual elaborator -/

theorem elabStep_true {s t : Bytes} {ins : UInt8} {e e' : Formula}
    (h : elabStep s t ins e = some e') (he : e.True') : e'.True' := by
  unfold elabStep at h
  by_cases h1 : ins = 115 ∨ ins = 97 ∨ ins = 98
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h
    cases e with
    | all body =>
      simp only [Option.some.injEq] at h
      subst h
      rw [Formula.True', holds_instantiate]
      exact he _
    | _ => simp at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
  by_cases h2 : ins = 100
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at h
    cases e with
    | imp a rest =>
      cases a with
      | eq x y =>
        simp only at h
        split_ifs at h with hxy
        obtain rfl := Option.some.inj h
        exact he hxy
      | lt x y =>
        simp only at h
        split_ifs at h with hxy
        obtain rfl := Option.some.inj h
        exact he hxy
      | _ => simp at h
    | _ => simp at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at h
  by_cases h3 : ins = 112
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at h
    cases e with
    | and l r =>
      simp only [Option.some.injEq] at h
      subst h
      exact he.1
    | _ => simp at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at h
  simp at h

theorem foldr_elab_true {s t : Bytes} :
    ∀ (l : Bytes) (init : Option Formula) (e : Formula),
      l.foldr (fun ins acc => acc.bind (elabStep s t ins)) init = some e →
      (∀ e₀, init = some e₀ → e₀.True') → e.True'
  | [], init, e, h, hi => hi e h
  | ins :: l, init, e, h, hi => by
    rw [List.foldr_cons] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨e₁, h₁, h₂⟩ := h
    exact elabStep_true h₂ (foldr_elab_true l init e₁ h₁ hi)

theorem elaborate_true {vf : Formula} {gs : List Formula} (hg : GroundSpec gs)
    (hv : VerifierSpec false gs vf) {word s t : Bytes} {e : Formula}
    (h : elaborate word s t vf gs = some e) : e.True' := by
  unfold elaborate at h
  split_ifs at h with hs
  exact foldr_elab_true _ _ _ h fun e₀ h₀ => decode_true hg hv h₀

/-- **Soundness of both checkers in ℕ** (the semantic halves of Proposition 32 and Lemma 26). -/
@[headline] theorem checkerSoundness : CheckerSoundness := by
  intro pad vf R gs hg hv
  refine ⟨fun x w F h => decode_true hg hv h, fun hpad x w F h => ?_⟩
  subst hpad
  exact elaborate_true hg hv h

/-! ## Short words are rejected -/

theorem foldr_elab_none {s t : Bytes} :
    ∀ l : Bytes, l.foldr (fun ins acc => acc.bind (elabStep s t ins)) none = none
  | [] => rfl
  | ins :: l => by rw [List.foldr_cons, foldr_elab_none l]; rfl

theorem rejectsShort_closed (vf : Formula) (gs : List Formula) (R : Formula) (pad : Bool) :
    RejectsShort (.closed vf gs R pad) := by
  intro x w hw
  change decode w vf gs pad = none
  cases hd : decode w vf gs pad with
  | none => rfl
  | some e =>
    have := length_of_decode hd
    have := encode_ne_nil e
    have : 1 ≤ e.encode.length := List.length_pos_iff.2 this
    omega

theorem rejectsShort_contextual (vf : Formula) (gs : List Formula) (R : Formula) :
    RejectsShort (.contextual vf gs R) := by
  intro x w hw
  change elaborate w x.1 x.2 vf gs = none
  unfold elaborate
  split_ifs with hs
  · rfl
  · cases hd : decode (w.drop (Wire.sep w 0 64 + 1)) vf gs false with
    | none => exact foldr_elab_none _
    | some e =>
      have h1 := length_of_decode hd
      have h2 : 1 ≤ e.encode.length := List.length_pos_iff.2 (encode_ne_nil e)
      simp only [List.length_drop] at h1
      omega

theorem rejectsShort_principal {vf : Formula} {gs : List Formula} {R : Formula}
    {I : Installation} (hI : I ∈ principal vf gs R) : RejectsShort I := by
  simp only [principal, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl
  · exact rejectsShort_closed vf gs R false
  · exact rejectsShort_contextual vf gs R

theorem sound_principal {vf : Formula} {gs : List Formula} {R : Formula} {I : Installation}
    (hI : I ∈ principal vf gs R) (hg : GroundSpec gs) (hv : VerifierSpec false gs vf) :
    Sound I := by
  simp only [principal, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl
  · exact (checkerSoundness false vf R gs hg hv).1
  · exact (checkerSoundness false vf R gs hg hv).2 rfl

end CDEBot.Abstract
