import CDEBot.Statements.Claims.Calculus

/-!
# Lemma 34: the compared calculus (M16)

Lemma 34 compares the closed checker with Critch's internalized proof operations in the linear
case `E(m) = e m` (Appendix C). By the owner's decision of 2026-12-06 (decision 9, revised), M16
writes the laws of the compared calculus against its own proof and freezes this file before
proving Lemma 34.

## The compared calculus

A compared calculus `S` (`ComparedCalculus`) shares the surface syntax, the binary Horner numerals
and the wire code `⌜φ⌝ = wordnum φ.encode` with `S_*`, but has its own proofs: `S ⊢_n F` is
`prf n F`, and `Bew_S(z, f, m)` is the formula `bew`. Its box at the terms `m` and `x` is
`C_φ(m, x) = ∃z Bew_S(z, inst(⌜φ⌝, x), m)` (`cbox`).

Critch's Properties 1–4 (§4 of his paper, linear case) are the cost rules of compared schemes
(`CScheme`), as the certificate printers are for `S_*` (decision D3):

1. implication distribution, `□_a(p → q) → (□_b p → □_{a+b+c} q)`: modus ponens adds `c`;
2. quantifier distribution, `⊢_N ∀x φ(x)` gives `□_{C+2N+ℓ(k)} φ(k̄)`: specialization;
3. bounded necessitation, `⊢_N F` gives `□_{eN} □_N F`: a fixed proof is known to `S`;
4. bounded inner necessitation, `□_m φ → □_{em} □_m φ`, with its numerical substitutions visible:
   the input `w : φ(k̄)` with `|w| ≤ m` gives a proof of `C_φ(m̄, k̄)` of length `e m` (`nec`).

The target needed by modus ponens has `⌊k̄/D̄⌋` in its budget position, while the inner box of
Property 4 has the literal numeral `m̄`. Converting one into the other needs a proof of
`m̄ = ⌊k̄/D̄⌋`, the literal division proof, built from the fixed rules `divRules D` by
specialization and modus ponens, one step per binary digit of `k`; discharging the guard of a
tail theorem needs the comparison proof built from `cmpRules j` in the same way. Their costs are
quadratic in `ℓ(k)`.

`ComparedLaws S` holds the logic of `S`, the diagonal lemma, the fixed rules and the uniform law:
`S` proves, uniformly in the budget, that a compared scheme proves its end within its cost, and
that the cost fits the target grade beyond the threshold given by the polynomial tail estimate.
No law mentions the half-budget implication or its conclusion.

## Statements

* `PolynomialTail`, `ComparedThresholds`: the polynomial tail estimate and the cutoffs it gives.
* `Lemma34`: half-budget closure in the compared calculus.
* `DivisionPrinter`: the literal division proof printer in `S_*` (`division.py`), with its
  quadratic length.
* `LiteralExpansion`, `DummySlot`: the quantitative remarks of Appendix F.4 on literal quotation.
-/

namespace CDEBot.Claims

open Bytes Surface Surface.Wire Guest Interpreter

/-! ## The compared calculus -/

/-- **A compared calculus** in the sense of Critch's internalized proof operations, linear case:
`prf n F` is `S ⊢_n F` (an `S`-proof of the sentence `F` with at most `n` characters), `bew` the
formula `Bew_S(z, f, m)` in the slots `0, 1, 2`, `e` the linear expansion `E(m) = e m` of
Properties 3 and 4, `c` the constant of Property 1 and `C` the constant of Property 2. -/
structure ComparedCalculus where
  prf : ℕ → Formula → Prop
  bew : Formula
  e : ℕ
  c : ℕ
  C : ℕ

/-- `S ⊢ F`. -/
def ComparedCalculus.Thm (S : ComparedCalculus) (F : Formula) : Prop := ∃ n, S.prf n F

/-- The box `C_φ(m, x) = ∃z Bew_S(z, inst(⌜φ⌝, x), m)` at the bound `m` and the instance `x`. -/
def cbox (bew φ : Formula) (m x : Term) : Formula :=
  .ex (bew.many [.var 0, .inst (Term.num (wordnum φ.encode)) (x.shift 1 0), m.shift 1 0])

/-- The box `□^S_{⌊x/D⌋} φ(x) = C_φ(⌊x/D⌋, x)` with `x` the free slot `0`. -/
def cboxDiv (bew φ : Formula) (D : ℕ) : Formula :=
  cbox bew φ (.quot (.var 0) (Term.num D)) (.var 0)

/-! ## The literal division and comparison proofs -/

/-- `A_b(p) = μ·p + d_b` with `μ = SS0`, `d_0 = 0`, `d_1 = S0`: the step of the binary printer,
`num (2p + b) = A_b(num p)` when `2p + b > 0`. -/
def bitA (b : Bool) (p : Term) : Term := .add (.mul Term.two p) (if b then .succ .zero else .zero)

/-- `E_r(p, v)`: `p = D̄·v + r̄`. -/
def divE (D r : ℕ) (p v : Term) : Formula := .eq p (.add (.mul (Term.num D) v) (Term.num r))

/-- The end `v = quot(p, D̄)` of the division proof. -/
def divEnd (D : ℕ) (p v : Term) : Formula := .eq v (.quot p (Term.num D))

/-- The first equality `E_0(0, 0)`. -/
def divStart (D : ℕ) : Formula := divE D 0 .zero .zero

/-- The step at the bit `b` from the remainder `r` while the quotient prefix is zero and stays
zero (`2r + b < D`): `∀p (E_r(p, 0) → E_{r'}(A_b(p), 0))`. -/
def divStep1 (D r : ℕ) (b : Bool) : Formula :=
  .all (.imp (divE D r (.var 0) .zero) (divE D ((2 * r + b.toNat) % D) (bitA b (.var 0)) .zero))

/-- The step at the bit `b` from the remainder `r`, with `2r + b = Dj + r'`:
`∀p v (E_r(p, v) → E_{r'}(A_b(p), A_j(v)))`. -/
def divStep2 (D r : ℕ) (b : Bool) : Formula :=
  .all (.all (.imp (divE D r (.var 1) (.var 0))
    (divE D ((2 * r + b.toNat) % D) (bitA b (.var 1))
      (bitA ((2 * r + b.toNat) / D == 1) (.var 0)))))

/-- Euclidean division, `∀p v (E_r(p, v) → v = quot(p, D̄))` for `r < D`. -/
def divClose (D r : ℕ) : Formula :=
  .all (.all (.imp (divE D r (.var 1) (.var 0)) (divEnd D (.var 1) (.var 0))))

/-- **The rules of the literal division proof** by `D` (Appendix C): fixed true sentences of PA,
specialized at the printed prefixes. -/
def divRules (D : ℕ) : List Formula :=
  divStart D :: (List.range D).flatMap fun r =>
    ([false, true].filterMap fun b =>
      if (2 * r + b.toNat) / D = 0 then some (divStep1 D r b) else none) ++
    [divStep2 D r false, divStep2 D r true, divClose D r]

/-- **The rules of the comparison proof** of `j̄ < k̄` (Appendix C): the comparisons `j̄ < p̄` for
`j < p ≤ 2j + 1` (the first binary prefix of `k` above `j`), and `∀p (j̄ < p → j̄ < A_b(p))`. -/
def cmpRules (j : ℕ) : List Formula :=
  ((List.range (j + 1)).map fun i => .lt (Term.num j) (Term.num (j + 1 + i))) ++
    [false, true].map fun b =>
      .all (.imp (.lt (Term.num j) (.var 0)) (.lt (Term.num j) (bitA b (.var 0))))

/-! ## Compared schemes -/

/-- **Compared schemes**: proofs of the compared calculus built by Critch's operations from fixed
proofs and one input. Their ends are templates in the budget slot `0` (`x = k̄`) and the grade slot
`1` (`m̄`, the input grade `m = ⌊k/D⌋`). `thm F N` is a fixed proof of the sentence `F` within `N`
(Property 3); `spec F N` and `spec2 F N` specialize a fixed proof of a universal sentence `F`
within `N` at `k̄`, or at `m̄` and then `k̄` (Property 2); `hole` is the input `w : φ(k̄)` with
`|w| ≤ m`, and `nec` its inner box `C_φ(m̄, k̄)` (Property 4); `division N` is the literal division
proof of `m̄ = quot(k̄, D̄)` and `compare j N` the comparison proof of `j̄ < k̄`, from rules proved
within `N`; `mp` is modus ponens (Property 1). -/
inductive CScheme where
  | thm (F : Formula) (N : ℕ)
  | spec (F : Formula) (N : ℕ)
  | spec2 (F : Formula) (N : ℕ)
  | hole
  | nec
  | division (N : ℕ)
  | compare (j N : ℕ)
  | mp (T U : CScheme)
  deriving DecidableEq, Repr

/-- A cost `n m + a + b ℓ(k) + q ℓ(k)²` of a compared scheme at the budget `k` and the input grade
`m`. -/
@[ext] structure CCost where
  n : ℕ
  a : ℕ
  b : ℕ
  q : ℕ
  deriving DecidableEq, Repr

namespace CCost

/-- The sum of two costs. -/
def add (c c' : CCost) : CCost := ⟨c.n + c'.n, c.a + c'.a, c.b + c'.b, c.q + c'.q⟩

/-- The bound `n m + a + b ℓ(k) + q ℓ(k)²`. -/
def bound (c : CCost) (k m : ℕ) : ℕ := c.n * m + c.a + c.b * ell k + c.q * ell k ^ 2

end CCost

namespace CScheme

/-- The end of a scheme as a template in the slots `0` (budget) and `1` (grade), for the input
template `φ` at grade `⌊k/D⌋`. -/
def typed (bew φ : Formula) (D : ℕ) : CScheme → Option Formula
  | thm F _ => some F
  | spec F _ =>
    match F with
    | .all H => if F.scope = 0 then some H else none
    | _ => none
  | spec2 F _ =>
    match F with
    | .all (.all H) => if F.scope = 0 then some H else none
    | _ => none
  | hole => some φ
  | nec => some (cbox bew φ (.var 1) (.var 0))
  | division _ => some (.eq (.var 1) (.quot (.var 0) (Term.num D)))
  | compare j _ => some (.lt (Term.num j) (.var 0))
  | mp T U =>
    match typed bew φ D T, typed bew φ D U with
    | some (.imp H F), some H' => if H = H' then some F else none
    | _, _ => none

/-- The fixed proofs a scheme rests on exist: each `thm F N` within `N`, and the rules of each
division and comparison proof within its `N`. -/
def valid (S : ComparedCalculus) (D : ℕ) : CScheme → Prop
  | thm F N | spec F N | spec2 F N => S.prf N F
  | hole | nec => True
  | division N => ∀ F ∈ divRules D, S.prf N F
  | compare j N => ∀ F ∈ cmpRules j, S.prf N F
  | mp T U => valid S D T ∧ valid S D U

/-- **The cost of a scheme** by Critch's rules: a fixed proof costs its length `N`; specialization
at `k̄` costs `C + 2N + ℓ(k)` (Property 2), and at `m̄` and then `k̄` it applies this twice (with
`ℓ(m) ≤ ℓ(k)`); the input costs `m` and its inner box `e m` (Property 4); modus ponens adds `c`
(Property 1). The division proof is the first equality and `ℓ(k) + 1` steps of
`4N + 3C + c + 3ℓ(k)` each (a two-variable rule specialized twice, then modus ponens); the
comparison proof is a first comparison and at most `ℓ(k)` steps of `2N + C + c + ℓ(k)` each. -/
def cost (S : ComparedCalculus) : CScheme → CCost
  | thm _ N => ⟨0, N, 0, 0⟩
  | spec _ N => ⟨0, S.C + 2 * N, 1, 0⟩
  | spec2 _ N => ⟨0, 3 * S.C + 4 * N, 3, 0⟩
  | hole => ⟨1, 0, 0, 0⟩
  | nec => ⟨S.e, 0, 0, 0⟩
  | division N => ⟨0, 5 * N + 3 * S.C + S.c, 4 * N + 3 * S.C + S.c + 3, 3⟩
  | compare _ N => ⟨0, N, 2 * N + S.C + S.c, 1⟩
  | mp T U => ((cost S T).add (cost S U)).add ⟨0, S.c, 0, 0⟩

/-- The largest comparison bound in the scheme. -/
def maxCmp : CScheme → ℕ
  | compare j _ => j
  | mp T U => max (maxCmp T) (maxCmp U)
  | _ => 0

end CScheme

/-- The exponent `M = max{2(t+1), h u 2^{2t+1} (t+1)!}` of the polynomial tail estimate
(Appendix C): `h u ℓ(k)^t ≤ k` once `k ≥ 2^M`. -/
def polyM (h u t : ℕ) : ℕ := max (2 * (t + 1)) (h * u * 2 ^ (2 * t + 1) * (t + 1).factorial)

namespace CScheme

/-- The cutoff of a scheme from input grade `⌊k/D⌋` to output grade `⌊k/D'⌋`: beyond every
comparison bound and beyond `2^M` for the polynomial `max(1, a + b + q) ℓ(k)²`, with `h = D'` when
there is no input and `h = D D'` otherwise (then `n ⌊k/D⌋ + ⌊k/h⌋ ≤ ⌊k/D'⌋` when `n D' < D`). -/
def cutoff (S : ComparedCalculus) (D D' : ℕ) (T : CScheme) : ℕ :=
  max (maxCmp T) (2 ^ polyM (if (cost S T).n = 0 then D' else D * D')
    (max 1 ((cost S T).a + (cost S T).b + (cost S T).q)) 2)

/-- The internal statement of a scheme with end `χ`: `□^S_{⌊k/D'⌋} χ(k)`, from
`□^S_{⌊k/D⌋} φ(k)` when the scheme uses its input. -/
def internal (S : ComparedCalculus) (φ : Formula) (D : ℕ) (χ : Formula) (D' : ℕ)
    (T : CScheme) : Formula :=
  if (cost S T).n = 0 then cboxDiv S.bew χ D'
  else .imp (cboxDiv S.bew φ D) (cboxDiv S.bew χ D')

end CScheme

/-! ## The laws -/

/-- **The laws of a compared calculus** (Critch's Properties 1–4 in the linear case, written
against the proof of Lemma 34). -/
structure ComparedLaws (S : ComparedCalculus) : Prop where
  /-- The linear expansion has an integer factor `e ≥ 1`. -/
  e_pos : 1 ≤ S.e
  /-- `Bew_S` has no template arguments and at most three free slots. -/
  wf : S.bew.noParam = true ∧ S.bew.scope ≤ 3
  /-- A proof within `n` characters is a proof within `n' ≥ n`. -/
  mono : ∀ {n n' : ℕ} {F : Formula}, n ≤ n' → S.prf n F → S.prf n' F
  /-- Modus ponens. -/
  mp : ∀ {F G : Formula}, S.Thm (.imp F G) → S.Thm F → S.Thm G
  /-- `∀`-distribution. -/
  allMp : ∀ {A C : Formula}, S.Thm (.all (.imp A C)) → S.Thm (.all A) → S.Thm (.all C)
  /-- The universal closure of a propositional tautology in one free slot. -/
  taut : ∀ {T : Formula}, T.scope ≤ 1 → T.noParam = true → PropTaut T → S.Thm (.all T)
  /-- `∀x (K̄' < x → K̄ < x)` for `K ≤ K'`. -/
  ltMono : ∀ {K K' : ℕ}, K ≤ K' →
    S.Thm (.all (.imp (.lt (Term.num K') (.var 0)) (.lt (Term.num K) (.var 0))))
  /-- Equality substitution, `∀y ∀x (y = t(x) → (A(x, y) → A(x, t(x))))`. -/
  eqSub : ∀ {A : Formula} {t : Term}, A.scope ≤ 2 → A.noParam = true → t.scope ≤ 1 →
    t.noParam = true →
    S.Thm (.all (.all (.imp (.eq (.var 1) t) (.imp A (A.many [.var 0, t])))))
  /-- The rules of the literal division and comparison proofs are theorems. -/
  rules : ∀ D j : ℕ, 1 ≤ D → (∀ F ∈ divRules D, S.Thm F) ∧ ∀ F ∈ cmpRules j, S.Thm F
  /-- **The diagonal lemma** for the wire code. -/
  diag : ∀ G : Formula, G.scope ≤ 2 → G.noParam = true → ∃ ψ : Formula, ψ.scope ≤ 1 ∧
    ψ.noParam = true ∧ S.Thm (.all (iff ψ (G.instantiate (Term.num (wordnum ψ.encode)))))
  /-- **Uniform proofs of compared schemes** (Critch's Properties 1–4, with the literal division
  and comparison proofs and the polynomial tail estimate proved inside `S`): for an input template
  `φ` at grade `⌊k/D⌋` and a valid scheme of end `χ(k)` with `n D' < D`,
  `S ⊢ ∀k > K (□^S_{⌊k/D⌋} φ(k) → □^S_{⌊k/D'⌋} χ(k))` at the computed cutoff `K` (without the
  antecedent when the scheme has no input). -/
  uniform : ∀ {φ χ : Formula} {D D' : ℕ} (T : CScheme), φ.scope ≤ 1 → φ.noParam = true →
    1 ≤ D → 1 ≤ D' → T.valid S D → (T.cost S).n * D' < D → T.typed S.bew φ D = some χ →
    χ.scope ≤ 1 → S.Thm (tailForm (T.cutoff S D D') (T.internal S φ D χ D'))

/-! ## Statements -/

/-- **The polynomial tail estimate** (Appendix C): `h u ℓ(k)^t ≤ k` for `k ≥ 2^M`, with
`M = max{2(t+1), h u 2^{2t+1} (t+1)!}`. -/
def PolynomialTail : Prop :=
  ∀ h u t k : ℕ, 2 ^ polyM h u t ≤ k → h * u * ell k ^ t ≤ k

/-- **The cutoffs of compared schemes**: beyond `T.cutoff`, the cost at the input grade `⌊k/D⌋`
fits the output grade `⌊k/D'⌋` when `n D' < D`. -/
def ComparedThresholds : Prop :=
  ∀ (S : ComparedCalculus) (T : CScheme) (D D' k : ℕ), 1 ≤ D → 1 ≤ D' →
    (T.cost S).n * D' < D → T.cutoff S D D' < k → (T.cost S).bound k (k / D) ≤ k / D'

/-- **Lemma 34** (half-budget closure in the compared calculus): from the display (8) read in
`S`, `S ⊢ ∀k > K₀ (□^S_{⌊k/2⌋} P(k) → P(k))`, a cutoff `K` with `S ⊢ ∀k > K P(k)`. -/
def Lemma34 : Prop :=
  ∀ S : ComparedCalculus, ComparedLaws S → ∀ (P : Formula) (K₀ : ℕ), P.scope ≤ 1 →
    P.noParam = true → S.Thm (tailForm K₀ (.imp (cboxDiv S.bew P 2) P)) →
    ∃ K, S.Thm (tailForm K P)

/-- Specialize a universal sentence: drop its quantifier and instantiate the variable. -/
def specAll (F : Formula) (t : Term) : Formula :=
  match F with
  | .all H => H.instantiate t
  | F => F

/-- The literal division proof of `E_{n mod D}(n̄, ⌊n/D⌋‾)` from the base words `base R` of the
rules: from `E_0(0, 0)`, one step per binary digit `b` of `n`, most significant first. A step
specializes its rule at the printed prefix `p̄` (and quotient prefix `q̄`) and applies modus
ponens to the previous equality. -/
def divPrefix (base : Formula → Bytes) (D : ℕ) : ℕ → Bytes
  | 0 => base (divStart D)
  | n + 1 =>
    let p := (n + 1) / 2
    let b := decide ((n + 1) % 2 = 1)
    let fend := divE D ((n + 1) % D) (Term.num (n + 1)) (Term.num ((n + 1) / D))
    let child :=
      if p / D = 0 ∧ (2 * (p % D) + b.toNat) / D = 0 then
        specWord (specAll (divStep1 D (p % D) b) (Term.num p)) (Term.num p)
          (base (divStep1 D (p % D) b))
      else
        let R₁ := specAll (divStep2 D (p % D) b) (Term.num p)
        specWord (specAll R₁ (Term.num (p / D))) (Term.num (p / D))
          (specWord R₁ (Term.num p) (base (divStep2 D (p % D) b)))
    mpWord fend child (divPrefix base D p)
decreasing_by omega

/-- **The literal division proof printer** (Appendix C, `division.py`): a certificate of
`⌊n/D⌋‾ = quot(n̄, D̄)`, closing the prefix chain with Euclidean division. -/
def divProof (base : Formula → Bytes) (D n : ℕ) : Bytes :=
  let R₁ := specAll (divClose D (n % D)) (Term.num n)
  mpWord (divEnd D (Term.num n) (Term.num (n / D)))
    (specWord (specAll R₁ (Term.num (n / D))) (Term.num (n / D))
      (specWord R₁ (Term.num n) (base (divClose D (n % D)))))
    (divPrefix base D n)

/-- **The literal division proof** in `S_*` (Appendix C, `division.py`): from accepted base words
of the rules, the printer certifies `⌊n/D⌋‾ = quot(n̄, D̄)` with `O((1 + ℓ(n))²)` bytes. -/
def DivisionPrinter : Prop :=
  ∀ (vf : Formula) (gs : List Formula) (D : ℕ) (base : Formula → Bytes), 1 ≤ D →
    (∀ F ∈ divRules D, decode (base F) vf gs false = some F) →
    ∃ a : ℕ, ∀ n, decode (divProof base D n) vf gs false =
        some (divEnd D (Term.num n) (Term.num (n / D))) ∧
      (divProof base D n).length ≤ a * (1 + ell n) ^ 2

/-- **Literal quotation is linear on a genuine template** (Appendix F.4): when the free slot of `φ`
occurs, an accepted `w : φ(k̄)` with `|w| ≤ m` gives a certificate of the literal box
`B^V_{m,φ}(k̄)` of length at most `e_φ m`, uniformly in `k` and `m`. -/
def LiteralExpansion : Prop :=
  ∀ (vf : Formula) (gs : List Formula) (φ : Formula), vf.noParam = true → vf.scope ≤ 2 →
    φ.scope ≤ 1 → φ.frees 0 = true → ∃ e : ℕ, ∀ k m w,
      decode w vf gs false = some (φ.instantiate (Term.num k)) → w.length ≤ m →
        ∃ q, decode q vf gs false = some (boxend vf φ k (Term.num m)) ∧ q.length ≤ e * m

/-- **No linear rule on a dummy slot** (Appendix F.4): when the slot of `φ` does not occur, `φ` has
an accepted instance and `V` reads its formula argument, no `e` gives the uniform linear rule of
`LiteralExpansion`. One fixed word of length `m` would certify infinitely many distinct literal
boxes `B^V_{m,φ}(k̄)` within `e m` bytes. -/
def DummySlot : Prop :=
  ∀ (vf : Formula) (gs : List Formula) (φ : Formula) (w₀ : Bytes), vf.noParam = true →
    vf.scope ≤ 2 → vf.frees 1 = true → φ.scope ≤ 1 → φ.frees 0 = false →
    decode w₀ vf gs false = some (φ.instantiate (Term.num 0)) →
    ¬ ∃ e : ℕ, ∀ k m w, decode w vf gs false = some (φ.instantiate (Term.num k)) →
      w.length ≤ m →
        ∃ q, decode q vf gs false = some (boxend vf φ k (Term.num m)) ∧ q.length ≤ e * m

end CDEBot.Claims
