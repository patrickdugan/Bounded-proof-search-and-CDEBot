import CDEBot.Statements.Claims.Lob

/-!
# The certificate-calculus interface (M13)

Phase 3 proves bounded Löb over an abstract certificate calculus. Provability is the parameter
`LobData.prov` on Foundation sentences (decision D5); this file states what Phase 3 assumes of it,
as the structure `CertLaws d`, together with the length calculus of Appendix B.2 that its uniform
field uses.

## The charged and uncharged parts (decision D3)

* **Charged** constructors are printed explicitly, with their length counted: the certificate
  printers (`baseWord`, `mpWord`, `specWord`, `cmpWord`), the printer expressions of the length
  recursion (17) (`Printer`, `Printer.lam`), and the certificate schemes (`Scheme`) that combine
  base, modus ponens, specialization at the budget numeral, comparison and bounded quotation of an
  input word.
* **Uncharged** PA reasoning is assumed through the fields of `CertLaws`: the logic of the theory,
  erasure and base encoding (Proposition 32), the diagonal lemma, and the PA-uniform acceptance of
  certificate schemes (Proposition 33 with the checker equations (16), the length recursion and
  the thresholds `T_h`, proved inside PA).

## Where each field is discharged (the M13 mapping to M18–M20)

* `wf` (M20, M21): the installed `V`, `R_{S_*}`, `R_loc` have no template arguments and at most
  2, 3, 3 free slots, and `R(s, t, a) = ∃z Tr(s, t, z, a)` mentions both sources.
* `mp`, `allMp`, `taut` (M19): the theory is closed under modus ponens, `∀`-distribution and
  propositional tautologies, and the translation `F°` commutes with the connectives.
* `spec`, `ltMono`, `groundEq`, `groundLt` (M17b, M19): instantiation at a ground term by (15),
  the order of numerals, and proofs of true ground equations and comparisons.
* `erasure`, `base` (M19, M20): Proposition 32 in both directions. Accepted closed certificates
  erase to theorems, and every theorem has an ordinary payload.
* `diag` (M18): the parameterized diagonal lemma for the surface coding, through the term `d`.
* `uniform` (M20): PA proves, uniformly in the budget and the input word, that a well-typed
  certificate scheme is accepted and fits its budget beyond the threshold computed from its
  length vector.

No field mentions the half-budget implication or its conclusion: Lemma 17 combines `diag`,
`uniform` (twice) and `base` with the logic fields, as in Appendix B.2.
-/

namespace CDEBot.Claims

open Bytes Surface Surface.Wire Guest Interpreter

/-! ## Syntax without template arguments -/

/-- A term without template arguments (`?j.` occurs only inside payload declarations). -/
def _root_.CDEBot.Surface.Term.noParam : Term → Bool
  | .var _ | .zero => true
  | .succ t | .dec t | .len t | .d t | .beta t => t.noParam
  | .add t u | .mul t u | .cat t u | .quot t u | .inst t u => t.noParam && u.noParam
  | .good a b c e => a.noParam && b.noParam && c.noParam && e.noParam
  | .param _ => false

/-- A formula without template arguments. -/
def _root_.CDEBot.Surface.Formula.noParam : Formula → Bool
  | .eq a b | .lt a b => a.noParam && b.noParam
  | .falsum => true
  | .imp p q | .and p q | .or p q => p.noParam && q.noParam
  | .all p | .ex p => p.noParam
  | .param _ => false

/-- A ground term: closed and without template arguments. Its value is `teval`. -/
def _root_.CDEBot.Surface.Term.ground (t : Term) : Bool := t.scope == 0 && t.noParam

/-- `p ↔ q` as the conjunction of the two implications. -/
def iff (p q : Formula) : Formula := .and (.imp p q) (.imp q p)

/-- The propositional value of a formula when every subformula that is not `⊥`, `→`, `∧` or `∨`
is an atom with the value `v`. -/
def propVal (v : Formula → Bool) : Formula → Bool
  | .falsum => false
  | .imp p q => !propVal v p || propVal v q
  | .and p q => propVal v p && propVal v q
  | .or p q => propVal v p || propVal v q
  | f => v f

/-- A propositional tautology: true under every valuation of its atoms. -/
def PropTaut (T : Formula) : Prop := ∀ v, propVal v T = true

/-! ## Certificate printers (Appendix B) -/

/-- The base node `base(F, p)`: tag `0`, the end, and the ordinary payload `p`. -/
def baseWord (F : Formula) (p : Bytes) : Bytes := b!"0" ++ xfield F.encode ++ xfield p

/-- Modus ponens with end `F` and children `u : H → F`, `v : H`. -/
def mpWord (F : Formula) (u v : Bytes) : Bytes := b!"1" ++ xfield F.encode ++ u ++ v

/-- Specialization with end `F` at the closed term `t` of a child `u : ∀x H`. -/
def specWord (F : Formula) (t : Term) (u : Bytes) : Bytes :=
  b!"2" ++ xfield F.encode ++ xfield t.encode ++ u

/-- The comparison `j̄ < k̄`. -/
def cmpWord (j k : ℕ) : Bytes :=
  b!"3" ++ xfield (Formula.lt (Term.num j) (Term.num k)).encode ++ xfield (Term.num j).encode ++
    xfield (Term.num k).encode

/-! ## The length recursion (17) -/

/-- A length vector `λ = (a, d, m)`, standing for `a + d ℓ(k) + m |w|`. -/
@[ext] structure Cost where
  a : ℕ
  d : ℕ
  m : ℕ
  deriving DecidableEq, Repr

namespace Cost

instance : Add Cost := ⟨fun c c' => ⟨c.a + c'.a, c.d + c'.d, c.m + c'.m⟩⟩

/-- The bound `a + d ℓ(k) + m |w|` that the vector stands for. -/
def bound (c : Cost) (k : ℕ) (w : Bytes) : ℕ := c.a + c.d * ell k + c.m * w.length

end Cost

/-- **Printer expressions** (Appendix B.2): literals, the budget numeral `k̄`, the input word `w`
(a raw proof hole), concatenation and terminated hexadecimal fields. -/
inductive Printer where
  | str (s : Bytes)
  | numeral
  | hole
  | cat (U V : Printer)
  | hex (U : Printer)
  deriving DecidableEq, Repr

namespace Printer

/-- The bytes printed at the budget `k` and the input word `w`. -/
def eval (k : ℕ) (w : Bytes) : Printer → Bytes
  | str s => s
  | numeral => (Term.num k).encode
  | hole => w
  | cat U V => eval k w U ++ eval k w V
  | hex U => xfield (eval k w U)

/-- The constant `c_num` of the numeral bound `ℓ(k) ≤ |k̄| ≤ c_num (1 + ℓ(k))`. -/
def cnum : ℕ := 7

/-- **The length recursion (17)**: `λ(lit s) = |s| e₀`, `λ(k̄) = c_num (e₀ + e₁)`,
`λ(w) = e₂`, `λ(UV) = λU + λV`, `λ(hex U) = 2 λU + e₀`. -/
def lam : Printer → Cost
  | str s => ⟨s.length, 0, 0⟩
  | numeral => ⟨cnum, cnum, 0⟩
  | hole => ⟨0, 0, 1⟩
  | cat U V => lam U + lam V
  | hex U => ⟨2 * (lam U).a + 1, 2 * (lam U).d, 2 * (lam U).m⟩

end Printer

/-- The printer of `t` with its free slot `n` replaced by the budget numeral and the slot closed
(the term part of `F ↦ F(k̄)` under `n` binders). -/
def termPrinter (n : ℕ) : Term → Printer
  | .var i => if i = n then .numeral else .str (Term.var (if i < n then i else i - 1)).encode
  | .zero => .str b!"1"
  | .succ t => .cat (.str b!"2") (termPrinter n t)
  | .add t u => .cat (.str b!"3") (.cat (termPrinter n t) (termPrinter n u))
  | .mul t u => .cat (.str b!"4") (.cat (termPrinter n t) (termPrinter n u))
  | .cat t u => .cat (.str b!"5") (.cat (termPrinter n t) (termPrinter n u))
  | .dec t => .cat (.str b!"6") (termPrinter n t)
  | .len t => .cat (.str b!"7") (termPrinter n t)
  | .quot t u => .cat (.str b!"8") (.cat (termPrinter n t) (termPrinter n u))
  | .d t => .cat (.str b!"9") (termPrinter n t)
  | .inst t u => .cat (.str b!"a") (.cat (termPrinter n t) (termPrinter n u))
  | .beta t => .cat (.str b!"b") (termPrinter n t)
  | .good t u v w =>
    .cat (.str b!"c") (.cat (termPrinter n t)
      (.cat (termPrinter n u) (.cat (termPrinter n v) (termPrinter n w))))
  | .param j => .str (Term.param j).encode

/-- The printer of the encoding of `F(k̄)`, for a template `F` in the free slot `n`. -/
def formulaPrinter : ℕ → Formula → Printer
  | n, .eq a b => .cat (.str b!"0") (.cat (termPrinter n a) (termPrinter n b))
  | n, .lt a b => .cat (.str b!"1") (.cat (termPrinter n a) (termPrinter n b))
  | _, .falsum => .str b!"2"
  | n, .imp p q => .cat (.str b!"3") (.cat (formulaPrinter n p) (formulaPrinter n q))
  | n, .and p q => .cat (.str b!"4") (.cat (formulaPrinter n p) (formulaPrinter n q))
  | n, .or p q => .cat (.str b!"5") (.cat (formulaPrinter n p) (formulaPrinter n q))
  | n, .all p => .cat (.str b!"6") (formulaPrinter (n + 1) p)
  | n, .ex p => .cat (.str b!"7") (formulaPrinter (n + 1) p)
  | _, .param j => .str (Formula.param j).encode

/-! ## Certificate schemes -/

/-- **Certificate schemes**: constructor printers with the budget numeral and one input word.
`word e` is a fixed closed word, `hole` the input word `w : φ(k̄)`, `qhole` its bounded
quotation `Q_{φ,⌊·/D⌋,k}(w)` (Proposition 33), and `spec S` specializes `S` at `k̄`. -/
inductive Scheme where
  | word (e : Bytes)
  | hole
  | qhole
  | mp (S T : Scheme)
  | spec (S : Scheme)
  | cmp (j : ℕ)
  deriving DecidableEq, Repr

namespace Scheme

variable (vf : Formula) (gs : List Formula) (φ : Formula) (D : ℕ)

/-- The end of a scheme as a template in the budget slot `0`, for the input `w : φ(k̄)` with
`|w| ≤ ⌊k/D⌋`: a word ends in its decoded end, the input in `φ`, its quotation in
`□*_{⌊k/D⌋} φ(k)`, specialization substitutes the budget for the bound variable, and the
comparison `j̄ < k̄` ends in `j̄ < k`. -/
def typed : Scheme → Option Formula
  | word e => decode e vf gs false
  | hole => some φ
  | qhole => some (boxDiv vf φ D)
  | mp S T =>
    match typed S, typed T with
    | some (.imp H F), some H' => if H = H' then some F else none
    | _, _ => none
  | spec S =>
    match typed S with
    | some (.all H) => some (H.instantiate (.var 0))
    | _ => none
  | cmp j => some (.lt (Term.num j) (.var 0))

/-- The printer of a scheme: each node prints its tag and its end at `k̄`, then its fields and
children as in `cert`. -/
def printer : Scheme → Printer
  | word e => .str e
  | hole => .hole
  | qhole =>
    .cat (.str b!"4") (.cat (.hex (formulaPrinter 0 (boxDiv vf φ D)))
      (.cat (.hex (.str φ.encode)) (.cat (.hex .numeral)
        (.cat (.hex (.str (b!"1" ++ (Term.num D).encode))) .hole))))
  | mp S T =>
    .cat (.str b!"1") (.cat (.hex (formulaPrinter 0 ((typed vf gs φ D (mp S T)).getD .falsum)))
      (.cat (printer S) (printer T)))
  | spec S =>
    .cat (.str b!"2") (.cat (.hex (formulaPrinter 0 ((typed vf gs φ D (spec S)).getD .falsum)))
      (.cat (.hex .numeral) (printer S)))
  | cmp j =>
    .cat (.str b!"3") (.cat (.hex (formulaPrinter 0 (.lt (Term.num j) (.var 0))))
      (.cat (.hex (.str (Term.num j).encode)) (.hex .numeral)))

/-- The scheme printed at the budget `k` and the input word `w`. -/
def eval (k : ℕ) (w : Bytes) (S : Scheme) : Bytes := (printer vf gs φ D S).eval k w

/-- The largest comparison bound in the scheme. -/
def maxCmp : Scheme → ℕ
  | cmp j => j
  | mp S T => max (maxCmp S) (maxCmp T)
  | spec S => maxCmp S
  | _ => 0

/-- The threshold `T_h(a, b) = max{64, 2ha, (2hb)²}` of Appendix B.2. -/
def thresh (h a b : ℕ) : ℕ := max 64 (max (2 * h * a) ((2 * h * b) ^ 2))

/-- The cutoff of a scheme from input grade `⌊k/D⌋` to output grade `⌊k/D'⌋`: beyond every
comparison bound and beyond `T_h(a, d)` for its length vector `(a, d, m)`, with `h = D'`
when there is no input and `h = D D'` otherwise (then `m ⌊k/D⌋ + ⌊k/h⌋ ≤ ⌊k/D'⌋` when
`m D' < D`). -/
def cutoff (D' : ℕ) (S : Scheme) : ℕ :=
  max (maxCmp S) (thresh (if (printer vf gs φ D S).lam.m = 0 then D' else D * D')
    (printer vf gs φ D S).lam.a (printer vf gs φ D S).lam.d)

/-- The internal statement of a scheme with end `χ`: `□*_{⌊k/D'⌋} χ(k)`, from `□*_{⌊k/D⌋} φ(k)`
when the scheme uses its input. -/
def internal (χ : Formula) (D' : ℕ) (S : Scheme) : Formula :=
  if (printer vf gs φ D S).lam.m = 0 then boxDiv vf χ D'
  else .imp (boxDiv vf φ D) (boxDiv vf χ D')

end Scheme

/-! ## The interface -/

/-- **The certificate-calculus interface** (M13): the laws of the theory `d.prov` and of the
installation `d` that Phase 3 assumes. The table in the module docstring names the milestone that
discharges each field for the concrete installation. -/
structure CertLaws (d : LobData) : Prop where
  /-- The installed formulas have no template arguments and the expected free slots, and the
  return formulas use both source slots. -/
  wf : d.vf.noParam ∧ d.vf.scope ≤ 2 ∧ d.ret.noParam ∧ d.ret.scope ≤ 3 ∧ d.retLoc.noParam ∧
    d.retLoc.scope ≤ 3 ∧ d.ret.frees 0 ∧ d.ret.frees 1 ∧ d.retLoc.frees 0 ∧ d.retLoc.frees 1
  /-- Modus ponens. -/
  mp : ∀ {F G : Formula}, d.Thm (.imp F G) → d.Thm F → d.Thm G
  /-- `∀`-distribution: `∀x (A → C), ∀x A ⊢ ∀x C`. -/
  allMp : ∀ {A C : Formula}, d.Thm (.all (.imp A C)) → d.Thm (.all A) → d.Thm (.all C)
  /-- The universal closure of a propositional tautology in one free slot. -/
  taut : ∀ {T : Formula}, T.scope ≤ 1 → T.noParam = true → PropTaut T → d.Thm (.all T)
  /-- Instantiation at a ground term. -/
  spec : ∀ {A : Formula} {t : Term}, t.ground = true → d.Thm (.all A) →
    d.Thm (A.instantiate t)
  /-- `∀x (K̄' < x → K̄ < x)` for `K ≤ K'`. -/
  ltMono : ∀ {K K' : ℕ}, K ≤ K' →
    d.Thm (.all (.imp (.lt (Term.num K') (.var 0)) (.lt (Term.num K) (.var 0))))
  /-- A true ground equation is a theorem. -/
  groundEq : ∀ {a b : Term}, a.ground = true → b.ground = true → teval a = teval b →
    d.Thm (.eq a b)
  /-- A true ground comparison is a theorem. -/
  groundLt : ∀ {a b : Term}, a.ground = true → b.ground = true → teval a < teval b →
    d.Thm (.lt a b)
  /-- **Erasure** (Proposition 32): the end of an accepted closed certificate is a theorem. -/
  erasure : ∀ {w : Bytes} {F : Formula}, decode w d.vf d.gs false = some F → d.Thm F
  /-- **Base encoding** (Proposition 32, converse): a theorem has an ordinary payload. -/
  base : ∀ {F : Formula}, F.scope = 0 → F.noParam = true → d.Thm F →
    ∃ p, payload p (tr d.gs F).lower = true
  /-- **The diagonal lemma**: for `G(u, x)` (slot `0` the code `u`, slot `1` the budget `x`) a
  fixed point `ψ(x)` with `⊢ ∀x (ψ(x) ↔ G(⌜ψ⌝, x))`. -/
  diag : ∀ G : Formula, G.scope ≤ 2 → G.noParam = true → ∃ ψ : Formula, ψ.scope ≤ 1 ∧
    ψ.noParam = true ∧ d.Thm (.all (iff ψ (G.instantiate (Term.num (wordnum ψ.encode)))))
  /-- **Uniform acceptance of certificate schemes** (Proposition 33, PA-uniform form, with the
  checker equations, the length recursion and the thresholds proved inside PA): for an input
  template `φ` at grade `⌊k/D⌋` and a scheme of end `χ` using its input `m` times with
  `m D' < D`, `⊢ ∀k > K (□*_{⌊k/D⌋} φ(k) → □*_{⌊k/D'⌋} χ(k))` at the computed cutoff `K` (without
  the antecedent when `m = 0`). -/
  uniform : ∀ {φ χ : Formula} {D D' : ℕ} (S : Scheme), φ.scope ≤ 1 → φ.noParam = true →
    1 ≤ D → 1 ≤ D' → (S.printer d.vf d.gs φ D).lam.m * D' < D →
    S.typed d.vf d.gs φ D = some χ →
    d.Thm (tailForm (S.cutoff d.vf d.gs φ D D') (S.internal d.vf d.gs φ D χ D'))

/-! ## The dovetailing printer (Appendix F.4) -/

/-- All byte strings of length at most `n`. -/
def bytesUpTo : ℕ → List Bytes
  | 0 => [[]]
  | n + 1 => [] :: (List.range 256).flatMap fun c => (bytesUpTo n).map (UInt8.ofNat c :: ·)

/-- **The dovetailing proof search** of Appendix F.4, through stage `n`: the first pair `(K, p)`,
in the order of `K + |p|`, whose `p` is an ordinary payload for the tail `∀x (K̄ < x → F(x))`. -/
def dovetail (gs : List Formula) (F : Formula) (n : ℕ) : Option (ℕ × Bytes) :=
  ((List.range (n + 1)).flatMap fun N => (List.range (N + 1)).flatMap fun K =>
      (bytesUpTo (N - K)).map fun p => (K, p)).find? fun c =>
    payload c.2 (tr gs (tailForm c.1 F)).lower

/-- The instance word `tail(p, K, k) = MP(spec(base(p), k̄), compare(K̄, k̄))` of Appendix B.2. -/
def tailWord (F : Formula) (K : ℕ) (p : Bytes) (k : ℕ) : Bytes :=
  mpWord (F.instantiate (Term.num k))
    (specWord (.imp (.lt (Term.num K) (Term.num k)) (F.instantiate (Term.num k))) (Term.num k)
      (baseWord (tailForm K F) p))
    (cmpWord K k)

end CDEBot.Claims
