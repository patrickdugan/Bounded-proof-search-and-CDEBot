import CDEBot.Abstract.FiniteSupport
import CDEBot.Abstract.Trees
import Mathlib.Data.Nat.Size

/-!
# The order of quantifiers and the combs (M11)

At a positive budget at most `N_b(k)` literal partners are exceptions (Theorem 21), while the
`2^n` combs of depth `n` have distinct texts; a comb outside the exceptions meets the ladder at
`(a_r, a_r)` (`coordinates_comb`). Counting gives Theorem 22 and the proportion bound; the
least-cutoff search of Corollary 23 is a finite maximum.

Proposition 24 bounds an accepting word from below by spelling: a decoded end `J` of a word `w`
has `2|J| + 2 ≤ |w|`, the joint query contains two copies of the partner's name, a nondigit byte
costs at least `48` bytes in a name, and a comb with `n` guards has at least `2n(n+1) + 50n`
nondigit bytes on its false spine.

* `sharpOrder` (Theorem 22), `leastCutoff` (Corollary 23), `combLowerBound` (Proposition 24),
  `combCounting` (Section 8) and `theorem2_3` (Theorem 2(3)).
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Guest CDEBot.Guest.Canonical
  CDEBot.Interpreter CDEBot.Claims

/-! ## The size of a substitution instance -/

section Size

variable {args : List Term} {j : ℕ} {u : Term}

theorem encode_bind_ge (hu : ∀ n, u.shift n 0 = u) (hj : args[j]? = some u) (n : ℕ)
    (π : ℕ → Term) : ∀ t : Term, t.anyVar (fun q => q == j + n) = true →
      u.encode.length ≤ (t.bind (Formula.manyVar args n) π).encode.length
  | .var i, h => by
    simp only [Term.anyVar, beq_iff_eq] at h
    subst h
    have e : Formula.manyVar args n (j + n) = u := by simp [Formula.manyVar, hj, hu]
    simp [Term.bind, e]
  | .zero, h | .param _, h => by simp [Term.anyVar] at h
  | .succ a, h | .dec a, h | .len a, h | .d a, h | .beta a, h => by
    simp only [Term.anyVar] at h
    have := encode_bind_ge hu hj n π a h
    simp only [Term.bind, Term.encode, List.length_append, List.length_cons, List.length_nil]
    omega
  | .add a b, h | .mul a b, h | .cat a b, h | .quot a b, h | .inst a b, h => by
    simp only [Term.anyVar, Bool.or_eq_true] at h
    simp only [Term.bind, Term.encode, List.length_append, List.length_cons, List.length_nil]
    rcases h with h | h
    · have := encode_bind_ge hu hj n π a h
      omega
    · have := encode_bind_ge hu hj n π b h
      omega
  | .good a b c e, h => by
    simp only [Term.anyVar, Bool.or_eq_true] at h
    simp only [Term.bind, Term.encode, List.length_append, List.length_cons, List.length_nil]
    rcases h with ((h | h) | h) | h
    · have := encode_bind_ge hu hj n π a h
      omega
    · have := encode_bind_ge hu hj n π b h
      omega
    · have := encode_bind_ge hu hj n π c h
      omega
    · have := encode_bind_ge hu hj n π e h
      omega

theorem encode_fbind_ge (hu : ∀ n, u.shift n 0 = u) (hj : args[j]? = some u)
    (πt : ℕ → ℕ → Term) (πf : ℕ → ℕ → Formula) : ∀ (f : Formula) (n : ℕ),
      f.anyVar (fun n q => q == j + n) n = true →
        u.encode.length ≤ (f.bind (Formula.manyVar args) πt πf n).encode.length
  | .eq a b, n, h | .lt a b, n, h => by
    simp only [Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.bind, Formula.encode, List.length_append, List.length_cons,
      List.length_nil]
    rcases h with h | h
    · have := encode_bind_ge hu hj n (πt n) a h
      omega
    · have := encode_bind_ge hu hj n (πt n) b h
      omega
  | .falsum, _, h | .param _, _, h => by simp [Formula.anyVar] at h
  | .imp p q, n, h | .and p q, n, h | .or p q, n, h => by
    simp only [Formula.anyVar, Bool.or_eq_true] at h
    simp only [Formula.bind, Formula.encode, List.length_append, List.length_cons,
      List.length_nil]
    rcases h with h | h
    · have := encode_fbind_ge hu hj πt πf p n h
      omega
    · have := encode_fbind_ge hu hj πt πf q n h
      omega
  | .all p, n, h | .ex p, n, h => by
    simp only [Formula.anyVar] at h
    simp only [Formula.bind, Formula.encode, List.length_append, List.length_cons,
      List.length_nil]
    have := encode_fbind_ge hu hj πt πf p (n + 1) h
    omega

/-- A substitution instance is at least as long as the argument of an occurring free slot. -/
theorem encode_many_ge (hu : ∀ n, u.shift n 0 = u) (hj : args[j]? = some u) {f : Formula}
    (hf : f.frees j = true) : u.encode.length ≤ (f.many args).encode.length :=
  encode_fbind_ge hu hj _ _ f 0 hf

end Size

/-! ## The size of a name -/

theorem two_pow_le_num_encode : ∀ (e v : ℕ), 2 ^ e ≤ v → 6 * e + 7 ≤ (Term.num v).encode.length
  | 0, v, h => by
    have hv : v ≠ 0 := by omega
    have := List.length_pos_iff.2 (encode_ne_nil_term (Term.num (v / 2)))
    rw [Term.num]
    simp only [hv, ↓reduceIte, Term.encode, Term.two, List.length_append, List.length_cons,
      List.length_nil]
    split <;> simp [Term.encode] <;> omega
  | e + 1, v, h => by
    have hv : v ≠ 0 := by have := Nat.one_le_two_pow (n := e + 1); omega
    have h2 : 2 ^ e ≤ v / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [pow_succ] at h
      exact h
    have := two_pow_le_num_encode e (v / 2) h2
    rw [Term.num]
    simp only [hv, ↓reduceIte, Term.encode, Term.two, List.length_append, List.length_cons,
      List.length_nil]
    split <;> simp [Term.encode] <;> omega

theorem foldl_wordnum_ge (a : ℕ) : ∀ c : Bytes,
    a * 256 ^ c.length ≤ c.foldl (fun n c => 256 * n + c.toNat) a
  | [] => by simp
  | x :: c => by
    simp only [List.foldl_cons, List.length_cons]
    have := foldl_wordnum_ge (256 * a + x.toNat) c
    calc a * 256 ^ (c.length + 1) = 256 * a * 256 ^ c.length := by ring
      _ ≤ (256 * a + x.toNat) * 256 ^ c.length := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := this

theorem two_pow_le_wordnum (c : Bytes) : 2 ^ (8 * c.length) ≤ wordnum c := by
  have := foldl_wordnum_ge 1 c
  rw [one_mul] at this
  rw [pow_mul]
  exact this

/-- The number of nondigit bytes. -/
def nondigits (s : Bytes) : ℕ := s.countP fun c => !isDigit c

theorem nondigits_append (s s' : Bytes) : nondigits (s ++ s') = nondigits s + nondigits s' :=
  List.countP_append

theorem nondigits_le_length (s : Bytes) : nondigits s ≤ s.length := List.countP_le_length

theorem nondigits_decimal (n : ℕ) : nondigits (decimal n) = 0 := by
  rw [nondigits, List.countP_eq_zero]
  intro c hc
  simp [isDigit_of_mem_decimal hc]

theorem chunk_encode_ge (c : Bytes) : 48 * nondigits c ≤ (chunk c).encode.length := by
  unfold chunk
  split
  · rename_i n hn
    rw [← decimal_of_readCanonical hn, nondigits_decimal]
    omega
  · have := two_pow_le_num_encode _ _ (two_pow_le_wordnum c)
    have := nondigits_le_length c
    omega

theorem foldl_name_ge : ∀ (cs : List Bytes) (t : Term),
    t.encode.length + 48 * nondigits cs.flatten ≤
      (cs.foldl (fun t c => Term.cat t (chunk c)) t).encode.length
  | [], t => by simp [nondigits]
  | c :: cs, t => by
    rw [List.foldl_cons, List.flatten_cons, nondigits_append]
    have := foldl_name_ge cs (Term.cat t (chunk c))
    have := chunk_encode_ge c
    simp only [Term.encode, List.length_append, List.length_cons, List.length_nil] at *
    omega

/-- **A name costs at least `48` bytes per nondigit byte.** -/
theorem name_encode_ge (s : Bytes) : 48 * nondigits s ≤ (name s).encode.length := by
  have := foldl_name_ge (runs s) (Term.num 1)
  rw [flatten_runs] at this
  unfold name
  omega

/-! ## The nondigit bytes of a comb -/

/-- The nondigit bytes of a list of lines. -/
def lineNondigits (ls : List Bytes) : ℕ := (ls.map nondigits).sum

theorem nondigits_unlines (ls : List Bytes) : lineNondigits ls ≤ nondigits (unlines ls) := by
  induction ls with
  | nil => simp [lineNondigits]
  | cons l ls ih =>
    simp only [lineNondigits, List.map_cons, List.sum_cons] at ih ⊢
    rw [unlines, List.map_cons, List.flatten_cons, ← unlines, nondigits_append, nondigits_append]
    omega

theorem nondigits_indent (j : ℕ) : nondigits (indent j) = 4 * j := by
  unfold nondigits indent
  rw [List.countP_replicate]
  have h : (!isDigit (32 : UInt8)) = true := by decide
  simp only [h, ↓reduceIte]

theorem nondigits_guard (p : Bytes) (j d : ℕ) (b : Bytes) :
    4 * j + 50 ≤ nondigits (render p (.guard j d b)) := by
  simp only [render, Op.level, renderBody, askBody, askMid, askPrefix, askSuffix,
    nondigits_append, nondigits_indent]
  have h1 : nondigits b!"if proof_search(" = 16 := by decide
  have h2 : nondigits b!", opp_source, \"opp(" = 19 := by decide
  have h3 : nondigits b!".source) == " = 12 := by decide
  have h4 : nondigits b!"\"):" = 3 := by decide
  omega

theorem lineNondigits_node (p : Bytes) (j d : ℕ) (b : Bytes) (U V : Tree Bytes Bytes) :
    4 * j + 50 + lineNondigits (body p (j + 1) V) ≤ lineNondigits (body p j (.node d b U V)) := by
  have := nondigits_guard p j d b
  simp only [body, ops, List.map_cons, List.map_append, lineNondigits, List.sum_cons,
    List.sum_append] at this ⊢
  omega

theorem lineNondigits_combTail (p : Bytes) (k : ℕ) (ai ar : Bytes) : ∀ (u : List Bool) (j : ℕ),
    4 * j * u.length + 2 * u.length ^ 2 + 48 * u.length ≤
      lineNondigits (body p j (combTail k ai ar u))
  | [], j => by simp
  | bit :: u, j => by
    have h1 := lineNondigits_node p j k (if bit then ar else ai) (.leaf ar) (combTail k ai ar u)
    have h2 := lineNondigits_combTail p k ai ar u (j + 1)
    simp only [combTail, List.length_cons]
    nlinarith

/-- **A comb with `n = |u| + 1` guards has at least `2n(n+1) + 50n` nondigit bytes.** -/
theorem nondigits_combText (p : Bytes) (k : ℕ) (ai ar : Bytes) (u : List Bool) :
    2 * (u.length + 1) * (u.length + 2) + 50 * (u.length + 1) ≤
      nondigits (combText p k ai ar u) := by
  have h1 := lineNondigits_node p 1 k ai (.leaf ai) (combTail k ai ar u)
  have h2 := lineNondigits_combTail p k ai ar u (1 + 1)
  have h3 := nondigits_unlines (header p :: body p 1 (.node k ai (.leaf ai) (combTail k ai ar u)))
  simp only [lineNondigits, List.map_cons, List.sum_cons] at h1 h2 h3
  change _ ≤ nondigits (unlines (header p :: body p 1 (.node k ai (.leaf ai)
    (combTail k ai ar u))))
  nlinarith

/-! ## Numerics -/

theorem sq_lt_two_pow : ∀ L, 7 ≤ L → L ^ 2 < 2 ^ (L - 1) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    have e : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := by
      rw [show L + 1 - 1 = L - 1 + 1 by omega, pow_succ]
      ring
    rw [e]
    nlinarith

theorem two_pow_ell_le {k : ℕ} (hk : 0 < k) : 2 ^ (ell k - 1) ≤ k ∧ 1 ≤ ell k := by
  have hs : 0 < Nat.size k := Nat.size_pos.2 hk
  have he : ell k = Nat.size k := by unfold ell; omega
  rw [he]
  exact ⟨Nat.lt_size.1 (by omega), hs⟩

/-- The numeric core of Proposition 24: a word of at least `384n(n+1) + 9600n + 4` bytes exceeds
every budget `k < 64n(n+1) + 4nℓ(k)`. -/
theorem budget_lt {k n w : ℕ} (hk : 0 < k) (hn : 1 ≤ n)
    (hb : k < 64 * n * (n + 1) + 4 * n * ell k) (hw : 384 * n * (n + 1) + 9600 * n + 4 ≤ w) :
    k < w := by
  by_contra hkw
  push Not at hkw
  obtain ⟨hpow, h1⟩ := two_pow_ell_le hk
  set L := ell k
  have hL : 80 * n + 2481 ≤ L := by
    by_contra hL
    push Not at hL
    have : 4 * n * L ≤ 4 * n * (80 * n + 2480) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hsq : k < L ^ 2 := by nlinarith
  have := sq_lt_two_pow L (by omega)
  omega

/-! ## Words of the scan -/

theorem length_le_of_mem_searchWords {k : ℕ} {w : Bytes} (h : w ∈ searchWords k) :
    w.length ≤ k := by
  simp only [searchWords, List.mem_filterMap, List.mem_range] at h
  obtain ⟨j, -, hj⟩ := h
  simp only [Words.rankword, Option.map_eq_some_iff] at hj
  obtain ⟨v, hv, rfl⟩ := hj
  rw [Words.unrank_eq_some_iff] at hv
  simp only [Words.toBytes, List.length_map]
  split at hv
  · rw [hv.1]
    simp
  · exact hv.1.2

/-! ## The return formula mentions the caller's slot -/

theorem env_update_zero (x y z v : ℕ) : Function.update (env [x, y, z]) 0 v = env [v, y, z] := by
  funext i
  rcases i with _ | _ | _ | i <;> simp [env, Function.update]

variable {I : Installation} {m : List Bytes}

theorem frees_zero (hR : ReturnSpec I m) {x : Frame} {a : ℕ} (h : Returns I m x a) :
    I.ret.frees 0 = true := by
  by_contra hf
  have := (holds_update_of_not_frees (Bool.eq_false_iff.2 hf) _ 0).2 (holds_of_returns hR h)
  rw [env_update_zero] at this
  obtain ⟨_, _, hs, _, _⟩ := (hR.2 _ _ _).1 this
  rw [decodeWord_zero] at hs
  cases hs

/-- The joint query holds two copies of the partner's name. -/
theorem queryJ_encode_ge (hR : ReturnSpec I m) {s t : Bytes} {a : ℕ}
    (h : Returns I m (s, t) a) :
    2 * (name t).encode.length + 1 ≤ (queryJ I.ret (s, t) a).encode.length := by
  have hn : ∀ n, (name t).shift n 0 = name t := fun n => shift_of_evalWord (evalWord_name _) n 0
  have h1 := encode_many_ge (args := [name s, name t, Term.num a]) (j := 1) hn rfl
    (frees_one hR h)
  have h0 := encode_many_ge (args := [name t, name s, Term.num a]) (j := 0) hn rfl
    (frees_zero hR h)
  simp only [queryJ, queryY, queryX, Formula.encode, List.length_append, List.length_cons,
    List.length_nil, Frame.swap]
  omega

/-! ## The statements -/

section Statements

variable {vf R : Formula} {gs : List Formula}

theorem sound_closed (hs : StandardModel m false vf gs (.closed vf gs R)) :
    Sound (.closed vf gs R) :=
  (checkerSoundness false vf R gs hs.ground hs.verifier).1

theorem comb_coordinates (hs : StandardModel m false vf gs (.closed vf gs R)) {i : ℕ}
    {p : Bytes} (hi : 1 ≤ i) (hil : i < m.length) (hp : validid p m = true) {k : ℕ}
    {u : List Bool}
    (hd : ladderMap (.closed vf gs R) m k (ladder k m, combText p k (act m i) (dflt m) u) =
      dflt m) :
    Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u) (dflt m) :=
  coordinates_comb hs.menu (sound_closed hs) hs.ret (rejectsShort_closed vf gs R false) hi hil
    hp hd

theorem combText_injOn (hm : Installed.menugood m = true) {i : ℕ} {p : Bytes} (hi : 1 ≤ i)
    (hil : i < m.length) (hp : validid p m = true) (k : ℕ) :
    Function.Injective (combText p k (act m i) (dflt m)) :=
  combText_injective hp (fun _ ha => Installed.ident_of_menugood hm ha) (act_mem hi hil.le)
    (dflt_mem hm) (act_ne_dflt hm hi hil) k

theorem setOf_length (n : ℕ) :
    {u : List Bool | u.length = n} = ↑(bitStrings n).toFinset := by
  ext u
  simp [mem_bitStrings]

theorem ncard_length (n : ℕ) : {u : List Bool | u.length = n}.ncard = 2 ^ n := by
  rw [setOf_length, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_bitStrings n),
    length_bitStrings]

theorem finite_length (n : ℕ) : {u : List Bool | u.length = n}.Finite := by
  rw [setOf_length]
  exact Finset.finite_toSet _

/-- At most `N_b(k)` combs of each depth meet a nondefault action of the ladder. -/
theorem ncard_exceptional (hs : StandardModel m false vf gs (.closed vf gs R)) {i : ℕ}
    {p : Bytes} (hi : 1 ≤ i) (hil : i < m.length) (hp : validid p m = true) {k : ℕ} (hk : 0 < k)
    (n : ℕ) :
    {u : List Bool | u.length = n ∧ ladderMap (.closed vf gs R) m k
      (ladder k m, combText p k (act m i) (dflt m) u) ≠ dflt m}.ncard ≤ wordCount k := by
  have hfs := (finiteSupport m false vf R gs hs).1 k hk
  refine (Set.ncard_le_ncard_of_injOn (s := {u : List Bool | u.length = n ∧
    ladderMap (.closed vf gs R) m k (ladder k m, combText p k (act m i) (dflt m) u) ≠ dflt m})
    (t := exceptions (.closed vf gs R) m k) (combText p k (act m i) (dflt m))
    (fun u hu => hu.2) (combText_injOn hs.menu hi hil hp k).injOn hfs.1).trans hfs.2

/-- At least `2^n - N_b(k)` combs of depth `n` meet the default of the ladder. -/
theorem ncard_default (hs : StandardModel m false vf gs (.closed vf gs R)) {i : ℕ}
    {p : Bytes} (hi : 1 ≤ i) (hil : i < m.length) (hp : validid p m = true) {k : ℕ} (hk : 0 < k)
    (n : ℕ) :
    2 ^ n - wordCount k ≤ {u : List Bool | u.length = n ∧ ladderMap (.closed vf gs R) m k
      (ladder k m, combText p k (act m i) (dflt m) u) = dflt m}.ncard := by
  set A := {u : List Bool | u.length = n ∧ ladderMap (.closed vf gs R) m k
      (ladder k m, combText p k (act m i) (dflt m) u) ≠ dflt m}
  set B := {u : List Bool | u.length = n ∧ ladderMap (.closed vf gs R) m k
      (ladder k m, combText p k (act m i) (dflt m) u) = dflt m}
  have hA : A.ncard ≤ wordCount k := ncard_exceptional hs hi hil hp hk n
  have hU : A ∪ B = {u : List Bool | u.length = n} := by
    ext u
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hD : Disjoint A B := by
    rw [Set.disjoint_left]
    intro u hu hu'
    exact hu.2 hu'.2
  have hAf : A.Finite := (finite_length n).subset fun u hu => hu.1
  have hBf : B.Finite := (finite_length n).subset fun u hu => hu.1
  have := Set.ncard_union_eq hD hAf hBf
  rw [hU, ncard_length] at this
  omega

theorem wordCount_lt (k : ℕ) : wordCount k < 2 ^ (7 * (k + 1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change Words.wordCount 100 (k + 1) < _
    rw [Words.wordCount_succ]
    change wordCount k + 100 ^ (k + 1) < _
    have h1 : 100 ^ (k + 1) ≤ 128 ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    have h2 : 2 ^ (7 * (k + 1)) = 128 ^ (k + 1) := by rw [pow_mul]; norm_num
    have h3 : 2 ^ (7 * (k + 1 + 1)) = 128 * 128 ^ (k + 1) := by
      rw [pow_mul, pow_succ]; norm_num; ring
    omega

/-- At every positive budget some comb of depth `7(k + 1)` meets the default. -/
theorem exists_comb_default (hs : StandardModel m false vf gs (.closed vf gs R)) {i : ℕ}
    {p : Bytes} (hi : 1 ≤ i) (hil : i < m.length) (hp : validid p m = true) {k : ℕ}
    (hk : 0 < k) : ∃ u ∈ bitStrings (7 * (k + 1)),
      Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
        (dflt m) := by
  have h := ncard_default hs hi hil hp hk (7 * (k + 1))
  have hlt := wordCount_lt k
  obtain ⟨u, hu, hd⟩ := Set.nonempty_of_ncard_ne_zero (s := {u : List Bool |
    u.length = 7 * (k + 1) ∧ ladderMap (.closed vf gs R) m k
      (ladder k m, combText p k (act m i) (dflt m) u) = dflt m}) (by omega)
  exact ⟨u, mem_bitStrings.2 hu, comb_coordinates hs hi hil hp hd⟩

theorem not_coordinates_act (hm : Installed.menugood m = true) {i : ℕ} (hi : 1 ≤ i)
    (hil : i < m.length) {s t : Bytes}
    (h : Coordinates (.closed vf gs R) m s t (dflt m)) :
    ¬ Coordinates (.closed vf gs R) m s t (act m i) := by
  intro h'
  rw [Coordinates, h] at h'
  have := congrArg Prod.fst h'
  simp only [Set.singleton_eq_singleton_iff] at this
  exact act_ne_dflt hm hi hil this.symm

/-- **Theorem 22** (sharp order of quantifiers). -/
@[headline] theorem sharpOrder : SharpOrder := by
  intro m vf R gs hs _ i p hi hil hp
  refine ⟨fun k hk => exists_comb_default hs hi hil hp hk, ?_, fun k n hk => ?_⟩
  · rintro ⟨K, hK⟩
    obtain ⟨u, -, hu⟩ := exists_comb_default hs hi hil hp (k := K + 1) (by omega)
    exact not_coordinates_act hs.menu hi hil hu (hK (K + 1) (by omega) u)
  · refine (ncard_default hs hi hil hp hk n).trans (Set.ncard_le_ncard ?_ ?_)
    · exact fun u hu => ⟨hu.1, comb_coordinates hs hi hil hp hu.2⟩
    · exact (finite_length n).subset fun u hu => hu.1

theorem foldr_max_mem : ∀ l : List ℕ, l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l
  | [] => Or.inl rfl
  | a :: l => by
    rw [List.foldr_cons]
    rcases foldr_max_mem l with h | h
    · rw [h]
      by_cases ha : a = 0
      · left
        simp [ha]
      · right
        simp
    · right
      rcases le_total a (l.foldr max 0) with hle | hle
      · rw [max_eq_right hle]
        exact List.mem_cons_of_mem _ h
      · rw [max_eq_left hle]
        exact List.mem_cons_self

theorem le_foldr_max : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.foldr max 0
  | b :: l, a, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

/-- **Corollary 23**, the least cutoff: below an upper cutoff `U`, the finite search `kmin`
computes the least cutoff. -/
theorem kmin_isLeast (I : Installation) (m : List Bytes) (B : ℕ → Bytes) (a : Bytes) (U : ℕ)
    (hU : ∀ j, U < j → Coordinates I m (ladder j m) (B j) a) :
    IsLeast {K | ∀ j, K < j → Coordinates I m (ladder j m) (B j) a} (kmin I m B a U) := by
  classical
  have hmem : ∀ j, j ∈ ((List.range U).map (· + 1)).filter
      (fun j => ¬ Coordinates I m (ladder j m) (B j) a) ↔
        (1 ≤ j ∧ j ≤ U) ∧ ¬ Coordinates I m (ladder j m) (B j) a := by
    intro j
    simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      exact ⟨⟨by omega, by omega⟩, h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact ⟨⟨j - 1, by omega, by omega⟩, h⟩
  unfold kmin
  constructor
  · intro j hj
    by_cases hjU : j ≤ U
    · by_contra hc
      have := le_foldr_max ((hmem j).2 ⟨⟨by omega, hjU⟩, hc⟩)
      convert absurd hj (by omega) using 0
    · exact hU j (by omega)
  · intro K hK
    rcases foldr_max_mem (((List.range U).map (· + 1)).filter
        (fun j => ¬ Coordinates I m (ladder j m) (B j) a)) with h | h
    · convert Nat.zero_le K
    · obtain ⟨-, hc⟩ := (hmem _).1 h
      by_contra hlt
      push Not at hlt
      exact hc (hK _ (by convert hlt using 1))

/-- **Corollary 23** (computing the least cutoff for a given tree). -/
@[headline] theorem leastCutoff : LeastCutoff := by
  intro m vf R gs hs
  refine ⟨fun i p T U _ hU => kmin_isLeast _ m _ _ U hU, fun _ i p hi hil hp K => ?_⟩
  obtain ⟨u, -, hu⟩ := exists_comb_default hs hi hil hp (k := K + 1) (by omega)
  exact ⟨u, K + 1, by omega, not_coordinates_act hs.menu hi hil hu⟩

/-- **Proposition 24**, the bound at one budget: below `64n(n+1) + 4nℓ(k)` the ladder defaults
against the comb with `n` guards. -/
theorem comb_default_of_lt (hs : StandardModel m false vf gs (.closed vf gs R)) {i : ℕ}
    {p : Bytes} {k : ℕ} {u : List Bool} (hk : 0 < k)
    (hb : k < 64 * (u.length + 1) * (u.length + 2) + 4 * (u.length + 1) * ell k) :
    ladderMap (.closed vf gs R) m k (ladder k m, combText p k (act m i) (dflt m) u) =
      dflt m := by
  set t := combText p k (act m i) (dflt m) u
  by_contra hne
  have hm := hs.menu
  have ha := (ladderMap_ne_dflt_iff hm).1 hne
  obtain ⟨-, w, hw⟩ := ladderMap_accepts hm ha rfl
  have hd := search_spec hw
  have hwk := length_le_of_mem_searchWords (search_mem hw)
  have hlen := length_of_decode (w := w) (vf := vf) (gs := gs) (pad := false) hd
  obtain ⟨hx, -⟩ := returns_of_joint hs.ret (sound_closed hs _ _ _ hd)
  have hJ := queryJ_encode_ge hs.ret hx
  have hQ := name_encode_ge t
  have hN : 2 * (u.length + 1) * (u.length + 2) + 50 * (u.length + 1) ≤ nondigits t :=
    nondigits_combText p k (act m i) (dflt m) u
  have hw' : 384 * (u.length + 1) * (u.length + 1 + 1) + 9600 * (u.length + 1) + 4 ≤
      w.length := by
    change 2 * (queryJ R (ladder k m, t) _).encode.length + 2 ≤ w.length at hlen
    change 2 * (name t).encode.length + 1 ≤ (queryJ R (ladder k m, t) _).encode.length at hJ
    nlinarith
  exact absurd (budget_lt hk (by omega) hb hw') (by omega)

/-- **Proposition 24** (a direct lower bound for the printed combs). -/
@[headline] theorem combLowerBound : CombLowerBound := by
  intro m vf R gs hs i p hi hil hp
  have part1 : ∀ k (u : List Bool), 0 < k →
      k < 64 * (u.length + 1) * (u.length + 2) + 4 * (u.length + 1) * ell k →
        Coordinates (.closed vf gs R) m (ladder k m) (combText p k (act m i) (dflt m) u)
          (dflt m) :=
    fun k u hk hb => comb_coordinates hs hi hil hp (comb_default_of_lt hs hk hb)
  refine ⟨part1, fun u K hK => ⟨?_, ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    set j := 64 * (u.length + 1) * (u.length + 2)
    have hj : 0 < j := by positivity
    have h1 := part1 j u hj (by
      have := (two_pow_ell_le hj).2
      have : 0 < 4 * (u.length + 1) * ell j := by positivity
      omega)
    exact not_coordinates_act hs.menu hi hil h1 (hK j hlt)
  · by_contra hlt
    push Not at hlt
    set n := u.length + 1
    set j := n * ell n
    have hn1 := (two_pow_ell_le (show 0 < n by omega)).2
    have hj : 0 < j := by positivity
    have hmono : ell n ≤ ell j := by
      unfold ell
      exact max_le_max le_rfl (Nat.size_le_size (Nat.le_mul_of_pos_right n (by omega)))
    have h1 := part1 j u hj (by
      have h5 : n * ell n ≤ n * ell j := Nat.mul_le_mul_left _ hmono
      have h6 : 0 < n * ell j := Nat.mul_pos (by omega) (by omega)
      have : n * ell n < 4 * n * ell j := by nlinarith
      change j < 64 * n * (u.length + 2) + 4 * n * ell j
      omega)
    exact not_coordinates_act hs.menu hi hil h1 (hK j hlt)

/-- **Section 8** (the proportion bound and a failing template at every positive budget). -/
@[headline] theorem combCounting : CombCounting := by
  intro m vf R gs hs i p hi hil hp
  refine ⟨fun k n hk => ncard_exceptional hs hi hil hp hk n, fun k u hk hu => ?_⟩
  refine comb_coordinates hs hi hil hp (comb_default_of_lt hs hk ?_)
  have hl := (two_pow_ell_le hk).2
  have h2 : k < 2 * ell k * (k / (2 * ell k) + 1) := Nat.lt_mul_div_succ k (by omega)
  rw [← hu] at h2
  nlinarith

/-- **Theorem 2(3)**. -/
@[headline] theorem theorem2_3 : Theorem2_3 := by
  intro m vf R gs hs
  refine ⟨fun k => ?_, fun _ i p hi hil hp K => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [(finiteSupport m false vf R gs hs).2.2.2]
      exact Set.finite_empty
    · exact ((finiteSupport m false vf R gs hs).1 k hk).1
  · obtain ⟨u, -, hu⟩ := exists_comb_default hs hi hil hp (k := K + 1) (by omega)
    exact ⟨u, K + 1, by omega, not_coordinates_act hs.menu hi hil hu⟩

end Statements

end CDEBot.Abstract
