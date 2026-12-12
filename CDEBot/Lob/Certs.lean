import CDEBot.Lob.Length
import CDEBot.Abstract.Checker

/-!
# Certificate printers decode to their ends (M13)

The closed checker accepts each certificate printer of `Claims/Calculus.lean` at the expected end:

* `hexField_xfield`: a hexadecimal field reads back its bytes;
* `cert_at`: an accepted closed word placed inside a longer word is a node of that word;
* `decode_baseWord`, `decode_mpWord`, `decode_specWord`, `decode_cmpWord`: the base, modus
  ponens, specialization and comparison nodes;
* `decode_quotWord_div`, `decode_quotWord_lit`: bounded quotation with a quotient or a literal
  bound;
* `decode_exactWord`: exact quotation.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract

/-! ## Hexadecimal fields -/

/-- The digits of the hexadecimal field `X(b)`, without the terminating `.`. -/
def hexDigits (b : Bytes) : Bytes :=
  (b.map fun c => [xfield.hexChar (c.toNat / 16), xfield.hexChar (c.toNat % 16)]).flatten

theorem xfield_eq (b : Bytes) : xfield b = hexDigits b ++ [46] := rfl

theorem hexDigits_cons (c : UInt8) (b : Bytes) :
    hexDigits (c :: b) =
      xfield.hexChar (c.toNat / 16) :: xfield.hexChar (c.toNat % 16) :: hexDigits b := rfl

theorem hexChar_spec : ∀ n, n < 16 → hexDigit (xfield.hexChar n) = n ∧ xfield.hexChar n ≠ 46 := by
  decide

theorem dot_not_mem_hexDigits (b : Bytes) : (46 : UInt8) ∉ hexDigits b := by
  induction b with
  | nil => simp [hexDigits]
  | cons c b ih =>
    rw [hexDigits_cons]
    have hc := UInt8.toNat_lt c
    have h1 := (hexChar_spec (c.toNat / 16) (by omega)).2
    have h2 := (hexChar_spec (c.toNat % 16) (by omega)).2
    simp only [List.mem_cons, not_or]
    exact ⟨fun h => h1 h.symm, fun h => h2 h.symm, ih⟩

theorem hexbytes_hexDigits (b : Bytes) : hexbytes (hexDigits b) = some b := by
  induction b with
  | nil => rfl
  | cons c b ih =>
    rw [hexDigits_cons]
    have hc := UInt8.toNat_lt c
    have h1 := (hexChar_spec (c.toNat / 16) (by omega)).1
    have h2 := (hexChar_spec (c.toNat % 16) (by omega)).1
    have h3 : c.toNat / 16 < 16 ∧ c.toNat % 16 < 16 := ⟨by omega, by omega⟩
    simp only [hexbytes, h1, h2, h3, and_self, ↓reduceIte, ih, Option.map_some,
      Nat.div_add_mod, UInt8.ofNat_toNat]

theorem length_hexDigits (b : Bytes) : (hexDigits b).length = 2 * b.length := by
  have := length_xfield b
  rw [xfield_eq, List.length_append] at this
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- **A hexadecimal field reads back its bytes.** -/
theorem hexField_xfield {W r b : Bytes} {p : ℕ} (h : W.drop p = xfield b ++ r) :
    hexField W p = some (p + (2 * b.length + 1), b) := by
  rw [hexField_eq_some]
  refine ⟨hexDigits b, chunk_eq_some.2 ⟨r, ?_, dot_not_mem_hexDigits b, ?_⟩,
    hexbytes_hexDigits b⟩
  · rw [h, xfield_eq]; simp
  · rw [length_hexDigits]; omega

theorem readTermAll_encode {t : Term} (ht : t.noParam = true) : readTermAll t.encode = some t := by
  unfold readTermAll
  rw [readTerm_encode t.encode t ((Term.noParam_iff t).1 ht) _ 0 0 [] (by simp) (by omega)]
  simp

theorem drop_of_eq_append {W pre rest : Bytes} {n : ℕ} (hW : W = pre ++ rest)
    (hn : pre.length = n) : W.drop n = rest := by
  subst hW hn
  exact List.drop_left

/-! ## Nodes -/

section Nodes

variable {vf : Formula} {gs : List Formula}

/-- **Placement.** An accepted closed word is a node wherever it occurs. -/
theorem cert_at {pad : Bool} {u W r : Bytes} {p fuel : ℕ} {E : Formula}
    (h : decode u vf gs pad = some E) (hw : W.drop p = u ++ r) (hf : u.length < fuel) :
    cert W vf gs pad fuel p = some (p + u.length, E) := by
  have := (cert_transport u vf gs pad _ _ _ _ (cert_of_decode h)).2.2 W p r fuel
    (by unfold Win; simpa using hw) (by omega)
  simpa using this

theorem decode_of_cert {pad : Bool} {W : Bytes} {E : Formula}
    (h : cert W vf gs pad (W.length + 1) 0 = some (W.length, E)) :
    decode W vf gs pad = some E := by
  unfold decode
  rw [h]
  simp

/-- The head of a node of the closed checker: its tag and its end field. -/
theorem cert_node {W r : Bytes} {fuel : ℕ} {tag : UInt8} {E : Formula}
    (hW : W = tag :: (xfield E.encode ++ r)) (htag : ¬ (tag < 48 ∨ 53 < tag))
    (hE : E.scope = 0) (hEp : E.noParam = true) :
    cert W vf gs false (fuel + 1) 0 =
      certBody W vf gs (cert W vf gs false fuel) tag E (1 + (2 * E.encode.length + 1)) := by
  have h0 : W[0]? = some tag := by rw [hW]; rfl
  have h1 : W.drop 1 = xfield E.encode ++ r := by rw [hW]; rfl
  rw [cert_succ, h0, Option.bind_some]
  simp only [htag, ↓reduceIte, hexField_xfield h1, Option.bind_some,
    readFormulaAll_encode ((Formula.noParam_iff E).1 hEp), hE, ne_eq, not_true_eq_false,
    Bool.false_and, Bool.false_eq_true]

/-- **The base node** `base(F, p)` decodes to `F` when `p` is an ordinary payload for `F°`. -/
theorem decode_baseWord {F : Formula} {p : Bytes} (hF : F.scope = 0) (hFp : F.noParam = true)
    (hp : payload p (tr gs F).lower = true) : decode (baseWord F p) vf gs false = some F := by
  have hW : baseWord F p = 48 :: (xfield F.encode ++ xfield p) := by simp [baseWord]
  have hl : (baseWord F p).length = 1 + (2 * F.encode.length + 1) + (2 * p.length + 1) := by
    simp [baseWord]; omega
  have h2 : (baseWord F p).drop (1 + (2 * F.encode.length + 1)) = xfield p ++ [] :=
    drop_of_eq_append (pre := 48 :: xfield F.encode) (by simp [baseWord]) (by simp; omega)
  apply decode_of_cert
  rw [cert_node hW (by decide) hF hFp]
  simp only [certBody, ↓reduceIte, body48, hexField_xfield h2, Option.bind_some, hp, hl]

/-- **Modus ponens**: children `u : H → F` and `v : H` give `F`. -/
theorem decode_mpWord {F H : Formula} {u v : Bytes} (hF : F.scope = 0) (hFp : F.noParam = true)
    (hu : decode u vf gs false = some (.imp H F)) (hv : decode v vf gs false = some H) :
    decode (mpWord F u v) vf gs false = some F := by
  have hW : mpWord F u v = 49 :: (xfield F.encode ++ (u ++ v)) := by simp [mpWord]
  have hl : (mpWord F u v).length = 1 + (2 * F.encode.length + 1) + u.length + v.length := by
    simp [mpWord]; omega
  have h1 := cert_at (fuel := (mpWord F u v).length) hu
    (drop_of_eq_append (pre := 49 :: xfield F.encode) (by simp [mpWord]) (by simp; omega) :
      (mpWord F u v).drop (1 + (2 * F.encode.length + 1)) = u ++ v) (by omega)
  have h2 := cert_at (fuel := (mpWord F u v).length) hv
    (drop_of_eq_append (pre := 49 :: (xfield F.encode ++ u)) (by simp [mpWord]) (by simp; omega) :
      (mpWord F u v).drop (1 + (2 * F.encode.length + 1) + u.length) = v ++ []) (by omega)
  apply decode_of_cert
  rw [cert_node hW (by decide) hF hFp]
  simp only [certBody, show (49 : UInt8) ≠ 48 by decide, ↓reduceIte, body49, h1,
    Option.bind_some, ne_eq, not_true_eq_false, h2]
  rw [hl]

/-- **Specialization** at a ground term `t` of a child `u : ∀x H` with `H[t/x] = F`. -/
theorem decode_specWord {F H : Formula} {t : Term} {u : Bytes} (hF : F.scope = 0)
    (hFp : F.noParam = true) (ht : t.ground = true) (hu : decode u vf gs false = some (.all H))
    (hH : H.instantiate t = F) : decode (specWord F t u) vf gs false = some F := by
  simp only [Term.ground, Bool.and_eq_true, beq_iff_eq] at ht
  have hW : specWord F t u = 50 :: (xfield F.encode ++ (xfield t.encode ++ u)) := by
    simp [specWord]
  have hl : (specWord F t u).length =
      1 + (2 * F.encode.length + 1) + (2 * t.encode.length + 1) + u.length := by
    simp [specWord]; omega
  have h1 : (specWord F t u).drop (1 + (2 * F.encode.length + 1)) = xfield t.encode ++ u :=
    drop_of_eq_append (pre := 50 :: xfield F.encode) (by simp [specWord]) (by simp; omega)
  have h2 := cert_at (fuel := (specWord F t u).length) hu
    (drop_of_eq_append (pre := 50 :: (xfield F.encode ++ xfield t.encode)) (by simp [specWord])
        (by simp; omega) :
      (specWord F t u).drop (1 + (2 * F.encode.length + 1) + (2 * t.encode.length + 1)) =
        u ++ []) (by omega)
  apply decode_of_cert
  rw [cert_node hW (by decide) hF hFp]
  simp only [certBody, show (50 : UInt8) ≠ 48 by decide, show (50 : UInt8) ≠ 49 by decide,
    show (50 : UInt8) ≠ 53 by decide, ↓reduceIte, hexField_xfield h1, Option.bind_some, body50,
    readTermAll_encode ht.2, ht.1, ne_eq, not_true_eq_false, h2, hH]
  rw [hl]

/-- **Comparison** `j̄ < k̄` for `j < k`. -/
theorem decode_cmpWord {j k : ℕ} (h : j < k) :
    decode (cmpWord j k) vf gs false = some (.lt (Term.num j) (Term.num k)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = Formula.lt (Term.num j) (Term.num k) := ⟨_, rfl⟩
  rw [← hE]
  have hW : cmpWord j k =
      51 :: (xfield E.encode ++ (xfield (Term.num j).encode ++ xfield (Term.num k).encode)) := by
    simp [cmpWord, hE]
  have hl : (cmpWord j k).length = 1 + (2 * E.encode.length + 1) +
      (2 * (Term.num j).encode.length + 1) + (2 * (Term.num k).encode.length + 1) := by
    simp [cmpWord, hE]; omega
  have h1 : (cmpWord j k).drop (1 + (2 * E.encode.length + 1)) =
      xfield (Term.num j).encode ++ xfield (Term.num k).encode :=
    drop_of_eq_append (pre := 51 :: xfield E.encode) (by simp [cmpWord, hE]) (by simp; omega)
  have h2 : (cmpWord j k).drop (1 + (2 * E.encode.length + 1) +
      (2 * (Term.num j).encode.length + 1)) = xfield (Term.num k).encode ++ [] :=
    drop_of_eq_append (pre := 51 :: (xfield E.encode ++ xfield (Term.num j).encode))
      (by simp [cmpWord, hE]) (by simp; omega)
  apply decode_of_cert
  rw [cert_node hW (by decide) (by simp [hE]) (by simp [hE])]
  simp only [certBody, show (51 : UInt8) ≠ 48 by decide, show (51 : UInt8) ≠ 49 by decide,
    show (51 : UInt8) ≠ 53 by decide, show (51 : UInt8) ≠ 50 by decide, ↓reduceIte,
    hexField_xfield h1, hexField_xfield h2, Option.bind_some, body51,
    readTermAll_encode (Term.noParam_num _), Term.numer_num]
  rw [hl]
  simp [h, hE]

/-- The bounded quotation node `Q_{φ,t,k}(u)` with end `E` and budget instruction `ins`. -/
def quotWord (E φ : Formula) (k : ℕ) (ins u : Bytes) : Bytes :=
  b!"4" ++ xfield E.encode ++ xfield φ.encode ++ xfield (Term.num k).encode ++ xfield ins ++ u

theorem boxend_scope {φ : Formula} {k : ℕ} {lim : Term} (hvs : vf.scope ≤ 2)
    (hlim : lim.scope = 0) : (boxend vf φ k lim).scope = 0 := by
  have hm := Formula.scope_many_le (B := 1) (f := vf)
    (args := [.var 0, .inst (Term.num (wordnum φ.encode)) ((Term.num k).shift 1 0)])
    (by simpa using hvs) (by simp [Term.scope])
  simp only [boxend, Formula.scope, Term.scope, Term.shift_closed hlim, hlim]
  omega

theorem boxend_noParam {φ : Formula} {k : ℕ} {lim : Term} (hvf : vf.noParam = true)
    (hlim : lim.noParam = true) : (boxend vf φ k lim).noParam = true := by
  have hm := Formula.noParam_many (f := vf)
    (args := [.var 0, .inst (Term.num (wordnum φ.encode)) ((Term.num k).shift 1 0)]) hvf
    (by simp [Term.noParam])
  simp only [boxend, Formula.noParam, Term.noParam, Term.noParam_shift hlim, hm, Bool.and_self]

theorem length_quotWord (E φ : Formula) (k : ℕ) (ins u : Bytes) :
    (quotWord E φ k ins u).length = 1 + (2 * E.encode.length + 1) + (2 * φ.encode.length + 1) +
      (2 * (Term.num k).encode.length + 1) + (2 * ins.length + 1) + u.length := by
  simp [quotWord]; omega

/-- The common part of the two bounded quotation nodes: the node reads `φ` and `k̄`, and then
continues with the budget instruction at the returned position. -/
theorem cert_quotWord {E φ : Formula} {k : ℕ} {ins u : Bytes} (hE : E.scope = 0)
    (hEp : E.noParam = true) (hφp : φ.noParam = true) (hφ : φ.scope ≤ 1) :
    cert (quotWord E φ k ins u) vf gs false ((quotWord E φ k ins u).length + 1) 0 =
      (hexField (quotWord E φ k ins u) (1 + (2 * E.encode.length + 1) +
        (2 * φ.encode.length + 1) + (2 * (Term.num k).encode.length + 1))).bind fun z =>
        (readTermAll (z.2.drop 1)).bind fun t' =>
          if z.2.headD 0 ≠ 48 ∧ z.2.headD 0 ≠ 49 then none
          else t'.numer.bind fun m =>
            if z.2.headD 0 = 49 then
              (if m = 0 then none else some (k / m, Term.quot (Term.num k) t')).bind
                (body52tail vf (cert (quotWord E φ k ins u) vf gs false
                  (quotWord E φ k ins u).length) E φ k z.1)
            else body52tail vf (cert (quotWord E φ k ins u) vf gs false
              (quotWord E φ k ins u).length) E φ k z.1 (m, t') := by
  set W := quotWord E φ k ins u with hWdef
  have hW : W = 52 :: (xfield E.encode ++ (xfield φ.encode ++ (xfield (Term.num k).encode ++
      (xfield ins ++ u)))) := by simp [hWdef, quotWord]
  have h1 : W.drop (1 + (2 * E.encode.length + 1)) =
      xfield φ.encode ++ (xfield (Term.num k).encode ++ (xfield ins ++ u)) :=
    drop_of_eq_append (pre := 52 :: xfield E.encode) (by simp [hWdef, quotWord]) (by simp; omega)
  have h2 : W.drop (1 + (2 * E.encode.length + 1) + (2 * φ.encode.length + 1)) =
      xfield (Term.num k).encode ++ (xfield ins ++ u) :=
    drop_of_eq_append (pre := 52 :: (xfield E.encode ++ xfield φ.encode))
      (by simp [hWdef, quotWord]) (by simp; omega)
  rw [cert_node hW (by decide) hE hEp]
  simp only [certBody, show (52 : UInt8) ≠ 48 by decide, show (52 : UInt8) ≠ 49 by decide,
    show (52 : UInt8) ≠ 53 by decide, show (52 : UInt8) ≠ 50 by decide,
    show (52 : UInt8) ≠ 51 by decide, ↓reduceIte, hexField_xfield h1, hexField_xfield h2,
    Option.bind_some, body52, readFormulaAll_encode ((Formula.noParam_iff φ).1 hφp),
    show ¬ (1 < φ.scope) by omega, readTermAll_encode (Term.noParam_num k), Term.numer_num]

/-- The child of a bounded quotation node sits after the budget instruction. -/
theorem cert_quot_child {E φ : Formula} {k : ℕ} {ins u : Bytes} {G : Formula}
    (hu : decode u vf gs false = some G) :
    cert (quotWord E φ k ins u) vf gs false (quotWord E φ k ins u).length
        (1 + (2 * E.encode.length + 1) + (2 * φ.encode.length + 1) +
          (2 * (Term.num k).encode.length + 1) + (2 * ins.length + 1)) =
      some (1 + (2 * E.encode.length + 1) + (2 * φ.encode.length + 1) +
          (2 * (Term.num k).encode.length + 1) + (2 * ins.length + 1) + u.length, G) :=
  cert_at hu (drop_of_eq_append (pre := 52 :: (xfield E.encode ++ xfield φ.encode ++
      xfield (Term.num k).encode ++ xfield ins)) (rest := u ++ []) (by simp [quotWord])
      (by simp; omega)) (by rw [length_quotWord]; omega)

theorem drop_quot_ins (E φ : Formula) (k : ℕ) (ins u : Bytes) :
    (quotWord E φ k ins u).drop (1 + (2 * E.encode.length + 1) + (2 * φ.encode.length + 1) +
      (2 * (Term.num k).encode.length + 1)) = xfield ins ++ u :=
  drop_of_eq_append (pre := 52 :: (xfield E.encode ++ xfield φ.encode ++
    xfield (Term.num k).encode)) (by simp [quotWord]) (by simp; omega)

/-- **Bounded quotation with the quotient bound** `⌊k/D⌋`. -/
theorem decode_quotWord_div {φ : Formula} {k D : ℕ} {u : Bytes} (hvf : vf.noParam = true)
    (hvs : vf.scope ≤ 2) (hφ : φ.scope ≤ 1) (hφp : φ.noParam = true) (hD : 0 < D)
    (hu : decode u vf gs false = some (φ.instantiate (Term.num k))) (hlen : u.length ≤ k / D) :
    decode (quotWord (boxend vf φ k (.quot (Term.num k) (Term.num D))) φ k
        (b!"1" ++ (Term.num D).encode) u) vf gs false =
      some (boxend vf φ k (.quot (Term.num k) (Term.num D))) := by
  have hE := boxend_scope (φ := φ) (k := k) (lim := .quot (Term.num k) (Term.num D)) hvs
    (by simp [Term.scope])
  have hEp := boxend_noParam (φ := φ) (k := k) (lim := .quot (Term.num k) (Term.num D)) hvf
    (by simp [Term.noParam])
  change decode (quotWord _ φ k (49 :: (Term.num D).encode) u) vf gs false = _
  apply decode_of_cert
  rw [cert_quotWord hE hEp hφp hφ, hexField_xfield (drop_quot_ins _ _ _ _ _), Option.bind_some]
  simp only [List.drop_succ_cons, List.drop_zero, readTermAll_encode (Term.noParam_num D),
    Option.bind_some, List.headD_cons, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Term.numer_num, show D ≠ 0 by omega, body52tail, cert_quot_child hu, Nat.add_sub_cancel_left,
    show ¬ (k / D < u.length) by omega, false_or]
  rw [length_quotWord]

/-- **Bounded quotation with a literal bound** `n`. -/
theorem decode_quotWord_lit {φ : Formula} {k n : ℕ} {u : Bytes} (hvf : vf.noParam = true)
    (hvs : vf.scope ≤ 2) (hφ : φ.scope ≤ 1) (hφp : φ.noParam = true)
    (hu : decode u vf gs false = some (φ.instantiate (Term.num k))) (hlen : u.length ≤ n) :
    decode (quotWord (boxend vf φ k (Term.num n)) φ k (b!"0" ++ (Term.num n).encode) u) vf gs
        false = some (boxend vf φ k (Term.num n)) := by
  have hE := boxend_scope (φ := φ) (k := k) (lim := Term.num n) hvs (Term.scope_num n)
  have hEp := boxend_noParam (φ := φ) (k := k) (lim := Term.num n) hvf (Term.noParam_num n)
  change decode (quotWord _ φ k (48 :: (Term.num n).encode) u) vf gs false = _
  apply decode_of_cert
  rw [cert_quotWord hE hEp hφp hφ, hexField_xfield (drop_quot_ins _ _ _ _ _), Option.bind_some]
  simp only [List.drop_succ_cons, List.drop_zero, readTermAll_encode (Term.noParam_num n),
    Option.bind_some, List.headD_cons, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
    Term.numer_num, show (48 : UInt8) ≠ 49 by decide, body52tail, cert_quot_child hu,
    Nat.add_sub_cancel_left, show ¬ (n < u.length) by omega, false_or]
  rw [length_quotWord]

/-- The exact quotation node with end `E` of a child `u`. -/
def exactWord (E : Formula) (u : Bytes) : Bytes := b!"5" ++ xfield E.encode ++ u

/-- **Exact quotation**: an accepted closed `u` of end `F` gives `V(⌜u⌝, ⌜F⌝)`. -/
theorem decode_exactWord {u : Bytes} {F : Formula} (hvf : vf.noParam = true)
    (hvs : vf.scope ≤ 2) (hu : decode u vf gs false = some F) :
    decode (exactWord (vf.many [Term.num (wordnum u), Term.num (wordnum F.encode)]) u) vf gs
        false = some (vf.many [Term.num (wordnum u), Term.num (wordnum F.encode)]) := by
  set E := vf.many [Term.num (wordnum u), Term.num (wordnum F.encode)] with hEdef
  have hE : E.scope = 0 :=
    Nat.le_zero.1 (Formula.scope_many_le (by simpa using hvs) (by simp))
  have hEp : E.noParam = true := Formula.noParam_many hvf (by simp)
  have hW : exactWord E u = 53 :: (xfield E.encode ++ u) := by simp [exactWord]
  have hl : (exactWord E u).length = 1 + (2 * E.encode.length + 1) + u.length := by
    simp [exactWord]; omega
  have h0 : (exactWord E u).drop (1 + (2 * E.encode.length + 1)) = u ++ [] :=
    drop_of_eq_append (pre := 53 :: xfield E.encode) (by simp [exactWord]) (by simp; omega)
  have h1 := cert_at (fuel := (exactWord E u).length) hu h0 (by omega)
  have hs : slice (exactWord E u) (1 + (2 * E.encode.length + 1))
      (1 + (2 * E.encode.length + 1) + u.length) = u := by
    simp only [slice, Nat.add_sub_cancel_left, h0, List.append_nil, List.take_length]
  apply decode_of_cert
  rw [cert_node hW (by decide) hE hEp]
  simp only [certBody, show (53 : UInt8) ≠ 48 by decide, show (53 : UInt8) ≠ 49 by decide,
    ↓reduceIte, body53, h1, Option.bind_some, hs, ← hEdef]
  rw [hl]

end Nodes

end CDEBot.Lob
