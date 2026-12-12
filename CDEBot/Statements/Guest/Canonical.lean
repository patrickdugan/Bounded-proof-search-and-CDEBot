import CDEBot.Statements.Guest.Tree
import CDEBot.Statements.Menu

/-!
# The canonical printer and parser of opponent trees (Appendix D, M3)

Fix the identifier `p` and the menu `A`. With `4j` leading spaces, the leaf, guard and else lines
`r_j(a)`, `g_j(d, b)`, `e_j` have bodies `return a`,
`if proof_search(δ(d), opp_source, "opp(p.source) == b"):` and `else:` (`tree_source` in
Appendix G). The print of a tree `T` is the header `def p(opp_source):` followed by `E_1(T)`, each
line with its final newline.

The parser classifies a line as in the canonical mode of `normrows` in `definitions.py`: the
indentation must be exactly `4j` spaces, a leaf label and a guard label must belong to the menu, and
a guard budget must be a canonical decimal (`canonask`). The full parser `parseText` (`P_A`) checks
UTF-8, splits at line feeds, validates the header and requires an empty final suffix.

## Main results

* `parse_body`: parse after print (18), `P_j(E_j(T) v) = (T, v)`, for every suffix `v`.
* `eq_body_of_parse`: its converse, `P_j(u) = (T, v)` gives `u = E_j(T) v`.
* `parseText_print`, `eq_print_of_parseText`: the same for complete prints, so the canonical
  language and its decoder are mutual inverses on complete prints.
* `print_injective`: distinct trees have distinct prints.
-/

namespace CDEBot.Guest.Canonical

open Bytes

/-! ## Lines -/

/-- `4j` spaces. -/
def indent (j : ℕ) : Bytes := List.replicate (4 * j) 32

/-- The text before the budget in a guard line. -/
def askPrefix : Bytes := b!"if proof_search("

/-- The text between the budget and the guard label. -/
def askMid (p : Bytes) : Bytes := b!", opp_source, \"opp(" ++ (p ++ b!".source) == ")

/-- The text after the guard label. -/
def askSuffix : Bytes := b!"\"):"

/-- The body of the guard line `g_j(d, b)`. -/
def askBody (p : Bytes) (d : ℕ) (b : Bytes) : Bytes :=
  askPrefix ++ (decimal d ++ (askMid p ++ (b ++ askSuffix)))

/-- The query `opp(p.source) == b` of a guard (`other` in `definitions.py`). -/
def oppQuery (p b : Bytes) : Bytes := b!"opp(" ++ (p ++ (b!".source) == " ++ b))

/-- The body of a classified line, without its indentation. -/
def renderBody (p : Bytes) : Op Bytes Bytes → Bytes
  | .leaf _ a => b!"return " ++ a
  | .guard _ d b => askBody p d b
  | .els _ => b!"else:"

/-- The lines `r_j(a)`, `g_j(d, b)` and `e_j` (without their final newline). -/
def render (p : Bytes) (o : Op Bytes Bytes) : Bytes := indent o.level ++ renderBody p o

/-- The body printer `E_j`. -/
def body (p : Bytes) (j : ℕ) (T : Tree Bytes Bytes) : List Bytes := (ops j T).map (render p)

/-- The header line `def p(opp_source):`. -/
def header (p : Bytes) : Bytes := b!"def " ++ (p ++ b!"(opp_source):")

/-- The print of `T` with identifier `p`: the header and `E_1(T)`, each line with its newline. -/
def print (p : Bytes) (T : Tree Bytes Bytes) : Bytes := unlines (header p :: body p 1 T)

/-! ## The line classifier -/

/-- Space and tab (`white` in `definitions.py`). -/
def isBlank (c : UInt8) : Bool := c == 32 || c == 9

/-- Read a canonical guard body: its budget and its label (`canonask` in `definitions.py`). -/
def canonask (w p : Bytes) : Option (ℕ × Bytes) :=
  match stripPrefix askPrefix w with
  | none => none
  | some r =>
    match readCanonical (r.takeWhile (· != 44)) with
    | none => none
    | some d =>
      match stripPrefix (askMid p) (r.drop (r.takeWhile (· != 44)).length) with
      | none => none
      | some r' =>
        match stripSuffix askSuffix r' with
        | none => none
        | some a => if ident a then some (d, a) else none

/-- Classify the body of a line at level `j`. -/
def classifyBody (p : Bytes) (m : List Bytes) (j : ℕ) (s : Bytes) : Option (Op Bytes Bytes) :=
  if (stripPrefix b!"return " s).isSome ∧ s.drop 7 ∈ m then some (.leaf j (s.drop 7))
  else if s = b!"else:" then some (.els j)
  else
    match canonask s p with
    | some (d, a) => if a ∈ m then some (.guard j d a) else none
    | none => none

/-- Classify a body line: exactly `4j` leading spaces, then a leaf, `else:` or a canonical guard. -/
def classify (p : Bytes) (m : List Bytes) (line : Bytes) : Option (Op Bytes Bytes) :=
  if line.take (line.takeWhile isBlank).length = indent ((line.takeWhile isBlank).length / 4) then
    classifyBody p m ((line.takeWhile isBlank).length / 4)
      (line.drop (line.takeWhile isBlank).length)
  else none

/-- `P_j` for the canonical lines. -/
def parseBody (p : Bytes) (m : List Bytes) (j : ℕ) (v : List Bytes) :
    Option (Tree Bytes Bytes × List Bytes) :=
  parse (classify p m) j v

/-- The identifier of a header line (`headname` in `definitions.py`). -/
def headname (line : Bytes) : Option Bytes :=
  match stripPrefix b!"def " line with
  | none => none
  | some r =>
    if r.drop (identPrefix r).length = b!"(opp_source):" then some (identPrefix r) else none

/-- The full-consumption parser `P_A`: the identifier and the tree of a complete canonical print
(`parsetree(w, m, 0)` in `definitions.py`, which returns the compiled tree `C_0(T)`). -/
def parseText (m : List Bytes) (t : Bytes) : Option (Bytes × Tree Bytes Bytes) :=
  if validtext t = true ∧ 3 ≤ (splitOn newline t).length ∧ (splitOn newline t).getLast? = some []
  then
    match (splitOn newline t).dropLast with
    | [] => none
    | h :: v =>
      match headname h with
      | none => none
      | some p =>
        if validid p m = true then
          match parseBody p m 1 v with
          | some (T, []) => some (p, T)
          | _ => none
        else none
  else none

/-! ## Printed lines are classified correctly -/

theorem length_indent (j : ℕ) : (indent j).length = 4 * j := by simp [indent]

theorem takeWhile_indent_append {j : ℕ} {s : Bytes} (hs : ∀ c ∈ s.head?, isBlank c = false) :
    (indent j ++ s).takeWhile isBlank = indent j := by
  rw [List.takeWhile_append_of_pos (fun c hc => by simp [indent] at hc; simp [hc.2, isBlank])]
  cases s with
  | nil => simp
  | cons c s => simp [hs c (by simp)]

theorem classify_indent_append (p : Bytes) (m : List Bytes) (j : ℕ) {s : Bytes}
    (hs : ∀ c ∈ s.head?, isBlank c = false) :
    classify p m (indent j ++ s) = classifyBody p m j s := by
  have h4 : 4 * j / 4 = j := by omega
  simp only [classify, takeWhile_indent_append hs, length_indent, h4]
  rw [show 4 * j = (indent j).length from (length_indent j).symm, List.take_left, List.drop_left]
  simp

theorem canonask_askBody {p b : Bytes} (d : ℕ) (hb : ident b = true) :
    canonask (askBody p d b) p = some (d, b) := by
  have hmid : askMid p = (44 : UInt8) :: (b!" opp_source, \"opp(" ++ (p ++ b!".source) == ")) := rfl
  have htw : (decimal d ++ (askMid p ++ (b ++ askSuffix))).takeWhile (· != 44) = decimal d := by
    rw [hmid, List.cons_append]
    exact takeWhile_decimal_append _ (fun x hx => by
      simp only [bne_iff_ne, ne_eq]
      rintro rfl
      exact absurd hx (by decide)) (by decide)
  simp only [canonask, askBody, stripPrefix_append, htw, readCanonical_decimal, List.drop_left,
    stripSuffix_append, hb, ↓reduceIte]

theorem classifyBody_render {p : Bytes} {m : List Bytes} (o : Op Bytes Bytes)
    (hleaf : ∀ j a, o = .leaf j a → a ∈ m)
    (hguard : ∀ j d b, o = .guard j d b → b ∈ m ∧ ident b = true) :
    classifyBody p m o.level (renderBody p o) = some o := by
  cases o with
  | leaf j a =>
    have ha := hleaf j a rfl
    have hd : (b!"return " ++ a).drop 7 = a := List.drop_left' rfl
    have hs : (stripPrefix b!"return " (b!"return " ++ a)).isSome = true := by
      simp only [stripPrefix_append, Option.isSome_some]
    simp only [classifyBody, renderBody, Op.level, hd, ha, hs, and_self, ↓reduceIte]
  | guard j d b =>
    obtain ⟨hbm, hbi⟩ := hguard j d b rfl
    have h1 : stripPrefix b!"return " (askBody p d b) = none := by
      simp [askBody, askPrefix, stripPrefix]
    have h2 : askBody p d b ≠ b!"else:" := by simp [askBody, askPrefix]
    simp [classifyBody, renderBody, Op.level, h1, h2, canonask_askBody d hbi, hbm]
  | els j =>
    simp [classifyBody, renderBody, Op.level, stripPrefix]

theorem head_renderBody (p : Bytes) (o : Op Bytes Bytes) :
    ∀ c ∈ (renderBody p o).head?, isBlank c = false := by
  cases o <;> simp [renderBody, askBody, askPrefix, isBlank]

theorem classify_render {p : Bytes} {m : List Bytes} (o : Op Bytes Bytes)
    (hleaf : ∀ j a, o = .leaf j a → a ∈ m)
    (hguard : ∀ j d b, o = .guard j d b → b ∈ m ∧ ident b = true) :
    classify p m (render p o) = some o := by
  rw [render, classify_indent_append p m _ (head_renderBody p o)]
  exact classifyBody_render o hleaf hguard

/-! ## Classified lines are printed lines -/

theorem eq_of_canonask {w p b : Bytes} {d : ℕ} (h : canonask w p = some (d, b)) :
    w = askBody p d b := by
  unfold canonask at h
  split at h
  · simp at h
  · rename_i r hr
    split at h
    · simp at h
    · rename_i d' hd
      split at h
      · simp at h
      · rename_i r' hr'
        split at h
        · simp at h
        · rename_i a ha
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := eq_of_stripPrefix hr
            have e2 := decimal_of_readCanonical hd
            have e3 := eq_of_stripPrefix hr'
            have e4 := eq_of_stripSuffix ha
            have split := (List.take_append_drop (r.takeWhile (· != 44)).length r).symm
            rw [take_length_takeWhile] at split
            rw [e1, split, e3, e4, ← e2, askBody]
          · simp at h

theorem eq_of_classifyBody {p : Bytes} {m : List Bytes} {j : ℕ} {s : Bytes} {o : Op Bytes Bytes}
    (h : classifyBody p m j s = some o) : o.level = j ∧ s = renderBody p o := by
  unfold classifyBody at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hc.1
    refine ⟨rfl, ?_⟩
    rw [eq_of_stripPrefix hr]
    simp [renderBody]
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp_all [Op.level, renderBody]
    · split at h
      · rename_i d a ha
        split at h
        · simp only [Option.some.injEq] at h; subst h
          exact ⟨rfl, eq_of_canonask ha⟩
        · simp at h
      · simp at h

theorem eq_render_of_classify {p : Bytes} {m : List Bytes} {l : Bytes} {o : Op Bytes Bytes}
    (h : classify p m l = some o) : l = render p o := by
  unfold classify at h
  split at h
  · rename_i hind
    obtain ⟨hj, hs⟩ := eq_of_classifyBody h
    rw [render, hj, ← hs, ← hind, List.take_append_drop]
  · simp at h

/-! ## Parse after print (18) -/

/-- Every label of `T` is in the menu, and every guard label is an identifier. -/
def LabelsIn (m : List Bytes) (T : Tree Bytes Bytes) : Prop :=
  (∀ a ∈ T.leaves, a ∈ m) ∧ (∀ b ∈ T.guards, b ∈ m ∧ ident b = true)

theorem classify_ops {p : Bytes} {m : List Bytes} {T : Tree Bytes Bytes} (hT : LabelsIn m T)
    {j : ℕ} : ∀ o ∈ ops j T, classify p m (render p o) = some o := by
  intro o ho
  obtain ⟨h1, h2⟩ := mem_ops ho
  exact classify_render o (fun j a e => hT.1 a (h1 j a e)) (fun j d b e => hT.2 b (h2 j d b e))

/-- **Parse after print (18).** `P_j(E_j(T) v) = (T, v)` for every suffix `v`. -/
theorem parse_body {p : Bytes} {m : List Bytes} {T : Tree Bytes Bytes} (hT : LabelsIn m T)
    (j : ℕ) (v : List Bytes) : parseBody p m j (body p j T ++ v) = some (T, v) :=
  parse_ops _ _ T j v (classify_ops hT)

/-- **The converse of (18).** `P_j(u) = (T, v)` gives `u = E_j(T) v`. -/
theorem eq_body_of_parse {p : Bytes} {m : List Bytes} {j : ℕ} {u v : List Bytes}
    {T : Tree Bytes Bytes} (h : parseBody p m j u = some (T, v)) : u = body p j T ++ v :=
  eq_of_parseWith _ (render p) (fun _ _ => eq_render_of_classify) _ _ _ _ _ h

/-! ## Complete prints -/

/-- Printable ASCII. -/
def Printable (w : Bytes) : Prop := ∀ c ∈ w, 32 ≤ c.toNat ∧ c.toNat ≤ 126

instance : DecidablePred Printable := fun w =>
  inferInstanceAs (Decidable (∀ c ∈ w, 32 ≤ c.toNat ∧ c.toNat ≤ 126))

theorem Printable.append {v w : Bytes} (hv : Printable v) (hw : Printable w) :
    Printable (v ++ w) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact hv c h
  · exact hw c h

theorem printable_ident {w : Bytes} (h : ident w = true) : Printable w := fun c hc => by
  have := toNat_of_isIdentChar (isIdentChar_of_mem_ident h hc); omega

theorem printable_decimal (n : ℕ) : Printable (decimal n) := fun c hc => by
  have := isDigit_of_mem_decimal hc
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

theorem printable_indent (j : ℕ) : Printable (indent j) := fun c hc => by
  simp [indent] at hc; simp [hc.2]

theorem printable_render {p : Bytes} (hp : ident p = true) {o : Op Bytes Bytes}
    (hl : ∀ j a, o = .leaf j a → ident a = true) (hg : ∀ j d b, o = .guard j d b → ident b = true) :
    Printable (render p o) := by
  refine (printable_indent _).append ?_
  have hpp := printable_ident hp
  cases o with
  | leaf j a => exact Printable.append (by decide) (printable_ident (hl j a rfl))
  | guard j d b =>
    refine Printable.append (by decide) ((printable_decimal d).append ?_)
    refine Printable.append ?_ ((printable_ident (hg j d b rfl)).append (by decide))
    exact Printable.append (by decide) (hpp.append (by decide))
  | els j => simp only [renderBody]; decide

theorem printable_header {p : Bytes} (hp : ident p = true) : Printable (header p) :=
  Printable.append (by decide) ((printable_ident hp).append (by decide))

theorem newline_not_mem {w : Bytes} (h : Printable w) : newline ∉ w := fun hn => by
  have := h _ hn; simp [newline] at this

theorem validtext_unlines {ls : List Bytes} (h : ∀ l ∈ ls, Printable l) :
    validtext (unlines ls) = true := by
  apply validtext_of_ascii
  intro c hc
  induction ls with
  | nil => simp at hc
  | cons l ls ih =>
    simp only [unlines_cons, List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · have := h l (by simp) c hc; omega
    · simp [newline]
    · exact ih (fun l hl => h l (by simp [hl])) hc

theorem headname_header {p : Bytes} (hp : ident p = true) : headname (header p) = some p := by
  have hid : identPrefix (p ++ b!"(opp_source):") = p :=
    identPrefix_append hp (by simp [isIdentChar, isAlpha, isDigit])
  simp only [headname, header, stripPrefix_append, hid, List.drop_left, ↓reduceIte]

theorem eq_header_of_headname {h p : Bytes} (hh : headname h = some p) : h = header p := by
  unfold headname at hh
  split at hh
  · simp at hh
  · rename_i r hr
    split at hh
    · rename_i hrest
      simp only [Option.some.injEq] at hh
      subst hh
      rw [eq_of_stripPrefix hr, header]
      congr 1
      have hpre : identPrefix r <+: r := by
        cases r with
        | nil => simp [identPrefix]
        | cons c r =>
          simp only [identPrefix]
          split
          · exact List.cons_prefix_cons.2 ⟨rfl, List.takeWhile_prefix _⟩
          · exact List.nil_prefix
      have hpre' : r.take (identPrefix r).length = identPrefix r :=
        (List.prefix_iff_eq_take.1 hpre).symm
      calc r = r.take (identPrefix r).length ++ r.drop (identPrefix r).length :=
            (List.take_append_drop _ r).symm
        _ = identPrefix r ++ b!"(opp_source):" := by rw [hpre', hrest]
    · simp at hh

/-- Hypotheses for a complete print: a valid identifier, menu labels that are identifiers, and the
labels of `T` in the menu. -/
structure Printed (p : Bytes) (m : List Bytes) (T : Tree Bytes Bytes) : Prop where
  validid : validid p m = true
  ident_menu : ∀ a ∈ m, ident a = true
  labels : LabelsIn m T

theorem Printed.ident {p : Bytes} {m : List Bytes} {T : Tree Bytes Bytes} (h : Printed p m T) :
    ident p = true := by
  have := h.validid; simp only [Bytes.validid, Bool.and_eq_true] at this; exact this.1.1

theorem Printed.printable_lines {p : Bytes} {m : List Bytes} {T : Tree Bytes Bytes}
    (h : Printed p m T) : ∀ l ∈ header p :: body p 1 T, Printable l := by
  intro l hl
  simp only [List.mem_cons, body, List.mem_map] at hl
  rcases hl with rfl | ⟨o, ho, rfl⟩
  · exact printable_header h.ident
  · obtain ⟨h1, h2⟩ := mem_ops ho
    exact printable_render h.ident (fun j a e => h.ident_menu a (h.labels.1 a (h1 j a e)))
      (fun j d b e => (h.labels.2 b (h2 j d b e)).2)

/-- **Parse after print, on complete prints.** -/
theorem parseText_print {p : Bytes} {m : List Bytes} {T : Tree Bytes Bytes} (h : Printed p m T) :
    parseText m (print p T) = some (p, T) := by
  have hlines := h.printable_lines
  have hsplit : splitOn newline (print p T) = (header p :: body p 1 T) ++ [[]] :=
    splitOn_unlines fun l hl => newline_not_mem (hlines l hl)
  have hvalid : validtext (print p T) = true := validtext_unlines hlines
  have hlen : 3 ≤ (header p :: body p 1 T ++ [[]]).length := by
    have : body p 1 T ≠ [] := by simp [body, ops_ne_nil]
    cases hb : body p 1 T with
    | nil => exact absurd hb this
    | cons _ _ => simp
  have hbody := parse_body (p := p) h.labels 1 []
  rw [List.append_nil] at hbody
  simp only [parseText, hvalid, hsplit, hlen, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, List.dropLast_concat, headname_header h.ident, h.validid, hbody, true_and,
    ↓reduceIte]

/-- **The converse, on complete prints.** A text that the full parser accepts is the print of
its identifier and tree. -/
theorem eq_print_of_parseText {m : List Bytes} {t p : Bytes} {T : Tree Bytes Bytes}
    (h : parseText m t = some (p, T)) : t = print p T := by
  unfold parseText at h
  split at h
  · rename_i hc
    obtain ⟨_, _, hlast⟩ := hc
    split at h
    · simp at h
    · rename_i hd v hrows
      split at h
      · simp at h
      · rename_i p' hp'
        split at h
        · split at h
          · rename_i T' hT'
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hsplit : splitOn newline t = (hd :: v) ++ [[]] := by
              rw [← hrows]
              exact (List.dropLast_append_getLast? _ hlast).symm
            rw [eq_unlines_of_splitOn hsplit, eq_header_of_headname hp',
              eq_body_of_parse hT', List.append_nil, print]
          · simp at h
        · simp at h
  · simp at h

/-- Distinct trees with valid labels have distinct prints. -/
theorem print_injective {p : Bytes} {m : List Bytes} {T T' : Tree Bytes Bytes}
    (h : Printed p m T) (h' : Printed p m T') (he : print p T = print p T') : T = T' := by
  have := parseText_print h
  rw [he, parseText_print h'] at this
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at this
  exact this.symm

end CDEBot.Guest.Canonical
