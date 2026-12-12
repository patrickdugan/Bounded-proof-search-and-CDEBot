import CDEBot.Statements.Guest.Comb
import CDEBot.Statements.Guest.Literal

/-!
# The ladder print and the recognizers `lad`, `head`, `β` and `good` (Section 9.1, M3)

The priority program `L_k` is printed by `ladder` (`ladder_source` in Appendix G, `ladder` in
`definitions.py`). Section 9.1 defines three readers on finite syntax:

* `lad(s)` decodes the candidate menu and budget of a ladder and checks them by exact reprinting
  (`ladread`);
* `head(s)` returns the numeric budget of a well-formed first tree guard after its header;
* `β(s)` takes the budget from `lad(s)` on success, then from `head(s)`, and is otherwise zero.

The recognizer (10), `g_i(k, t) = good(⌜A⌝, i, k, t)`, returns `1` exactly when `P_A(t) = (p, T)`
with `T = node(k, a_i, leaf(a_i), V)`, `B(T) = {k}` and `L(V) ⊆ A_{>i}`; a failed decode, an invalid
menu or an out-of-range index gives zero.

## Main results

* `ladread_ladder`, `beta_ladder`: the ladder decodes to its own budget and menu.
* `head_print`, `beta_print`: a printed tree with a root guard has `β` equal to the root budget.
* `good_iff`: the recognizer accepts exactly the prints of the trees of (10).
* `good_combText`: every comb of Section 8 is recognized at its root index and budget.
-/

namespace CDEBot.Guest

open Bytes Canonical

/-! ## The ladder print -/

/-- The quoted labels of the menu tuple, separated by `, `. -/
def quotedItems : List Bytes → Bytes
  | [] => []
  | [a] => b!"'" ++ (a ++ b!"'")
  | a :: b :: r => b!"'" ++ (a ++ (b!"', " ++ quotedItems (b :: r)))

/-- The menu line of the ladder. A one-element menu is printed as the Python tuple `('a',)`. -/
def menuRow (m : List Bytes) : Bytes :=
  b!"    menu = (" ++ (quotedItems m ++ ((if m.length = 1 then b!"," else []) ++ b!")"))

/-- The search line of the ladder at budget `k`. -/
def searchRow (k : ℕ) : Bytes :=
  b!"            if search(" ++ (decimal k ++ b!", opp_source, joint('L_k', a)):")

/-- The lines of the ladder print at budget `k` and menu `m`. -/
def ladderLines (k : ℕ) (m : List Bytes) : List Bytes :=
  [b!"def L_k(opp_source):",
   menuRow m,
   b!"    possible = ret(opp_source, menu)",
   b!"    for a in menu[:-1]:",
   b!"        if a in possible:",
   searchRow k,
   b!"                return a",
   b!"    return menu[-1]"]

/-- The print `s_k` of the priority program `L_k`. -/
def ladder (k : ℕ) (m : List Bytes) : Bytes := unlines (ladderLines k m)

/-- Skip the separator `, ` or `,` after a quoted label. -/
def skipSep (w : Bytes) : Bytes :=
  if startsWith w b!", " then w.drop 2 else if startsWith w b!"," then w.drop 1 else w

theorem length_skipSep_le (w : Bytes) : (skipSep w).length ≤ w.length := by
  unfold skipSep
  split
  · simp
  · split <;> simp

/-- Read the quoted labels of a menu tuple, each followed by `, `, `,` or nothing. -/
def readItems : Bytes → Option (List Bytes)
  | [] => some []
  | c :: w =>
    if c = 39 then
      if (w.takeWhile (· != 39)).length = w.length then none
      else
        (readItems (skipSep (w.drop ((w.takeWhile (· != 39)).length + 1)))).map
          (w.takeWhile (· != 39) :: ·)
    else none
termination_by w => w.length
decreasing_by
  have := length_skipSep_le (w.drop ((w.takeWhile (· != 39)).length + 1))
  simp only [List.length_drop, List.length_cons] at this ⊢
  omega

/-- `lad(s)`: the budget and menu of an exact ladder print (`ladread` in `definitions.py`). -/
def ladread (w : Bytes) : Option (ℕ × List Bytes) :=
  match splitOn newline w with
  | [_, row, _, _, _, line, _, _, _] =>
    match stripPrefix b!"    menu = (" row with
    | none => none
    | some r =>
      match stripSuffix b!")" r with
      | none => none
      | some inner =>
        match readItems inner with
        | none => none
        | some m =>
          if Installed.menugood m = true then
            match stripPrefix b!"            if search(" line with
            | none => none
            | some r' =>
              match readDecimal (r'.takeWhile (· != 44)) with
              | none => none
              | some z => if ladder z m = w then some (z, m) else none
          else none
  | _ => none

/-- `head(s)`: the budget of a well-formed first guard after a header. -/
def head (w : Bytes) : Option ℕ :=
  if validtext w = true then
    match splitOn newline w with
    | r0 :: r1 :: _ =>
      match headname r0 with
      | none => none
      | some n =>
        if validid n [] = true then
          match stripPrefix (indent 1) r1 with
          | none => none
          | some s => (canonask s n).map Prod.fst
        else none
    | _ => none
  else none

/-- `β(s)`: the budget of a ladder, else of a first tree guard, else zero (`beta`). -/
def beta (w : Bytes) : ℕ :=
  match ladread w with
  | some (k, _) => k
  | none => (head w).getD 0

/-- `β` on sentinel codes, as `beta` in `definitions.py`. -/
def betaCode (s : ℕ) : ℕ :=
  match decodeWord s with
  | some w => beta w
  | none => 0

/-! ## The recognizer (10) -/

/-- The recognizer (10): `P_A(t) = (p, node(k, a_i, leaf(a_i), V))` with every budget `k` and every
leaf of `V` after position `i`, on a good menu with `1 ≤ i < r`. -/
def good (m : List Bytes) (i k : ℕ) (t : Bytes) : Bool :=
  if h : Installed.menugood m = true ∧ 1 ≤ i ∧ i < m.length then
    match parseText m t with
    | some (_, .node d b (.leaf a) V) =>
      decide (d = k ∧ b = m[i - 1] ∧ a = m[i - 1] ∧ (∀ e ∈ V.budgets, e = k) ∧
        ∀ c ∈ V.leaves, c ∈ m.drop i)
    | _ => false
  else false

/-- The recognizer on codes, as `good(mc, i, k, t)` in `definitions.py`. -/
def goodCode (mc i k t : ℕ) : Bool :=
  match Installed.getmenu mc, decodeWord t with
  | some m, some w => good m i k w
  | _, _ => false

/-! ## Lemmas -/

theorem not_mem_quote_of_ident {a : Bytes} (h : ident a = true) : (39 : UInt8) ∉ a := fun hq => by
  have := toNat_of_isIdentChar (isIdentChar_of_mem_ident h hq); simp at this

theorem takeWhile_ne_quote {a : Bytes} (h : ident a = true) (w : Bytes) :
    (a ++ 39 :: w).takeWhile (· != 39) = a := by
  rw [List.takeWhile_append_of_pos (fun c hc => by
    simp only [bne_iff_ne, ne_eq]; rintro rfl; exact not_mem_quote_of_ident h hc)]
  simp

theorem readItems_quote {a : Bytes} (ha : ident a = true) (rest : Bytes) :
    readItems (39 :: (a ++ 39 :: rest)) = (readItems (skipSep rest)).map (a :: ·) := by
  rw [readItems.eq_2]
  have hlen : ¬ (a.length = (a ++ 39 :: rest).length) := by simp
  have hdrop : (a ++ 39 :: rest).drop (a.length + 1) = rest := by simp
  simp only [↓reduceIte, takeWhile_ne_quote ha, hlen, hdrop]

theorem skipSep_comma_space (x : Bytes) : skipSep (b!", " ++ x) = x := by
  simp [skipSep, startsWith, stripPrefix]

theorem readItems_quotedItems {m : List Bytes} (hm : m ≠ []) (hid : ∀ a ∈ m, ident a = true)
    (tail : Bytes) (ht : tail = [] ∨ tail = b!",") :
    readItems (quotedItems m ++ tail) = some m := by
  induction m with
  | nil => exact absurd rfl hm
  | cons a r ih =>
    have ha := hid a (by simp)
    cases r with
    | nil =>
      have e : quotedItems [a] ++ tail = 39 :: (a ++ 39 :: tail) := by simp [quotedItems]
      rw [e, readItems_quote ha]
      rcases ht with rfl | rfl
      · simp [skipSep, startsWith, stripPrefix, readItems]
      · simp [skipSep, startsWith, stripPrefix, readItems]
    | cons b r =>
      have e : quotedItems (a :: b :: r) ++ tail =
          39 :: (a ++ 39 :: (b!", " ++ (quotedItems (b :: r) ++ tail))) := by
        simp [quotedItems]
      rw [e, readItems_quote ha, skipSep_comma_space,
        ih (by simp) (fun x hx => hid x (by simp [hx]))]
      rfl

theorem printable_quotedItems {m : List Bytes} (hid : ∀ a ∈ m, ident a = true) :
    Printable (quotedItems m) := by
  induction m with
  | nil => intro c hc; simp [quotedItems] at hc
  | cons a r ih =>
    have ha := printable_ident (hid a (by simp))
    have ih' := ih (fun x hx => hid x (by simp [hx]))
    cases r with
    | nil => exact Printable.append (by decide) (ha.append (by decide))
    | cons b r =>
      exact Printable.append (by decide) (ha.append (Printable.append (by decide) ih'))

theorem splitOn_ladder {m : List Bytes} (hid : ∀ a ∈ m, ident a = true) (k : ℕ) :
    splitOn newline (ladder k m) = ladderLines k m ++ [[]] := by
  apply splitOn_unlines
  intro l hl
  apply newline_not_mem
  simp only [ladderLines, List.mem_cons, List.not_mem_nil, or_false] at hl
  have hc : Printable (if m.length = 1 then b!"," else []) := by split <;> decide
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · exact Printable.append (by decide) ((printable_quotedItems hid).append (hc.append (by decide)))
  · decide
  · decide
  · decide
  · exact Printable.append (by decide) ((printable_decimal k).append (by decide))
  · decide
  · decide

/-- **`lad` reads back the ladder print.** -/
theorem ladread_ladder {m : List Bytes} (hm : Installed.menugood m = true) (k : ℕ) :
    ladread (ladder k m) = some (k, m) := by
  have hid := fun a (ha : a ∈ m) => Installed.ident_of_menugood hm ha
  have hne := Installed.ne_nil_of_menugood hm
  set c : Bytes := if m.length = 1 then b!"," else [] with hcdef
  have hc : c = [] ∨ c = b!"," := by rw [hcdef]; split <;> simp
  have hrow : stripPrefix b!"    menu = (" (menuRow m) = some ((quotedItems m ++ c) ++ b!")") := by
    rw [menuRow, stripPrefix_append, hcdef]; simp
  have hsearch : stripPrefix b!"            if search(" (searchRow k) =
      some (decimal k ++ b!", opp_source, joint('L_k', a)):") := by
    rw [searchRow, stripPrefix_append]
  have hdig : (decimal k ++ b!", opp_source, joint('L_k', a)):").takeWhile (· != 44) =
      decimal k := by
    exact takeWhile_decimal_append _ (fun x hx => by
      simp only [bne_iff_ne, ne_eq]; rintro rfl; exact absurd hx (by decide)) (by decide)
  have hsplit := splitOn_ladder hid k
  simp only [ladderLines, List.cons_append, List.nil_append] at hsplit
  rw [ladread, hsplit]
  simp only [hrow, stripSuffix_append, readItems_quotedItems hne hid c hc, hm,
    ↓reduceIte, hsearch, hdig, readDecimal_decimal]

/-- `β(s_k) = k`. -/
theorem beta_ladder {m : List Bytes} (hm : Installed.menugood m = true) (k : ℕ) :
    beta (ladder k m) = k := by
  simp [beta, ladread_ladder hm]

theorem ladread_eq_none {w r0 row : Bytes} {rest : List Bytes}
    (hs : splitOn newline w = r0 :: row :: rest)
    (hrow : stripPrefix b!"    menu = (" row = none) : ladread w = none := by
  unfold ladread
  rw [hs]
  split
  · rename_i row' _ _ _ _ _ _ _ heq
    simp only [List.cons.injEq] at heq
    obtain ⟨_, rfl, _⟩ := heq
    simp [hrow]
  · rfl

theorem validid_nil {p : Bytes} {m : List Bytes} (h : validid p m = true) :
    validid p [] = true := by
  simp only [validid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  exact ⟨h.1, by simp⟩

/-- `head` reads the root budget of a printed tree. -/
theorem head_print {p : Bytes} {m : List Bytes} {d : ℕ} {b : Bytes} {U V : Tree Bytes Bytes}
    (h : Printed p m (.node d b U V)) : head (print p (.node d b U V)) = some d := by
  have hlines := h.printable_lines
  have hsplit : splitOn newline (print p (.node d b U V)) =
      (header p :: body p 1 (.node d b U V)) ++ [[]] :=
    splitOn_unlines fun l hl => newline_not_mem (hlines l hl)
  have hb : ident b = true := (h.labels.2 b (by simp [Tree.guards])).2
  simp only [head, validtext_unlines hlines, print, ↓reduceIte]
  rw [show unlines (header p :: body p 1 (.node d b U V)) = print p (.node d b U V) from rfl,
    hsplit]
  simp only [body, ops, List.map_cons, List.cons_append, headname_header h.ident,
    validid_nil h.validid, ↓reduceIte, render, Op.level, renderBody, stripPrefix_append,
    canonask_askBody d hb, Option.map_some]

/-- `β` of a printed tree with a root guard is the root budget. -/
theorem beta_print {p : Bytes} {m : List Bytes} {d : ℕ} {b : Bytes} {U V : Tree Bytes Bytes}
    (h : Printed p m (.node d b U V)) : beta (print p (.node d b U V)) = d := by
  have hlines := h.printable_lines
  have hsplit : splitOn newline (print p (.node d b U V)) =
      (header p :: body p 1 (.node d b U V)) ++ [[]] :=
    splitOn_unlines fun l hl => newline_not_mem (hlines l hl)
  have hnone : ladread (print p (.node d b U V)) = none := by
    apply ladread_eq_none (r0 := header p) (row := render p (.guard 1 d b))
    · rw [hsplit]; simp only [body, ops, List.map_cons, List.cons_append]; exact rfl
    · simp [render, Op.level, renderBody, indent, askBody, askPrefix, stripPrefix]
  simp [beta, hnone, head_print h]

/-- **The recognizer accepts the prints of (10).** -/
theorem good_print {p : Bytes} {m : List Bytes} {i k : ℕ} (hm : Installed.menugood m = true)
    (hi : 1 ≤ i) (hr : i < m.length) {V : Tree Bytes Bytes}
    (h : Printed p m (.node k (m[i - 1]'(by omega)) (.leaf (m[i - 1]'(by omega))) V))
    (hB : ∀ e ∈ V.budgets, e = k) (hL : ∀ c ∈ V.leaves, c ∈ m.drop i) :
    good m i k (print p (.node k (m[i - 1]'(by omega)) (.leaf (m[i - 1]'(by omega))) V)) =
      true := by
  simp only [good, hm, hi, hr, and_self, ↓reduceDIte, parseText_print h, true_and,
    decide_eq_true_eq]
  exact ⟨hB, hL⟩

/-- **The recognizer accepts only the prints of (10).** -/
theorem eq_of_good {m : List Bytes} {i k : ℕ} {t : Bytes} (hg : good m i k t = true) :
    Installed.menugood m = true ∧ ∃ (hi : 1 ≤ i ∧ i < m.length) (p : Bytes) (V : Tree Bytes Bytes),
      parseText m t = some (p, .node k (m[i - 1]'(by omega)) (.leaf (m[i - 1]'(by omega))) V) ∧
      t = print p (.node k (m[i - 1]'(by omega)) (.leaf (m[i - 1]'(by omega))) V) ∧
      (∀ e ∈ V.budgets, e = k) ∧ ∀ c ∈ V.leaves, c ∈ m.drop i := by
  unfold good at hg
  split at hg
  · rename_i hc
    split at hg
    · rename_i p d b a V hp
      simp only [decide_eq_true_eq] at hg
      obtain ⟨rfl, rfl, rfl, hB, hL⟩ := hg
      exact ⟨hc.1, hc.2, p, V, hp, eq_print_of_parseText hp, hB, hL⟩
    · simp at hg
  · simp at hg

/-- Every comb of Section 8 is recognized at its root index and budget. -/
theorem good_combText {p : Bytes} {m : List Bytes} {i : ℕ} (hm : Installed.menugood m = true)
    (hp : validid p m = true) (hi : 1 ≤ i) (hr : i < m.length) (k : ℕ) (u : List Bool) :
    good m i k (combText p k (m[i - 1]'(by omega))
      (m.getLast (Installed.ne_nil_of_menugood hm)) u) = true := by
  have hid := fun a (ha : a ∈ m) => Installed.ident_of_menugood hm ha
  have hlast : m.getLast (Installed.ne_nil_of_menugood hm) ∈ m.drop i := by
    rw [List.getLast_eq_getElem]
    exact List.mem_iff_getElem.2 ⟨m.length - 1 - i, by simp; omega, by simp; congr 1; omega⟩
  apply good_print hm hi hr (printed_comb hp hid (List.getElem_mem _) (List.getLast_mem _) k u)
  · intro e he
    induction u with
    | nil => simp [combTail, Tree.budgets] at he
    | cons bit u ih =>
      simp only [combTail, Tree.budgets, List.mem_cons, List.nil_append] at he
      rcases he with rfl | he
      · rfl
      · exact ih he
  · intro c hc
    rw [leaves_combTail k _ _ u c hc]
    exact hlast

end CDEBot.Guest
