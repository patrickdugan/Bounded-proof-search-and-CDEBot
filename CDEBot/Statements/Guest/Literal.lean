import CDEBot.Statements.Guest.Canonical

/-!
# The literal-variant scanner and the return-label box (Appendix A, Section 4, M3)

Besides the canonical printer, the interpreter recognizes a literal variant of the guest language
(Appendix A): ASCII identifiers, horizontal whitespace, unsigned decimal budgets and single- or
double-quoted raw query bodies, a literal return or a conditional with both suites (also with an
inline return), indentation with tab stops of eight, skipped comment-only and blank lines, and
`CR LF` line ends. The contents between the string delimiters are kept unchanged, backslashes
included. This is the raw mode of `normrows` in `definitions.py`, ported line for line
(`normrowsRaw`); the tree is then built by the same parser `P_j` as for canonical prints.

A source is viewed as a tree whose guards carry query texts: the canonical parse when it
succeeds, with each guard label `b` shown as its query `opp(p.source) == b`, and otherwise the
literal parse (`treeview`). The return-label box `Ret` of Section 4 collects the leaf labels of
that tree, and admits the whole menu when neither parse succeeds.

## Main results

* `treeview_print`: a canonical print is viewed as its own tree.
* `ret_print`, `mem_ret_root`: on a canonical print `Ret` is the set of leaf labels; for the root
  `node(k, a_i, leaf a_i, V)` of Section 4 it is `{a_i} ∪ L(V)` (the identity (4)).
-/

namespace CDEBot.Guest

open Bytes Canonical

namespace Literal

/-- Drop leading spaces and tabs (`white`). -/
def dropBlanks (w : Bytes) : Bytes := w.dropWhile isBlank

/-- The rest of a line is empty or a comment (`blanks`). -/
def isRest (w : Bytes) : Bool := w.isEmpty || startsWith w b!"#"

/-- Skip blanks, read the token `s`, skip blanks (`token`). -/
def token (s w : Bytes) : Option Bytes := (stripPrefix s (dropBlanks w)).map dropBlanks

/-- A literal return `return a` with `a` in the menu, then only blanks or a comment (`rawleaf`). -/
def rawleaf (m : List Bytes) (w : Bytes) : Option Bytes :=
  match stripPrefix b!"return" w with
  | none => none
  | some r =>
    if (dropBlanks r).length = r.length then none
    else
      if identPrefix (dropBlanks r) ∈ m ∧
          isRest (dropBlanks ((dropBlanks r).drop (identPrefix (dropBlanks r)).length)) = true
      then some (identPrefix (dropBlanks r))
      else none

/-- A quoted body up to the closing `mark`, skipping the byte after each backslash: the body and
the rest after the mark. -/
def quoted (mark : UInt8) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | c :: w =>
    if c = mark then some ([], w)
    else if c = 92 then
      match w with
      | [] => none
      | c' :: w' => (quoted mark w').map fun r => (c :: c' :: r.1, r.2)
    else (quoted mark w).map fun r => (c :: r.1, r.2)

/-- A literal guard `if proof_search(n, opp_source, "h"):` with any horizontal whitespace between
tokens and an unsigned decimal `n`: the budget, the raw query and the rest of the line
(`rawguard`). -/
def rawguard (w : Bytes) : Option (ℕ × Bytes × Bytes) := do
  let r ← stripPrefix b!"if" w
  if (dropBlanks r).length = r.length then none
  let r ← token b!"proof_search" r
  let r ← token b!"(" r
  let n ← readDecimal (r.takeWhile isDigit)
  let r ← token b!"," (r.drop (r.takeWhile isDigit).length)
  let r ← token b!"opp_source" r
  let r ← token b!"," r
  match r with
  | [] => none
  | mark :: rest =>
    if mark = 34 ∨ mark = 39 then
      let (h, after) ← quoted mark rest
      let r ← token b!")" after
      let r ← token b!":" r
      pure (n, h, r)
    else none

/-- Drop each carriage return that precedes a line feed. -/
def stripCR : Bytes → Bytes
  | [] => []
  | c :: w => if c = 13 ∧ w.head? = some 10 then stripCR w else c :: stripCR w

/-- The column of leading whitespace, with tab stops of eight. -/
def column (ws : Bytes) : ℕ :=
  ws.foldl (fun col c => if c = 9 then 8 * (col / 8 + 1) else col + 1) 0

/-- Pop indentation levels down to `col`, which must be one of them. -/
def popTo (col : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | t :: rest => if col < t then popTo col rest else if col = t then some (t :: rest) else none

/-- Push a deeper level or return to an enclosing one; the stack has its top first. -/
def pushLevel (lev : List ℕ) (col : ℕ) : Option (List ℕ) :=
  match lev with
  | [] => none
  | t :: _ => if t < col then some (col :: lev) else popTo col lev

/-- The header `def p(opp_source):`, with any horizontal whitespace between tokens and possibly an
inline return. -/
def rawHeader (m : List Bytes) (s : Bytes) : Option (Bytes × List (Op Bytes Bytes)) := do
  let r ← stripPrefix b!"def" s
  if (dropBlanks r).length = r.length then none
  let p := identPrefix (dropBlanks r)
  let e ← token b!"(" ((dropBlanks r).drop p.length)
  let e ← token b!"opp_source" e
  let e ← token b!")" e
  let e ← token b!":" e
  if validid p m = false then none
  if isRest e then pure (p, [])
  else
    let a ← rawleaf m e
    pure (p, [.leaf 1 a])

/-- A body line at depth `depth`: a return, or a guard or `else:` with possibly an inline return. -/
def rawBody (m : List Bytes) (depth : ℕ) (s : Bytes) : Option (List (Op Bytes Bytes)) :=
  match rawleaf m s with
  | some a => some [.leaf depth a]
  | none =>
    let first : Option (Op Bytes Bytes × Bytes) :=
      match rawguard s with
      | some (n, h, tail) => some (.guard depth n h, tail)
      | none => (stripPrefix b!"else" s).bind (token b!":") |>.map fun t => (.els depth, t)
    match first with
    | none => none
    | some (o, tail) =>
      if isRest tail then some [o]
      else (rawleaf m tail).map fun a => [o, .leaf (depth + 1) a]

/-- The rows loop of the raw mode of `normrows`: the identifier (once the header is read), the
indentation stack, and the classified lines so far. -/
def rawRows (m : List Bytes) :
    Option Bytes → List ℕ → List (Op Bytes Bytes) → List Bytes →
      Option (Bytes × List (Op Bytes Bytes))
  | name, _, ops, [] => name.map fun p => (p, ops)
  | name, lev, ops, line :: rows =>
    if isRest (line.drop (line.takeWhile isBlank).length) then rawRows m name lev ops rows
    else
      match name with
      | none =>
        if (line.takeWhile isBlank).length ≠ 0 then none
        else
          match rawHeader m (line.drop (line.takeWhile isBlank).length) with
          | none => none
          | some (p, extra) => rawRows m (some p) lev (ops ++ extra) rows
      | some p =>
        if column (line.takeWhile isBlank) = 0 then none
        else
          match pushLevel lev (column (line.takeWhile isBlank)) with
          | none => none
          | some lev' =>
            match rawBody m (lev'.length - 1) (line.drop (line.takeWhile isBlank).length) with
            | none => none
            | some new => rawRows m (some p) lev' (ops ++ new) rows

/-- The raw mode of `normrows`: the identifier and the classified lines of a literal program. -/
def normrowsRaw (m : List Bytes) (w : Bytes) : Option (Bytes × List (Op Bytes Bytes)) :=
  if validtext w then rawRows m none [0] [] (splitOn newline (stripCR w)) else none

/-- The literal parser: the identifier and the tree, whose guards carry their raw queries
(`parsetree(w, m, 1)` in `definitions.py`). -/
def parseRaw (m : List Bytes) (w : Bytes) : Option (Bytes × Tree Bytes Bytes) :=
  match normrowsRaw m w with
  | none => none
  | some (p, ops) =>
    match parse (fun o => some o) 1 ops with
    | some (T, []) => some (p, T)
    | _ => none

end Literal

/-- The syntax view of a source: the canonical parse, with each guard label `b` shown as its query
`opp(p.source) == b`, or else the literal parse (`treeview` in `definitions.py`). -/
def treeview (m : List Bytes) (t : Bytes) : Option (Bytes × Tree Bytes Bytes) :=
  match parseText m t with
  | some (p, T) => some (p, T.mapGuards (oppQuery p))
  | none => Literal.parseRaw m t

/-- **The return-label box `Ret`** at the menu `m`: the menu actions that label a leaf of the
syntax view, or the whole menu when the source has no recognized tree (an opaque source). -/
def ret (m : List Bytes) (t : Bytes) : List Bytes :=
  match treeview m t with
  | some (_, T) => m.filter (· ∈ T.leaves)
  | none => m

theorem ret_subset (m : List Bytes) (t : Bytes) : ∀ a ∈ ret m t, a ∈ m := by
  intro a ha
  unfold ret at ha
  split at ha
  · exact List.mem_of_mem_filter ha
  · exact ha

theorem leaves_mapGuards {G G' X : Type} (f : G → G') (T : Tree G X) :
    (T.mapGuards f).leaves = T.leaves := by
  induction T with
  | leaf a => rfl
  | node d b U V ihU ihV => simp [Tree.mapGuards, Tree.leaves, ihU, ihV]

theorem treeview_print {p : Bytes} {m : List Bytes} {T : Tree Bytes Bytes} (h : Printed p m T) :
    treeview m (print p T) = some (p, T.mapGuards (oppQuery p)) := by
  simp [treeview, parseText_print h]

/-- On a canonical print, `Ret` is the set of leaf labels. -/
theorem ret_print {p : Bytes} {m : List Bytes} {T : Tree Bytes Bytes} (h : Printed p m T) :
    ret m (print p T) = m.filter (· ∈ T.leaves) := by
  simp [ret, treeview_print h, leaves_mapGuards]

/-- **The identity (4)**, `Ret(t_k) = {a_i} ∪ supp(T)`, for the print of the root
`node(k, a_i, leaf a_i, V)` with fallback `V`. -/
theorem mem_ret_root {p : Bytes} {m : List Bytes} {k : ℕ} {ai : Bytes} {V : Tree Bytes Bytes}
    (h : Printed p m (.node k ai (.leaf ai) V)) (a : Bytes) :
    a ∈ ret m (print p (.node k ai (.leaf ai) V)) ↔ a ∈ m ∧ (a = ai ∨ a ∈ V.leaves) := by
  rw [ret_print h]
  simp [Tree.leaves]

end CDEBot.Guest
