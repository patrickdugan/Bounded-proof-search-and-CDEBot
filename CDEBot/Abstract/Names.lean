import CDEBot.Statements
import CDEBot.Meta.Headline

/-!
# Names of templates

The source name `Q` of Definition 1.1 and of the naming construction in Appendix A is a literal
retraction. As in Lemma 2.1, the names of the ladder prints `s_k` and of the printed opponents
`opponent p ai T k` are one template term each, specialized at the numeral of `k`. This file proves
these facts outside arithmetic; `Arith/LiteralRetraction.lean` proves the retraction in PA.

The budget `k` occurs in these prints only as the decimal `δ(k)` between a `(` and a `,`, so `δ(k)`
is a maximal digit run (`runs_append`) and contributes the chunk `dec(k‾)` to the fold. A print is
written as a list of `Block`s: literal text, or a hole `u δ(k) v` whose surrounding bytes are not
digits; `tmpl` folds the blocks with `dec(#0)` at each hole (`tmpl_spec`).
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Term CDEBot.Guest
  CDEBot.Guest.Canonical CDEBot.Claims

/-! ## Runs at a change of digit class -/

theorem pred_of_mem_takeWhile {α : Type} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact ha
      · exact pred_of_mem_takeWhile h
    · simp [ha] at h

theorem takeWhile_of_forall {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by
    simp [h a (by simp), takeWhile_of_forall (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem runs_nil : runs [] = [] := by
  rw [runs]

theorem runs_eq {s : Bytes} {e : UInt8} (hs : s.head? = some e) :
    runs s = s.takeWhile (fun x => isDigit x == isDigit e) ::
      runs (s.drop (s.takeWhile (fun x => isDigit x == isDigit e)).length) := by
  cases s with
  | nil => cases hs
  | cons c w =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    rw [runs]

theorem runs_append_aux : ∀ (n : ℕ) (u : Bytes), u.length ≤ n → ∀ {v : Bytes} {c d : UInt8},
    (∃ u', u = u' ++ [c]) → (∃ v', v = d :: v') → isDigit c ≠ isDigit d →
      runs (u ++ v) = runs u ++ runs v := by
  intro n
  induction n with
  | zero =>
    intro u hn v c d hu _ _
    obtain ⟨u', rfl⟩ := hu
    simp at hn
  | succ n ih =>
    intro u hn v c d hu hv hcd
    obtain ⟨u', hu'⟩ := hu
    obtain ⟨v', rfl⟩ := hv
    obtain ⟨e, w, rfl⟩ : ∃ e w, u = e :: w := by
      cases u with
      | nil => cases u' <;> simp at hu'
      | cons e w => exact ⟨e, w, rfl⟩
    have hcu : c ∈ e :: w := by rw [hu']; simp
    rw [runs_eq (s := (e :: w) ++ d :: v') (e := e) rfl, runs_eq (s := e :: w) (e := e) rfl]
    by_cases hall : ((e :: w).takeWhile fun x => isDigit x == isDigit e).length =
        (e :: w).length
    · have hself := (List.takeWhile_prefix (fun x => isDigit x == isDigit e)).eq_of_length hall
      have hc : (isDigit c == isDigit e) = true :=
        pred_of_mem_takeWhile (p := fun x => isDigit x == isDigit e) (l := e :: w)
          (by rw [hself]; exact hcu)
      have hd : (isDigit d == isDigit e) = false := by
        rw [beq_iff_eq] at hc
        rw [← hc]
        simpa using fun h => hcd h.symm
      rw [List.takeWhile_append, ite_eq_left_of_eq_true _ _ (eq_true hall), hself]
      simp [hd, runs_nil]
    · have hle := (List.takeWhile_prefix (fun x => isDigit x == isDigit e) (l := e :: w)).length_le
      have hlt := lt_of_le_of_ne hle hall
      have hpos : 0 < ((e :: w).takeWhile fun x => isDigit x == isDigit e).length := by simp
      rw [List.takeWhile_append, ite_eq_right_of_eq_false _ _ (eq_false hall),
        List.drop_append_of_le_length hlt.le]
      have hlen' : (e :: w).length = u'.length + 1 := by rw [hu']; simp
      have hdrop' : ∀ r ≤ u'.length, ∃ u'', (e :: w).drop r = u'' ++ [c] := fun r hr =>
        ⟨u'.drop r, by rw [hu', List.drop_append_of_le_length hr]⟩
      have hdrop := hdrop' ((e :: w).takeWhile fun x => isDigit x == isDigit e).length
        (by omega)
      rw [ih _ (by simp only [List.length_drop]; omega) hdrop ⟨v', rfl⟩ hcd, List.cons_append]

/-- **Runs split where the digit class changes.** -/
theorem runs_append {u v : Bytes} {c d : UInt8} (hu : ∃ u', u = u' ++ [c])
    (hv : ∃ v', v = d :: v') (hcd : isDigit c ≠ isDigit d) :
    runs (u ++ v) = runs u ++ runs v :=
  runs_append_aux u.length u le_rfl hu hv hcd

theorem runs_decimal (k : ℕ) : runs (decimal k) = [decimal k] := by
  obtain ⟨e, w, hw⟩ : ∃ e w, decimal k = e :: w := by
    cases h : decimal k with
    | nil => exact absurd h (decimal_ne_nil k)
    | cons e w => exact ⟨e, w, rfl⟩
  have he : isDigit e = true := isDigit_of_mem_decimal (by rw [hw]; simp)
  have hall : (decimal k).takeWhile (fun x => isDigit x == isDigit e) = decimal k :=
    takeWhile_of_forall fun x hx => by simp [isDigit_of_mem_decimal hx, he]
  rw [runs_eq (s := decimal k) (e := e) (by rw [hw]; rfl), hall, List.drop_length, runs_nil]

theorem decimal_last (k : ℕ) : ∃ u' c, decimal k = u' ++ [c] ∧ isDigit c = true :=
  ⟨(decimal k).dropLast, (decimal k).getLast (decimal_ne_nil k),
    (List.dropLast_append_getLast _).symm, isDigit_of_mem_decimal (List.getLast_mem _)⟩

theorem decimal_head (k : ℕ) : ∃ d w, decimal k = d :: w ∧ isDigit d = true := by
  cases h : decimal k with
  | nil => exact absurd h (decimal_ne_nil k)
  | cons d w => exact ⟨d, w, rfl, isDigit_of_mem_decimal (by rw [h]; simp)⟩

theorem chunk_decimal (k : ℕ) : chunk (decimal k) = dec (num k) := by
  simp [chunk, readCanonical_eq_some_iff.2 rfl]

/-! ## Substitution in names -/

/-- The naming fold from the accumulator `t`. -/
def nameFrom (t : Term) (cs : List Bytes) : Term := cs.foldl (fun t c => cat t (chunk c)) t

theorem nameFrom_append (t : Term) (cs cs' : List Bytes) :
    nameFrom t (cs ++ cs') = nameFrom (nameFrom t cs) cs' := List.foldl_append ..

theorem bind_num (σ π : ℕ → Term) (n : ℕ) : (num n).bind σ π = num n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [num]
    by_cases h0 : n = 0
    · simp [h0, Term.bind]
    · have := ih (n / 2) (by omega)
      by_cases h1 : n % 2 = 1 <;> simp [h0, h1, Term.bind, this, two]

theorem bind_chunk (σ π : ℕ → Term) (c : Bytes) : (chunk c).bind σ π = chunk c := by
  unfold chunk
  split <;> simp [Term.bind, bind_num]

theorem plug_num (args : List Syn) (n : ℕ) : (num n).plug args = num n := bind_num _ _ n

theorem plug_nameFrom (args : List Syn) : ∀ (t : Term) (cs : List Bytes),
    (nameFrom t cs).plug args = nameFrom (t.plug args) cs
  | _, [] => rfl
  | t, c :: cs => by
    have hc : (cat t (chunk c)).plug args = cat (t.plug args) (chunk c) :=
      congrArg (cat _) (bind_chunk _ _ c)
    change (nameFrom (cat t (chunk c)) cs).plug args = nameFrom (cat (t.plug args) (chunk c)) cs
    rw [plug_nameFrom args _ cs, hc]

theorem plug_hole (k : ℕ) : (dec (param 0)).plug [.inl (num k)] = dec (num k) := by
  simp [Term.plug, Term.bind, Term.shift, bind_num]

/-! ## Templates -/

/-- A piece of a print: literal text, or the decimal `δ(k)` of the budget between `u` and `v`. -/
inductive Block where
  | lit (w : Bytes)
  | hole (u v : Bytes)

/-- The text of a block at the budget `k`. -/
def Block.inst (k : ℕ) : Block → Bytes
  | .lit w => w
  | .hole u v => u ++ (decimal k ++ v)

/-- A hole is enclosed by bytes that are not digits. -/
def Block.Ok : Block → Prop
  | .lit _ => True
  | .hole u v => (∃ u' c, u = u' ++ [c] ∧ isDigit c = false) ∧
      (∃ d v', v = d :: v' ∧ isDigit d = false)

/-- The template term of a list of blocks: the naming fold with `dec(#0)` at each hole, from the
accumulator `acc` and pending literal text `pend`. -/
def tmpl (acc : Term) (pend : Bytes) : List Block → Term
  | [] => nameFrom acc (runs pend)
  | .lit w :: bs => tmpl acc (pend ++ w) bs
  | .hole u v :: bs => tmpl (cat (nameFrom acc (runs (pend ++ u))) (dec (param 0))) v bs

theorem tmpl_spec (k : ℕ) : ∀ (bs : List Block), (∀ b ∈ bs, b.Ok) → ∀ (acc : Term) (pend : Bytes),
    nameFrom (acc.plug [.inl (num k)]) (runs (pend ++ bs.flatMap (Block.inst k))) =
      (tmpl acc pend bs).plug [.inl (num k)]
  | [], _, acc, pend => by simp [tmpl, plug_nameFrom]
  | .lit w :: bs, h, acc, pend => by
    rw [List.flatMap_cons, Block.inst, ← List.append_assoc,
      tmpl_spec k bs (fun b hb => h b (List.mem_cons_of_mem _ hb)), tmpl]
  | .hole u v :: bs, h, acc, pend => by
    obtain ⟨⟨u', c, rfl, hc⟩, ⟨d, v', rfl, hd⟩⟩ := h (.hole _ _) (List.mem_cons_self ..)
    obtain ⟨D', c', hD', hc'⟩ := decimal_last k
    obtain ⟨d', D'', hD'', hd'⟩ := decimal_head k
    have e : pend ++ (Block.hole (u' ++ [c]) (d :: v') :: bs).flatMap (Block.inst k) =
        (pend ++ u' ++ [c]) ++ (decimal k ++ ((d :: v') ++ bs.flatMap (Block.inst k))) := by
      simp [Block.inst]
    rw [e, runs_append (v := decimal k ++ ((d :: v') ++ bs.flatMap (Block.inst k)))
        ⟨pend ++ u', rfl⟩ ⟨D'' ++ ((d :: v') ++ bs.flatMap (Block.inst k)), by rw [hD'']; rfl⟩
        (by rw [hc, hd']; decide),
      runs_append (v := (d :: v') ++ bs.flatMap (Block.inst k)) ⟨D', hD'⟩
        ⟨v' ++ bs.flatMap (Block.inst k), rfl⟩ (by rw [hc', hd]; decide), runs_decimal,
      nameFrom_append, nameFrom_append, ← plug_nameFrom]
    simp only [nameFrom, List.foldl_cons, List.foldl_nil, chunk_decimal]
    rw [← plug_hole k, tmpl, ← tmpl_spec k bs (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp only [List.append_assoc]
    rfl

/-- **The name of a template print** is its template term specialized at `k‾`. -/
theorem name_flatMap (bs : List Block) (h : ∀ b ∈ bs, b.Ok) (k : ℕ) :
    name (bs.flatMap (Block.inst k)) = (tmpl (num 1) [] bs).plug [.inl (num k)] := by
  rw [← tmpl_spec k bs h, plug_num, List.nil_append]
  rfl

/-! ## The ladder prints -/

/-- The ladder print as blocks: one hole, at the budget of its search line. -/
def ladderBlocks (m : List Bytes) : List Block :=
  [.hole (unlines [b!"def L_k(opp_source):", menuRow m, b!"    possible = ret(opp_source, menu)",
      b!"    for a in menu[:-1]:", b!"        if a in possible:"] ++ b!"            if search(")
    (b!", opp_source, joint('L_k', a)):" ++
      newline :: unlines [b!"                return a", b!"    return menu[-1]"])]

theorem ladder_eq (k : ℕ) (m : List Bytes) :
    ladder k m = (ladderBlocks m).flatMap (Block.inst k) := by
  simp [ladder, ladderLines, ladderBlocks, searchRow, Block.inst]

theorem ladderBlocks_ok (m : List Bytes) : ∀ b ∈ ladderBlocks m, b.Ok := by
  intro b hb
  simp only [ladderBlocks, List.mem_singleton] at hb
  subst hb
  exact ⟨⟨_ ++ b!"            if search", 40, by rw [List.append_assoc]; rfl, by decide⟩,
    ⟨_, _, rfl, by decide⟩⟩

/-! ## The printed opponents -/

/-- Replace the budget of a guard line. -/
def setBudget (k : ℕ) : Op Bytes Bytes → Op Bytes Bytes
  | .guard j _ b => .guard j k b
  | o => o

theorem ops_atBudget (k : ℕ) : ∀ (T : Tree Bytes Bytes) (j : ℕ),
    ops j (atBudget k T) = (ops j T).map (setBudget k)
  | .leaf _, _ => rfl
  | .node _ b U V, j => by
    simp [atBudget, ops, ops_atBudget k U, ops_atBudget k V, setBudget]

/-- A printed line as a block: a guard line has a hole at its budget. -/
def lineBlock (p : Bytes) : Op Bytes Bytes → Block
  | .guard j _ b => .hole (indent j ++ askPrefix) (askMid p ++ (b ++ askSuffix) ++ [newline])
  | o => .lit (render p o ++ [newline])

theorem inst_lineBlock (p : Bytes) (k : ℕ) (o : Op Bytes Bytes) :
    (lineBlock p o).inst k = render p (setBudget k o) ++ [newline] := by
  cases o <;> simp [lineBlock, setBudget, Block.inst, render, renderBody, askBody, Op.level]

theorem lineBlock_ok (p : Bytes) (o : Op Bytes Bytes) : (lineBlock p o).Ok := by
  cases o with
  | guard j _ b =>
    exact ⟨⟨indent j ++ b!"if proof_search", 40, by rw [List.append_assoc]; rfl, by decide⟩,
      ⟨_, _, rfl, by decide⟩⟩
  | leaf j a => trivial
  | els j => trivial

/-- The printed opponent `opponent p ai T k` as blocks: the header, then one block per body
line. -/
def opponentBlocks (p ai : Bytes) (T : Tree Bytes Bytes) : List Block :=
  .lit (header p ++ [newline]) :: (ops 1 (.node 0 ai (.leaf ai) T)).map (lineBlock p)

theorem opponent_eq (p ai : Bytes) (T : Tree Bytes Bytes) (k : ℕ) :
    opponent p ai T k = (opponentBlocks p ai T).flatMap (Block.inst k) := by
  have e : opponent p ai T k = print p (atBudget k (.node 0 ai (.leaf ai) T)) := rfl
  rw [e, print, body, ops_atBudget, opponentBlocks]
  have hlit : ∀ w, (Block.lit w).inst k = w := fun _ => rfl
  simp only [unlines, List.map_cons, List.flatten_cons, hlit, List.map_map, Function.comp_def,
    inst_lineBlock, List.append_assoc, List.flatMap_def]

theorem opponentBlocks_ok (p ai : Bytes) (T : Tree Bytes Bytes) :
    ∀ b ∈ opponentBlocks p ai T, b.Ok := by
  intro b hb
  simp only [opponentBlocks, List.mem_cons, List.mem_map] at hb
  rcases hb with rfl | ⟨o, -, rfl⟩
  · trivial
  · exact lineBlock_ok p o

/-! ## Literal retraction and specialization -/

/-- **Literal retraction and specialization** (Appendix A), external parts. `Q` evaluates to
the sentinel code, is injective with a computable partial inverse, and the names of the ladder
prints and of the printed opponents are template terms specialized at the numeral of the
budget. -/
@[headline] theorem literalRetraction : LiteralRetraction :=
  ⟨evalWord_name, name_injective, unname_name, fun _ _ h => name_of_unname h,
    fun m _ => ⟨tmpl (num 1) [] (ladderBlocks m), fun k => by
      rw [ladder_eq]
      exact name_flatMap _ (ladderBlocks_ok m) k⟩,
    fun p ai T => ⟨tmpl (num 1) [] (opponentBlocks p ai T), fun k => by
      rw [opponent_eq]
      exact name_flatMap _ (opponentBlocks_ok p ai T) k⟩⟩

end CDEBot.Abstract
