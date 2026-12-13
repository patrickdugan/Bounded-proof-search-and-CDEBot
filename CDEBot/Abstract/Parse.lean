import CDEBot.Statements

/-!
# What the source parsers accept

Two facts about the syntax view `treeview`, the parser that computes the return labels `Ret` of
Definition 1.3:

* `leaves_treeview`: every leaf of a recognized tree, canonical or literal, is a menu label;
* `treeview_ladder`: a ladder print is not recognized as a tree at any menu, so it is an opaque
  source and `Ret` admits the whole menu on it (`ret_ladder`), as stated after Definition 3.4.

`ladread_sound` is the converse of `ladread_ladder`: the ladder reader accepts only exact prints
over a good menu.
-/

namespace CDEBot.Abstract

open CDEBot.Bytes CDEBot.Guest CDEBot.Guest.Canonical

/-! ## Leaves of a parsed tree -/

/-- A successful parse returns a suffix of its input, and each leaf label of the tree comes from a
line classified as a leaf. -/
theorem parseWith_sound {G X L : Type} (cls : L → Option (Op G X)) :
    ∀ (fuel j : ℕ) (u : List L) (T : Tree G X) (v : List L),
      parseWith cls fuel j u = some (T, v) →
        (∀ l ∈ v, l ∈ u) ∧ ∀ a ∈ T.leaves, ∃ l ∈ u, ∃ j', cls l = some (.leaf j' a) := by
  intro fuel
  induction fuel with
  | zero => intro j u T v h; simp [parseWith] at h
  | succ fuel ih =>
    intro j u T v h
    cases u with
    | nil => simp [parseWith] at h
    | cons l u =>
      simp only [parseWith] at h
      split at h
      · rename_i j' a hl
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun x hx => List.mem_cons_of_mem _ hx, fun b hb => ?_⟩
          simp only [Tree.leaves, List.mem_singleton] at hb
          subst hb
          exact ⟨l, List.mem_cons_self, j', hl⟩
        · simp at h
      · rename_i j' d b hl
        split at h
        · subst_vars
          split at h
          · rename_i U e v' hU
            split at h
            · rename_i j'' he
              split at h
              · subst_vars
                split at h
                · rename_i V v'' hV
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨sU, lU⟩ := ih _ _ _ _ hU
                  obtain ⟨sV, lV⟩ := ih _ _ _ _ hV
                  have sub : ∀ x ∈ v', x ∈ u := fun x hx => sU x (List.mem_cons_of_mem _ hx)
                  refine ⟨fun x hx => List.mem_cons_of_mem _ (sub x (sV x hx)), fun a ha => ?_⟩
                  simp only [Tree.leaves, List.mem_append] at ha
                  rcases ha with ha | ha
                  · obtain ⟨x, hx, j', hc⟩ := lU a ha
                    exact ⟨x, List.mem_cons_of_mem _ hx, j', hc⟩
                  · obtain ⟨x, hx, j', hc⟩ := lV a ha
                    exact ⟨x, List.mem_cons_of_mem _ (sub x hx), j', hc⟩
                · simp at h
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h

/-- A canonical line classified as a leaf carries a menu label. -/
theorem mem_of_classify_leaf {p : Bytes} {m : List Bytes} {l : Bytes} {j : ℕ} {a : Bytes}
    (h : classify p m l = some (.leaf j a)) : a ∈ m := by
  unfold classify at h
  split at h
  · unfold classifyBody at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Op.leaf.injEq] at h
      rw [← h.2]
      exact hc.2
    · split at h
      · simp at h
      · split at h
        · split at h <;> simp at h
        · simp at h
  · simp at h

/-- The leaves of a canonically parsed tree are menu labels. -/
theorem leaves_parseText {m : List Bytes} {t p : Bytes} {T : Tree Bytes Bytes}
    (h : parseText m t = some (p, T)) : ∀ a ∈ T.leaves, a ∈ m := by
  unfold parseText at h
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i p' hp'
        split at h
        · split at h
          · rename_i T' hT'
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            intro a ha
            obtain ⟨l, -, j', hc⟩ := (parseWith_sound _ _ _ _ _ _ hT').2 a ha
            exact mem_of_classify_leaf hc
          · simp at h
        · simp at h
  · simp at h

/-- The leaf lines among classified lines carry menu labels. -/
def LeafIn (m : List Bytes) (ops : List (Op Bytes Bytes)) : Prop :=
  ∀ o ∈ ops, ∀ j a, o = Op.leaf j a → a ∈ m

theorem LeafIn.append {m : List Bytes} {ops ops' : List (Op Bytes Bytes)} (h : LeafIn m ops)
    (h' : LeafIn m ops') : LeafIn m (ops ++ ops') := fun o ho => by
  rcases List.mem_append.1 ho with ho | ho
  · exact h o ho
  · exact h' o ho

theorem mem_of_rawleaf {m : List Bytes} {w a : Bytes} (h : Literal.rawleaf m w = some a) :
    a ∈ m := by
  unfold Literal.rawleaf at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        rw [← h]
        exact hc.1
      · simp at h

theorem leafIn_rawHeader {m : List Bytes} {s p : Bytes} {extra : List (Op Bytes Bytes)}
    (h : Literal.rawHeader m s = some (p, extra)) : LeafIn m extra := by
  simp only [Literal.rawHeader, Option.bind_eq_bind, Option.bind_none, Option.bind_eq_some_iff,
    Option.pure_def, Option.ite_none_left_eq_some] at h
  obtain ⟨r, -, -, e₁, -, e₂, -, e₃, -, e₄, -, -, h⟩ := h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro o ho
    simp at ho
  · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨a, ha, -, rfl⟩ := h
    intro o ho j b e
    simp only [List.mem_singleton] at ho
    subst ho
    cases e
    exact mem_of_rawleaf ha

theorem leafIn_rawBody {m : List Bytes} {d : ℕ} {s : Bytes} {new : List (Op Bytes Bytes)}
    (h : Literal.rawBody m d s = some new) : LeafIn m new := by
  unfold Literal.rawBody at h
  split at h
  · rename_i a ha
    simp only [Option.some.injEq] at h
    subst h
    intro o ho j b e
    simp only [List.mem_singleton] at ho
    subst ho
    cases e
    exact mem_of_rawleaf ha
  · simp only at h
    split at h
    · simp at h
    · rename_i o tail hfirst
      have ho : ∀ j a, o ≠ Op.leaf j a := by
        intro j a e
        subst e
        split at hfirst
        · simp at hfirst
        · simp [Option.bind_eq_some_iff] at hfirst
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        intro o' ho' j b e
        simp only [List.mem_singleton] at ho'
        subst ho'
        exact absurd e (ho j b)
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        intro o' ho' j b e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
        rcases ho' with rfl | rfl
        · exact absurd e (ho j b)
        · cases e
          exact mem_of_rawleaf ha

theorem leafIn_rawRows {m : List Bytes} :
    ∀ (rows : List Bytes) (name : Option Bytes) (lev : List ℕ) (ops : List (Op Bytes Bytes))
      (p : Bytes) (ops' : List (Op Bytes Bytes)),
      Literal.rawRows m name lev ops rows = some (p, ops') → LeafIn m ops → LeafIn m ops' := by
  intro rows
  induction rows with
  | nil =>
    intro name lev ops p ops' h hops
    simp only [Literal.rawRows, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h
    exact hops
  | cons line rows ih =>
    intro name lev ops p ops' h hops
    unfold Literal.rawRows at h
    split at h
    · exact ih _ _ _ _ _ h hops
    · split at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i hh
            exact ih _ _ _ _ _ h (hops.append (leafIn_rawHeader hh))
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · rename_i hb
              exact ih _ _ _ _ _ h (hops.append (leafIn_rawBody hb))

/-- The leaves of a literally parsed tree are menu labels. -/
theorem leaves_parseRaw {m : List Bytes} {t p : Bytes} {T : Tree Bytes Bytes}
    (h : Literal.parseRaw m t = some (p, T)) : ∀ a ∈ T.leaves, a ∈ m := by
  unfold Literal.parseRaw at h
  split at h
  · simp at h
  · rename_i p' ops hn
    split at h
    · rename_i T' hT'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hops : LeafIn m ops := by
        unfold Literal.normrowsRaw at hn
        split at hn
        · exact leafIn_rawRows _ _ _ _ _ _ hn (fun o ho => by simp at ho)
        · simp at hn
      intro a ha
      obtain ⟨o, ho, j', hc⟩ := (parseWith_sound _ _ _ _ _ _ hT').2 a ha
      simp only [Option.some.injEq] at hc
      exact hops o ho j' a hc
    · simp at h

/-- **The leaves of the syntax view are menu labels.** -/
theorem leaves_treeview {m : List Bytes} {t p : Bytes} {T : Tree Bytes Bytes}
    (h : treeview m t = some (p, T)) : ∀ a ∈ T.leaves, a ∈ m := by
  unfold treeview at h
  split at h
  · rename_i p' T' hp
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [leaves_mapGuards]
    exact leaves_parseText hp
  · exact leaves_parseRaw h

/-- `Ret` on a recognized source: the leaf labels of the syntax view. -/
theorem mem_ret_of_treeview {m : List Bytes} {t p : Bytes} {T : Tree Bytes Bytes}
    (h : treeview m t = some (p, T)) (a : Bytes) : a ∈ ret m t ↔ a ∈ T.leaves := by
  simp only [ret, h, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨leaves_treeview h a h', h'⟩⟩

/-- `Ret` on an opaque source: the whole menu. -/
theorem ret_of_treeview_none {m : List Bytes} {t : Bytes} (h : treeview m t = none) :
    ret m t = m := by
  simp [ret, h]

/-! ## The ladder reader -/

/-- **The ladder reader accepts only exact ladder prints over a good menu.** -/
theorem ladread_sound {w : Bytes} {z : ℕ} {m : List Bytes} (h : ladread w = some (z, m)) :
    Installed.menugood m = true ∧ ladder z m = w := by
  unfold ladread at h
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · rename_i hm
            split at h
            · simp at h
            · split at h
              · simp at h
              · split at h
                · rename_i hl
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨hm, hl⟩
                · simp at h
          · simp at h
  · simp at h

/-! ## A ladder print is an opaque source -/

theorem stripCR_of_not_mem : ∀ {w : Bytes}, (13 : UInt8) ∉ w → Literal.stripCR w = w
  | [], _ => rfl
  | c :: w, h => by
    simp only [List.mem_cons, not_or] at h
    have hc : ¬(c = 13 ∧ w.head? = some 10) := fun hc => h.1 hc.1.symm
    simp only [Literal.stripCR, hc, ↓reduceIte, stripCR_of_not_mem h.2]

theorem printable_ladderLines {m : List Bytes} (hid : ∀ a ∈ m, ident a = true) (k : ℕ) :
    ∀ l ∈ ladderLines k m, Printable l := by
  intro l hl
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

theorem cr_not_mem_ladder {m : List Bytes} (hid : ∀ a ∈ m, ident a = true) (k : ℕ) :
    (13 : UInt8) ∉ ladder k m := by
  intro h
  simp only [ladder, unlines, List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨l, hl, rfl⟩, hc⟩ := h
  rcases List.mem_append.1 hc with hc | hc
  · have := printable_ladderLines hid k l hl 13 hc
    simp at this
  · simp [newline] at hc

theorem classify_menuRow (p : Bytes) (m mm : List Bytes) : classify p m (menuRow mm) = none := by
  simp [classify, menuRow, List.takeWhile, isBlank, classifyBody, stripPrefix, canonask, askPrefix]

theorem rawRows_menuRow (m mm : List Bytes) (p : Bytes) (ops : List (Op Bytes Bytes))
    (rows : List Bytes) : Literal.rawRows m (some p) [0] ops (menuRow mm :: rows) = none := by
  have htw : (menuRow mm).takeWhile isBlank = b!"    " := by
    simp [menuRow, List.takeWhile, isBlank]
  have hbody : Literal.rawBody m 1 ((menuRow mm).drop 4) = none := by
    simp [menuRow, Literal.rawBody, Literal.rawleaf, Literal.rawguard, stripPrefix]
  have hrest : Literal.isRest ((menuRow mm).drop 4) = false := by
    simp [menuRow, Literal.isRest, startsWith, stripPrefix]
  unfold Literal.rawRows
  simp [htw, hrest, hbody, Literal.column, Literal.pushLevel]

theorem rawRows_ladder (m mm : List Bytes) (rows : List Bytes) :
    Literal.rawRows m none [0] [] (b!"def L_k(opp_source):" :: menuRow mm :: rows) = none := by
  unfold Literal.rawRows
  have htw : (b!"def L_k(opp_source):").takeWhile isBlank = [] := by decide
  simp only [htw, List.length_nil, List.drop_zero]
  have hrest : Literal.isRest b!"def L_k(opp_source):" = false := by decide
  simp only [hrest, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  cases Literal.rawHeader m b!"def L_k(opp_source):" with
  | none => rfl
  | some pe => exact rawRows_menuRow m mm pe.1 _ rows

theorem parseText_ladder {mm : List Bytes} (hid : ∀ a ∈ mm, ident a = true) (m : List Bytes)
    (k : ℕ) : parseText m (ladder k mm) = none := by
  have hd : (splitOn newline (ladder k mm)).dropLast = ladderLines k mm := by
    rw [splitOn_ladder hid k, List.dropLast_concat]
  unfold parseText
  split
  · simp only [hd, ladderLines]
    split
    · rfl
    · rename_i p _
      split
      · have hb : ∀ v, parseBody p m 1 (menuRow mm :: v) = none := fun v => by
          simp [parseBody, parse, parseWith, classify_menuRow]
        rw [hb]
      · rfl
  · rfl

theorem parseRaw_ladder {mm : List Bytes} (hid : ∀ a ∈ mm, ident a = true) (m : List Bytes)
    (k : ℕ) : Literal.parseRaw m (ladder k mm) = none := by
  have h : Literal.normrowsRaw m (ladder k mm) = none := by
    unfold Literal.normrowsRaw
    split
    · rw [stripCR_of_not_mem (cr_not_mem_ladder hid k), splitOn_ladder hid k]
      exact rawRows_ladder m mm _
    · rfl
  simp [Literal.parseRaw, h]

/-- **A ladder print is an opaque source**: no menu views it as a tree. -/
theorem treeview_ladder {mm : List Bytes} (hid : ∀ a ∈ mm, ident a = true) (m : List Bytes)
    (k : ℕ) : treeview m (ladder k mm) = none := by
  simp [treeview, parseText_ladder hid, parseRaw_ladder hid]

/-- `Ret` admits the whole menu on a ladder print. -/
@[headline]
theorem ret_ladder {mm : List Bytes} (hid : ∀ a ∈ mm, ident a = true) (m : List Bytes) (k : ℕ) :
    ret m (ladder k mm) = m :=
  ret_of_treeview_none (treeview_ladder hid m k)

end CDEBot.Abstract
