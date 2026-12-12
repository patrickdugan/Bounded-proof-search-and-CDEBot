import CDEBot.Lob.Logarithmic

/-!
# The contextual installation (M15)

The contextual checker `D_loc` (11) elaborates a closed word `w` by the instruction prefix of
`u@w` at the frame. Under the interface:

* **Lemma 26**: the converse `@w` is `elaborate_at`; erasure holds because each instruction step
  (specialization at a closed name or numeral, discharge of a true ground comparison, the left
  conjunct) maps theorems to theorems (`contextual_erasure`);
* the recognizer `good` accepts exactly the prints of (10) (`printed_of_good`), so the opponent
  view, the budget `β(t) = k` and the coordination lemmas of M14 apply to every accepted text;
* from the contextual premise of priority `i`, Lemma 17 gives a tail theorem of the goal `F_i`
  and base encoding a closed word `p_i` of end `∀k (K̄_i < k → F_i(k))`; the words `dadb@p_i` and
  `pdsdb@p_i` elaborate to `J_i(k, t)` at `(s_k, t)` and to `Y_{a_i}` at `(t, s_k)` for every
  `k > K_i` and every `t` with `g_i(k, t) = 1` (`contextual_words`);
* **Theorem 27** and **Theorem 2(4)**: one cutoff for all priorities and all accepted trees, and
  the combs of Section 8 give infinitely many nondefault partners at each budget beyond it.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract CDEBot.Interpreter CDEBot.Guest CDEBot.Guest.Canonical

/-! ## The recognizer accepts canonical prints -/

/-- Each guard label of a parsed tree comes from a line classified as a guard. -/
theorem parseWith_guards {G X L : Type} (cls : L → Option (Op G X)) :
    ∀ (fuel j : ℕ) (u : List L) (T : Tree G X) (v : List L),
      parseWith cls fuel j u = some (T, v) →
        ∀ b ∈ T.guards, ∃ l ∈ u, ∃ j' d, cls l = some (.guard j' d b) := by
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
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [Tree.guards]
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
                  have sU := (parseWith_sound cls _ _ _ _ _ hU).1
                  intro c hc
                  simp only [Tree.guards, List.mem_cons, List.mem_append] at hc
                  rcases hc with rfl | hc | hc
                  · exact ⟨l, List.mem_cons_self, _, _, hl⟩
                  · obtain ⟨x, hx, j₁, d₁, hc⟩ := ih _ _ _ _ hU c hc
                    exact ⟨x, List.mem_cons_of_mem _ hx, j₁, d₁, hc⟩
                  · obtain ⟨x, hx, j₁, d₁, hc⟩ := ih _ _ _ _ hV c hc
                    exact ⟨x, List.mem_cons_of_mem _ (sU x (List.mem_cons_of_mem _ hx)), j₁, d₁,
                      hc⟩
                · simp at h
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h

theorem ident_of_canonask {w p : Bytes} {d : ℕ} {a : Bytes} (h : canonask w p = some (d, a)) :
    ident a = true := by
  unfold canonask at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            assumption
          · simp at h

/-- A canonical line classified as a guard carries an identifier on the menu. -/
theorem guard_of_classify {p : Bytes} {m : List Bytes} {l : Bytes} {j d : ℕ} {b : Bytes}
    (h : classify p m l = some (.guard j d b)) : b ∈ m ∧ ident b = true := by
  unfold classify at h
  split at h
  · unfold classifyBody at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · rename_i d' a hc
          split at h
          · simp only [Option.some.injEq, Op.guard.injEq] at h
            obtain ⟨-, -, rfl⟩ := h
            exact ⟨‹_›, ident_of_canonask hc⟩
          · simp at h
        · simp at h
  · simp at h

/-- **A text the full parser accepts is a complete canonical print** over an identifier menu. -/
theorem printed_of_parseText {m : List Bytes} {t p : Bytes} {T : Tree Bytes Bytes}
    (hid : ∀ a ∈ m, ident a = true) (h : parseText m t = some (p, T)) : Printed p m T := by
  have hleaves := leaves_parseText h
  unfold parseText at h
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i p' hp'
        split at h
        · rename_i hvalid
          split at h
          · rename_i T' hT'
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨hvalid, hid, hleaves, fun b hb => ?_⟩
            obtain ⟨l, -, j', d, hc⟩ := parseWith_guards _ _ _ _ _ _ hT' b hb
            exact guard_of_classify hc
          · simp at h
        · simp at h
  · simp at h

/-- **The texts that the recognizer `g_i(k, ·)` accepts** are the prints of
`node(k, a_i, leaf a_i, V)` with every budget of `V` equal to `k` and the leaves of `V` after
position `i`. -/
theorem printed_of_good {m : List Bytes} {i k : ℕ} {t : Bytes} (hg : good m i k t = true) :
    Installed.menugood m = true ∧ 1 ≤ i ∧ i < m.length ∧ ∃ (p : Bytes) (V : Tree Bytes Bytes),
      t = print p (.node k (act m i) (.leaf (act m i)) V) ∧
      Printed p m (.node k (act m i) (.leaf (act m i)) V) ∧ (∀ e ∈ V.budgets, e = k) ∧
      ∀ c ∈ V.leaves, c ∈ m.drop i := by
  obtain ⟨hm, ⟨hi, hil⟩, p, V, hp, ht, hB, hL⟩ := eq_of_good hg
  have e : m[i - 1]'(by omega) = act m i := (act_eq hi hil.le).symm
  rw [e] at hp ht
  exact ⟨hm, hi, hil, p, V, ht,
    printed_of_parseText (fun a ha => Installed.ident_of_menugood hm ha) hp, hB, hL⟩

theorem budgets_atBudget (k : ℕ) : ∀ (T : Tree Bytes Bytes), ∀ e ∈ (atBudget k T).budgets, e = k
  | .leaf _ => by simp [atBudget, Tree.budgets]
  | .node _ _ U V => by
    intro e he
    simp only [atBudget, Tree.budgets, List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | he
    · rfl
    · exact budgets_atBudget k U e he
    · exact budgets_atBudget k V e he

/-- **A recognized opponent is accepted** by the recognizer at its priority and every budget. -/
theorem good_opponent {m : List Bytes} (hm : Installed.menugood m = true) {p : Bytes} {i : ℕ}
    {T : Tree Bytes Bytes} (hR : Recognized m p i T) (k : ℕ) :
    good m i k (opponent p (act m i) T k) = true := by
  have hP := printed_opponent hR.printed k
  have e : act m i = m[i - 1]'(by have := hR.pos; have := hR.lt; omega) :=
    act_eq hR.pos hR.lt.le
  rw [opponent_eq_print]
  rw [e] at hP ⊢
  exact good_print hm hR.pos hR.lt hP (budgets_atBudget k T)
    (by rw [leaves_atBudget]; exact hR.lower)

/-! ## Lemma 26: contextual erasure -/

section Erasure

variable {d : LobData}

/-- A closed theorem: provable, with no free slot and no template argument. -/
def ClosedThm (d : LobData) (e : Formula) : Prop := d.Thm e ∧ e.scope = 0 ∧ e.noParam = true

theorem closedThm_instantiate (hd : CertLaws d) {body : Formula} {τ : Term}
    (he : ClosedThm d (.all body)) (hτs : τ.scope = 0) (hτp : τ.noParam = true) :
    ClosedThm d (body.instantiate τ) := by
  obtain ⟨hT, hs, hp⟩ := he
  simp only [Formula.scope, Formula.noParam] at hs hp
  refine ⟨hd.spec (by simp [Term.ground, hτs, hτp]) hT, ?_, Formula.noParam_instantiate hp hτp⟩
  exact Nat.le_zero.1 (Formula.scope_instantiate_le (B := 0) (by omega) hτs)

theorem closedThm_mp (hd : CertLaws d) {H F : Formula} (he : ClosedThm d (.imp H F))
    (hH : d.Thm H) : ClosedThm d F := by
  obtain ⟨hT, hs, hp⟩ := he
  simp only [Formula.scope, Formula.noParam, Bool.and_eq_true] at hs hp
  exact ⟨hd.mp hT hH, by omega, hp.2⟩

theorem closedThm_left (hd : CertLaws d) {l r : Formula} (he : ClosedThm d (.and l r)) :
    ClosedThm d l := by
  obtain ⟨hT, hs, hp⟩ := he
  simp only [Formula.scope, Formula.noParam, Bool.and_eq_true] at hs hp
  have hTs : (Formula.imp (.and l r) l).scope = 0 := by simp [Formula.scope]; omega
  have hTp : (Formula.imp (.and l r) l).noParam = true := by simp [Formula.noParam, hp.1, hp.2]
  have ht : PropTaut (.imp (.and l r) l) := by
    intro v
    simp only [propVal]
    cases propVal v l <;> cases propVal v r <;> rfl
  have h1 := hd.spec (Term.ground_num 0) (hd.taut (by omega) hTp ht)
  rw [Formula.instantiate_closed hTs] at h1
  exact ⟨hd.mp h1 hT, by omega, hp.1⟩

/-- **Each instruction step maps closed theorems to closed theorems.** -/
theorem closedThm_elabStep (hd : CertLaws d) {s t : Bytes} {ins : UInt8} {e e' : Formula}
    (he : ClosedThm d e) (h : elabStep s t ins e = some e') : ClosedThm d e' := by
  unfold elabStep at h
  by_cases h1 : ins = 115 ∨ ins = 97 ∨ ins = 98
  · simp only [h1, ↓reduceIte] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact closedThm_instantiate hd he (by split_ifs <;> simp) (by split_ifs <;> simp)
    · simp at h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : ins = 100
  · simp only [h2, ↓reduceIte] at h
    have hs := he.2.1
    have hp := he.2.2
    split at h
    · rename_i a b rest
      simp only [Formula.scope, Formula.noParam, Bool.and_eq_true] at hs hp
      split_ifs at h with hab
      simp only [Option.some.injEq] at h
      subst h
      refine closedThm_mp hd he (hd.groundEq ?_ ?_ hab) <;>
        simp only [Term.ground, beq_iff_eq, Bool.and_eq_true]
      · exact ⟨by omega, hp.1.1⟩
      · exact ⟨by omega, hp.1.2⟩
    · rename_i a b rest
      simp only [Formula.scope, Formula.noParam, Bool.and_eq_true] at hs hp
      split_ifs at h with hab
      simp only [Option.some.injEq] at h
      subst h
      refine closedThm_mp hd he (hd.groundLt ?_ ?_ hab) <;>
        simp only [Term.ground, beq_iff_eq, Bool.and_eq_true]
      · exact ⟨by omega, hp.1.1⟩
      · exact ⟨by omega, hp.1.2⟩
    · simp at h
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : ins = 112
  · simp only [h3, ↓reduceIte] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact closedThm_left hd he
    · simp at h
  simp [h3] at h

theorem closedThm_foldr (hd : CertLaws d) (s t : Bytes) :
    ∀ (l : List UInt8) (init : Option Formula), (∀ e, init = some e → ClosedThm d e) →
      ∀ e', l.foldr (fun ins acc => acc.bind (elabStep s t ins)) init = some e' →
        ClosedThm d e'
  | [], _, h, e', he => h e' he
  | ins :: l, init, h, e', he => by
    rw [List.foldr_cons, Option.bind_eq_some_iff] at he
    obtain ⟨e, he, hs⟩ := he
    exact closedThm_elabStep hd (closedThm_foldr hd s t l init h e he) hs

/-- **Contextual erasure**: the end of an accepted contextual certificate is a closed theorem. -/
theorem contextual_erasure (hd : CertLaws d) {x : Frame} {c : Bytes} {H : Formula}
    (h : d.contextualI.decode x c = some H) : ClosedThm d H := by
  change elaborate c x.1 x.2 d.vf d.gs = some H at h
  unfold elaborate at h
  split_ifs at h
  exact closedThm_foldr hd _ _ _ _ (fun e he =>
    ⟨hd.erasure he, (end_of_decode he).2, (end_of_decode he).1⟩) _ h

end Erasure

/-- **Lemma 26** (conservative elaboration), interface level. -/
@[headline] theorem lemma26 : Lemma26 :=
  ⟨fun w s t vf gs => elaborate_at w s t vf gs, fun _ hd _ _ _ h => (contextual_erasure hd h).1⟩

/-! ## The contextual words -/

theorem elaborate_prefix (u : Bytes) (hu : (64 : UInt8) ∉ u) (w s t : Bytes) (vf : Formula)
    (gs : List Formula) :
    elaborate (u ++ 64 :: w) s t vf gs =
      u.foldr (fun ins acc => acc.bind (elabStep s t ins)) (decode w vf gs false) := by
  have htw : (u ++ 64 :: w).takeWhile (· != 64) = u := by
    rw [List.takeWhile_append_of_pos (fun c hc => by
      simp only [bne_iff_ne, ne_eq]; rintro rfl; exact hu hc)]
    simp
  have hsep : Wire.sep (u ++ 64 :: w) 0 64 = u.length := by
    simp only [Wire.sep, List.drop_zero, htw, zero_add]
    simp
  have hne : ¬ u.length = (u ++ 64 :: w).length := by simp
  have hdrop : (u ++ 64 :: w).drop (u.length + 1) = w := by
    rw [show u.length + 1 = (u ++ [64]).length by simp,
      show u ++ 64 :: w = (u ++ [64]) ++ w by simp, List.drop_left]
  simp only [elaborate, hsep, hne, ↓reduceIte, List.take_left', hdrop]

theorem elab_b (s t : Bytes) (body : Formula) :
    elabStep s t 98 (.all body) = some (body.instantiate (Term.num (betaCode (wordnum s)))) := by
  simp [elabStep]

theorem elab_s (s t : Bytes) (body : Formula) :
    elabStep s t 115 (.all body) = some (body.instantiate (name s)) := by
  simp [elabStep]

theorem elab_a (s t : Bytes) (body : Formula) :
    elabStep s t 97 (.all body) = some (body.instantiate (name t)) := by
  simp [elabStep]

theorem elab_d_lt (s t : Bytes) {a b : Term} (rest : Formula) (h : teval a < teval b) :
    elabStep s t 100 (.imp (.lt a b) rest) = some rest := by
  simp [elabStep, h]

theorem elab_d_eq (s t : Bytes) {a b : Term} (rest : Formula) (h : teval a = teval b) :
    elabStep s t 100 (.imp (.eq a b) rest) = some rest := by
  simp [elabStep, h]

theorem elab_p (s t : Bytes) (l r : Formula) : elabStep s t 112 (.and l r) = some l := by
  simp [elabStep]

/-- The body of the contextual goal at the partner `t`. -/
theorem goal_body_instantiate {R : Formula} (hRs : R.scope ≤ 3) (mc i k : ℕ) (L t : Bytes)
    (a : ℕ) :
    Formula.instantiate
      (.imp (.eq (.good (Term.num mc) (Term.num i) (Term.num k) (.var 0)) (Term.num 1))
        (.and (R.many [name L, .var 0, Term.num a]) (R.many [.var 0, name L, Term.num a])))
      (name t) =
      .imp (.eq (.good (Term.num mc) (Term.num i) (Term.num k) (name t)) (Term.num 1))
        (.and (R.many [name L, name t, Term.num a]) (R.many [name t, name L, Term.num a])) := by
  have hlow : ∀ m i, i < m → Formula.substVar 0 (name t) 1 (m + 0) i = .var i := fun m i hi => by
    simp [Formula.substVar, hi]
  have h1 := many_bind_eq (vf := R) (args := [name L, .var 0, Term.num a])
    (args' := [name L, name t, Term.num a]) (by simpa using hRs) rfl hlow (fun m j hj =>
      match j, hj with
      | 0, _ => by simp
      | 1, _ => by simp [Term.bind, Formula.substVar]
      | 2, _ => by simp
      | j + 3, h => absurd h (by simp))
  have h2 := many_bind_eq (vf := R) (args := [.var 0, name L, Term.num a])
    (args' := [name t, name L, Term.num a]) (by simpa using hRs) rfl hlow (fun m j hj =>
      match j, hj with
      | 0, _ => by simp [Term.bind, Formula.substVar]
      | 1, _ => by simp
      | 2, _ => by simp
      | j + 3, h => absurd h (by simp))
  simp only [Formula.instantiate, Formula.subst, Formula.bind, h1, h2]
  simp [Term.bind, Formula.substVar]

theorem teval_good_name {m : List Bytes} (hm : Installed.menugood m = true) {i k : ℕ} {t : Bytes}
    (hg : good m i k t = true) :
    teval (.good (Term.num (Installed.menucode m)) (Term.num i) (Term.num k) (name t)) =
      teval (Term.num 1) := by
  simp [teval, Term.value, goodCode, Installed.getmenu_menucode hm, hg]

theorem teval_num_lt {K k : ℕ} (h : K < k) : teval (Term.num K) < teval (Term.num k) := by
  simpa [teval] using h

theorem not_mem_dadb : (64 : UInt8) ∉ b!"dadb" := by decide

theorem not_mem_pdsdb : (64 : UInt8) ∉ b!"pdsdb" := by decide

/-- **The two contextual words** of a tail certificate of the contextual goal. -/
theorem contextual_words {d : LobData} (hd : CertLaws d) {m : List Bytes} {i : ℕ} {F : Formula}
    (hF : ContextualGoal d m i F) {K : ℕ} {w : Bytes}
    (hw : decode w d.vf d.gs false = some (tailForm K F)) {k : ℕ} (hk : K < k) {t : Bytes}
    (hg : good m i k t = true) :
    d.contextualI.decode (ladder k m, t) (b!"dadb@" ++ w) =
        some (queryJ d.retLoc (ladder k m, t) (Installed.aid (act m i))) ∧
      d.contextualI.decode (t, ladder k m) (b!"pdsdb@" ++ w) =
        some (queryY d.retLoc (t, ladder k m) (Installed.aid (act m i))) := by
  obtain ⟨hm, hi, hil, p, V, rfl, hP, -, -⟩ := printed_of_good hg
  have hRs : d.retLoc.scope ≤ 3 := hd.wf.2.2.2.2.2.1
  have hβs : betaCode (wordnum (ladder k m)) = k := by
    simp [betaCode, beta_ladder hm]
  have hβt : betaCode (wordnum (print p (.node k (act m i) (.leaf (act m i)) V))) = k := by
    simp [betaCode, beta_print hP]
  have hbody := goal_body_instantiate hRs (Installed.menucode m) i k (ladder k m)
    (print p (.node k (act m i) (.leaf (act m i)) V)) (Installed.aid (act m i))
  have hgood := teval_good_name hm hg
  constructor
  · change elaborate (b!"dadb" ++ 64 :: w) _ _ d.vf d.gs = _
    rw [elaborate_prefix _ not_mem_dadb]
    simp only [List.foldr_cons, List.foldr_nil, hw, tailForm, Option.bind_some, elab_b, hβs,
      instantiate_tail_body, elab_d_lt _ _ _ (teval_num_lt hk), hF.2 k, elab_a, hbody,
      elab_d_eq _ _ _ hgood]
    rfl
  · change elaborate (b!"pdsdb" ++ 64 :: w) _ _ d.vf d.gs = _
    rw [elaborate_prefix _ not_mem_pdsdb]
    simp only [List.foldr_cons, List.foldr_nil, hw, tailForm, Option.bind_some, elab_b, hβt,
      instantiate_tail_body, elab_d_lt _ _ _ (teval_num_lt hk), hF.2 k, elab_s, hbody,
      elab_d_eq _ _ _ hgood, elab_p]
    rfl

/-! ## Theorem 27 and Theorem 2(4) -/

theorem baseWord_printable (F : Formula) (p : Bytes) : ∀ c ∈ baseWord F p, c ∈ Words.alphabet := by
  simp only [baseWord, List.forall_mem_append]
  exact ⟨⟨by decide, xfield_printable _⟩, xfield_printable _⟩

/-- **The words of one priority**: from the contextual premise, a closed word `p_i` whose two
contextual words certify the local queries at every accepted partner beyond a cutoff, and are
tried by the scans there. -/
theorem priority_words {d : LobData} (hd : CertLaws d) {m : List Bytes} {i : ℕ}
    (hC : ContextualPremise d m i) :
    ∃ K : ℕ, ∃ w : Bytes, ∀ k, K < k →
      (∀ t, good m i k t = true →
        d.contextualI.decode (ladder k m, t) (b!"dadb@" ++ w) =
            some (queryJ d.retLoc (ladder k m, t) (Installed.aid (act m i))) ∧
          d.contextualI.decode (t, ladder k m) (b!"pdsdb@" ++ w) =
            some (queryY d.retLoc (t, ladder k m) (Installed.aid (act m i)))) ∧
      b!"dadb@" ++ w ∈ searchWords k ∧ b!"pdsdb@" ++ w ∈ searchWords k := by
  obtain ⟨F, hF, hT⟩ := hC
  have hrp : d.retLoc.noParam = true := hd.wf.2.2.2.2.1
  have hFp : F.noParam = true := noParam_of_instantiate (t := Term.num 0) (by
    rw [hF.2 0]
    simp [Formula.noParam, Term.noParam, Formula.noParam_many hrp])
  obtain ⟨K, hTK⟩ := halfBudget_tail hd hF.1 hFp hT
  obtain ⟨p, hp⟩ := hd.base (tailForm_scope hF.1 K) (tailForm_noParam hFp K) hTK
  have hw := decode_baseWord (vf := d.vf) (tailForm_scope hF.1 K) (tailForm_noParam hFp K) hp
  refine ⟨max K ((baseWord (tailForm K F) p).length + 6), baseWord (tailForm K F) p,
    fun k hk => ⟨fun t hg => contextual_words hd hF hw (lt_of_le_of_lt (le_max_left _ _) hk) hg,
      ?_, ?_⟩⟩
  · refine mem_searchWords (by omega) ?_ (by simp) (by simp; omega)
    simp only [List.forall_mem_append]
    exact ⟨by decide, baseWord_printable _ _⟩
  · refine mem_searchWords (by omega) ?_ (by simp) (by simp; omega)
    simp only [List.forall_mem_append]
    exact ⟨by decide, baseWord_printable _ _⟩

theorem dflt_eq_getLast {m : List Bytes} (hm : Installed.menugood m = true) :
    dflt m = m.getLast (Installed.ne_nil_of_menugood hm) := by
  rw [dflt, List.getLast?_eq_some_getLast (Installed.ne_nil_of_menugood hm)]
  rfl

/-- **Theorem 27** (one contextual cutoff for all recognized trees). -/
@[headline] theorem theorem27 : Theorem27 := by
  intro d m hd hm hC
  have hex : ∀ i, ∃ K : ℕ, ∃ w : Bytes, 1 ≤ i → i < m.length → ∀ k, K < k →
      (∀ t, good m i k t = true →
        d.contextualI.decode (ladder k m, t) (b!"dadb@" ++ w) =
            some (queryJ d.retLoc (ladder k m, t) (Installed.aid (act m i))) ∧
          d.contextualI.decode (t, ladder k m) (b!"pdsdb@" ++ w) =
            some (queryY d.retLoc (t, ladder k m) (Installed.aid (act m i)))) ∧
      b!"dadb@" ++ w ∈ searchWords k ∧ b!"pdsdb@" ++ w ∈ searchWords k := by
    intro i
    by_cases h : 1 ≤ i ∧ i < m.length
    · obtain ⟨K, w, hw⟩ := priority_words hd (hC i h.1 h.2)
      exact ⟨K, w, fun _ _ => hw⟩
    · exact ⟨0, [], fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Kf pw hpw using hex
  have hr := rejectsShort_contextual d.vf d.gs d.retLoc
  have hmain : ∀ k, (Finset.range m.length).sup Kf < k → ∀ i t, 1 ≤ i → i < m.length →
      good m i k t = true →
      d.contextualI.decode (ladder k m, t) (b!"dadb@" ++ pw i) =
          some (queryJ d.retLoc (ladder k m, t) (Installed.aid (act m i))) ∧
        d.contextualI.decode (t, ladder k m) (b!"pdsdb@" ++ pw i) =
          some (queryY d.retLoc (t, ladder k m) (Installed.aid (act m i))) ∧
        ladderMap d.contextualI m k (ladder k m, t) = act m i ∧
        Coordinates d.contextualI m (ladder k m) t (act m i) := by
    intro k hk i t hi hil hg
    have hKi : Kf i < k := lt_of_le_of_lt (Finset.le_sup (Finset.mem_range.2 hil)) hk
    obtain ⟨hdec, hm₁, hm₂⟩ := hpw i hi hil k hKi
    obtain ⟨h1, h2⟩ := hdec t hg
    refine ⟨h1, h2, ?_⟩
    obtain ⟨-, -, -, p, V, rfl, hP, -, hlow⟩ := printed_of_good hg
    exact ⟨ladderMap_print hm hi hil hP hlow (search_of_mem hm₁ h1),
      coordinates_print hm hr hi hil hP hlow (search_of_mem hm₁ h1) (search_of_mem hm₂ h2)⟩
  refine ⟨(Finset.range m.length).sup Kf, pw, fun k hk => ⟨fun i t hi hil hg => ?_, fun h2 => ?_⟩⟩
  · obtain ⟨h1, h2, -, h4⟩ := hmain k hk i t hi hil hg
    exact ⟨h1, h2, h4⟩
  · have hP := validid_P hm
    have hg : ∀ u, good m 1 k (combText b!"P" k (act m 1) (dflt m) u) = true := fun u => by
      rw [act_eq le_rfl (by omega), dflt_eq_getLast hm]
      exact good_combText hm hP le_rfl (by omega) k u
    refine Set.infinite_of_injective_forall_mem (combText_injOn hm le_rfl (by omega) hP k)
      fun u => ?_
    change ladderMap d.contextualI m k (ladder k m, _) ≠ dflt m
    rw [(hmain k hk 1 _ le_rfl (by omega) (hg u)).2.2.1]
    exact act_ne_dflt hm le_rfl (by omega)

/-- **Theorem 2(4)**. -/
@[headline] theorem theorem2_4 : Theorem2_4 := by
  intro d m hd hm hC
  obtain ⟨K, pw, h⟩ := theorem27 d m hd hm hC
  exact ⟨K, fun i => b!"dadb@" ++ pw i, fun i => b!"pdsdb@" ++ pw i,
    fun k hk i p T hR => (h k hk).1 i _ hR.pos hR.lt (good_opponent hm hR k)⟩

end CDEBot.Lob
