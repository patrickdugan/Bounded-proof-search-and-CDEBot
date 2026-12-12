import CDEBot.Lob.Contextual

/-!
# Contextual sections and the fixed-endpoint comparison (M15)

* **Section 9.3**: no common tail carries closed certificates within budget of the joint queries
  for all combs at once. The closed checker ignores the frame, so such certificates would give an
  injection of the combs, which are infinitely many, into the words of length at most `k`
  (`noUniformClosedSection`).
* **Proposition 29**: closed evidence embeds in contextual evidence at cost one character
  (`elaborate_at`); under the interface every contextual end is a closed theorem, so base encoding
  gives closed evidence at each frame, with the grade map the largest such length over words of a
  given grade; and beyond the cutoff of Theorem 27 no single grade map serves all frames, since the
  fixed contextual word `dadb@p_i` certifies the joint query against every comb.
-/

namespace CDEBot.Lob

open CDEBot.Bytes CDEBot.Surface CDEBot.Surface.Wire CDEBot.Claims
  CDEBot.Abstract CDEBot.Interpreter CDEBot.Guest CDEBot.Guest.Canonical

/-! ## Counting -/

theorem length_le_of_mem_bytesUpTo : ∀ {n : ℕ} {p : Bytes}, p ∈ bytesUpTo n → p.length ≤ n
  | 0, p, h => by simp [bytesUpTo] at h; simp [h]
  | n + 1, p, h => by
    simp only [bytesUpTo, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at h
    rcases h with rfl | ⟨c, -, q, hq, rfl⟩
    · simp
    · simpa using length_le_of_mem_bytesUpTo hq

/-- The combs do not inject into the words of bounded length. -/
theorem no_bounded_injection {f : List Bool → Bytes} {N : ℕ} (hf : Function.Injective f)
    (hN : ∀ u, (f u).length ≤ N) : False := by
  have hfin : (Set.range f).Finite := ((bytesUpTo N).toFinset.finite_toSet).subset (by
    rintro _ ⟨u, rfl⟩
    simpa using mem_bytesUpTo _ _ (hN u))
  exact Set.infinite_range_of_injective hf hfin

/-- With slot `1` occurring in `R`, the joint query at a fixed source and action determines the
partner. -/
theorem queryJ_inj_left {R : Formula} (h1 : R.frees 1 = true) {s t t' : Bytes} {a : ℕ}
    (h : queryJ R (s, t) a = queryJ R (s, t') a) : t = t' := by
  simp only [queryJ, Formula.and.injEq] at h
  have e1 := formulaSlot_queryX_one h1 (s, t) a
  rw [h.1, formulaSlot_queryX_one h1, Option.some.injEq] at e1
  exact (name_injective e1).symm

/-- Closed certificates of the joint queries against the combs, one for each comb, form an
injection of the combs. -/
theorem injective_of_queryJ {vf R : Formula} {gs : List Formula} {m : List Bytes}
    (hm : Installed.menugood m = true) (h1 : R.frees 1 = true) {i : ℕ} (hi : 1 ≤ i)
    (hil : i < m.length) {p : Bytes} (hp : validid p m = true) {k : ℕ} {E : List Bool → Bytes}
    (hE : ∀ u, decode (E u) vf gs false = some (queryJ R
      (ladder k m, combText p k (act m i) (dflt m) u) (Installed.aid (act m i)))) :
    Function.Injective E := by
  intro u u' heq
  have h := hE u
  rw [heq, hE u', Option.some.injEq] at h
  exact combText_injOn hm hi hil hp k (queryJ_inj_left h1 h).symm

/-! ## Section 9.3 -/

/-- **No uniform closed section** (Section 9.3). -/
@[headline] theorem noUniformClosedSection : NoUniformClosedSection := by
  intro m vf R gs hs _ i p hi hil hp ⟨K, hK⟩
  choose W hWl hWd using hK (K + 1) (by omega)
  have hd : ∀ u, decode (W u) vf gs false = some (queryJ R
      (ladder (K + 1) m, combText p (K + 1) (act m i) (dflt m) u) (Installed.aid (act m i))) :=
    fun u => hWd u
  obtain ⟨hx, -⟩ := returns_of_joint hs.ret (sound_closed hs (ladder (K + 1) m, []) _ _ (hd []))
  have h1 : R.frees 1 = true := frees_one hs.ret hx
  exact no_bounded_injection (injective_of_queryJ hs.menu h1 hi hil hp hd) hWl

/-! ## Proposition 29 -/

/-- **Proposition 29** (comparison at a fixed arithmetic endpoint). -/
@[headline] theorem proposition29 : Proposition29 := by
  refine ⟨fun d x w H h => ⟨?_, by simp⟩, fun d hd x => ?_, fun d m hd hm hm2 hC => ?_⟩
  · change elaborate (64 :: w) x.1 x.2 d.vf d.gs = some H
    rw [elaborate_at]
    exact h
  · have hex : ∀ c, ∃ e : Bytes, ∀ H, d.contextualI.decode x c = some H →
        d.closedI.decode x e = some H := by
      intro c
      cases h : d.contextualI.decode x c with
      | none => exact ⟨[], fun H hH => by cases hH⟩
      | some H =>
        obtain ⟨hT, hs, hp⟩ := contextual_erasure hd h
        obtain ⟨q, hq⟩ := hd.base hs hp hT
        exact ⟨baseWord H q, fun H' hH' => by cases hH'; exact decode_baseWord hs hp hq⟩
    choose E hE using hex
    refine ⟨fun n => (bytesUpTo n).toFinset.sup fun c => (E c).length, fun n n' hnn' => ?_,
      fun c H h => ⟨E c, hE c H h, ?_⟩⟩
    · refine Finset.sup_mono fun c hc => ?_
      simp only [List.mem_toFinset] at hc ⊢
      exact mem_bytesUpTo _ _ (le_trans (length_le_of_mem_bytesUpTo hc) hnn')
    · exact Finset.le_sup (f := fun c => (E c).length)
        (List.mem_toFinset.2 (mem_bytesUpTo _ _ le_rfl))
  · obtain ⟨-, -, -, -, -, -, -, -, -, h1⟩ := hd.wf
    obtain ⟨K, pw, h27⟩ := theorem27 d m hd hm hC
    refine ⟨K, fun k hk i hi hil ⟨ρ, hρ⟩ => ?_⟩
    have hP := validid_P hm
    have hg : ∀ u, good m i k (combText b!"P" k (act m i) (dflt m) u) = true := fun u => by
      rw [act_eq hi hil.le, dflt_eq_getLast hm]
      exact good_combText hm hP hi hil k u
    have hex : ∀ u, ∃ e, decode e d.vf d.gs false = some (queryJ d.retLoc
        (ladder k m, combText b!"P" k (act m i) (dflt m) u) (Installed.aid (act m i))) ∧
        e.length ≤ ρ (b!"dadb@" ++ pw i).length := fun u =>
      hρ _ _ (hg u) ((h27 k hk).1 i _ hi hil (hg u)).1
    choose E hEd hEl using hex
    exact no_bounded_injection (injective_of_queryJ hm h1 hi hil hP hEd) hEl

end CDEBot.Lob
