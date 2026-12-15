import CDEBot.Statements.Surface.Checker

open CDEBot CDEBot.Surface
namespace CDEFinal

/- Histories have the latest formula at the head. Membership abstracts an
   in-range reference to an earlier line. No rule for a local hypothesis. -/
inductive Step (past : List Formula) : Formula → Prop
  | ax {k args f} : scheme k args = some f → Step past f
  | mp {p q} : Formula.imp p q ∈ past → p ∈ past → Step past q
  | gen {p} (i : ℕ) : p ∈ past → Step past (p.general i)

inductive Checked : List Formula → Prop
  | nil : Checked []
  | push {past f} : Checked past → f.ordinary = true → Step past f → Checked (f :: past)

def share : List Formula → List Formula
  | [] => []
  | f :: past =>
    let kept := share past
    if f ∈ kept then kept else f :: kept

theorem retained (p : Formula) (past : List Formula) : p ∈ share past ↔ p ∈ past := by
  induction past with
  | nil => simp [share]
  | cons f xs ih =>
    rw [share]
    split <;> simp only [List.mem_cons, ih]
    grind

theorem redirect {xs ys : List Formula} {p : Formula}
    (e : ∀ f, f ∈ xs → f ∈ ys) (h : Step xs p) : Step ys p := by
  cases h with
  | ax a => exact .ax a
  | mp a b => exact .mp (e _ a) (e _ b)
  | gen i a => exact .gen i (e _ a)

theorem shareChecked {xs : List Formula} (h : Checked xs) : Checked (share xs) := by
  induction h with
  | nil => exact .nil
  | push hc ho hs ih =>
    rw [share]
    split
    · exact ih
    · exact .push ih ho (redirect (fun f => (retained f _).mpr) hs)

theorem endAtFirst {xs : List Formula} {goal : Formula} (h : Checked xs) (hg : goal ∈ xs) :
    ∃ past, Checked (goal :: past) ∧ goal ∉ past ∧ (goal :: past) <:+ share xs := by
  induction h with
  | nil => simp at hg
  | @push xs f hc ho hs ih =>
    rw [share]
    by_cases hm : goal ∈ xs
    · obtain ⟨ys,ok,fresh,suff⟩ := ih hm
      refine ⟨ys,ok,fresh,?_⟩
      split
      · exact suff
      · obtain ⟨t, e⟩ := suff
        exact ⟨f :: t, by rw [List.cons_append,e]⟩
    · have e : goal = f := (List.mem_cons.mp hg).resolve_right hm
      subst f
      have absent := mt (retained goal xs).mp hm
      rw [ite_eq_right absent]
      exact ⟨_, .push (shareChecked hc) ho (redirect (fun p => (retained p _).mpr) hs),
        absent, List.suffix_refl _⟩

/- The variable-free, binder-free template grammar. Hole sorts are explicit.
   Interpretation is partial on wrong sorts or missing arguments. -/
inductive TT where
  | hole (j : ℕ)
  | zero
  | succ (t : TT)
  | add (s t : TT)
  | mul (s t : TT)

inductive FF where
  | hole (j : ℕ)
  | bot
  | eq (a b : TT)
  | imp (p q : FF)

def TT.raw : TT → Term
  | .hole j => .param j
  | .zero => .zero
  | .succ t => .succ t.raw
  | .add a b => .add a.raw b.raw
  | .mul a b => .mul a.raw b.raw

def FF.raw : FF → Formula
  | .hole j => .param j
  | .bot => .falsum
  | .eq a b => .eq a.raw b.raw
  | .imp p q => .imp p.raw q.raw

inductive FillT (a : List Syn) : TT → Term → Prop
  | hole {j t} : a[j]? = some (.inl t) → FillT a (.hole j) t
  | zero : FillT a .zero .zero
  | succ {p t} : FillT a p t → FillT a (.succ p) (.succ t)
  | add {p q t u} : FillT a p t → FillT a q u → FillT a (.add p q) (.add t u)
  | mul {p q t u} : FillT a p t → FillT a q u → FillT a (.mul p q) (.mul t u)

inductive FillF (a : List Syn) : FF → Formula → Prop
  | hole {j p} : a[j]? = some (.inr p) → FillF a (.hole j) p
  | bot : FillF a .bot .falsum
  | eq {p q t u} : FillT a p t → FillT a q u → FillF a (.eq p q) (.eq t u)
  | imp {p q r s} : FillF a p r → FillF a q s → FillF a (.imp p q) (.imp r s)

theorem shiftT (t : Term) (d : ℕ) : t.shift 0 d = t := by
  induction t <;> simp_all [Term.shift, Term.bind]

theorem shiftF (f : Formula) (d : ℕ) : f.shift 0 d = f := by
  have h (t : Term) (n : ℕ) :
      t.bind (fun i => if n ≤ i then .var (i+0) else .var i) Term.param = t := shiftT t n
  induction f generalizing d <;> simp_all [Formula.shift, Formula.bind]

theorem termExpansion {a t u} (h : FillT a t u) (d : ℕ) :
    (t.raw.shift d 0).plug a = u := by
  induction h <;> simp_all [TT.raw, Term.plug, Term.shift, Term.bind]
  rename_i j x _
  simpa [Term.shift] using shiftT x 0

theorem formulaExpansion {a t u} (h : FillF a t u) (d : ℕ) :
    (t.raw.shift d 0).plug a = u := by
  induction h with
  | @hole j p e =>
    simp [FF.raw, Formula.shift, Formula.plug, Formula.bind,e]
    simpa [Formula.shift] using shiftF p 0
  | bot => rfl
  | eq x y => exact congrArg₂ Formula.eq (termExpansion x d) (termExpansion y d)
  | imp _ _ ih ik => exact congrArg₂ Formula.imp ih ik

theorem readerFormula {w : Bytes} {ds : List Decl} {params sig : Bytes} {p q r j d fuel : ℕ}
    {t : FF} {a : List Syn} {u : Formula}
    (tag : w[p]? = some 126) (index : Wire.numField w (p+1) = some (q,j))
    (decl : ds[j]? = some ⟨70,sig,.inr t.raw⟩)
    (args : Reader.readArgs w ds params fuel q d sig = some (r,a)) (h : FillF a t u) :
    Reader.readFormula w ds params (fuel+1) p d = some (r,u) := by
  rw [Reader.readFormula]
  simp [tag,index,decl,args,formulaExpansion h d]

theorem readerTerm {w : Bytes} {ds : List Decl} {params sig : Bytes} {p q r j d fuel : ℕ}
    {t : TT} {a : List Syn} {u : Term}
    (tag : w[p]? = some 126) (index : Wire.numField w (p+1) = some (q,j))
    (decl : ds[j]? = some ⟨84,sig,.inl t.raw⟩)
    (args : Reader.readArgs w ds params fuel q d sig = some (r,a)) (h : FillT a t u) :
    Reader.readTerm w ds params (fuel+1) p d = some (r,u) := by
  rw [Reader.readTerm]
  simp [tag,index,decl,args,termExpansion h d]

#audit_axioms retained
#audit_axioms redirect
#audit_axioms shareChecked
#audit_axioms endAtFirst
#audit_axioms shiftT
#audit_axioms shiftF
#audit_axioms termExpansion
#audit_axioms formulaExpansion
#audit_axioms readerFormula
#audit_axioms readerTerm
end CDEFinal
