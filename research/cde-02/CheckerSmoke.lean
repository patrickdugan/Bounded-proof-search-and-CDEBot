import CDEBot

/-! Candidate upstream comparison-fragment smoke tests. No fresh Lean replay yet.
    The first theorem directly specializes the upstream comparison lemma to the real verifier.
    Concrete executable tests use a dummy verifier/empty registry; tag 3 does not read either.
    This cannot test quotation nodes or full installation execution. -/
namespace CDE02
open CDEBot.Surface CDEBot.Claims

theorem shared_comparison {a b : ℕ} (h : a < b) :
    decode (cmpWord a b) (CDEBot.Arith.Verifier.verifier false CDEBot.Arith.gsC)
      CDEBot.Arith.gsC false = some (.lt (Term.num a) (Term.num b)) :=
  CDEBot.Lob.decode_cmpWord h

example : decode (cmpWord 0 1) .falsum [] false =
    some (.lt (Term.num 0) (Term.num 1)) := by decide

example : decode (cmpWord 1 0) .falsum [] false = none := by decide

example : decode ((cmpWord 0 1) ++ [48]) .falsum [] false = none := by decide

#print axioms shared_comparison
end CDE02
