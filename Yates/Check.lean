import Yates

/-! Proof entry points and axiom audit. Run with `lake env lean Check.lean`. -/

#check Yates.main
#check Yates.yates
#check Yates.negative_answer
#check Yates.yates_sets

#print axioms Yates.exists_target
#print axioms Yates.minimal_without_strong_minimal_cover
#print axioms Yates.main
#print axioms Yates.yates
#print axioms Yates.negative_answer
#print axioms Yates.yates_sets
