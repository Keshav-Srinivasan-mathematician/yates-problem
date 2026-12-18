import Yates
import Yates.Further

/-! Further conclusions and axiom audit. Run with `lake env lean CheckFurther.lean`. -/

#print Yates.ExampleDegree
#check Yates.prescribed_jump
#check Yates.low₂_example
#check Yates.low₂_counterexample
#check Yates.tree_counterexample
#check Yates.antichain
#check Yates.jump_control
#check Yates.degreeJump_spec
#check Yates.complete_domain
#check Yates.SetForm.extended_sets

#print axioms Yates.prescribed_jump
#print axioms Yates.low₂_example
#print axioms Yates.low₂_counterexample
#print axioms Yates.tree_counterexample
#print axioms Yates.antichain
#print axioms Yates.jump_control
#print axioms Yates.degreeJump_spec
#print axioms Yates.complete_domain
#print axioms Yates.SetForm.extended_sets
#print axioms Yates.greatestDomain_iff
#print axioms Yates.Target.path_tt
#print axioms Yates.Target.dense_paths
#print axioms Yates.Target.only_path
#print axioms Yates.Target.avoidance
#print axioms Yates.Target.dnr
#print axioms Yates.Target.fixedPointFree
#print axioms Yates.Target.branch
#print axioms Yates.Target.not_basis
#print axioms Yates.Target.not_perfectly_cone_avoiding
