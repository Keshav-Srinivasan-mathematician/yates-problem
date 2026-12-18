import Yates.SetForm

/-!
# Further conclusions for the same witness

The degree jump is characterized by `degreeJump_spec` in terms of the
domains of partial functions recursive in a set. See also
`SetForm.extended_sets` for the main results on sets without a degree type.

The tree results use Lewis's partial coloring idea in `Yates.PathColor`.
-/

set_option autoImplicit false
noncomputable section
open Classical
namespace Yates

/-- Additional properties, all for the very same minimal degree. -/
structure ExampleDegree (a : Degree) : Prop where
  minimal : IsAtom a
  no_cover : ¬∃ b : Degree, a < b ∧ ∀ c < b, c ≤ a
  dominated : HyperimmuneFree a
  cups : Cupping a
  antichains : ∀ b > a, FullAntichain a b
  diagonal : ∃ f, degree f ≤ a ∧ DNR f
  changes : ∃ f, degree f ≤ a ∧ FPF f
  avoids : ∃ f, degree f ≤ a ∧ ∀ φ, Nat.Partrec φ → ∃ N, ∀ n > N, f n ∉ φ n
  no_basis : ¬Tree.TreeBasis a
  no_avoidance : ¬Tree.PerfectlyConeAvoiding a
  branch : ∀ T, Tree.Perfect T → Tree.deg T ≤ a → ∃ y, Tree.Branch T y ∧ degree y = a

theorem Target.properties {x : RealN} (h : Target x) : ExampleDegree (degree x) :=
  ⟨degree_atom.mpr h.minimal,h.cupping.noStrongCover,h.hyperimmuneFree,h.cupping,
    fun _ => h.antichain,h.dnr,h.fixedPointFree,h.avoidance,h.not_basis,
    h.not_perfectly_cone_avoiding,fun _ => h.branch⟩

/-- Every degree at least zero double jump occurs as both the double jump
of the example and its join with zero double jump. -/
theorem prescribed_jump (d : Degree) (b : degreeJump (degreeJump ⊥) ≤ d) :
    ∃ a, ExampleDegree a ∧ degreeJump (degreeJump a) = d ∧
      a ⊔ degreeJump (degreeJump ⊥) = d := by
  rw [double_zero] at b ⊢
  obtain ⟨x,h,e,r⟩ := jump_control _ b
  exact ⟨_,h.properties,e,r⟩

theorem low₂_example :
    ∃ a, ExampleDegree a ∧ degreeJump (degreeJump a) = degreeJump (degreeJump ⊥) := by
  obtain ⟨a,h,e,_⟩ := prescribed_jump _ le_rfl
  exact ⟨a,h,e⟩

theorem low₂_counterexample :
    ∃ a : Degree, IsAtom a ∧ degreeJump (degreeJump a) = degreeJump (degreeJump ⊥) ∧
      ¬∃ b : Degree, a < b ∧ ∀ c < b, c ≤ a := by
  obtain ⟨a,h,e⟩ := low₂_example
  exact ⟨a,h.minimal,e,h.no_cover⟩

end Yates
