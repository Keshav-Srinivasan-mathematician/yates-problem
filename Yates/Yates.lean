import Yates.Degrees

/-!
# A minimal Turing degree without a strong minimal cover

* `Yates.main` gives a hyperimmune-free atom with the cupping property.
* `Yates.yates` and `Yates.negative_answer` answer the question in the degree order.
* `Yates.yates_sets` states the conclusion entirely in terms of sets of naturals
  and mathlib's Turing reducibility.

The proof of existence is in `Yates.Separate`. The order on degrees of sets
and its connection to total functions are in `Yates.Degrees`.
-/

set_option autoImplicit false
open Classical
namespace Yates

/-- A minimal hyperimmune-free degree with the cupping property. -/
theorem main :
    ∃ a : Degree, IsAtom a ∧ HyperimmuneFree a ∧ Cupping a := by
  obtain ⟨x,hx⟩ := exists_target
  exact ⟨_,degree_atom.mpr hx.minimal,hx.hyperimmuneFree,hx.cupping⟩

/-- Negative answer to Yates' question in the ordinary Turing degrees. -/
theorem yates :
    ∃ a : Degree, IsAtom a ∧ ¬ ∃ b : Degree, a < b ∧ ∀ c < b, c ≤ a := by
  obtain ⟨a,m,_,c⟩ := main
  exact ⟨a,m,c.noStrongCover⟩

theorem negative_answer :
    ¬ ∀ a : Degree, IsAtom a → ∃ b : Degree, a < b ∧ ∀ c < b, c ≤ a := by
  obtain ⟨a,m,n⟩ := yates
  exact fun h => n (h a m)

/-- The same result using just sets and mathlib's reducibility. The
statement expands both characteristic functions and both strict
inequalities. It does not mention any auxiliary definition of this project. -/
theorem yates_sets :
    let R := fun A B : Set ℕ => TuringReducible
      (fun n => Part.some (if n ∈ A then 1 else 0))
      (fun n => Part.some (if n ∈ B then 1 else 0))
    ∃ A : Set ℕ, ¬ R A ∅ ∧
      (∀ C : Set ℕ, R C A → R C ∅ ∨ R A C) ∧
      ¬ ∃ B : Set ℕ, R A B ∧ ¬ R B A ∧
        ∀ C : Set ℕ, R C B → ¬ R B C → R C A := by
  obtain ⟨a,m,q⟩ := yates
  obtain ⟨A,rfl⟩ := setDegree_surjective a
  refine ⟨A,?_,?_,?_⟩
  · intro t
    have l : setDegree A ≤ setDegree ∅ := setDegree_le.mpr t
    rw [setDegree_empty] at l
    exact m.1 (le_bot_iff.mp l)
  · intro C h
    rcases (setDegree_le.mpr h).eq_or_lt with e|e
    · exact Or.inr (setDegree_le.mp e.ge)
    · exact Or.inl (setDegree_le.mp (by rw [setDegree_empty,m.2 _ e]))
  · rintro ⟨B,h,k,u⟩
    apply q
    refine ⟨setDegree B,lt_of_le_not_ge (setDegree_le.mpr h)
      (fun g => k (setDegree_le.mp g)),?_⟩
    intro c l
    obtain ⟨C,rfl⟩ := setDegree_surjective c
    exact setDegree_le.mpr (u C (setDegree_le.mp l.le) (fun b => l.not_ge (setDegree_le.mpr b)))

end Yates
