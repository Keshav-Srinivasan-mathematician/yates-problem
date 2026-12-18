import Mathlib.Computability.TuringDegree

set_option autoImplicit false
open Classical

namespace Audit

/-- Ordinary set reducibility via total zero-one characteristic functions. -/
def reduces (A B : Set ℕ) : Prop :=
  TuringReducible (fun n => Part.some (if n ∈ A then 1 else 0))
    (fun n => Part.some (if n ∈ B then 1 else 0))

/-- A noncomputable set of minimal degree such that no strictly higher
degree has exactly its lower cone as the set of strict predecessors. -/
def statement : Prop :=
  ∃ A : Set ℕ, ¬ reduces A ∅ ∧
    (∀ X, reduces X A → reduces X ∅ ∨ reduces A X) ∧
    ¬ ∃ B, reduces A B ∧ ¬ reduces B A ∧
      ∀ X, reduces X B → ¬ reduces B X → reduces X A

/-- A jump is represented by a greatest degree of a c.e. domain relative
to the given set. Any set representative of that greatest degree works. -/
def jumpOf (A B : Set ℕ) : Prop :=
  (∃ f : ℕ →. ℕ, TuringReducible f (fun n => Part.some (if n ∈ A then 1 else 0)) ∧
     reduces {n | (f n).Dom} B ∧ reduces B {n | (f n).Dom}) ∧
  ∀ f : ℕ →. ℕ, TuringReducible f (fun n => Part.some (if n ∈ A then 1 else 0)) →
    reduces {n | (f n).Dom} B

def isJoin (A B C : Set ℕ) : Prop :=
  reduces A C ∧ reduces B C ∧ ∀ D, reduces A D → reduces B D → reduces C D

/-- Fully expanded with respect to the project. Read U and V as the
first and second jumps of the empty set, and W as the jump of A. -/
def stronger : Prop :=
  (∀ A, ∃ B, jumpOf A B) ∧
  ∀ U V D, jumpOf ∅ U → jumpOf U V → reduces V D →
    ∃ A W : Set ℕ,
      (¬ reduces A ∅ ∧ ∀ X, reduces X A → reduces X ∅ ∨ reduces A X) ∧
      (¬ ∃ B, reduces A B ∧ ¬ reduces B A ∧
        ∀ X, reduces X B → ¬ reduces B X → reduces X A) ∧
      (∀ f : ℕ → ℕ, TuringReducible (fun n => Part.some (f n))
          (fun n => Part.some (if n ∈ A then 1 else 0)) →
        ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, f n ≤ g n) ∧
      (∀ B, reduces A B → ¬ reduces B A →
        ∃ C, reduces C B ∧ ¬ reduces B C ∧ isJoin A C B) ∧
      jumpOf A W ∧ jumpOf W D ∧ isJoin A V D

end Audit
