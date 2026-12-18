import Yates

/-!
# A finite-oracle formulation of Yates' question

This optional check uses the core proof. From the project directory run
`lake env lean ../YatesOracle.lean` when this file is one directory up.

A program is a total, ordinarily computable map on (input, finite oracle string).
Zero means "wait for more information". A positive value encodes the output
plus one and must persist on longer strings. The string length can bound
both running time and oracle use.

The main proposition below uses only sets, ordinary computability and finite
lists. The equivalence proof connects this formulation to mathlib's relation
on characteristic functions. In particular, the alternate formulation does
not use the project's type of degrees.
-/

set_option autoImplicit false
open Classical

namespace FiniteOracle

/-- On the true prefixes supplied by B the machine eventually gives the
right answer for every input. On all strings each answer is irrevocable. -/
def Reads (A B : Set ℕ) : Prop :=
  ∃ p : ℕ × List ℕ → ℕ, Computable p ∧
    (∀ (n : ℕ) (w : List ℕ) (k : ℕ),
      p (n, w.take k) ≠ 0 → p (n, w) = p (n, w.take k)) ∧
    ∀ n : ℕ, ∃ s : ℕ,
      p (n, (List.range s).map fun i => if i ∈ B then 1 else 0) =
        (if n ∈ A then 1 else 0) + 1

/-- A minimal set degree without a strong minimal cover. -/
def Statement : Prop :=
  ∃ A : Set ℕ, ¬ Reads A ∅ ∧
    (∀ X, Reads X A → Reads X ∅ ∨ Reads A X) ∧
    ¬ ∃ B, Reads A B ∧ ¬ Reads B A ∧
      ∀ X, Reads X B → ¬ Reads B X → Reads X A

open Yates

private theorem comp_iff {f : ℕ × List ℕ → ℕ} : C f ↔ Computable f := by
  have enc : Computable (fun q : ℕ × List ℕ => num q) := by
    have p : Computable (fun q : ℕ × List ℕ => Nat.pair q.1 (Encodable.encode q.2)) :=
      Primrec₂.natPair.to_comp.comp Computable.fst (Computable.encode.comp Computable.snd)
    refine p.of_eq fun q => ?_
    change Nat.pair q.1 (Encodable.encode q.2) = num (q.1,q.2)
    rw [num_pair, num_list]
    simp [show num (X:=ℕ) = id from rfl]
  have dec : Computable (fun n : ℕ => readN (X:=ℕ × List ℕ) n) := by
    have p := (Computable.fst.comp Computable.unpair).pair
      (compNList.comp (Computable.snd.comp Computable.unpair))
    refine p.of_eq fun n => ?_
    change (n.unpair.1,nlist n.unpair.2) =
      (n.unpair.1,(nlist n.unpair.2).map (readN (X:=ℕ)))
    simp [show readN (X:=ℕ) = id from rfl]
  constructor
  · exact fun h => (h.run.comp enc).of_eq fun q => by simp
  · exact fun h => h.comp dec

theorem reads_iff (A B : Set ℕ) : Reads A B ↔
    TuringReducible (fun n => Part.some (if n ∈ A then 1 else 0))
      (fun n => Part.some (if n ∈ B then 1 else 0)) := by
  change Reads A B ↔ TR (chi A) (chi B)
  constructor
  · rintro ⟨p,hp,persist,ok⟩
    let e : Prog := ⟨p,comp_iff.mpr hp⟩
    apply Computes.tr (e:=e)
    intro n
    obtain ⟨s,w⟩ := ok n
    change p (n,pref (chi B) s) = chi A n + 1 at w
    have a : Found e n (pref (chi B) s) :=
      ⟨s,by simp,by rw [take_pref _ le_rfl]; change p _ ≠ 0; rw [w]; simp⟩
    obtain ⟨k,_,r,h⟩ := ans_of a
    have t : p (n,(pref (chi B) s).take k) ≠ 0 := by rw [r] at h; exact h
    exact ⟨s,r.trans ((persist n _ _ t).symm.trans w)⟩
  · intro h
    obtain ⟨e,c⟩ := h.program
    have a : C (fun q : ℕ × List ℕ => ans e q.1 q.2) := by fun_prop
    exact ⟨_,comp_iff.mp a,fun _ _ _ k => ans_mono k,c⟩

theorem counterexample : Statement := by
  unfold Statement
  simp only [reads_iff]
  exact Yates.yates_sets

/-- Ordinary computability is equivalent to reading with an empty oracle. -/
theorem computable_iff (A : Set ℕ) :
    Computable (fun n : ℕ => if n ∈ A then (1 : ℕ) else 0) ↔ Reads A ∅ := by
  rw [reads_iff]
  change Computable (chi A) ↔ TR (chi A) (chi ∅)
  rw [show chi ∅ = Yates.Zero by funext n; simp [chi, Yates.Zero], TR.bottom_iff]
  exact Iff.rfl

private theorem order (A B : Set ℕ) : Reads A B ↔ setDegree A ≤ setDegree B :=
  (reads_iff A B).trans setDegree_le.symm

private theorem zero (A : Set ℕ) :
    Computable (fun n : ℕ => if n ∈ A then (1 : ℕ) else 0) ↔ setDegree A ≤ ⊥ := by
  rw [computable_iff, order, setDegree_empty]

/-- A positive witness for every proposed cover. The set X is strictly below
B and incomparable with A. Every common upper bound of A and X computes B.
Here noncomputability uses just mathlib's ordinary Computable predicate. -/
theorem witnesses :
    ∃ A : Set ℕ, ¬ Computable (fun n : ℕ => if n ∈ A then (1 : ℕ) else 0) ∧
      (∀ X, Reads X A →
        Computable (fun n : ℕ => if n ∈ X then (1 : ℕ) else 0) ∨ Reads A X) ∧
      ∀ B, Reads A B → ¬ Reads B A →
        ∃ X, Reads X B ∧ ¬ Reads B X ∧ ¬ Reads X A ∧ ¬ Reads A X ∧
          ∀ Z, Reads A Z → Reads X Z → Reads B Z := by
  simp only [zero, order]
  obtain ⟨a,m,_,cups⟩ := Yates.main
  obtain ⟨A,rfl⟩ := setDegree_surjective a
  refine ⟨A,fun p => m.1 (le_bot_iff.mp p),?_,?_⟩
  · intro X h
    rcases h.eq_or_lt with e|e
    · exact Or.inr e.ge
    · exact Or.inl (m.2 _ e).le
  · intro B hab hba
    obtain ⟨c,hc,t⟩ := cups _ (lt_of_le_not_ge hab hba)
    obtain ⟨X,rfl⟩ := setDegree_surjective c
    refine ⟨X,hc.le,hc.not_ge,?_,?_,fun _ p q => t.ge.trans (sup_le p q)⟩
    · exact fun k => hba (t.ge.trans (sup_le le_rfl k))
    · exact fun k => hc.not_ge (t.ge.trans (sup_le k le_rfl))

#check FiniteOracle.witnesses
#print axioms FiniteOracle.reads_iff
#print axioms FiniteOracle.computable_iff
#print axioms FiniteOracle.witnesses
#print axioms FiniteOracle.counterexample

end FiniteOracle
