import Yates.JumpSpecification

/-!
# Restating the results directly on sets of natural numbers

The definitions below use only characteristic functions, reducibility
in mathlib and quantification over sets or functions. In particular no
description of stages or machines occurs in the statement.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Classical
namespace Yates.SetForm

def red (A B : Set ℕ) := TuringReducible (tot (chi A)) (tot (chi B))

def jumpRep (A B : Set ℕ) :=
  (∃ f : ℕ →. ℕ, TuringReducible f (tot (chi A)) ∧ red (domSet f) B ∧ red B (domSet f)) ∧
  ∀ f : ℕ →. ℕ, TuringReducible f (tot (chi A)) → red (domSet f) B

def joinRep (A B C : Set ℕ) :=
  red A C ∧ red B C ∧ ∀ D, red A D → red B D → red C D

def minimalSet (A : Set ℕ) :=
  ¬ red A ∅ ∧ ∀ B, red B A → red B ∅ ∨ red A B

def noCover (A : Set ℕ) :=
  ¬ ∃ B, red A B ∧ ¬ red B A ∧ ∀ C, red C B → ¬ red B C → red C A

def dominated (A : Set ℕ) :=
  ∀ f : ℕ → ℕ, TuringReducible (tot f) (tot (chi A)) →
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, f n ≤ g n

def cups (A : Set ℕ) :=
  ∀ B, red A B → ¬ red B A → ∃ C, red C B ∧ ¬ red B C ∧ joinRep A C B

variable {A B C : Set ℕ}

theorem red_iff : red A B ↔ setDegree A ≤ setDegree B := Iff.rfl

theorem jump_iff : jumpRep A B ↔ setDegree B = degreeJump (setDegree A) := by
  obtain ⟨⟨f,t,v⟩,k⟩ := degreeJump_spec _ A rfl
  constructor
  · rintro ⟨⟨g,h,_,q⟩,m⟩
    exact le_antisymm ((red_iff.mp q).trans (k _ h)) (v ▸ red_iff.mp (m _ t))
  · intro e
    have b := v.trans e.symm
    exact ⟨⟨f,t,red_iff.mpr b.le,red_iff.mpr b.ge⟩,
      fun g r => red_iff.mpr ((k g r).trans e.ge)⟩

theorem hasJump (A : Set ℕ) : ∃ B, jumpRep A B := by
  obtain ⟨B,h⟩ := setDegree_surjective (degreeJump (setDegree A))
  exact ⟨_,jump_iff.mpr h⟩

theorem join_iff : joinRep A B C ↔ setDegree A ⊔ setDegree B = setDegree C := by
  constructor
  · rintro ⟨u,v,t⟩
    refine le_antisymm (sup_le (red_iff.mp u) (red_iff.mp v)) ?_
    obtain ⟨D,e⟩ := setDegree_surjective (setDegree A ⊔ setDegree B)
    rw [← e]
    exact red_iff.mp (t D (red_iff.mpr (by rw [e]; exact le_sup_left))
      (red_iff.mpr (by rw [e]; exact le_sup_right)))
  · intro h
    exact ⟨red_iff.mpr (le_sup_left.trans h.le),red_iff.mpr (le_sup_right.trans h.le),
      fun _ u v => red_iff.mpr (h.ge.trans (sup_le (red_iff.mp u) (red_iff.mp v)))⟩

theorem to_sets (m : IsAtom (setDegree A)) (u : HyperimmuneFree (setDegree A))
    (c : Cupping (setDegree A)) : minimalSet A ∧ noCover A ∧ dominated A ∧ cups A := by
  refine ⟨⟨?_,?_⟩,?_,fun f t => u f t,?_⟩
  · intro h
    have b := red_iff.mp h
    rw [setDegree_empty] at b
    exact m.1 (le_bot_iff.mp b)
  · intro B t
    rcases (red_iff.mp t).eq_or_lt with e|e
    · exact .inr (red_iff.mpr e.ge)
    exact .inl (red_iff.mpr (by rw [setDegree_empty,m.2 _ e]))
  · rintro ⟨B,t,n,v⟩
    apply c.noStrongCover
    refine ⟨_,lt_of_le_not_ge (red_iff.mp t) (mt red_iff.mpr n),?_⟩
    intro d l
    obtain ⟨D,rfl⟩ := setDegree_surjective d
    exact red_iff.mp (v _ (red_iff.mpr l.le) (mt red_iff.mp l.not_ge))
  · intro B t n
    obtain ⟨d,l,e⟩ := c _ (lt_of_le_not_ge (red_iff.mp t) (mt red_iff.mpr n))
    obtain ⟨D,rfl⟩ := setDegree_surjective d
    exact ⟨D,red_iff.mpr l.le,mt red_iff.mp l.not_ge,join_iff.mpr e⟩

/-- The upper degree is arbitrary above the double jump of the empty set.
The first clause ensures the hypotheses can be realized. -/
theorem extended_sets :
    (∀ A, ∃ B, jumpRep A B) ∧
    ∀ U V D, jumpRep ∅ U → jumpRep U V → red V D →
      ∃ A W, minimalSet A ∧ noCover A ∧ dominated A ∧ cups A ∧
        jumpRep A W ∧ jumpRep W D ∧ joinRep A V D := by
  refine ⟨hasJump,?_⟩
  intro U V D a b c
  have h : setDegree V = degree J₂ := by
    rw [jump_iff.mp b,jump_iff.mp a,setDegree_empty,double_zero]
  obtain ⟨x,m,e,r⟩ := jump_control _ (h.ge.trans (red_iff.mp c))
  obtain ⟨A,p⟩ := setDegree_surjective (degree x)
  obtain ⟨W,q⟩ := hasJump A
  have g : IsAtom (setDegree A) := by rw [p]; exact degree_atom.mpr m.minimal
  obtain ⟨s,t,v,z⟩ := to_sets g (by rw [p]; exact m.hyperimmuneFree)
    (by rw [p]; exact m.cupping)
  refine ⟨A,W,s,t,v,z,q,jump_iff.mpr ?_,join_iff.mpr ?_⟩
  · rw [jump_iff.mp q,p,e]
  · rw [p,h,r]

end Yates.SetForm
