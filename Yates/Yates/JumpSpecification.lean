import Yates.Comparability

/-!
# Characterization of the jump without choosing a machine model

The degree of the jump is the greatest degree of a domain of a
partial function recursive in the oracle, in mathlib's sense.
The proof also gives completeness by computable many-one reductions.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

def domSet (f : ℕ →. ℕ) : Set ℕ := {n | (f n).Dom}
def haltSet (x : RealN) : Set ℕ := {n | Halt x n.unpair.1 n.unpair.2}

theorem jump_characteristic (x : RealN) : jump x = chi (haltSet x) := by
  funext n
  by_cases h : Halt x n.unpair.1 n.unpair.2
  · rw [chi,if_pos (show n ∈ haltSet x from h)]
    exact (num_one _).mpr h
  · rw [chi,if_neg (show n ∉ haltSet x from h)]
    exact (num_zero _).mpr h

theorem complete_domain {f : ℕ →. ℕ} (u : TuringReducible f (tot x)) :
    ∃ g : RealN, Computable g ∧ ∀ i, i ∈ domSet f ↔ g i ∈ haltSet x := by
  obtain ⟨p,b⟩ := simulate u
  obtain ⟨d,_,a⟩ := compile (f:=fun _ i w => p.val (i,w)) (by fun_prop)
  have c : C fun i => Nat.pair (d 0) i := by fun_prop
  refine ⟨_,c.toComp,fun i => ?_⟩
  simp only [haltSet,Set.mem_setOf_eq,Nat.unpair_pair,halt_iff,a,Part.mem_some_iff,
    exists_eq_left]
  constructor
  · intro h
    obtain ⟨k,t⟩ := ((b i).2 _ (Part.get_mem (show (f i).Dom from h))).exists
    exact ⟨k,by dsimp only at t; rw [t]; omega⟩
  · rintro ⟨k,t⟩
    exact ((b i).1 k (p.val (i,pref x k)-1) (by dsimp only; omega)).1

theorem jump_domain (x : RealN) :
    ∃ f : ℕ →. ℕ, TuringReducible f (tot x) ∧ domSet f = haltSet x := by
  let a (n : ℕ) := num (¬ Stops x n.unpair.1.unpair.1 n.unpair.1.unpair.2 n.unpair.2)
  have c : C fun i : ℕ => (i.unpair.1.unpair,i.unpair.2) := by fun_prop
  have h : a ≼ₜ x := (C.numC.compR ((stopsR x).comp c.rel).not).toTR
  unfold TR at h
  let f (n : ℕ) := Nat.rfind fun s => (fun m => m = 0) <$> tot a (Nat.pair n s)
  refine ⟨f,RecursiveIn.rfind h,Set.ext fun n => ?_⟩
  have z (s : ℕ) : a (Nat.pair n s) = 0 ↔ Stops x n.unpair.1 n.unpair.2 s := by
    simp [a]
  change (f n).Dom ↔ Halt x n.unpair.1 n.unpair.2
  constructor
  · intro t
    have q := Part.get_mem t
    unfold f at q
    rw [Nat.mem_rfind] at q
    exact ⟨_,(z _).mp (by simpa [tot] using q.1)⟩
  · intro h
    have r : Nat.find h ∈ f n := by
      unfold f
      rw [Nat.mem_rfind]
      constructor
      · simpa [tot] using (z _).mpr (Nat.find_spec h)
      · intro s t
        simpa [tot] using mt (z s).mp (Nat.find_min h t)
    exact r.1

theorem domain_le_jump {f : ℕ →. ℕ} (u : TuringReducible f (tot x)) :
    setDegree (domSet f) ≤ degree (jump x) := by
  obtain ⟨g,c,t⟩ := complete_domain u
  have q : C g := by unfold C; exact c
  rw [jump_characteristic,setDegree_eq,degree_le]
  refine ((R.oracle (chi (haltSet x))).comp q.rel).of_eq (g:=chi (domSet f)) ?_ |>.toTR
  intro i
  by_cases h : i ∈ domSet f
  · simp [chi,h,(t i).mp h]
  · simp [chi,h,mt (t i).mpr h]

/-- Every set representative of the starting degree gives the same maximum. -/
def GreatestDomain (a b : Degree) :=
  ∀ A : Set ℕ, setDegree A = a →
    (∃ f : ℕ →. ℕ, TuringReducible f (tot (chi A)) ∧ setDegree (domSet f) = b) ∧
    ∀ f : ℕ →. ℕ, TuringReducible f (tot (chi A)) → setDegree (domSet f) ≤ b

theorem degreeJump_spec (a : Degree) : GreatestDomain a (degreeJump a) := by
  rintro A rfl
  rw [setDegree_eq,degreeJump_eq]
  obtain ⟨f,t,v⟩ := jump_domain (chi A)
  exact ⟨⟨f,t,by rw [v,jump_characteristic,setDegree_eq]⟩,fun _ g => domain_le_jump g⟩

theorem greatestDomain_iff {a b : Degree} : GreatestDomain a b ↔ b = degreeJump a := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ degreeJump_spec a⟩
  obtain ⟨A,rfl⟩ := setDegree_surjective a
  obtain ⟨⟨f,c,t⟩,m⟩ := h A rfl
  obtain ⟨⟨g,d,v⟩,n⟩ := degreeJump_spec _ A rfl
  exact le_antisymm (t ▸ n _ c) (v ▸ m _ d)

end Yates
