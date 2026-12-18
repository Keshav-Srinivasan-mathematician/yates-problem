import Yates.Separate
import Mathlib.Order.Atoms

/-!
# The ordinary Turing degrees

Mathlib's `TuringDegree` allows partial oracle functions. We take its
suborder of degrees of characteristic functions. Every total function
represents an element of this suborder, using the set coding its graph.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R

variable {x y z : RealN} {A B : Set ℕ}

def chi (A : Set ℕ) (i : ℕ) : ℕ := if i ∈ A then 1 else 0

def setClass (A : Set ℕ) : TuringDegree :=
  toAntisymmetrization TuringReducible (tot (chi A))

abbrev Degree := ↥(Set.range setClass)

def setDegree (A : Set ℕ) : Degree := ⟨setClass A,A,rfl⟩

def degree (x : RealN) : Degree :=
  ⟨toAntisymmetrization TuringReducible (tot x),by
    let A := {n : ℕ | x n.unpair.1 = n.unpair.2}
    have c : chi A = graph x := by funext n; simp [chi,A,graph,mux]
    refine ⟨A,?_⟩
    unfold setClass; rw [c]
    apply le_antisymm
    · exact graph_tr x
    · exact tr_graph x⟩

theorem setDegree_eq (A : Set ℕ) : setDegree A = degree (chi A) := rfl

theorem setDegree_surjective : Function.Surjective setDegree := by
  rintro ⟨_,A,rfl⟩
  exact ⟨A,rfl⟩

theorem degree_surjective : Function.Surjective degree := by
  intro a
  obtain ⟨A,rfl⟩ := setDegree_surjective a
  exact ⟨chi A,rfl⟩

theorem degree_le : degree x ≤ degree y ↔ x ≼ₜ y := Iff.rfl

theorem degree_lt : degree x < degree y ↔ Strict x y := by
  rw [lt_iff_le_not_ge,degree_le,degree_le]; rfl

theorem setDegree_le : setDegree A ≤ setDegree B ↔
    TuringReducible (tot (chi A)) (tot (chi B)) := Iff.rfl

instance degreeBot : OrderBot Degree where
  bot := degree Zero
  bot_le a := by
    obtain ⟨x,rfl⟩ := degree_surjective a
    exact degree_le.mpr (R.toTR (C.const 0).rel)

theorem degree_zero : degree Zero = ⊥ := rfl

theorem setDegree_empty : setDegree ∅ = ⊥ := by
  have t : chi ∅ = Zero := by funext n; simp [chi,Zero]
  rw [setDegree_eq,t,degree_zero]

theorem degree_eq_bot : degree x = ⊥ ↔ x ≼ₜ Zero := by
  rw [← le_bot_iff,← degree_zero,degree_le]

theorem degree_atom : IsAtom (degree x) ↔ Minimal x := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun h => a (degree_eq_bot.mpr h),fun y l => ?_⟩
    by_cases q : x ≼ₜ y
    · exact Or.inr q
    · exact Or.inl (degree_eq_bot.mp (b _ (degree_lt.mpr ⟨l,q⟩)))
  · rintro ⟨a,b⟩
    refine ⟨fun h => a (degree_eq_bot.mp h),fun u l => ?_⟩
    obtain ⟨y,rfl⟩ := degree_surjective u
    have g := degree_lt.mp l
    exact degree_eq_bot.mpr ((b y g.1).resolve_right g.2)

def pairReal (x y : RealN) : RealN := fun n => Nat.pair (x n) (y n)

theorem pairReal_le : pairReal x y ≼ₜ z ↔ x ≼ₜ z ∧ y ≼ₜ z := by
  constructor
  · intro h
    have l : C (fun i : ℕ => i.unpair.1) := by fun_prop
    have r : C (fun i : ℕ => i.unpair.2) := by fun_prop
    have b := (R.oracle _).trans h
    constructor
    · apply R.toTR; exact (l.compR b).of_eq (by simp [pairReal])
    · apply R.toTR; exact (r.compR b).of_eq (by simp [pairReal])
  · rintro ⟨l,r⟩
    have a := ((R.oracle _).trans l).pair ((R.oracle _).trans r)
    unfold R at a
    exact a

theorem leastJoin (a b : Degree) :
    ∃ c, a ≤ c ∧ b ≤ c ∧ ∀ d, a ≤ d → b ≤ d → c ≤ d := by
  obtain ⟨x,rfl⟩ := degree_surjective a
  obtain ⟨y,rfl⟩ := degree_surjective b
  have h := pairReal_le.mp (TR.refl (pairReal x y))
  refine ⟨degree (pairReal x y),degree_le.mpr h.1,degree_le.mpr h.2,?_⟩
  intro d p q
  obtain ⟨z,rfl⟩ := degree_surjective d
  exact degree_le.mpr (pairReal_le.mpr ⟨degree_le.mp p,degree_le.mp q⟩)

instance degreeSup : SemilatticeSup Degree where
  sup a b := (leastJoin a b).choose
  le_sup_left a b := (leastJoin a b).choose_spec.1
  le_sup_right a b := (leastJoin a b).choose_spec.2.1
  sup_le a b := (leastJoin a b).choose_spec.2.2

theorem degree_pair (x y : RealN) : degree (pairReal x y) = degree x ⊔ degree y := by
  apply le_antisymm
  · obtain ⟨z,e⟩ := degree_surjective (degree x ⊔ degree y)
    rw [← e]
    exact degree_le.mpr (pairReal_le.mpr ⟨degree_le.mp (by rw [e]; exact le_sup_left),
      degree_le.mp (by rw [e]; exact le_sup_right)⟩)
  · have h := pairReal_le.mp (TR.refl (pairReal x y))
    exact sup_le (degree_le.mpr h.1) (degree_le.mpr h.2)

/-- The pointwise version of computable domination, equivalent to
eventual domination since finitely many values can be hard-coded. -/
def HyperimmuneFree (a : Degree) : Prop :=
  ∀ f : ℕ → ℕ, degree f ≤ a → ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, f n ≤ g n

theorem Target.hyperimmuneFree (h : Target x) : HyperimmuneFree (degree x) := by
  intro f l
  obtain ⟨p,rfl⟩ := h.bound _ (degree_le.mp l)
  let g := fun i => (H (p.useN i)).sup fun w => p.run (i,w)
  have c : C g := by unfold g; fun_prop
  exact ⟨g,c.toComp,fun i => Finset.le_sup (f:=fun w => p.run (i,w)) (h.legal.hist _)⟩

/-- The cupping witness follows a prescribed binary address of degree
strictly above the constructed one. The address can be recovered from
the join by reading off the choices made on the path. -/
theorem Target.cupAt {d : RealN} (h : Target x) (hd : Binary d)
    (e : degree x < degree d) :
    degree (follow x d) < degree d ∧ degree x ⊔ degree (follow x d) = degree d := by
  have a : x ≼ₜ d := degree_le.mp e.le
  have b : degree (follow x d) ≤ degree d := degree_le.mpr (follow_tr a (TR.refl _))
  have u : degree x ⊔ degree (follow x d) = degree d := by
    refine le_antisymm (sup_le e.le b) ?_
    obtain ⟨z,t⟩ := degree_surjective (degree x ⊔ degree (follow x d))
    rw [← t]
    have l : degree x ≤ degree z := by rw [t]; exact le_sup_left
    have r : degree (follow x d) ≤ degree z := by rw [t]; exact le_sup_right
    have q := route_tr (degree_le.mp l) (degree_le.mp r)
    rw [route_follow h.legal.1 hd] at q
    exact degree_le.mpr q
  refine ⟨lt_of_le_not_ge b (fun k => ?_),u⟩
  have c := h.exclude _ (follow_path _ hd) (degree_le.mp (e.le.trans k))
  exact e.not_ge (k.trans (degree_le.mpr c))

def Cupping (a : Degree) : Prop := ∀ b : Degree, a < b → ∃ c < b, a ⊔ c = b

theorem chi_binary (A : Set ℕ) : Binary (chi A) := by
  intro n
  unfold chi
  split <;> decide

theorem Target.cupping (h : Target x) : Cupping (degree x) := by
  intro b e
  obtain ⟨A,rfl⟩ := setDegree_surjective b
  exact ⟨_,h.cupAt (chi_binary A) e⟩

theorem Cupping.noStrongCover {a : Degree} (h : Cupping a) :
    ¬∃ b : Degree, a < b ∧ ∀ c < b, c ≤ a := by
  rintro ⟨b,l,t⟩
  obtain ⟨c,g,e⟩ := h b l
  exact l.ne ((sup_eq_left.mpr (t c g)).symm.trans e)

end Yates
