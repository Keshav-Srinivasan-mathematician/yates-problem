import Yates.Batch

/-!
# Bounding total computations

Uniform bounds along a condition. Either divergence on one
input has room on a tail, or the finite convergence certificates
can be found on disjoint intervals by total computable searches.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset Pull.dPull Bl.dBl
open Club

variable {a : Club} {n r s t i j k m : ℕ} {X Y Z : Bl} {h u v w : Word}
    {S T U : WS} {I : Type} [D I]
variable {A : Grid a} {P Q' : Set RealN} {x y : RealN}

def Never (e : Prog) (i : ℕ) (x : RealN) := ∀ k, ans e i (pref x k) = 0

theorem EC.never (e : Prog) (i : ℕ) : EC {x | Never e i x} :=
  ⟨fun w => ans e i w = 0,by fun_prop,fun _ => Iff.rfl⟩

namespace Approx

def Halt (A : Approx P) (e : Prog) (i t : ℕ) (X : Bl) (m : ℕ) : Prop :=
  t ≤ m ∧ All (A.level m) (fun w => IfP (w.take t ∈ X.E) (ans e i w ≠ 0))

@[fun_prop] theorem haltC (A : Approx P) (e : Prog) {i t m : I → ℕ} {X : I → Bl}
    (hi : C i) (ht : C t) (hX : C X) (hm : C m) :
    C fun z => A.Halt e (i z) (t z) (X z) (m z) := by unfold Halt; fun_prop

variable {B : Approx P} {e : Prog}

theorem Halt.correct (h : B.Halt e i t X m) (p : x ∈ P) (u : pref x t ∈ X.E) :
    ans e i (pref x m) ≠ 0 := h.2 _ (B.path p m) (by rwa [take_pref x h.1])

theorem halt_of (B : Approx P) (e : Prog)
    (h : ∀ x ∈ P, pref x t ∈ X.E → ¬ Never e i x) : ∃ m, B.Halt e i t X m := by
  by_contra! bad
  have p (j : ℕ) : ∃ w ∈ B.level (max t j), w.take t ∈ X.E ∧ ans e i w = 0 := by
    by_contra! q
    exact bad (max t j) ⟨le_max_left _ _,q⟩
  choose w hw s f using p
  obtain ⟨x,hx,g⟩ := B.compact' hw (fun _ => le_max_right _ _)
  have b (j) : t ≤ (w j).length ∧ j ≤ (w j).length := by rw [B.len (hw j)];omega
  apply h _ hx
  · obtain ⟨j,a⟩ := (g t).exists
    rw [← a,pref_pad_of_le (b j).1]; exact s j
  · intro k
    obtain ⟨j,u,v⟩ := ((late k).and (g k)).exists
    rw [← v,pref_pad_of_le (u.trans (b j).2)]
    by_contra r
    exact r ((ans_mono r).symm.trans (f j))

end Approx

theorem bounding : Bounding := by
  intro a D e
  by_cases p : ∃ i n, Room (D.P ∩ {x | Never e i x}) (D.grid.tail n)
  · obtain ⟨i,n,h⟩ := p
    exact ⟨(D.tail n).cut (EC.never e i) h,fun _ x => x.1,fun _ x => .inl ⟨i,x.2⟩⟩
  push_neg at p
  obtain ⟨B⟩ := D.levels
  let test : BatchTest := fun z => B.Halt e z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have c : C test := by unfold test; fun_prop
  have g (i j : ℕ) : ∃ r t X b, j+1 < r ∧ Demand D.grid r t X ∧ test (i,r,t,X,b) := by
    obtain ⟨r,t,X,h,v⟩ := not_room.mp (p i (j+2))
    have l := h.of_refines (D.grid.tail_refines _)
    have d (x) (hx : x ∈ D.P) (u : pref x t ∈ X.E) : ¬ Never e i x :=
      fun z => v x ⟨hx,z⟩ u
    obtain ⟨m,a⟩ := B.halt_of e d
    exact ⟨_,_,_,m,h.int.left.1,l,a⟩
  obtain ⟨E,h,m,u,_,b,l⟩ := D.batch c g
  refine ⟨E,h,fun x hx => .inr ⟨u,b,?_⟩⟩
  intro i
  obtain ⟨t,X,_,a,q⟩ := (l i).2
  exact Approx.Halt.correct (B:=B) (e:=e) (i:=i) (m:=u i) (t:=t) (X:=X) a (h hx) (q x hx)

end Yates
