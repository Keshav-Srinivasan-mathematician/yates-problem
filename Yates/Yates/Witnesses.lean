import Yates.Prepared

/-!
# Uniform witnesses for the two density statements

A successful bound, or a single input witnessing partiality, suffices
to decide totality. For separation we retain the two computable functions
provided by the batch construction.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR J₁ J₂ dList dFinset Pull.dPull Bl.dBl
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
  {I A : Type} [Named I] [Named A]
  {X Y Z : Type} [D X] [D Y] [D Z]
attribute [local irreducible] GuideCode.club Full.eval Full.tt
open GuideCode

variable {a : Club} {P Q' : Set RealN} {r : ℕ} {p : Table}

abbrev BoundData := ℕ × Full

def Bounds (j : ℕ) (P : Set RealN) (v : BoundData) :=
  (v.1 = 0 ∧ ∀ x ∈ P, ∀ i, Stops x j i (v.2.eval i)) ∨
  (v.1 ≠ 0 ∧ ∀ x ∈ P, Never (progAt j) (v.1-1) x)

namespace Bounds
variable {v : BoundData}

theorem mono (b : Bounds j P v) (h : Q' ⊆ P) : Bounds j Q' v :=
  b.imp (fun r => ⟨r.1,fun x t => r.2 x (h t)⟩) (fun r => ⟨r.1,fun x t => r.2 x (h t)⟩)

theorem settled (b : Bounds j P v) (h : x ∈ P) : Settled (progAt j) x :=
  b.elim (fun r => .inr ⟨_,Full.evalC _,r.2 x h⟩) (fun r => .inl ⟨_,r.2 x h⟩)

theorem total (b : Bounds j P v) (h : x ∈ P) : TotalAt x j ↔ v.1 = 0 := by
  rcases b with ⟨u,c⟩|⟨u,c⟩
  · exact ⟨fun _ => u,fun _ i => ⟨_,c x h i⟩⟩
  · refine ⟨fun g => ?_,fun f => (u f).elim⟩
    obtain ⟨s,t⟩ := g (v.1-1)
    exact (t (c x h s)).elim

theorem exists_sub (D : Cond a) (j : ℕ) :
    ∃ E : Cond a, E.P ⊆ D.P ∧ ∃ v, Bounds j E.P v := by
  by_cases p : ∃ i n, Room (D.P ∩ {x | Never (progAt j) i x}) (D.grid.tail n)
  · obtain ⟨i,n,h⟩ := p
    exact ⟨(D.tail n).cut (EC.never (progAt j) i) h,fun _ x => x.1,(i+1,Classical.arbitrary Full),
      .inr ⟨Nat.succ_ne_zero _,fun x hx => hx.2⟩⟩
  push_neg at p
  obtain ⟨B⟩ := D.levels
  let test : BatchTest := fun z => B.Halt (progAt j) z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have c : C test := by unfold test; fun_prop
  have g (i k : ℕ) : ∃ r t X b, k+1 < r ∧ Demand D.grid r t X ∧ test (i,r,t,X,b) := by
    obtain ⟨r,t,X,h,v⟩ := not_room.mp (p i (k+2))
    have l := h.of_refines (D.grid.tail_refines _)
    have d (x) (hx : x ∈ D.P) (u : pref x t ∈ X.E) : ¬ Never (progAt j) i x :=
      fun z => v x ⟨hx,z⟩ u
    obtain ⟨m,a⟩ := B.halt_of (progAt j) d
    exact ⟨_,_,_,m,h.int.left.1,l,a⟩
  obtain ⟨E,h,m,u,_,b,l⟩ := D.batch c g
  obtain ⟨q,y⟩ := Full.complete b
  refine ⟨E,h,(0,q),.inl ⟨rfl,?_⟩⟩
  dsimp only
  rw [y]
  intro x hx i
  obtain ⟨t,X,_,a,q⟩ := (l i).2
  exact Approx.Halt.correct (B:=B) (e:=progAt j) (i:=i) (m:=u i) (t:=t) (X:=X) a (h hx) (q x hx)

end Bounds

abbrev SepData := Full × Full
def Resolves (p : Table) (P : Set RealN) (m u : RealN) :=
  ∀ i, i ≤ m i ∧ ∀ x ∈ P, ∀ y ∈ P,
    pref (p.eval x) (u i) = pref (p.eval y) (u i) →
    ¬Disjoint (V (pref x (m i))) (V (pref y (m i)))

def Separates (p : Table) (P : Set RealN) (v : SepData) :=
  (∀ x ∈ P, p.eval x = v.1.eval) ∨ Resolves p P v.1.eval v.2.eval

theorem Approx.Cert.prefix_good {X : Bl} {B : Approx P} (h : B.Cert p r t X n) (e : r ≤ t) :
    ∀ x ∈ P, pref x t ∈ X.E → ∀ y ∈ P, pref y t ∈ X.E →
      pref (p.eval x) n = pref (p.eval y) n →
      ¬ Disjoint (V (pref x r)) (V (pref y r)) := by
  intro x hx u y hy v eq
  have l : t ≤ Approx.lengthAt p t n := le_max_left _ _
  have d : p.bound n ≤ Approx.lengthAt p t n := by unfold Approx.lengthAt; omega
  have b := h _ (B.path hx _) _ (B.path hy _)
  unfold IfP at b
  rw [take_pref _ l,take_pref _ l,p.segment_pref x d,p.segment_pref y d,eq,
    take_pref _ (e.trans l),take_pref _ (e.trans l)] at b
  exact b ⟨u,v,rfl⟩

namespace Separates
variable {v : SepData}

theorem mono (b : Separates p P v) (h : Q' ⊆ P) : Separates p Q' v := by
  rcases b with b|b
  · exact .inl fun _ r => b _ (h r)
  exact .inr fun i => ⟨(b i).1,fun _ r _ s => (b i).2 _ (h r) _ (h s)⟩

theorem handles {D : Cond a} (b : Separates p D.P v) (h : x ∈ D.P) : Handles p x := by
  rcases b with b|b
  · exact .inl (by rw [b x h]; exact Full.evalC _)
  refine .inr ⟨D.P,h,D.ec,D.legal,fun x hx y hy e => ?_⟩
  apply meet_of_levels (m:=v.1.eval) (fun i => (b i).1) (D.legal _ hx).1
  intro i
  exact (b i).2 _ hx _ hy (by rw [e])

theorem exists_sub (F : Cond a) (p : Table) :
    ∃ E : Cond a, E.P ⊆ F.P ∧ ∃ v, Separates p.bits E.P v := by
  by_cases e : ConstantOnSub F p.bits
  · obtain ⟨E,u,w,c,h⟩ := e
    obtain ⟨q,b⟩ := Full.complete c
    exact ⟨E,u,(q,q),.inl (fun x hx => (h x hx).trans b.symm)⟩
  obtain ⟨B⟩ := F.levels
  let test : BatchTest := fun z => B.Cert p.bits z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hp : C test := by unfold test; fun_prop
  have available (i j : ℕ) : ∃ r t X b, j+1 < r ∧ Demand F.grid r t X ∧ test (i,r,t,X,b) := by
    obtain ⟨r,h,u⟩ := F.grid.plentiful (j+2)
    obtain ⟨t,X,d,g⟩ := good_block p.binary e u
    obtain ⟨b,s⟩ := B.certify d.int.le g
    exact ⟨r,t,X,b,h,d,s⟩
  obtain ⟨E,h,m,u,cm,cu,k⟩ := F.batch hp available
  obtain ⟨q,bq⟩ := Full.complete cm
  obtain ⟨r,br⟩ := Full.complete cu
  refine ⟨E,h,(q,r),.inr ?_⟩
  dsimp only [Resolves]
  rw [bq,br]
  refine fun i => ⟨(k i).1,fun x hx y hy eq => ?_⟩
  obtain ⟨t,X,d,v,b⟩ := (k i).2
  have c : B.Cert p.bits (m i) t X (u i) := v
  exact c.prefix_good d.int.le x (h hx) (b _ hx) y (h hy) (b _ hy) eq

end Separates
end Yates
