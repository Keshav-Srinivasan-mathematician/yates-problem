import Yates.Stages

/-!
# Disjoint refinements by computable search

Taking an infinite, computable batch of disjoint refinements
while keeping infinitely many fresh levels.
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

structure Gaps (A : Grid a) where
  start : ℕ → ℕ
  bl : ℕ → Bl
  sc : C start
  bc : C bl
  free : ∀ i, A.Free (start i)
  change : ∀ i, Demand A (start i+1) (start (i+1)) (bl i)

namespace Gaps

attribute [fun_prop] sc bc

variable (d : Gaps A)

theorem step (i : ℕ) : d.start i + 1 < d.start (i+1) := (d.change i).int.lt

theorem mono : StrictMono d.start :=
  strictMono_nat_of_lt_succ fun i => lt_trans (Nat.lt_succ_self _) (d.step i)

theorem grow (i) : i ≤ d.start i := d.mono.id_le i

def bound (n : ℕ) := Nat.find (show ∃ i, n ≤ d.start i from ⟨n,d.grow n⟩)

@[fun_prop] theorem cbound : C d.bound := by
  exact C.findN (p:=fun n i => n ≤ d.start i) (by fun_prop) fun n => ⟨n,d.grow n⟩

@[simp] theorem bound_start (i) : d.bound (d.start i) = i := by
  unfold bound
  refine le_antisymm (Nat.find_min' _ le_rfl) (d.mono.le_iff_le.mp ?_)
  exact Nat.find_spec (show ∃ j, d.start i ≤ d.start j from ⟨i,le_rfl⟩)

def cut (n : ℕ) := ExLT (n+1) (fun i => n = d.start i ∨ n = d.start i+1)
def edge (n : ℕ) := mux (n = d.start (d.bound n)) (fresh a n) (d.bl (d.bound (n-1)))

theorem ccut : C d.cut := by unfold cut; fun_prop
theorem cedge : C d.edge := by unfold edge; fun_prop

theorem pt (i) : Interval d.cut (d.start i) (d.start i+1) :=
  ⟨⟨i,Nat.lt_succ_of_le (d.grow i),.inl rfl⟩,
    ⟨i,Nat.lt_succ_of_le (le_trans (d.grow _) (Nat.le_succ _)),.inr rfl⟩,Nat.lt_succ_self _⟩

theorem inA (n) (h : d.cut n) : A.cut n := by
  obtain ⟨i,_,rfl|rfl⟩ := h
  · exact (d.free i).1.left
  · exact (d.free i).1.right

theorem adj (i) : Adj d.cut (d.start i+1) (d.start (i+1)) := by
  refine ⟨⟨(d.pt i).right,(d.pt (i+1)).left,d.step i⟩,?_⟩
  intro j p q h
  obtain ⟨k,_,g⟩ := h
  rcases le_or_gt k i with e|e
  · have := d.mono.monotone e; omega
  · have : d.start (i+1) ≤ d.start k := d.mono.monotone e; omega

theorem edge_start (i) : d.edge (d.start i) = fresh a (d.start i) := by simp [edge,mux]

theorem edge_gap (i) : d.edge (d.start i+1) = d.bl i := by
  have h : d.start i+1 ≠ d.start (d.bound (d.start i+1)) := by
    generalize d.bound _ = j
    rcases le_or_gt j i with e|e
    · have := d.mono.monotone e; omega
    · have t : d.start (i+1) ≤ d.start j := d.mono.monotone e; have := d.step i; omega
  simp [edge,mux,h]

theorem edge_ok (p : Adj d.cut r t) : Demand A r t (d.edge r) := by
  obtain ⟨i,_,g⟩ := p.1.left
  have l := p.1.lt
  rcases g with rfl|rfl
  · have e : t = d.start i + 1 := by
      by_contra h
      exact p.2 _ (Nat.lt_succ_self _) (by omega) (d.pt i).right
    rw [d.edge_start,e,← (d.free _).2]
    exact A.original (d.free _).1
  · have e : t = d.start (i+1) := by
      rcases lt_trichotomy t (d.start (i+1)) with x|x|x
      · exact ((d.adj i).2 _ l x p.1.right).elim
      · exact x
      · exact (p.2 _ (d.step i) x (d.pt _).left).elim
    rw [d.edge_gap,e]; exact d.change _

def grid : Grid a :=
  Grid.ofEdge _ d.cut d.edge d.ccut d.cedge (fun _ _ p => (d.edge_ok p).st)
    (fun j => ⟨_,d.grow j,d.pt j,d.edge_start j⟩)

theorem refines : d.grid.Refines A := by
  refine Grid.refine_of_adj d.inA ?_
  intro r t p
  change Adj d.cut r t at p
  rw [grid,Grid.ofEdge_adj p]
  exact (d.edge_ok p).below

theorem holds {x : RealN} (h : Obeys d.grid x) (i : ℕ) :
    pref x (d.start (i+1)) ∈ (d.bl i).E := by
  have e := h _ _ (d.adj i).1
  rwa [grid,Grid.ofEdge_adj (d.adj i),d.edge_gap] at e

end Gaps

scoped notation "BatchTest" => (ℕ × ℕ × ℕ × Bl × ℕ → Prop)
abbrev BatchData := ℕ × ℕ × Bl × ℕ

namespace Batch

def Valid (A : Grid a) (p : BatchTest) (q : ℕ × ℕ) (z : BatchData) :=
  q.2+1 < z.1 ∧ Demand A z.1 z.2.1 z.2.2.1 ∧ p (q.1,z)

theorem validC {p : BatchTest} (hp : C p) (A : Grid a) :
    C fun u : (ℕ × ℕ) × BatchData => Valid A p u.1 u.2 := by unfold Valid; fun_prop

variable {p : BatchTest}
  {g : ℕ × ℕ → BatchData} {f : ℕ → ℕ} {d : ℕ → ℕ}

def beginAt (u : ℕ) (f : ℕ → ℕ) (g : ℕ × ℕ → BatchData) (i : ℕ) :=
  loop u (fun j r => f (g (j,r)).2.1) i

theorem beginC (u : ℕ) (hf : C f) (hg : C g) : C (beginAt u f g) := by
  unfold beginAt; fun_prop

def gap (A : Grid a) (d : ℕ → ℕ) (g : ℕ × ℕ → BatchData) (i : ℕ) :=
  let z := g (i,d i)
  Bl.comp a z.2.1 (Bl.comp a z.1 (A.span (d i+1) z.1) z.2.2.1) (A.span z.2.1 (d (i+1)))

theorem gapC (A : Grid a) (hd : C d) (hg : C g) : C (gap A d g) := by
  unfold gap; fun_prop

theorem change (v : ∀ q, Valid A p q (g q)) (fr : ∀ i, A.Free (d i))
    (lt : ∀ i, (g (i,d i)).2.1 < d (i+1)) (i : ℕ) :
    Demand A (d i+1) (d (i+1)) (gap A d g i) := by
  obtain ⟨b,q,_⟩ := v (i,d i)
  exact ((A.original ⟨(fr i).1.right,q.int.left,b⟩).comp q).comp
    (A.original ⟨q.int.right,(fr _).1.left,lt i⟩)

theorem mid (lt : ∀ i, (g (i,d i)).2.1 < d (i+1)) {i : ℕ}
    (h : pref x (d (i+1)) ∈ (gap A d g i).E) :
    pref x (g (i,d i)).2.1 ∈ (g (i,d i)).2.2.1.E := by
  unfold gap at h
  dsimp only at h
  rw [Bl.comp_E,take_pref _ (lt i).le,Bl.comp_E] at h
  exact h.2.1

end Batch

open Batch in
theorem Cond.batch (D : Cond a) {p : BatchTest} (hp : C p)
    (h : ∀ i j : ℕ, ∃ r t X b, j+1 < r ∧ Demand D.grid r t X ∧ p (i,r,t,X,b)) :
    ∃ E : Cond a, E.P ⊆ D.P ∧ ∃ m u : ℕ → ℕ, C m ∧ C u ∧ ∀ i, i ≤ m i ∧
      ∃ t X, Demand D.grid (m i) t X ∧ p (i,m i,t,X,u i) ∧ ∀ x ∈ E.P, pref x t ∈ X.E := by
  obtain ⟨g,hg,v⟩ := C.choose (p:=Valid D.grid p) (validC hp _) (by
    intro q
    obtain ⟨r,t,X,b,f⟩ := h q.1 q.2
    exact ⟨(r,t,X,b),f⟩)
  obtain ⟨f,hf,s⟩ := C.choose (p:=fun i n => i < n ∧ D.grid.Free n)
    (by fun_prop) (fun j => D.grid.plentiful (j+1))
  let d := beginAt (f 0) f g
  have hd : C d := beginC _ hf hg
  have fr (i) : D.grid.Free (d i) := by
    cases i with
    | zero => exact (s 0).2
    | succ i => exact (s _).2
  have lt (i) : (g (i,d i)).2.1 < d (i+1) := (s _).1
  let B : Gaps D.grid := ⟨d,gap D.grid d g,hd,gapC _ hd hg,fr,change v fr lt⟩
  let E := D.refine B.refines
  have m : C (fun i => (g (i,d i)).1) := by fun_prop
  have u : C (fun i => (g (i,d i)).2.2.2) := by fun_prop
  refine ⟨E,fun _ z => z.1,_,_,m,u,?_⟩
  intro i
  obtain ⟨b,q,t⟩ := v (i,d i)
  have r : i ≤ d i := B.grow i
  refine ⟨r.trans ((Nat.le_succ _).trans b.le),_,_,q,t,?_⟩
  intro x e
  exact mid (d:=d) (A:=D.grid) (i:=i) lt (B.holds e.2 i)

end Yates
