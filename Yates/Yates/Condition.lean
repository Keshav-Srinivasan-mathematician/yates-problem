import Yates.Grid

/-!
# Effectively closed classes with room

A condition has room for every finite demand. A single span
suffices because demands on disjoint intervals can be joined.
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

def Room (P : Set RealN) (A : Grid a) :=
  ∀ ⦃r t X⦄, Demand A r t X → ∃ x ∈ P, pref x t ∈ X.E

theorem not_room : ¬ Room P A ↔ ∃ r t X, Demand A r t X ∧ ∀ x ∈ P, pref x t ∉ X.E := by
  unfold Room; push_neg; simp

theorem Room.nonempty (h : Room P A) : P.Nonempty := by
  obtain ⟨n,_,q,_⟩ := A.plentiful 0
  obtain ⟨x,u,_⟩ := h (A.original q)
  exact ⟨x,u⟩

theorem Room.refine {D : Grid a} (h : Room P A) (l : D.Refines A) : Room P D :=
  fun _ _ _ e => h (e.of_refines l)

theorem Room.restrict (h : Room P A) (e : Demand A r t X) :
    Room {x ∈ P | pref x t ∈ X.E} (A.tail t) := by
  intro u v Y q
  have d := q.of_refines (A.tail_refines t)
  obtain ⟨Z,g,b,c⟩ := e.join d q.int.left.1
  obtain ⟨x,hx,a⟩ := h g
  have p := c _ a
  rw [take_pref _ (q.int.left.1.trans q.int.le)] at p
  exact ⟨x,⟨hx,p⟩,b a⟩

theorem Room.obey (h : Room P A) (ec : EC P) (b : ∀ x ∈ P, Fits widths x) :
    Room {x ∈ P | Obeys A x} A := by
  intro r t X q
  let n := Nat.find A.points
  have hn : A.cut n := Nat.find_spec A.points
  obtain ⟨Y,d,z⟩ := q.before hn (Nat.find_min' A.points q.int.left)
  have e (j : ℕ) : ∃ m, max t j < m ∧ A.cut m ∧ ∃ x ∈ P,
      pref x t ∈ X.E ∧ pref x m ∈ (A.span n m).E := by
    obtain ⟨m,p,l⟩ := A.later (max t j)
    obtain ⟨Z,g,_,v⟩ := d.after p (by omega)
    obtain ⟨x,hx,k⟩ := h g
    have u := v _ k
    rw [take_pref x (by omega : t ≤ m)] at u
    exact ⟨_,l,p,x,hx,z u,g.below.ext k⟩
  choose m l cut f hf t' w using e
  obtain ⟨x,tend⟩ := extract_fits (f:=f) (s:=widths)
    (Filter.Eventually.of_forall fun j => b _ (hf j))
  refine ⟨x,⟨ec.limit tend (Filter.Eventually.of_forall hf),?_⟩,?_⟩
  · intro i u g
    obtain ⟨j,s,p⟩ := ((late u).and (tend u)).exists
    have a := l j
    rw [← p]
    exact obeys_span (w _) g hn (cut _) (Nat.find_min' A.points g.left) (by omega)
  · obtain ⟨j,p⟩ := (tend t).exists
    rw [← p]; exact t' j

structure Cond (a : Club) where
  grid : Grid a
  P : Set RealN
  ec : EC P
  legal : ∀ x ∈ P, Legal x
  obey : ∀ x ∈ P, Obeys grid x
  room : Room P grid

namespace Cond

theorem nonempty (D : Cond a) : D.P.Nonempty := D.room.nonempty

def ofRoom (A : Grid a) (P : Set RealN) (ec : EC P) (leg : ∀ x ∈ P, Legal x)
    (r : Room P A) : Cond a where
  grid := A
  P := {x ∈ P | Obeys A x}
  ec := ec.inter (EC.obeys A)
  legal x h := leg x h.1
  obey _ h := h.2
  room := r.obey ec (fun x h => (leg x h).1)

def tail (D : Cond a) (n : ℕ) : Cond a where
  grid := D.grid.tail n
  P := D.P
  ec := D.ec
  legal := D.legal
  obey x h _ _ b := D.obey x h _ _ (Grid.tail_interval b)
  room := D.room.refine (D.grid.tail_refines n)

def refine (D : Cond a) {B : Grid a} (l : B.Refines D.grid) : Cond a :=
  ofRoom B D.P D.ec D.legal (D.room.refine l)

def cut (D : Cond a) (e : EC Q') (h : Room (D.P ∩ Q') D.grid) : Cond a where
  grid := D.grid
  P := D.P ∩ Q'
  ec := D.ec.inter e
  legal x b := D.legal x b.1
  obey x b := D.obey x b.1
  room := h

theorem ecSpan (t : ℕ) (S : WS) : EC {x | pref x t ∈ S} := by
  refine EC.of_test (u:=fun _ => t) (p:=fun z => z.2 ∈ S) (C.const _) (by fun_prop) ?_
  simp

def demand (D : Cond a) (q : Demand D.grid r t X) : Cond a :=
  (D.tail t).cut (ecSpan t X.E) (D.room.restrict q)

theorem decide (D : Cond a) (ec : EC Q') :
    ∃ E : Cond a, E.P ⊆ D.P ∧ (E.P ⊆ Q' ∨ ∀ x ∈ E.P, x ∉ Q') := by
  by_cases p : Room (D.P ∩ Q') D.grid
  · exact ⟨D.cut ec p,fun _ h => h.1,.inl fun _ h => h.2⟩
  · obtain ⟨r,t,X,d,e⟩ := not_room.mp p
    exact ⟨D.demand d,fun _ h => h.1,.inr fun x h q => e _ ⟨h.1,q⟩ h.2⟩

theorem levels (D : Cond a) : Nonempty (Approx D.P) :=
  D.ec.approx C.widthsC (fun x h => (D.legal x h).1)

end Cond

namespace Start

def grid : Grid Club.nil :=
  Grid.ofEdge Club.nil (fun _ => True) (fresh Club.nil) (C.const _) (freshC _)
    (by
      intro r t e
      have l := e.1.lt
      have eq : t = r+1 := by
        by_contra h
        exact e.2 (r+1) (by omega) (by omega) trivial
      subst t
      exact fresh_state (fun i hi => (Nat.not_lt_zero i hi).elim))
    (fun j => ⟨j,le_rfl,⟨trivial,trivial,Nat.lt_succ_self _⟩,rfl⟩)

theorem free (n : ℕ) : grid.Free n :=
  ⟨⟨trivial,trivial,Nat.lt_succ_self _⟩,Grid.ofEdge_adj (Interval.adj
    ⟨trivial,trivial,Nat.lt_succ_self _⟩)⟩

theorem emptyH : [] ∈ H 0 := by simp [H_vec]

theorem widths_ne (n : ℕ) : (widths n).Nonempty := by
  obtain ⟨v,hv,_⟩ := (grid.valid (r:=0) (t:=n+1)
    ⟨trivial,trivial,Nat.succ_pos _⟩).extend emptyH
  have e := (grid.valid (r:=0) (t:=n+1) ⟨trivial,trivial,Nat.succ_pos _⟩).sub hv
  exact ⟨_,H_row e n (by omega)⟩

theorem room : Room {x | Fits widths x} grid := by
  intro r t X h
  obtain ⟨Y,d,e⟩ := h.before (n:=0) trivial (Nat.zero_le r)
  obtain ⟨v,hv,_⟩ := d.st.extend emptyH
  have b := d.st.sub hv
  let x := fun i => if i < t then pad v i else pick (widths i)
  have a : Fits widths x := by
    intro i
    unfold x
    split
    · next g => exact H_row b i g
    · exact pick_mem (widths_ne _)
  have z : pref x t = v := by
    apply List.ext_getElem (by rw [len_pref,H_len b])
    intro i hi hi'
    rw [get_pref]
    unfold x
    rw [if_pos (by simpa using hi : i < t),pad,getD_lt hi']
  exact ⟨x,a,by rw [z]; exact e hv⟩

def initial : Cond Club.nil where
  grid := grid
  P := {x | Fits widths x ∧ Obeys grid x}
  ec := (EC.fitsC C.widthsC).inter (EC.obeys grid)
  legal x h := by
    refine ⟨h.1,fun n => ?_⟩
    have u := h.2 n (n+1) (free n).1
    rw [(free n).2] at u
    have v := (Finset.mem_filter.mp u).2
    rwa [take_pref x (Nat.le_succ _),pad_pref (Nat.lt_succ_self _)] at v
  obey _ h := h.2
  room := room.obey (EC.fitsC C.widthsC) (fun _ h => h)

end Start

namespace Cond

theorem marker (D : Cond a) (F : Listing) (h : D.grid.Free r) :
    ∃ E : Cond a, E.P ⊆ D.P ∧ ∀ x ∈ E.P, Blocked F a r x := by
  have room : Room (D.P ∩ {x | Blocked F a r x}) (D.grid.tail (r+1)) := by
    intro s t X q
    have e : Demand D.grid s t X := q.of_refines (D.grid.tail_refines _)
    have rs : Interval D.grid.cut r s := ⟨h.1.left,e.int.left,q.int.left.1⟩
    have ht (j : ℕ) : ∃ m, j < m ∧ r < m ∧ ∃ x ∈ D.P,
        pref x t ∈ X.E ∧ Avoid F a r (pref x m) := by
      obtain ⟨m,hm,tj⟩ := D.grid.later (max j t)
      have lt := e.int.lt
      have l := rs.lt
      obtain ⟨Y,d,_,b⟩ := e.after hm (by omega)
      have g := (D.grid.original rs).comp d
      have ma := (h.marked rs).comp (D.grid.valid rs) d.st
      obtain ⟨Z,st,dz,av⟩ := avoid_block g.st ma
        (by rw [Bl.comp_grade,h.grade rs,G_eq]) F
      obtain ⟨x,hx,hz⟩ := D.room (g.shrink st dz)
      have t₀ := b _ (Bl.comp_E.mp (dz.ext hz)).1
      rw [take_pref _ (by omega : t ≤ m)] at t₀
      exact ⟨_,by omega,by omega,_,hx,t₀,av _ hz⟩
    choose m l u f p xg b using ht
    obtain ⟨x,v⟩ := extract_fits (f:=f) (s:=widths)
      (Filter.Eventually.of_forall fun j => (D.legal _ (p j)).1)
    refine ⟨x,⟨D.ec.limit v (Filter.Eventually.of_forall p),?_⟩,?_⟩
    · intro n hn
      obtain ⟨j,a,b'⟩ := ((late n).and (v n)).exists
      rw [← b']
      exact (b j).down hn (a.trans (l j).le)
    · obtain ⟨j,tj⟩ := (v t).exists
      rw [← tj]; exact xg j
  exact ⟨(D.tail (r+1)).cut (EC.blocked F a r) room,fun _ h => h.1,fun _ h => h.2⟩

end Cond
end Yates
