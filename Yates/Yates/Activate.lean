import Yates.Upgrade

/-!
# Activating a new guide

If every sufficiently late start failed, disjoint failed intervals could be
combined into one admissible demand with no realization, contradicting room.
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

namespace Trials

variable {p : Table} {l K N : ℕ}

/-- Failed intervals can be placed at arbitrary distances from the origin. -/
def Repeated (P : Set RealN) (A : Grid a) (p : Table) (l : ℕ) :=
  ∀ t, ∃ u v Y, t < u ∧ Interval A.cut u v ∧ Failed P a p l u v (A.span u v) Y

theorem assemble (d : Repeated P A p l) (h : A.Free r)
    (e : (a.add p l).Ready r) (lt : K < B r (G r)) (n : ℕ) :
    ∃ t f, Interval A.cut r t ∧
      Bundle a r r t (b r (G r)) K (A.span r t) f ∧
      ∀ i < n, ∀ x ∈ P, pref x t ∉ (f i).E := by
  have o := A.ready h.1.left
  induction n with
  | zero =>
    have z := plain (A.valid h.1) le_rfl o (k:=b r (G r)) (K:=K)
      (by rw [h.grade h.1]) (by rwa [h.grade h.1])
    exact ⟨_,_,h.1,z,by simp⟩
  | succ n ih =>
    obtain ⟨t,f,rt,F,g⟩ := ih
    obtain ⟨u,v,Y,tu,uv,q⟩ := d t
    have t₁ : Interval A.cut t u := ⟨rt.right,uv.left,tu⟩
    have z := A.valid t₁
    have y := B_later rt.lt (le_refl (G r)) (A.span t u).grade
    have c := b_lt_B r (G r)
    have c' := b_lt_B t (A.span t u).grade
    have T := plain z rt.le o (k:=b r (G r)) (K:=K) (by omega) (by omega)
    have R := q.bundle (A.valid uv) (le_refl (G r)) e o (rt.join t₁).lt lt n
    have D := F.comp T (A.valid rt) le_rfl o
    rw [← A.join rt t₁] at D
    have W := D.comp R (A.valid (rt.join t₁)) le_rfl o
    rw [← A.join (rt.join t₁) uv] at W
    refine ⟨_,_,(rt.join t₁).join uv,W,?_⟩
    intro i hi x hx h'
    obtain ⟨b,c⟩ := Bl.comp_E.mp h'
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|p
    · simp only [variant,if_pos rfl,if_true] at b
      exact q.exclude x hx b
    · rw [take_pref x uv.le,Bl.comp_E,take_pref x t₁.le] at c
      exact g _ p x hx c.2

theorem cannot_repeat (d : Repeated P A p l) (h : A.Free r) (e : (a.add p l).Ready r)
    (u : Room P A) : False := by
  let K := B r (G r)-1
  have t₀ := B_min r (G r)
  have b : K+1 = B r (G r) := by dsimp [K]; omega
  obtain ⟨t,f,g,z,q⟩ := assemble d h e (by omega : K < B r (G r)) (2^r*K)
  rw [← h.grade g] at z
  obtain ⟨Y,p,le,eq⟩ := z.combine (A.valid g) (by rw [h.grade g]; exact b)
    (le_refl (2^r*K))
  obtain ⟨x,hx,v⟩ := u (r:=r) (t:=t) (X:=Y) ⟨g,p,le⟩
  rw [eq] at v
  obtain ⟨i,hi,d⟩ := Finset.mem_biUnion.mp v
  exact q _ (Finset.mem_range.mp hi) _ hx d

theorem upgrade_room (room : Room P A) (d : A.Split)
    (e : ∀ n, A.cut n → (a.add p l).Ready n) :
    ∃ n, Room P ((d.up p l e).tail n) := by
  by_contra! h
  have q : Repeated P A p l := by
    intro t
    obtain ⟨u,v,Y,H,n⟩ := not_room.mp (h (t+1))
    have f : Demand (d.up p l e) u v Y := H.of_refines (Grid.tail_refines _ _)
    have b : Interval A.cut u v := f.int
    have k := (d.up_span p l e b).lower f.below
    exact ⟨u,v,Y,H.int.left.1,b,f.st,k.below,k.newref,n⟩
  obtain ⟨r,_,g,a⟩ := A.plentiful 0
  exact cannot_repeat q (r:=r) ⟨g,a⟩ (e _ g.left) room

end Trials

namespace Cond

variable {p q : Table} {l : ℕ}

/-- The new guide is distinct from all old guides on this class.
The cutoff is already fixed, so activation works after an arbitrary
further restriction preserving this separation. -/
theorem activate (D : Cond a) (sep : ∀ x ∈ D.P, (a.add p l).Separate x l) :
    ∃ E : Cond (a.add p l), E.P ⊆ D.P ∧
      ∀ x ∈ E.P, x ≼ₜ follow x (p.bits.eval x) := by
  obtain ⟨n,h⟩ := a.seen_soon l
  let A := D.grid.tail (max n (p.bits.bound l))
  have rdy (t) (ht : A.cut t) : (a.add p l).Ready t := by
    have b : max n (p.bits.bound l) ≤ t := ht.1
    exact (A.ready ht).add (h.mono (by omega)) (by omega)
  obtain ⟨d⟩ := A.split_exists
  have room : Room D.P A := D.room.refine (D.grid.tail_refines _)
  obtain ⟨j,g⟩ := Trials.upgrade_room room d rdy
  exact ⟨ofRoom _ D.P D.ec D.legal g,fun _ h => h.1,
    fun x q => d.recover p l rdy (D.legal _ q.1) (sep _ q.1) q.2⟩

theorem distinguish (D : Cond a) (p q : Table) (h : ∀ x ∈ D.P, p.eval x ≠ q.eval x) :
    ∃ n, ∀ x ∈ D.P, pref (p.eval x) n ≠ pref (q.eval x) n := by
  by_contra! bad
  choose f hf e using bad
  obtain ⟨x,t⟩ := extract_fits (s:=widths) (f:=f)
    (Filter.Eventually.of_forall fun n => (D.legal _ (hf n)).1)
  apply h _ (D.ec.limit t (Filter.Eventually.of_forall hf))
  exact (t.table p).eq (t.table q) fun n => (late n).mono fun j hj => pref_mono (e j) hj

theorem compare (D : Cond a) (p : Table) (n : ℕ) :
    ∃ E : Cond a, E.P ⊆ D.P ∧
      ((∃ i < n, ∀ x ∈ E.P, p.bits.eval x = (a.dir i).eval x) ∨
       ∃ l, ∀ i < n, ∀ x ∈ E.P, pref (p.bits.eval x) l ≠ pref ((a.dir i).eval x) l) := by
  induction n with
  | zero => exact ⟨D,Set.Subset.rfl,.inr ⟨0,by simp⟩⟩
  | succ n ih =>
    obtain ⟨E,q,⟨i,b,t⟩|⟨l,g⟩⟩ := ih
    · exact ⟨E,q,.inl ⟨i,by omega,t⟩⟩
    obtain ⟨T,b,y|y⟩ := E.decide (EC.tableEq p.bits (a.dir n))
    · exact ⟨T,b.trans q,.inl ⟨n,by omega,fun _ h => y h⟩⟩
    obtain ⟨k,c⟩ := T.distinguish p.bits (a.dir n) y
    refine ⟨T,b.trans q,.inr ⟨max k l,?_⟩⟩
    intro i hi x hx h
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
    · exact c x hx (pref_mono h (le_max_left _ _))
    · exact g i hi x (b hx) (pref_mono h (le_max_right _ _))

end Cond

namespace Club

theorem Separate.add (s : a.Separate x n) {p : Table} {l : ℕ}
    (e : ∀ i < a.size, pref (p.bits.eval x) m ≠ pref ((a.dir i).eval x) m)
    (hn : n ≤ l) (hm : m ≤ l) : (a.add p l).Separate x l := by
  intro i hi j hj ne
  rw [size_add] at hi hj
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with eq|b <;>
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with eq'|b'
  · exact (ne (eq.trans eq'.symm)).elim
  · rw [eq,dir_add,dir_old b']; exact fun h => e j b' (pref_mono h hm)
  · rw [eq',dir_add,dir_old b]; exact fun h => e i b (pref_mono h.symm hm)
  · rw [dir_old b,dir_old b']; exact s.mono hn i b j b' ne

structure Extends (a d : Club) : Prop where
  size : a.size ≤ d.size
  dir : ∀ i < a.size, d.dir i = a.dir i

theorem Extends.add (a : Club) (p : Table) (l : ℕ) : Extends a (a.add p l) :=
  ⟨by simp,fun _ hi => dir_old hi⟩

theorem Extends.refl (a : Club) : Extends a a := ⟨le_rfl,fun _ _ => rfl⟩

end Club
end Yates
