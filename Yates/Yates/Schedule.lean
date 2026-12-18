import Yates.LabelTree

/-!
# Computable bounds on splitting

For a perfect tree computable in a hyperimmune-free degree, alternate
levels are reserved for extending a node sufficiently far and for
choosing a fork. The two steps allow trees that omit intermediate nodes.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

variable {T S : Word → Prop} {u w r : Word} {I J : Type} [D I] [D J]

namespace Tree

structure Schedule (T : Word → Prop) where
  g : ℕ → ℕ
  c : C g
  inc : StrictMono g
  fork : ∀ k u, T u → u.length ≤ g k →
    ∃ v w, T v ∧ T w ∧ Fork u v w ∧ v.length ≤ g (k+1) ∧ w.length ≤ g (k+1)

attribute [fun_prop] Schedule.c

theorem Perfect.schedule (p : Perfect T) (t : R x T) (hx : HyperimmuneFree (degree x)) :
    Nonempty (Schedule T) := by
  obtain ⟨f,a,e⟩ := p.splitR t
  let r := fun z : Word × Word => max z.1.length z.2.length
  have c : C r := by unfold r; fun_prop
  let b : ℕ → ℕ := fun i => r (f (readN i))
  have q : b ≼ₜ x := by
    have k := c.compR a
    unfold R at k
    exact k
  obtain ⟨h,ch,hb⟩ := hx b (degree_le.mpr q)
  have cc : C h := by unfold C; exact ch
  let G (n : ℕ) :=
    n+1 + ((Finset.range (n+1)).biUnion Addr).sup (fun v => h (num v))
  have cG : C G := by unfold G; fun_prop
  let g := loop 0 (fun _ => G)
  have cg : C g := by unfold g; fun_prop
  have inc : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro i
    change g i < G (g i)
    unfold G
    omega
  refine ⟨⟨g,cg,inc,?_⟩⟩
  intro k u hu l
  have a := hb (num u)
  unfold b at a
  rw [D.read_num] at a
  have v : h (num u) ≤ g (k+1) := by
    change h (num u) ≤ G (g k)
    exact le_trans (Finset.le_sup (f:=fun v => h (num v))
      (Finset.mem_biUnion.mpr ⟨u.length,Finset.mem_range.mpr (Nat.lt_succ_of_le l),
        p.binary hu⟩)) (Nat.le_add_left _ _)
  obtain ⟨l,r,h⟩ := e u hu
  exact ⟨_,_,l,r,h,(max_le_iff.mp (a.trans v)).1,(max_le_iff.mp (a.trans v)).2⟩

namespace Schedule

def time (L : Schedule T) (k : ℕ) := L.g (2*k)
def cap (L : Schedule T) (k : ℕ) := L.g (2*k+1)
def Slot (L : Schedule T) (k : ℕ) (w : Word) :=
  T w ∧ L.time k ≤ w.length ∧ w.length ≤ L.cap k

variable (L : Schedule T)

@[fun_prop] theorem timeC : C L.time := by unfold time; fun_prop
@[fun_prop] theorem capC : C L.cap := by unfold cap; fun_prop

theorem mono : StrictMono L.time := fun _ _ a => L.inc (by omega)
theorem cap_mono : StrictMono L.cap := fun _ _ a => L.inc (by omega)
theorem early (k : ℕ) : L.time k < L.cap k := L.inc (by omega)
theorem gap (k : ℕ) : L.cap k < L.time (k+1) := L.inc (by omega)

theorem reach (k : ℕ) (hu : T u) (l : u.length ≤ L.g k) :
    ∃ w, T w ∧ Ext u w ∧ L.g k ≤ w.length ∧ w.length ≤ L.g (k+1) := by
  generalize e : L.g k - u.length = d
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    rcases l.eq_or_lt with b|b
    · exact ⟨u,hu,Ext.refl _,b.ge,b.le.trans (L.inc.monotone (by omega))⟩
    obtain ⟨v,w,hv,_,s,j,_⟩ := L.fork k u hu l
    rcases le_total (L.g k) v.length with q|q
    · exact ⟨v,hv,s.1,q,j⟩
    have := s.left
    obtain ⟨z,y,a,c,r⟩ := ih (L.g k-v.length) (by omega) hv q rfl
    exact ⟨z,y,s.1.trans a,c,r⟩

theorem steer (k : ℕ) (hu : T u) (l : u.length ≤ L.cap k) (z : RealN) :
    ∃ w, Ext u w ∧ L.Slot (k+1) w ∧ w.take (L.time (k+1)) ≠ pref z (L.time (k+1)) := by
  have a : ∃ v, T v ∧ Ext u v ∧ v.length ≤ L.time (k+1) ∧ ¬On z v := by
    obtain ⟨v,w,hv,hw,f,b,c⟩ := L.fork _ _ hu l
    rw [show 2*k+1+1 = 2*(k+1) by omega] at b c
    rcases f.miss z with r|r
    · exact ⟨_,hv,f.1,b,r⟩
    · exact ⟨_,hw,f.flip.1,c,r⟩
  obtain ⟨v,hv,e,d,f⟩ := a
  obtain ⟨w,hw,b,c,m⟩ := L.reach _ hv d
  refine ⟨w,e.trans b,⟨hw,c,m⟩,?_⟩
  intro j
  apply f
  unfold On
  rw [← take_pref z d,← j,List.take_take,min_eq_left d,b.2]

theorem stepR (t : R x T) :
    ∃ f : ℕ × Word → Word, R x f ∧
      ∀ z : ℕ × Word, (T z.2 ∧ z.2.length ≤ L.cap z.1) →
        Ext z.2 (f z) ∧ L.Slot (z.1+1) (f z) := by
  let P (z : ℕ × Word) (w : Word) :=
    (T z.2 ∧ z.2.length ≤ L.cap z.1) → Ext z.2 w ∧ L.Slot (z.1+1) w
  have h : R x fun q : (ℕ × Word) × Word => P q.1 q.2 := by
    have c : C fun q : (ℕ × Word) × Word => q.1.2 := by fun_prop
    have r : C fun q : (ℕ × Word) × Word => q.2 := by fun_prop
    unfold P Slot
    exact ((t.comp c.rel).and (C.rel (by fun_prop))).implies
      ((C.rel (by fun_prop)).and ((t.comp r.rel).and (C.rel (by fun_prop))))
  apply R.choose (p:=P) h
  intro z
  by_cases g : T z.2 ∧ z.2.length ≤ L.cap z.1
  · obtain ⟨w,b,q,_⟩ := L.steer _ g.1 g.2 Zero
    exact ⟨w,fun _ => ⟨b,q⟩⟩
  · exact ⟨[],fun u => (g u).elim⟩

/-- The branch has a sample in every sufficiently late slot. -/
theorem trace (t : R x T) (h : T u) :
    ∃ y, y ≼ₜ x ∧ Branch T y ∧ On y u ∧
      ∀ k > u.length, ∃ v, On y v ∧ L.Slot k v := by
  obtain ⟨f,c,q⟩ := L.stepR t
  let fn (i : ℕ) (w : Word) := f (u.length+i,w)
  let l := loop u fn
  have ok (i) : T (l i) ∧ (l i).length ≤ L.cap (u.length+i) := by
    induction i with
    | zero => exact ⟨h,L.cap_mono.id_le _⟩
    | succ i ih =>
      have a := (q (u.length+i,l i) ih).2
      exact ⟨a.1,a.2.2⟩
  have s (i) : Ext (l i) (l (i+1)) ∧ L.Slot (u.length+i+1) (l (i+1)) :=
    q (u.length+i,l i) (ok i)
  have ch : Chain T l := ⟨fun i => (ok i).1,fun i => (s i).1,fun i =>
    ((ok i).2.trans_lt (L.gap _)).trans_le (s i).2.2.1⟩
  have b : C (fun q : ℕ × Word => (u.length+q.1,q.2)) := by fun_prop
  have d := loopR (f:=fn) (c.comp b.rel) u
  refine ⟨_,limit_tr d,ch.branch,ch.on 0,?_⟩
  intro k e
  obtain ⟨i,a⟩ := Nat.exists_eq_add_of_le (show u.length+1 ≤ k from e)
  rw [show k = u.length+i+1 by omega]
  exact ⟨_,ch.on _,(s i).2⟩

end Schedule
end Tree
end Yates
