import Yates.Avoidance

/-!
# Perfect trees and effective construction of branches

A tree is presented by a test on finite binary sequences. We allow a
perfect set of nodes to omit some prefixes. Our positive constructions
meet the given set of nodes at arbitrarily long prefixes. Our negative
results apply even to paths through the full downward closure.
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

theorem R.choose {p : I → J → Prop} (hp : R x fun z : I × J => p z.1 z.2)
    (h : ∀ i, ∃ j, p i j) : ∃ f : I → J, R x f ∧ ∀ i, p i (f i) := by
  have e (i) : ∃ n : ℕ, p i (readN n) := by
    obtain ⟨j,hj⟩ := h i
    exact ⟨num j,by simpa using hj⟩
  have c : C (fun z : I × ℕ => (z.1,readN (X:=J) z.2)) := by fun_prop
  exact ⟨_,C.readC.compR (R.findN (p:=fun i n => p i (readN n)) (hp.comp c.rel) e),
    fun i => Nat.find_spec (e i)⟩

theorem R.and {p q : I → Prop} (hp : R x p) (hq : R x q) :
    R x fun i => p i ∧ q i := by
  have c : C (fun z : Prop × Prop => z.1 ∧ z.2) := by fun_prop
  exact c.compR (hp.pair hq)

theorem R.implies {p q : I → Prop} (hp : R x p) (hq : R x q) :
    R x fun i => p i → q i := by
  have c : C (fun z : Prop × Prop => IfP z.1 z.2) := by fun_prop
  exact c.compR (hp.pair hq)

namespace Tree

def Ext (u w : Word) := u.length ≤ w.length ∧ w.take u.length = u

def Incomp (u w : Word) := ¬Ext u w ∧ ¬Ext w u

def On (y : RealN) (u : Word) := pref y u.length = u

def Fork (u v w : Word) := Ext u v ∧ Ext u w ∧ Incomp v w

structure Perfect (T : Word → Prop) : Prop where
  nonempty : ∃ u, T u
  binary : ∀ ⦃u⦄, T u → u ∈ Addr u.length
  split : ∀ ⦃u⦄, T u → ∃ v w, T v ∧ T w ∧ Fork u v w

def Branch (T : Word → Prop) (y : RealN) :=
  ∀ n, ∃ k ≥ n, T (pref y k)

def Through (T : Word → Prop) (y : RealN) :=
  ∀ n, ∃ u, T u ∧ Ext (pref y n) u

theorem Branch.through (h : Branch T y) : Through T y := by
  intro n
  obtain ⟨k,l,p⟩ := h n
  exact ⟨_,p,by simp [Ext,l,take_pref y l]⟩

theorem Branch.binary (h : Branch T y) (p : Perfect T) : Binary y := by
  intro i
  obtain ⟨k,l,m⟩ := h (i+1)
  have q := p.binary m
  rw [len_pref] at q
  exact Finset.mem_range.mp (pref_vec.mp q i l)

@[fun_prop] theorem extC {f g : I → Word} (hf : C f) (hg : C g) :
    C fun i => Ext (f i) (g i) := by unfold Ext; fun_prop

@[fun_prop] theorem forkC {f g j : I → Word} (hf : C f) (hg : C g) (hj : C j) :
    C fun i => Fork (f i) (g i) (j i) := by unfold Fork Incomp; fun_prop

@[refl] theorem Ext.refl (u : Word) : Ext u u := ⟨le_rfl,by simp⟩

theorem Ext.trans (p : Ext u w) (q : Ext w r) : Ext u r := by
  refine ⟨p.1.trans q.1,?_⟩
  have g := congrArg (List.take u.length) q.2
  simpa only [List.take_take,min_eq_left p.1,p.2] using g

theorem Ext.of_len (p : Ext u w) (e : u.length = w.length) : u = w :=
  p.2.symm.trans (List.take_of_length_le e.ge)

theorem Ext.by_len (p : Ext u r) (q : Ext w r) (e : u.length ≤ w.length) : Ext u w := by
  refine ⟨e,?_⟩
  rw [← q.2,List.take_take,min_eq_left e,p.2]

theorem On.restrict (p : On y w) (q : Ext u w) : On y u := by
  unfold On at *
  rw [← take_pref _ q.1,p,q.2]

theorem On.by_len (p : On y u) (q : On y w) (e : u.length ≤ w.length) : Ext u w := by
  refine ⟨e,?_⟩
  nth_rw 1 [← q]
  rw [take_pref _ e,p]

theorem on_pref (y : RealN) (n : ℕ) : On y (pref y n) := by simp [On]

theorem Fork.left (p : Fork u w r) : u.length < w.length :=
  lt_of_le_of_ne p.1.1 (fun e => p.2.2.1 (p.1.of_len e ▸ p.2.1))

theorem Fork.flip (p : Fork u w r) : Fork u r w := ⟨p.2.1,p.1,p.2.2.symm⟩

theorem Fork.miss (p : Fork u w r) (y : RealN) : ¬ On y w ∨ ¬ On y r := by
  by_contra! h
  rcases le_total w.length r.length with l|l
  · exact p.2.2.1 (h.1.by_len h.2 l)
  · exact p.2.2.2 (h.2.by_len h.1 l)

variable {l : ℕ → Word}

structure Chain (T : Word → Prop) (l : ℕ → Word) : Prop where
  mem : ∀ n, T (l n)
  ext : ∀ n, Ext (l n) (l (n+1))
  grow : ∀ n, (l n).length < (l (n+1)).length

def limit (l : ℕ → Word) (i : ℕ) := pad (l (i+1)) i

theorem Chain.on (h : Chain T l) (i : ℕ) : On (limit l) (l i) := by
  have a : StrictMono fun n => (l n).length := strictMono_nat_of_lt_succ h.grow
  have b {i j} (t : i ≤ j) : Ext (l i) (l j) := by
    induction j,t using Nat.le_induction with
    | base => exact Ext.refl _
    | succ j _ ih => exact ih.trans (h.ext j)
  unfold On
  rw [← pref_pad (l i)]
  rw [len_pref]
  apply pref_eq.mpr
  intro j hj
  have u : j < (l (j+1)).length := a.id_le _
  have p {m n} (e : m ≤ n) (w : j < (l m).length) : pad (l m) j = pad (l n) j := by
    have r : On (pad (l n)) (l n) := pref_pad _
    have q := r.restrict (b e)
    nth_rw 1 [← q]
    exact pad_pref w
  rcases le_total (j+1) i with e|e
  · exact p e u
  · exact (p e hj).symm

theorem Chain.branch (h : Chain T l) : Branch T (limit l) := by
  have a : StrictMono fun n => (l n).length := strictMono_nat_of_lt_succ h.grow
  intro n
  exact ⟨_,a.id_le n,by rw [h.on]; exact h.mem _⟩

theorem limit_tr (h : R x l) : limit l ≼ₜ x := by
  have c : C (fun z : Word × ℕ => pad z.1 z.2) := by fun_prop
  have e : C fun i : ℕ => i+1 := by fun_prop
  exact (c.compR ((h.comp e.rel).pair C.id.rel)).toTR

theorem chain_of (h : T u) {f : ℕ → Word → Word}
    (q : ∀ n w, T w → T (f n w) ∧ Ext w (f n w) ∧ w.length < (f n w).length) :
    Chain T (loop u f) := by
  have t (n) : T (loop u f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact (q n _ ih).1
  exact ⟨t,fun n => (q n _ (t n)).2.1,fun n => (q n _ (t n)).2.2⟩

theorem loopR {f : ℕ → Word → Word}
    (c : R x fun z : ℕ × Word => f z.1 z.2) (v : Word) : R x (loop v f) := by
  have d : C (fun z : ℕ × ℕ × Word => z.2) := by fun_prop
  exact R.loopC (f:=fun _ => f) (C.const v).rel (c.comp d.rel) C.id.rel

theorem Perfect.splitR (p : Perfect T) (t : R x T) :
    ∃ f : Word → Word × Word, R x f ∧
      ∀ u, T u → T (f u).1 ∧ T (f u).2 ∧ Fork u (f u).1 (f u).2 := by
  have c : C (fun q : Word × Word × Word => q.1) := by fun_prop
  have l : C (fun q : Word × Word × Word => q.2.1) := by fun_prop
  have r : C (fun q : Word × Word × Word => q.2.2) := by fun_prop
  have e : C (fun q : Word × Word × Word => Fork q.1 q.2.1 q.2.2) := by fun_prop
  apply R.choose (p:=fun u w => T u → T w.1 ∧ T w.2 ∧ Fork u w.1 w.2)
    ((t.comp c.rel).implies ((t.comp l.rel).and ((t.comp r.rel).and e.rel)))
  intro u
  by_cases h : T u
  · obtain ⟨v,w,k⟩ := p.split h
    exact ⟨(v,w),fun _ => k⟩
  · exact ⟨([],[]),fun q => (h q).elim⟩

theorem Perfect.has_branch (p : Perfect T) (t : R x T) (h : T u) :
    ∃ y, y ≼ₜ x ∧ Branch T y ∧ On y u := by
  obtain ⟨f,c,q⟩ := p.splitR t
  let fn : ℕ → Word → Word := fun _ w => (f w).1
  have e : Chain T (loop u fn) := chain_of h (fun _ w hw =>
    ⟨(q w hw).1,(q w hw).2.2.1,(q w hw).2.2.left⟩)
  have a : C (fun q : Word × Word => q.1) := by fun_prop
  have b : C (fun q : ℕ × Word => q.2) := by fun_prop
  have g : R x (loop u fn) := loopR (f:=fn) (a.compR (c.comp b.rel)) u
  exact ⟨_,limit_tr g,e.branch,e.on 0⟩

theorem Perfect.diagonal (p : Perfect T) (list : ℕ → RealN) :
    ∃ y, Branch T y ∧ ∀ i, y ≠ list i := by
  have d (n : ℕ) (w : Word) : ∃ r,
      T w → T r ∧ Ext w r ∧ w.length < r.length ∧ ¬On (list n) r := by
    by_cases h : T w
    · obtain ⟨v,w,a,b,g⟩ := p.split h
      rcases g.miss (list n) with k|k
      · exact ⟨v,fun _ => ⟨a,g.1,g.left,k⟩⟩
      · exact ⟨w,fun _ => ⟨b,g.flip.1,g.flip.left,k⟩⟩
    · exact ⟨[],fun e => (h e).elim⟩
  choose f g using d
  obtain ⟨u,h⟩ := p.nonempty
  have e : Chain T (loop u f) := chain_of h fun n w b =>
    ⟨(g n w b).1,(g n w b).2.1,(g n w b).2.2.1⟩
  refine ⟨_,e.branch,fun i l => (g i _ (e.mem i)).2.2.2 ?_⟩
  rw [← l]
  exact e.on (i+1)

def oracle (T : Word → Prop) (n : ℕ) := num (T (readN n))
def deg (T : Word → Prop) := degree (oracle T)

theorem red : deg T ≤ degree x ↔ R x T := by
  rw [deg,degree_le]
  unfold R; rfl

theorem self (T : Word → Prop) : R (oracle T) T := red.mp le_rfl

def Pointed (T : Word → Prop) := ∀ y, Branch T y → deg T ≤ degree y

def TreeBasis (a : Degree) := ∀ T : Word → Prop, Perfect T → deg T ≤ a →
  ∃ S : Word → Prop, Perfect S ∧ deg S ≤ a ∧ (∀ w, S w → T w) ∧ Pointed S

def PerfectlyConeAvoiding (a : Degree) :=
  ∃ T : Word → Prop, Perfect T ∧ deg T ≤ a ∧
    ∀ y, Branch T y → ¬ a ≤ degree y

theorem no_pointed (h : Target x) (t : Perfect T) (p : Pointed T)
    (l : deg T ≤ degree x)
    (cmp : ∀ y, Branch T y → (y ≼ₜ x ↔ x ≼ₜ y)) : False := by
  obtain ⟨u,b⟩ := t.nonempty
  obtain ⟨y,d,r,_⟩ := t.has_branch (self T) b
  have c : x ≼ₜ oracle T :=
    ((cmp _ r).mp (d.trans (degree_le.mp l))).trans d
  obtain ⟨q,s⟩ := exists_surjective_nat Table
  obtain ⟨z,g,n⟩ := t.diagonal (fun i => (q i).eval x)
  have e := (cmp _ g).mpr (c.trans (degree_le.mp (p _ g)))
  obtain ⟨a,f⟩ := h.bound _ e
  obtain ⟨i,rfl⟩ := s a
  exact n i f.symm

end Tree
end Yates
