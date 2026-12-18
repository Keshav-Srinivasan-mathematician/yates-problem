import Yates.Condition

/-!
# Grids for a new guide

Add one reference on each block and use alternate fresh levels
for coding. Addition alone imposes no new restriction on the histories.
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

namespace Grid

def nextCut (A : Grid a) (r : ℕ) := Nat.find (A.later r)

@[fun_prop] theorem nextC (A : Grid a) : C A.nextCut := by
  exact C.findN (p:=fun r s => A.cut s ∧ r < s) (by fun_prop) A.later

theorem next_spec (A : Grid a) (r) : A.cut (A.nextCut r) ∧ r < A.nextCut r :=
  Nat.find_spec (A.later r)

theorem adj_next (q : Adj A.cut r s) : A.nextCut r = s := by
  have l : A.nextCut r ≤ s := Nat.find_min' (A.later r) ⟨q.1.right,q.1.lt⟩
  exact l.eq_or_lt.elim id (fun h => (q.2 _ (A.next_spec r).2 h (A.next_spec r).1).elim)

structure Split (A : Grid a) where
  on : ℕ → ℕ
  flag : ℕ → Prop
  comp : C on
  eff : C flag
  le : ∀ j, j < on j
  active : ∀ j, flag (on j)
  safe : ∀ n, flag n → A.Free n
  spare : ∀ j, ∃ n ≥ j, A.Free n ∧ ¬ flag n

attribute [fun_prop] Split.comp Split.eff

theorem split_exists (A : Grid a) : Nonempty (Split A) := by
  obtain ⟨g,hg,t⟩ := C.choose (p:=fun j n => j < n ∧ A.Free n)
    (by fun_prop) (fun j => A.plentiful (j+1))
  let f (j : ℕ) := loop (g 0) (fun _ y => g y) j
  have c : C f := by unfold f; fun_prop
  have p (i : ℕ) : i < f i ∧ A.Free (f i) := by
    induction i with
    | zero => exact t 0
    | succ i ih =>
      have r := t (f i)
      exact ⟨lt_of_le_of_lt ih.1 r.1,r.2⟩
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun i => (t (f i)).1
  let flag (n : ℕ) := ExLT n (fun m => f (2*m) = n)
  refine ⟨⟨fun i => f (2*i),flag,by fun_prop,by unfold flag; fun_prop,
    fun i => lt_of_le_of_lt (by omega : i ≤ 2*i) (p _).1,
    fun i => ⟨i,lt_of_le_of_lt (by omega : i ≤ 2*i) (p _).1,rfl⟩,?_,?_⟩⟩
  · rintro n ⟨m,_,rfl⟩; exact (p _).2
  · intro j
    refine ⟨f (2*j+1),le_trans (by omega : j ≤ 2*j+1) (p _).1.le,(p _).2,?_⟩
    rintro ⟨n,_,h⟩
    have := mono.injective h; omega

end Grid

variable {l : ℕ} {p : Table}

def raiseBl (a : Club) (X : Bl) : Bl :=
  ⟨X.grade,X.L,pref (fun i => mux (i = a.size) X.L (X.ref i)) (a.size+1),X.E⟩

@[fun_prop] theorem raiseC (a : Club) : C (raiseBl a) := by unfold raiseBl; fun_prop

theorem raise_old (X : Bl) (hi : i < a.size) : (raiseBl a X).ref i = X.ref i := by
  unfold Bl.ref raiseBl
  simp only [getD_pref _ (by omega : i < a.size+1),mux,if_neg hi.ne]; rfl

theorem raise_new (a : Club) (X : Bl) : (raiseBl a X).ref a.size = X.L := by
  unfold Bl.ref raiseBl
  simp only [getD_pref _ (Nat.lt_succ_self _),mux,if_pos rfl,if_true]

theorem raise_state (g : State a r t X) (d : (a.add p l).Ready r) :
    State (a.add p l) r t (raiseBl a X) := by
  have rel : ∀ i < (a.add p l).size,
      Local r t ((raiseBl a X).ref i) ∧ X.L ≤ (raiseBl a X).ref i := by
    intro i hi
    rw [size_add] at hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|e
    · rw [raise_new]; exact ⟨g.loc,le_rfl⟩
    · rw [raise_old _ e]; exact g.rel _ e
  refine ⟨g.lt,d,g.grade,g.loc,g.norm,rel,g.sub,?_⟩
  intro h hh U q
  apply g.prod h hh U
  intro w hw
  constructor
  · intro _
    rcases (a.add p l).ordinary_or h w with o|⟨i,s⟩
    · exact (q _ hw).1 o
    · exact ((q _ hw).2 i s.1 s).pos (rel _ s.1).2 (g.norm _ (V_sub hh hw)) (b_lt_B _ _)
  · intro i hi h
    rw [← raise_old X hi]
    exact (q _ hw).2 _ (by rw [size_add];omega) ((old_iff hi).mpr h)

theorem raise_fresh (a : Club) (p : Table) (l n : ℕ) :
    raiseBl a (fresh a n) = fresh (a.add p l) n := by
  unfold raiseBl
  have z : pref (fun i => mux (i = a.size) (fresh a n).L ((fresh a n).ref i)) (a.size+1) =
      pref (fun _ => single n) (a.size+1) := by
    apply pref_eq.mpr
    intro i hi
    unfold mux
    split
    · rfl
    · exact fresh_ref (by omega : i < a.size)
  rw [z]; rfl

structure Raised (a : Club) (X Y : Bl) : Prop where
  below : Bl.Below a Y X
  newref : Y.ref a.size = X.L

theorem raised (a : Club) (X : Bl) : Raised a X (raiseBl a X) :=
  ⟨⟨le_rfl,le_rfl,fun _ hi => raise_old X hi,Finset.Subset.refl _⟩,raise_new _ _⟩

theorem Raised.comp {D E : Bl} (d : Raised a X D) (e : Raised a Y E) (p : Table)
    (l s : ℕ) : Raised a (Bl.comp a s X Y) (Bl.comp (a.add p l) s D E) := by
  have h : Bl.Below a (Bl.comp (a.add p l) s D E) (Bl.comp a s D E) := by
    refine ⟨le_rfl,le_rfl,fun i hi => ?_,Finset.Subset.refl _⟩
    rw [Bl.comp_ref (show i < (a.add p l).size by rw [size_add]; omega),Bl.comp_ref hi]
  refine ⟨h.trans (d.below.comp e.below s),?_⟩
  rw [Bl.comp_ref (show a.size < (a.add p l).size by rw [size_add];omega),d.newref,e.newref]
  rfl

theorem Raised.lower (d : Raised a X Y) (e : Bl.Below (a.add p l) Z Y) :
    Raised a X Z := by
  refine ⟨(show Bl.Below a Z Y from ⟨e.grade,e.ord,fun i hi =>
    e.ref _ (by rw [size_add];omega),e.ext⟩).trans d.below,?_⟩
  rw [e.ref _ (by rw [size_add];omega),d.newref]

namespace Grid.Split

variable (d : A.Split) (p : Table) (l : ℕ)

def added (n : ℕ) : Bl :=
  mux (d.flag n) (coding (a.add p l) a.size n) (raiseBl a (A.span n (A.nextCut n)))

@[fun_prop] theorem addedC : C (d.added p l) := by unfold added; fun_prop

theorem on_free (q : A.Free n) (h : ¬ d.flag n) :
    d.added p l n = fresh (a.add p l) n := by
  rw [added,mux,if_neg h,adj_next q.1.adj,q.2,raise_fresh]

variable (ready : ∀ r, A.cut r → (a.add p l).Ready r)

theorem add_edge (e : Adj A.cut r t) :
    d.added p l r = mux (d.flag r) (coding (a.add p l) a.size r) (raiseBl a (A.span r t)) := by
  rw [added,adj_next e]

include ready in
theorem valid (e : Adj A.cut r t) : State (a.add p l) r t (d.added p l r) := by
  rw [d.add_edge _ _ e,mux]
  split
  · next h =>
    have z := d.safe _ h
    have k := (adj_next e).symm.trans (adj_next z.1.adj)
    rw [k]; exact coding_state (ready _ e.1.left) _
  · exact raise_state (A.valid e.1) (ready _ e.1.left)

def up : Grid (a.add p l) :=
  Grid.ofEdge (a.add p l) A.cut (d.added p l) A.cutC (d.addedC p l) (fun _ _ h =>
    d.valid p l ready h) (by
      intro j
      obtain ⟨n,b,q,e⟩ := d.spare j
      exact ⟨_,b,q.1,d.on_free p l q e⟩)

theorem up_span (e : Interval A.cut r t) :
    Raised a (A.span r t) ((d.up p l ready).span r t) := by
  refine interval_induction (P:=fun r t => Raised a (A.span r t) ((d.up p l ready).span r t)) e ?_ ?_
  · intro r t h
    rw [up,Grid.ofEdge_adj h,d.add_edge _ _ h,mux]
    split
    · next u =>
      have z := d.safe _ u
      have e := (adj_next h).symm.trans (adj_next z.1.adj)
      rw [e,z.2]
      have k := raised a (fresh a r)
      rw [raise_fresh a p l] at k
      exact k.lower (coding_below _ _ _)
    · exact raised _ _
  · intro r s t e f h k
    rw [A.join e f,(d.up p l ready).join e f]
    exact h.comp k _ _ _

theorem read_coding {n : ℕ} (e : d.flag n) :
    (d.up p l ready).span n (n+1) = coding (a.add p l) a.size n := by
  rw [up,Grid.ofEdge_adj (d.safe _ e).1.adj,added,mux,if_pos e]

theorem recover {j : ℕ} (hx : Legal x) (sep : (a.add p l).Separate x l)
    (ob : Obeys ((d.up p l ready).tail j) x) :
    x ≼ₜ follow x (p.bits.eval x) := by
  let f (i : ℕ) := d.on (j+i)
  have cf : C f := by unfold f; fun_prop
  have lt i : j+i < f i := d.le _
  refine decode_tr cf (fun i => by have := lt i; omega) ?_
  intro i
  have s : d.flag (f i) := d.active _
  have e := (d.safe _ s).1
  have le := lt i
  have b := ob (f i) (f i+1)
    ⟨⟨by omega,e.left⟩,⟨by omega,e.right⟩,e.lt⟩
  change pref x (f i+1) ∈ ((d.up p l ready).span (f i) (f i+1)).E at b
  rw [d.read_coding p l ready s] at b
  have z := recover_level hx sep (show a.size < (a.add p l).size by simp)
    (cut_add a p l) (ready _ e.left) b
  rw [dir_add] at z
  exact z

end Grid.Split
end Yates
