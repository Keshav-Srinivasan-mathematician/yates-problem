import Yates.Guides

/-!
# States on finite intervals

A block stores all the histories allowed at its right endpoint.
Take a prefix to restrict to a specific left history.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset Pull.dPull

structure Bl where
  grade : ℕ
  L : Pull
  refs : List Pull
  E : WS

namespace Bl

abbrev Data := ℕ × Pull × List Pull × WS

def tuple (X : Bl) : Data := (X.grade,X.L,X.refs,X.E)
def fromData (z : Data) : Bl := ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩

instance dBl : D Bl where
  num X := num X.tuple
  readN n := fromData (readN n)
  read_num X := by rw [D.read_num]; rfl
  norm := D.norm (X:=Data)

instance : Inhabited Bl := ⟨⟨0,default,[],∅⟩⟩

variable {I : Type} [D I]
@[fun_prop] theorem tupleC : C tuple := by unfold C; exact D.norm (X:=Data)
@[fun_prop] theorem fromC : C fromData := by unfold C; exact D.norm (X:=Data)
@[fun_prop] theorem gradeC : C grade := tupleC.fst
@[fun_prop] theorem LC : C L := tupleC.snd.fst
@[fun_prop] theorem refsC : C refs := tupleC.snd.snd.fst
@[fun_prop] theorem allowedC : C E := tupleC.snd.snd.snd

@[fun_prop] theorem mkC {k : I → ℕ} {f : I → Pull} {l : I → List Pull} {e : I → WS}
    (hk : C k) (hf : C f) (hl : C l) (he : C e) : C fun i => Bl.mk (k i) (f i) (l i) (e i) :=
  fromC.comp (hk.pair (hf.pair (hl.pair he)))

def ref (X : Bl) (i : ℕ) := X.refs.getD i default

@[fun_prop] theorem refC {f : I → Bl} {n : I → ℕ} (hf : C f) (hn : C n) :
    C fun i => (f i).ref (n i) := by unfold ref; fun_prop

def comp (a : Club) (s : ℕ) (X Y : Bl) : Bl :=
  ⟨X.grade, X.L.comp Y.L, pref (fun i => (X.ref i).comp (Y.ref i)) a.size,
    Y.E.filter (fun u => u.take s ∈ X.E)⟩

@[fun_prop] theorem compC (a : Club) {s : I → ℕ} {f g : I → Bl}
    (hs : C s) (hf : C f) (hg : C g) : C fun i => comp a (s i) (f i) (g i) := by
  unfold comp; fun_prop

variable {a : Club} {r s t m n i j k : ℕ} {X Y Z : Bl} {h u v w : Word}

@[simp] theorem comp_grade : (comp a s X Y).grade = X.grade := rfl
@[simp] theorem comp_L : (comp a s X Y).L = X.L.comp Y.L := rfl
theorem comp_ref (hi : i < a.size) : (comp a s X Y).ref i = (X.ref i).comp (Y.ref i) :=
  getD_pref _ hi _
@[simp] theorem comp_E : h ∈ (comp a s X Y).E ↔ h ∈ Y.E ∧ h.take s ∈ X.E :=
  Finset.mem_filter

theorem comp_assoc (a : Club) (X Y Z : Bl) (e : s ≤ t) :
    comp a t (comp a s X Y) Z = comp a s X (comp a t Y Z) := by
  unfold comp
  simp only [Bl.mk.injEq, Pull.assoc, true_and]
  constructor
  · apply pref_eq.mpr
    intro i hi
    simp only [ref,getD_pref _ hi,Pull.assoc]
  · ext w; simp [List.take_take,min_eq_left e,and_assoc]

structure Below (a : Club) (X Y : Bl) : Prop where
  grade : X.grade ≤ Y.grade
  ord : X.L ≤ Y.L
  ref : ∀ i < a.size, X.ref i = Y.ref i
  ext : X.E ⊆ Y.E

@[refl] theorem Below.refl (a : Club) (X : Bl) : Below a X X :=
  ⟨le_rfl,le_rfl,fun _ _ => rfl,Finset.Subset.refl _⟩

theorem Below.trans (p : Below a X Y) (q : Below a Y Z) : Below a X Z :=
  ⟨p.grade.trans q.grade,p.ord.trans q.ord,fun i hi => (p.ref i hi).trans (q.ref i hi),
    p.ext.trans q.ext⟩

theorem Below.comp {X' Y' : Bl} (p : Below a X X') (q : Below a Y Y') (s : ℕ) :
    Below a (Bl.comp a s X Y) (Bl.comp a s X' Y') := by
  refine ⟨p.grade,Pull.comp_mono p.ord q.ord,fun i hi => ?_,?_⟩
  · rw [comp_ref hi,comp_ref hi,p.ref _ hi,q.ref _ hi]
  · intro w hw
    rw [comp_E] at hw ⊢
    exact ⟨q.ext hw.1,p.ext hw.2⟩

@[fun_prop] theorem belowC (a : Club) {f g : I → Bl} (hf : C f) (hg : C g) :
    C fun i => Below a (f i) (g i) := by
  have r : C fun z => ∀ i < a.size, (f z).ref i = (g z).ref i := by
    apply C.all_fixed; intro; intro; fun_prop
  have u : C fun z => (f z).grade ≤ (g z).grade ∧ (f z).L ≤ (g z).L ∧
    (∀ i < a.size, (f z).ref i = (g z).ref i) ∧ (f z).E ⊆ (g z).E := by
    refine C.and (by fun_prop) (C.and (by fun_prop) (C.and r (by fun_prop)))
  exact u.of_eq (fun _ => propext ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.grade,h.ord,h.ref,h.ext⟩⟩)

end Bl

attribute [local irreducible] Bl.dBl

open Club

variable {a : Club} {n r s t i j k m : ℕ} {X Y Z : Bl} {h u v w : Word}
    {S T U : WS} {I : Type} [D I]

/-- The type of a request is determined at the root (h,u); w is
the current descendant of u. -/
def Ask (a : Club) (t k : ℕ) (X : Bl) (h u w : Word) (U : WS) :=
  (a.Ordinary h u → w ∈ X.L U) ∧
  ∀ i < a.size, a.Special i h u → Co t (X.ref i) w k U

def Request (a : Club) (t k : ℕ) (X : Bl) (h : Word) (U : WS) :=
  ∀ w ∈ V h, Ask a t k X h w w U

def Solves (r : ℕ) (E : WS) (h : Word) (U : WS) :=
  ∃ x ∈ E, x.take r = h ∧ V x ⊆ U

def Product (a : Club) (r t k : ℕ) (X : Bl) :=
  ∀ h ∈ H r, ∀ U, Request a t k X h U → Solves r X.E h U

/-- A product property with all request types frozen at depth n.
This version composes even when crossing disjoint failed trials. -/
def Serves (a : Club) (n r t k : ℕ) (X : Bl) :=
  ∀ h ∈ H r, ∀ U,
    (∀ w ∈ V h, Ask a t k X (h.take n) (w.take n) w U) → Solves r X.E h U

theorem ask_ord (o : a.Ordinary h u) :
    Ask a t k X h u w U ↔ w ∈ X.L U :=
  ⟨fun h => h.1 o,fun h => ⟨fun _ => h,fun _ hi v => (o _ hi v).elim⟩⟩

theorem ask_sp (ha : a.Ready h.length) (sp : a.Special i h u) :
    Ask a t k X h u w U ↔ Co t (X.ref i) w k U := by
  refine ⟨fun h => h.2 i sp.1 sp,fun h => ⟨fun o => (sp.not_ord o).elim,?_⟩⟩
  intro j hj t
  rw [sp.unique ha t] at h; exact h

theorem Ask.push (h : Ask a t k X u v w U) (p : Local r t X.L)
    (e : U ∩ Cone t w ⊆ S) : Ask a t k X u v w S :=
  ⟨fun o => p.push (h.1 o) e,fun i hi b => (h.2 i hi b).push e⟩

theorem Request.push (q : Request a t k X h U) (p : Local r t X.L)
    (e : ∀ w ∈ V h, U ∩ Cone t w ⊆ S) : Request a t k X h S :=
  fun _ hw => (q _ hw).push p (e _ hw)

theorem Solves.mono {E E' : WS} (q : Solves r E h U) (a : E ⊆ E') (b : U ⊆ S) :
    Solves r E' h S := by
  obtain ⟨x,hx,p,t⟩ := q
  exact ⟨x,a hx,p,t.trans b⟩

theorem Serves.toProduct (g : Serves a r r t k X) : Product a r t k X := by
  intro h hh U q
  apply g _ hh U
  intro w hw
  have l := H_len hh
  rw [List.take_of_length_le l.le,List.take_of_length_le ((V_len hw).trans l).le]
  exact q w hw

@[fun_prop] theorem askC (a : Club) {t k : I → ℕ} {f : I → Bl} {h u w : I → Word} {S : I → WS}
    (ht : C t) (hk : C k) (hf : C f) (hh : C h) (hu : C u) (hw : C w) (hs : C S) :
    C fun j => Ask a (t j) (k j) (f j) (h j) (u j) (w j) (S j) := by
  unfold Ask
  refine C.and (C.imp (by fun_prop) (by fun_prop)) ?_
  apply C.all_fixed
  intro i hi
  exact C.imp (by fun_prop) (by fun_prop)

@[fun_prop] theorem requestC (a : Club) {t k : I → ℕ} {f : I → Bl} {h : I → Word} {S : I → WS}
    (ht : C t) (hk : C k) (hf : C f) (hh : C h) (hs : C S) :
    C fun j => Request a (t j) (k j) (f j) (h j) (S j) := by
  change C fun j => All (V (h j)) (fun w => Ask a (t j) (k j) (f j) (h j) w w (S j))
  fun_prop

@[fun_prop] theorem solvesC {r : I → ℕ} {E S : I → WS} {h : I → Word}
    (hr : C r) (he : C E) (hh : C h) (hs : C S) :
    C fun j => Solves (r j) (E j) (h j) (S j) := by
  change C fun j => Ex (E j) (fun x => x.take (r j) = h j ∧ V x ⊆ S j)
  fun_prop

def ProductTest (a : Club) (r t k : ℕ) (X : Bl) :=
  All (H r) (fun h => All (W t).powerset (fun S =>
    IfP (Request a t k X h S) (Solves r X.E h S)))

theorem product_iff (p : Local r t X.L) :
    Product a r t k X ↔ ProductTest a r t k X := by
  refine ⟨fun h w hw S _ => h w hw S,fun h u hu U e => ?_⟩
  have g := h u hu (U ∩ W t) (Finset.mem_powerset.mpr Finset.inter_subset_right)
    (e.push p fun w _ => Finset.inter_subset_inter (Finset.Subset.refl _) (cone_sub _ w))
  exact g.mono (Finset.Subset.refl _) Finset.inter_subset_left

@[fun_prop] theorem testC (a : Club) {r t k : I → ℕ} {f : I → Bl} (hr : C r)
    (ht : C t) (hk : C k) (hf : C f) :
    C fun i => ProductTest a (r i) (t i) (k i) (f i) := by unfold ProductTest; fun_prop

theorem Serves.comp (A : Serves a n r s k X) (D : Serves a n s t k Y)
    (rs : r ≤ s) (loc : Local r s X.L) (Sx : X.E ⊆ H s) (rdy : a.Ready n) (le : n ≤ r) :
    Serves a n r t k (Bl.comp a s X Y) := by
  intro h hh U b
  let M := (W s).filter (fun v => Ask a t k Y (h.take n) (v.take n) v U)
  have ready : a.Ready (h.take n).length := by rwa [List.length_take,H_len hh,min_eq_left le]
  have mid : ∀ w ∈ V h, Ask a s k X (h.take n) (w.take n) w M := by
    intro w hw
    have p (v) (e : v ∈ Cone s w) : v.take n = w.take n := by
      have a := cone_root e (V_sub hh hw)
      rw [← a,List.take_take,min_eq_left le]
    constructor
    · intro o
      have t := (b w hw).1 o
      rw [Bl.comp_L,Pull.comp_apply] at t
      -- positivity at the root only needs the section above w
      apply loc.push t
      intro v hv
      obtain ⟨d,e⟩ := Finset.mem_inter.mp hv
      apply Finset.mem_filter.mpr
      refine ⟨(cone_mem.mp e).1,?_⟩
      rw [p v e]; exact (ask_ord o).mpr d
    · intro i hi g
      have e := (b w hw).2 i hi g
      rw [Bl.comp_ref hi] at e
      apply (e.comp s).push
      intro v hv
      obtain ⟨b,d⟩ := Finset.mem_inter.mp hv
      obtain ⟨a,b⟩ := Finset.mem_filter.mp b
      apply Finset.mem_filter.mpr
      refine ⟨a,?_⟩
      rw [p v d]; exact (ask_sp ready g).mpr b
  obtain ⟨u,hu,eu,q⟩ := A h hh M mid
  have full : ∀ w ∈ V u, Ask a t k Y (u.take n) (w.take n) w U := by
    intro w hw
    have p : u.take n = h.take n := by rw [← eu,List.take_take,min_eq_left le]
    rw [p]; exact (Finset.mem_filter.mp (q hw)).2
  obtain ⟨v,hv,ev,d⟩ := D u (Sx hu) U full
  refine ⟨v,Bl.comp_E.mpr ⟨hv,by rwa [ev]⟩,?_,d⟩
  rw [← eu,← ev,List.take_take,min_eq_left rs]

structure State (a : Club) (r t : ℕ) (X : Bl) : Prop where
  lt : r < t
  ready : a.Ready r
  grade : X.grade ≤ G r
  loc : Local r t X.L
  norm : Norm r t X.L (B r X.grade)
  rel : ∀ i < a.size, Local r t (X.ref i) ∧ X.L ≤ X.ref i
  sub : X.E ⊆ H t
  prod : Product a r t (b r X.grade) X

@[fun_prop] theorem readyC (a : Club) : C a.Ready := by
  unfold Club.Ready
  apply C.all_fixed
  intro i hi
  refine C.and (by fun_prop) ?_
  simp_rw [← Nat.lt_succ_iff]
  apply C.all_fixed
  intro j hj; fun_prop

@[fun_prop] theorem stateC (a : Club) {n m : I → ℕ} {f : I → Bl}
    (hn : C n) (hm : C m) (hf : C f) :
    C fun i => State a (n i) (m i) (f i) := by
  let rel (j : I) := ∀ i < a.size, Local (n j) (m j) ((f j).ref i) ∧ (f j).L ≤ (f j).ref i
  have cr : C rel := by
    unfold rel
    apply C.all_fixed; intro; intro; fun_prop
  have c : C fun i => n i < m i ∧ a.Ready (n i) ∧ (f i).grade ≤ G (n i) ∧
      Local (n i) (m i) (f i).L ∧ Norm (n i) (m i) (f i).L (B (n i) (f i).grade) ∧
      rel i ∧ (f i).E ⊆ H (m i) ∧ ProductTest a (n i) (m i) (b (n i) (f i).grade) (f i) :=
    by fun_prop
  refine c.of_eq (fun i => propext ⟨?_,?_⟩)
  · rintro ⟨u,v,g,l,b,r,q,t⟩; exact ⟨u,v,g,l,b,r,q,(product_iff l).mpr t⟩
  · rintro ⟨u,v,g,l,b,r,q,t⟩; exact ⟨u,v,g,l,b,r,q,(product_iff l).mp t⟩

namespace State

theorem ready_at (A : State a r s X) (hh : h ∈ H r) : a.Ready h.length := by
  rw [H_len hh]; exact A.ready

theorem full (A : State a r s X) (hh : h ∈ H r) : Request a s (b r X.grade) X h (W s) := by
  intro w hw
  exact ⟨fun _ => A.norm.full (by have := B_min r X.grade; omega) (V_sub hh hw),
    fun _ _ _ => Co.full _ _ _ _⟩

theorem extend (A : State a r s X) (hh : h ∈ H r) :
    ∃ v ∈ X.E, List.take r v = h := by
  obtain ⟨v,hv,e,_⟩ := A.prod _ hh _ (A.full hh)
  exact ⟨_,hv,e⟩

theorem positive (A : State a r s X) (hh : h ∈ H r)
    (q : Request a s (b r X.grade) X h U) (hw : w ∈ V h) : w ∈ X.L U := by
  rcases a.ordinary_or h w with o|⟨i,g⟩
  · exact (q _ hw).1 o
  · exact ((q _ hw).2 i g.1 g).pos (A.rel i g.1).2 (A.norm _ (V_sub hh hw)) (b_lt_B _ _)

theorem serves (A : State a r s X) (e : n ≤ r) (d : a.Ready n) (le : k ≤ b r X.grade) :
    Serves a n r s k X := by
  intro h hh U q
  apply A.prod _ hh U
  intro w hw
  constructor
  · intro _
    rcases a.ordinary_or (h.take n) (w.take n) with o|⟨i,g⟩
    · exact (q _ hw).1 o
    · have p := (q _ hw).2 i g.1 g
      exact p.pos (A.rel i g.1).2 (A.norm _ (V_sub hh hw))
        (lt_of_le_of_lt (Nat.add_le_add_right le 1) (b_lt_B _ _))
  · intro i hi g
    exact ((q _ hw).2 i hi (g.take d hh hw e)).mono le (Finset.Subset.refl _)

theorem comp (A : State a r s X) (D : State a s t Y) : State a r t (Bl.comp a s X Y) := by
  have l := B_later A.lt A.grade Y.grade
  have v := b_lt_B r X.grade
  have u := b_lt_B s Y.grade
  refine ⟨A.lt.trans D.lt,A.ready,A.grade,A.loc.comp D.loc,?_,?_,?_,?_⟩
  · exact A.norm.comp (D.norm.mono (by omega))
  · intro i hi
    rw [Bl.comp_ref hi]
    exact ⟨(A.rel _ hi).1.comp (D.rel _ hi).1,Pull.comp_mono (A.rel _ hi).2 (D.rel _ hi).2⟩
  · exact fun _ h => D.sub (Bl.comp_E.mp h).1
  · have h := A.serves le_rfl A.ready le_rfl
    exact (h.comp (D.serves A.lt.le A.ready (by omega)) A.lt.le A.loc A.sub A.ready le_rfl).toProduct

end State

def Bl.change (X : Bl) (k : ℕ) (F : Pull) (E : WS) : Bl := ⟨k,F,X.refs,E⟩

theorem Bl.change_below {F : Pull} (g : k ≤ X.grade) (p : F ≤ X.L) (e : U ⊆ X.E) :
    Bl.Below a (X.change k F U) X :=
  ⟨g,p,fun _ _ => rfl,e⟩

theorem State.change {F : Pull} (A : State a r t X)
    (g : k ≤ X.grade) (p : F ≤ X.L) (e : U ⊆ X.E) (l : Local r t F) (n : Norm r t F (B r k))
    (q : Product a r t (b r k) (X.change k F U)) :
    State a r t (X.change k F U) :=
  ⟨A.lt,A.ready,g.trans A.grade,l,n,fun i hi =>
    ⟨(A.rel i hi).1,p.trans (A.rel i hi).2⟩,e.trans A.sub,q⟩

theorem State.weakenGrade (A : State a r t X) (g : k ≤ X.grade) :
    State a r t (X.change k X.L X.E) := by
  refine A.change g le_rfl (Finset.Subset.refl _) A.loc (A.norm.mono (B_mono _ g)) ?_
  intro h hh U q
  apply A.prod _ hh U
  intro w hw
  exact ⟨(q _ hw).1,fun i hi v =>
    ((q _ hw).2 i hi v).mono (b_mono _ g) (Finset.Subset.refl _)⟩
end Yates
