import Yates.Bound

/-!
# When disjoint histories cannot be separated

A site records the current block and two histories with disjoint
sets of endpoints. If all one-grade refinements still allow a collision,
merging lets the two sides of the collision come from different refinements.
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

variable {F : Cond a} {p : Table}

structure Site (F : Cond a) where
  r : ℕ
  s : ℕ
  k : ℕ
  X : Bl
  h₀ : Word
  h₁ : Word
  d : Demand F.grid r s X
  grade : X.grade = k+1
  dis : Disjoint (V h₀) (V h₁)

namespace Site

variable {L : Site F}

def ext (L : Site F) (t : ℕ) := Bl.comp a L.s L.X (F.grid.span L.s t)

def Lower (L : Site F) (t : ℕ) (Y : Bl) : Prop :=
  Interval F.grid.cut L.s t ∧ State a L.r t Y ∧ Bl.Below a Y (L.ext t) ∧ Y.grade = L.k

@[fun_prop] theorem lowerC (L : Site F) {n : I → ℕ} {f : I → Bl}
    (hn : C n) (hf : C f) : C fun i => L.Lower (n i) (f i) := by
  unfold Lower ext
  fun_prop

theorem extended (L : Site F) (e : Interval F.grid.cut L.s t) :
    Demand F.grid L.r t (L.ext t) := L.d.comp (F.grid.original e)

theorem Lower.demand (e : L.Lower t Y) : Demand F.grid L.r t Y :=
  (L.extended e.1).shrink e.2.1 e.2.2.1

theorem Lower.earlier (e : L.Lower t Y) (h : pref x t ∈ Y.E) :
    pref x L.s ∈ L.X.E := L.d.left (F.grid.original e.1) (e.2.2.1.ext h)

theorem Lower.append (e : L.Lower t Y) (g : Interval F.grid.cut t m) :
    L.Lower m (Bl.comp a t Y (F.grid.span t m)) := by
  refine ⟨e.1.join g,e.2.1.comp (F.grid.valid g),?_,e.2.2.2⟩
  unfold ext
  rw [F.grid.join e.1 g,← Bl.comp_assoc _ _ _ _ e.1.le]
  exact e.2.2.1.comp (Bl.Below.refl _ _) _

def At (L : Site F) (t : ℕ) (Y : Bl) (h : Word) (x : RealN) :=
  x ∈ F.P ∧ pref x t ∈ Y.E ∧ pref x L.r = h

def Opp (L : Site F) (p : Table) (t : ℕ) (Y : Bl) :=
  ∃ x y, L.At t Y L.h₀ x ∧ L.At t Y L.h₁ y ∧ p.eval x = p.eval y

def Stall (L : Site F) (p : Table) :=
  ∀ ⦃t Y⦄, L.Lower t Y → L.Opp p t Y

theorem Stall.cross (no : L.Stall p) (l : L.Lower s Y) (r : L.Lower t Z) :
    ∃ x y, L.At s Y L.h₀ x ∧ L.At t Z L.h₁ y ∧ p.eval x = p.eval y := by
  obtain ⟨m,hm,b⟩ := F.grid.later (max s t)
  have e : Interval F.grid.cut s m := ⟨l.1.right,hm,by omega⟩
  have f : Interval F.grid.cut t m := ⟨r.1.right,hm,by omega⟩
  have g := l.append e
  have h := r.append f
  obtain ⟨B,v,u,k,d₀,d₁⟩ := merge_blocks L.dis (L.extended g.1).st g.2.1 h.2.1
    g.2.2.1 h.2.2.1 (g.2.2.2.trans h.2.2.2.symm)
  obtain ⟨x,y,⟨a₀,b₀,c₀⟩,⟨a₁,b₁,c₁⟩,w⟩ :=
    no (t:=m) (Y:=B) ⟨g.1,v,u,k.trans g.2.2.2⟩
  have q := g.demand.int.le
  refine ⟨x,y,⟨a₀,?_,c₀⟩,⟨a₁,?_,c₁⟩,w⟩
  · apply l.demand.left (F.grid.original e)
    apply d₀ _ b₀
    rwa [take_pref _ q]
  · apply r.demand.left (F.grid.original f)
    apply d₁ _ b₁
    rwa [take_pref _ q]

def Decided (L : Site F) (p : Table) (φ : RealN → Prop) :=
  ∃ t Y, L.Lower t Y ∧ ∀ y, L.At t Y L.h₁ y → φ (p.eval y)

theorem Stall.realize {φ : RealN → Prop} (no : L.Stall p) (d : L.Decided p φ)
    (g : L.Lower t X) : ∃ x, L.At t X L.h₀ x ∧ φ (p.eval x) := by
  obtain ⟨_,_,l,u⟩ := d
  obtain ⟨x,y,h,k,e⟩ := no.cross g l
  exact ⟨x,h,by rw [e]; exact u _ k⟩

def Witness (L : Site F) (p : Table) (i : ℕ) (d : ℕ × Bl × ℕ) : Prop :=
  L.Lower d.1 d.2.1 ∧ p.useN i ≤ d.1 ∧
    All d.2.1.E fun v => IfP (v.take L.r = L.h₁) (p.atW v i = d.2.2)

theorem witnessC (L : Site F) (p : Table) :
    C fun z : ℕ × ℕ × Bl × ℕ => L.Witness p z.1 z.2 := by
  unfold Witness
  fun_prop

theorem Stall.bit (no : L.Stall p) (bin : ∀ x, Binary (p.eval x)) (i : ℕ) :
    ∃ d, L.Witness p i d := by
  obtain ⟨t,b,u⟩ := F.grid.later (max L.s (p.useN i))
  have a : Interval F.grid.cut L.s t := ⟨L.d.int.right,b,by omega⟩
  have j : p.useN i ≤ t := by omega
  have v := (L.extended a).st
  have c (w) (hw : w ∈ (L.ext t).E) : p.atW w i ∈ Finset.range 2 := by
    have l : p.useN i ≤ w.length := by rw [H_len (v.sub hw)]; exact j
    apply Finset.mem_range.mpr
    have z := bin (pad w) i
    unfold Table.eval at z
    rw [pref_pad_of_le l] at z
    exact z
  obtain ⟨Y,st,f,g,h⟩ := decide_color v L.grade (fun w => p.atW w i)
    (Finset.range 2) (by simp) c
  have d : L.Lower t Y := ⟨a,st,f,g⟩
  obtain ⟨_,y,_,⟨_,e,r⟩,_⟩ := no d
  refine ⟨(t,Y,p.atW (pref y t) i),d,j,?_⟩
  intro w hw o
  exact h w hw _ e (by rw [take_pref y d.demand.int.le]; exact o.trans r.symm)

theorem Stall.bits (no : L.Stall p) (bin : ∀ x, Binary (p.eval x)) :
    ∃ w : ℕ → ℕ, C w ∧ ∀ i, L.Decided p (fun y => y i = w i) := by
  obtain ⟨f,cf,g⟩ := C.choose (p:=L.Witness p) (L.witnessC p) (no.bit bin)
  refine ⟨fun i => (f i).2.2,by fun_prop,fun i => ?_⟩
  obtain ⟨d,b,h⟩ := g i
  refine ⟨_,_,d,?_⟩
  rintro x ⟨hx,s,r⟩
  have t := h _ s (by rwa [take_pref x d.demand.int.le])
  unfold Table.atW at t
  rw [take_pref _ b] at t
  exact t

/-- A four-color decision proves closure under intersection. The two
tests can be decided together at the cost of only one grade. -/
theorem Stall.inter (no : L.Stall p) {φ ψ : RealN → Prop}
    (d : L.Decided p φ) (e : L.Decided p ψ) (n : ℕ)
    (dep : ∀ x y, pref x n = pref y n → (φ x,ψ x) = (φ y,ψ y)) :
    L.Decided p (fun y => φ y ∧ ψ y) := by
  obtain ⟨t,b,u⟩ := F.grid.later (max L.s (p.bound n))
  have a : Interval F.grid.cut L.s t := ⟨L.d.int.right,b,by omega⟩
  have j : p.bound n ≤ t := by omega
  let f := fun y => (φ y,ψ y)
  let c := fun v => f (p.eval (pad v))
  obtain ⟨Y,st,r,g,h⟩ := decide_color (L.extended a).st L.grade c
    Finset.univ (by simp [Fintype.card_prod]) (by simp)
  have l : L.Lower t Y := ⟨a,st,r,g⟩
  have proj (x : RealN) : c (pref x t) = f (p.eval x) := by
    apply dep
    apply p.congr _ j
    simpa using pref_pad (pref x t)
  have fixed {z u : RealN} {q : Word} (hz : L.At t Y q z) (hu : L.At t Y q u) :
      f (p.eval z) = f (p.eval u) := by
    rw [← proj,← proj]
    apply h _ hz.2.1 _ hu.2.1
    rw [take_pref _ l.demand.int.le,take_pref _ l.demand.int.le,hz.2.2,hu.2.2]
  obtain ⟨z₀,h₀,d₀⟩ := no.realize d l
  obtain ⟨z₁,h₁,d₁⟩ := no.realize e l
  obtain ⟨x,y,hx,hy,eq⟩ := no l
  refine ⟨_,_,l,fun v hv => ?_⟩
  have hz : f (p.eval x) = f (p.eval v) := by rw [eq]; exact fixed hy hv
  exact ⟨Eq.mp (congrArg Prod.fst ((fixed h₀ hx).trans hz)) d₀,
    Eq.mp (congrArg Prod.snd ((fixed h₁ hx).trans hz)) d₁⟩

theorem Stall.prefixes (no : L.Stall p) {w : RealN}
    (bits : ∀ i, L.Decided p (fun y => y i = w i)) (n : ℕ) :
    L.Decided p (fun y => pref y n = pref w n) := by
  induction n with
  | zero =>
    obtain ⟨t,Y,h,_⟩ := bits 0
    exact ⟨_,_,h,by simp⟩
  | succ n ih =>
    have dep (x y : RealN) (b : pref x (n+1) = pref y (n+1)) :
        (pref x n = pref w n,x n = w n) = (pref y n = pref w n,y n = w n) := by
      rw [pref_mono b (Nat.le_succ _),pref_eq.mp b _ (Nat.lt_succ_self _)]
    obtain ⟨t,Y,h,g⟩ := no.inter ih (bits n) (n+1) dep
    refine ⟨_,_,h,fun y hy => ?_⟩
    obtain ⟨a,b⟩ := g y hy
    rw [pref_succ,pref_succ,a,b]

theorem impose (L : Site F) (e : Demand (F.grid.tail L.s) r t Y) :
    ∃ Z, L.Lower t Z ∧ Z.E ⊆ Y.E := by
  have q := e.of_refines (F.grid.tail_refines _)
  obtain ⟨W,d,s⟩ := q.before L.d.int.right e.int.left.1
  have b : L.k ≤ (Bl.comp a L.s L.X W).grade := by
    rw [Bl.comp_grade,L.grade]; omega
  have c := (L.d.comp d).st.weakenGrade b
  have v : Bl.Below a _ (L.ext t) := (Bl.Below.refl a L.X).comp d.below L.s
  exact ⟨_,⟨d.int,c,(Bl.change_below b le_rfl (Finset.Subset.refl _)).trans v,rfl⟩,
    fun _ h => s ((Bl.comp_E (a:=a)).mp h).1⟩

theorem Stall.room (no : L.Stall p) {w : RealN}
    (bits : ∀ i, L.Decided p (fun y => y i = w i)) :
    Room (F.P ∩ {x | p.eval x = w}) (F.grid.tail L.s) := by
  intro r t Y d
  obtain ⟨Z,g,u⟩ := L.impose d
  have h (n : ℕ) : ∃ x ∈ F.P, pref x t ∈ Y.E ∧ pref (p.eval x) n = pref w n := by
    obtain ⟨x,hx,a⟩ := no.realize (no.prefixes bits n) g
    exact ⟨x,hx.1,u hx.2.1,a⟩
  choose f hf q z using h
  obtain ⟨x,hx⟩ := extract_fits (s:=widths) (f:=f)
    (Filter.Eventually.of_forall fun i => (F.legal _ (hf i)).1)
  refine ⟨x,⟨F.ec.limit hx (Filter.Eventually.of_forall hf),?_⟩,?_⟩
  · apply pref_unique
    intro n
    obtain ⟨j,l,a⟩ := ((late n).and (hx.table p n)).exists
    exact a.symm.trans (pref_mono (z j) l)
  · obtain ⟨j,e⟩ := (hx t).exists
    rw [← e]
    exact q j

end Site

def ConstantOnSub (F : Cond a) (p : Table) : Prop :=
  ∃ E : Cond a, E.P ⊆ F.P ∧ ∃ w : ℕ → ℕ, C w ∧ ∀ x ∈ E.P, p.eval x = w

theorem Site.Stall.constant {L : Site F} (no : L.Stall p) (bin : ∀ x, Binary (p.eval x)) :
    ConstantOnSub F p := by
  obtain ⟨w,c,b⟩ := no.bits bin
  exact ⟨(F.tail L.s).cut (EC.constOutput p c) (no.room b),
    fun _ h => h.1,w,c,fun _ h => h.2⟩

end Yates
