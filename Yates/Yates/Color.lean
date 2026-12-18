import Yates.Fresh

/-!
# Finite colorings and amalgamation

A single loss of grade suffices to decide a finite coloring at
each initial history. During the finite induction, a successful test
raises the threshold, while a failed one shrinks the reservoirs.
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

namespace Painting

variable {α : Type} {f : Word → α} {c : α} {D D' : Word → WS} {e e' d : ℕ}

def Win (X : Bl) (r : ℕ) (f : Word → α) (h : Word) (c : α) (U : WS) :=
  ∃ v ∈ X.E, v.take r = h ∧ V v ⊆ U ∧ f v = c

def Priv (a : Club) (X : Bl) (r t k : ℕ) (h : Word) (U : WS) :=
  ∀ w ∈ V h, ∀ i < a.size, a.Special i h w → Co t (X.ref i) w (b r k) U

def Pass (a : Club) (X : Bl) (r t k : ℕ) (f : Word → α) (h : Word) (c : α)
    (D : Word → WS) (e : ℕ) :=
  ∀ U, (∀ w ∈ V h, a.Ordinary h w → Thick X.L w e (D w ∩ U)) →
    Priv a X r t k h U → Win X r f h c U

def Fail (a : Club) (X : Bl) (r t k : ℕ) (f : Word → α) (h : Word) (c : α)
    (D : Word → WS) :=
  ∃ U, (∀ w ∈ V h, a.Ordinary h w → D w ⊆ U) ∧ Priv a X r t k h U ∧ ¬Win X r f h c U

def Done (a : Club) (X : Bl) (r t k : ℕ) (f : Word → α) (h : Word) (c : α)
    (D : Word → WS) (e : ℕ) :=
  Pass a X r t k f h c D e ∨ Fail a X r t k f h c D

def Plenty (X : Bl) (r B e d : ℕ) (D : Word → WS) :=
  ∀ w ∈ W r, Thick X.L w (e * B^(2^d)) (D w)

theorem Done.mono (g : Done a X r t k f h c D e) (p : D' ≤ D) (q : e ≤ e') :
    Done a X r t k f h c D' e' := by
  rcases g with g|⟨u,b,d,r⟩
  · left
    intro U h y
    apply g U _ y
    intro w hw s
    exact (h w hw s).mono q (Finset.inter_subset_inter (p w) (Finset.Subset.refl _))
  · exact .inr ⟨_,fun w b' d' => (p w).trans (b w b' d'),d,r⟩

theorem one_test (bd : Plenty X r (B r k) e (d+1) D)
    (f : Word → α) (h : Word) (c : α) (t : ℕ) (a : Club) :
    ∃ D' ≤ D, ∃ e' ≥ e, Plenty X r (B r k) e' d D' ∧ Done a X r t k f h c D' e' := by
  let u := e * B r k^(2^d)
  have ge : e ≤ u := Nat.le_mul_of_pos_right _ (pow_pos (by have := B_min r k; omega) _)
  have eq : e * B r k^(2^(d+1)) = u * B r k^(2^d) := by
    rw [pow_succ,mul_two,pow_add,← mul_assoc]
  by_cases q : Pass a X r t k f h c D u
  · refine ⟨D,le_rfl,u,ge,fun w hw => ?_, Or.inl q⟩
    rw [← eq]; exact bd _ hw
  · unfold Pass at q
    push_neg at q
    obtain ⟨U,p,v,s⟩ := q
    let D' := fun w => if w ∈ V h ∧ a.Ordinary h w then D w ∩ U else D w
    refine ⟨D',?_,e,le_rfl,?_,.inr ⟨U,?_,v,s⟩⟩
    · intro w; dsimp only [D']; split
      · exact Finset.inter_subset_left
      · exact Finset.Subset.refl _
    · intro w hw
      dsimp only [D']
      split
      · next a => exact p _ a.1 a.2
      · have b := bd w hw; rw [eq] at b
        exact b.mono (Nat.le_mul_of_pos_right _ (pow_pos (by have := B_min r k; omega) _))
          (Finset.Subset.refl _)
    · intro w hw ho
      simp [D',hw,ho]

theorem all_tests (a : Club) (t : ℕ) (f : Word → α) (C : Finset (Word × α))
    (p : Plenty X r (B r k) e C.card D) :
    ∃ D' ≤ D, ∃ e' ≥ e, Plenty X r (B r k) e' 0 D' ∧
      ∀ z ∈ C, Done a X r t k f z.1 z.2 D' e' := by
  induction C using Finset.induction_on generalizing D e with
  | empty => exact ⟨_,le_rfl,_,le_rfl,by simpa using p, by simp⟩
  | @insert z C hz ih =>
    rw [Finset.card_insert_of_notMem hz] at p
    obtain ⟨A,x,u,y,h,g⟩ := one_test p f z.1 z.2 t a
    obtain ⟨D',c,e',b,s,r⟩ := ih h
    refine ⟨_,c.trans x,_,y.trans b,s,?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact g.mono c b
    · exact r _ hw

theorem pass_exists (st : State a r t X) (gr : X.grade = k+1) (hh : h ∈ H r)
    (C : Finset α) (size : C.card ≤ 8) (color : ∀ x ∈ X.E, f x ∈ C)
    (sub : ∀ w ∈ W r, D w ⊆ Cone t w)
    (p : ∀ w ∈ W r, w ∈ X.L (D w))
    (d : ∀ c ∈ C, Done a X r t k f h c D e) :
    ∃ c ∈ C, Pass a X r t k f h c D e := by
  by_contra! g
  have q := fun c hc => (d c hc).resolve_left (g c hc)
  unfold Fail at q
  choose! u o s l using q
  let U := (W t).filter (fun v => ∀ c ∈ C, v ∈ u c)
  have a₀ : Request a t (b r X.grade) X h U := by
    intro w hw
    constructor
    · intro ow
      apply X.L.mono _ (p _ (V_sub hh hw))
      intro v hv
      exact Finset.mem_filter.mpr ⟨cone_sub t _ (sub _ (V_sub hh hw) hv),
        fun c hc => o c hc w hw ow hv⟩
    · intro i hi sp
      have z : Co t (X.ref i) w (C.card*b r k) U := by
        refine Co.iInter C u (fun c hc => s c hc _ hw i hi sp) ?_
        intro v hv t
        exact Finset.mem_filter.mpr ⟨(cone_mem.mp hv).1,t⟩
      rw [gr,b_succ]
      exact z.mono (Nat.mul_le_mul_right _ size) (Finset.Subset.refl _)
  obtain ⟨v,hv,r,x⟩ := st.prod h hh U a₀
  exact l _ (color _ hv) ⟨v,hv,r,fun y hy => (Finset.mem_filter.mp (x hy)).2 _ (color _ hv),rfl⟩

theorem make (st : State a r t X) (gr : X.grade = k+1) (C : Finset α)
    (size : C.card ≤ 8) (color : ∀ x ∈ X.E, f x ∈ C) :
    ∃ D : Word → WS, ∃ e : ℕ, (∀ w ∈ W r, D w ⊆ Cone t w) ∧ 1 < e ∧
    (∀ w ∈ W r, Thick X.L w ((e-1)*B r k) (D w)) ∧
    ∀ h ∈ H r, ∃ c ∈ C, Pass a X r t k f h c D e := by
  let A := (H r).product C
  have q : A.card ≤ budget r := by
    change ((H r).product C).card ≤ 8 * (H r).card
    rw [show ((H r).product C).card = _ from Finset.card_product (H r) C,mul_comm 8]
    exact Nat.mul_le_mul_left _ size
  have c : Plenty X r (B r k) 2 A.card (Cone t) := by
    intro w hw
    apply (st.norm w hw).mono _ (Finset.Subset.refl _)
    rw [gr]
    apply le_trans _ (B_budget _ _)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := B_min r k; omega)
      (Nat.pow_le_pow_right (by decide) q))
  obtain ⟨D,e,n,l,h,b⟩ := all_tests a t f A c
  have v : ∀ w ∈ W r, Thick X.L w (n * B r k) (D w) := by
    intro w hw
    simpa using h w hw
  refine ⟨D,n,fun w _ => e w,l,?_,?_⟩
  · intro w hw
    exact (v _ hw).mono (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Finset.Subset.refl _)
  · intro u hu
    refine pass_exists st gr hu C size color (fun w _ => e w) ?_
      (fun c hc => b (u,c) (Finset.mem_product.mpr ⟨hu,hc⟩))
    intro w hw
    apply (v w hw).pos
    have a := B_min r k
    exact lt_of_lt_of_le (by omega : 1 < n) (Nat.le_mul_of_pos_right _ (by omega))

end Painting

theorem decide_color {α : Type} (st : State a r t X) (gr : X.grade = k+1)
    (f : Word → α) (C : Finset α) (size : C.card ≤ 8) (color : ∀ x ∈ X.E, f x ∈ C) :
    ∃ Y, State a r t Y ∧ Bl.Below a Y X ∧ Y.grade = k ∧
      ∀ x ∈ Y.E, ∀ y ∈ Y.E, x.take r = y.take r → f x = f y := by
  obtain ⟨D,e,sub,p,h,q⟩ := Painting.make st gr C size color
  have ne : Nonempty α := ⟨f []⟩
  choose! g _ d using q
  let E := X.E.filter (fun x => f x = g (x.take r))
  let L := narrow r t X.L D e
  have b : k ≤ X.grade := by omega
  have s : E ⊆ X.E := Finset.filter_subset _ _
  have l : L ≤ X.L := narrow_le p
  refine ⟨X.change k L E, ?_, Bl.change_below b l s,rfl,?_⟩
  · apply st.change b l s (narrow_local p) (narrow_norm sub p h)
    intro u hu U v
    have z : Painting.Win X r f u (g u) U := by
      refine d u hu U ?_ (fun w hw => (v _ hw).2)
      intro w hw o
      have a := (mem_narrow.mp ((v _ hw).1 o)).2
      exact a.mono le_rfl (Finset.inter_subset_inter (Finset.Subset.refl _) Finset.inter_subset_left)
    obtain ⟨x,hx,t,a,c⟩ := z
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,by rwa [t]⟩,t,a⟩
  · intro x hx y hy t
    exact (Finset.mem_filter.mp hx).2.trans
      ((congrArg g t).trans (Finset.mem_filter.mp hy).2.symm)

/-- Use one system of requests on one set of words and a different
one on its complement. -/
def splice (r t : ℕ) (f : Word → Pull) :=
  build r t (fun w U => w ∈ f w U)

variable {f : Word → Pull}

theorem mem_splice (l : ∀ w ∈ W r, Local r t (f w)) :
    w ∈ splice r t f U ↔ w ∈ W r ∧ w ∈ f w U := by
  rw [splice,mem_build (p:=fun w U => w ∈ f w U)
    (fun w _ _ _ a b => (f w).mono a b)]
  exact ⟨fun p => ⟨p.1,(f w).mono Finset.inter_subset_left p.2⟩,
    fun p => ⟨p.1,(l _ p.1).cut p.2⟩⟩

theorem splice_local (l : ∀ w ∈ W r, Local r t (f w)) : Local r t (splice r t f) := by
  refine local_build (fun w _ _ _ a b => (f w).mono a b) ?_
  intro w hw; simp [(l _ hw).empty]

theorem splice_norm (l : ∀ w ∈ W r, Local r t (f w))
    (d : ∀ w ∈ W r, Norm r t (f w) k) : Norm r t (splice r t f) k := by
  intro w hw m mk e
  obtain ⟨A,b,c,s⟩ := e
  exact d _ hw _ hw _ mk ⟨A,b,fun U he a => c _ he ((mem_splice l).mpr ⟨hw,a⟩),s⟩

theorem merge_blocks {h₀ h₁ : Word} (dis : Disjoint (V h₀) (V h₁))
    (st : State a r t X) (p : State a r t Y) (q : State a r t Z)
    (y : Bl.Below a Y X) (z : Bl.Below a Z X) (eq : Y.grade = Z.grade) :
    ∃ D, State a r t D ∧ Bl.Below a D X ∧ D.grade = Y.grade ∧
      (∀ v ∈ D.E, v.take r = h₀ → v ∈ Y.E) ∧ (∀ v ∈ D.E, v.take r = h₁ → v ∈ Z.E) := by
  have ne : h₀ ≠ h₁ := by
    intro e; subst h₁
    obtain ⟨v,hv⟩ := V_nonempty h₀
    exact Finset.disjoint_left.mp dis hv hv
  let f (w : Word) := if w ∈ V h₀ then Y.L else Z.L
  let E := X.E.filter (fun v => (v.take r = h₀ → v ∈ Y.E) ∧ (v.take r = h₁ → v ∈ Z.E))
  have e : E ⊆ X.E := Finset.filter_subset _ _
  have l : ∀ w ∈ W r, Local r t (f w) := by
    intro w _; dsimp [f]; split
    · exact p.loc
    · exact q.loc
  have n : ∀ w ∈ W r, Norm r t (f w) (B r Y.grade) := by
    intro w _; dsimp [f]; split
    · exact p.norm
    · rw [eq]; exact q.norm
  have fl (w) : f w ≤ X.L := by
    dsimp [f]; split
    · exact y.ord
    · exact z.ord
  have g : splice r t f ≤ X.L := by
    intro U w hw
    exact Pull.le_iff.mp (fl w) U ((mem_splice l).mp hw).2
  refine ⟨X.change Y.grade (splice r t f) E,?_,Bl.change_below y.grade g e,rfl,
    fun _ hv => (Finset.mem_filter.mp hv).2.1, fun _ hv => (Finset.mem_filter.mp hv).2.2⟩
  apply st.change y.grade g e (splice_local l) (splice_norm l n)
  intro h hh U req
  by_cases a₀ : h = h₀
  · subst h
    have t : Request a t (b r Y.grade) Y h₀ U := by
      intro w hw
      constructor
      · intro o
        have x := ((mem_splice l).mp ((req w hw).1 o)).2
        simpa [f,hw] using x
      · intro i hi s; rw [y.ref _ hi]; exact (req _ hw).2 i hi s
    obtain ⟨v,hv,t,u⟩ := p.prod _ hh U t
    exact ⟨v,Finset.mem_filter.mpr ⟨y.ext hv,fun _ => hv,fun k => (ne (t.symm.trans k)).elim⟩,t,u⟩
  by_cases a₁ : h = h₁
  · subst h
    have t : Request a t (b r Z.grade) Z h₁ U := by
      intro w hw
      constructor
      · intro o
        have x := ((mem_splice l).mp ((req w hw).1 o)).2
        have b : w ∉ V h₀ := fun a => Finset.disjoint_left.mp dis a hw
        simpa [f,b] using x
      · intro i hi s; rw [z.ref _ hi,← eq]; exact (req _ hw).2 i hi s
    obtain ⟨v,hv,t,u⟩ := q.prod _ hh U t
    exact ⟨v,Finset.mem_filter.mpr ⟨z.ext hv,fun k => (a₀ (t.symm.trans k)).elim,fun _ => hv⟩,t,u⟩
  have t : Request a t (b r X.grade) X h U := by
    intro w hw
    exact ⟨fun o => Pull.le_iff.mp g _ ((req _ hw).1 o),fun i hi s =>
      ((req _ hw).2 i hi s).mono (b_mono _ y.grade) (Finset.Subset.refl _)⟩
  obtain ⟨v,hv,t,u⟩ := st.prod _ hh U t
  exact ⟨v,Finset.mem_filter.mpr ⟨hv,fun k => (a₀ (t.symm.trans k)).elim,
    fun k => (a₁ (t.symm.trans k)).elim⟩,t,u⟩

end Yates
