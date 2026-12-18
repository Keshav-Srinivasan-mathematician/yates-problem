import Yates.Site

/-!
# Separating equal-output fibers

If there is no computable constant subclass with room, spend at
most one grade on each disjoint pair. A finite certificate makes the
whole block searchable, with no need for effective individual choices.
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

def SplitPair (P : Set RealN) (p : Table) (r t : ℕ) (X : Bl) (z : Word × Word) : Prop :=
  ∀ x ∈ P, pref x t ∈ X.E → pref x r = z.1 →
  ∀ y ∈ P, pref y t ∈ X.E → pref y r = z.2 → p.eval x ≠ p.eval y

def Good (P : Set RealN) (p : Table) (r t : ℕ) (X : Bl) : Prop :=
  ∀ x ∈ P, pref x t ∈ X.E → ∀ y ∈ P, pref y t ∈ X.E →
    p.eval x = p.eval y → ¬Disjoint (V (pref x r)) (V (pref y r))

theorem split_pairs (bin : ∀ x, Binary (p.eval x)) (nc : ¬ConstantOnSub F p)
    (D : Finset (Word × Word)) (dis : ∀ z ∈ D, Disjoint (V z.1) (V z.2))
    (b : Demand F.grid r s X) (e : D.card ≤ X.grade) :
    ∃ t Y, Demand F.grid r t Y ∧ (∀ x, pref x t ∈ Y.E → pref x s ∈ X.E) ∧
      ∀ z ∈ D, SplitPair F.P p r t Y z := by
  induction D using Finset.induction_on generalizing s X with
  | empty => exact ⟨s,X,b,fun _ h => h,by simp⟩
  | @insert z D hz ih =>
    rw [Finset.card_insert_of_notMem hz] at e
    let L : Site F := ⟨r,s,X.grade-1,X,z.1,z.2,b,by omega,dis z (Finset.mem_insert_self _ _)⟩
    have no : ¬ L.Stall p := fun h => nc (h.constant bin)
    unfold Site.Stall at no
    push_neg at no
    obtain ⟨t,Y,g,u⟩ := no
    have c : D.card ≤ Y.grade := by rw [g.2.2.2]; change _ ≤ X.grade-1; omega
    obtain ⟨m,Z,h,q,v⟩ := ih (fun z hz => dis z (Finset.mem_insert_of_mem hz)) g.demand c
    refine ⟨m,Z,h,fun x hx => g.earlier (q _ hx),fun z' h' => ?_⟩
    rcases Finset.mem_insert.mp h' with rfl|w
    · intro x hx e₀ a₀ y hy e₁ a₁ eq
      exact u ⟨x,y,⟨hx,q _ e₀,a₀⟩,⟨hy,q _ e₁,a₁⟩,eq⟩
    · exact v _ w

theorem good_block (bin : ∀ x, Binary (p.eval x)) (nc : ¬ConstantOnSub F p)
    (d : F.grid.Free r) :
    ∃ t X, Demand F.grid r t X ∧ Good F.P p r t X := by
  let A := (H r).product (H r)
  let D := A.filter (fun z => Disjoint (V z.1) (V z.2))
  have b : D.card ≤ (F.grid.span r (r+1)).grade := by
    rw [d.grade d.1,G_eq,pow_two]
    apply (Finset.card_filter_le _ _).trans
    exact (Finset.card_product (H r) (H r)).le.trans (Nat.le_succ _)
  obtain ⟨t,X,e,_,q⟩ := split_pairs bin nc D (fun _ h => (Finset.mem_filter.mp h).2)
    (F.grid.original d.1) b
  refine ⟨_,_,e,fun x hx a y hy b eq dis => ?_⟩
  have z : (pref x r,pref y r) ∈ D := Finset.mem_filter.mpr
    ⟨mem_prod.mpr ⟨(F.legal x hx).1.hist r,(F.legal y hy).1.hist r⟩,dis⟩
  exact q _ z x hx a rfl y hy b rfl eq

namespace Approx

def lengthAt (p : Table) (t n : ℕ) : ℕ := max t (max n (p.bound n))

def Cert (B : Approx P) (p : Table) (r t : ℕ) (X : Bl) (n : ℕ) : Prop :=
  All (B.level (lengthAt p t n)) fun u =>
  All (B.level (lengthAt p t n)) fun v =>
    IfP (u.take t ∈ X.E ∧ v.take t ∈ X.E ∧ p.segment u n = p.segment v n)
      (¬Disjoint (V (u.take r)) (V (v.take r)))

@[fun_prop] theorem certC (B : Approx P) (p : Table) {r t n : I → ℕ} {f : I → Bl}
    (hr : C r) (ht : C t) (hf : C f) (hn : C n) :
    C fun i => B.Cert p (r i) (t i) (f i) (n i) := by
  unfold Cert lengthAt; fun_prop

theorem Cert.good {B : Approx P} (h : B.Cert p r t X n) (e : r ≤ t) : Good P p r t X := by
  intro x hx u y hy v eq
  have l : t ≤ lengthAt p t n := le_max_left _ _
  have d : p.bound n ≤ lengthAt p t n := by unfold lengthAt; omega
  have b := h _ (B.path hx _) _ (B.path hy _)
  unfold IfP at b
  rw [take_pref _ l,take_pref _ l,p.segment_pref x d,p.segment_pref y d,eq,
    take_pref _ (e.trans l),take_pref _ (e.trans l)] at b
  exact b ⟨u,v,rfl⟩

theorem seg_pad (h : p.bound n ≤ w.length) :
    p.segment w n = pref (p.eval (pad w)) n := by
  simpa only [pref_pad] using p.segment_pref (pad w) h

theorem certify (B : Approx P) (e : r ≤ t) (g : Good P p r t X) : ∃ n, B.Cert p r t X n := by
  by_contra! f
  have bad (n) : ∃ u ∈ B.level (lengthAt p t n), ∃ v ∈ B.level (lengthAt p t n),
      (u.take t ∈ X.E ∧ v.take t ∈ X.E ∧ p.segment u n = p.segment v n) ∧
      Disjoint (V (u.take r)) (V (v.take r)) := by
    by_contra! h
    exact f n h
  choose u hu v hv s q using bad
  have l (j) : j ≤ lengthAt p t j := by unfold lengthAt; omega
  obtain ⟨x,hx,tx⟩ := B.compact' hu l
  obtain ⟨y,hy,ty⟩ := B.compact' hv l
  have a (j) : t ≤ (u j).length ∧ p.bound j ≤ (u j).length := by
    rw [B.len (hu j)]; unfold lengthAt; omega
  have b (j) : t ≤ (v j).length ∧ p.bound j ≤ (v j).length := by
    rw [B.len (hv j)]; unfold lengthAt; omega
  have eq : p.eval x = p.eval y := by
    apply (tx.table p).eq (ty.table p)
    intro n
    apply (late n).mono
    intro j hj
    apply pref_mono _ hj
    rw [← seg_pad (a j).2,← seg_pad (b j).2]
    exact (s j).2.2
  obtain ⟨j,⟨h₁,h₂⟩,h₃,h₄⟩ := (((tx t).and (ty t)).and ((tx r).and (ty r))).exists
  apply g _ hx _ _ hy _ eq
  · rw [← h₃,← h₄,pref_pad_of_le (e.trans (a j).1),pref_pad_of_le (e.trans (b j).1)]
    exact q j
  · rw [← h₁,pref_pad_of_le (a j).1]
    exact (s j).1
  · rw [← h₂,pref_pad_of_le (b j).1]
    exact (s j).2.1

end Approx

theorem separation : Separation := by
  intro a F p
  by_cases e : ConstantOnSub F p.bits
  · obtain ⟨E,u,w,c,h⟩ := e
    exact ⟨E,u,fun x hx => .inl (by rw [h x hx]; exact c)⟩
  obtain ⟨B⟩ := F.levels
  let test : BatchTest := fun z => B.Cert p.bits z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hp : C test := by unfold test; fun_prop
  have available (i j : ℕ) : ∃ r t X b, j+1 < r ∧ Demand F.grid r t X ∧ test (i,r,t,X,b) := by
    obtain ⟨r,h,u⟩ := F.grid.plentiful (j+2)
    obtain ⟨t,X,d,g⟩ := good_block p.binary e u
    obtain ⟨b,s⟩ := B.certify d.int.le g
    exact ⟨r,t,X,b,h,d,s⟩
  obtain ⟨E,h,m,u,_,_,k⟩ := F.batch hp available
  refine ⟨E,h,fun z hz => .inr ⟨E.P,hz,E.ec,E.legal,?_⟩⟩
  intro x hx y hy eq
  apply meet_of_levels (m:=m) (fun i => (k i).1) (E.legal _ hx).1
  intro i
  obtain ⟨t,X,d,v,b⟩ := (k i).2
  have c : B.Cert p.bits (m i) t X (u i) := v
  exact c.good d.int.le x (h hx) (b _ hx) y (h hy) (b _ hy) eq

theorem exists_target : ∃ x, Target x := assembly bounding separation

/-- A minimal degree with no strong minimal cover, using total
functions as representatives and the Turing reducibility of mathlib. -/
theorem minimal_without_strong_minimal_cover :
    ∃ x, Minimal x ∧ ¬ ∃ y, StrongMinimalCover x y := by
  obtain ⟨x,hx⟩ := exists_target
  exact ⟨x,hx.minimal,hx.no_cover⟩

end Yates
