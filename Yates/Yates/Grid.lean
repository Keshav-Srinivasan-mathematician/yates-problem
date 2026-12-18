import Yates.Trials

/-!
# Grids and finite demands

Infinite grids. The span is stored on every pair of boundaries.
It is the composite of the blocks in the intervening interval.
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

structure Interval (c : ℕ → Prop) (r t : ℕ) : Prop where
  left : c r
  right : c t
  lt : r < t

def Adj (c : ℕ → Prop) (r t : ℕ) :=
  Interval c r t ∧ ∀ s, r < s → s < t → ¬c s

variable {c : ℕ → Prop} {edge : ℕ → Bl}

theorem Interval.le (h : Interval c r t) : r ≤ t := h.lt.le

theorem Interval.join (h : Interval c r s) (g : Interval c s t) : Interval c r t :=
  ⟨h.left,g.right,h.lt.trans g.lt⟩

theorem Interval.adj (h : Interval c r (r+1)) : Adj c r (r+1) :=
  ⟨h,by intro i hi hj; omega⟩

theorem interval_induction {P : ℕ → ℕ → Prop} (h : Interval c r t)
    (one : ∀ r t, Adj c r t → P r t)
    (more : ∀ r s t, Interval c r s → Interval c s t → P r s → P s t → P r t) :
    P r t := by
  generalize e : t-r = d
  induction d using Nat.strong_induction_on generalizing r t with
  | h d ih =>
    by_cases a : Adj c r t
    · exact one _ _ a
    · have b : ∃ s, r < s ∧ s < t ∧ c s := by
        by_contra! p; exact a ⟨h,p⟩
      obtain ⟨s,l,m,g⟩ := b
      have p : Interval c r s := ⟨h.left,g,l⟩
      have q : Interval c s t := ⟨g,h.right,m⟩
      exact more _ _ _ p q (ih (s-r) (by omega) p rfl) (ih (t-s) (by omega) q rfl)

@[fun_prop] theorem intervalC {n m : I → ℕ} (hc : C c) (hn : C n) (hm : C m) :
    C fun j => Interval c (n j) (m j) := by
  have h : C fun j => c (n j) ∧ c (m j) ∧ n j < m j := by fun_prop
  exact h.of_eq (fun _ => propext ⟨fun q => ⟨q.1,q.2.1,q.2.2⟩,fun q => ⟨q.left,q.right,q.lt⟩⟩)

def scan (a : Club) (c : ℕ → Prop) (edge : ℕ → Bl) (r t : ℕ) : Bl :=
  loop (edge r) (fun i X => mux (r < i ∧ c i) (Bl.comp a i X (edge i)) X) t

@[fun_prop] theorem scanC (a : Club) {n m : I → ℕ} (hc : C c) (he : C edge) (hn : C n) (hm : C m) :
    C fun j => scan a c edge (n j) (m j) := by unfold scan; fun_prop

theorem scan_succ (a : Club) (c : ℕ → Prop) (edge : ℕ → Bl) (r t : ℕ) :
    scan a c edge r (t+1) =
      mux (r < t ∧ c t) (Bl.comp a t (scan a c edge r t) (edge t)) (scan a c edge r t) := rfl

theorem scan_base (h : ∀ s, r < s → s < t → ¬c s) : scan a c edge r t = edge r := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have f : ¬(r < t ∧ c t) := fun e => h t e.1 (by omega) e.2
    rw [scan_succ,mux,if_neg f]
    exact ih (fun i b d => h i b (by omega))

theorem scan_adj (e : Adj c r t) : scan a c edge r t = edge r := scan_base e.2

theorem scan_join (b : r < s) (h : c s) (l : s < t) :
    scan a c edge r t = Bl.comp a s (scan a c edge r s) (scan a c edge s t) := by
  induction t,l using Nat.le_induction with
  | base =>
    rw [scan_succ, mux, if_pos ⟨b,h⟩,scan_base (r:=s) (t:=s+1) (by intro i u v; omega)]
  | succ t ht ih =>
    rw [scan_succ,scan_succ (r:=s),ih]
    by_cases e : c t
    · rw [mux,mux,if_pos ⟨b.trans ht,e⟩,if_pos ⟨ht,e⟩,Bl.comp_assoc _ _ _ _ (by omega)]
    · simp [mux,e]
structure Grid (a : Club) where
  cut : ℕ → Prop
  span : ℕ → ℕ → Bl
  cutC : C cut
  spanC : C fun z : ℕ × ℕ => span z.1 z.2
  valid : ∀ ⦃r t⦄, Interval cut r t → State a r t (span r t)
  join : ∀ ⦃r s t⦄, Interval cut r s → Interval cut s t →
    span r t = Bl.comp a s (span r s) (span s t)
  plentiful : ∀ j, ∃ r ≥ j, Interval cut r (r+1) ∧ span r (r+1) = fresh a r

namespace Grid

variable {A : Grid a}

attribute [fun_prop] cutC
@[fun_prop] theorem span_eff (A : Grid a) {r t : I → ℕ} (hr : C r) (ht : C t) :
    C (fun i => A.span (r i) (t i)) := A.spanC.comp (hr.pair ht)

def Free (A : Grid a) (r : ℕ) := Interval A.cut r (r+1) ∧ A.span r (r+1) = fresh a r

@[fun_prop] theorem freeC (A : Grid a) : C A.Free := by unfold Free; fun_prop

theorem later (A : Grid a) (j : ℕ) : ∃ n, A.cut n ∧ j < n := by
  obtain ⟨n,b,h,_⟩ := A.plentiful (j+1)
  exact ⟨n,h.left,b⟩

theorem ready (A : Grid a) (h : A.cut r) : a.Ready r := by
  obtain ⟨n,p,q⟩ := A.later r
  exact (A.valid ⟨h,p,q⟩).ready

theorem points (A : Grid a) : ∃ r, A.cut r := by
  obtain ⟨n,p,_⟩ := A.later 0; exact ⟨n,p⟩

theorem toRight (p : Interval A.cut r s) (q : Interval A.cut s t)
    (h : w ∈ (A.span r t).E) : w ∈ (A.span s t).E := by
  rw [A.join p q] at h; exact (Bl.comp_E.mp h).1

theorem toLeft (p : Interval A.cut r s) (q : Interval A.cut s t)
    (h : w ∈ (A.span r t).E) : w.take s ∈ (A.span r s).E := by
  rw [A.join p q] at h; exact (Bl.comp_E.mp h).2

theorem Free.grade (p : A.Free r) (g : Interval A.cut r t) : (A.span r t).grade = G r := by
  rcases (show r+1 ≤ t from g.lt).eq_or_lt with e|e
  · rw [← e,p.2]; rfl
  · rw [A.join p.1 ⟨p.1.right,g.right,e⟩,Bl.comp_grade,p.2]; rfl

theorem Free.marked (p : A.Free r) (g : Interval A.cut r t) : Marked a r t (A.span r t) := by
  have u : Marked a r (r+1) (A.span r (r+1)) := by rw [p.2]; exact fresh_marked _ _
  rcases (show r+1 ≤ t from g.lt).eq_or_lt with e|e
  · rwa [← e]
  · have h : Interval A.cut (r+1) t := ⟨p.1.right,g.right,e⟩
    rw [A.join p.1 h]; exact u.comp (A.valid p.1) (A.valid h)

def tail (A : Grid a) (n : ℕ) : Grid a where
  cut j := n ≤ j ∧ A.cut j
  span := A.span
  cutC := by fun_prop
  spanC := A.spanC
  valid _ _ h := A.valid ⟨h.left.2,h.right.2,h.lt⟩
  join _ _ _ p q := A.join ⟨p.left.2,p.right.2,p.lt⟩ ⟨q.left.2,q.right.2,q.lt⟩
  plentiful j := by
    obtain ⟨r,k,b,t⟩ := A.plentiful (max n j)
    exact ⟨r,by omega,⟨⟨by omega,b.left⟩,⟨by omega,b.right⟩,b.lt⟩,t⟩

theorem tail_interval (p : Interval (A.tail n).cut r t) : Interval A.cut r t :=
  ⟨p.left.2,p.right.2,p.lt⟩

theorem tail_free (p : (A.tail n).Free r) : A.Free r := ⟨tail_interval p.1,p.2⟩

def ofEdge (a : Club) (c : ℕ → Prop) (edge : ℕ → Bl) (hc : C c) (he : C edge)
    (v : ∀ ⦃r t⦄, Adj c r t → State a r t (edge r))
    (f : ∀ j, ∃ r ≥ j, Interval c r (r+1) ∧ edge r = fresh a r) : Grid a where
  cut := c
  span := scan a c edge
  cutC := hc
  spanC := by fun_prop
  valid _ _ e := by
    refine interval_induction (P:=fun r t => State a r t (scan a c edge r t)) e ?_ ?_
    · intro r t h; rw [scan_adj h]; exact v h
    · intro r s t p q x y; rw [scan_join p.lt p.right q.lt]; exact x.comp y
  join _ _ _ p q := scan_join p.lt p.right q.lt
  plentiful j := by
    obtain ⟨r,b,p,q⟩ := f j
    exact ⟨_,b,p, (scan_adj p.adj).trans q⟩

theorem ofEdge_adj {hc he v f} (p : Adj c r t) :
    (ofEdge a c edge hc he v f).span r t = edge r := scan_adj p

def Refines (G A : Grid a) := (∀ n, G.cut n → A.cut n) ∧
  ∀ r t, Interval G.cut r t → Bl.Below a (G.span r t) (A.span r t)

theorem refine_of_adj {D : Grid a} (le : ∀ n, D.cut n → A.cut n)
    (e : ∀ r t, Adj D.cut r t → Bl.Below a (D.span r t) (A.span r t)) : D.Refines A := by
  refine ⟨le,fun r t h => interval_induction (P:=fun r t =>
    Bl.Below a (D.span r t) (A.span r t)) h e ?_⟩
  intro i j k p q x y
  rw [D.join p q,A.join ⟨le _ p.left,le _ p.right,p.lt⟩ ⟨le _ q.left,le _ q.right,q.lt⟩]
  exact x.comp y _

theorem tail_refines (A : Grid a) (n) : (A.tail n).Refines A :=
  ⟨fun _ h => h.2,fun _ _ _ => Bl.Below.refl _ _⟩

end Grid

variable {A : Grid a} {x : RealN}

def Obeys (A : Grid a) (x : RealN) :=
  ∀ r t, Interval A.cut r t → pref x t ∈ (A.span r t).E

theorem EC.obeys (A : Grid a) : EC {x | Obeys A x} := by
  refine EC.of_test (u:=fun i => i.unpair.2)
    (p:=fun z => IfP (Interval A.cut z.1.unpair.1 z.1.unpair.2)
      (z.2 ∈ (A.span z.1.unpair.1 z.1.unpair.2).E)) (by fun_prop) (by fun_prop) ?_
  intro x
  constructor
  · intro e n; exact e _ _
  · intro h r t; simpa [IfP] using h (Nat.pair r t)

theorem obeys_of_adj (h : ∀ r t, Adj A.cut r t → pref x t ∈ (A.span r t).E) :
    Obeys A x := by
  intro r t e
  refine interval_induction (P:=fun r t => pref x t ∈ (A.span r t).E) e h ?_
  intro i j k p q u v
  rw [A.join p q,Bl.comp_E,take_pref _ q.le]; exact ⟨v,u⟩

theorem obeys_span (h : pref x t ∈ (A.span n t).E) (p : Interval A.cut r s)
    (l : A.cut n) (u : A.cut t) (b : n ≤ r) (e : s ≤ t) :
    pref x s ∈ (A.span r s).E := by
  have h₁ : pref x t ∈ (A.span r t).E := by
    rcases b.eq_or_lt with rfl|b
    · exact h
    · exact Grid.toRight ⟨l,p.left,b⟩ ⟨p.left,u,p.lt.trans_le e⟩ h
  rcases e.eq_or_lt with rfl|e
  · exact h₁
  · simpa only [take_pref _ e.le] using Grid.toLeft p ⟨p.right,u,e⟩ h₁

structure Demand (A : Grid a) (r t : ℕ) (X : Bl) : Prop where
  int : Interval A.cut r t
  st : State a r t X
  below : Bl.Below a X (A.span r t)

@[fun_prop] theorem demandC (A : Grid a) {n m : I → ℕ} {f : I → Bl}
    (hn : C n) (hm : C m) (hf : C f) :
    C fun i => Demand A (n i) (m i) (f i) := by
  have h : C fun i => Interval A.cut (n i) (m i) ∧ State a (n i) (m i) (f i) ∧
      Bl.Below a (f i) (A.span (n i) (m i)) := by fun_prop
  exact h.of_eq (fun _ => propext ⟨fun q => ⟨q.1,q.2.1,q.2.2⟩,
    fun q => ⟨q.int,q.st,q.below⟩⟩)

theorem Grid.original (A : Grid a) (p : Interval A.cut r t) :
    Demand A r t (A.span r t) := ⟨p, A.valid p,Bl.Below.refl _ _⟩

namespace Demand

theorem of_refines {D : Grid a} (p : Demand D r t X) (h : D.Refines A) : Demand A r t X :=
  ⟨⟨h.1 _ p.int.left,h.1 _ p.int.right,p.int.lt⟩,p.st,p.below.trans (h.2 _ _ p.int)⟩

theorem shrink (p : Demand A r t X) (s : State a r t Y) (b : Bl.Below a Y X) :
    Demand A r t Y := ⟨p.int,s,b.trans p.below⟩

theorem comp (p : Demand A r s X) (q : Demand A s t Y) :
    Demand A r t (Bl.comp a s X Y) :=
  ⟨p.int.join q.int,p.st.comp q.st,by rw [A.join p.int q.int]; exact p.below.comp q.below s⟩

theorem left (_p : Demand A r s X) (q : Demand A s t Y)
    (e : pref x t ∈ (Bl.comp a s X Y).E) : pref x s ∈ X.E := by
  rw [Bl.comp_E,take_pref _ q.int.le] at e
  exact e.2

theorem before (p : Demand A r t X) (b : A.cut n) (l : n ≤ r) :
    ∃ Y, Demand A n t Y ∧ Y.E ⊆ X.E := by
  rcases l.eq_or_lt with rfl|l
  · exact ⟨X,p,Finset.Subset.refl _⟩
  · exact ⟨_,(A.original ⟨b,p.int.left,l⟩).comp p,fun _ h => (Bl.comp_E.mp h).1⟩

theorem after (p : Demand A r s X) (b : A.cut t) (l : s ≤ t) :
    ∃ Y, Demand A r t Y ∧ Y.grade = X.grade ∧
        ∀ v ∈ Y.E, v.take s ∈ X.E := by
  rcases l.eq_or_lt with rfl|l
  · exact ⟨X,p,rfl,fun v h => by rwa [List.take_of_length_le (H_len (p.st.sub h)).le]⟩
  · exact ⟨_,p.comp (A.original ⟨p.int.right,b,l⟩),rfl,fun _ h => (Bl.comp_E.mp h).2⟩

theorem join (p : Demand A r s X) (q : Demand A m t Y) (e : s ≤ m) :
    ∃ Z, Demand A r t Z ∧ Z.E ⊆ Y.E ∧ ∀ v ∈ Z.E, v.take s ∈ X.E := by
  obtain ⟨U,b,d⟩ := q.before p.int.right e
  exact ⟨_,p.comp b,fun _ h => d (Bl.comp_E.mp h).1,fun _ h => (Bl.comp_E.mp h).2⟩
end Demand
end Yates
