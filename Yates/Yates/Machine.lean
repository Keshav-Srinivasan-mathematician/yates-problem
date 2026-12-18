import Yates.Oracle
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Finite oracle simulations

Induction over RecursiveIn produces a computable finite simulation for each
oracle program. Taking the earliest successful answer makes the simulation
persistent under longer oracle strings.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

/-- A successful answer is represented by one plus its numerical value. -/
abbrev Prog := {f : ℕ × Word → ℕ // C f}

instance : Inhabited Prog := ⟨⟨fun _ => 0,C.const 0⟩⟩

open Filter
def Sim (a : ℕ → ℕ) (v : Part ℕ) :=
  (∀ k n, a k = n+1 → n ∈ v) ∧ (∀ n ∈ v, ∀ᶠ k in atTop, a k = n+1)

def Simulates (x : RealN) (f : ℕ →. ℕ) :=
  ∃ g : Prog, ∀ n, Sim (fun k => g.val (n,pref x k)) (f n)

variable {x y : RealN} {a b : ℕ → ℕ} {u v : Part ℕ}

theorem Sim.const (n : ℕ) : Sim (fun _ => n+1) (Part.some n) := by
  simp [Sim, Filter.eventually_true]

def pass (i : ℕ) (g : ℕ → ℕ) : ℕ := if i = 0 then 0 else g (i-1)

theorem Sim.bind {f : ℕ → Part ℕ} {g : ℕ → ℕ → ℕ}
    (h : Sim a u) (k : ∀ i, Sim (fun s => g s i) (f i)) :
    Sim (fun s => pass (a s) (g s)) (Part.bind u f) := by
  constructor
  · intro s n e
    cases t : a s with
    | zero => simp [t,pass] at e
    | succ j =>
      exact Part.mem_bind (h.1 s j t) ((k j).1 s n (by simpa [t,pass] using e))
  · intro n hn
    obtain ⟨i,hi,hi'⟩ := Part.mem_bind_iff.mp hn
    filter_upwards [h.2 i hi, (k i).2 n hi'] with s hs hs'
    simp [pass,hs,hs']

def mux (p : Prop) (a b : X) := if p then a else b
@[fun_prop] theorem C.muxC {p : I → Prop} {f g : I → X}
    (hp : C p) (hf : C f) (hg : C g) : C fun i => mux (p i) (f i) (g i) :=
  C.ite hp hf hg

@[fun_prop] theorem C.passC {n : I → ℕ} {g : I → ℕ → ℕ}
    (hn : C n) (hg : C fun z : I × ℕ => g z.1 z.2) :
    C fun i => pass (n i) (g i) := by
  have ht : C fun i => (i, n i - 1) := by fun_prop
  have hs := C.comp hg ht
  exact C.ite (by fun_prop) (C.const 0) hs

def Qualified (g : ℕ → ℕ) (j : ℕ) := g j = 1 ∧ AllLT j (fun i => 1 < g i)

def mu (t : ℕ) (g : ℕ → ℕ) : ℕ :=
  (Finset.range t).sup (fun j => mux (Qualified g j) (j+1) 0)

@[fun_prop] theorem C.muC {n : I → ℕ} {g : I → ℕ → ℕ}
    (hn : C n) (hg : C fun z : I × ℕ => g z.1 z.2) :
    C fun i => mu (n i) (g i) := by
  unfold mu Qualified
  fun_prop

theorem qualified_unique {g : ℕ → ℕ} {i j : ℕ} (hi : Qualified g i) (hj : Qualified g j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (by have := hj.2 i h; dsimp at this; rw [hi.1] at this; omega)
  · exact h
  · exact False.elim (by have := hi.2 j h; dsimp at this; rw [hj.1] at this; omega)

theorem mu_spec {g : ℕ → ℕ} {t n : ℕ} : mu t g = n+1 ↔ n < t ∧ Qualified g n := by
  constructor
  · intro h
    have e : t ≠ 0 := by rintro rfl; simp [mu] at h
    unfold mu at h
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup (Finset.range t) ⟨0,Finset.mem_range.mpr (Nat.pos_of_ne_zero e)⟩
      (fun j => mux (Qualified g j) (j+1) 0)
    rw [he] at h
    unfold mux at h
    split at h
    · cases Nat.succ.inj h; exact ⟨Finset.mem_range.mp hi,by assumption⟩
    · omega
  · rintro ⟨hnt, h⟩
    unfold mu
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      unfold mux
      split
      · next hi => rw [qualified_unique hi h]
      · exact Nat.zero_le _
    · exact le_trans (show n+1 ≤ mux (Qualified g n) (n+1) 0 by simp [mux,h])
        (Finset.le_sup (f:=fun j => mux (Qualified g j) (j+1) 0) (Finset.mem_range.mpr hnt))

theorem evLT {p : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ j < n, ∀ᶠ s in atTop, p j s) :
    ∀ᶠ s in atTop, ∀ j < n, p j s := by
  induction n with
  | zero => simp
  | succ j ih =>
    filter_upwards [ih (fun i hi => h i (by omega)), h j (by omega)] with s hs hs'
    exact (Nat.forall_lt_succ_right).mpr ⟨hs,hs'⟩

theorem Sim.mu {g : ℕ → ℕ → ℕ} {f : ℕ → Part ℕ}
    (h : ∀ i, Sim (fun s => g s i) (f i)) :
    Sim (fun s => Yates.mu s (g s)) (Nat.rfind fun i => (fun m => m = 0) <$> f i) := by
  constructor
  · intro s n e
    obtain ⟨_,h1,h2⟩ := mu_spec.mp e
    rw [Nat.mem_rfind]
    constructor
    · rw [Part.map_eq_map,Part.mem_map_iff]
      exact ⟨0,(h n).1 s 0 h1,by simp⟩
    · intro i hi
      have a : 1 < g s i := h2 i hi
      rw [Part.map_eq_map,Part.mem_map_iff]
      exact ⟨g s i-1,(h i).1 s _ (by dsimp; omega),by simp; omega⟩
  · intro n hn
    rw [Nat.mem_rfind,Part.map_eq_map,Part.mem_map_iff] at hn
    obtain ⟨⟨j,hj,t⟩,hn⟩ := hn
    simp at t
    subst j
    have a : ∀ᶠ s in atTop, ∀ i < n, 1 < g s i := by
      apply evLT
      intro i hi
      have r := hn hi
      rw [Part.map_eq_map,Part.mem_map_iff] at r
      obtain ⟨j,hj,t⟩ := r
      simp at t
      filter_upwards [(h i).2 j hj] with s hs
      omega
    filter_upwards [(h n).2 0 hj,a,eventually_gt_atTop n] with s hs ht hr
    exact mu_spec.mpr ⟨hr,hs,ht⟩

theorem Simulates.pure {f : ℕ → ℕ} (hf : C f) :
    Simulates x (tot f) :=
  ⟨⟨fun q => f q.1+1, by fun_prop⟩,fun n => Sim.const (f n)⟩

theorem Simulates.oracle (x : RealN) : Simulates x (tot x) := by
  refine ⟨⟨fun q => mux (q.1 < q.2.length) (q.2.getD q.1 0+1) 0, by fun_prop⟩, ?_⟩
  intro n
  constructor
  · intro k j e
    by_cases h : n < k
    · simp only [mux,len_pref,if_pos h,getD_pref x h, Nat.succ.injEq] at e
      exact Part.mem_some_iff.mpr e.symm
    · simp [mux,h] at e
  · intro j hj
    obtain rfl := Part.mem_some_iff.mp hj
    filter_upwards [eventually_gt_atTop n] with s hs
    simp only [mux,len_pref,if_pos hs,getD_pref x hs]
@[fun_prop] theorem progC (e : Prog) : C e.val := e.property

theorem Sim.paired (ha : Sim a u) (hb : Sim b v) :
    Sim (fun s => pass (a s) (fun i => pass (b s) (fun j => Nat.pair i j+1)))
      (Nat.pair <$> u <*> v) := by
  change Sim _ (Part.bind (Part.map Nat.pair u) (fun f => Part.map f v))
  rw [Part.bind_map]
  refine Sim.bind ha (fun i => ?_)
  rw [← Part.bind_some_eq_map]
  exact Sim.bind hb (fun j => Sim.const (Nat.pair i j))

theorem simulate {f : ℕ →. ℕ} (h : TuringReducible f (tot x)) : Simulates x f := by
  induction h with
  | zero => exact Simulates.pure (f:=fun _ => 0) (by fun_prop)
  | succ => exact Simulates.pure (f:=Nat.succ) (by fun_prop)
  | left => exact Simulates.pure (f:=fun n => n.unpair.1) (by fun_prop)
  | right => exact Simulates.pure (f:=fun n => n.unpair.2) (by fun_prop)
  | oracle g hg =>
    rw [Set.mem_singleton_iff] at hg
    rw [hg]
    exact Simulates.oracle x
  | pair _ _ ih jh =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨d,hd⟩ := jh
    refine ⟨⟨fun q => pass (e.val q) (fun i =>
      pass (d.val q) (fun j => Nat.pair i j+1)), by fun_prop⟩, ?_⟩
    intro n
    exact (he n).paired (hd n)
  | comp _ _ ih jh =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨d,hd⟩ := jh
    refine ⟨⟨fun q => pass (d.val q) (fun i => e.val (i,q.2)), by fun_prop⟩, ?_⟩
    intro n
    exact Sim.bind (g:=fun k i => e.val (i,pref x k)) (hd n) he
  | rfind _ ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨⟨fun q => mu q.2.length (fun i => e.val (Nat.pair q.1 i,q.2)), by fun_prop⟩, ?_⟩
    intro n
    simp only [len_pref]
    exact Sim.mu (g:=fun k i => e.val (Nat.pair n i,pref x k))
      (fun i => he (Nat.pair n i))
  | @prec f h _ _ ih jh =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨d,hd⟩ := jh
    let g (n : ℕ) (w : Word) (i v : ℕ) :=
      pass v (fun j => d.val (Nat.pair n (Nat.pair i j),w))
    refine ⟨⟨fun q => loop (e.val (q.1.unpair.1,q.2))
        (g q.1.unpair.1 q.2) q.1.unpair.2, by unfold g; fun_prop⟩, ?_⟩
    intro m
    dsimp only
    cases m.unpair with
    | mk n i =>
      induction i with
      | zero => exact he n
      | succ i ih =>
        simp only [loop_succ,Nat.rec]
        exact Sim.bind (g:=fun k j => d.val (Nat.pair n (Nat.pair i j),pref x k)) ih
          (fun j => hd _)
def Found (e : Prog) (i : ℕ) (w : Word) :=
  ∃ k ≤ w.length, e.val (i,w.take k) ≠ 0

@[fun_prop] theorem C.found {e : Prog} {i : I → ℕ} {w : I → Word} (hi : C i) (hw : C w) :
    C fun a => Found e (i a) (w a) := by
  have h : C fun a => ExLT ((w a).length+1) (fun k => e.val (i a,(w a).take k) ≠ 0) :=
    by fun_prop
  exact h.of_eq (by simp [Found,ExLT,Nat.lt_succ_iff])

def ans (e : Prog) (i : ℕ) (w : Word) : ℕ :=
  if h : Found e i w then e.val (i,w.take (Nat.find h)) else 0

theorem ans_of {e : Prog} {i : ℕ} {w : Word} (h : Found e i w) :
    ∃ k ≤ w.length, ans e i w = e.val (i,w.take k) ∧ ans e i w ≠ 0 :=
  ⟨Nat.find h,(Nat.find_spec h).1,by simp [ans,h],by simp [ans,h,(Nat.find_spec h).2]⟩

@[simp] theorem ans_ne {e : Prog} {i : ℕ} {w : Word} :
    ans e i w ≠ 0 ↔ Found e i w := by
  constructor
  · intro h
    by_contra hn
    exact h (by simp [ans,hn])
  · intro h
    obtain ⟨_,_,_,r⟩ := ans_of h; exact r

@[fun_prop] theorem C.ansC {e : Prog} {i : I → ℕ} {w : I → Word} (hi : C i) (hw : C w) :
    C fun a => ans e (i a) (w a) := by
  let p (a : I) (k : ℕ) := k ≤ (w a).length ∧ e.val (i a,(w a).take k) ≠ 0
  have hp : C (fun z : I × ℕ => p z.1 z.2) := by unfold p; fun_prop
  have he (a : I) : ∃ k, p a k ∨ ¬Found e (i a) (w a) := by
    by_cases h : Found e (i a) (w a)
    · obtain ⟨k,hk⟩ := h; exact ⟨k,.inl hk⟩
    · exact ⟨0,.inr h⟩
  have h' : C fun a => Nat.find (he a) := by
    refine C.findN (p:=fun a k => p a k ∨ ¬Found e (i a) (w a)) ?_ he
    unfold p; fun_prop
  have t : C fun a => mux (Found e (i a) (w a))
      (e.val (i a,(w a).take (Nat.find (he a)))) 0 := by fun_prop
  refine t.of_eq (fun a => ?_)
  unfold mux ans
  split
  · next h =>
    have eq : Nat.find (he a) = Nat.find h := Nat.find_congr' (by simp [p,h])
    simp [h,eq]
  · next h => simp [h]

theorem ans_mono {e : Prog} {i : ℕ} {w : Word} {m : ℕ}
    (h : ans e i (w.take m) ≠ 0) : ans e i w = ans e i (w.take m) := by
  have h₁ := ans_ne.mp h
  have r (j : ℕ) :
      (j ≤ (w.take m).length ∧ e.val (i,(w.take m).take j) ≠ 0) ↔
        j ≤ m ∧ j ≤ w.length ∧ e.val (i,w.take j) ≠ 0 := by
    by_cases a : j ≤ m <;> simp [le_min_iff,a,List.take_take,min_eq_left]
  have hk := (r _).mp (Nat.find_spec h₁)
  have h₂ : Found e i w := ⟨_,hk.2⟩
  have b : Nat.find h₂ ≤ Nat.find h₁ := Nat.find_min' h₂ hk.2
  have d : Nat.find h₁ ≤ Nat.find h₂ :=
    Nat.find_min' h₁ ((r _).mpr ⟨le_trans b hk.1,Nat.find_spec h₂⟩)
  unfold ans
  rw [dif_pos h₁,dif_pos h₂,le_antisymm b d,List.take_take,min_eq_left hk.1]

def Computes (e : Prog) (x y : RealN) := ∀ i, ∃ m, ans e i (pref x m) = y i+1

theorem Computes.sound {e : Prog} (h : Computes e x y) {i m : ℕ}
    (hm : ans e i (pref x m) ≠ 0) : ans e i (pref x m) = y i+1 := by
  obtain ⟨k,hk⟩ := h i
  rcases le_total k m with hkm|hmk
  · have t := ans_mono (e:=e) (i:=i) (w:=pref x m) (m:=k) (by rw [take_pref x hkm,hk]; simp)
    rwa [take_pref x hkm,hk] at t
  · have t := ans_mono (e:=e) (i:=i) (w:=pref x k) (m:=m) (by rwa [take_pref x hmk])
    rw [take_pref x hmk,hk] at t
    exact t.symm

theorem TR.program (hy : y ≼ₜ x) : ∃ e : Prog, Computes e x y := by
  obtain ⟨e,he⟩ := simulate (f:=tot y) hy
  refine ⟨e,fun i => ?_⟩
  obtain ⟨m,hm⟩ := ((he i).2 _ (Part.mem_some (y i))).exists
  dsimp only at hm
  have h : Found e i (pref x m) := ⟨m, by simp, by rw [take_pref x le_rfl,hm]; simp⟩
  obtain ⟨k,hk,eq,ne⟩ := ans_of h
  rw [len_pref] at hk
  rw [take_pref x hk] at eq
  refine ⟨m,?_⟩
  cases t : ans e i (pref x m) with
  | zero => contradiction
  | succ j =>
    have a := (he i).1 k j (eq.symm.trans t)
    rw [Part.mem_some_iff.mp a]

attribute [local irreducible] C R dProd

theorem Computes.tr {e : Prog} (h : Computes e x y) : y ≼ₜ x := by
  have m := (R.oracle x).prefR
  have l : C (fun q : ℕ × ℕ => q.1) := by fun_prop
  have r : C (fun q : ℕ × ℕ => q.2) := by fun_prop
  have n := R.pair (x:=x) l.rel (m.comp r.rel)

  have p : C (fun q : ℕ × Word => ans e q.1 q.2 ≠ 0) := by fun_prop
  have a : C (fun q : ℕ × Word => ans e q.1 q.2-1) := by fun_prop
  apply R.toTR
  refine R.search (g:=y) (x:=x) (p:=fun i k => ans e i (pref x k) ≠ 0)
    (f:=fun i k => ans e i (pref x k)-1) ?_ ?_ ?_ ?_
  · exact p.compR n
  · exact a.compR n
  · intro i; obtain ⟨k,hk⟩ := h i; exact ⟨k,by simp [hk]⟩
  · intro i k hk; simp [h.sound hk]

end Yates
