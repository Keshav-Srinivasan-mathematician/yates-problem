import Yates.Indices

/-!
# Indices for closed classes

Bounded simulation supplies a computable tree for every numerical index.
Its live nodes are recognizable with the first jump, uniformly.
-/

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR J₁ J₂ dList dFinset Pull.dPull Bl.dBl
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
  {I A B G : Type} [Named I] [Named A] [Named B] [Named G]
  {X Y Z : Type} [D X] [D Y] [D Z]

namespace ClassCode
open Numbering Nat.Partrec
attribute [local irreducible] H out
variable {e : ℕ} {P : Set RealN}

def K (e n : ℕ) := (H n).filter fun w =>
  AllLT (n+1) fun j => out e n (num (w.take j)) ≠ 1

def body (e : ℕ) := {x : RealN | ∀ n, pref x n ∈ K e n}

@[fun_prop] theorem KC {D₀ : Type} [D D₀] {a b : D₀ → ℕ} (ha : C a) (hb : C b) :
    C fun r => K (a r) (b r) := by unfold K; fun_prop

@[fun_prop] theorem KE {a b : I → ℕ} (ha : E J₁ a) (hb : E J₁ b) :
    E J₁ fun r => K (a r) (b r) := E.binary K (by fun_prop) ha hb

theorem closed (e : ℕ) : EC (body e) :=
  ⟨fun w => w ∈ K e w.length,by fun_prop,by simp [body]⟩

theorem fits (r : x ∈ body e) : Fits widths x := by
  intro i
  have h := (Finset.mem_filter.mp (r (i+1))).1
  rw [H_vec] at h
  exact pref_vec.mp h i (by omega)

def tree (e : ℕ) : Approx (body e) where
  level := K e
  c := by fun_prop
  len _ _ h := H_len (Finset.mem_filter.mp h).1
  path _ h := h
  complete h := h
  take := by
    intro m n w h b
    obtain ⟨u,v⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨H_take u b,fun i l => ?_⟩
    dsimp only
    rw [List.take_take,min_eq_left (by omega : i ≤ m)]
    intro a
    exact v i (by omega) (mem_iff.mp (Code.evaln_mono b ((mem_iff (v:=0) (i:=e) (j:=num (w.take i)) (s:=m)).mpr a)))

theorem exhaustive (c : EC P) (h : ∀ x ∈ P, Fits widths x) : ∃ e, body e = P := by
  obtain ⟨p,d,r⟩ := c
  have q : C fun i : ℕ => num (p (readN i)) := by fun_prop
  obtain ⟨e,b⟩ := has_index q
  refine ⟨e,Set.ext fun x => ⟨fun u => (r x).mpr (fun j => ?_),fun u n => ?_⟩⟩
  · obtain ⟨s,v⟩ := Code.evaln_complete.mp (b (num (pref x j)))
    let n := j+s
    have a := (Finset.mem_filter.mp (u n)).2 j (by unfold n; omega)
    dsimp only at a
    rw [take_pref x (by unfold n; omega : j ≤ n)] at a
    have g := mem_iff.mp (Code.evaln_mono (Nat.le_add_left s j) v)
    simp only [D.read_num] at g
    by_contra f
    rw [(num_zero _).mpr f] at g
    exact a g
  · refine Finset.mem_filter.mpr ⟨by rw [H_vec]; exact (h _ u).pref _,fun j l => ?_⟩
    dsimp only
    rw [take_pref x (by omega : j ≤ n)]
    intro g
    have t := Part.mem_unique (b (num (pref x j))) (Code.evaln_sound ((mem_iff (v:=0) (i:=e) (j:=num (pref x j)) (s:=n)).mpr g))
    simp only [D.read_num,num_zero] at t
    exact t ((r x).mp u j)

def Live (e : ℕ) (w : Word) := ∃ x ∈ body e, pref x w.length = w

theorem live_iff :
    Live e w ↔ ∀ m, Ex (K e (m+w.length)) fun u => u.take w.length = w := by
  constructor
  · rintro ⟨x,hx,t⟩ m
    exact ⟨_,hx (m+w.length),by dsimp only; rw [take_pref x (Nat.le_add_left _ _),t]⟩
  · intro q
    choose u b t using q
    obtain ⟨x,hx,r⟩ := (tree e).compact' (m:=fun j => j + w.length) (w:=u)
      b (fun _ => Nat.le_add_right _ _)
    obtain ⟨j,a⟩ := (r w.length).exists
    refine ⟨_,hx,a.symm.trans ?_⟩
    have z : (u j).length = j + w.length := (tree e).len (b j)
    rw [pref_pad_of_le (by rw [z]; omega)]
    exact t j

theorem liveE : E J₁ fun z : ℕ × Word => Live z.1 z.2 := by
  let p (z : ℕ × Word) (m : ℕ) := Ex (K z.1 (m+z.2.length)) fun u => u.take z.2.length = z.2
  have c : C fun z : (ℕ × Word) × ℕ => p z.1 z.2 := by unfold p; fun_prop
  unfold J₁
  exact (E.allJ (P:=p) c.eff).of_eq fun _ => propext live_iff.symm

@[fun_prop] theorem live {a : I → ℕ} {u : I → Word} (ha : E J₁ a) (hu : E J₁ u) :
    E J₁ fun i => Live (a i) (u i) := liveE.comp (ha.pair hu)

theorem isLive (r : x ∈ body e) (n : ℕ) : Live e (pref x n) := ⟨x,r,by simp⟩

theorem live_level {S : Finset Word} (b : ∀ w ∈ S, w.length = n) :
    Ex S (Live e) ↔ ∃ x ∈ body e, pref x n ∈ S := by
  constructor
  · rintro ⟨u,a,x,r,t⟩
    rw [b u a] at t
    exact ⟨x,r,by rw [t]; exact a⟩
  · rintro ⟨x,r,t⟩
    exact ⟨_,t,isLive r n⟩

theorem on_paths {a : I → ℕ} {u : I → X → ℕ} {p : I → X → RealN → Prop}
    (f : I → X → Word → Prop)
    (spec : ∀ i j x, f i j (pref x (u i j)) ↔ p i j x)
    (ha : E J₁ a) (hu : E J₁ fun z : I × X => u z.1 z.2)
    (hf : E J₁ fun z : I × X × Word => f z.1 z.2.1 z.2.2) :
    E J₂ fun i => ∀ x ∈ body (a i), ∀ j, p i j x := by
  let Q (i : I) (z : X × Word) :=
    IfP (z.2.length = u i z.1 ∧ Live (a i) z.2) (f i z.1 z.2)
  have t : E J₁ fun z : I × X × Word => (z.1,z.2.1) := by fun_prop
  have r : E J₁ fun z : I × X × Word => Q z.1 z.2 :=
    ((E.id.snd.snd.len.eq (hu.comp t)).and (live (ha.comp E.id.fst) E.id.snd.snd)).imp hf
  unfold J₂
  refine (E.allJ (P:=Q) r).of_eq fun i => propext ⟨?_,?_⟩
  · intro h x b j
    exact (spec i j x).mp (h (j,_) ⟨len_pref _ _,isLive b _⟩)
  · rintro h ⟨j,w⟩ ⟨e,x,b,v⟩
    change w.length = u i j at e
    change pref x w.length = w at v
    rw [e] at v
    change f i j w
    rw [← v]
    exact (spec _ _ _).mpr (h _ b j)

theorem subE {a b : I → ℕ} (ha : E J₁ a) (hb : E J₁ b) :
    E J₂ fun i => body (a i) ⊆ body (b i) := by
  have h := on_paths (a:=a) (u:=fun _ j => j)
    (p:=fun i j x => pref x j ∈ K (b i) j)
    (fun i j w => w ∈ K (b i) j) (fun _ _ _ => Iff.rfl) ha
    (by fun_prop) (by fun_prop)
  exact h.of_eq fun i => propext ⟨fun r _ l => r _ l,fun r _ l => r l⟩

end ClassCode
end Yates
