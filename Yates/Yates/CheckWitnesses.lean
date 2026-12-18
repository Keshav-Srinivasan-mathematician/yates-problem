import Yates.Witnesses

/-!
# Checking witnesses on the entire current class

All the predicates in this file are decidable in the second jump.
The bound and separation witnesses have been supplied as data.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR J₁ J₂ dList dFinset Pull.dPull Bl.dBl
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
  {I A : Type} [Named I] [Named A]
  {X Y Z : Type} [D X] [D Y] [D Z]
attribute [local irreducible] GuideCode.club Full.eval Full.tt
open GuideCode

namespace ClassCode
variable {a d : I → ℕ} {q : I → Full}

@[fun_prop] theorem oracleE {v0 : I → ℕ} {v1 : I → ℕ} {v2 : I → Word}
    (h0 : E J₁ v0) (h1 : E J₁ v1) (h2 : E J₁ v2) :
    E J₁ fun i => ans (progAt (v0 i)) (v1 i) (v2 i) := by
  have c : C fun z : ℕ × ℕ × Word => ans (progAt z.1) z.2.1 z.2.2 := by fun_prop
  exact c.eff.comp (h0.pair (h1.pair h2))

theorem boundsE {v : I → BoundData} (hd : E J₁ d) (ha : E J₁ a) (hv : E J₁ v) :
    E J₂ fun i => Bounds (d i) (body (a i)) (v i) := by
  have pos : E J₂ fun i => ∀ x ∈ body (a i), ∀ j, Stops x (d i) j ((v i).2.eval j) := by
    refine on_paths (u:=fun i j => (v i).2.eval j)
      (fun i j w => ans (progAt (d i)) j w ≠ 0) (fun _ _ _ => Iff.rfl)
      ha (Full.evalE (hv.snd.comp E.id.fst) E.id.snd) ?_
    fun_prop
  have neg : E J₂ fun i => ∀ x ∈ body (a i), Never (progAt (d i)) ((v i).1-1) x := by
    unfold Never
    refine on_paths (u:=fun _ j => j)
      (fun i _ w => ans (progAt (d i)) ((v i).1-1) w = 0) (fun _ _ _ => Iff.rfl) ha ?_ ?_
      <;> fun_prop
  exact ((hv.fst.raise.eq (E.const 0)).and pos).or ((hv.fst.raise.ne (E.const 0)).and neg)

theorem on_both {u : I → ℕ → ℕ} {p : I → ℕ → RealN → RealN → Prop}
    (f : I → ℕ → Word → Word → Prop)
    (spec : ∀ i j x y, f i j (pref x (u i j)) (pref y (u i j)) ↔ p i j x y)
    (ha : E J₁ a) (hu : E J₁ fun z : I × ℕ => u z.1 z.2)
    (hf : E J₁ fun z : I × ℕ × Word × Word => f z.1 z.2.1 z.2.2.1 z.2.2.2) :
    E J₂ fun i => ∀ j, ∀ x ∈ body (a i), ∀ y ∈ body (a i), p i j x y := by
  let Q (i : I) (j : ℕ) (w v : Word) :=
    IfP (w.length = u i j ∧ v.length = u i j ∧ Live (a i) w ∧ Live (a i) v)
      (f i j w v)
  have c : E J₁ fun z : I × ℕ × Word × Word => u z.1 z.2.1 :=
    hu.comp (E.id.fst.pair E.id.snd.fst)
  have r : E J₁ fun z : I × ℕ × Word × Word => Q z.1 z.2.1 z.2.2.1 z.2.2.2 := by
    unfold Q
    exact E.imp (by fun_prop) hf
  refine (E.forall₃ (P:=Q) r).of_eq fun i => propext ⟨?_,?_⟩
  · intro h j x b y d
    exact (spec i j x y).mp (h j _ _ ⟨len_pref _ _,len_pref _ _,isLive b _,isLive d _⟩)
  · rintro h j w v ⟨e,t,⟨x,b,s⟩,y,d,k⟩
    rw [e] at s
    rw [t] at k
    rw [← s,← k]
    exact (spec _ _ _ _).mpr (h _ _ b _ d)

@[fun_prop] theorem useE {n : I → ℕ} (hq : E J₁ q) (hn : E J₁ n) :
    E J₁ fun i => (q i).tt.useN (n i) := Full.useE hq hn

@[fun_prop] theorem runE {f : I → ℕ × Word} (hq : E J₁ q) (hf : E J₁ f) :
    E J₁ fun i => (q i).tt.run (f i) := Full.runE hq hf

theorem constantE {v : I → Full} (hq : E J₁ q) (ha : E J₁ a) (hv : E J₁ v) :
    E J₂ fun i => ∀ x ∈ body (a i), (q i).tt.bits.eval x = (v i).eval := by
  let p (i : I) (j : ℕ) (x : RealN) := (q i).tt.bits.eval x j = (v i).eval j
  have h : E J₂ fun i => ∀ x ∈ body (a i), ∀ j, p i j x := by
    refine on_paths (u:=fun i j => (q i).tt.useN j)
      (fun i j w => (q i).tt.run (j,w)%2 = (v i).eval j) (fun _ _ _ => Iff.rfl)
      ha ?_ ?_ <;> fun_prop
  exact h.of_eq fun _ => propext ⟨fun h x b => funext (h _ b),fun h x b j => congrFun (h _ b) j⟩

theorem resolvesE {b v : I → Full} (hq : E J₁ q) (ha : E J₁ a)
    (hb : E J₁ b) (hv : E J₁ v) :
    E J₂ fun i => Resolves (q i).tt.bits (body (a i)) (b i).eval (v i).eval := by
  let m (i : I) (n : ℕ) : ℕ := (b i).eval n
  let k (i : I) (n : ℕ) : ℕ := (v i).eval n
  let L (i : I) (n : ℕ) := max (m i n) ((q i).tt.bound (k i n))
  let test (i : I) (n : ℕ) (w t : Word) :=
    IfP ((q i).tt.bits.segment w (k i n) = (q i).tt.bits.segment t (k i n))
      (¬ Disjoint (V (w.take (m i n))) (V (t.take (m i n))))
  let p (i : I) (n : ℕ) (x y : RealN) :=
    pref ((q i).tt.bits.eval x) (k i n) = pref ((q i).tt.bits.eval y) (k i n) →
      ¬ Disjoint (V (pref x (m i n))) (V (pref y (m i n)))
  have len : E J₁ fun r : I × ℕ => L r.1 r.2 := by unfold L m k; fun_prop
  have h : E J₁ fun r : I × ℕ × Word × Word =>
      test r.1 r.2.1 r.2.2.1 r.2.2.2 := by unfold test m k; fun_prop
  have u := E.forall₁ (P:=fun i n => n ≤ m i n) (by unfold m; fun_prop)
  have t : E J₂ fun i => ∀ n, ∀ x ∈ body (a i), ∀ y ∈ body (a i), p i n x y := by
    refine on_both (u:=L) test ?_ ha len h
    intro i n x y
    have a : m i n ≤ L i n := le_max_left _ _
    have d : (q i).tt.bits.bound (k i n) ≤ L i n :=
      le_max_right (m i n) ((q i).tt.bound (k i n))
    unfold test
    rw [Table.segment_pref _ _ d,Table.segment_pref _ _ d,take_pref _ a,take_pref _ a]
    rfl
  exact (u.and t).of_eq fun _ => propext ⟨fun r n => ⟨r.1 n,r.2 n⟩,fun r =>
    ⟨fun n => (r n).1,fun n => (r n).2⟩⟩

theorem separatesE {v : I → SepData} (hq : E J₁ q) (ha : E J₁ a) (hv : E J₁ v) :
    E J₂ fun i => Separates (q i).tt.bits (body (a i)) (v i) :=
  (constantE hq ha hv.fst).or (resolvesE hq ha hv.fst hv.snd)

end ClassCode
end Yates
