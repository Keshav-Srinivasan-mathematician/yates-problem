import Yates.Universal

/-!
# The Turing jump and totality

The jump decides all existential questions in the oracle. The second
jump has precisely the degree of the totality problem. For the less
immediate reduction we approximate the first jump on each finite use.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z : RealN} {e i j k m n s t : ℕ} {w : Word} {I X Y Z : Type} [D I] [D X] [D Y] [D Z]

def jump (x : RealN) : RealN := fun n => num (Halt x n.unpair.1 n.unpair.2)
def TotalAt (x : RealN) (e : ℕ) := ∀ i, Halt x e i
def totality (x : RealN) : RealN := fun e => num (TotalAt x e)

def J₁ := jump Zero
def J₂ := jump J₁

@[simp] theorem jump_pair (x : RealN) (e i : ℕ) :
    jump x (Nat.pair e i) = num (Halt x e i) := by simp [jump]

theorem R.not {p : I → Prop} (h : R x p) : R x fun i => ¬p i :=
  (C.not (C.id (X:=Prop))).compR h

theorem TR.rel (h : y ≼ₜ x) : R x y := by unfold R; exact h

theorem R.existsU {P : I → X → Prop} (p : R x fun r : I × X => P r.1 r.2) :
    R (jump x) fun a => ∃ j, P a j := by
  obtain ⟨e,h⟩ := search_compile (P:=P) p
  have c : C fun a : I => Nat.pair e (num a) := by fun_prop
  exact ((C.readC (X:=Prop)).compR ((R.oracle (jump x)).comp c.rel)).of_eq
    (fun a => by simp [h])

theorem R.forallU {P : I → X → Prop} (p : R x fun r : I × X => P r.1 r.2) :
    R (jump x) fun a => ∀ j, P a j := by
  have h := R.existsU (P:=fun a j => ¬P a j) p.not
  exact h.not.of_eq (by simp)

theorem R.raiseP {p : I → Prop} (h : R x p) : R (jump x) p := by
  have c : C fun r : I × ℕ => r.1 := by fun_prop
  exact (R.existsU (P:=fun a (_ : ℕ) => p a) (h.comp c.rel)).of_eq (by simp)

theorem le_jump (x : RealN) : x ≼ₜ jump x := by
  have a : C fun r : ℕ × ℕ => r.1 := by fun_prop
  have b : C fun r : ℕ × ℕ => r.2 := by fun_prop
  have c : C fun r : ℕ × ℕ => r.1 = r.2 := by fun_prop
  have h : R x fun r : ℕ × ℕ => x r.1 = r.2 :=
    c.compR (((R.oracle x).comp a.rel).pair b.rel)
  obtain ⟨g,t,e⟩ := R.choose (p:=fun i j => x i = j) h.raiseP (fun i => ⟨_,rfl⟩)
  exact (t.of_eq fun i => (e i).symm).toTR
theorem jump_strict (x : RealN) : Strict x (jump x) := by
  refine ⟨le_jump x,fun h => ?_⟩
  have c : C fun r : ℕ × ℕ => Nat.pair r.1 r.1 := by fun_prop
  have a : R x fun r : ℕ × ℕ => ¬ Halt x r.1 r.1 :=
    (C.readC (X:=Prop)).compR (h.rel.comp c.rel) |>.not |>.of_eq (by simp)
  obtain ⟨e,b⟩ := search_compile (P:=fun n (_ : ℕ) => ¬ Halt x n n) a
  have k := b e
  have neg : ¬ Halt x e e := fun r => (k.mp r).choose_spec r
  exact neg (k.mpr ⟨0,neg⟩)

theorem stopsR (x : RealN) :
    R x fun z : (ℕ × ℕ) × ℕ => Stops x z.1.1 z.1.2 z.2 := by
  have a : C fun r : (ℕ × ℕ) × ℕ => r.1 := by fun_prop
  have b : C fun r : (ℕ × ℕ) × ℕ => r.2 := by fun_prop
  have c : C fun r : (ℕ × ℕ) × Word => ans (progAt r.1.1) r.1.2 r.2 ≠ 0 := by fun_prop
  exact c.compR (a.rel.pair ((R.oracle x).prefR.comp b.rel))

theorem haltR (h : x ≼ₜ y) : R (jump y) fun z : ℕ × ℕ => Halt x z.1 z.2 :=
  R.existsU (P:=fun (r : ℕ × ℕ) s => Stops x r.1 r.2 s) ((stopsR x).trans h)

theorem jump_mono (h : x ≼ₜ y) : jump x ≼ₜ jump y := by
  have c : C fun n : ℕ => n.unpair := by fun_prop
  exact (C.numC.compR ((haltR h).comp c.rel)).toTR

theorem totality_le (x : RealN) : totality x ≼ₜ jump (jump x) :=
  (C.numC.compR (R.forallU (P:=Halt x) (haltR (TR.refl x)))).toTR

theorem R.allSome {P : I → ℕ → X → Prop}
    (h : R x fun z : (I × ℕ) × X => P z.1.1 z.1.2 z.2) :
    R (totality x) fun a => ∀ i, ∃ j, P a i j := by
  obtain ⟨e,b⟩ := search_compile (P:=fun (r : I × ℕ) j => P r.1 r.2 j) h
  obtain ⟨d,c,t⟩ := specialize (x:=x) e
  refine ((C.readC (X:=Prop)).compR ((R.oracle (totality x)).comp (c.comp (C.numC (X:=I))).rel)).of_eq (fun a => ?_)
  simp only [totality,D.read_num,TotalAt,t]
  exact propext (forall_congr' fun i => b (a,i))

open Filter

def ja (x : RealN) (s : ℕ) : RealN := fun i => num (Stops x i.unpair.1 i.unpair.2 s)

theorem ja_limit (x : RealN) (m : ℕ) :
    ∀ᶠ s in atTop, pref (ja x s) m = pref (jump x) m := by
  have h (i : ℕ) (_ : i < m) : ∀ᶠ s in atTop, ja x s i = jump x i := by
    by_cases b : Halt x i.unpair.1 i.unpair.2
    · obtain ⟨t,p⟩ := (show ∃ t, Stops x i.unpair.1 i.unpair.2 t from b)
      filter_upwards [eventually_ge_atTop t] with s hs
      exact congrArg num (propext ⟨fun _ => b, fun _ => p.mono hs⟩)
    · exact Eventually.of_forall fun s =>
        congrArg num (propext ⟨fun r => ⟨s,r⟩,fun e => (b e).elim⟩)
  filter_upwards [evLT m h] with s e
  exact pref_eq.mpr e

theorem ja_test : ¬Halt (jump x) e i ↔
    ∀ n : ℕ, ∃ s ≥ n.unpair.2, ¬Stops (ja x s) e i n.unpair.1 := by
  constructor
  · intro h n
    obtain ⟨s,a,b⟩ := ((eventually_ge_atTop n.unpair.2).and (ja_limit x n.unpair.1)).exists
    refine ⟨s,a,fun r => h ⟨n.unpair.1,?_⟩⟩
    unfold Stops at *
    rwa [← b]
  · rintro h ⟨m,u⟩
    obtain ⟨b,p⟩ := eventually_atTop.1 (ja_limit x m)
    have r := h (Nat.pair m b)
    rw [Nat.unpair_pair] at r
    obtain ⟨s,a,t⟩ := r
    apply t
    unfold Stops
    rw [p s a]
    exact u

theorem double_le_totality (x : RealN) : jump (jump x) ≼ₜ totality x := by
  let P (a n s : ℕ) := n.unpair.2 ≤ s ∧ ¬ Stops (ja x s) a.unpair.1 a.unpair.2 n.unpair.1
  have c : C fun r : (ℕ × ℕ) × ℕ => r := C.id
  have e : C fun r : (ℕ × ℕ) × ℕ => r.2 := by fun_prop
  have v : C fun r : ((ℕ × ℕ) × ℕ) × Word => r.1.1.2.unpair.2 ≤ r.1.2 ∧
      ¬ ans (progAt r.1.1.1.unpair.1) r.1.1.1.unpair.2
        ((List.range r.1.1.2.unpair.1).map (fun j =>
          num (ans (progAt j.unpair.1) j.unpair.2 r.2 ≠ 0))) ≠ 0 := by fun_prop
  have h : R x fun r : (ℕ × ℕ) × ℕ => P r.1.1 r.1.2 r.2 :=
    v.compR (c.rel.pair ((R.oracle x).prefR.comp e.rel))
  have u : R (totality x) fun a : ℕ => Halt (jump x) a.unpair.1 a.unpair.2 :=
    ((R.allSome (P:=P) h).not).of_eq (fun a => by
      exact propext (by rw [← not_iff_not]; simp only [not_not,ja_test,P]))
  exact (C.numC.compR u).toTR

theorem double_eq_totality (x : RealN) : degree (jump (jump x)) = degree (totality x) :=
  le_antisymm (degree_le.mpr (double_le_totality x)) (degree_le.mpr (totality_le x))

end Yates
