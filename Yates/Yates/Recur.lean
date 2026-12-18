import Yates.Basic

/-!
# Bounded iteration and search

This supplies recursion and bounded quantification rules for the effective finite tests.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
noncomputable section
open Classical
namespace Yates

variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

/-- Iteration with the current index and value available at each step. -/
def loop (a : X) (f : ℕ → X → X) (n : ℕ) : X := Nat.rec a f n

@[simp] theorem loop_zero (a : X) (f) : loop a f 0 = a := rfl
@[simp] theorem loop_succ (a : X) (f) (n : ℕ) :
    loop a f (n+1) = f n (loop a f n) := rfl

namespace C

@[fun_prop] theorem pow {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => f i ^ g i :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp.comp hf.run hg.run

theorem imp {p q : I → Prop} (hp : C p) (hq : C q) :
    C fun i => p i → q i :=
  (hp.not.or hq).of_eq (by simp [imp_iff_not_or])

@[fun_prop] theorem loopC {a : I → X} {f : I → ℕ → X → X} {n : I → ℕ}
    (ha : C a) (hf : C fun z : I × ℕ × X => f z.1 z.2.1 z.2.2)
    (hn : C n) : C fun i => loop (a i) (f i) (n i) := by
  let g := fun i : ℕ => fun z : ℕ × ℕ => num (f (readN i) z.1 (readN z.2))
  have hg : Computable₂ g := by
    have r : Computable (fun q : ℕ × ℕ × ℕ => Nat.pair q.1 (Nat.pair q.2.1 q.2.2)) :=
      Primrec₂.natPair.to_comp.comp Computable.fst (Primrec₂.natPair.to_comp.comp
          (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
    refine Computable₂.mk ((hf.run.comp r).of_eq ?_)
    intro p
    let n := Nat.pair p.1 (Nat.pair p.2.1 p.2.2)
    change num (f (readN n.unpair.1) n.unpair.2.unpair.1 (readN n.unpair.2.unpair.2)) = _
    simp [n, g, Function.uncurry]
  refine (Computable.nat_rec hn.run ha.run hg).of_eq ?_
  intro m
  change Nat.rec (num (a (readN m))) (fun i x => g m (i,x)) (n (readN m)) =
    num (loop (a (readN m)) (f (readN m)) (n (readN m)))
  generalize n (readN m) = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [Nat.rec, g, ih, D.read_num, loop_succ]

end C

def AllLT (n : ℕ) (p : ℕ → Prop) : Prop := ∀ i < n, p i
def ExLT (n : ℕ) (p : ℕ → Prop) : Prop := ∃ i < n, p i

namespace C

@[fun_prop] theorem allLT {n : I → ℕ} {p : I → ℕ → Prop} (hn : C n)
    (hp : C fun z : I × ℕ => p z.1 z.2) : C fun i => AllLT (n i) (p i) := by
  have l : C fun i => loop True (fun j a => a ∧ p i j) (n i) := by
    refine loopC (f:=fun i j a => a ∧ p i j) (C.const True) ?_ hn
    have h : C (fun z : I × ℕ × Prop => (z.1,z.2.1)) := by fun_prop
    have h₂ : C (fun z : I × ℕ × Prop => z.2.2) := by fun_prop
    have h₃ := C.comp hp h
    exact C.and h₂ h₃
  refine l.of_eq (fun i => ?_)
  generalize n i = m
  induction m with
  | zero => simp [AllLT]
  | succ j ih => simp [ih, AllLT, Nat.forall_lt_succ_right]

@[fun_prop] theorem exLT {n : I → ℕ} {p : I → ℕ → Prop} (hn : C n)
    (hp : C fun z : I × ℕ => p z.1 z.2) : C fun i => ExLT (n i) (p i) :=
  ((allLT hn (p:=fun i j => ¬p i j) hp.not).not).of_eq (by simp [AllLT,ExLT])

end C
end Yates
