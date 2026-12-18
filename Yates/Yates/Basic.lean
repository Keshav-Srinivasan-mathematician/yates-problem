import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose

/-!
# Computable maps between numbered spaces

Effective discrete spaces. A normal form is only required to be computable.
Every type used here is inhabited, and every number denotes an element.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Classical
namespace Yates

class D (X : Type) where
  num : X → ℕ
  readN : ℕ → X
  read_num : ∀ x, readN (num x) = x
  norm : Computable (fun n => num (readN n))

export D (num readN)
attribute [simp] D.read_num

variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

theorem num_inj {x y : X} : num x = num y ↔ x = y := by
  exact (Function.LeftInverse.injective (f := @num X _) (g := @readN X _) D.read_num).eq_iff

instance dNat : D ℕ where
  num := id
  readN := id
  read_num := by simp
  norm := Computable.id

@[simp] theorem num_nat (n : ℕ) : num n = n := rfl
@[simp] theorem read_nat (n : ℕ) : readN n = n := rfl

instance dProd : D (X × Y) where
  num q := Nat.pair (num q.1) (num q.2)
  readN n := (readN n.unpair.1, readN n.unpair.2)
  read_num q := by simp
  norm := Primrec₂.natPair.to_comp.comp
    ((D.norm (X:=X)).comp (Computable.fst.comp Computable.unpair))
    ((D.norm (X:=Y)).comp (Computable.snd.comp Computable.unpair))

@[simp] theorem num_pair (x : X) (y : Y) :
    num (x,y) = Nat.pair (num x) (num y) := rfl

@[fun_prop] def C (f : X → Y) : Prop :=
  Computable (fun n => num (f (readN n)))

namespace C

theorem run {f : X → Y} (h : C f) :
    Computable (fun n => num (f (readN n))) := h

theorem of_eq {f g : X → Y} (h : C f) (e : ∀ x, f x = g x) : C g := funext e ▸ h

@[fun_prop] theorem id : C (fun x : X => x) := D.norm

@[fun_prop] theorem const (y : Y) : C (fun _ : X => y) := Computable.const _

@[fun_prop] theorem comp {f : Y → Z} {g : X → Y} (hf : C f) (hg : C g) :
    C (fun x => f (g x)) :=
  (hf.run.comp hg.run).of_eq (by simp)

@[fun_prop] theorem pair {f : I → X} {g : I → Y} (hf : C f) (hg : C g) :
    C (fun i => (f i, g i)) := Primrec₂.natPair.to_comp.comp hf.run hg.run

@[fun_prop] theorem fst {f : I → X × Y} (hf : C f) : C fun i => (f i).1 :=
  (Computable.fst.comp (Computable.unpair.comp hf.run)).of_eq
    (fun n => by simp [show ∀ z : X × Y, num z = Nat.pair (num z.1) (num z.2) from fun z => rfl])

@[fun_prop] theorem snd {f : I → X × Y} (hf : C f) : C fun i => (f i).2 :=
  (Computable.snd.comp (Computable.unpair.comp hf.run)).of_eq
    (fun n => by simp [show ∀ z : X × Y, num z = Nat.pair (num z.1) (num z.2) from fun z => rfl])

@[fun_prop] theorem numC : C (num (X:=X)) := D.norm
@[fun_prop] theorem readC : C (readN (X:=X)) := D.norm

theorem lift {f : X → Y} {g : ℕ → ℕ} (hg : Computable g)
    (h : ∀ x, g (num x) = num (f x)) : C f :=
  (hg.comp (D.norm (X:=X))).of_eq (fun n => h (readN n))

@[fun_prop] theorem add {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => f i + g i := Primrec.nat_add.to_comp.comp hf.run hg.run

@[fun_prop] theorem succ {f : I → ℕ} (hf : C f) : C fun i => (f i).succ :=
  Computable.succ.comp hf.run

@[fun_prop] theorem sub {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => f i - g i :=
  Primrec.nat_sub.to_comp.comp hf.run hg.run

@[fun_prop] theorem mul {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => f i * g i :=
  Primrec.nat_mul.to_comp.comp hf.run hg.run

@[fun_prop] theorem div {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => f i / g i :=
  Primrec.nat_div.to_comp.comp hf.run hg.run

@[fun_prop] theorem mod {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => f i % g i :=
  Primrec.nat_mod.to_comp.comp hf.run hg.run

@[fun_prop] theorem min {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => min (f i) (g i) :=
  Primrec.nat_min.to_comp.comp hf.run hg.run

@[fun_prop] theorem max {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => max (f i) (g i) :=
  Primrec.nat_max.to_comp.comp hf.run hg.run

@[fun_prop] theorem pairN {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => Nat.pair (f i) (g i) :=
  Primrec₂.natPair.to_comp.comp hf.run hg.run

@[fun_prop] theorem unpair {f : I → ℕ} (hf : C f) : C fun i => (f i).unpair :=
  hf.run.of_eq (fun n => by
    change f (readN n) = Nat.pair (f (readN n)).unpair.1 (f (readN n)).unpair.2
    exact (Nat.pair_unpair _).symm)

end C

def pn (p : Prop) : ℕ := if p then 1 else 0

instance dProp : D Prop where
  num := pn
  readN n := n = 1
  read_num p := by by_cases h : p <;> simp [pn,h]
  norm := (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
    (Primrec.const (1:ℕ)) (Primrec.const 0)).to_comp.of_eq
      (fun n => by by_cases h : n = 1 <;> simp [pn,h])

@[simp] theorem num_one (p : Prop) : num p = 1 ↔ p := by
  change pn p = 1 ↔ p
  by_cases h : p <;> simp [pn,h]

namespace C

theorem toBool {p : I → Prop} (h : C p) [DecidablePred p] :
    Computable fun n => decide (p (readN n)) := by
  have t : Primrec₂ (fun n m : ℕ => decide (n = m)) := Primrec.eq
  exact (t.to_comp.comp h.run (Computable.const 1)).of_eq (fun n => by simp)

theorem ofBool {p : I → Prop} [DecidablePred p]
    (h : Computable fun n => decide (p (readN n))) : C p := by
  apply (Computable.cond h (Computable.const (1:ℕ)) (Computable.const 0)).of_eq
  intro n
  change _ = pn (p (readN n))
  by_cases hi : p (readN n) <;> simp [pn,hi]

@[fun_prop] theorem ite {p : I → Prop} [DecidablePred p] {f g : I → X}
    (hp : C p) (hf : C f) (hg : C g) : C fun i => if p i then f i else g i :=
  (Computable.cond (hp.toBool) hf.run hg.run).of_eq
    (fun n => by by_cases t : p (readN n) <;> simp [t])

@[fun_prop] theorem eq {f g : I → X} (hf : C f) (hg : C g) :
    C fun i => f i = g i := by
  have t : Primrec₂ (fun n m : ℕ => decide (n = m)) := Primrec.eq
  apply ofBool
  exact (t.to_comp.comp hf.run hg.run).of_eq (fun n => by simp [num_inj])

@[fun_prop] theorem lt {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => f i < g i := by
  have t : Primrec₂ (fun n m : ℕ => decide (n < m)) := Primrec.nat_lt
  exact ofBool (t.to_comp.comp hf.run hg.run)

@[fun_prop] theorem le {f g : I → ℕ} (hf : C f) (hg : C g) :
    C fun i => f i ≤ g i := by
  have t : Primrec₂ (fun n m : ℕ => decide (n ≤ m)) := Primrec.nat_le
  exact ofBool (t.to_comp.comp hf.run hg.run)

@[fun_prop] theorem not {p : I → Prop} (hp : C p) : C fun i => ¬ p i :=
  (hp.ite (C.const False) (C.const True)).of_eq (fun i => by simp)

@[fun_prop] theorem and {p q : I → Prop} (hp : C p) (hq : C q) :
    C fun i => p i ∧ q i :=
  (hp.ite hq (C.const False)).of_eq (fun i => by by_cases h : p i <;> simp [h])

@[fun_prop] theorem or {p q : I → Prop} (hp : C p) (hq : C q) :
    C fun i => p i ∨ q i :=
  (hp.ite (C.const True) hq).of_eq (fun i => by by_cases h : p i <;> simp [h])

@[fun_prop] theorem iff {p q : I → Prop} (hp : C p) (hq : C q) :
    C fun i => p i ↔ q i := (hp.eq hq).of_eq (by simp)

@[fun_prop] theorem ne {f g : I → X} (hf : C f) (hg : C g) :
    C fun i => f i ≠ g i := (hf.eq hg).not

theorem ofRuns {f : I → X} {g : ℕ → ℕ} (hg : Computable g)
    (h : ∀ n, g n = num (f (readN n))) : C f := hg.of_eq h

theorem toComp {f : ℕ → ℕ} (h : C f) : Computable f := h

theorem findN {p : I → ℕ → Prop} [∀ i, DecidablePred (p i)]
    (hp : C fun z : I × ℕ => p z.1 z.2) (H : ∀ i, ∃ k, p i k) :
    C fun i => Nat.find (H i) := by
  have cv : Computable₂ (fun n k : ℕ => decide (p (readN n) k)) := by
    apply Computable₂.mk
    refine (hp.toBool.comp Primrec₂.natPair.to_comp).of_eq ?_
    intro q
    change decide (p (readN (Nat.pair q.1 q.2).unpair.1) (Nat.pair q.1 q.2).unpair.2) = _
    simp
  apply (Partrec.rfind cv.partrec₂).of_eq_tot
  intro n
  change Nat.find (H (readN n)) ∈ Nat.rfind _
  rw [Nat.mem_rfind]
  exact ⟨by simp [Nat.find_spec], fun {m} hm => by simp [Nat.find_min (H (readN n)) hm]⟩

theorem choose {p : I → X → Prop} (hp : C fun z : I × X => p z.1 z.2)
    (H : ∀ i, ∃ x, p i x) : ∃ f : I → X, C f ∧ ∀ i, p i (f i) := by
  have e (i) : ∃ n : ℕ, p i (readN n) := by
    obtain ⟨x,hx⟩ := H i
    exact ⟨num x, by simpa using hx⟩
  have h : C fun z : I × ℕ => p z.1 (readN z.2) :=
    hp.comp (C.fst C.id |>.pair (C.readC.comp (C.snd C.id)))
  exact ⟨_, C.readC.comp (h.findN e), fun i => Nat.find_spec (e i)⟩

end C
end Yates
