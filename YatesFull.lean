/- A minimal Turing degree without a strong minimal cover.
Lean 4.21.0, mathlib4 v4.21.0. Extended single-file edition including jump control and tree results. -/
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Countable.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring
import Mathlib.Order.Atoms

/-! ## File Yates/Basic.lean -/

section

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

end

end

/-! ## File Yates/Recur.lean -/

section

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

end

end

/-! ## File Yates/Lists.lean -/

section

/-!
# Lists and canonical codes for finite sets

A finite set is coded by the least code of any list enumerating it. This makes its
code independent of order and repetition.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

theorem getD_lt {a : X} {l : List X} {i : ℕ} (hi : i < l.length) :
    l.getD i a = l[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem getD_ge {a : X} {l : List X} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i a = a := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

theorem map_getD (f : X → Y) (l : List X) (i : ℕ) (a : X) :
    (l.map f).getD i (f a) = f (l.getD i a) := by
  by_cases h : i < l.length
  · rw [getD_lt (by simpa using h), getD_lt h, List.getElem_map]
  · rw [getD_ge (by simpa using Nat.le_of_not_lt h), getD_ge (Nat.le_of_not_lt h)]

theorem map_range_getD (f : X → Y) (l : List X) (a : X) :
    (List.range l.length).map (fun i => f (l.getD i a)) = l.map f := by
  apply List.ext_getElem (by simp)
  intro i _ h
  simp only [List.getElem_map, List.getElem_range, getD_lt (by simpa using h : i < l.length)]

private theorem compMap {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun l : List ℕ => l.map f) := by
  let g := fun l : List ℕ => fun z : ℕ × List ℕ => z.2 ++ [f (l.getD z.1 0)]
  have hg : Computable₂ g :=
    Computable₂.mk <| Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp ((Primrec.list_getD 0).to_comp.comp Computable.fst
        (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec Computable.list_length (Computable.const []) hg).of_eq ?_
  intro l
  rw [← map_range_getD f l 0]
  generalize l.length = m
  induction m with
  | zero => rfl
  | succ j ih => simp only [Nat.rec, ih, List.range_succ, List.map_append, List.map_singleton, g]

def nlist (n : ℕ) : List ℕ := (Encodable.decode n).getD []
theorem compNList : Computable nlist := Primrec.decode.to_comp.option_getD (Computable.const [])

instance dList : D (List X) where
  num l := Encodable.encode (l.map num)
  readN n := (nlist n).map readN
  read_num l := by simp [nlist, List.map_map, Function.comp_def]
  norm := (Primrec.encode.to_comp.comp ((compMap (D.norm (X:=X))).comp compNList)).of_eq
    (fun n => by simp [List.map_map, Function.comp_def])

theorem num_list (l : List X) : num l = Encodable.encode (l.map num) := rfl

theorem C.onList {l : I → List X} (hl : C l) :
    Computable fun n => (l (readN n)).map num :=
  (compNList.comp hl.run).of_eq (by simp [nlist,num_list])

namespace C

theorem ofList {l : I → List X}
    (h : Computable fun n => (l (readN n)).map num) : C l :=
  Primrec.encode.to_comp.comp h

@[fun_prop] theorem len {l : I → List X} (hl : C l) :
    C fun i => (l i).length :=
  (Computable.list_length.comp hl.onList).of_eq (by simp)

@[fun_prop] theorem cons {x : I → X} {l : I → List X} (hx : C x) (hl : C l) :
    C fun i => x i :: l i :=
  ofList <| (Computable.list_cons.comp hx.run hl.onList).of_eq (by simp)

@[fun_prop] theorem append {l m : I → List X} (hl : C l) (hm : C m) :
    C fun i => l i ++ m i :=
  ofList <| (Computable.list_append.comp hl.onList hm.onList).of_eq (by simp)

@[fun_prop] theorem getD {l : I → List X} {n : I → ℕ} {a : I → X}
    (hl : C l) (hn : C n) (ha : C a) : C fun i => (l i).getD (n i) (a i) := by
  refine ((Computable.list_getElem?.comp hl.onList hn.run).option_getD ha.run).of_eq ?_
  intro m
  exact map_getD num _ _ _

@[fun_prop] theorem range {n : I → ℕ} (hn : C n) : C fun i => List.range (n i) :=
  ofList <| (Primrec.list_range.to_comp.comp hn.run).of_eq
    (by simp [show num (X:=ℕ) = _root_.id from rfl])

@[fun_prop] theorem tabulate {n : I → ℕ} {f : I → ℕ → X}
    (hn : C n) (hf : C fun z : I × ℕ => f z.1 z.2) :
    C fun i => (List.range (n i)).map (f i) := by
  let g := fun i j (l : List X) => l ++ [f i j]
  have hg : C fun z : I × ℕ × List X => g z.1 z.2.1 z.2.2 := by
    have r : C (fun z : I × ℕ × List X => (z.1,z.2.1)) := by fun_prop
    have s := C.comp hf r
    exact append (by fun_prop) (s.cons (C.const []))
  refine (loopC (C.const []) hg hn).of_eq ?_
  intro i
  generalize n i = m
  induction m with
  | zero => rfl
  | succ j ih => simp [g, ih, List.range_succ]

@[fun_prop] theorem map {l : I → List X} {f : I → X → Y}
    (hl : C l) (hf : C fun z : I × X => f z.1 z.2) :
    C fun i => (l i).map (f i) := by
  have h : C fun z : I × ℕ => (z.1, (l z.1).getD z.2 (readN 0)) := by fun_prop
  have h' := C.comp hf h
  refine (tabulate (f:=fun i n => f i ((l i).getD n (readN 0))) hl.len h').of_eq ?_
  intro i
  exact map_range_getD _ _ _

@[fun_prop] theorem take {l : I → List X} {n : I → ℕ} (hl : C l) (hn : C n) :
    C fun i => (l i).take (n i) := by
  have h : C fun i => (List.range (Min.min (n i) (l i).length)).map
      (fun j => (l i).getD j (readN 0)) := by fun_prop
  refine h.of_eq (fun i => ?_)
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  exact getD_lt (lt_of_lt_of_le hj (List.length_take_le' _ _))

end C

def Every (l : List X) (p : X → Prop) : Prop := ∀ x ∈ l, p x
def AnyIn (l : List X) (p : X → Prop) : Prop := ∃ x ∈ l, p x

@[fun_prop] theorem C.every {l : I → List X} {p : I → X → Prop}
    (hl : C l) (hp : C fun z : I × X => p z.1 z.2) :
    C fun i => Every (l i) (p i) := by
  have h : C fun z : I × ℕ => (z.1,(l z.1).getD z.2 (readN 0)) := by fun_prop
  have h' := C.comp hp h
  refine (C.allLT (p:=fun i j => p i ((l i).getD j (readN 0))) hl.len h').of_eq (fun i => ?_)
  apply propext
  constructor
  · intro ht x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    simpa only [getD_lt hj] using ht j hj
  · intro ht j hj
    rw [getD_lt hj]
    exact ht _ (List.getElem_mem _)

@[fun_prop] theorem C.anyIn {l : I → List X} {p : I → X → Prop}
    (hl : C l) (hp : C fun z : I × X => p z.1 z.2) :
    C fun i => AnyIn (l i) (p i) :=
  ((C.every (p:=fun i x => ¬p i x) hl hp.not).not).of_eq (by simp [AnyIn,Every])

@[fun_prop] theorem C.memList {l : I → List X} {x : I → X} (hx : C x) (hl : C l) :
    C fun i => x i ∈ l i := by
  have h : C fun i => AnyIn (l i) (fun a => x i = a) := by fun_prop
  exact h.of_eq (by simp [AnyIn])

theorem C.sameList {l m : I → List X} (hl : C l) (hm : C m) :
    C fun i => (l i).toFinset = (m i).toFinset := by
  have h : C fun i => Every (l i) (fun x => x ∈ m i) ∧ Every (m i) (fun x => x ∈ l i) := by
    fun_prop
  refine h.of_eq (fun i => propext ⟨fun r => ?_, fun r => ?_⟩)
  · ext x; simpa using (show x ∈ l i ↔ x ∈ m i from ⟨r.1 x, r.2 x⟩)
  · constructor <;> intro x hx
    · simpa using (show x ∈ (m i).toFinset by rw [← r]; simpa)
    · have e : x ∈ (l i).toFinset := by rw [r]; simpa
      simpa using e

private theorem hasCode (s : Finset X) : ∃ n, (readN (X:=List X) n).toFinset = s :=
  ⟨num s.toList, by rw [D.read_num]; simp⟩

def setN (s : Finset X) : ℕ := Nat.find (hasCode s)

@[simp] theorem setN_spec (s : Finset X) :
    (readN (X:=List X) (setN s)).toFinset = s := Nat.find_spec (hasCode s)

theorem setN_list : C (fun l : List X => setN l.toFinset) := by
  refine C.findN (p:=fun (l : List X) n => (readN (X:=List X) n).toFinset = l.toFinset) ?_
    (fun l => hasCode l.toFinset)
  exact C.sameList (by fun_prop) (by fun_prop)

instance dFinset : D (Finset X) where
  num := setN
  readN n := (readN (X:=List X) n).toFinset
  read_num := setN_spec
  norm := setN_list.run

def reprL (s : Finset X) : List X := readN (num s)
@[simp] theorem set_repr (s : Finset X) : (reprL s).toFinset = s := setN_spec _
@[simp] theorem mem_repr {s : Finset X} {x : X} : x ∈ reprL s ↔ x ∈ s :=
  (List.mem_toFinset.symm.trans (by rw [set_repr]))

@[fun_prop] theorem C.repr {f : I → Finset X} (hf : C f) : C fun i => reprL (f i) :=
  C.readC.comp (C.numC.comp hf)

@[fun_prop] theorem C.toFinset [DecidableEq X] {l : I → List X} (hl : C l) :
    C fun i => (l i).toFinset := by
  have h := C.comp (setN_list (X:=X)) hl
  change Computable (fun n => setN ((l (readN n)).toFinset))
  convert h.run using 1
  funext n
  exact congrArg setN (by ext; simp)

end Yates

end

end

/-! ## File Yates/Finite.lean -/

section

/-!
# Effective finite operations

These rules let the computability proofs reduce finite quantifiers, unions,
products, powersets and maxima to computable operations on numerical codes.
-/

set_option autoImplicit false
set_option maxHeartbeats 65000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

def All (s : Finset X) (p : X → Prop) : Prop := ∀ x ∈ s, p x
def Ex (s : Finset X) (p : X → Prop) : Prop := ∃ x ∈ s, p x

@[fun_prop] theorem C.all {s : I → Finset X} {p : I → X → Prop}
    (hs : C s) (hp : C fun z : I × X => p z.1 z.2) :
    C fun i => All (s i) (p i) :=
  (C.every hs.repr hp).of_eq (by simp [All,Every])

@[fun_prop] theorem C.ex {s : I → Finset X} {p : I → X → Prop}
    (hs : C s) (hp : C fun z : I × X => p z.1 z.2) :
    C fun i => Ex (s i) (p i) :=
  (C.anyIn hs.repr hp).of_eq (by simp [Ex,AnyIn])

@[fun_prop] theorem C.mem {x : I → X} {s : I → Finset X} (hx : C x) (hs : C s) :
    C fun i => x i ∈ s i :=
  (C.memList hx hs.repr).of_eq (by simp)

@[fun_prop] theorem C.subset {s t : I → Finset X} (hs : C s) (ht : C t) :
    C fun i => s i ⊆ t i := by
  have h : C fun i => All (s i) (fun a => a ∈ t i) := by fun_prop
  exact h.of_eq (fun i => propext ⟨fun r _ hx => r _ hx, fun r _ hx => r hx⟩)

@[fun_prop] theorem C.frange {n : I → ℕ} (hn : C n) :
    C fun i => Finset.range (n i) :=
  hn.range.toFinset.of_eq (fun i => by ext x; simp)

@[fun_prop] theorem C.single {x : I → X} (hx : C x) : C fun i => ({x i} : Finset X) :=
  (hx.cons (C.const [])).toFinset.of_eq (by simp)

@[fun_prop] theorem C.insert [DecidableEq X] {x : I → X} {s : I → Finset X}
    (hx : C x) (hs : C s) : C fun i => Insert.insert (x i) (s i) :=
  (hx.cons hs.repr).toFinset.of_eq (fun i => by ext a; simp)

@[fun_prop] theorem C.union [DecidableEq X] {s t : I → Finset X} (hs : C s) (ht : C t) :
    C fun i => s i ∪ t i :=
  (hs.repr.append ht.repr).toFinset.of_eq (fun i => by ext a; simp)

@[fun_prop] theorem C.image [DecidableEq Y] {s : I → Finset X} {f : I → X → Y}
    (hs : C s) (hf : C fun z : I × X => f z.1 z.2) :
    C fun i => (s i).image (f i) :=
  (C.map hs.repr hf).toFinset.of_eq (fun i => by ext y; simp)

theorem C.bySpec {f : I → X} (p : I → X → Prop) (hp : C fun z : I × X => p z.1 z.2)
    (hs : ∀ i x, p i x ↔ x = f i) : C f := by
  obtain ⟨g,hg,h⟩ := C.choose hp (fun i => ⟨f i,(hs i _).2 rfl⟩)
  exact hg.of_eq (fun i => (hs i _).1 (h i))

theorem C.finSpec {f : I → Finset X} (p : I → Finset X → Prop)
    (hp : C fun z : I × Finset X => p z.1 z.2)
    (hs : ∀ i s, p i s ↔ s ⊆ f i ∧ f i ⊆ s) : C f :=
  C.bySpec p hp (fun i s => by rw [hs]; exact ⟨fun h => Finset.Subset.antisymm h.1 h.2,
    fun h => by rw [h]; simp⟩)

@[fun_prop] theorem C.filter {s : I → Finset X} {p : I → X → Prop}
    [∀ i, DecidablePred (p i)] (hs : C s) (hp : C fun z : I × X => p z.1 z.2) :
    C fun i => (s i).filter (p i) := by
  refine C.finSpec (fun i t => All t (fun x => x ∈ s i ∧ p i x) ∧
    All (s i) (fun x => ¬p i x ∨ x ∈ t)) ?_ ?_
  · fun_prop
  · intro i t
    simp only [All,Finset.subset_iff,Finset.mem_filter,and_imp,← imp_iff_not_or]

@[fun_prop] theorem C.inter [DecidableEq X] {s t : I → Finset X} (hs : C s) (ht : C t) :
    C fun i => s i ∩ t i := by
  have h : C fun i => (s i).filter (fun x => x ∈ t i) := by fun_prop
  exact h.of_eq (fun i => by ext x; simp)

@[fun_prop] theorem C.sdiff [DecidableEq X] {s t : I → Finset X} (hs : C s) (ht : C t) :
    C fun i => s i \ t i := by
  have h : C fun i => (s i).filter (fun x => x ∉ t i) := by fun_prop
  exact h.of_eq (fun i => by ext x; simp)

@[fun_prop] theorem C.powerset {s : I → Finset X} (hs : C s) :
    C fun i => (s i).powerset := by
  refine C.finSpec (fun i t => All t (fun u => u ⊆ s i) ∧
    ∅ ∈ t ∧ All t (fun u => All (s i) (fun x => Insert.insert x u ∈ t))) (by fun_prop) ?_
  intro i t
  simp only [All,Finset.subset_iff,Finset.mem_powerset]
  constructor
  · exact fun ⟨h₁,h₂,h₃⟩ => ⟨h₁,fun u h => by
      induction u using Finset.induction_on with
      | empty => exact h₂
      | @insert x u _ ih =>
        exact h₃ _ (ih fun _ hy => h (Finset.mem_insert_of_mem hy)) x
          (h (Finset.mem_insert_self _ _))⟩
  · rintro ⟨a,b⟩
    exact ⟨a,b (by simp), fun u hu x hx => b (Finset.insert_subset hx (a hu))⟩

@[fun_prop] theorem C.biUnion [DecidableEq Y] {s : I → Finset X} {f : I → X → Finset Y}
    (hs : C s) (hf : C fun z : I × X => f z.1 z.2) :
    C fun i => (s i).biUnion (f i) := by
  refine C.finSpec (fun i t => All t (fun y => Ex (s i) (fun x => y ∈ f i x)) ∧
    All (s i) (fun x => f i x ⊆ t)) (by fun_prop) ?_
  intro i t
  simp only [All,Ex,Finset.subset_iff,Finset.mem_biUnion]
  exact and_congr Iff.rfl ⟨fun h _ ⟨x,hx,hy⟩ => h x hx hy,
    fun h x hx _ hy => h ⟨x,hx,hy⟩⟩

@[fun_prop] theorem C.product {s : I → Finset X} {t : I → Finset Y} (hs : C s) (ht : C t) :
    C fun i => (s i).product (t i) := by
  have h : C fun i => (s i).biUnion (fun x => (t i).image (fun y => (x,y))) := by fun_prop
  exact h.of_eq (fun i => by ext ⟨x,y⟩; simp)

theorem C.cardList (X : Type) [D X] : C (fun l : List X => l.toFinset.card) := by
  let f (l : List X) (j c : ℕ) := if l.getD j (readN 0) ∈ l.take j then c else c+1
  have h : C fun l : List X => loop 0 (f l) l.length := by
    refine C.loopC (C.const 0) (f:=f) ?_ (by fun_prop)
    have hp : C (fun q : List X × ℕ × ℕ => q.1.getD q.2.1 (readN 0) ∈ q.1.take q.2.1) :=
      C.memList (by fun_prop) (by fun_prop)
    unfold f
    exact hp.ite (by fun_prop) (by fun_prop)
  refine h.of_eq (fun l => ?_)
  have r (j : ℕ) (hj : j ≤ l.length) : loop 0 (f l) j = (l.take j).toFinset.card := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [loop_succ, ih (by omega), List.take_succ_eq_append_getElem hj]
      unfold f
      rw [getD_lt hj]
      have e : (l.take j ++ [l[j]]).toFinset = Insert.insert l[j] (l.take j).toFinset := by
        ext; simp only [List.mem_toFinset,List.mem_append,List.mem_singleton,Finset.mem_insert,or_comm]
      rw [e]
      split
      · next hmem => rw [Finset.insert_eq_of_mem (by simpa using hmem)]
      · next hmem => exact (Finset.card_insert_of_notMem (by simpa using hmem)).symm
  simpa using r l.length le_rfl

@[fun_prop] theorem C.card {s : I → Finset X} (hs : C s) : C fun i => (s i).card :=
  ((cardList X).comp hs.repr).of_eq (by simp)

@[fun_prop] theorem C.nonempty {s : I → Finset X} (hs : C s) :
    C fun i => (s i).Nonempty :=
  ((C.const 0).lt hs.card).of_eq (by simp [Finset.card_pos])

@[fun_prop] theorem C.disjoint {s t : I → Finset X} (hs : C s) (ht : C t) :
    C fun i => Disjoint (s i) (t i) :=
  ((hs.inter ht).eq (C.const ∅)).of_eq (by simp [Finset.disjoint_iff_inter_eq_empty])

def IfP (p q : Prop) := p → q
@[fun_prop] theorem C.ifP {p q : I → Prop} (hp : C p) (hq : C q) :
    C fun i => IfP (p i) (q i) := hp.imp hq

private theorem pickEx (X : Type) [D X] :
    ∃ f : Finset X → X, C f ∧ ∀ s, s.Nonempty → f s ∈ s := by
  refine C.choose (p:=fun (s : Finset X) x => IfP s.Nonempty (x ∈ s)) (by fun_prop) ?_
  intro s
  by_cases h : s.Nonempty
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,fun _ => hx⟩
  · exact ⟨readN 0,fun t => (h t).elim⟩

def pick (s : Finset X) : X := (pickEx X).choose s

@[fun_prop] theorem C.pickC : C (pick (X:=X)) :=
  (pickEx X).choose_spec.1

theorem pick_mem {s : Finset X} (h : s.Nonempty) : pick s ∈ s :=
  (pickEx X).choose_spec.2 _ h

@[fun_prop] theorem C.sup {s : I → Finset X} {f : I → X → ℕ}
    (hs : C s) (hf : C fun z : I × X => f z.1 z.2) :
    C fun i => (s i).sup (f i) := by
  refine C.bySpec (fun i n => All (s i) (fun x => f i x ≤ n) ∧
    (n = 0 ∨ Ex (s i) (fun x => n = f i x))) (by fun_prop) ?_
  intro i n
  constructor
  · rintro ⟨h,rfl|⟨x,hx,rfl⟩⟩
    · exact le_antisymm (Nat.zero_le _) (Finset.sup_le h)
    · exact le_antisymm (Finset.le_sup hx) (Finset.sup_le h)
  · rintro rfl
    refine ⟨fun x hx => Finset.le_sup hx,?_⟩
    by_cases h : (s i).Nonempty
    · exact Or.inr (Finset.exists_mem_eq_sup _ h _)
    · left; simp [Finset.not_nonempty_iff_eq_empty.mp h]

end Yates

end

end

/-! ## File Yates/Oracle.lean -/

section

/-!
# Oracle computations and degree comparisons

We apply mathlib's reducibility to total functions. The relation R lifts this
notion to the numbered finite data used throughout the construction.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

abbrev RealN := ℕ → ℕ
abbrev Word := List ℕ

def tot (x : RealN) : ℕ →. ℕ := fun n => Part.some (x n)
def TR (x y : RealN) := TuringReducible (tot x) (tot y)

infix:50 " ≼ₜ " => TR

def Zero : RealN := fun _ => 0
def Minimal (x : RealN) : Prop :=
  ¬x ≼ₜ Zero ∧ ∀ y, y ≼ₜ x → y ≼ₜ Zero ∨ x ≼ₜ y
def Strict (x y : RealN) := x ≼ₜ y ∧ ¬y ≼ₜ x
def StrongMinimalCover (x y : RealN) := Strict x y ∧ ∀ z, Strict z y → z ≼ₜ x

variable {x y z : RealN}

@[refl] theorem TR.refl (x : RealN) : x ≼ₜ x := TuringReducible.rfl
@[trans] theorem TR.trans (h : x ≼ₜ y) (k : y ≼ₜ z) : x ≼ₜ z :=
  TuringReducible.trans h k

theorem TR.bottom_iff : x ≼ₜ Zero ↔ C x :=
  ⟨fun h => Partrec.nat_iff.mpr (TuringReducible.partrec_of_zero h),
   fun h => (Partrec.nat_iff.mp h.toComp).turingReducible⟩

instance countC : Countable {f : I → X // C f} := by
  have h (f : {f : I → X // C f}) :
      ∃ c : Nat.Partrec.Code, c.eval = tot (fun n => num (f.val (readN n))) :=
    Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp f.property.run)
  refine Function.Injective.countable (f:=fun f => (h f).choose) ?_
  intro f g e
  apply Subtype.ext
  funext a
  have k := congrArg (fun c : Nat.Partrec.Code => c.eval) e
  dsimp only at k
  rw [(h f).choose_spec, (h g).choose_spec] at k
  simpa only [tot,D.read_num,Part.some_inj,num_inj] using congrFun k (num a)

def R (x : RealN) (f : I → X) := (fun n => num (f (readN n))) ≼ₜ x

theorem C.rel {f : I → X} (h : C f) : R x f :=
  (Partrec.nat_iff.mp h.run).turingReducible

theorem R.oracle (x : RealN) : R x x := TR.refl x

theorem R.trans {f : I → X} (hf : R x f) (hxy : x ≼ₜ y) : R y f :=
  TR.trans hf hxy

theorem R.of_eq {f g : I → X} (h : R x f) (e : ∀ i, f i = g i) : R x g := funext e ▸ h

theorem R.comp {f : Y → Z} {g : X → Y} (hf : R x f) (hg : R x g) :
    R x fun i => f (g i) := by
  unfold R TR TuringReducible tot at *
  convert RecursiveIn.comp hf hg using 1
  funext n
  simp [Part.bind_some]

theorem C.compR {f : Y → Z} {g : X → Y} (hf : C f) (hg : R x g) :
    R x fun i => f (g i) := hf.rel.comp hg

theorem R.pair {f : I → X} {g : I → Y} (hf : R x f) (hg : R x g) :
    R x fun i => (f i,g i) := by
  unfold R TR TuringReducible tot at *
  convert RecursiveIn.pair hf hg using 1
  funext i
  simp [Seq.seq]

theorem R.toTR (hf : R x y) : y ≼ₜ x := hf

@[simp] theorem num_zero (p : Prop) : num p = 0 ↔ ¬ p := by
  change pn p = 0 ↔ ¬p
  by_cases h : p <;> simp [pn,h]

theorem R.findN {p : I → ℕ → Prop} [∀ i, DecidablePred (p i)]
    (hp : R x fun z : I × ℕ => p z.1 z.2) (H : ∀ i, ∃ k, p i k) :
    R x fun i => Nat.find (H i) := by
  have h : R x fun z : I × ℕ => ¬p z.1 z.2 :=
    C.compR (f:=fun a : Prop => ¬a) (C.not C.id) hp
  have nz (q : Prop) : num (¬q) = 0 ↔ q := by
    change pn (¬q) = 0 ↔ q
    by_cases h : q <;> simp [pn,h]
  unfold R TR TuringReducible tot at h ⊢
  convert RecursiveIn.rfind h using 1
  funext m
  symm
  rw [Part.eq_some_iff, Nat.mem_rfind]
  have e (j : ℕ) : readN (X:=I × ℕ) (Nat.pair m j) = (readN m,j) := by
    change (readN (Nat.pair m j).unpair.1,(Nat.pair m j).unpair.2) = _
    simp
  exact ⟨by simp [e,nz,Nat.find_spec],fun {k} hk => by simp [e,nz,Nat.find_min (H (readN m)) hk]⟩
theorem R.loopC {a : I → X} {f : I → ℕ → X → X} {n : I → ℕ}
    (ha : R x a) (hf : R x fun z : I × ℕ × X => f z.1 z.2.1 z.2.2)
    (hn : R x n) : R x fun i => loop (a i) (f i) (n i) := by
  have h : R x (fun q : I × ℕ => loop (a q.1) (f q.1) q.2) := by
    unfold R TR TuringReducible tot at ha hf ⊢
    convert RecursiveIn.prec ha hf using 1
    funext k
    change Part.some (num (loop (a (readN k.unpair.1)) (f (readN k.unpair.1)) k.unpair.2)) = _
    cases k.unpair with
    | mk m j =>
      dsimp
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [loop_succ]
        simp only [Nat.rec,← ih,Part.bind_some]
        have r (w : X) : readN (X:=I × ℕ × X) (Nat.pair m (Nat.pair j (num w))) =
            (readN m,j,w) := by
          let b := Nat.pair m (Nat.pair j (num w))
          change (readN b.unpair.1,b.unpair.2.unpair.1,readN b.unpair.2.unpair.2) = _
          simp [b]
        simp [r]
  have g := R.pair (x:=x) (C.id (X:=I)).rel hn
  exact h.comp g

def pref (a : ℕ → X) (n : ℕ) := (List.range n).map a

@[simp] theorem len_pref (a : ℕ → X) (n : ℕ) : (pref a n).length = n := by
  simp [pref]

@[simp] theorem pref_zero (a : ℕ → X) : pref a 0 = [] := rfl

theorem pref_succ (a : ℕ → X) (n : ℕ) : pref a (n+1) = pref a n ++ [a n] := by
  simp [pref,List.range_succ]

@[simp] theorem get_pref {a : ℕ → X} {n i : ℕ} (hi : i < (pref a n).length) :
    (pref a n)[i] = a i := by simp [pref]

theorem getD_pref (a : ℕ → X) {n i : ℕ} (hi : i < n) (d : X) :
    (pref a n).getD i d = a i := by rw [getD_lt (by simpa using hi), get_pref]

theorem take_pref (a : ℕ → X) {m n : ℕ} (h : m ≤ n) :
    (pref a n).take m = pref a m := by
  apply List.ext_getElem (by simp [min_eq_left h])
  intro i _ _
  simp

theorem pref_eq {a b : ℕ → X} {n : ℕ} :
    pref a n = pref b n ↔ ∀ i < n, a i = b i := by
  constructor
  · intro h i hi
    exact (getD_pref a hi (a i)).symm.trans (h ▸ getD_pref b hi (a i))
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    simpa using h i (by simpa using hi)

theorem R.prefR {a : ℕ → X} (h : R x a) : R x (pref a) := by
  have g : R x fun p : ℕ × ℕ × List X => p.2.2 ++ [a p.2.1] := by
    have v : C (fun p : ℕ × ℕ × List X => p.2.1) := by fun_prop
    have w : C (fun p : ℕ × ℕ × List X => p.2.2) := by fun_prop
    have t : C (fun p : List X × X => p.1 ++ [p.2]) := by fun_prop
    exact t.compR (w.rel.pair (h.comp v.rel))
  have h' := R.loopC (f:=fun (_ : ℕ) j l => l ++ [a j]) (C.const []).rel g C.id.rel
  refine h'.of_eq (fun i => ?_)
  change loop [] (fun j l => l ++ [a j]) i = pref a i
  induction i with
  | zero => rfl
  | succ j ih => rw [loop_succ, ih,pref_succ]

theorem R.search {p : I → ℕ → Prop} {f : I → ℕ → X} {g : I → X}
    (hp : R x fun z : I × ℕ => p z.1 z.2) (hf : R x fun z : I × ℕ => f z.1 z.2)
    (H : ∀ i, ∃ k, p i k) (hg : ∀ i k, p i k → f i k = g i) : R x g := by
  have h := R.findN hp H
  have e := hf.comp ((C.id (X:=I)).rel.pair h)
  exact e.of_eq (fun i => hg _ _ (Nat.find_spec (H i)))

end Yates

end

end

/-! ## File Yates/Machine.lean -/

section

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

end

end

/-! ## File Yates/Table.lean -/

section

/-!
# Truth tables, graphs and finite uses

A truth table asks for a computably bounded prefix, measured in
whole entries. Its table is total even on strings of the wrong length.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R dProd dList dFinset
variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

structure Table where
  useN : ℕ → ℕ
  run : ℕ × Word → ℕ
  cu : C useN
  cr : C run

attribute [fun_prop] Table.cu Table.cr

variable {x y z : RealN} {p q : Table} {m n : ℕ}

instance : Inhabited Table := ⟨Table.mk (fun _ => 0) (fun _ => 0) (C.const 0) (C.const 0)⟩

instance : Countable Table := by
  let F (r : Table) : {f : ℕ → ℕ // C f} × Prog := (⟨r.useN,r.cu⟩,⟨r.run,r.cr⟩)
  refine Function.Injective.countable (f:=F) ?_
  rintro ⟨u,f,hu,hf⟩ ⟨v,g,hv,hg⟩ h
  simp [F] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

def Table.atW (p : Table) (w : Word) (i : ℕ) :=
  p.run (i,w.take (p.useN i))
def Table.eval (p : Table) (x : RealN) (i : ℕ) := p.run (i,pref x (p.useN i))

def Table.bound (p : Table) (m : ℕ) := (Finset.range m).sup p.useN
def Table.segment (p : Table) (w : Word) (n : ℕ) : Word := pref (p.atW w) n

@[fun_prop] theorem C.prefC {f : I → ℕ → X} {n : I → ℕ}
    (hf : C fun z : I × ℕ => f z.1 z.2) (hn : C n) :
    C fun i => pref (f i) (n i) := C.tabulate hn hf

@[fun_prop] theorem C.atW {w : I → Word} {n : I → ℕ}
    (hw : C w) (hn : C n) : C fun i => p.atW (w i) (n i) := by
  unfold Table.atW; fun_prop

@[fun_prop] theorem C.bound (p : Table) : C p.bound := by unfold Table.bound; fun_prop
@[fun_prop] theorem C.segment {w : I → Word} {n : I → ℕ}
    (hw : C w) (hn : C n) : C fun i => p.segment (w i) (n i) := by
  unfold Table.segment; fun_prop

theorem Table.use_le (p : Table) {j n : ℕ} (h : j < n) : p.useN j ≤ p.bound n :=
  Finset.le_sup (f:=p.useN) (Finset.mem_range.mpr h)

theorem Table.segment_pref (p : Table) (x : RealN) (h : p.bound n ≤ m) :
    p.segment (pref x m) n = pref (p.eval x) n := by
  apply pref_eq.mpr
  intro j hj
  unfold atW eval
  rw [take_pref x (le_trans (p.use_le hj) h)]

theorem Table.tr (p : Table) (x : RealN) : p.eval x ≼ₜ x :=
  R.toTR (p.cr.compR (R.pair (C.id (X:=ℕ)).rel ((R.oracle x).prefR.comp p.cu.rel)))

def TTBelow (x : RealN) := ∀ y, y ≼ₜ x → ∃ p : Table, p.eval x = y

def Settled (e : Prog) (x : RealN) :=
  (∃ i, ∀ k, ans e i (pref x k) = 0) ∨ (∃ b : RealN, C b ∧ ∀ i, ans e i (pref x (b i)) ≠ 0)

theorem ttBelow_of_settled (h : ∀ e, Settled e x) : TTBelow x := by
  intro y hy
  obtain ⟨e,he⟩ := hy.program
  rcases h e with ⟨i,hi⟩|⟨b,hb,t⟩
  · obtain ⟨k,hk⟩ := he i
    rw [hi] at hk
    contradiction
  · refine ⟨⟨b,fun q => ans e q.1 q.2 - 1,hb,by fun_prop⟩,?_⟩
    funext i
    change ans e i (pref x (b i)) - 1 = _
    simp [he.sound (t i)]

def Binary (x : RealN) : Prop := ∀ i, x i < 2

def Table.bits (p : Table) : Table :=
  ⟨p.useN,fun q => p.run q % 2,p.cu,by fun_prop⟩

@[simp] theorem Table.binary (p : Table) (x : RealN) : Binary (p.bits.eval x) :=
  fun _ => Nat.mod_lt _ (by decide)

theorem Table.bits_eq_of_binary (h : Binary (p.eval x)) : p.bits.eval x = p.eval x :=
  funext fun n => Nat.mod_eq_of_lt (h n)

def graph (x : RealN) (n : ℕ) : ℕ := mux (x n.unpair.1 = n.unpair.2) 1 0

theorem graph_binary (x : RealN) : Binary (graph x) := by
  intro i
  unfold graph mux
  split <;> decide

theorem graph_tr (x : RealN) : graph x ≼ₜ x := by
  have a : C (fun n : ℕ => n.unpair.1) := by fun_prop
  have b : C (fun n : ℕ => n.unpair.2) := by fun_prop
  have c : C (fun q : ℕ × ℕ => mux (q.1 = q.2) 1 (0:ℕ)) := by fun_prop
  exact R.toTR (c.compR (((R.oracle x).comp a.rel).pair b.rel))

theorem tr_graph (x : RealN) : x ≼ₜ graph x := by
  let p (i n : ℕ) := graph x (Nat.pair i n) = 1
  have hp (i n) : p i n ↔ x i = n := by simp [p,graph,mux]
  have h : C fun q : ℕ × ℕ => Nat.pair q.1 q.2 := by fun_prop
  have t : C (fun n : ℕ => n = 1) := by fun_prop
  have s := t.compR ((R.oracle (graph x)).comp h.rel)
  have r := R.findN (p:=p) s (fun i => ⟨x i,(hp _ _).mpr rfl⟩)
  refine R.toTR (r.of_eq (fun i => ?_))
  exact ((hp i _).mp (Nat.find_spec _)).symm

theorem C.pref_of_c {a : ℕ → X} (ha : C a) : C (pref a) := by
  apply C.prefC (f:=fun _ => a) _ C.id
  fun_prop

theorem pref_unique {a b : ℕ → X} (h : ∀ n, pref a n = pref b n) : a = b :=
  funext fun i => pref_eq.mp (h (i+1)) i (by omega)

def pad (w : Word) (i : ℕ) := w.getD i 0

@[fun_prop] theorem C.padC {w : I → Word} {j : I → ℕ}
    (hw : C w) (hj : C j) : C fun i => pad (w i) (j i) := by unfold pad; fun_prop

@[simp] theorem pref_pad (w : Word) : pref (pad w) w.length = w := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [get_pref,pad,getD_lt hi]

theorem pref_pad_of_le {w : Word} {k : ℕ} (h : k ≤ w.length) :
    pref (pad w) k = w.take k := by rw [← take_pref (pad w) h,pref_pad]

theorem pref_mono (h : pref x n = pref y n) (hm : m ≤ n) : pref x m = pref y m := by
  rw [← take_pref x hm,h,take_pref y hm]

theorem ne_pref {x y : RealN} (h : x ≠ y) : ∃ n, pref x n ≠ pref y n := by
  by_contra! r; exact h (pref_unique r)

theorem Table.congr (p : Table) (h : pref x m = pref y m) (t : p.bound n ≤ m) :
    pref (p.eval x) n = pref (p.eval y) n := by
  rw [← p.segment_pref x t,h,p.segment_pref y t]

end Yates

end

end

/-! ## File Yates/Compact.lean -/

section

/-!
# Compactness and effective inversion

All limits use one fixed ultrafilter on the indices. Finite approximations to
a closed class can include dead ends. If the fiber is a singleton, searching
for agreement of sufficiently long approximations computes its member.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R dProd dList dFinset
variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

open Filter

/-- One fixed ultrafilter for all extractions. This makes simultaneous limits painless. -/
abbrev U : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ)).toFilter

theorem late (n : ℕ) : ∀ᶠ j in U, n ≤ j :=
  (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)

theorem later (n : ℕ) : ∀ᶠ j in U, n < j :=
  (eventually_gt_atTop n).filter_mono (Ultrafilter.of_le _)

theorem ev_choice {f : ℕ → X} {s : Finset X} (h : ∀ᶠ j in U, f j ∈ s) :
    ∃ a ∈ s, ∀ᶠ j in U, f j = a := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨i,hi⟩ := h.exists; simp at hi
  | @insert a s _ ih =>
    simp only [Finset.mem_insert] at h
    rcases Ultrafilter.eventually_or.mp h with h|h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨b,hb,t⟩ := ih h
      exact ⟨b, Finset.mem_insert_of_mem hb,t⟩

def Tend (f : ℕ → RealN) (x : RealN) :=
  ∀ n, ∀ᶠ j in U, pref (f j) n = pref x n

variable {f g : ℕ → RealN} {x y : RealN}

theorem Tend.at (h : Tend f x) (i : ℕ) : ∀ᶠ j in U, f j i = x i := by
  filter_upwards [h (i+1)] with j hj
  exact pref_eq.mp hj _ (Nat.lt_succ_self _)

theorem extract (h : ∀ i, ∃ s : Finset ℕ, ∀ᶠ j in U, f j i ∈ s) :
    ∃ x, Tend f x := by
  have e (i) : ∃ a, ∀ᶠ j in U, f j i = a := by
    obtain ⟨s,hs⟩ := h i
    obtain ⟨a,_,ha⟩ := ev_choice (f:=fun j => f j i) hs
    exact ⟨a,ha⟩
  choose x hx using e
  refine ⟨x,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih,hx n] with j hj hj'
    rw [pref_succ,pref_succ,hj,hj']

theorem Tend.table (h : Tend f x) (p : Table) : Tend (fun j => p.eval (f j)) (p.eval x) := by
  intro n
  filter_upwards [h (p.bound n)] with j hj using p.congr hj le_rfl

theorem Tend.eq (hf : Tend f x) (hg : Tend g y)
    (h : ∀ n, ∀ᶠ j in U, pref (f j) n = pref (g j) n) : x = y := by
  apply pref_unique
  intro n
  obtain ⟨j,t,a,b⟩ := ((h n).and ((hf n).and (hg n))).exists
  exact a.symm.trans (t.trans b)

scoped notation "Alphabet" => (ℕ → Finset ℕ)
def Fits (s : Alphabet) (x : RealN) := ∀ i, x i ∈ s i

theorem extract_fits {s : Alphabet} (h : ∀ᶠ j in U, Fits s (f j)) :
    ∃ x, Tend f x := by
  apply extract
  intro i
  exact ⟨s i,h.mono fun _ r => r i⟩

theorem Tend.fits {s : Alphabet} (h : Tend f x)
    (hs : ∀ i, ∀ᶠ j in U, f j i ∈ s i) : Fits s x := by
  intro i
  obtain ⟨j,t,a⟩ := ((h.at i).and (hs i)).exists
  exact t ▸ a

def nextS (s : Finset (List X)) (t : Finset X) : Finset (List X) :=
  s.biUnion fun l => t.image (fun x => l ++ [x])

@[fun_prop] theorem C.nextSC {s : I → Finset (List X)} {t : I → Finset X}
    (hs : C s) (ht : C t) : C fun i => nextS (s i) (t i) := by
  unfold nextS; fun_prop

def vec (s : ℕ → Finset X) (n : ℕ) : Finset (List X) :=
  loop {[]} (fun i t => nextS t (s i)) n

@[fun_prop] theorem C.vecC {s : I → ℕ → Finset X} {n : I → ℕ}
    (hs : C fun z : I × ℕ => s z.1 z.2) (hn : C n) : C fun i => vec (s i) (n i) := by
  unfold vec; fun_prop

@[simp] theorem vec_zero (s : ℕ → Finset X) : vec s 0 = {[]} := rfl
theorem vec_succ (s : ℕ → Finset X) (n : ℕ) :
    vec s (n+1) = nextS (vec s n) (s n) := rfl

theorem mem_nextS {s : Finset (List X)} {t : Finset X} {w : List X} :
    w ∈ nextS s t ↔ ∃ l ∈ s, ∃ x ∈ t, l ++ [x] = w := by
  simp [nextS]

theorem vec_len {s : ℕ → Finset X} {n : ℕ} {w : List X} (h : w ∈ vec s n) :
    w.length = n := by
  induction n generalizing w with
  | zero => simp at h; simp [h]
  | succ n ih =>
    obtain ⟨l,hl,a,_,rfl⟩ := mem_nextS.mp h
    simp [ih hl]

theorem snoc_eq {l m : List X} {a b : X} :
    l ++ [a] = m ++ [b] ↔ l = m ∧ a = b := by
  constructor
  · intro t
    have := congrArg List.reverse t
    simpa [and_comm] using this
  · rintro ⟨rfl,rfl⟩; rfl

@[simp] theorem mem_nextS_snoc {s : Finset (List X)} {t : Finset X} {l : List X} {a : X} :
    l ++ [a] ∈ nextS s t ↔ l ∈ s ∧ a ∈ t := by
  simp [mem_nextS,snoc_eq]

theorem pref_vec {s : ℕ → Finset X} {a : ℕ → X} {n : ℕ} :
    pref a n ∈ vec s n ↔ ∀ i < n, a i ∈ s i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pref_succ,vec_succ,mem_nextS_snoc,ih,Nat.forall_lt_succ_right]

theorem Fits.pref {s : Alphabet} (h : Fits s x) (n : ℕ) : Yates.pref x n ∈ vec s n :=
  pref_vec.mpr fun i _ => h i

theorem vec_pad {s : Alphabet} {n : ℕ} {w : Word} (h : w ∈ vec s n) :
    ∀ i < n, pad w i ∈ s i :=
  pref_vec.mp (by rw [← vec_len h,pref_pad,vec_len h]; exact h)

theorem vec_take {s : Alphabet} {m n : ℕ} {w : Word} (h : w ∈ vec s n) (h' : m ≤ n) :
    w.take m ∈ vec s m := by
  rw [← pref_pad_of_le (h'.trans_eq (vec_len h).symm)]
  exact pref_vec.mpr fun i hi => vec_pad h _ (hi.trans_le h')

@[simp] theorem card_nextS (s : Finset (List X)) (t : Finset X) :
    (nextS s t).card = s.card * t.card := by
  have r : nextS s t = (s.product t).image (fun z => z.1 ++ [z.2]) := by
    ext l
    simp [mem_nextS]
    exact ⟨fun ⟨a,h,b,k,t⟩ => ⟨a,b,⟨h,k⟩,t⟩,fun ⟨a,b,⟨h,k⟩,t⟩ => ⟨a,h,b,k,t⟩⟩
  rw [r,Finset.card_image_iff.mpr]
  · exact Finset.card_product _ _
  rintro ⟨l,a⟩ _ ⟨m,b⟩ _ h
  obtain ⟨rfl,rfl⟩ := snoc_eq.mp h
  rfl

theorem card_vec_const (s : Finset X) (n : ℕ) :
    (vec (fun _ => s) n).card = s.card ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [vec_succ,card_nextS,ih,pow_succ]

theorem pad_pref {x : RealN} {i n : ℕ} (h : i < n) : pad (pref x n) i = x i :=
  getD_pref x h _

/-- A compact domain and a finite test form the data used in searches.
The test need only be decidable. Persistence is obtained by checking all prefixes. -/
def EC (P : Set RealN) :=
  ∃ ok : Word → Prop, C ok ∧ ∀ x, x ∈ P ↔ ∀ n, ok (pref x n)

variable {P Q : Set RealN} {s : Alphabet}

theorem EC.congr (h : EC P) (e : ∀ x, x ∈ P ↔ x ∈ Q) : EC Q := Set.ext e ▸ h

theorem EC.inter (h : EC P) (k : EC Q) : EC (P ∩ Q) := by
  obtain ⟨p,hp,a⟩ := h
  obtain ⟨q,hq,b⟩ := k
  exact ⟨_,hp.and hq,by simp [a,b,forall_and]⟩

theorem EC.of_test {u : ℕ → ℕ} {p : ℕ × Word → Prop}
    (hu : C u) (hp : C p) (e : ∀ x, x ∈ P ↔ ∀ i, p (i,pref x (u i))) : EC P := by
  refine ⟨fun w => AllLT w.length (fun i => IfP (u i ≤ w.length) (p (i,w.take (u i)))),
    by fun_prop, fun x => ?_⟩
  rw [e]
  simp only [AllLT,IfP,len_pref]
  constructor
  · intro h n i _ hi; rw [take_pref x hi]; exact h i
  · intro h i
    have r := h (i+u i+1) i (by omega) (by omega)
    rwa [take_pref x (by omega : u i ≤ i+u i+1)] at r

theorem EC.fitsC (hs : C s) : EC {x | Fits s x} := by
  refine EC.of_test (u:=fun i => i+1) (p:=fun q => pad q.2 q.1 ∈ s q.1)
    (by fun_prop) (by fun_prop) ?_
  simp [Fits,pad_pref]

theorem EC.cyl (w : Word) : EC {x | pref x w.length = w} := by
  refine EC.of_test (u:=fun _ => w.length) (p:=fun q => q.2 = w)
    (by fun_prop) (by fun_prop) ?_
  simp

theorem EC.tableEq (p q : Table) : EC {x | p.eval x = q.eval x} := by
  refine EC.of_test (u:=fun n => max (p.bound n) (q.bound n))
    (p:=fun z => p.segment z.2 z.1 = q.segment z.2 z.1) (by fun_prop) (by fun_prop) ?_
  intro x
  simp only [Set.mem_setOf_eq, Table.segment_pref _ _ (le_max_left _ _),
    Table.segment_pref _ _ (le_max_right _ _)]
  exact ⟨fun e n => congrArg (fun y => pref y n) e, pref_unique⟩

theorem EC.limit (h : EC P) (t : Tend f x) (hf : ∀ᶠ j in U, f j ∈ P) : x ∈ P := by
  obtain ⟨p,_,r⟩ := h
  apply (r _).mpr
  intro n
  obtain ⟨j,e,v⟩ := (hf.and (t n)).exists
  rw [← v]
  exact (r _).mp e n

theorem EC.nested {P : ℕ → Set RealN} (ec : ∀ j, EC (P j)) (h : Antitone P)
    (ne : ∀ j, (P j).Nonempty) (b : ∀ x ∈ P 0, Fits s x) :
    ∃ x, ∀ j, x ∈ P j := by
  choose f hf using ne
  obtain ⟨x,hx⟩ := extract_fits (s:=s) (f:=f)
    (Eventually.of_forall fun j => b _ (h (Nat.zero_le j) (hf j)))
  exact ⟨x,fun i => (ec i).limit hx ((late i).mono fun j hj => h hj (hf j))⟩

/-- Trees used for finite searches can have dead nodes at every depth. -/
structure Approx (P : Set RealN) where
  level : ℕ → Finset Word
  c : C level
  len : ∀ ⦃n w⦄, w ∈ level n → w.length = n
  path : ∀ ⦃x⦄, x ∈ P → ∀ n, pref x n ∈ level n
  complete : ∀ {x}, (∀ n, pref x n ∈ level n) → x ∈ P
  take : ∀ ⦃m n w⦄, w ∈ level n → m ≤ n → List.take m w ∈ level m

attribute [fun_prop] Approx.c

theorem EC.approx (h : EC P) (hs : C s) (hr : ∀ x ∈ P, Fits s x) :
    Nonempty (Approx P) := by
  obtain ⟨p,hp,a⟩ := h
  refine ⟨⟨fun n => (vec s n).filter (fun w => AllLT (n+1) (fun k => p (w.take k))),
    by fun_prop, ?_,?_,?_,?_⟩⟩
  · exact fun _ _ r => vec_len (Finset.mem_filter.mp r).1
  · intro x hx n
    refine Finset.mem_filter.mpr ⟨(hr _ hx).pref n,fun i hi => ?_⟩
    dsimp only
    rw [take_pref x (Nat.le_of_lt_succ hi)]
    exact (a x).mp hx i
  · intro x t
    apply (a _).mpr
    intro n
    have v := (Finset.mem_filter.mp (t n)).2 n (by omega)
    simpa only [take_pref x le_rfl] using v
  · intro m n w hw hmn
    obtain ⟨t,u⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨vec_take t hmn,fun i hi => ?_⟩
    dsimp only
    rw [List.take_take,min_eq_left (by omega : i ≤ m)]
    exact u i (by omega)

theorem Approx.compact (A : Approx P) {w : ℕ → Word}
    (hw : ∀ j, w j ∈ A.level j) : ∃ x ∈ P, Tend (fun j => pad (w j)) x := by
  have ht (n : ℕ) : ∀ᶠ j in U, pref (pad (w j)) n ∈ A.level n := by
    filter_upwards [late n] with j hj
    rw [pref_pad_of_le (by rwa [A.len (hw j)])]
    exact A.take (hw j) hj
  have e : ∀ i, ∃ s : Finset ℕ, ∀ᶠ j in U, pad (w j) i ∈ s := by
    intro i
    refine ⟨(A.level (i+1)).image (fun u => pad u i),?_⟩
    filter_upwards [ht (i+1)] with j hj
    exact Finset.mem_image.mpr ⟨_,hj,pad_pref (by omega)⟩
  obtain ⟨x,t⟩ := extract (f:=fun j => pad (w j)) e
  refine ⟨x,A.complete ?_,t⟩
  intro n
  obtain ⟨j,a,b⟩ := ((t n).and (ht n)).exists
  exact a ▸ b

theorem Approx.compact' (A : Approx P) {w : ℕ → Word} {m : ℕ → ℕ}
    (hw : ∀ j, w j ∈ A.level (m j)) (hm : ∀ j, j ≤ m j) :
    ∃ x ∈ P, Tend (fun j => pad (w j)) x := by
  obtain ⟨x,hx,t⟩ := A.compact (w:=fun j => (w j).take j) (fun j => A.take (hw j) (hm j))
  refine ⟨x,hx,fun n => ?_⟩
  filter_upwards [t n,late n] with j hj r
  have a : j ≤ (w j).length := by rw [A.len (hw j)]; exact hm _
  rw [pref_pad_of_le (by rw [List.length_take,min_eq_left a]; exact r),
    List.take_take,min_eq_left r] at hj
  rw [pref_pad_of_le (le_trans r a)]
  exact hj

theorem Approx.empty (A : Approx P) (h : ¬P.Nonempty) : ∃ j, A.level j = ∅ := by
  by_contra! e
  choose w hw using fun j => Finset.nonempty_iff_ne_empty.mpr (e j)
  obtain ⟨x,hx,_⟩ := A.compact hw
  exact h ⟨x,hx⟩
theorem unique_of_finite {B : ℕ → Finset Word} (hB : R x B)
    (hy : ∀ m, pref y m ∈ B m)
    (lim : ∀ w : ℕ → Word, (∀ m, w m ∈ B m) → Tend (fun j => pad (w j)) y) :
    y ≼ₜ x := by
  let p (q : ℕ × ℕ × Finset Word) :=
    q.1 < q.2.1 ∧ All q.2.2 (fun w => pad w q.1 = pad (pick q.2.2) q.1)
  have hp : C p := by unfold p; fun_prop
  have r : C (fun q : ℕ × ℕ × Finset Word => pad (pick q.2.2) q.1) := by fun_prop
  have t : C (fun q : ℕ × ℕ => q.2) := by fun_prop
  have v : C (fun q : ℕ × ℕ => q.1) := by fun_prop
  have g := R.pair (x:=x) v.rel (t.rel.pair (hB.comp t.rel))
  apply R.toTR
  refine R.search (p:=fun i m => p (i,m,B m)) (f:=fun i m => pad (pick (B m)) i) ?_ ?_ ?_ ?_
  · exact hp.compR g
  · exact r.compR g
  · intro i
    have e : ∃ m, i < m ∧ ∀ w ∈ B m, pad w i = y i := by
      by_contra! h
      have a (m) : ∃ w ∈ B m, i < m → pad w i ≠ y i := by
        by_cases hm : i < m
        · obtain ⟨w,hw,t'⟩ := h m hm
          exact ⟨w,hw,fun _ => t'⟩
        · exact ⟨_,hy m,fun c => (hm c).elim⟩
      choose w hw ht using a
      obtain ⟨j,c,d⟩ := ((later i).and ((lim w hw).at i)).exists
      exact ht _ c d
    obtain ⟨m,hm,e⟩ := e
    exact ⟨m,hm,fun w hw => (e _ hw).trans (e _ (pick_mem ⟨_,hy m⟩)).symm⟩
  · intro i m h
    exact (h.2 _ (hy m)).symm.trans (pad_pref h.1)

theorem EC.constOutput (p : Table) {w : ℕ → ℕ} (hw : C w) :
    EC {x | p.eval x = w} := by
  refine EC.of_test (u:=p.bound) (p:=fun z => p.segment z.2 z.1 = pref w z.1)
    (by fun_prop) (by fun_prop) ?_
  intro x
  simp only [Set.mem_setOf_eq, Table.segment_pref _ _ le_rfl]
  exact ⟨fun e n => congrArg (fun y => pref y n) e, pref_unique⟩

def Approx.slice (A : Approx P) (p : Table) (w : RealN) (n : ℕ) :=
  (A.level (max n (p.bound n))).filter (fun v => p.segment v n = pref w n)

theorem Approx.sliceR (A : Approx P) (p : Table) (w : RealN) : R w (A.slice p w) := by
  have c : C (fun z : ℕ × Word => (A.level (max z.1 (p.bound z.1))).filter
      (fun v => p.segment v z.1 = z.2)) := by fun_prop
  exact c.compR ((C.id (X:=ℕ)).rel.pair (R.oracle w).prefR)

theorem Approx.slice_mem (A : Approx P) (p : Table) (hx : x ∈ P) (n : ℕ) :
    pref x (max n (p.bound n)) ∈ A.slice p (p.eval x) n :=
  Finset.mem_filter.mpr ⟨A.path hx _, p.segment_pref _ (le_max_right _ _)⟩

theorem Approx.slice_lim (A : Approx P) (p : Table) {w : RealN} {l : ℕ → Word}
    (hl : ∀ n, l n ∈ A.slice p w n) :
    ∃ x ∈ P, p.eval x = w ∧ Tend (fun n => pad (l n)) x := by
  have h n := Finset.mem_filter.mp (hl n)
  obtain ⟨x,hx,t⟩ := A.compact' (w:=l) (m:=fun n => max n (p.bound n))
    (fun n => (h n).1) (fun _ => le_max_left _ _)
  refine ⟨x,hx,?_,t⟩
  apply pref_unique
  intro k
  obtain ⟨n,hn,a⟩ := ((late k).and ((t.table p) k)).exists
  have e : pref (p.eval (pad (l n))) n = pref w n := by
    rw [← (h n).2, ← p.segment_pref _ (show p.bound n ≤ (l n).length by
      rw [A.len (h n).1]; exact le_max_right _ _),pref_pad]
  exact a.symm.trans (pref_mono e hn)

theorem Approx.inverse (A : Approx P) (p : Table) (hx : x ∈ P)
    (h : ∀ y ∈ P, p.eval y = p.eval x → y = x) : x ≼ₜ p.eval x := by
  have c : C (fun q : ℕ × Finset Word => q.2.image (fun v => v.take q.1)) := by fun_prop
  have r := c.compR ((C.id (X:=ℕ)).rel.pair (A.sliceR p (p.eval x)))
  apply unique_of_finite r
  · intro m
    exact Finset.mem_image.mpr ⟨_, A.slice_mem p hx m,take_pref x (le_max_left _ _)⟩
  · intro l hl
    choose v hv ht using fun n => Finset.mem_image.mp (hl n)
    obtain ⟨y,hy,e,t⟩ := A.slice_lim p hv
    obtain rfl := h y hy e
    intro n
    filter_upwards [late n,t n] with j hj tj
    have a : j ≤ (v j).length := by
      rw [A.len (Finset.mem_filter.mp (hv j)).1]; exact le_max_left _ _
    have b : (v j).take j = l j := ht j
    rw [← b,pref_pad_of_le (by rw [List.length_take,min_eq_left a]; exact hj),
        List.take_take,min_eq_left hj]
    rwa [pref_pad_of_le (hj.trans a)] at tj
end Yates

end

end

/-! ## File Yates/Sparse.lean -/

section

/-!
# Sparse incidence systems

Finite incidence lemma by a deterministic greedy construction.
Each row is a labelled matching from addresses to labels. A chosen edge
must avoid creating cycles of lengths two and three in the hypergraph.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R dProd dList dFinset

abbrev Link := Finset (Word × ℕ)
abbrev Edge := Word × Link
abbrev Pool := Finset Edge

def vals (g : Link) : Finset ℕ := g.image Prod.snd
def source (g : Link) : Finset Word := g.image Prod.fst

/-- A tuple enumerated by the elements of A. -/
def Tuple (A : Finset Word) (Q : Finset ℕ) (g : Link) : Prop :=
  source g = A ∧ vals g ⊆ Q ∧ g.card = A.card ∧ (vals g).card = A.card

def Linear (E : Pool) : Prop :=
  All E (fun a => All E (fun b => IfP (a ≠ b)
    (((vals a.2) ∩ (vals b.2)).card ≤ 1)))

def Acyclic3 (E : Pool) : Prop :=
  All E (fun a => All E (fun b => All E (fun c =>
    IfP (a ≠ b ∧ b ≠ c ∧ c ≠ a)
    (All (vals a.2 ∩ vals b.2) (fun x =>
      All (vals b.2 ∩ vals c.2) (fun y =>
        All (vals c.2 ∩ vals a.2) (fun z => x = y ∨ y = z ∨ z = x)))))))

def Dense (A : Finset Word) (Q : Finset ℕ) (l : ℕ) (g : Link) :=
  All A (fun a => l ≤ (Q.filter (fun j => (a,j) ∈ g)).card)

def Rich (H A : Finset Word) (Q : Finset ℕ) (l : ℕ) (E : Pool) :=
  All E (fun e => e.1 ∈ H ∧ Tuple A Q e.2) ∧ Linear E ∧ Acyclic3 E ∧
    All H (fun h => All ((A.product Q).powerset) (fun g =>
      IfP (Dense A Q l g) (Ex E (fun e => e.1 = h ∧ e.2 ⊆ g))))

namespace Inc

variable {A H : Finset Word} {Q : Finset ℕ} {E : Pool} {a b c : Edge} {x y z l d D : ℕ}

def incident (E : Pool) (x : ℕ) : Pool := E.filter fun e => x ∈ vals e.2
def near (E : Pool) (x : ℕ) := (incident E x).biUnion fun e => vals e.2
def ball (E : Pool) (x : ℕ) := insert x ((near E x).biUnion (near E))
def Safe (E : Pool) (t : Finset ℕ) := ∀ x ∈ t, ∀ y ∈ t, x ≠ y → y ∉ ball E x

theorem near_of (ha : a ∈ E) (hx : x ∈ vals a.2) (hy : y ∈ vals a.2) : y ∈ near E x :=
  Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha,hx⟩,hy⟩

theorem ball_of (xy : y ∈ near E x) (yz : z ∈ near E y) : z ∈ ball E x :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,xy,yz⟩)

theorem near_symm (h : y ∈ near E x) : x ∈ near E y := by
  obtain ⟨e,he,t⟩ := Finset.mem_biUnion.mp h
  exact near_of (Finset.mem_filter.mp he).1 t (Finset.mem_filter.mp he).2

theorem ball_symm (h : y ∈ ball E x) : x ∈ ball E y := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Finset.mem_insert_self _ _
  · obtain ⟨b,r,s⟩ := Finset.mem_biUnion.mp h
    exact ball_of (near_symm s) (near_symm r)

theorem Safe.insert {t : Finset ℕ} (h : Safe E t) (hx : x ∉ t.biUnion (ball E)) :
    Safe E (Insert.insert x t) := by
  intro a ha b hb e u
  simp only [Finset.mem_insert] at ha hb
  rcases ha with rfl|ha <;>
    rcases hb with rfl|hb
  · exact e rfl
  · exact hx (Finset.mem_biUnion.mpr ⟨_,hb,ball_symm u⟩)
  · exact hx (Finset.mem_biUnion.mpr ⟨_,ha,u⟩)
  · exact h a ha b hb e u

theorem pair_le (h : Safe E (vals a.2)) (hb : b ∈ E) :
    (vals a.2 ∩ vals b.2).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
  by_contra t
  exact h x hx y hy t (ball_of (near_of hb hx' hy') (near_of hb hy' hy'))

theorem linear_add (g : Linear E) (h : Safe E (vals a.2)) : Linear (insert a E) := by
  intro b hb c hc bc
  simp only [Finset.mem_insert] at hb hc
  rcases hb with rfl|hb <;>
    rcases hc with rfl|hc
  · exact (bc rfl).elim
  · exact pair_le h hc
  · rw [Finset.inter_comm]; exact pair_le h hb
  · exact g _ hb _ hc bc

theorem triangle (h : Safe E (vals a.2)) (hb : b ∈ E) (hc : c ∈ E)
    (hx : x ∈ vals a.2 ∩ vals b.2) (hy : y ∈ vals b.2 ∩ vals c.2)
    (hz : z ∈ vals c.2 ∩ vals a.2) : x = z := by
  obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
  obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
  by_contra t
  exact h x hx z hz' t (ball_of (near_of hb hx' hy) (near_of hc hy' hz))

theorem acyc_add (g : Acyclic3 E) (h : Safe E (vals a.2)) : Acyclic3 (insert a E) := by
  intro b hb c hc e he r x hx y hy z hz
  simp only [Finset.mem_insert] at hb hc he
  obtain ⟨bc,ce,eb⟩ := r
  rcases hb with rfl|hb <;>
    rcases hc with rfl|hc <;>
    rcases he with rfl|he
  all_goals try contradiction
  · exact .inr (.inr (triangle h hc he hx hy hz).symm)
  · exact .inl (triangle h he hb hy hz hx).symm
  · exact .inr (.inl (triangle h hb hc hz hx hy).symm)
  · exact g _ hb _ hc _ he ⟨bc,ce,eb⟩ _ hx _ hy _ hz

structure Good (H A : Finset Word) (Q : Finset ℕ) (D : ℕ) (E : Pool) : Prop where
  proper : ∀ e ∈ E, e.1 ∈ H ∧ Tuple A Q e.2
  linear : Linear E
  acyc : Acyclic3 E
  maxDeg : ∀ x, (incident E x).card ≤ D

def hot (Q : Finset ℕ) (D : ℕ) (E : Pool) :=
  Q.filter fun x => D ≤ (incident E x).card

theorem Good.add (g : Good H A Q D E) (ha : a.1 ∈ H) (t : Tuple A Q a.2)
    (h : Safe E (vals a.2)) (l : ∀ x ∈ vals a.2, x ∉ hot Q D E) :
    Good H A Q D (insert a E) := by
  refine ⟨?_,linear_add g.linear h,acyc_add g.acyc h,?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact ⟨ha,t⟩
    · exact g.proper _ he
  · intro x
    unfold incident
    rw [Finset.filter_insert]
    split
    · next hx =>
      exact (Finset.card_insert_le _ _).trans
        (lt_of_not_ge fun hn => l x hx (Finset.mem_filter.mpr ⟨t.2.1 hx,hn⟩))
    · exact g.maxDeg x

theorem Good.val_card (g : Good H A Q D E) (ha : a ∈ E) :
    (vals a.2).card = A.card := (g.proper _ ha).2.2.2.2

theorem Good.near_le (g : Good H A Q D E) (x : ℕ) :
    (near E x).card ≤ D * A.card :=
  (Finset.card_biUnion_le_card_mul (incident E x) (fun e => vals e.2) A.card
    (fun _ h => le_of_eq (g.val_card (Finset.mem_filter.mp h).1))).trans
      (Nat.mul_le_mul_right _ (g.maxDeg x))

theorem Good.ball_le (g : Good H A Q D E) (x : ℕ) :
    (ball E x).card ≤ D * A.card * (D * A.card) + 1 := by
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right ((Finset.card_biUnion_le_card_mul _ _ _
    (fun y _ => g.near_le y)).trans (Nat.mul_le_mul_right _ (g.near_le x))) _

theorem Good.hot_le (g : Good H A Q D E) :
    (hot Q D E).card * D ≤ E.card * A.card := by
  apply Finset.card_mul_le_card_mul (fun x e => x ∈ vals e.2)
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro e he
    rw [← g.val_card he]
    exact Finset.card_le_card fun j hj => ((Finset.mem_bipartiteBelow _).mp hj).2

theorem double {α β : Type} (s : Finset α) (t : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] (ht : t.Nonempty)
    (m : ℕ) (h : ∀ a ∈ s, m ≤ (t.filter (r a)).card) :
    ∃ b ∈ t, s.card*m ≤ t.card*(s.filter fun a => r a b).card := by
  obtain ⟨b,hb,e⟩ := t.exists_max_image (fun b => (s.filter fun a => r a b).card) ht
  exact ⟨b,hb,Finset.card_mul_le_card_mul r h e⟩
variable {M R : ℕ}

theorem next_label (hM : 0 < M) (hq : Q.card = 4 * R * M) (hR : R > 0)
    {T : Pool} (hT : T.Nonempty) {i : Word}
    (h : ∀ a ∈ T, 4*M ≤ (Q.filter (fun y => (i,y) ∈ a.2)).card)
    {F : Finset ℕ} (hf : F.card ≤ 2*M) :
    ∃ y ∈ Q, y ∉ F ∧ ∃ U : Pool, U ⊆ T ∧ (∀ a ∈ U, (i,y) ∈ a.2) ∧
      T.card ≤ 2*R*U.card := by
  have hq' : Q.Nonempty := Finset.card_pos.mp (hq.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hR) hM)
  let r (a : Edge) (y : ℕ) := (i,y) ∈ a.2 ∧ y ∉ F
  have h' (a) (ha : a ∈ T) : 2*M ≤ (Q.filter (r a)).card := by
    let t := Q.filter (fun y => (i,y) ∈ a.2)
    have b : t ⊆ Q.filter (r a) ∪ F := by
      intro y hy
      obtain ⟨g,k⟩ := Finset.mem_filter.mp hy
      by_cases he : y ∈ F
      · exact Finset.mem_union.mpr (Or.inr he)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨g,k,he⟩))
    have v := (Finset.card_le_card b).trans (Finset.card_union_le _ _)
    have t' : 4*M ≤ t.card := h _ ha
    omega
  obtain ⟨y,hy,a⟩ := double T Q r hq' (2*M) h'
  let U := T.filter fun e => r e y
  have b : T.card ≤ 2*R*U.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*M by omega)
    rw [hq] at a
    exact a.trans_eq (by dsimp [U]; ring)
  have c : U.Nonempty := by
    by_contra! h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0] at b
    simp at b
    exact hT.ne_empty b
  obtain ⟨e,he⟩ := c
  exact ⟨y,hy,(Finset.mem_filter.mp he).2.2,U, Finset.filter_subset _ _,
    fun _ h => (Finset.mem_filter.mp h).2.1,b⟩

theorem tuple_insert {g : Link} (t : Tuple A Q g) {i : Word} (hi : i ∉ A)
    (h : y ∈ Q) (hy : y ∉ vals g) :
    Tuple (insert i A) Q (insert (i,y) g) := by
  obtain ⟨s,v,c,e⟩ := t
  have z : (i,y) ∉ g := fun he => hy (Finset.mem_image_of_mem Prod.snd he)
  have a : source (insert (i,y) g) = insert i (source g) := by simp [source]
  have b : vals (insert (i,y) g) = insert y (vals g) := by simp [vals]
  unfold Tuple
  rw [a,b,s,Finset.card_insert_of_notMem z,Finset.card_insert_of_notMem hy,
    Finset.card_insert_of_notMem hi,c,e]
  exact ⟨rfl,Finset.insert_subset h v,rfl,rfl⟩

theorem select_tuple (g : Good H A Q D E) (hM : A.card*(D*A.card*(D*A.card)+1) < M)
    (hq : Q.card = 4*R*M) (hR : 0 < R) (hotle : (hot Q D E).card ≤ M)
    {T : Pool} (hT : T.Nonempty) (dense : ∀ a ∈ T, Dense A Q (4*M) a.2)
    (B : Finset Word) (hB : B ⊆ A) :
    ∃ v : Link, Tuple B Q v ∧ Safe E (vals v) ∧ (∀ y ∈ vals v, y ∉ hot Q D E) ∧
      ∃ U : Pool, U ⊆ T ∧ (∀ a ∈ U, v ⊆ a.2) ∧ T.card ≤ (2*R)^B.card * U.card := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨∅,by simp [Tuple,source,vals],by simp [Safe,vals],by simp [vals],
      T,Finset.Subset.refl _, by simp,by simp⟩
  | @insert i B hi ih =>
    have ha : B ⊆ A := Finset.Subset.trans (Finset.subset_insert _ _) hB
    obtain ⟨v,t,s,k,U,u,r,b⟩ := ih ha
    have ne : U.Nonempty := by
      by_contra! a
      rw [Finset.not_nonempty_iff_eq_empty.mp a] at b
      simp at b
      exact hT.ne_empty b
    have bc : ((vals v).biUnion (ball E)).card ≤ M := by
      apply (Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => g.ball_le x)).trans
      rw [t.2.2.2]
      exact (Nat.mul_le_mul_right _ (Finset.card_le_card ha)).trans hM.le
    have fc : (hot Q D E ∪ (vals v).biUnion (ball E)).card ≤ 2*M :=
      (Finset.card_union_le _ _).trans (by omega)
    obtain ⟨y,hy,f,U',u',r',b'⟩ := next_label (by omega : 0 < M) hq hR ne
      (i:=i) (fun a he => dense _ (u he) i (hB (Finset.mem_insert_self _ _))) fc
    simp only [Finset.mem_union,not_or] at f
    have yn : y ∉ vals v :=
      fun he => f.2 (Finset.mem_biUnion.mpr ⟨y,he,Finset.mem_insert_self _ _⟩)
    have val : vals (insert (i,y) v) = insert y (vals v) := by simp [vals]
    refine ⟨insert (i,y) v, tuple_insert t hi hy yn, ?_,?_,U',u'.trans u, ?_, ?_⟩
    · rw [val]; exact s.insert f.2
    · rw [val]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact f.1
      · exact k x hx
    · intro a he; exact Finset.insert_subset (r' _ he) (r _ (u' he))
    · rw [Finset.card_insert_of_notMem hi,pow_succ,mul_assoc]
      exact b.trans (Nat.mul_le_mul_left _ b')

def requests (H A : Finset Word) (Q : Finset ℕ) (l : ℕ) : Pool :=
  (H.product ((A.product Q).powerset)).filter (fun e => Dense A Q l e.2)

def hits (a b : Edge) := a.1 = b.1 ∧ a.2 ⊆ b.2

def remain (S E : Pool) : Pool := S.filter (fun b => ¬ ∃ a ∈ E, hits a b)

theorem remain_insert {T S : Pool} (u : T ⊆ remain S E) (h : ∀ b ∈ T, hits a b) :
    (remain S (insert a E)).card + T.card ≤ (remain S E).card := by
  have d : Disjoint (remain S (insert a E)) T := by
    rw [Finset.disjoint_left]
    intro b hb ht
    exact (Finset.mem_filter.mp hb).2 ⟨_,Finset.mem_insert_self _ _,h _ ht⟩
  rw [← Finset.card_union_of_disjoint d]
  apply Finset.card_le_card
  intro b hb
  rcases Finset.mem_union.mp hb with hb|hb
  · obtain ⟨s,hn⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨s,?_⟩
    rintro ⟨v,t,r⟩
    exact hn ⟨_,Finset.mem_insert_of_mem t,r⟩
  · exact u hb

theorem select_edge (g : Good H A Q D E) (hM : A.card*(D*A.card*(D*A.card)+1) < M)
    (hq : Q.card = 4*R*M) (hR : 0 < R) (hotle : (hot Q D E).card ≤ M)
    {T : Pool} (hT : T.Nonempty) (s : T ⊆ requests H A Q (4*M)) :
    ∃ a : Edge, Good H A Q D (insert a E) ∧
      ∃ U : Pool, U ⊆ T ∧ (∀ b ∈ U, hits a b) ∧
        T.card ≤ (H.card+1)*(2*R)^A.card * U.card := by
  have tag (b) (hb : b ∈ T) : b.1 ∈ H :=
    (Finset.mem_product.mp (Finset.mem_filter.mp (s hb)).1).1
  have ne : H.Nonempty := ⟨_,tag _ hT.choose_spec⟩
  obtain ⟨h,hh,t⟩ := double T H (fun b u => b.1 = u) ne 1
    (fun b hb => Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨tag b hb,rfl⟩⟩)
  let V := T.filter (fun b => b.1 = h)
  have e : T.card ≤ H.card * V.card := by simpa [V] using t
  have ve : V.Nonempty := by
    by_contra! a
    rw [Finset.not_nonempty_iff_eq_empty.mp a] at e
    simp at e
    exact hT.ne_empty e
  obtain ⟨v,pt,sv,kl,U,us,u,bd⟩ := select_tuple g hM hq hR hotle ve
    (fun b hb => (Finset.mem_filter.mp (s (Finset.mem_filter.mp hb).1)).2)
    A (Finset.Subset.refl _)
  refine ⟨(h,v),g.add hh pt sv kl,U,us.trans (Finset.filter_subset _ _),?_,?_⟩
  · intro b hb; exact ⟨(Finset.mem_filter.mp (us hb)).2.symm,u _ hb⟩
  · rw [mul_assoc]
    exact e.trans (Nat.mul_le_mul (Nat.le_succ _) bd)

structure Plan (H A : Finset Word) (Q : Finset ℕ) (R M D cost dur : ℕ) : Prop where
  pos : 0 < R
  width : Q.card = 4*R*M
  room : A.card*(D*A.card*(D*A.card)+1) < M
  price : cost = (H.card+1)*(2*R)^A.card
  cap : cost*dur*A.card ≤ M*D
  dpos : 0 < D

variable {P n : ℕ}

theorem grow (h : Plan H A Q R M D P n) {S : Pool} (hs : S = requests H A Q (4*M))
    (g : Good H A Q D E) (size : E.card ≤ P*n) :
    ∃ E', Good H A Q D E' ∧ E'.card ≤ E.card+1 ∧
      (P+1)*(remain S E').card ≤ P*(remain S E).card := by
  have hotle : (hot Q D E).card ≤ M :=
    Nat.le_of_mul_le_mul_right
      (g.hot_le.trans ((Nat.mul_le_mul_right _ size).trans h.cap)) h.dpos
  by_cases a : (remain S E).Nonempty
  · have r : remain S E ⊆ requests H A Q (4*M) := hs ▸ Finset.filter_subset _ _
    obtain ⟨b,gb,T,ht,k,t⟩ := select_edge g h.room h.width h.pos hotle a r
    rw [← h.price] at t
    have e := remain_insert ht k
    have l := Nat.mul_le_mul_left P e
    rw [mul_add] at l
    refine ⟨_,gb,Finset.card_insert_le _ _,?_⟩
    rw [add_mul,one_mul]
    omega
  · exact ⟨_,g,Nat.le_succ _,by simp [Finset.not_nonempty_iff_eq_empty.mp a]⟩

theorem Plan.pp (h : Plan H A Q R M D P n) : 0 < P := by
  rw [h.price]
  exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.mul_pos (by decide) h.pos) _)

theorem batch (h : Plan H A Q R M D P n) {S : Pool} (hs : S = requests H A Q (4*M))
    (g : Good H A Q D E) (j : ℕ) (size : E.card+j ≤ P*n) :
    ∃ E', Good H A Q D E' ∧ E'.card ≤ E.card+j ∧
      (P+j)*(remain S E').card ≤ P*(remain S E).card := by
  induction j with
  | zero => exact ⟨_,g,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨E',g',sz,t⟩ := ih (by omega)
    obtain ⟨E'',g'',sz',t'⟩ := grow h hs g' (by omega)
    refine ⟨_,g'',by omega,?_⟩
    have l : (remain S E'').card ≤ (remain S E').card := by
      exact Nat.le_of_mul_le_mul_left
        ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans t') h.pp
    apply le_trans _ t
    have r := Nat.mul_le_mul_left j l
    rw [add_mul,one_mul] at t'
    rw [add_mul,add_mul,add_mul,one_mul]
    omega

theorem batches (h : Plan H A Q R M D P n) {S : Pool} (hs : S = requests H A Q (4*M))
    {k : ℕ} (hk : k ≤ n) : ∃ E, Good H A Q D E ∧ E.card ≤ P*k ∧
      2^k * (remain S E).card ≤ S.card := by
  induction k with
  | zero =>
    have g : Good H A Q D ∅ := by
      constructor <;> simp [Linear,Acyclic3,All,incident]
    exact ⟨_,g,by simp,by simp [remain]⟩
  | succ k ih =>
    obtain ⟨E,g,t,r⟩ := ih (by omega)
    have e : E.card + P ≤ P*n := by
      apply le_trans _ (Nat.mul_le_mul_left _ hk)
      rw [Nat.mul_succ]
      omega
    obtain ⟨E',g',a,b⟩ := batch h hs g P e
    have s : 2*(remain S E').card ≤ (remain S E).card := by
      apply Nat.le_of_mul_le_mul_left _ h.pp
      rw [← mul_assoc, mul_two]; exact b
    refine ⟨_,g',by rw [Nat.mul_succ]; omega,?_⟩
    rw [pow_succ,mul_assoc]; exact (Nat.mul_le_mul_left _ s).trans r

theorem runPlan (h : Plan H A Q R M D P n)
    (dur : n = (A.card + H.card + 1) * Q.card) : ∃ E, Rich H A Q (4*M) E := by
  let S := requests H A Q (4*M)
  have cm : 0 < M := Nat.zero_lt_of_lt h.room
  have cq : 0 < Q.card := by rw [h.width]; exact Nat.mul_pos (Nat.mul_pos (by decide) h.pos) cm
  have b : S.card < 2^n := by
    have a : S.card ≤ H.card * 2^(A.card*Q.card) := by
      apply le_trans (Finset.card_filter_le _ _)
      rw [show ∀ (t : Finset Word) (z : Finset Link), (t.product z).card = t.card*z.card
          from Finset.card_product,Finset.card_powerset]
      exact le_of_eq (by rw [show (A.product Q).card = _ from Finset.card_product _ _])
    apply lt_of_le_of_lt a
    calc
      _ < 2^H.card * 2^(A.card*Q.card) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (pow_pos (by decide) _)
      _ ≤ 2^n := by
        rw [← pow_add,dur,add_mul,add_mul,one_mul]
        have e := Nat.mul_le_mul_left H.card cq
        exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨E,g,_,k⟩ := batches h (S:=S) rfl le_rfl
  have z : remain S E = ∅ := by
    by_contra he
    have t : 0 < (remain S E).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have u := Nat.mul_le_mul_left (2^n) t
    omega
  refine ⟨E,g.proper,g.linear,g.acyc,?_⟩
  intro h' hh l hl hd
  by_contra e
  have q : (h',l) ∈ remain S E :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hh,hl⟩,hd⟩,e⟩
  simp [z] at q

end Inc

theorem rich_exists (H A : Finset Word) (R : ℕ) (hR : 0 < R) :
    ∃ l E, 0 < l ∧ Rich H A (Finset.range (R*l)) l E := by
  let P := (H.card+1)*(2*R)^A.card
  let D := P * (A.card+H.card+1) * 4 * R * A.card + 1
  let M := A.card*(D*A.card*(D*A.card)+1)+1
  let Q := Finset.range (R*(4*M))
  let n := (A.card+H.card+1) * Q.card
  have p : Inc.Plan H A Q R M D P n := by
    refine ⟨hR,by dsimp [Q]; rw [Finset.card_range]; ring,Nat.lt_succ_self _,rfl,?_,Nat.succ_pos _⟩
    dsimp [n,Q,D]; rw [Finset.card_range]
    rw [mul_add M _ 1,mul_one]
    apply le_add_right
    exact le_of_eq (by ring)
  obtain ⟨E,hE⟩ := Inc.runPlan p rfl
  exact ⟨_,_,Nat.mul_pos (by decide) (Nat.succ_pos _),hE⟩

variable {I : Type} [D I]

@[fun_prop] theorem C.valsC : C vals := by unfold vals; fun_prop
@[fun_prop] theorem C.sourceC : C source := by unfold source; fun_prop

@[fun_prop] theorem C.tupleC {A : I → Finset Word} {Q : I → Finset ℕ} {g : I → Link}
    (ha : C A) (hq : C Q) (hg : C g) : C fun i => Tuple (A i) (Q i) (g i) := by
  unfold Tuple; fun_prop

@[fun_prop] theorem C.linearC : C Linear := by unfold Linear; fun_prop
@[fun_prop] theorem C.acyclicC : C Acyclic3 := by unfold Acyclic3; fun_prop
@[fun_prop] theorem C.denseC {A : I → Finset Word} {Q : I → Finset ℕ}
    {l : I → ℕ} {g : I → Link} (ha : C A) (hq : C Q) (hl : C l) (hg : C g) :
    C fun i => Dense (A i) (Q i) (l i) (g i) := by unfold Dense; fun_prop

@[fun_prop] theorem C.richC {H A : I → Finset Word} {Q : I → Finset ℕ}
    {l : I → ℕ} {E : I → Pool} (hh : C H) (ha : C A) (hq : C Q) (hl : C l) (he : C E) :
    C fun i => Rich (H i) (A i) (Q i) (l i) (E i) := by unfold Rich; fun_prop

private theorem effRich :
    ∃ f : Finset Word × Finset Word × ℕ → ℕ × Pool, C f ∧
      ∀ z, 0 < (f z).1 ∧ Rich z.1 z.2.1
        (Finset.range (max 1 z.2.2 * (f z).1)) (f z).1 (f z).2 := by
  let p (z : Finset Word × Finset Word × ℕ) (v : ℕ × Pool) :=
    0 < v.1 ∧ Rich z.1 z.2.1 (Finset.range (max 1 z.2.2 * v.1)) v.1 v.2
  refine C.choose (p:=p) (by unfold p; fun_prop) ?_
  intro z
  obtain ⟨l,E,e,h⟩ := rich_exists z.1 z.2.1 (max 1 z.2.2) (by omega)
  exact ⟨(l,E),e,h⟩

def incidence (H A : Finset Word) (R : ℕ) : ℕ × Pool := effRich.choose (H,A,R)
theorem incidence_spec (H A : Finset Word) {R : ℕ} (h : 0 < R) :
    0 < (incidence H A R).1 ∧ Rich H A (Finset.range (R*(incidence H A R).1))
      (incidence H A R).1 (incidence H A R).2 := by
  simpa only [max_eq_right (show 1 ≤ R from h),incidence] using effRich.choose_spec.2 (H,A,R)

@[fun_prop] theorem C.incidenceC {H A : I → Finset Word} {R : I → ℕ}
    (hh : C H) (ha : C A) (hr : C R) :
    C fun i => incidence (H i) (A i) (R i) :=
  effRich.choose_spec.1.comp (hh.pair (ha.pair hr))

end Yates

end

end

/-! ## File Yates/Levels.lean -/

section

/-!
# Level parameters and alphabets

The finite data for the next level depend only on the current depth,
the possible histories so far, and the last absolute threshold.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R dProd dList dFinset

def Addr (n : ℕ) : Finset Word := vec (fun _ => Finset.range 2) n
def Zsize (n : ℕ) := (n+1)*(2^n+1)+1
def Zset (n : ℕ) := Finset.range (Zsize n)
def colors (n : ℕ) := (Zsize n+1)^(n+1)

abbrev Seed := Finset Word × ℕ

namespace Raw

def grades (s : Seed) := s.1.card^2+1
def small (s : Seed) (k : ℕ) := (s.2+2)*8^k
def tests (s : Seed) := 8*s.1.card
def big (n : ℕ) (s : Seed) (k : ℕ) : ℕ :=
  loop (4*small s 0+4) (fun j B => 4*small s (j+1)+4 + (colors n*B+2) +
    (B+2*B^(2^tests s))) k
def ratio (n : ℕ) (s : Seed) :=
  big n s (grades s) + (s.1.sup num + 1)*(small s (grades s)+1)
def data (n : ℕ) (s : Seed) := incidence s.1 (Addr (n+1)) (ratio n s)
def codes (n : ℕ) (s : Seed) : Finset ℕ :=
  (((data n s).2).product (Zset n)).image (fun z => num (z.1.2,z.2))
def step (n : ℕ) (s : Seed) : Seed :=
  (nextS s.1 (codes n s),big n s (grades s))

end Raw

def seed (n : ℕ) : Seed := loop ({[]},0) Raw.step n
def H (n : ℕ) := (seed n).1
def G (n : ℕ) := Raw.grades (seed n)
def b (n k : ℕ) := Raw.small (seed n) k
def B (n k : ℕ) := Raw.big n (seed n) k
def budget (n : ℕ) := Raw.tests (seed n)
def ratio (n : ℕ) := Raw.ratio n (seed n)
def cutoff (n : ℕ) := (Raw.data n (seed n)).1
def edges (n : ℕ) := (Raw.data n (seed n)).2
def Q (n : ℕ) := Finset.range (ratio n * cutoff n)
def widths (n : ℕ) := Raw.codes n (seed n)
def W (n : ℕ) := vec Q n
def unitSize (n : ℕ) := (b n (G n)+1)*cutoff n
def decode (n y : ℕ) : Word := readN (y / unitSize n)
def row (v : Link) (z : ℕ) := num (v,z)
def labels (r : ℕ) := (readN (X:=Link × ℕ) r).1
def mark (r : ℕ) := (readN (X:=Link × ℕ) r).2
def marks (x : RealN) (i : ℕ) := mark (x i)

variable {n m j k : ℕ} {I : Type} [D I]

@[fun_prop] theorem C.addr : C Addr := by unfold Addr; fun_prop
@[fun_prop] theorem C.zsize : C Zsize := by unfold Zsize; fun_prop
@[fun_prop] theorem C.zset : C Zset := by unfold Zset; fun_prop
@[fun_prop] theorem C.colorsC : C colors := by unfold colors; fun_prop

open Raw in
@[fun_prop] theorem C.seedC : C seed := by
  unfold seed step codes data Raw.ratio big small grades tests
  fun_prop

@[fun_prop] theorem C.HC : C H := by unfold H; fun_prop
@[fun_prop] theorem C.GC : C G := by unfold G Raw.grades; fun_prop

@[fun_prop] theorem C.bC {n k : I → ℕ} (hn : C n) (hk : C k) :
    C fun i => b (n i) (k i) := by unfold b Raw.small; fun_prop

@[fun_prop] theorem C.BC {n k : I → ℕ} (hn : C n) (hk : C k) :
    C fun i => B (n i) (k i) := by unfold B Raw.big Raw.tests Raw.small; fun_prop

@[fun_prop] theorem C.ratioC : C ratio := by
  change C (fun n => B n (G n) + ((H n).sup num+1)*(b n (G n)+1))
  fun_prop

@[fun_prop] theorem C.cutoffC : C cutoff := by
  change C (fun n => (incidence (H n) (Addr (n+1)) (ratio n)).1)
  fun_prop

@[fun_prop] theorem C.edgesC : C edges := by
  change C (fun n => (incidence (H n) (Addr (n+1)) (ratio n)).2)
  fun_prop

@[fun_prop] theorem C.QC : C Q := by unfold Q; fun_prop
@[fun_prop] theorem C.WC : C W := by unfold W; fun_prop
@[fun_prop] theorem C.unitSizeC : C unitSize := by unfold unitSize; fun_prop
@[fun_prop] theorem C.decodeC {n y : I → ℕ} (hn : C n) (hy : C y) :
    C fun i => decode (n i) (y i) := by unfold decode; fun_prop

@[fun_prop] theorem C.rowC {v : I → Link} {z : I → ℕ} (hv : C v) (hz : C z) :
    C fun i => row (v i) (z i) := by unfold row; fun_prop
@[fun_prop] theorem C.labelsC : C labels := by unfold labels; fun_prop
@[fun_prop] theorem C.markC : C mark := by unfold mark; fun_prop
@[fun_prop] theorem C.widthsC : C widths := by
  change C (fun n => ((edges n).product (Zset n)).image (fun z => row z.1.2 z.2))
  fun_prop

theorem marks_tr (x : RealN) : marks x ≼ₜ x :=
  R.toTR (C.markC.compR (R.oracle x))

@[simp] theorem labels_row (v : Link) (z : ℕ) : labels (row v z) = v := by
  unfold labels row; rw [D.read_num]
@[simp] theorem mark_row (v : Link) (z : ℕ) : mark (row v z) = z := by
  unfold mark row; rw [D.read_num]
@[simp] theorem row_split (r : ℕ) (h : ∃ v z, r = row v z) : row (labels r) (mark r) = r := by
  obtain ⟨v,z,rfl⟩ := h; simp

theorem G_eq (n) : G n = (H n).card^2+1 := rfl
theorem G_pos (n) : 0 < G n := Nat.succ_pos _

theorem b_zero (n) : b n 0 = (seed n).2+2 := by simp [b,Raw.small]
theorem b_succ (n k) : b n (k+1) = 8*b n k := by
  unfold b Raw.small; rw [pow_succ]; ring

theorem b_min (n k) : 2 ≤ b n k := by
  induction k with
  | zero => rw [b_zero]; omega
  | succ k ih => rw [b_succ]; omega

theorem b_mono (n) : Monotone (b n) := by
  apply monotone_nat_of_le_succ
  intro k; rw [b_succ]; omega

theorem B_zero (n) : B n 0 = 4*b n 0+4 := rfl
theorem B_succ (n k) : B n (k+1) = 4*b n (k+1)+4 + (colors n*B n k+2) +
    (B n k+2*B n k^(2^budget n)) := rfl

theorem B_mono (n) : Monotone (B n) := by
  apply monotone_nat_of_le_succ
  intro k; rw [B_succ]; omega

theorem B_lb (n k) : 4*b n k+4 ≤ B n k := by
  cases k with
  | zero => rw [B_zero]
  | succ k => rw [B_succ]; omega

theorem B_min (n k) : 12 ≤ B n k := by
  have := B_lb n k; have := b_min n k; omega

theorem b_lt_B (n k) : b n k+1 < B n k := by have := B_lb n k; omega

theorem B_colors (n k) : colors n * B n k < B n (k+1) := by
  rw [B_succ]; omega

theorem B_budget (n k) : 2*B n k^(2^budget n) ≤ B n (k+1) := by
  rw [B_succ]; omega

theorem b_next (n) : b (n+1) 0 = B n (G n)+2 := by rw [b_zero]; rfl

theorem B_later (h : n < m) (hk : k ≤ G n) (j) : B n k < b m j := by
  induction m, h using Nat.le_induction generalizing j with
  | base =>
    exact lt_of_lt_of_le (by rw [b_next]; have := B_mono n hk; omega)
      (b_mono _ (Nat.zero_le j))
  | succ m hm ih =>
    have t : B n k < b m 0 := ih 0
    have z := b_lt_B m 0
    have e := B_mono m (Nat.zero_le (G m))
    have r := b_mono (m+1) (Nat.zero_le j)
    rw [b_next] at r
    omega

theorem ratio_eq (n) : ratio n = B n (G n)+((H n).sup num + 1)*(b n (G n)+1) := rfl
theorem ratio_ge (n) : B n (G n) ≤ ratio n := by rw [ratio_eq]; omega
theorem ratio_pos (n) : 0 < ratio n := by
  have := B_min n (G n); have := ratio_ge n; omega

theorem cutoff_pos (n) : 0 < cutoff n :=
  (incidence_spec (H n) (Addr (n+1)) (ratio_pos n)).1
theorem rich (n) : Rich (H n) (Addr (n+1)) (Q n) (cutoff n) (edges n) :=
  (incidence_spec (H n) (Addr (n+1)) (ratio_pos n)).2

theorem card_Q (n) : (Q n).card = ratio n * cutoff n := Finset.card_range _
theorem card_Zset (n) : (Zset n).card = Zsize n := Finset.card_range _
theorem unitSize_pos (n) : 0 < unitSize n := Nat.mul_pos (Nat.succ_pos _) (cutoff_pos _)
theorem card_Addr (n) : (Addr n).card = 2^n := by simp [Addr,card_vec_const]
theorem H_succ (n) : H (n+1) = nextS (H n) (widths n) := rfl
theorem H_vec (n) : H n = vec widths n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [H_succ,ih,vec_succ]

variable {h w v : Word} {g : Link} {r z : ℕ}

theorem H_len (a : h ∈ H n) : h.length = n := vec_len (H_vec n ▸ a : h ∈ vec widths n)
theorem H_take (a : h ∈ H n) (e : m ≤ n) : h.take m ∈ H m := by
  rw [H_vec] at a ⊢; exact vec_take a e

theorem W_len (a : w ∈ W n) : w.length = n := vec_len (s:=Q) a
theorem W_take (a : w ∈ W n) (e : m ≤ n) : w.take m ∈ W m := vec_take (s:=Q) a e
theorem addr_len (a : v ∈ Addr n) : v.length = n := vec_len (s:=fun _ => Finset.range 2) a
theorem addr_take (a : v ∈ Addr n) (e : m ≤ n) : v.take m ∈ Addr m :=
  vec_take (s:=fun _ => Finset.range 2) a e

theorem addr_pref {x : RealN} (h : Binary x) (n) : pref x n ∈ Addr n :=
  pref_vec.mpr fun i _ => Finset.mem_range.mpr (h i)

theorem addr_ne (n) : (Addr n).Nonempty :=
  ⟨pref Zero n,addr_pref (x:=Zero) (fun _ => by exact Nat.zero_lt_succ _) n⟩

@[simp] theorem H_extend : h ++ [r] ∈ H (n+1) ↔ h ∈ H n ∧ r ∈ widths n :=
  mem_nextS_snoc
@[simp] theorem W_extend : w ++ [r] ∈ W (n+1) ↔ w ∈ W n ∧ r ∈ Q n :=
  mem_nextS_snoc
@[simp] theorem Addr_extend : v ++ [r] ∈ Addr (n+1) ↔ v ∈ Addr n ∧ r < 2 := by
  unfold Addr
  rw [vec_succ, mem_nextS_snoc, Finset.mem_range]

theorem edge_tuple (a : (h,g) ∈ edges n) : Tuple (Addr (n+1)) (Q n) g := ((rich n).1 _ a).2

theorem row_mem (a : (h,g) ∈ edges n) (b : z ∈ Zset n) : row g z ∈ widths n :=
  Finset.mem_image.mpr ⟨((h,g),z),Finset.mem_product.mpr ⟨a,b⟩,rfl⟩

theorem width_spec (a : r ∈ widths n) :
    Tuple (Addr (n+1)) (Q n) (labels r) ∧ mark r ∈ Zset n := by
  obtain ⟨⟨⟨u,g⟩,z⟩,h,rfl⟩ := Finset.mem_image.mp a
  change Tuple _ _ (labels (row g z)) ∧ mark (row g z) ∈ _
  rw [labels_row,mark_row]
  exact ⟨edge_tuple (Finset.mem_product.mp h).1, (Finset.mem_product.mp h).2⟩

theorem H_row (a : h ∈ H n) (i : ℕ) (hi : i < n) : pad h i ∈ widths i :=
  vec_pad (s:=widths) (by rwa [← H_vec]) i hi

def fiber (n : ℕ) (h : Word) := (Q n).filter fun y => decode n y = h

theorem fiber_large (a : h ∈ H n) : unitSize n ≤ (fiber n h).card := by
  let f := fun y : ℕ => unitSize n * num h + y
  have e : (Finset.range (unitSize n)).image f ⊆ fiber n h := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have t := Finset.mem_range.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩
    · have l : num h ≤ (H n).sup num := Finset.le_sup (f:=num) a
      calc
        f j < unitSize n * (num h + 1) := by dsimp [f]; rw [Nat.mul_succ]; omega
        _ ≤ unitSize n * ((H n).sup num + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = ((H n).sup num + 1)*(b n (G n)+1) * cutoff n := by unfold unitSize; ring
        _ ≤ ratio n * cutoff n := Nat.mul_le_mul_right _ (by rw [ratio_eq]; omega)
    · simp only [decode, f, Nat.mul_add_div (unitSize_pos n), Nat.div_eq_of_lt t,
        Nat.add_zero,D.read_num]
  have c := Finset.card_le_card e
  rwa [Finset.card_image_of_injective _
    (show Function.Injective f from fun _ _ ht => Nat.add_left_cancel ht),Finset.card_range] at c

def lab (g : Link) (u : Word) : ℕ := pick ((g.filter (fun z => z.1 = u)).image Prod.snd)
@[fun_prop] theorem C.labC {g : I → Link} {u : I → Word} (hg : C g) (hu : C u) :
    C fun i => lab (g i) (u i) := by unfold lab; fun_prop

variable {A : Finset Word} {T : Finset ℕ} {u : Word} {y : ℕ}

theorem Tuple.hit (t : Tuple A T g) (a : u ∈ A) : (u,lab g u) ∈ g := by
  have ne : ((g.filter (fun z => z.1 = u)).image Prod.snd).Nonempty := by
    rw [← t.1] at a
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp a
    exact ⟨_, Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hp,rfl⟩)⟩
  have h : lab g u ∈ _ := pick_mem ne
  obtain ⟨⟨w,v⟩,h',e⟩ := Finset.mem_image.mp h
  obtain ⟨hh,h₁⟩ := Finset.mem_filter.mp h'
  dsimp at h₁ e
  rwa [← e, ← h₁] -- rewrite the graph entry

theorem Tuple.injective (t : Tuple A T g) (a : u ∈ A) (b : v ∈ A) (e : lab g u = lab g v) :
    u = v := by
  have i : Set.InjOn Prod.snd (↑g : Set (Word × ℕ)) :=
    Finset.card_image_iff.mp (t.2.2.2.trans t.2.2.1.symm)
  exact congrArg Prod.fst (i (t.hit a) (t.hit b) e)

theorem Tuple.val (t : Tuple A T g) (a : u ∈ A) : lab g u ∈ vals g :=
  Finset.mem_image_of_mem Prod.snd (t.hit a)

theorem Tuple.mem (t : Tuple A T g) (a : u ∈ A) : lab g u ∈ T := t.2.1 (t.val a)

/-- A request for each address with at least the cutoff many labels
has a simultaneous solution using a single edge of the designated tag. -/
theorem realize_row (a : h ∈ H n) (s : Word → Finset ℕ)
    (hQ : ∀ u ∈ Addr (n+1), s u ⊆ Q n)
    (hc : ∀ u ∈ Addr (n+1), cutoff n ≤ (s u).card) :
    ∃ g, (h,g) ∈ edges n ∧ ∀ u ∈ Addr (n+1), lab g u ∈ s u := by
  let d := ((Addr (n+1)).product (Q n)).filter (fun z => z.2 ∈ s z.1)
  have hd : Dense (Addr (n+1)) (Q n) (cutoff n) d := by
    intro i hi
    apply (hc _ hi).trans
    apply Finset.card_le_card
    intro y hy
    exact Finset.mem_filter.mpr ⟨hQ i hi hy,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hQ i hi hy⟩,hy⟩⟩
  obtain ⟨⟨h',g⟩,he,eq,r⟩ := (rich n).2.2.2 _ a d
    (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hd
  dsimp only at eq r
  subst h'
  exact ⟨g,he,fun u hu => (Finset.mem_filter.mp (r ((edge_tuple he).hit hu))).2⟩
end Yates

end

end

/-! ## File Yates/Paths.lean -/

section

/-!
# Label paths and the degree argument

The no-triangle and linearity properties of the incidence systems turn pairwise
intersection into a common path. The Target lemmas at the end give the degree
argument without using the internal details of the forcing construction.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R dProd dList dFinset

def walk (h u : Word) : Word :=
  pref (fun i => lab (labels (pad h i)) (u.take (i+1))) h.length

def V (h : Word) := (Addr h.length).image (walk h)

def addr (h w : Word) : Word :=
  pick ((Addr h.length).filter fun u => walk h u = w)

def follow (x d : RealN) : RealN := fun i => lab (labels (x i)) (pref d (i+1))
def route (x y : RealN) : RealN :=
  fun i => pad (addr (pref x (i+1)) (pref y (i+1))) i

def Legal (x : RealN) := Fits widths x ∧ ∀ n, (pref x n,labels (x n)) ∈ edges n
def Path (x y : RealN) := ∀ n, pref y n ∈ V (pref x n)

variable {I : Type} [D I] {m n i r : ℕ} {h u v w : Word} {x y z d : RealN}

@[fun_prop] theorem C.walkC {f g : I → Word} (hf : C f) (hg : C g) :
    C fun i => walk (f i) (g i) := by unfold walk; fun_prop
@[fun_prop] theorem C.VC : C V := by unfold V; fun_prop
@[fun_prop] theorem C.addrC {f g : I → Word} (hf : C f) (hg : C g) :
    C fun i => Yates.addr (f i) (g i) := by unfold Yates.addr; fun_prop

theorem EC.legal : EC {x | Legal x} := by
  have r : EC {x | ∀ n, (pref x n,labels (x n)) ∈ edges n} := by
    refine EC.of_test (u:=fun n => n+1)
      (p:=fun q => (q.2.take q.1,labels (pad q.2 q.1)) ∈ edges q.1) (by fun_prop)
      (by fun_prop) ?_
    simp [take_pref _ (Nat.le_succ _),pad_pref]
  exact (EC.fitsC C.widthsC).inter r

theorem Fits.hist (hx : Fits widths x) (n : ℕ) : Yates.pref x n ∈ H n := by rw [H_vec]; exact hx.pref _
theorem Legal.hist (hx : Legal x) (n : ℕ) : pref x n ∈ H n := hx.1.hist _

@[simp] theorem walk_len (h u : Word) : (walk h u).length = h.length := len_pref _ _

theorem walk_at (u : Word) (a : i < h.length) :
    pad (walk h u) i = lab (labels (pad h i)) (u.take (i+1)) := pad_pref a

theorem walk_take (h u : Word) (m : ℕ) :
    (walk h u).take m = walk (h.take m) (u.take m) := by
  unfold walk
  have e (f : ℕ → ℕ) : (pref f h.length).take m = pref f (min m h.length) := by
    rw [← take_pref f (min_le_right m h.length)]
    rcases le_total m h.length with a|a
    · rw [min_eq_left a]
    · rw [min_eq_right a, List.take_of_length_le (by simpa using a),
        List.take_of_length_le (by simp)]
  rw [e,List.length_take]
  apply pref_eq.mpr
  intro i hi
  obtain ⟨t,b⟩ := lt_min_iff.mp hi
  have c : pad (h.take m) i = pad h i := by
    unfold pad
    rw [getD_lt (by simp [t,b]),getD_lt b,List.getElem_take]
  rw [c,List.take_take,min_eq_left t]

theorem walk_last (a : h.length = n) (r : ℕ) (u : Word) :
    walk (h ++ [r]) u = walk h (u.take n) ++
      [lab (labels r) (u.take (n+1))] := by
  let f := fun i => lab (labels (pad (h ++ [r]) i)) (u.take (i+1))
  have len : (h ++ [r]).length = n+1 := by simp [a]
  have p : pref f n = walk h (u.take n) := by
    rw [← take_pref f (show n ≤ (h ++ [r]).length by omega)]
    change (walk (h ++ [r]) u).take n = _
    rw [walk_take,← a,List.take_left]
  have t : pad (h ++ [r]) n = r := by
    rw [pad,getD_lt (by omega)]
    simp [← a]
  change pref f (h ++ [r]).length = _
  rw [len,pref_succ,p]
  simp [f,t]
theorem memV (h w) : w ∈ V h ↔ ∃ u ∈ Addr h.length, walk h u = w := Finset.mem_image
theorem V_len (a : w ∈ V h) : w.length = h.length := by
  obtain ⟨u,_,rfl⟩ := (memV _ _).mp a; simp
theorem V_addr (a : w ∈ V h) : addr h w ∈ Addr h.length ∧ walk h (addr h w) = w := by
  obtain ⟨u,hu,e⟩ := (memV _ _).mp a
  exact Finset.mem_filter.mp (pick_mem ⟨u,Finset.mem_filter.mpr ⟨hu,e⟩⟩)
theorem walk_mem (h : Word) (a : u ∈ Addr h.length) : walk h u ∈ V h :=
  Finset.mem_image_of_mem _ a
theorem V_nonempty (h : Word) : (V h).Nonempty :=
  (addr_ne h.length).image _
theorem V_card_le (h : Word) : (V h).card ≤ 2^h.length :=
  Finset.card_image_le.trans (card_Addr _).le

theorem V_take (a : w ∈ V h) (e : m ≤ h.length) : w.take m ∈ V (h.take m) := by
  obtain ⟨u,hu,rfl⟩ := (memV _ _).mp a
  rw [walk_take]
  exact walk_mem _ (by rw [List.length_take,min_eq_left e]; exact addr_take hu e)

theorem H_addr {i} (a : h ∈ H n) (b : u ∈ Addr h.length) (hi : i < n) :
    pad (walk h u) i ∈ vals (labels (pad h i)) := by
  have r := H_len a
  rw [walk_at u (by omega)]
  exact (width_spec (H_row a i hi)).1.val (addr_take b (by omega))

theorem V_sub (a : h ∈ H n) : V h ⊆ W n := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := (memV _ _).mp hw
  have c : pref (pad (walk h u)) n = walk h u := by
    have l := (walk_len h u).trans (H_len a)
    rw [← l,pref_pad]
  exact c ▸ (show pref (pad (walk h u)) n ∈ W n from
    pref_vec.mpr fun i hi => (width_spec (H_row a i hi)).1.2.1 (H_addr a hu hi))

theorem addr_of_eq (a : h ∈ H n) (p : u ∈ Addr h.length) (q : v ∈ Addr h.length)
    (e : walk h u = walk h v) : u = v := by
  obtain rfl := H_len a
  by_cases t : h.length = 0
  · have a := addr_len p; have b := addr_len q
    simp [List.length_eq_zero_iff.mp (a.trans t),List.length_eq_zero_iff.mp (b.trans t)]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero t
    have b : k < h.length := by omega
    have l := congrArg (fun w => pad w k) e
    dsimp only at l
    rw [walk_at u b,walk_at v b] at l
    have r := (width_spec (H_row a k b)).1.injective (addr_take p b) (addr_take q b) l
    rwa [List.take_of_length_le (by rw [addr_len p,hk]),
         List.take_of_length_le (by rw [addr_len q,hk])] at r

theorem addr_walk (a : h ∈ H n) (p : u ∈ Addr h.length) :
    addr h (walk h u) = u :=
  addr_of_eq a (V_addr (walk_mem h p)).1 p (V_addr (walk_mem h p)).2

theorem addr_take_eq (a : h ∈ H n) (b : w ∈ V h) (le : m ≤ n) :
    addr (h.take m) (w.take m) = (addr h w).take m := by
  obtain ⟨u,p,rfl⟩ := (memV _ _).mp b
  have t : m ≤ h.length := by rwa [H_len a]
  rw [walk_take,addr_walk a p]
  exact addr_walk (H_take a le) (by rw [List.length_take,min_eq_left t]; exact addr_take p t)

theorem follow_pref (x d : RealN) (n : ℕ) :
    pref (follow x d) n = walk (pref x n) (pref d n) := by
  unfold walk; rw [len_pref]
  apply pref_eq.mpr
  intro i hi
  rw [pad_pref hi,take_pref d hi]
  rfl

theorem follow_path (x : RealN) (hd : Binary d) : Path x (follow x d) := by
  intro n
  rw [follow_pref]
  exact walk_mem _ (by rw [len_pref]; exact addr_pref hd n)

theorem route_pref (a : Fits widths x) (p : Path x y) (n : ℕ) :
    pref (route x y) n = addr (pref x n) (pref y n) := by
  have e : (addr (pref x n) (pref y n)).length = n :=
    (addr_len (V_addr (p n)).1).trans (len_pref _ _)
  apply List.ext_getElem (by simp [e])
  intro i hi hi'
  have t : i+1 ≤ n := by omega
  rw [get_pref,route]
  have b := addr_take_eq (a.hist n) (p n) t
  rw [take_pref x t,take_pref y t] at b
  rw [b,pad,getD_lt (by simp [e];omega),List.getElem_take]

theorem Path.binary (p : Path x y) (a : Fits widths x) : Binary (route x y) := by
  intro i
  have v := (V_addr (p (i+1))).1
  rw [← route_pref a p,len_pref] at v
  exact Finset.mem_range.mp (pref_vec.mp v i (by omega))

theorem Path.follow_route (p : Path x y) (a : Fits widths x) : follow x (route x y) = y := by
  apply pref_unique
  intro n
  rw [follow_pref,route_pref a p]
  exact (V_addr (p n)).2

theorem route_follow (a : Fits widths x) (hd : Binary d) : route x (follow x d) = d := by
  apply pref_unique
  intro n
  rw [route_pref a (follow_path _ hd),follow_pref]
  exact addr_walk (a.hist n) (by rw [len_pref]; exact addr_pref hd _)

attribute [local irreducible] TR
set_option maxHeartbeats 85000

theorem follow_tr (hx : x ≼ₜ z) (hd : d ≼ₜ z) : follow x d ≼ₜ z := by
  have hp : C (fun q : ℕ × Word => lab (labels q.1) q.2) := by fun_prop
  have hi : C (fun i : ℕ => i+1) := by fun_prop
  have r := hp.compR (((R.oracle x).trans hx).pair
    (((R.oracle d).trans hd).prefR.comp hi.rel))
  exact r.toTR

theorem route_tr (hx : x ≼ₜ z) (hy : y ≼ₜ z) : route x y ≼ₜ z := by
  have hp : C (fun q : ℕ × Word × Word => pad (addr q.2.1 q.2.2) q.1) := by fun_prop
  have hi : C (fun i : ℕ => i+1) := by fun_prop
  have r := ((R.oracle x).trans hx).prefR.comp hi.rel
  have s := ((R.oracle y).trans hy).prefR.comp hi.rel
  have k := hp.compR ((C.id (X:=ℕ)).rel.pair (r.pair s))
  exact k.toTR

theorem Path.fits (p : Path x y) (a : Fits widths x) : Fits Q y := by
  intro i
  have e := V_sub (a.hist (i+1)) (p _)
  exact pref_vec.mp e i (by omega)

theorem Path.limit {f g : ℕ → RealN} (hf : Tend f x) (hg : Tend g y)
    (h : ∀ n, ∀ᶠ j in U, pref (g j) n ∈ V (pref (f j) n)) : Path x y := by
  intro n
  obtain ⟨j,a,b,c⟩ := ((hf n).and ((hg n).and (h n))).exists
  rw [← a,← b]
  exact c

theorem walk_mem_last {v : Word} {a : ℕ} (hv : v ∈ V (h ++ [a])) (e : h.length = n) :
    ∃ u ∈ Addr (n+1), v = walk h (u.take n) ++ [lab (labels a) u] := by
  obtain ⟨u,h',rfl⟩ := (memV _ _).mp hv
  simp only [List.length_append,e,List.length_singleton] at h'
  exact ⟨u,h',by rw [walk_last e,List.take_of_length_le (addr_len h').le]⟩

theorem walk_snoc (h : Word) (r : ℕ) {u : Word} (hu : u ∈ Addr (h.length+1)) :
    walk (h ++ [r]) u = walk h (u.take h.length) ++ [lab (labels r) u] := by
  rw [walk_last rfl,List.take_of_length_le (addr_len hu).le]

theorem V_extend_one (a : w ∈ V h) (r : ℕ) : ∃ y, w ++ [y] ∈ V (h ++ [r]) := by
  obtain ⟨u,hu,rfl⟩ := (memV _ _).mp a
  have e : u ++ [0] ∈ Addr (h.length+1) := Addr_extend.mpr ⟨hu,by decide⟩
  have t := walk_mem (h ++ [r]) (u:=u ++ [0]) (by simpa using e)
  have k : (u ++ [0]).take h.length = u := by rw [← addr_len hu,List.take_left]
  rw [walk_snoc h r e,k] at t
  exact ⟨_,t⟩

theorem Path.lab_mem (p : Path x y) (hx : Legal x) (n : ℕ) :
    y n ∈ vals (labels (x n)) := by
  obtain ⟨u,hu,e⟩ := (memV _ _).mp (p (n+1))
  have t := H_addr (hx.hist _) hu (i:=n) (by omega)
  rwa [e,pad_pref (Nat.lt_succ_self n),pad_pref (Nat.lt_succ_self n)] at t

theorem Path.last_eq (p : Path x y) (q : Path x z) (hx : Legal x)
    (h : y n = z n) : pref y (n+1) = pref z (n+1) := by
  have hp := p (n+1)
  have hq := q (n+1)
  rw [pref_succ x] at hp hq
  obtain ⟨u,hu,e⟩ := walk_mem_last hp (len_pref _ _)
  obtain ⟨v,hv,e'⟩ := walk_mem_last hq (len_pref _ _)
  have he := (snoc_eq.mp ((pref_succ y n).symm.trans e)).2
  have he' := (snoc_eq.mp ((pref_succ z n).symm.trans e')).2
  have b := (width_spec (hx.1 n)).1.injective hu hv (he.symm.trans (h.trans he'))
  rw [e,e',b]

theorem Path.separate (p : Path x y) (q : Path x z) (hx : Legal x)
    (h : y ≠ z) : ∀ᶠ n in U, y n ≠ z n := by
  obtain ⟨m,hm⟩ := ne_pref h
  filter_upwards [late m] with n hn
  exact fun e => hm (pref_mono (p.last_eq q hx e) (by omega))

theorem sep_history (h : x ≠ y) : ∀ᶠ n in U,
    (pref x n,labels (x n)) ≠ (pref y n,labels (y n)) := by
  obtain ⟨m,hm⟩ := ne_pref h
  filter_upwards [late m] with n hn
  exact fun e => hm (pref_mono (congrArg Prod.fst e) hn)

theorem pair_path_unique {a b : RealN} (hx : Legal x) (hy : Legal y) (h : x ≠ y)
    (px : Path x a) (py : Path y a) (qx : Path x b) (qy : Path y b) : a = b := by
  by_contra e
  obtain ⟨n,u,v⟩ := ((sep_history h).and (px.separate qx hx e)).exists
  have l := (rich n).2.1 _ (hx.2 n) _ (hy.2 n) u
  exact v (Finset.card_le_one.mp l _
    (Finset.mem_inter.mpr ⟨px.lab_mem hx n,py.lab_mem hy n⟩) _
    (Finset.mem_inter.mpr ⟨qx.lab_mem hx n,qy.lab_mem hy n⟩))

theorem triangle_path {a b c : RealN} (hx : Legal x) (hy : Legal y) (hz : Legal z)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (px : Path x a) (py : Path y a) (qy : Path y b) (qz : Path z b)
    (rz : Path z c) (rx : Path x c) : Path z a := by
  by_cases ab : a = b
  · exact ab.symm ▸ qz
  by_cases ca : c = a
  · exact ca ▸ rz
  have bc : b ≠ c := by
    intro e; subst c
    exact ab (pair_path_unique hx hy xy px py rx qy)
  obtain ⟨n,k,l,m,u,v,w⟩ := ((sep_history xy).and ((sep_history yz).and
    ((sep_history zx).and ((py.separate qy hy ab).and
    ((qz.separate rz hz bc).and (rx.separate px hx ca)))))).exists
  have t := (rich n).2.2.1 _ (hx.2 n) _ (hy.2 n) _ (hz.2 n) ⟨k,l,m⟩
    (a n) (Finset.mem_inter.mpr ⟨px.lab_mem hx n,py.lab_mem hy n⟩)
    (b n) (Finset.mem_inter.mpr ⟨qy.lab_mem hy n,qz.lab_mem hz n⟩)
    (c n) (Finset.mem_inter.mpr ⟨rz.lab_mem hz n,rx.lab_mem hx n⟩)
  exact False.elim (t.elim u (fun e => e.elim v w))

def Meet (x y : RealN) := ∃ z, Path x z ∧ Path y z

theorem common_path {P : Set RealN} (L : ∀ t ∈ P, Legal t)
    (M : ∀ v ∈ P, ∀ w ∈ P, Meet v w)
    (hx : x ∈ P) (hy : y ∈ P) (ne : x ≠ y) : ∃ a, ∀ t ∈ P, Path t a := by
  obtain ⟨a,px,py⟩ := M _ hx _ hy
  refine ⟨a,fun z hz => ?_⟩
  by_cases yz : y = z
  · exact yz ▸ py
  by_cases zx : z = x
  · exact zx.symm ▸ px
  obtain ⟨b,qy,qz⟩ := M _ hy _ hz
  obtain ⟨c,rz,rx⟩ := M _ hz _ hx
  exact triangle_path (L _ hx) (L _ hy) (L _ hz) ne yz zx px py qy qz rz rx

theorem extract_words {l : ℕ → Word} {m : ℕ → ℕ} (h : ∀ j, l j ∈ W (m j))
    (e : ∀ j, j ≤ m j) : ∃ z, Tend (fun j => pad (l j)) z := by
  apply extract
  intro i
  refine ⟨Q i,?_⟩
  filter_upwards [later i] with j hj
  exact vec_pad (s:=Q) (h j) _ (hj.trans_le (e j))

theorem lim_memV {l : ℕ → Word} {f : ℕ → RealN} {m : ℕ → ℕ}
    (h : ∀ j, l j ∈ V (pref (f j) (m j))) (e : ∀ j, j ≤ m j)
    (t : Tend f x) (u : Tend (fun j => pad (l j)) y) : Path x y := by
  apply Path.limit t u
  intro n
  filter_upwards [late n] with j hj
  have a := hj.trans (e j)
  have b : n ≤ (pref (f j) (m j)).length := by simpa using a
  have v := V_take (h j) b
  rw [take_pref _ a] at v
  rw [pref_pad_of_le (by rwa [V_len (h j)])]
  exact v

theorem meet_of_levels {m : ℕ → ℕ} (e : ∀ j, j ≤ m j) (hx : Fits widths x)
    (h : ∀ j, ¬Disjoint (V (pref x (m j))) (V (pref y (m j)))) : Meet x y := by
  choose l u v using fun j => Finset.not_disjoint_iff.mp (h j)
  obtain ⟨z,t⟩ := extract_words (fun j => V_sub (hx.hist _) (u j)) e
  exact ⟨z,lim_memV (f:=fun _ => x) u e (fun _ => by simp) t,
    lim_memV (f:=fun _ => y) v e (fun _ => by simp) t⟩

def commonWords (r n : ℕ) (s : Finset Word) : Finset Word :=
  (((s.product s).filter (fun q => n < r ∨ q.1.take r ≠ q.2.take r)).biUnion
    (fun q => V (q.1.take n) ∩ V (q.2.take n))) ∩ W n

@[fun_prop] theorem C.commonC (r : ℕ) {n : I → ℕ} {s : I → Finset Word} (hn : C n) (hs : C s) :
    C fun i => commonWords r (n i) (s i) := by unfold commonWords; fun_prop

@[simp] theorem mem_prod {X Y : Type} {s : Finset X} {t : Finset Y} {z : X × Y} :
    z ∈ s.product t ↔ z.1 ∈ s ∧ z.2 ∈ t := Finset.mem_product

theorem mem_commonWords {s : Finset Word} :
    w ∈ commonWords r n s ↔ w ∈ W n ∧ ∃ a ∈ s, ∃ b ∈ s,
      (n < r ∨ a.take r ≠ b.take r) ∧ w ∈ V (a.take n) ∧ w ∈ V (b.take n) := by
  simp only [commonWords,Finset.mem_inter,Finset.mem_biUnion,Finset.mem_filter,mem_prod]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨⟨ha,hb⟩,k⟩,x,y⟩,e⟩
    exact ⟨e,a,ha,b,hb,k,x,y⟩
  · rintro ⟨e,a,ha,b,hb,k,x,y⟩
    exact ⟨⟨(a,b),⟨⟨ha,hb⟩,k⟩,x,y⟩,e⟩

theorem Approx.common_compute {P : Set RealN} (A : Approx P) (p : Table)
    (L : ∀ t ∈ P, Legal t)
    (hx : x ∈ P) (hy : y ∈ P) (ne : x ≠ y) (eq : p.eval y = p.eval x)
    (h : ∀ t ∈ P, p.eval t = p.eval x → Path t z) : z ≼ₜ p.eval x := by
  obtain ⟨r,hr⟩ := ne_pref ne
  let F := A.slice p (p.eval x)
  have c : C (fun q : ℕ × Finset Word => commonWords r q.1 q.2) := by fun_prop
  have t := c.compR ((C.id (X:=ℕ)).rel.pair (A.sliceR p (p.eval x)))
  apply unique_of_finite t
  · intro n
    have a : pref y (max n (p.bound n)) ∈ F n := by
      unfold F; rw [← eq]; exact A.slice_mem p hy n
    refine mem_commonWords.mpr ⟨((h _ hx rfl).fits (L _ hx).1).pref n,
      _, A.slice_mem p hx n, _,a,?_,?_,?_⟩
    · by_cases b : n < r
      · exact Or.inl b
      · have l : r ≤ max n (p.bound n) := by omega
        right; rwa [take_pref x l,take_pref y l]
    · rw [take_pref x (le_max_left _ _)]; exact h _ hx rfl n
    · rw [take_pref y (le_max_left _ _)]; exact h _ hy eq n
  · intro l hl
    have b j := mem_commonWords.mp (hl j)
    choose u hu v hv e a d using fun j => (b j).2
    obtain ⟨x',hx',ex',tx⟩ := A.slice_lim p hu
    obtain ⟨y',hy',ey',ty⟩ := A.slice_lim p hv
    have su (j) : j ≤ (u j).length := by
      rw [A.len (Finset.mem_filter.mp (hu j)).1]; exact le_max_left _ _
    have sv (j) : j ≤ (v j).length := by
      rw [A.len (Finset.mem_filter.mp (hv j)).1]; exact le_max_left _ _
    have neq : x' ≠ y' := by
      rintro rfl
      obtain ⟨j,hj,h₁,h₂⟩ := ((late r).and ((tx r).and (ty r))).exists
      rw [pref_pad_of_le (hj.trans (su j))] at h₁
      rw [pref_pad_of_le (hj.trans (sv j))] at h₂
      exact ((e j).resolve_left (not_lt.mpr hj)) (h₁.trans h₂.symm)
    obtain ⟨z',tz⟩ := extract_words (m:=fun i => i) (fun j => (b j).1) (fun _ => le_rfl)
    have px : Path x' z' := lim_memV (m:=fun i => i)
      (fun j => by rw [pref_pad_of_le (su j)]; exact a j) (fun _ => le_rfl) tx tz
    have py : Path y' z' := lim_memV (m:=fun i => i)
      (fun j => by rw [pref_pad_of_le (sv j)]; exact d j) (fun _ => le_rfl) ty tz
    have k := pair_path_unique (L _ hx') (L _ hy') neq px py (h _ hx' ex') (h _ hy' ey')
    exact k ▸ tz

/-- The output requirement for binary tables. Either the value is
computable, or its entire fiber in a fixed compact class has the
pairwise intersection property. -/
def Handles (p : Table) (x : RealN) : Prop :=
  C (p.eval x) ∨ ∃ P : Set RealN, x ∈ P ∧ EC P ∧ (∀ t ∈ P, Legal t) ∧
    ∀ a ∈ P, ∀ b ∈ P, p.eval a = p.eval b → Meet a b

theorem Handles.path_or_inverse {p : Table} (h : Handles p x) (nc : ¬p.eval x ≼ₜ Zero)
    (ni : ¬x ≼ₜ p.eval x) : ∃ z, Path x z ∧ z ≼ₜ p.eval x := by
  rcases h with hc|⟨P,hx,hP,L,M⟩
  · exact (nc (TR.bottom_iff.mpr hc)).elim
  obtain ⟨A⟩ := hP.approx C.widthsC (fun t ht => (L _ ht).1)
  have e : ∃ y ∈ P, p.eval y = p.eval x ∧ x ≠ y := by
    by_contra! k
    exact ni (A.inverse p hx (fun y hy t => (k _ hy t).symm))
  obtain ⟨y,hy,t,ne⟩ := e
  let F := {a | a ∈ P ∧ p.eval a = p.eval x}
  obtain ⟨z,hz⟩ := common_path (P:=F) (fun _ k => L _ k.1)
    (fun _ a _ b => M _ a.1 _ b.1 (a.2.trans b.2.symm)) ⟨hx,rfl⟩ ⟨hy,t⟩ ne
  exact ⟨z,hz x ⟨hx,rfl⟩,A.common_compute p L hx hy ne t (fun _ h r => hz _ ⟨h,r⟩)⟩

structure Target (x : RealN) : Prop where
  legal : Legal x
  noncomp : ¬x ≼ₜ Zero
  bound : TTBelow x
  handles : ∀ p : Table, Handles p.bits x
  recover : ∀ p : Table, x ≼ₜ follow x (p.bits.eval x)
  exclude : ∀ y, Path x y → x ≼ₜ y → y ≼ₜ x

theorem Target.minimal (h : Target x) : Minimal x := by
  refine ⟨h.noncomp, fun y hy => ?_⟩
  by_contra! k
  have a : graph y ≼ₜ x := (graph_tr _).trans hy
  obtain ⟨p,hp⟩ := h.bound _ a
  have eq : p.bits.eval x = graph y :=
    (Table.bits_eq_of_binary (by rw [hp]; exact graph_binary _)).trans hp
  have b : ¬p.bits.eval x ≼ₜ Zero := by
    rw [eq]; exact fun e => k.1 ((tr_graph y).trans e)
  have c : ¬x ≼ₜ p.bits.eval x := by
    rw [eq]; exact fun e => k.2 (e.trans (graph_tr _))
  obtain ⟨v,hv,t⟩ := (h.handles p).path_or_inverse b c
  rw [eq] at t
  have r := route_tr (TR.refl x) (t.trans a)
  obtain ⟨q,hq⟩ := h.bound _ r
  have u : q.bits.eval x = route x v :=
    (Table.bits_eq_of_binary (by rw [hq]; exact hv.binary h.legal.1)).trans hq
  have z := h.recover q
  rw [u,hv.follow_route h.legal.1] at z
  exact k.2 (z.trans (t.trans (graph_tr y)))

theorem Target.cups (h : Target x) (hy : Strict x y) :
    ∃ z, Strict z y ∧ ¬ z ≼ₜ x ∧ ¬ x ≼ₜ z := by
  let d := graph y
  let z := follow x d
  have a : z ≼ₜ y := follow_tr hy.1 (graph_tr _)
  have b : ¬z ≼ₜ x := by
    intro e
    have t : route x z ≼ₜ x := route_tr (TR.refl _) e
    rw [route_follow h.legal.1 (graph_binary y)] at t
    exact hy.2 ((tr_graph _).trans t)
  have c : ¬x ≼ₜ z := fun e => b (h.exclude z (follow_path _ (graph_binary _)) e)
  exact ⟨z,⟨a,fun e => c (hy.1.trans e)⟩,b,c⟩

theorem Target.no_cover (h : Target x) : ¬ ∃ y, StrongMinimalCover x y := by
  rintro ⟨y,hy,t⟩
  obtain ⟨z,hz,e,_⟩ := h.cups hy
  exact e (t _ hz)
end Yates

end

end

/-! ## File Yates/Pull.lean -/

section

/-!
# Finite monotone maps

Finitely presented monotone maps on sets of words. Maps are
extensional, so composition is strictly associative. An effective
presentation uses a finite list of sufficient requests.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset

abbrev WS := Finset Word
abbrev Base := Finset (Word × WS)

def runBase (g : Base) (U : WS) : WS := (g.filter (fun z => z.2 ⊆ U)).image Prod.fst
theorem mem_run {g : Base} {U : WS} {w : Word} :
    w ∈ runBase g U ↔ ∃ V, (w,V) ∈ g ∧ V ⊆ U := by
  simp only [runBase,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,S⟩,⟨t,e⟩,rfl⟩; exact ⟨_,t,e⟩
  · rintro ⟨V,h,e⟩; exact ⟨(w,V),⟨h,e⟩,rfl⟩

theorem runBase_mono (g : Base) : Monotone (runBase g) := by
  intro U V le w h
  obtain ⟨A,a,t⟩ := mem_run.mp h
  exact mem_run.mpr ⟨_,a,t.trans le⟩

structure Pull where
  act : WS → WS
  presentation : ∃ g, runBase g = act

namespace Pull

instance : CoeFun Pull (fun _ => WS → WS) where coe := act

theorem inj : Function.Injective act := by
  rintro ⟨a,f⟩ ⟨b,g⟩ t
  dsimp at t; subst a; rfl

@[ext] theorem ext {F G : Pull} (h : ∀ U, F U = G U) : F = G := inj (funext h)

def ofBase (g : Base) : Pull := ⟨runBase g,g,rfl⟩

theorem ofBase_surj : Function.Surjective ofBase :=
  fun F => let ⟨g,h⟩ := F.presentation; ⟨g,inj h⟩

theorem mono (F : Pull) : Monotone F.act := by
  obtain ⟨g,h⟩ := F.presentation
  rw [← h]
  exact runBase_mono g

instance : PartialOrder Pull := PartialOrder.lift act inj
instance : Inhabited Pull := ⟨ofBase ∅⟩

theorem le_iff {F G : Pull} : F ≤ G ↔ ∀ U, F U ⊆ G U := Iff.rfl

theorem base_le {g : Base} {F : Pull} :
    ofBase g ≤ F ↔ All g (fun a => a.1 ∈ F a.2) := by
  constructor
  · intro e a h; exact le_iff.mp e _ (mem_run.mpr ⟨_,h,Finset.Subset.refl _⟩)
  · intro e U x hx
    obtain ⟨V,v,t⟩ := mem_run.mp hx
    exact F.mono t (show x ∈ F V from e (x,V) v)

theorem numEx (F : Pull) : ∃ n, ofBase (readN n) = F := by
  obtain ⟨g,rfl⟩ := ofBase_surj F
  exact ⟨num g, by rw [D.read_num]⟩

def index (F : Pull) := Nat.find (numEx F)

theorem index_spec (F : Pull) : ofBase (readN (index F)) = F := Nat.find_spec (numEx F)

end Pull

variable {I : Type} [D I] {F G J : Pull} {U T S : WS} {w v : Word} {r s t : ℕ}

@[fun_prop] theorem C.runBaseC {g : I → Base} {u : I → WS} (hg : C g) (hu : C u) :
    C fun i => runBase (g i) (u i) := by unfold runBase; fun_prop

namespace Pull

theorem indexC : C (fun g => index (ofBase g)) := by
  refine C.findN (p:=fun g n => ofBase (readN n) = ofBase g) ?_ (fun g => numEx (ofBase g))
  have a : C fun z : Base × ℕ =>
      All (readN (X:=Base) z.2) (fun q => q.1 ∈ runBase z.1 q.2) ∧
      All z.1 (fun q => q.1 ∈ runBase (readN z.2) q.2) := by fun_prop
  exact a.of_eq (fun z => propext (by dsimp only; rw [le_antisymm_iff,base_le,base_le]; rfl))

instance dPull : D Pull where
  num := index
  readN n := ofBase (readN n)
  read_num := index_spec
  norm := indexC.run

def basis (F : Pull) : Base := readN (num F)

@[simp] theorem of_basis (F : Pull) : ofBase F.basis = F := index_spec F

theorem act_basis (F : Pull) (U : WS) : runBase F.basis U = F U :=
  congrArg (fun L : Pull => L U) (of_basis F)

theorem mem_act : w ∈ F U ↔ ∃ V, (w,V) ∈ F.basis ∧ V ⊆ U := by
  rw [← act_basis F U,mem_run]

theorem below : F ≤ G ↔ All F.basis (fun a => a.1 ∈ G a.2) := by
  rw [← base_le,of_basis]

end Pull

@[fun_prop] theorem C.ofBaseC : C Pull.ofBase := by unfold C; exact Pull.indexC.run
@[fun_prop] theorem C.basisC : C Pull.basis :=
  C.readC.comp C.numC

@[fun_prop] theorem C.actC {f : I → Pull} {u : I → WS} (hf : C f) (hu : C u) :
    C fun i => f i (u i) :=
  (runBaseC (basisC.comp hf) hu).of_eq (fun _ => Pull.act_basis _ _)

@[fun_prop] theorem C.pullLe {f g : I → Pull} (hf : C f) (hg : C g) :
    C fun i => f i ≤ g i := by
  have e : C fun i => All (f i).basis (fun q => q.1 ∈ g i q.2) := by fun_prop
  exact e.of_eq (by simp [Pull.below])
namespace Pull

/-- Package a family of tests on the subsets of T as a monotone map. -/
def pack (T : WS) (f : WS → WS) := ofBase <|
  T.powerset.biUnion (fun U => (f U).image (fun w => (w,U)))

theorem mem_pack {f : WS → WS} : w ∈ pack T f U ↔
    ∃ V, V ⊆ T ∧ V ⊆ U ∧ w ∈ f V := by
  unfold pack ofBase
  simp only [mem_run,Finset.mem_biUnion,Finset.mem_image,Finset.mem_powerset,Prod.mk.injEq]
  constructor
  · rintro ⟨V,⟨u,t,a,h,rfl,rfl⟩,p⟩
    exact ⟨_,t,p,h⟩
  · rintro ⟨V,s,t,h⟩
    exact ⟨V,⟨V,s,w,h,rfl,rfl⟩,t⟩

theorem pack_apply {f : WS → WS} (m : Monotone f) (U : WS) :
    pack T f U = f (U ∩ T) := by
  ext w
  rw [mem_pack]
  exact ⟨fun ⟨_,s,t,h⟩ => m (Finset.subset_inter t s) h,
    fun h => ⟨_,Finset.inter_subset_right,Finset.inter_subset_left,h⟩⟩

def dom (F : Pull) := F.basis.biUnion Prod.snd

theorem restrict (F : Pull) (U : WS) : F (U ∩ F.dom) = F U := by
  apply Finset.Subset.antisymm (F.mono Finset.inter_subset_left)
  intro a h
  obtain ⟨V,t,v⟩ := mem_act.mp h
  exact mem_act.mpr ⟨V,t,Finset.subset_inter v
    (fun x hx => Finset.mem_biUnion.mpr ⟨(a,V),t,hx⟩)⟩

def comp (F G : Pull) : Pull := pack G.dom (fun U => F (G U))

@[simp] theorem comp_apply (F G : Pull) (U : WS) : F.comp G U = F (G U) := by
  rw [comp,pack_apply (f:=fun U => F (G U)) (F.mono.comp G.mono),restrict]

theorem assoc (F G J : Pull) : (F.comp G).comp J = F.comp (G.comp J) := by
  ext U w; simp

theorem comp_mono {F' G' : Pull} (p : F ≤ F') (q : G ≤ G') :
    F.comp G ≤ F'.comp G' := by
  intro U
  rw [comp_apply,comp_apply]
  exact (F'.mono (le_iff.mp q _)).trans' (le_iff.mp p _)

end Pull

@[fun_prop] theorem C.pack {T : I → WS} {f : I → WS → WS} (hT : C T)
    (hf : C fun z : I × WS => f z.1 z.2) :
    C fun i => Pull.pack (T i) (f i) := by unfold Pull.pack; fun_prop

@[fun_prop] theorem C.dom : C Pull.dom := by unfold Pull.dom; fun_prop

@[fun_prop] theorem C.pullComp {f g : I → Pull} (hf : C f) (hg : C g) :
    C fun i => (f i).comp (g i) := by unfold Pull.comp; fun_prop
def Cone (t : ℕ) (w : Word) := (W t).filter fun v => v.take w.length = w

@[simp] theorem cone_mem : v ∈ Cone t w ↔ v ∈ W t ∧ v.take w.length = w := Finset.mem_filter
theorem cone_sub (t : ℕ) (w : Word) : Cone t w ⊆ W t := Finset.filter_subset _ _

theorem cone_prefix {x : Word} (h : v ∈ Cone s w) (a : x ∈ Cone t v) : x ∈ Cone t w := by
  obtain ⟨_,e⟩ := cone_mem.mp h
  have l : w.length ≤ v.length := by
    have := congrArg List.length e
    rw [List.length_take] at this; omega
  obtain ⟨hx,g⟩ := cone_mem.mp a
  apply cone_mem.mpr
  refine ⟨hx,?_⟩
  calc
    _ = (x.take v.length).take w.length := by rw [List.take_take,min_eq_left l]
    _ = w := by rw [g,e]

theorem cone_prefix_of (hv : v ∈ Cone s w) :
    Cone t v ⊆ Cone t w := fun _ h => cone_prefix hv h

theorem cone_root (hv : v ∈ Cone t w) (hw : w ∈ W r) : v.take r = w := by
  simpa only [W_len hw] using (cone_mem.mp hv).2

theorem cone_unique {a : Word} (hw : w ∈ W r) (ha : a ∈ W r)
    (p : v ∈ Cone t w) (q : v ∈ Cone t a) : w = a :=
  (cone_root p hw).symm.trans (cone_root q ha)

theorem cone_of (hv : v ∈ W t) (le : r ≤ t) : v ∈ Cone t (v.take r) := by
  exact cone_mem.mpr ⟨hv, by rw [List.length_take,W_len hv,min_eq_left le]⟩

@[fun_prop] theorem C.cone {m : I → ℕ} {f : I → Word} (hm : C m) (hf : C f) :
    C fun i => Cone (m i) (f i) := by unfold Cone; fun_prop

structure Local (r t : ℕ) (F : Pull) : Prop where
  sub : ∀ U, F U ⊆ W r
  empty : F ∅ = ∅
  cut : ∀ ⦃w U⦄, w ∈ F U → w ∈ F (U ∩ Cone t w)

theorem local_iff : Local r t F ↔ F ∅ = ∅ ∧
    All F.basis (fun q => q.1 ∈ W r ∧ q.1 ∈ F (q.2 ∩ Cone t q.1)) := by
  constructor
  · intro h
    refine ⟨h.empty,fun a ha => ?_⟩
    have e : a.1 ∈ F a.2 := Pull.mem_act.mpr ⟨_,ha,Finset.Subset.refl _⟩
    exact ⟨h.sub _ e,h.cut e⟩
  · rintro ⟨h,g⟩
    refine ⟨?_,h,?_⟩
    · intro U w hw
      obtain ⟨v,a,_⟩ := Pull.mem_act.mp hw
      exact (g _ a).1
    · intro w U hw
      obtain ⟨v,a,b⟩ := Pull.mem_act.mp hw
      exact F.mono (Finset.inter_subset_inter b (Finset.Subset.refl _)) (g _ a).2

@[fun_prop] theorem C.localC {n m : I → ℕ} {f : I → Pull} (hn : C n) (hm : C m) (hf : C f) :
    C fun i => Local (n i) (m i) (f i) := by
  simp_rw [local_iff]; fun_prop

theorem Local.push (l : Local r t F) (h : w ∈ F U) (e : U ∩ Cone t w ⊆ S) :
    w ∈ F S := F.mono e (l.cut h)

theorem Local.restrict (l : Local r t F) (U) : F (U ∩ W t) = F U := by
  apply Finset.Subset.antisymm (F.mono Finset.inter_subset_left)
  exact fun _ h => l.push h (Finset.inter_subset_inter (Finset.Subset.refl _) (cone_sub t _))

theorem Local.comp (hf : Local r s F) (hg : Local s t G) : Local r t (F.comp G) := by
  refine ⟨fun U => by rw [Pull.comp_apply]; exact hf.sub _,by simp [hg.empty,hf.empty],?_⟩
  intro w U h
  rw [Pull.comp_apply] at h ⊢
  apply hf.push h
  intro v hv
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
  exact hg.push a (Finset.inter_subset_inter (Finset.Subset.refl _) (cone_prefix_of b))
/-- Truncate any monotone predicate to the relevant cones. -/
def build (r t : ℕ) (p : Word → WS → Prop) : Pull :=
  Pull.pack (W t) (fun U => (W r).filter (fun w => p w (U ∩ Cone t w)))

theorem mem_build {p : Word → WS → Prop}
    (hm : ∀ w ∈ W r, ∀ S T : WS, S ⊆ T → p w S → p w T) :
    w ∈ build r t p U ↔ w ∈ W r ∧ p w (U ∩ Cone t w) := by
  rw [build, Pull.mem_pack]
  constructor
  · rintro ⟨S,_,e,h⟩
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact ⟨a,hm _ a _ _ (Finset.inter_subset_inter e (Finset.Subset.refl _)) b⟩
  · rintro ⟨a,b⟩
    exact ⟨_,(Finset.inter_subset_right.trans (cone_sub t w)),Finset.inter_subset_left,
      Finset.mem_filter.mpr ⟨a,by simpa [Finset.inter_assoc] using b⟩⟩

theorem local_build {p : Word → WS → Prop}
    (hm : ∀ w ∈ W r, ∀ S T : WS, S ⊆ T → p w S → p w T)
    (he : ∀ w ∈ W r, ¬p w ∅) : Local r t (build r t p) := by
  constructor
  · exact fun _ _ h => ((mem_build hm).mp h).1
  · ext w
    simp only [mem_build hm,Finset.empty_inter,Finset.notMem_empty,iff_false,not_and]
    exact he _
  · intro w U h
    rwa [mem_build hm,Finset.inter_assoc,Finset.inter_self,← mem_build hm]

@[fun_prop] theorem C.buildC {n m : I → ℕ} {p : I → Word → WS → Prop} (hn : C n) (hm : C m)
    (hp : C fun z : I × Word × WS => p z.1 z.2.1 z.2.2) :
    C fun i => build (n i) (m i) (p i) := by unfold build; fun_prop

end Yates

end

end

/-! ## File Yates/Cover.lean -/

section

/-!
# Covering numbers and composition

Lower bounds for covering numbers are stated without infinities.
Cover F w k S means that k or fewer requests rejected by F at w
suffice to cover S. This definition permits arbitrary sets of words,
but the witnesses may be taken to consist of subsets of S.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset

def Cover (F : Pull) (w : Word) (k : ℕ) (S : WS) :=
  ∃ C : Finset WS, C.card ≤ k ∧ (∀ U ∈ C, w ∉ F U) ∧ S ⊆ C.biUnion id

def Thick (F : Pull) (w : Word) (k : ℕ) (S : WS) :=
  ∀ m < k, ¬Cover F w m S

def Norm (r t : ℕ) (F : Pull) (k : ℕ) :=
  ∀ w ∈ W r, Thick F w k (Cone t w)

def Co (t : ℕ) (F : Pull) (w : Word) (k : ℕ) (S : WS) :=
  Cover F w k (Cone t w \ S)

variable {F G : Pull} {w u v : Word} {r s t j k l : ℕ} {U S T : WS} {I : Type} [D I]

theorem cover_iff :
    Cover F w k S ↔ Ex S.powerset.powerset (fun A =>
      A.card ≤ k ∧ All A (fun U => w ∉ F U) ∧ S ⊆ A.biUnion id) := by
  constructor
  · rintro ⟨A,e,a,t⟩
    refine ⟨A.image (fun x => x ∩ S),Finset.mem_powerset.mpr ?_,
      Finset.card_image_le.trans e,?_,?_⟩
    · intro x hx
      obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · intro x hx b
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hx
      exact a _ hV (F.mono Finset.inter_subset_left b)
    · intro x hx
      obtain ⟨V,hV,b⟩ := Finset.mem_biUnion.mp (t hx)
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hV,Finset.mem_inter.mpr ⟨b,hx⟩⟩
  · rintro ⟨A,_,h⟩
    exact ⟨_,h⟩

@[fun_prop] theorem C.cover {f : I → Pull} {u : I → Word} {n : I → ℕ} {s : I → WS}
    (hf : C f) (hu : C u) (hn : C n) (hs : C s) :
    C fun i => Cover (f i) (u i) (n i) (s i) := by
  simp_rw [cover_iff]; fun_prop

@[fun_prop] theorem C.thick {f : I → Pull} {u : I → Word} {n : I → ℕ} {s : I → WS}
    (hf : C f) (hu : C u) (hn : C n) (hs : C s) :
    C fun i => Thick (f i) (u i) (n i) (s i) := by
  change C fun i => AllLT (n i) (fun m => ¬Cover (f i) (u i) m (s i))
  fun_prop

@[fun_prop] theorem C.normC {n m : I → ℕ} {f : I → Pull} {k : I → ℕ}
    (hn : C n) (hm : C m) (hf : C f) (hk : C k) :
    C fun i => Norm (n i) (m i) (f i) (k i) := by
  change C fun i => All (W (n i)) (fun w => Thick (f i) w (k i) (Cone (m i) w))
  fun_prop

@[fun_prop] theorem C.coC {t : I → ℕ} {f : I → Pull} {u : I → Word}
    {n : I → ℕ} {s : I → WS} (ht : C t)
    (hf : C f) (hu : C u) (hn : C n) (hs : C s) :
    C fun i => Co (t i) (f i) (u i) (n i) (s i) := by unfold Co; fun_prop

namespace Cover

theorem empty (F : Pull) (w : Word) (k : ℕ) : Cover F w k ∅ :=
  ⟨∅,by simp⟩

theorem one (h : w ∉ F S) : Cover F w 1 S := ⟨{S},by simp [h]⟩

theorem mono (h : Cover F w k S) (e : k ≤ l) (a : T ⊆ S) : Cover F w l T := by
  obtain ⟨A,r,p,q⟩ := h
  exact ⟨A,r.trans e,p,a.trans q⟩

theorem weaken (h : Cover F w k S) (a : G ≤ F) : Cover G w k S := by
  obtain ⟨A,r,p,q⟩ := h
  exact ⟨A,r,fun U e v => p _ e (Pull.le_iff.mp a _ v),q⟩

theorem union (a : Cover F w k S) (b : Cover F w l T) : Cover F w (k+l) (S ∪ T) := by
  obtain ⟨A,ka,pa,sa⟩ := a
  obtain ⟨B,kb,pb,sb⟩ := b
  refine ⟨A ∪ B, (Finset.card_union_le _ _).trans (Nat.add_le_add ka kb),?_,?_⟩
  · intro U h
    exact (Finset.mem_union.mp h).elim (pa _) (pb _)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨V,hV,u⟩ := Finset.mem_biUnion.mp (sa hx)
      exact Finset.mem_biUnion.mpr ⟨V,Finset.mem_union_left _ hV,u⟩
    · obtain ⟨V,hV,u⟩ := Finset.mem_biUnion.mp (sb hx)
      exact Finset.mem_biUnion.mpr ⟨V,Finset.mem_union_right _ hV,u⟩

theorem by_sets {X : Type} (A : Finset X) (f : X → WS) (small : ∀ x ∈ A, w ∉ F (f x))
    (e : ∀ v ∈ S, ∃ x ∈ A, v ∈ f x) : Cover F w A.card S := by
  refine ⟨A.image f, Finset.card_image_le,?_,?_⟩
  · intro U h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact small _ hx
  · intro v hv
    obtain ⟨x,hx,t⟩ := e _ hv
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem f hx,t⟩

theorem combine {X : Type} (A : Finset X) (f : X → WS) (h : ∀ i ∈ A, Cover F w k (f i))
    (e : ∀ v ∈ S, ∃ i ∈ A, v ∈ f i) : Cover F w (A.card*k) S := by
  classical
  suffices Cover F w (A.card*k) (A.biUnion f) from
    this.mono le_rfl (fun v hv => Finset.mem_biUnion.mpr (e v hv))
  clear e
  induction A using Finset.induction_on with
  | empty => simp [empty]
  | @insert i A hi ih =>
    rw [Finset.card_insert_of_notMem hi,add_mul,one_mul,Finset.biUnion_insert,
      Finset.union_comm]
    exact (ih fun j hj => h j (Finset.mem_insert_of_mem hj)).union (h i (Finset.mem_insert_self _ _))

end Cover

theorem not_thick : ¬ Thick F w k S ↔ ∃ m < k, Cover F w m S := by simp [Thick]

theorem Thick.mono (h : Thick F w k S) (a : l ≤ k) (s : S ⊆ T) : Thick F w l T :=
  fun m hm e => h m (hm.trans_le a) (e.mono le_rfl s)

theorem Thick.pos (h : Thick F w k S) (hk : 1 < k) : w ∈ F S :=
  by_contra fun a => h 1 hk (Cover.one a)

theorem Thick.ne (h : Thick F w k S) (hk : 0 < k) : S.Nonempty := by
  by_contra! t
  exact h 0 hk ((Finset.not_nonempty_iff_eq_empty.mp t).symm ▸ Cover.empty F w 0)

theorem Thick.some {X : Type} (h : Thick F w k S) (A : Finset X) (f : X → WS)
    (e : ∀ v ∈ S, ∃ i ∈ A, v ∈ f i) (a : A.card*l < k) :
    ∃ i ∈ A, Thick F w l (f i) := by
  by_contra! q
  refine h _ a (Cover.combine A f ?_ e)
  intro i hi
  obtain ⟨m,b,r⟩ := not_thick.mp (q i hi)
  exact r.mono b.le (Finset.Subset.refl _)

theorem Norm.mono (h : Norm r t F k) (e : l ≤ k) : Norm r t F l :=
  fun _ hw => (h _ hw).mono e (Finset.Subset.refl _)

theorem Norm.full (h : Norm r t F k) (e : 1 < k) (hw : w ∈ W r) : w ∈ F (W t) :=
  F.mono (cone_sub t w) ((h _ hw).pos e)

theorem Co.full (t : ℕ) (F : Pull) (w : Word) (k : ℕ) : Co t F w k (W t) := by
  unfold Co
  rw [Finset.sdiff_eq_empty_iff_subset.mpr (cone_sub t w)]
  exact Cover.empty _ _ _

theorem Co.mono (h : Co t F w k S) (a : k ≤ l) (e : S ⊆ T) : Co t F w l T :=
  Cover.mono h a (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) e)

theorem Co.push (h : Co t F w k S) (e : S ∩ Cone t w ⊆ T) : Co t F w k T := by
  refine Cover.mono h le_rfl ?_
  intro v hv
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hv
  exact Finset.mem_sdiff.mpr ⟨a,fun p => b (e (Finset.mem_inter.mpr ⟨p,a⟩))⟩

theorem Co.inter (h : Co t F w k S) (a : Co t F w l T) : Co t F w (k+l) (S ∩ T) := by
  refine Cover.mono (Cover.union h a) le_rfl ?_
  intro v hv
  simp only [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union] at hv ⊢
  by_cases hs : v ∈ S
  · exact .inr ⟨hv.1,fun ht => hv.2 ⟨hs,ht⟩⟩
  · exact .inl ⟨hv.1,hs⟩

theorem Co.pos (h : Co t G w k S) (a : F ≤ G)
    (b : Thick F w l (Cone t w)) (c : k+1 < l) : w ∈ F S := by
  by_contra e
  refine b _ c (((Cover.weaken h a).union (Cover.one e)).mono le_rfl ?_)
  intro v hv
  by_cases p : v ∈ S
  · exact Finset.mem_union_right _ p
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,p⟩)
theorem Norm.comp (h : Norm r s F k) (g : Norm s t G k) : Norm r t (F.comp G) k := by
  intro w hw m em c
  obtain ⟨A,ha,hb,hc⟩ := c
  apply h _ hw A.card (ha.trans_lt em)
  refine Cover.by_sets A G.act (fun U h => ?_) ?_
  · simpa using hb U h
  intro v hv
  by_contra! a
  apply g _ (cone_mem.mp hv).1 A.card (ha.trans_lt em)
  exact ⟨A,le_rfl,a,(cone_prefix_of hv).trans hc⟩

def guardSet (r t : ℕ) (F : Pull) (k : ℕ) (S : WS) :=
  (W r).filter (fun w => Co t F w k S)

theorem Co.comp (h : Co t (F.comp G) w k S) (s : ℕ) :
    Co s F w k (guardSet s t G k S) := by
  obtain ⟨A,a,b,c⟩ := h
  refine Cover.mono (Cover.by_sets (S:=Cone s w \ guardSet s t G k S) A G.act
    (fun U h => by simpa using b U h) ?_) a (Finset.Subset.refl _)
  intro v hv
  obtain ⟨hv,e⟩ := Finset.mem_sdiff.mp hv
  by_contra! p
  apply e
  refine Finset.mem_filter.mpr ⟨(cone_mem.mp hv).1,A,a,p,?_⟩
  exact (Finset.sdiff_subset_sdiff (cone_prefix_of hv) (Finset.Subset.refl _)).trans c

theorem Co.iInter {X : Type} (A : Finset X) (f : X → WS)
    (a : ∀ i ∈ A, Co t F w k (f i))
    (e : ∀ v ∈ Cone t w, (∀ i ∈ A, v ∈ f i) → v ∈ U) : Co t F w (A.card*k) U := by
  refine Cover.combine A (fun i => Cone t w \ f i) a ?_
  intro v hv
  obtain ⟨hv,p⟩ := Finset.mem_sdiff.mp hv
  have b := mt (e v hv) p
  push_neg at b
  obtain ⟨i,hi,g⟩ := b
  exact ⟨i,hi,Finset.mem_sdiff.mpr ⟨hv,g⟩⟩

def guardPull (r t : ℕ) (F : Pull) (k : ℕ) :=
  build r t (fun w S => Co t F w k S)

theorem mem_guard : w ∈ guardPull r t F k U ↔ w ∈ W r ∧ Co t F w k U := by
  rw [guardPull, mem_build (p:=fun w S => Co t F w k S) (fun _ _ _ _ e a => Co.mono a le_rfl e)]
  exact and_congr Iff.rfl ⟨fun a => a.mono le_rfl Finset.inter_subset_left,
    fun a => a.push (Finset.Subset.refl _)⟩

theorem guard_local (h : Norm r t F l) (e : k < l) : Local r t (guardPull r t F k) := by
  unfold guardPull
  refine local_build (fun _ _ _ _ s a => Co.mono a le_rfl s) ?_
  intro w hw a
  apply h _ hw k e
  simpa [Co] using a

theorem guard_le (h : Norm r t G l) (e : k+1 < l) (a : G ≤ F) :
    guardPull r t F k ≤ G := by
  intro U w hw
  obtain ⟨hw,t⟩ := mem_guard.mp hw
  exact t.pos a (h _ hw) e

/-- Restrict all requests to local reservoirs, moving the threshold. -/
def narrow (r t : ℕ) (F : Pull) (S : Word → WS) (e : ℕ) :=
  build r t (fun w U => Thick F w e (S w ∩ U))

variable {D : Word → WS} {e : ℕ}

theorem mem_narrow : w ∈ narrow r t F D e U ↔
    w ∈ W r ∧ Thick F w e (D w ∩ (U ∩ Cone t w)) := by
  exact mem_build (p:=fun w U => Thick F w e (D w ∩ U))
    (fun _ _ _ _ j h => h.mono le_rfl (Finset.inter_subset_inter (Finset.Subset.refl _) j))

theorem narrow_local (p : 1 < e) : Local r t (narrow r t F D e) := by
  refine local_build
    (fun _ _ _ _ j h => h.mono le_rfl (Finset.inter_subset_inter (Finset.Subset.refl _) j)) ?_
  intro w hw h
  exact h 0 (by omega) (by simp [Cover.empty])

theorem narrow_le (p : 1 < e) : narrow r t F D e ≤ F := by
  intro U w h
  obtain ⟨_,v⟩ := mem_narrow.mp h
  exact F.mono (Finset.inter_subset_right.trans Finset.inter_subset_left) (v.pos p)

theorem narrow_norm (sub : ∀ w ∈ W r, D w ⊆ Cone t w)
    (p : 1 < e) (h : ∀ w ∈ W r, Thick F w ((e-1)*k) (D w)) :
    Norm r t (narrow r t F D e) k := by
  intro w hw m hm a
  obtain ⟨A,b,c,d⟩ := a
  refine h w hw (A.card*(e-1)) ?_ (Cover.combine A
    (fun U => D w ∩ (U ∩ Cone t w)) ?_ ?_)
  · rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (b.trans_lt hm) (by omega)
  · intro U hu
    have a : ¬Thick F w e (D w ∩ (U ∩ Cone t w)) :=
      fun v => c _ hu (mem_narrow.mpr ⟨hw,v⟩)
    obtain ⟨l,hl,cc⟩ := not_thick.mp a
    exact cc.mono (by omega) (Finset.Subset.refl _)
  · intro v hv
    have t := sub w hw hv
    obtain ⟨U,hU,a⟩ := Finset.mem_biUnion.mp (d t)
    exact ⟨U,hU,Finset.mem_inter.mpr ⟨hv,Finset.mem_inter.mpr ⟨a,t⟩⟩⟩

end Yates

end

end

/-! ## File Yates/Guides.lean -/

section

/-!
# Designated directions

Each guide consists of a table and the cutoff used when it was
admitted. On arbitrary histories it is enabled if its prefix differs
from the prefixes of all earlier guides at that cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset Pull.dPull

structure Club where
  size : ℕ
  program : ℕ → Table
  cut : ℕ → ℕ

theorem C.all_fixed {I : Type} [D I] (n : ℕ) {p : I → ℕ → Prop}
    (h : ∀ i < n, C (fun x => p x i)) : C fun x => ∀ i < n, p x i := by
  induction n with
  | zero => exact (C.const True).of_eq (by simp)
  | succ n ih =>
    exact ((ih fun i hi => h i (by omega)).and (h n (by omega))).of_eq
      (fun _ => propext Nat.forall_lt_succ_right.symm)

theorem C.any_fixed {I : Type} [D I] (n : ℕ) {p : I → ℕ → Prop}
    (h : ∀ i < n, C (fun x => p x i)) : C fun x => ∃ i < n, p x i :=
  (C.all_fixed n (p:=fun x i => ¬p x i) (fun i hi => (h i hi).not)).not.of_eq (by simp)

namespace Club

def nil : Club := ⟨0,fun _ => default,fun _ => 0⟩
def add (a : Club) (p : Table) (l : ℕ) : Club :=
  ⟨a.size+1,fun i => if i = a.size then p else a.program i,
    fun i => if i = a.size then l else a.cut i⟩

def dir (a : Club) (i : ℕ) := (a.program i).bits
def Ready (a : Club) (n : ℕ) :=
  ∀ i < a.size, a.cut i ≤ n ∧ ∀ j ≤ i, (a.dir j).bound (a.cut i) ≤ n

def Seen (a : Club) (n l : ℕ) :=
  l ≤ n ∧ ∀ i < a.size, (a.dir i).bound l ≤ n

def Enabled (a : Club) (i : ℕ) (h : Word) :=
  ∀ j < i, (a.dir i).segment h (a.cut i) ≠ (a.dir j).segment h (a.cut i)

def MatchAt (p : Table) (h w : Word) :=
  AllLT (h.length+1) (fun l => IfP (p.bound l ≤ h.length)
    ((addr h w).take l = p.segment h l))

def Special (a : Club) (i : ℕ) (h w : Word) :=
  i < a.size ∧ a.Enabled i h ∧ MatchAt (a.dir i) h w

def Ordinary (a : Club) (h w : Word) := ∀ i < a.size, ¬a.Special i h w

def Separate (a : Club) (x : RealN) (l : ℕ) :=
  ∀ i < a.size, ∀ j < a.size, i ≠ j →
    pref ((a.dir i).eval x) l ≠ pref ((a.dir j).eval x) l

variable {a : Club} {p : Table} {m n i j k l : ℕ}
    {h w v : Word} {x y : RealN} {I : Type} [D I]

theorem cEnabled (a : Club) (i : ℕ) : C (a.Enabled i) := by
  unfold Enabled; apply C.all_fixed; intro; intro; fun_prop

attribute [fun_prop] cEnabled

@[fun_prop] theorem cMatch (p : Table) {h w : I → Word} (hh : C h) (hw : C w) :
    C fun j => MatchAt p (h j) (w j) := by unfold MatchAt; fun_prop

@[fun_prop] theorem cSp (a : Club) (i : ℕ) {h w : I → Word} (hh : C h) (hw : C w) :
    C fun j => a.Special i (h j) (w j) := by unfold Special; fun_prop

@[fun_prop] theorem cOrd (a : Club) {h w : I → Word} (hh : C h) (hw : C w) :
    C fun j => a.Ordinary (h j) (w j) := by
  unfold Ordinary; apply C.all_fixed; intro; intro; fun_prop

@[simp] theorem size_add (a : Club) (p : Table) (l : ℕ) : (a.add p l).size = a.size+1 := rfl

@[simp] theorem dir_add (a : Club) (p : Table) (l : ℕ) : (a.add p l).dir a.size = p.bits := by
  simp [dir,add]

theorem dir_old (e : i < a.size) : (a.add p l).dir i = a.dir i := by simp [dir,add,e.ne]
@[simp] theorem cut_add (a : Club) (p : Table) (l : ℕ) : (a.add p l).cut a.size = l := by
  simp [add]

theorem cut_old (e : i < a.size) : (a.add p l).cut i = a.cut i := by simp [add,e.ne]

theorem old_iff (e : i < a.size) :
    (a.add p l).Special i h w ↔ a.Special i h w := by
  unfold Special Enabled
  simp only [size_add, show i < a.size+1 by omega, e, true_and, dir_old e, cut_old e]
  exact and_congr (forall_congr' fun j => forall_congr' fun h => by rw [dir_old (h.trans e)]) Iff.rfl

theorem Ready.mono (h : a.Ready n) (e : n ≤ m) : a.Ready m :=
  fun i hi => ⟨(h i hi).1.trans e,fun j hj => ((h i hi).2 j hj).trans e⟩

theorem Seen.mono (h : a.Seen n l) (e : n ≤ m) : a.Seen m l :=
  ⟨h.1.trans e,fun i hi => (h.2 i hi).trans e⟩

theorem seen_soon (a : Club) (l : ℕ) : ∃ n, a.Seen n l := by
  refine ⟨max l ((Finset.range a.size).sup fun i => (a.dir i).bound l),
    le_max_left _ _,fun i hi => ?_⟩
  exact (Finset.le_sup (f:=fun j => (a.dir j).bound l) (Finset.mem_range.mpr hi)).trans
    (le_max_right _ _)

theorem Ready.add (h : a.Ready n) (e : a.Seen n l) (v : p.bits.bound l ≤ n) :
    (a.add p l).Ready n := by
  intro i hi
  rw [size_add] at hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
  · rw [cut_add]
    refine ⟨e.1,fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl|hj
    · rw [dir_add]; exact v
    · rw [dir_old hj]; exact e.2 _ hj
  · rw [cut_old hi]
    refine ⟨(h i hi).1,fun j hj => ?_⟩
    rw [dir_old (hj.trans_lt hi)]
    exact (h i hi).2 j hj

theorem segment_take {p : Table} (k : p.bound l ≤ m) (e : m ≤ h.length) :
    p.segment (h.take m) l = p.segment h l := by
  rw [← pref_pad_of_le e,p.segment_pref _ k]
  exact (by rw [← p.segment_pref _ (k.trans e),pref_pad])

theorem Special.segment (s : a.Special i h w) (k : l ≤ h.length)
    (t : (a.dir i).bound l ≤ h.length) : (addr h w).take l = (a.dir i).segment h l :=
  s.2.2 _ (Nat.lt_succ_of_le k) t

theorem Special.unique (r : a.Ready h.length) (s : a.Special i h w) (t : a.Special j h w) :
    i = j := by
  rcases lt_trichotomy i j with ij|e|ji
  · have b := r _ t.1
    exact (t.2.1 i ij ((t.segment b.1 (b.2 _ le_rfl)).symm.trans
      (s.segment b.1 (b.2 i ij.le)))).elim
  · exact e
  · have b := r _ s.1
    exact (s.2.1 j ji ((s.segment b.1 (b.2 _ le_rfl)).symm.trans
      (t.segment b.1 (b.2 j ji.le)))).elim

theorem Special.take (s : a.Special i h w) (r : a.Ready m)
    (hh : h ∈ H n) (hw : w ∈ V h) (e : m ≤ n) : a.Special i (h.take m) (w.take m) := by
  have le : m ≤ h.length := by rwa [H_len hh]
  have l : (h.take m).length = m := by rw [List.length_take,min_eq_left le]
  refine ⟨s.1,?_,?_⟩
  · intro j hj
    rw [segment_take ((r _ s.1).2 i le_rfl) le,segment_take ((r _ s.1).2 j hj.le) le]
    exact s.2.1 j hj
  · intro k hk tk
    rw [l] at hk tk
    rw [addr_take_eq hh hw e,List.take_take,min_eq_left (by omega : k ≤ m),segment_take tk le]
    exact s.segment (by omega) (tk.trans le)

theorem Ordinary.desc (o : a.Ordinary (h.take m) (w.take m)) (r : a.Ready m)
    (hh : h ∈ H n) (hw : w ∈ V h) (e : m ≤ n) : a.Ordinary h w :=
  fun i hi s => o i hi (s.take r hh hw e)

theorem ordinary_or (a : Club) (h w : Word) : a.Ordinary h w ∨ ∃ i, a.Special i h w := by
  by_cases e : a.Ordinary h w
  · exact .inl e
  · unfold Ordinary at e
    push_neg at e
    obtain ⟨i,_,t⟩ := e
    exact .inr ⟨i,t⟩

theorem Special.not_ord (s : a.Special i h w) : ¬ a.Ordinary h w := fun e => e _ s.1 s

theorem Special.track (h : a.Special i (pref x n) (pref y n)) (a' : Fits widths x)
    (hy : Path x y) (t : a.Seen n l) :
    pref (route x y) l = pref ((a.dir i).eval x) l := by
  have e := h.segment (l:=l) (by simpa using t.1) (by simpa using t.2 i h.1)
  rwa [← route_pref a' hy,take_pref _ t.1,Table.segment_pref _ _ (t.2 i h.1)] at e

theorem special_follow (r : a.Ready n) (hx : Fits widths x) (s : a.Separate x l)
    (e : a.cut i = l) (hi : i < a.size) :
    a.Special i (pref x n) (pref (follow x ((a.dir i).eval x)) n) := by
  have b := r i hi
  rw [e] at b
  refine ⟨hi,?_,?_⟩
  · intro j hj
    rw [e, Table.segment_pref _ _ (b.2 i le_rfl),Table.segment_pref _ _ (b.2 j hj.le)]
    exact s i hi j (hj.trans hi) hj.ne'
  · intro k hk t
    rw [len_pref] at hk t
    have d : Binary ((a.dir i).eval x) := Table.binary _ _
    rw [← route_pref hx (follow_path _ d),route_follow hx d,take_pref _ (Nat.le_of_lt_succ hk),
      Table.segment_pref _ _ t]

theorem Separate.mono (s : a.Separate x l) (e : l ≤ m) : a.Separate x m :=
  fun _ hi _ hj q r => s _ hi _ hj q (pref_mono r e)

theorem special_new (r : (a.add p l).Ready h.length)
    (s : (a.add p l).Special a.size h w) : a.Ordinary h w :=
  fun _ hi b => hi.ne (Special.unique r ((old_iff hi).mpr b) s)
end Club
end Yates

end

end

/-! ## File Yates/Blocks.lean -/

section

/-!
# States on finite intervals

A block stores all the histories allowed at its right endpoint.
Take a prefix to restrict to a specific left history.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset Pull.dPull

structure Bl where
  grade : ℕ
  L : Pull
  refs : List Pull
  E : WS

namespace Bl

abbrev Data := ℕ × Pull × List Pull × WS

def tuple (X : Bl) : Data := (X.grade,X.L,X.refs,X.E)
def fromData (z : Data) : Bl := ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩

instance dBl : D Bl where
  num X := num X.tuple
  readN n := fromData (readN n)
  read_num X := by rw [D.read_num]; rfl
  norm := D.norm (X:=Data)

instance : Inhabited Bl := ⟨⟨0,default,[],∅⟩⟩

variable {I : Type} [D I]
@[fun_prop] theorem tupleC : C tuple := by unfold C; exact D.norm (X:=Data)
@[fun_prop] theorem fromC : C fromData := by unfold C; exact D.norm (X:=Data)
@[fun_prop] theorem gradeC : C grade := tupleC.fst
@[fun_prop] theorem LC : C L := tupleC.snd.fst
@[fun_prop] theorem refsC : C refs := tupleC.snd.snd.fst
@[fun_prop] theorem allowedC : C E := tupleC.snd.snd.snd

@[fun_prop] theorem mkC {k : I → ℕ} {f : I → Pull} {l : I → List Pull} {e : I → WS}
    (hk : C k) (hf : C f) (hl : C l) (he : C e) : C fun i => Bl.mk (k i) (f i) (l i) (e i) :=
  fromC.comp (hk.pair (hf.pair (hl.pair he)))

def ref (X : Bl) (i : ℕ) := X.refs.getD i default

@[fun_prop] theorem refC {f : I → Bl} {n : I → ℕ} (hf : C f) (hn : C n) :
    C fun i => (f i).ref (n i) := by unfold ref; fun_prop

def comp (a : Club) (s : ℕ) (X Y : Bl) : Bl :=
  ⟨X.grade, X.L.comp Y.L, pref (fun i => (X.ref i).comp (Y.ref i)) a.size,
    Y.E.filter (fun u => u.take s ∈ X.E)⟩

@[fun_prop] theorem compC (a : Club) {s : I → ℕ} {f g : I → Bl}
    (hs : C s) (hf : C f) (hg : C g) : C fun i => comp a (s i) (f i) (g i) := by
  unfold comp; fun_prop

variable {a : Club} {r s t m n i j k : ℕ} {X Y Z : Bl} {h u v w : Word}

@[simp] theorem comp_grade : (comp a s X Y).grade = X.grade := rfl
@[simp] theorem comp_L : (comp a s X Y).L = X.L.comp Y.L := rfl
theorem comp_ref (hi : i < a.size) : (comp a s X Y).ref i = (X.ref i).comp (Y.ref i) :=
  getD_pref _ hi _
@[simp] theorem comp_E : h ∈ (comp a s X Y).E ↔ h ∈ Y.E ∧ h.take s ∈ X.E :=
  Finset.mem_filter

theorem comp_assoc (a : Club) (X Y Z : Bl) (e : s ≤ t) :
    comp a t (comp a s X Y) Z = comp a s X (comp a t Y Z) := by
  unfold comp
  simp only [Bl.mk.injEq, Pull.assoc, true_and]
  constructor
  · apply pref_eq.mpr
    intro i hi
    simp only [ref,getD_pref _ hi,Pull.assoc]
  · ext w; simp [List.take_take,min_eq_left e,and_assoc]

structure Below (a : Club) (X Y : Bl) : Prop where
  grade : X.grade ≤ Y.grade
  ord : X.L ≤ Y.L
  ref : ∀ i < a.size, X.ref i = Y.ref i
  ext : X.E ⊆ Y.E

@[refl] theorem Below.refl (a : Club) (X : Bl) : Below a X X :=
  ⟨le_rfl,le_rfl,fun _ _ => rfl,Finset.Subset.refl _⟩

theorem Below.trans (p : Below a X Y) (q : Below a Y Z) : Below a X Z :=
  ⟨p.grade.trans q.grade,p.ord.trans q.ord,fun i hi => (p.ref i hi).trans (q.ref i hi),
    p.ext.trans q.ext⟩

theorem Below.comp {X' Y' : Bl} (p : Below a X X') (q : Below a Y Y') (s : ℕ) :
    Below a (Bl.comp a s X Y) (Bl.comp a s X' Y') := by
  refine ⟨p.grade,Pull.comp_mono p.ord q.ord,fun i hi => ?_,?_⟩
  · rw [comp_ref hi,comp_ref hi,p.ref _ hi,q.ref _ hi]
  · intro w hw
    rw [comp_E] at hw ⊢
    exact ⟨q.ext hw.1,p.ext hw.2⟩

@[fun_prop] theorem belowC (a : Club) {f g : I → Bl} (hf : C f) (hg : C g) :
    C fun i => Below a (f i) (g i) := by
  have r : C fun z => ∀ i < a.size, (f z).ref i = (g z).ref i := by
    apply C.all_fixed; intro; intro; fun_prop
  have u : C fun z => (f z).grade ≤ (g z).grade ∧ (f z).L ≤ (g z).L ∧
    (∀ i < a.size, (f z).ref i = (g z).ref i) ∧ (f z).E ⊆ (g z).E := by
    refine C.and (by fun_prop) (C.and (by fun_prop) (C.and r (by fun_prop)))
  exact u.of_eq (fun _ => propext ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.grade,h.ord,h.ref,h.ext⟩⟩)

end Bl

attribute [local irreducible] Bl.dBl

open Club

variable {a : Club} {n r s t i j k m : ℕ} {X Y Z : Bl} {h u v w : Word}
    {S T U : WS} {I : Type} [D I]

/-- The type of a request is determined at the root (h,u); w is
the current descendant of u. -/
def Ask (a : Club) (t k : ℕ) (X : Bl) (h u w : Word) (U : WS) :=
  (a.Ordinary h u → w ∈ X.L U) ∧
  ∀ i < a.size, a.Special i h u → Co t (X.ref i) w k U

def Request (a : Club) (t k : ℕ) (X : Bl) (h : Word) (U : WS) :=
  ∀ w ∈ V h, Ask a t k X h w w U

def Solves (r : ℕ) (E : WS) (h : Word) (U : WS) :=
  ∃ x ∈ E, x.take r = h ∧ V x ⊆ U

def Product (a : Club) (r t k : ℕ) (X : Bl) :=
  ∀ h ∈ H r, ∀ U, Request a t k X h U → Solves r X.E h U

/-- A product property with all request types frozen at depth n.
This version composes even when crossing disjoint failed trials. -/
def Serves (a : Club) (n r t k : ℕ) (X : Bl) :=
  ∀ h ∈ H r, ∀ U,
    (∀ w ∈ V h, Ask a t k X (h.take n) (w.take n) w U) → Solves r X.E h U

theorem ask_ord (o : a.Ordinary h u) :
    Ask a t k X h u w U ↔ w ∈ X.L U :=
  ⟨fun h => h.1 o,fun h => ⟨fun _ => h,fun _ hi v => (o _ hi v).elim⟩⟩

theorem ask_sp (ha : a.Ready h.length) (sp : a.Special i h u) :
    Ask a t k X h u w U ↔ Co t (X.ref i) w k U := by
  refine ⟨fun h => h.2 i sp.1 sp,fun h => ⟨fun o => (sp.not_ord o).elim,?_⟩⟩
  intro j hj t
  rw [sp.unique ha t] at h; exact h

theorem Ask.push (h : Ask a t k X u v w U) (p : Local r t X.L)
    (e : U ∩ Cone t w ⊆ S) : Ask a t k X u v w S :=
  ⟨fun o => p.push (h.1 o) e,fun i hi b => (h.2 i hi b).push e⟩

theorem Request.push (q : Request a t k X h U) (p : Local r t X.L)
    (e : ∀ w ∈ V h, U ∩ Cone t w ⊆ S) : Request a t k X h S :=
  fun _ hw => (q _ hw).push p (e _ hw)

theorem Solves.mono {E E' : WS} (q : Solves r E h U) (a : E ⊆ E') (b : U ⊆ S) :
    Solves r E' h S := by
  obtain ⟨x,hx,p,t⟩ := q
  exact ⟨x,a hx,p,t.trans b⟩

theorem Serves.toProduct (g : Serves a r r t k X) : Product a r t k X := by
  intro h hh U q
  apply g _ hh U
  intro w hw
  have l := H_len hh
  rw [List.take_of_length_le l.le,List.take_of_length_le ((V_len hw).trans l).le]
  exact q w hw

@[fun_prop] theorem askC (a : Club) {t k : I → ℕ} {f : I → Bl} {h u w : I → Word} {S : I → WS}
    (ht : C t) (hk : C k) (hf : C f) (hh : C h) (hu : C u) (hw : C w) (hs : C S) :
    C fun j => Ask a (t j) (k j) (f j) (h j) (u j) (w j) (S j) := by
  unfold Ask
  refine C.and (C.imp (by fun_prop) (by fun_prop)) ?_
  apply C.all_fixed
  intro i hi
  exact C.imp (by fun_prop) (by fun_prop)

@[fun_prop] theorem requestC (a : Club) {t k : I → ℕ} {f : I → Bl} {h : I → Word} {S : I → WS}
    (ht : C t) (hk : C k) (hf : C f) (hh : C h) (hs : C S) :
    C fun j => Request a (t j) (k j) (f j) (h j) (S j) := by
  change C fun j => All (V (h j)) (fun w => Ask a (t j) (k j) (f j) (h j) w w (S j))
  fun_prop

@[fun_prop] theorem solvesC {r : I → ℕ} {E S : I → WS} {h : I → Word}
    (hr : C r) (he : C E) (hh : C h) (hs : C S) :
    C fun j => Solves (r j) (E j) (h j) (S j) := by
  change C fun j => Ex (E j) (fun x => x.take (r j) = h j ∧ V x ⊆ S j)
  fun_prop

def ProductTest (a : Club) (r t k : ℕ) (X : Bl) :=
  All (H r) (fun h => All (W t).powerset (fun S =>
    IfP (Request a t k X h S) (Solves r X.E h S)))

theorem product_iff (p : Local r t X.L) :
    Product a r t k X ↔ ProductTest a r t k X := by
  refine ⟨fun h w hw S _ => h w hw S,fun h u hu U e => ?_⟩
  have g := h u hu (U ∩ W t) (Finset.mem_powerset.mpr Finset.inter_subset_right)
    (e.push p fun w _ => Finset.inter_subset_inter (Finset.Subset.refl _) (cone_sub _ w))
  exact g.mono (Finset.Subset.refl _) Finset.inter_subset_left

@[fun_prop] theorem testC (a : Club) {r t k : I → ℕ} {f : I → Bl} (hr : C r)
    (ht : C t) (hk : C k) (hf : C f) :
    C fun i => ProductTest a (r i) (t i) (k i) (f i) := by unfold ProductTest; fun_prop

theorem Serves.comp (A : Serves a n r s k X) (D : Serves a n s t k Y)
    (rs : r ≤ s) (loc : Local r s X.L) (Sx : X.E ⊆ H s) (rdy : a.Ready n) (le : n ≤ r) :
    Serves a n r t k (Bl.comp a s X Y) := by
  intro h hh U b
  let M := (W s).filter (fun v => Ask a t k Y (h.take n) (v.take n) v U)
  have ready : a.Ready (h.take n).length := by rwa [List.length_take,H_len hh,min_eq_left le]
  have mid : ∀ w ∈ V h, Ask a s k X (h.take n) (w.take n) w M := by
    intro w hw
    have p (v) (e : v ∈ Cone s w) : v.take n = w.take n := by
      have a := cone_root e (V_sub hh hw)
      rw [← a,List.take_take,min_eq_left le]
    constructor
    · intro o
      have t := (b w hw).1 o
      rw [Bl.comp_L,Pull.comp_apply] at t
      -- positivity at the root only needs the section above w
      apply loc.push t
      intro v hv
      obtain ⟨d,e⟩ := Finset.mem_inter.mp hv
      apply Finset.mem_filter.mpr
      refine ⟨(cone_mem.mp e).1,?_⟩
      rw [p v e]; exact (ask_ord o).mpr d
    · intro i hi g
      have e := (b w hw).2 i hi g
      rw [Bl.comp_ref hi] at e
      apply (e.comp s).push
      intro v hv
      obtain ⟨b,d⟩ := Finset.mem_inter.mp hv
      obtain ⟨a,b⟩ := Finset.mem_filter.mp b
      apply Finset.mem_filter.mpr
      refine ⟨a,?_⟩
      rw [p v d]; exact (ask_sp ready g).mpr b
  obtain ⟨u,hu,eu,q⟩ := A h hh M mid
  have full : ∀ w ∈ V u, Ask a t k Y (u.take n) (w.take n) w U := by
    intro w hw
    have p : u.take n = h.take n := by rw [← eu,List.take_take,min_eq_left le]
    rw [p]; exact (Finset.mem_filter.mp (q hw)).2
  obtain ⟨v,hv,ev,d⟩ := D u (Sx hu) U full
  refine ⟨v,Bl.comp_E.mpr ⟨hv,by rwa [ev]⟩,?_,d⟩
  rw [← eu,← ev,List.take_take,min_eq_left rs]

structure State (a : Club) (r t : ℕ) (X : Bl) : Prop where
  lt : r < t
  ready : a.Ready r
  grade : X.grade ≤ G r
  loc : Local r t X.L
  norm : Norm r t X.L (B r X.grade)
  rel : ∀ i < a.size, Local r t (X.ref i) ∧ X.L ≤ X.ref i
  sub : X.E ⊆ H t
  prod : Product a r t (b r X.grade) X

@[fun_prop] theorem readyC (a : Club) : C a.Ready := by
  unfold Club.Ready
  apply C.all_fixed
  intro i hi
  refine C.and (by fun_prop) ?_
  simp_rw [← Nat.lt_succ_iff]
  apply C.all_fixed
  intro j hj; fun_prop

@[fun_prop] theorem stateC (a : Club) {n m : I → ℕ} {f : I → Bl}
    (hn : C n) (hm : C m) (hf : C f) :
    C fun i => State a (n i) (m i) (f i) := by
  let rel (j : I) := ∀ i < a.size, Local (n j) (m j) ((f j).ref i) ∧ (f j).L ≤ (f j).ref i
  have cr : C rel := by
    unfold rel
    apply C.all_fixed; intro; intro; fun_prop
  have c : C fun i => n i < m i ∧ a.Ready (n i) ∧ (f i).grade ≤ G (n i) ∧
      Local (n i) (m i) (f i).L ∧ Norm (n i) (m i) (f i).L (B (n i) (f i).grade) ∧
      rel i ∧ (f i).E ⊆ H (m i) ∧ ProductTest a (n i) (m i) (b (n i) (f i).grade) (f i) :=
    by fun_prop
  refine c.of_eq (fun i => propext ⟨?_,?_⟩)
  · rintro ⟨u,v,g,l,b,r,q,t⟩; exact ⟨u,v,g,l,b,r,q,(product_iff l).mpr t⟩
  · rintro ⟨u,v,g,l,b,r,q,t⟩; exact ⟨u,v,g,l,b,r,q,(product_iff l).mp t⟩

namespace State

theorem ready_at (A : State a r s X) (hh : h ∈ H r) : a.Ready h.length := by
  rw [H_len hh]; exact A.ready

theorem full (A : State a r s X) (hh : h ∈ H r) : Request a s (b r X.grade) X h (W s) := by
  intro w hw
  exact ⟨fun _ => A.norm.full (by have := B_min r X.grade; omega) (V_sub hh hw),
    fun _ _ _ => Co.full _ _ _ _⟩

theorem extend (A : State a r s X) (hh : h ∈ H r) :
    ∃ v ∈ X.E, List.take r v = h := by
  obtain ⟨v,hv,e,_⟩ := A.prod _ hh _ (A.full hh)
  exact ⟨_,hv,e⟩

theorem positive (A : State a r s X) (hh : h ∈ H r)
    (q : Request a s (b r X.grade) X h U) (hw : w ∈ V h) : w ∈ X.L U := by
  rcases a.ordinary_or h w with o|⟨i,g⟩
  · exact (q _ hw).1 o
  · exact ((q _ hw).2 i g.1 g).pos (A.rel i g.1).2 (A.norm _ (V_sub hh hw)) (b_lt_B _ _)

theorem serves (A : State a r s X) (e : n ≤ r) (d : a.Ready n) (le : k ≤ b r X.grade) :
    Serves a n r s k X := by
  intro h hh U q
  apply A.prod _ hh U
  intro w hw
  constructor
  · intro _
    rcases a.ordinary_or (h.take n) (w.take n) with o|⟨i,g⟩
    · exact (q _ hw).1 o
    · have p := (q _ hw).2 i g.1 g
      exact p.pos (A.rel i g.1).2 (A.norm _ (V_sub hh hw))
        (lt_of_le_of_lt (Nat.add_le_add_right le 1) (b_lt_B _ _))
  · intro i hi g
    exact ((q _ hw).2 i hi (g.take d hh hw e)).mono le (Finset.Subset.refl _)

theorem comp (A : State a r s X) (D : State a s t Y) : State a r t (Bl.comp a s X Y) := by
  have l := B_later A.lt A.grade Y.grade
  have v := b_lt_B r X.grade
  have u := b_lt_B s Y.grade
  refine ⟨A.lt.trans D.lt,A.ready,A.grade,A.loc.comp D.loc,?_,?_,?_,?_⟩
  · exact A.norm.comp (D.norm.mono (by omega))
  · intro i hi
    rw [Bl.comp_ref hi]
    exact ⟨(A.rel _ hi).1.comp (D.rel _ hi).1,Pull.comp_mono (A.rel _ hi).2 (D.rel _ hi).2⟩
  · exact fun _ h => D.sub (Bl.comp_E.mp h).1
  · have h := A.serves le_rfl A.ready le_rfl
    exact (h.comp (D.serves A.lt.le A.ready (by omega)) A.lt.le A.loc A.sub A.ready le_rfl).toProduct

end State

def Bl.change (X : Bl) (k : ℕ) (F : Pull) (E : WS) : Bl := ⟨k,F,X.refs,E⟩

theorem Bl.change_below {F : Pull} (g : k ≤ X.grade) (p : F ≤ X.L) (e : U ⊆ X.E) :
    Bl.Below a (X.change k F U) X :=
  ⟨g,p,fun _ _ => rfl,e⟩

theorem State.change {F : Pull} (A : State a r t X)
    (g : k ≤ X.grade) (p : F ≤ X.L) (e : U ⊆ X.E) (l : Local r t F) (n : Norm r t F (B r k))
    (q : Product a r t (b r k) (X.change k F U)) :
    State a r t (X.change k F U) :=
  ⟨A.lt,A.ready,g.trans A.grade,l,n,fun i hi =>
    ⟨(A.rel i hi).1,p.trans (A.rel i hi).2⟩,e.trans A.sub,q⟩

theorem State.weakenGrade (A : State a r t X) (g : k ≤ X.grade) :
    State a r t (X.change k X.L X.E) := by
  refine A.change g le_rfl (Finset.Subset.refl _) A.loc (A.norm.mono (B_mono _ g)) ?_
  intro h hh U q
  apply A.prod _ hh U
  intro w hw
  exact ⟨(q _ hw).1,fun i hi v =>
    ((q _ hw).2 i hi v).mono (b_mono _ g) (Finset.Subset.refl _)⟩
end Yates

end

end

/-! ## File Yates/Fresh.lean -/

section

/-!
# Fresh levels and coding levels

On a fresh level the marker may be prescribed independently. On a coding level
a special endpoint for the designated guide must encode the entire earlier history.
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

def kids (n : ℕ) (w : Word) (U : WS) :=
  (Q n).filter fun y => w ++ [y] ∈ U

def single (n : ℕ) := build n (n+1) (fun w S => cutoff n ≤ (kids n w S).card)

def allowed (n : ℕ) :=
  (H (n+1)).filter (fun x => (x.take n, labels (pad x n)) ∈ edges n)

def CodesAt (a : Club) (i n : ℕ) (x : Word) :=
  All (V x) (fun w => IfP (a.Special i (x.take n) (w.take n))
    (decode n (pad w n) = x.take n))

def fresh (a : Club) (n : ℕ) : Bl :=
  ⟨G n,single n,pref (fun _ => single n) a.size,allowed n⟩

def coding (a : Club) (i n : ℕ) : Bl :=
  {fresh a n with E := (allowed n).filter (CodesAt a i n)}

@[fun_prop] theorem kidsC {n : I → ℕ} {w : I → Word} {U : I → WS} (hn : C n) (hw : C w)
    (hu : C U) : C fun j => kids (n j) (w j) (U j) := by unfold kids; fun_prop
@[fun_prop] theorem singleC : C single := by unfold single; fun_prop
@[fun_prop] theorem allowedC : C allowed := by unfold allowed; fun_prop
@[fun_prop] theorem codesC (a : Club) (i : ℕ) {n : I → ℕ} {x : I → Word} (hn : C n) (hx : C x) :
    C fun j => CodesAt a i (n j) (x j) := by unfold CodesAt; fun_prop
@[fun_prop] theorem freshC (a : Club) : C (fresh a) := by unfold fresh; fun_prop
@[fun_prop] theorem codingC (a : Club) (i : ℕ) : C (coding a i) := by unfold coding fresh; fun_prop

theorem kids_mono (n : ℕ) (w : Word) (a : S ⊆ U) : kids n w S ⊆ kids n w U :=
  fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,a (Finset.mem_filter.mp h).2⟩

@[simp] theorem mem_kids : i ∈ kids n w U ↔ i ∈ Q n ∧ w ++ [i] ∈ U := Finset.mem_filter

theorem cone_kids (h : w ∈ W n) (t : i ∈ Q n) : w ++ [i] ∈ Cone (n+1) w :=
  cone_mem.mpr ⟨W_extend.mpr ⟨h,t⟩,List.take_left⟩

theorem mem_single (hw : w ∈ W n) :
    w ∈ single n U ↔ cutoff n ≤ (kids n w U).card := by
  unfold single
  rw [mem_build (p:=fun w S => cutoff n ≤ (kids n w S).card)
    (fun w _ _ _ e p => p.trans (Finset.card_le_card (kids_mono _ _ e)))]
  have t : kids n w (U ∩ Cone (n+1) w) = kids n w U := by
    ext i; simp only [mem_kids,Finset.mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,cone_kids hw h.1⟩⟩
  simp only [t,hw,true_and]

theorem single_local (n : ℕ) : Local n (n+1) (single n) := by
  unfold single
  refine local_build
    (fun w _ _ _ e p => p.trans (Finset.card_le_card (kids_mono _ _ e))) ?_
  intro w _
  simpa [kids] using (cutoff_pos n).ne'

theorem cover_kids (hw : w ∈ W n) (c : Cover (single n) w k U) :
    (kids n w U).card ≤ k * cutoff n := by
  obtain ⟨A,t,s,e⟩ := c
  have a : kids n w U ⊆ A.biUnion (kids n w) := by
    intro i hi
    obtain ⟨g,b⟩ := mem_kids.mp hi
    obtain ⟨B,u,v⟩ := Finset.mem_biUnion.mp (e b)
    exact Finset.mem_biUnion.mpr ⟨B,u,mem_kids.mpr ⟨g,v⟩⟩
  refine (Finset.card_le_card a).trans ((Finset.card_biUnion_le_card_mul A _
    (cutoff n) ?_).trans (Nat.mul_le_mul_right _ t))
  intro S h
  exact (lt_of_not_ge (fun g => s _ h ((mem_single hw).mpr g))).le

theorem single_norm (n : ℕ) : Norm n (n+1) (single n) (B n (G n)) := by
  intro w hw m hm c
  have a := cover_kids hw c
  have t : kids n w (Cone (n+1) w) = Q n :=
    Finset.filter_true_of_mem (fun _ h => cone_kids hw h)
  rw [t,card_Q] at a
  exact hm.not_ge ((ratio_ge n).trans (Nat.le_of_mul_le_mul_right a (cutoff_pos n)))

theorem fiber_kids (hh : h ∈ H n) (hw : w ∈ W n)
    (c : Co (n+1) (single n) w (b n (G n)) U) :
    cutoff n ≤ (kids n w U ∩ fiber n h).card := by
  have a := cover_kids hw c
  have p : fiber n h ⊆ (kids n w U ∩ fiber n h) ∪ kids n w (Cone (n+1) w \ U) := by
    intro y hy
    have q := (Finset.mem_filter.mp hy).1
    by_cases t : w ++ [y] ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨mem_kids.mpr ⟨q,t⟩,hy⟩)
    · exact Finset.mem_union_right _ (mem_kids.mpr ⟨q,Finset.mem_sdiff.mpr ⟨cone_kids hw q,t⟩⟩)
  have u := (fiber_large hh).trans ((Finset.card_le_card p).trans (Finset.card_union_le _ _))
  unfold unitSize at u
  rw [add_mul,one_mul] at u
  omega

theorem snoc_pad (h : Word) (r : ℕ) : pad (h ++ [r]) h.length = r := by
  simp [pad,List.getD_eq_getElem?_getD]
theorem snoc_take (e : h.length = n) (r : ℕ) : (h ++ [r]).take n = h := by
  rw [← e,List.take_left]
theorem snoc_at (e : h.length = n) (r : ℕ) : pad (h ++ [r]) n = r := by rw [← e,snoc_pad]

theorem allowed_of (hh : h ∈ H n) {g : Link} (a : (h,g) ∈ edges n) (z : i ∈ Zset n) :
    h ++ [row g i] ∈ allowed n := by
  refine Finset.mem_filter.mpr ⟨H_extend.mpr ⟨hh,row_mem a z⟩,?_⟩
  rwa [snoc_take (H_len hh),snoc_at (H_len hh),labels_row]

theorem allowed_of_legal (x : RealN) (h : Legal x) (n : ℕ) :
    pref x (n+1) ∈ allowed n := by
  refine Finset.mem_filter.mpr ⟨h.hist _,?_⟩
  rw [take_pref _ (Nat.le_succ _),pad_pref (Nat.lt_succ_self _)]
  exact h.2 _

theorem fresh_ref (hi : i < a.size) : (fresh a n).ref i = single n :=
  getD_pref (fun _ => single n) hi _

theorem fresh_solve (a : Club) (hh : h ∈ H n) (hz : j ∈ Zset n)
    (q : Request a (n+1) (b n (G n)) (fresh a n) h U) :
    ∃ x ∈ allowed n, x.take n = h ∧ V x ⊆ U ∧ mark (pad x n) = j ∧
      ∀ i, CodesAt a i n x := by
  let T (w : Word) := if a.Ordinary h w then kids n w U else kids n w U ∩ fiber n h
  have e (w) (hw : w ∈ V h) : cutoff n ≤ (T w).card := by
    rcases a.ordinary_or h w with o|⟨i,s⟩
    · simpa only [T,if_pos o] using (mem_single (V_sub hh hw)).mp ((q w hw).1 o)
    · have c := (q w hw).2 i s.1 s
      rw [fresh_ref s.1] at c
      simpa only [T,if_neg s.not_ord] using fiber_kids hh (V_sub hh hw) c
  have a₁ (u) (hu : u ∈ Addr (n+1)) : walk h (u.take n) ∈ V h :=
    walk_mem _ (by rw [H_len hh]; exact addr_take hu (Nat.le_succ _))
  have sub (w) : T w ⊆ kids n w U := by
    unfold T; split
    · exact Finset.Subset.refl _
    · exact Finset.inter_subset_left
  obtain ⟨g,hg,t⟩ := realize_row hh (fun u => T (walk h (u.take n)))
    (fun _ _ => (sub _).trans (Finset.filter_subset _ _)) (fun u hu => e _ (a₁ u hu))
  refine ⟨_,allowed_of hh hg hz,snoc_take (H_len hh) _,?_,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := walk_mem_last hv (H_len hh)
    rw [labels_row]
    exact (mem_kids.mp (sub _ (t _ hu))).2
  · rw [snoc_at (H_len hh),mark_row]
  · intro i v hv b
    obtain ⟨u,hu,rfl⟩ := walk_mem_last hv (H_len hh)
    have l : (walk h (u.take n)).length = n := (walk_len _ _).trans (H_len hh)
    rw [snoc_take (H_len hh),snoc_take l] at b
    rw [snoc_at l,labels_row,snoc_take (H_len hh)]
    have d := t u hu
    rw [show T (walk h (u.take n)) = _ from if_neg b.not_ord] at d
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp d).2).2

theorem z_zero (n : ℕ) : 0 ∈ Zset n := Finset.mem_range.mpr (Nat.succ_pos _)

theorem fresh_state (e : a.Ready n) : State a n (n+1) (fresh a n) := by
  refine ⟨Nat.lt_succ_self _,e,le_rfl,single_local n,single_norm n,?_,
    Finset.filter_subset _ _,?_⟩
  · intro i hi; rw [fresh_ref hi]; exact ⟨single_local n,le_rfl⟩
  · intro h hh U q
    obtain ⟨v,hv,t,u,_⟩ := fresh_solve a hh (z_zero n) q
    exact ⟨v,hv,t,u⟩

theorem coding_state (e : a.Ready n) (i : ℕ) : State a n (n+1) (coding a i n) := by
  have g := fresh_state e
  refine ⟨g.lt,e,g.grade,g.loc,g.norm,g.rel,(Finset.filter_subset _ _).trans g.sub,?_⟩
  intro h hh U q
  obtain ⟨v,hv,t,u,_,b⟩ := fresh_solve a hh (z_zero n) q
  exact ⟨v,Finset.mem_filter.mpr ⟨hv,b i⟩,t,u⟩

theorem coding_below (a : Club) (i n : ℕ) : Bl.Below a (coding a i n) (fresh a n) :=
  ⟨le_rfl,le_rfl,fun _ _ => rfl,Finset.filter_subset _ _⟩

def Marked (a : Club) (r t : ℕ) (X : Bl) :=
  ∀ j ∈ Zset r, ∀ h ∈ H r, ∀ U, Request a t (b r X.grade) X h U →
    ∃ v ∈ X.E, v.take r = h ∧ V v ⊆ U ∧ mark (pad v r) = j

theorem fresh_marked (a : Club) (r : ℕ) : Marked a r (r+1) (fresh a r) := by
  intro j hj h hh U q
  obtain ⟨v,hv,t,u,z,_⟩ := fresh_solve a hh hj q
  exact ⟨v,hv,t,u,z⟩

theorem pad_take {m i : ℕ} {w : Word} (e : i < m) :
    pad (w.take m) i = pad w i := by
  by_cases h : i < w.length
  · rw [pad,pad,getD_lt (by simp [h,e]),getD_lt h,List.getElem_take]
  · rw [pad,pad,getD_ge (by simp; omega),getD_ge (by omega)]

theorem Marked.comp (A : State a r s X) (M : Marked a r s X) (D : State a s t Y) :
    Marked a r t (Bl.comp a s X Y) := by
  intro j hj h hh U q
  let X' := X.change X.grade X.L (X.E.filter (fun v => mark (pad v r) = j))
  have st : State a r s X' := by
    apply A.change le_rfl le_rfl (Finset.filter_subset _ _) A.loc A.norm
    intro h b W p
    obtain ⟨v,hv,t,u,z⟩ := M j hj _ b W p
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,z⟩,t,u⟩
  obtain ⟨v,hv,t,u⟩ := (st.comp D).prod _ hh U q
  rw [Bl.comp_E] at hv
  obtain ⟨e,z⟩ := Finset.mem_filter.mp hv.2
  rw [pad_take A.lt] at z
  exact ⟨_,Bl.comp_E.mpr ⟨hv.1,e⟩,t,u,z⟩

theorem recover_level {x : RealN} (hx : Legal x) (sp : a.Separate x m) (hi : i < a.size)
    (u : a.cut i = m) (rdy : a.Ready n)
    (h : pref x (n+1) ∈ (coding a i n).E) :
    decode n (follow x ((a.dir i).eval x) n) = pref x n := by
  let y := follow x ((a.dir i).eval x)
  have v : Path x y := follow_path x (Table.binary _ _)
  have c := (Finset.mem_filter.mp h).2 _ (v (n+1))
  unfold IfP at c
  rw [take_pref x (Nat.le_succ _),take_pref y (Nat.le_succ _),pad_pref (Nat.lt_succ_self _)] at c
  exact c (Club.special_follow rdy hx.1 sp u hi)

theorem decode_tr {x y : RealN} {f : ℕ → ℕ} (hf : C f) (le : ∀ i, i < f i)
    (h : ∀ i, decode (f i) (y (f i)) = pref x (f i)) : x ≼ₜ y := by
  have c : C (fun z : ℕ × ℕ => pad (decode (f z.1) z.2) z.1) := by fun_prop
  have t := c.compR ((C.id (X:=ℕ)).rel.pair ((R.oracle y).comp hf.rel))
  apply R.toTR
  exact t.of_eq (fun i => by simp only [h,pad_pref (le i)])

end Yates

end

end

/-! ## File Yates/Color.lean -/

section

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

end

end

/-! ## File Yates/Marker.lean -/

section

/-!
# Excluding predictions

Forbidding correct predictions of the auxiliary integer. At a
fixed level we only need the finitely many programs of index at most
that level. We never need the listing to be uniform.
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

abbrev Listing := ℕ → Prog

def Avoid (P : Listing) (a : Club) (r : ℕ) (x : Word) :=
  ∀ i < r+1, ans (P i) r (pref Zero x.length) ≠ mark (pad x r)+1 ∧
    All (V x) (fun v => IfP (a.Ordinary (x.take r) (v.take r))
      (ans (P i) r v ≠ mark (pad x r)+1))

def Blocked (P : Listing) (a : Club) (r : ℕ) (x : RealN) :=
  ∀ t > r, Avoid P a r (pref x t)

variable {P : Listing} {x y : RealN}

@[fun_prop] theorem avoidC (P : Listing) (a : Club) (r : ℕ) : C (Avoid P a r) := by
  have z : C (pref Zero) := C.pref_of_c (C.const 0)
  unfold Avoid
  apply C.all_fixed
  intro i hi; fun_prop

theorem EC.blocked (P : Listing) (a : Club) (r : ℕ) : EC {x | Blocked P a r x} := by
  refine ⟨fun w => IfP (r < w.length) (Avoid P a r w),by fun_prop,?_⟩
  simp [IfP,Blocked]

theorem v_extend {x : RealN} {k t : ℕ} (le : k ≤ t) (hv : v ∈ V (pref x k)) :
    ∃ w ∈ V (pref x t), w.take k = v := by
  induction t, le using Nat.le_induction with
  | base => exact ⟨v,hv,List.take_of_length_le ((V_len hv).trans (len_pref _ _)).le⟩
  | succ n hn ih =>
    obtain ⟨w,hw,rfl⟩ := ih
    obtain ⟨z,hz⟩ := V_extend_one hw (x n)
    rw [pref_succ]
    refine ⟨_,hz,?_⟩
    have a := (V_len hw).trans (len_pref _ _)
    rw [List.take_append_of_le_length (by omega)]

theorem Avoid.down (av : Avoid P a r (pref x t)) (e : r < k) (l : k ≤ t) :
    Avoid P a r (pref x k) := by
  intro i hi
  obtain ⟨z,h⟩ := av i hi
  simp only [len_pref,pad_pref e,pad_pref (e.trans_le l),take_pref x e.le,
    take_pref x (e.trans_le l).le] at z h ⊢
  constructor
  · intro f
    have m : ans (P i) r ((pref Zero t).take k) ≠ 0 := by rw [take_pref Zero l,f]; simp
    exact z ((ans_mono m).trans (by rwa [take_pref Zero l]))
  · intro v hv o f
    obtain ⟨w,hw,g⟩ := v_extend l hv
    subst v
    rw [List.take_take,min_eq_left e.le] at o
    exact h w hw o ((ans_mono (by rw [f]; simp)).trans f)

theorem no_predict (b : Blocked P a r x) (e : i ≤ r)
    (h : Computes (P i) Zero (marks x)) : False := by
  obtain ⟨m,t⟩ := h r
  let k := max (r+1) m
  have p : r < k := le_max_left (r+1) m
  have v : ans (P i) r ((pref Zero k).take m) ≠ 0 := by
    rw [take_pref Zero (le_max_right _ _),t]; simp
  have q := (b k p i (Nat.lt_succ_of_le e)).1
  rw [len_pref,pad_pref p] at q
  exact q ((ans_mono v).trans (by rw [take_pref Zero (le_max_right _ _)]; exact t))

theorem must_special (b : Blocked P a r x) (e : i ≤ r) (hy : Path x y)
    (h : Computes (P i) y (marks x)) :
    ∃ j, a.Special j (pref x r) (pref y r) := by
  rcases a.ordinary_or (pref x r) (pref y r) with o|s
  · obtain ⟨m,t⟩ := h r
    let k := max (r+1) m
    have p : r < k := le_max_left (r+1) m
    have v : ans (P i) r ((pref y k).take m) ≠ 0 := by
      rw [take_pref y (le_max_right _ _),t]; simp
    have q := (b k p i (Nat.lt_succ_of_le e)).2 _ (hy k)
    unfold IfP at q
    rw [pad_pref p,take_pref x p.le,take_pref y p.le] at q
    exact (q o ((ans_mono v).trans (by rw [take_pref y (le_max_right _ _)]; exact t))).elim
  · exact s
namespace Prediction

def cap (r z : ℕ) := if z ≤ Zsize r then z else 0

def vector (P : Listing) (r : ℕ) (w : Word) :=
  pref (fun i => cap r (ans (P i) r w)) (r+1)

def possible (r : ℕ) := vec (fun _ => Finset.range (Zsize r+1)) (r+1)

theorem card_possible (r : ℕ) : (possible r).card = colors r := by
  simp [possible,card_vec_const,colors]

theorem vector_mem (P : Listing) (r : ℕ) (w : Word) : vector P r w ∈ possible r := by
  apply pref_vec.mpr
  intro i hi
  apply Finset.mem_range.mpr
  unfold cap; split <;> omega

theorem cap_ok (hz : j ∈ Zset r) (hi : i < r+1) (e : ans (P i) r v = j+1) :
    pad (vector P r v) i = j+1 := by
  have a : j < Zsize r := Finset.mem_range.mp hz
  rw [vector,pad_pref hi,e,cap,if_pos (show j+1 ≤ Zsize r from a)]

theorem dodge (r : ℕ) (S : WS) (h : S.card ≤ 2^r+1) :
    ∃ j ∈ Zset r, ∀ w ∈ S, ∀ i < r+1, pad w i ≠ j+1 := by
  let A := ((Finset.range (r+1)).product S).image (fun q => pad q.2 q.1 - 1)
  have c : A.card < (Zset r).card := by
    apply lt_of_le_of_lt Finset.card_image_le
    rw [show ((Finset.range (r+1)).product S).card = _ from Finset.card_product _ _,
      Finset.card_range,card_Zset]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ h)
  obtain ⟨j,hj,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card c
  refine ⟨j,hj,?_⟩
  intro w hw i hi e
  exact ne (Finset.mem_image.mpr ⟨(i,w),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,hw⟩,
    by simp [e]⟩)

theorem reservoir (st : State a r t X) (g : X.grade = k+1) (P : Listing)
    (hw : w ∈ W r) :
    ∃ z ∈ possible r, Thick X.L w (B r k) ((Cone t w).filter (fun v => vector P r v = z)) := by
  refine (st.norm _ hw).some (possible r) (fun z =>
    (Cone t w).filter (fun v => vector P r v = z)) ?_ ?_
  · intro v hv
    exact ⟨_,vector_mem P r v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  · rw [g,card_possible]; exact B_colors _ _

theorem choose_cell (st : State a r t X) (g : X.grade = k+1) (P : Listing) :
    ∃ f : Word → Word, ∀ w ∈ W r,
      Thick X.L w (B r k) ((Cone t w).filter (fun v => vector P r v = f w)) := by
  choose! f _ p using fun w hw => reservoir st g P (w:=w) hw
  exact ⟨f,p⟩
def trim (P : Listing) (a : Club) (r : ℕ) (h : Word) (f : Word → Word) (U : WS) :=
  U.filter (fun v => a.Ordinary h (v.take r) → vector P r v = f (v.take r))

theorem trim_request (hh : h ∈ H r) {P : Listing}
    {k : ℕ} (gr : X.grade = k+1) (f : Word → Word)
    {D : Word → WS} (e : ∀ w, D w = (Cone t w).filter (fun v => vector P r v = f w))
    {E : WS}
    (q : Request a t (b r k) (X.change k (narrow r t X.L D 2) E) h U) :
    Request a t (b r X.grade) X h (trim P a r h f U) := by
  intro w hw
  have z := V_sub hh hw
  constructor
  · intro o
    have b := ((mem_narrow.mp ((q _ hw).1 o)).2).pos (by omega)
    apply X.L.mono _ b
    intro v hv
    have k := (Finset.mem_inter.mp hv)
    refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp k.2).1,?_⟩
    have c := k.1
    rw [e] at c
    rw [cone_root (Finset.mem_filter.mp c).1 z]
    exact fun _ => (Finset.mem_filter.mp c).2
  · intro i hi s
    have p : Co t (X.ref i) w (b r k) U := (q _ hw).2 i hi s
    apply Co.mono (k:=b r k) _ (b_mono r (by omega)) (Finset.Subset.refl _)
    apply p.push
    intro v hv
    obtain ⟨v₀,v₁⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_filter.mpr ⟨v₀,?_⟩
    rw [cone_root v₁ z]
    exact fun o => (s.not_ord o).elim

theorem avoid_of {P : Listing} (f : Word → Word) (hv : v ∈ H t)
    (e : v.take r = h) (hz : j ∈ Zset r) (z : mark (pad v r) = j)
    (d : ∀ s ∈ insert (vector P r (pref Zero t)) ((V h).image f),
      ∀ i < r+1, pad s i ≠ j+1)
    (c : V v ⊆ trim P a r h f U) (le : r < t) : Avoid P a r v := by
  intro i hi
  rw [z,H_len hv,e]
  constructor
  · intro p
    exact d _ (Finset.mem_insert_self _ _) i hi (cap_ok hz hi p)
  · intro w hw o p
    have vs := V_take hw (m:=r) (by rw [H_len hv]; exact le.le)
    rw [e] at vs
    have vc := (Finset.mem_filter.mp (c hw)).2 o
    have v₁ : f (w.take r) ∈ insert (vector P r (pref Zero t)) ((V h).image f) :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem f vs)
    rw [← vc] at v₁
    exact d _ v₁ i hi (cap_ok hz hi p)

end Prediction

/-- On an interval whose first marker is free, all the finite prohibitions
can be imposed simultaneously, losing just one grade. -/
theorem avoid_block (st : State a r t X) (m : Marked a r t X) (g : X.grade = k+1)
    (P : Listing) :
    ∃ Y, State a r t Y ∧ Bl.Below a Y X ∧ ∀ x ∈ Y.E, Avoid P a r x := by
  obtain ⟨f,hf⟩ := Prediction.choose_cell st g P
  let D (w : Word) := (Cone t w).filter (fun v => Prediction.vector P r v = f w)
  let L := narrow r t X.L D 2
  let E := X.E.filter (Avoid P a r)
  have d : ∀ w ∈ W r, D w ⊆ Cone t w := fun _ _ => Finset.filter_subset _ _
  have l : L ≤ X.L := narrow_le (by decide)
  have e : E ⊆ X.E := Finset.filter_subset _ _
  have n : Norm r t L (B r k) :=
    narrow_norm d (by decide) (by simpa [D] using hf)
  have b : k ≤ X.grade := by omega
  refine ⟨X.change k L E,?_,Bl.change_below b l e,fun v hv => (Finset.mem_filter.mp hv).2⟩
  apply st.change b l e (narrow_local (by decide)) n
  intro h hh U q
  have c := Prediction.trim_request hh (P:=P) g f (D:=D) (fun _ => rfl) q
  have p : (insert (Prediction.vector P r (pref Zero t)) ((V h).image f)).card ≤ 2^r + 1 := by
    apply (Finset.card_insert_le _ _).trans
    rw [← H_len hh]
    -- only the numerical bound depends on the length
    exact Nat.add_le_add_right (Finset.card_image_le.trans (V_card_le h)) 1
  obtain ⟨z,hz,u⟩ := Prediction.dodge r _ p
  obtain ⟨v,hv,t',a,z'⟩ := m _ hz _ hh _ c
  have av := Prediction.avoid_of f (st.sub hv) t' hz z' u a st.lt
  exact ⟨v,Finset.mem_filter.mpr ⟨hv,av⟩,t',a.trans (Finset.filter_subset _ _)⟩

end Yates

end

end

/-! ## File Yates/Trials.lean -/

section

/-!
# Putting disjoint trials together

Disjoint trials. The simultaneous covering property tracks a
different modification for each set in a small cover. It is preserved
by composition and each factor may have a single exceptional index.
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

namespace Trials

def Joint (r t K : ℕ) (f : ℕ → Bl) :=
  ∀ A : Finset WS, A.card ≤ K → ∀ ι : WS → ℕ, Set.InjOn ι ↑A →
    ∀ (u : WS → WS), ∀ w ∈ W r, (∀ v ∈ Cone t w, ∃ x ∈ A, v ∈ u x) →
      ∃ x ∈ A, w ∈ (f (ι x)).L (u x)

variable {f g : ℕ → Bl} {K N : ℕ} {P : Set RealN}

theorem Joint.comp (a : Club) (p : Joint r s K f) (q : Joint s t K g) :
    Joint r t K (fun i => Bl.comp a s (f i) (g i)) := by
  intro A b ι h u w hw e
  have m (v) (hv : v ∈ Cone s w) : ∃ x ∈ A, v ∈ (g (ι x)).L (u x) :=
    q A b ι h u v (cone_mem.mp hv).1 (fun _ hz => e _ (cone_prefix_of hv hz))
  obtain ⟨x,hx,t⟩ := p A b ι h (fun x => (g (ι x)).L (u x)) w hw m
  exact ⟨x,hx,by simpa using t⟩

theorem joint_const (p : Norm r t X.L j) (e : K < j) : Joint r t K (fun _ => X) := by
  intro A b ι _ u w hw a
  by_contra! h
  exact p w hw _ (b.trans_lt e) (Cover.by_sets A u h a)

theorem joint_switch (p : Norm r t X.L j) (e : K < j)
    (i : ℕ) (eq : Y.L = guardPull r t X.L K) :
    Joint r t K (fun n => if n = i then Y else X) := by
  intro A b ι h u w hw a
  by_contra! c
  by_cases t : ∃ x ∈ A, ι x = i
  · obtain ⟨x,hx,rfl⟩ := t
    have d : Co t X.L w K (u x) := by
      refine Cover.mono (Cover.by_sets (A.erase x) u ?_ ?_)
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans b) (Finset.Subset.refl _)
      · intro y hy
        obtain ⟨ne,ht⟩ := Finset.mem_erase.mp hy
        have r : ι y ≠ ι x := fun v => ne (h ht hx v)
        simpa [r] using c y ht
      · intro v hv
        obtain ⟨g,k⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨y,hy,he⟩ := a _ g
        exact ⟨y,Finset.mem_erase.mpr ⟨fun r => k (r ▸ he),hy⟩,he⟩
    have z := c x hx
    simp only [if_pos rfl,if_true,eq] at z
    exact z (mem_guard.mpr ⟨hw,d⟩)
  · push_neg at t
    exact p _ hw _ (b.trans_lt e) (Cover.by_sets A u
      (fun y hy => by simpa [t y hy] using c y hy) a)

theorem distinct {α : Type} (A : Finset α) (f : α → Finset ℕ)
    (h : ∀ x ∈ A, A.card ≤ (f x).card) :
    ∃ ι : α → ℕ, Set.InjOn ι ↑A ∧ ∀ x ∈ A, ι x ∈ f x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨ι,e,t⟩ := ih (fun y hy => (Finset.card_le_card (Finset.subset_insert x _)).trans
      (h _ (Finset.mem_insert_of_mem hy)))
    have d := h x (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hx] at d
    obtain ⟨j,hj,u⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (Finset.card_image_le (f:=ι)) (show A.card < (f x).card from d))
    refine ⟨fun y => if y = x then j else ι y,?_,?_⟩
    · intro v hv w hw he
      simp only [Finset.mem_coe,Finset.mem_insert] at hv hw
      rcases hv with rfl|hv <;> rcases hw with rfl|hw
      · rfl
      · have b : w ≠ v := by rintro rfl; contradiction
        simp only [if_pos rfl,if_true,if_neg b] at he
        exact (u (he.symm ▸ Finset.mem_image_of_mem ι hw)).elim
      · have b : v ≠ w := by rintro rfl; contradiction
        simp only [if_pos rfl,if_true,if_neg b] at he
        exact (u (he ▸ Finset.mem_image_of_mem ι hv)).elim
      · apply e hv hw
        simpa only [if_neg (show v ≠ x by rintro rfl; contradiction),
          if_neg (show w ≠ x by rintro rfl; contradiction)] using he
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · simpa using hj
      · simpa [show v ≠ x by rintro rfl; contradiction] using t v hv

def failed (f : ℕ → Bl) (N : ℕ) (w : Word) (U : WS) : Finset ℕ :=
  (Finset.range N).filter (fun i => w ∉ (f i).L U)

def common (r t N K : ℕ) (f : ℕ → Bl) :=
  build r t (fun w U => (failed f N w U).card < K)

theorem fail_anti (h : U ⊆ S) : failed f N w S ⊆ failed f N w U := by
  intro i z
  obtain ⟨e,c⟩ := Finset.mem_filter.mp z
  exact Finset.mem_filter.mpr ⟨e,fun t => c ((f i).L.mono h t)⟩

theorem mem_common (p : ∀ i, Local r t (f i).L) :
    w ∈ common r t N K f U ↔ w ∈ W r ∧ (failed f N w U).card < K := by
  unfold common
  rw [mem_build (p:=fun w U => (failed f N w U).card < K)
    (fun _ _ _ _ e b => lt_of_le_of_lt (Finset.card_le_card (fail_anti e)) b)]
  have c : failed f N w (U ∩ Cone t w) = failed f N w U := by
    apply Finset.Subset.antisymm _ (fail_anti Finset.inter_subset_left)
    intro i h
    obtain ⟨e,q⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨e, fun u => q ((p _).cut u)⟩
  rw [c]

theorem common_local (p : ∀ i, Local r t (f i).L) (b : K ≤ N) :
    Local r t (common r t N K f) := by
  refine local_build
    (fun _ _ _ _ e c => lt_of_le_of_lt (Finset.card_le_card (fail_anti e)) c) ?_
  intro w _
  have h : failed f N w ∅ = Finset.range N :=
    Finset.filter_true_of_mem (fun i _ => by simp [(p i).empty])
  rw [h,Finset.card_range]; omega

theorem common_le (p : ∀ i, Local r t (f i).L) (b : K ≤ N)
    (q : ∀ i, (f i).L ≤ X.L) : common r t N K f ≤ X.L := by
  intro U w h
  have c := ((mem_common p).mp h).2
  obtain ⟨j,hj,e⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_eq (c.trans_le b) (Finset.card_range N).symm)
  have u : w ∈ (f j).L U := by
    by_contra n
    exact e (Finset.mem_filter.mpr ⟨by assumption,n⟩)
  exact Pull.le_iff.mp (q j) _ u

theorem common_norm (p : ∀ i, Local r t (f i).L) (d : Joint r t K f) :
    Norm r t (common r t N K f) (K+1) := by
  intro w hw m hm c
  obtain ⟨A,b,z,g⟩ := c
  have u : A.card ≤ K := by omega
  have l (T) (h : T ∈ A) : A.card ≤ (failed f N w T).card := by
    apply u.trans; exact le_of_not_gt (fun k => z _ h ((mem_common p).mpr ⟨hw,k⟩))
  obtain ⟨ι,hι,e⟩ := distinct A _ l
  obtain ⟨V,hV,t⟩ := d A u ι hι id w hw (fun _ h => Finset.mem_biUnion.mp (g h))
  exact (Finset.mem_filter.mp (e V hV)).2 t

theorem shared_index (p : ∀ i, Local r t (f i).L) (hk : K > 0) (n : 2^r*K ≤ N)
    {S : WS} (s : S.card ≤ 2^r) (h : ∀ w ∈ S, w ∈ common r t N K f U) :
    ∃ i < N, ∀ w ∈ S, w ∈ (f i).L U := by
  let A := S.biUnion (fun w => failed f N w U)
  have b : A.card ≤ S.card * (K-1) :=
    Finset.card_biUnion_le_card_mul _ _ _ fun w hw => by
      have := ((mem_common p).mp (h w hw)).2; omega
  have c : A.card < (Finset.range N).card := by
    rw [Finset.card_range]
    exact lt_of_lt_of_le (lt_of_le_of_lt (b.trans (Nat.mul_le_mul_right _ s))
      (Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by decide) _))) n
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_notMem_of_card_lt_card c
  refine ⟨i,Finset.mem_range.mp hi,fun w hw => ?_⟩
  by_contra t
  exact e (Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_filter.mpr ⟨hi,t⟩⟩)

/-- In each bundle the ith alternative serves the same root types as
the other alternatives. The ordinary pulls satisfy joint covering. -/
structure Bundle (a : Club) (r s t k K : ℕ) (X : Bl) (f : ℕ → Bl) : Prop where
  small : ∀ i, Bl.Below a (f i) X
  loc : ∀ i, Local s t (f i).L
  serve : ∀ i, Serves a r s t k (f i)
  joint : Joint s t K f

theorem plain (x : State a s t X) (lr : r ≤ s) (rdy : a.Ready r)
    (le : k ≤ b s X.grade) (lt : K < B s X.grade) :
    Bundle a r s t k K X (fun _ => X) :=
  ⟨fun _ => Bl.Below.refl _ _,fun _ => x.loc,fun _ => x.serves lr rdy le,joint_const x.norm lt⟩

theorem Bundle.comp {m : ℕ}
    (p : Bundle a r m s k K X f) (q : Bundle a r s t k K Y g)
    (x : State a m s X) (l : r ≤ m) (rd : a.Ready r) :
    Bundle a r m t k K (Bl.comp a s X Y) (fun i => Bl.comp a s (f i) (g i)) :=
  ⟨fun i => (p.small i).comp (q.small i) s, fun i => (p.loc i).comp (q.loc i),
    fun i => (p.serve i).comp (q.serve i) x.lt.le (p.loc i)
      ((p.small i).ext.trans x.sub) rd l,p.joint.comp a q.joint⟩

def UnionE (N : ℕ) (f : ℕ → Bl) : WS := (Finset.range N).biUnion fun i => (f i).E

theorem Bundle.combine (d : Bundle a r r t (b r X.grade) K X f) (x : State a r t X)
    (hk : K+1 = B r X.grade) (n : 2^r*K ≤ N) :
    ∃ Y, State a r t Y ∧ Bl.Below a Y X ∧ Y.E = UnionE N f := by
  have b : K ≤ N := (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)).trans n
  have p : 0 < K := by have := B_min r X.grade; omega
  let L := common r t N K f
  have q : L ≤ X.L := common_le d.loc b fun i => (d.small i).ord
  have e : UnionE N f ⊆ X.E := by
    intro v hv
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
    exact (d.small i).ext hi
  refine ⟨X.change X.grade L (UnionE N f),?_,Bl.change_below le_rfl q e,rfl⟩
  apply x.change le_rfl q e (common_local d.loc b)
  · rw [← hk]; exact common_norm d.loc d.joint
  intro h hh U req
  let S := (V h).filter (a.Ordinary h)
  have hs : S.card ≤ 2^r := by
    apply (Finset.card_filter_le _ _).trans; simpa [H_len hh] using V_card_le h
  obtain ⟨i,hi,t'⟩ := shared_index (U:=U) d.loc p n hs (fun w hw =>
    (req _ (Finset.mem_filter.mp hw).1).1 (Finset.mem_filter.mp hw).2)
  have r : Request a t (Yates.b r X.grade) (f i) h U := by
    intro w hw
    refine ⟨fun o => t' _ (Finset.mem_filter.mpr ⟨hw,o⟩),fun j hj s => ?_⟩
    rw [(d.small i).ref _ hj]
    exact (req _ hw).2 j hj s
  obtain ⟨u,hu,g,v⟩ := (d.serve i).toProduct _ hh _ r
  exact ⟨u,Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hu⟩,g,v⟩

/-- A single failure after adding p. Its reference for p is the old
ordinary map, exactly; this is needed before applying the covering lemma. -/
structure Failed (P : Set RealN) (a : Club) (p : Table) (l s t : ℕ) (X Y : Bl) : Prop where
  state : State (a.add p l) s t Y
  below : Bl.Below a Y X
  newref : Y.ref a.size = X.L
  exclude : ∀ x ∈ P, pref x t ∉ Y.E

variable {p : Table} {l : ℕ}

def switch (s t K : ℕ) (X Y : Bl) := X.change X.grade (guardPull s t X.L K) Y.E

theorem Failed.serve (q : Failed P a p l s t X Y)
    (rdy : (a.add p l).Ready r) (le : r ≤ s)
    (hK : K ≤ b s Y.grade) (hk : k ≤ b s Y.grade) :
    Serves a r s t k (switch s t K X Y) := by
  intro h hh U req
  apply q.state.prod _ hh U
  have t₀ := b_lt_B s Y.grade
  have ready : (a.add p l).Ready (h.take r).length := by
    rwa [List.length_take,H_len hh,min_eq_left le]
  intro w hw
  have root := req _ hw
  have co (o : a.Ordinary (h.take r) (w.take r)) : Co t X.L w K U :=
    (mem_guard.mp (root.1 o)).2
  have priv (i) (hi : i < a.size) (v : a.Special i (h.take r) (w.take r)) :
      Co t (Y.ref i) w (b s Y.grade) U := by
    rw [q.below.ref i hi]
    exact Co.mono (root.2 _ hi v) hk (Finset.Subset.refl _)
  constructor
  · intro _
    have e := q.state.norm _ (V_sub hh hw)
    rcases a.ordinary_or (h.take r) (w.take r) with o|⟨i,u⟩
    · exact (co o).pos q.below.ord e (by omega)
    · exact (priv i u.1 u).pos (q.state.rel i (by rw [size_add]; have := u.1; omega)).2 e t₀
  · intro i hi v
    have d := v.take rdy hh hw le
    rw [size_add] at hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
    · rw [q.newref]
      exact (co (special_new ready d)).mono hK (Finset.Subset.refl _)
    · exact priv _ hi ((old_iff hi).mp d)
def variant (s t K : ℕ) (X Y : Bl) (i n : ℕ) :=
  if n = i then switch s t K X Y else X

theorem Failed.bundle (q : Failed P a p l s t X Y) (x : State a s t X)
    {g : ℕ} (e : g ≤ G r)
    (rd : (a.add p l).Ready r) (o : a.Ready r) (le : r < s)
    (hK : K < B r g) (i : ℕ) :
    Bundle a r s t (b r g) K X (variant s t K X Y i) := by
  have yb := B_later le e Y.grade
  have xb := B_later le e X.grade
  have u := b_lt_B r g
  have v := b_lt_B s X.grade
  constructor
  · intro j
    unfold variant
    split
    · exact Bl.change_below le_rfl (guard_le x.norm (by omega) le_rfl) q.below.ext
    · exact Bl.Below.refl _ _
  · intro j
    unfold variant
    split
    · exact guard_local x.norm (by omega)
    · exact x.loc
  · intro j
    unfold variant
    split
    · exact q.serve rd le.le (by omega) (by omega)
    · exact x.serves le.le o (by omega)
  · exact joint_switch x.norm (by omega) i rfl

end Trials
end Yates

end

end

/-! ## File Yates/Grid.lean -/

section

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

end

end

/-! ## File Yates/Condition.lean -/

section

/-!
# Effectively closed classes with room

A condition has room for every finite demand. A single span
suffices because demands on disjoint intervals can be joined.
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

def Room (P : Set RealN) (A : Grid a) :=
  ∀ ⦃r t X⦄, Demand A r t X → ∃ x ∈ P, pref x t ∈ X.E

theorem not_room : ¬ Room P A ↔ ∃ r t X, Demand A r t X ∧ ∀ x ∈ P, pref x t ∉ X.E := by
  unfold Room; push_neg; simp

theorem Room.nonempty (h : Room P A) : P.Nonempty := by
  obtain ⟨n,_,q,_⟩ := A.plentiful 0
  obtain ⟨x,u,_⟩ := h (A.original q)
  exact ⟨x,u⟩

theorem Room.refine {D : Grid a} (h : Room P A) (l : D.Refines A) : Room P D :=
  fun _ _ _ e => h (e.of_refines l)

theorem Room.restrict (h : Room P A) (e : Demand A r t X) :
    Room {x ∈ P | pref x t ∈ X.E} (A.tail t) := by
  intro u v Y q
  have d := q.of_refines (A.tail_refines t)
  obtain ⟨Z,g,b,c⟩ := e.join d q.int.left.1
  obtain ⟨x,hx,a⟩ := h g
  have p := c _ a
  rw [take_pref _ (q.int.left.1.trans q.int.le)] at p
  exact ⟨x,⟨hx,p⟩,b a⟩

theorem Room.obey (h : Room P A) (ec : EC P) (b : ∀ x ∈ P, Fits widths x) :
    Room {x ∈ P | Obeys A x} A := by
  intro r t X q
  let n := Nat.find A.points
  have hn : A.cut n := Nat.find_spec A.points
  obtain ⟨Y,d,z⟩ := q.before hn (Nat.find_min' A.points q.int.left)
  have e (j : ℕ) : ∃ m, max t j < m ∧ A.cut m ∧ ∃ x ∈ P,
      pref x t ∈ X.E ∧ pref x m ∈ (A.span n m).E := by
    obtain ⟨m,p,l⟩ := A.later (max t j)
    obtain ⟨Z,g,_,v⟩ := d.after p (by omega)
    obtain ⟨x,hx,k⟩ := h g
    have u := v _ k
    rw [take_pref x (by omega : t ≤ m)] at u
    exact ⟨_,l,p,x,hx,z u,g.below.ext k⟩
  choose m l cut f hf t' w using e
  obtain ⟨x,tend⟩ := extract_fits (f:=f) (s:=widths)
    (Filter.Eventually.of_forall fun j => b _ (hf j))
  refine ⟨x,⟨ec.limit tend (Filter.Eventually.of_forall hf),?_⟩,?_⟩
  · intro i u g
    obtain ⟨j,s,p⟩ := ((late u).and (tend u)).exists
    have a := l j
    rw [← p]
    exact obeys_span (w _) g hn (cut _) (Nat.find_min' A.points g.left) (by omega)
  · obtain ⟨j,p⟩ := (tend t).exists
    rw [← p]; exact t' j

structure Cond (a : Club) where
  grid : Grid a
  P : Set RealN
  ec : EC P
  legal : ∀ x ∈ P, Legal x
  obey : ∀ x ∈ P, Obeys grid x
  room : Room P grid

namespace Cond

theorem nonempty (D : Cond a) : D.P.Nonempty := D.room.nonempty

def ofRoom (A : Grid a) (P : Set RealN) (ec : EC P) (leg : ∀ x ∈ P, Legal x)
    (r : Room P A) : Cond a where
  grid := A
  P := {x ∈ P | Obeys A x}
  ec := ec.inter (EC.obeys A)
  legal x h := leg x h.1
  obey _ h := h.2
  room := r.obey ec (fun x h => (leg x h).1)

def tail (D : Cond a) (n : ℕ) : Cond a where
  grid := D.grid.tail n
  P := D.P
  ec := D.ec
  legal := D.legal
  obey x h _ _ b := D.obey x h _ _ (Grid.tail_interval b)
  room := D.room.refine (D.grid.tail_refines n)

def refine (D : Cond a) {B : Grid a} (l : B.Refines D.grid) : Cond a :=
  ofRoom B D.P D.ec D.legal (D.room.refine l)

def cut (D : Cond a) (e : EC Q') (h : Room (D.P ∩ Q') D.grid) : Cond a where
  grid := D.grid
  P := D.P ∩ Q'
  ec := D.ec.inter e
  legal x b := D.legal x b.1
  obey x b := D.obey x b.1
  room := h

theorem ecSpan (t : ℕ) (S : WS) : EC {x | pref x t ∈ S} := by
  refine EC.of_test (u:=fun _ => t) (p:=fun z => z.2 ∈ S) (C.const _) (by fun_prop) ?_
  simp

def demand (D : Cond a) (q : Demand D.grid r t X) : Cond a :=
  (D.tail t).cut (ecSpan t X.E) (D.room.restrict q)

theorem decide (D : Cond a) (ec : EC Q') :
    ∃ E : Cond a, E.P ⊆ D.P ∧ (E.P ⊆ Q' ∨ ∀ x ∈ E.P, x ∉ Q') := by
  by_cases p : Room (D.P ∩ Q') D.grid
  · exact ⟨D.cut ec p,fun _ h => h.1,.inl fun _ h => h.2⟩
  · obtain ⟨r,t,X,d,e⟩ := not_room.mp p
    exact ⟨D.demand d,fun _ h => h.1,.inr fun x h q => e _ ⟨h.1,q⟩ h.2⟩

theorem levels (D : Cond a) : Nonempty (Approx D.P) :=
  D.ec.approx C.widthsC (fun x h => (D.legal x h).1)

end Cond

namespace Start

def grid : Grid Club.nil :=
  Grid.ofEdge Club.nil (fun _ => True) (fresh Club.nil) (C.const _) (freshC _)
    (by
      intro r t e
      have l := e.1.lt
      have eq : t = r+1 := by
        by_contra h
        exact e.2 (r+1) (by omega) (by omega) trivial
      subst t
      exact fresh_state (fun i hi => (Nat.not_lt_zero i hi).elim))
    (fun j => ⟨j,le_rfl,⟨trivial,trivial,Nat.lt_succ_self _⟩,rfl⟩)

theorem free (n : ℕ) : grid.Free n :=
  ⟨⟨trivial,trivial,Nat.lt_succ_self _⟩,Grid.ofEdge_adj (Interval.adj
    ⟨trivial,trivial,Nat.lt_succ_self _⟩)⟩

theorem emptyH : [] ∈ H 0 := by simp [H_vec]

theorem widths_ne (n : ℕ) : (widths n).Nonempty := by
  obtain ⟨v,hv,_⟩ := (grid.valid (r:=0) (t:=n+1)
    ⟨trivial,trivial,Nat.succ_pos _⟩).extend emptyH
  have e := (grid.valid (r:=0) (t:=n+1) ⟨trivial,trivial,Nat.succ_pos _⟩).sub hv
  exact ⟨_,H_row e n (by omega)⟩

theorem room : Room {x | Fits widths x} grid := by
  intro r t X h
  obtain ⟨Y,d,e⟩ := h.before (n:=0) trivial (Nat.zero_le r)
  obtain ⟨v,hv,_⟩ := d.st.extend emptyH
  have b := d.st.sub hv
  let x := fun i => if i < t then pad v i else pick (widths i)
  have a : Fits widths x := by
    intro i
    unfold x
    split
    · next g => exact H_row b i g
    · exact pick_mem (widths_ne _)
  have z : pref x t = v := by
    apply List.ext_getElem (by rw [len_pref,H_len b])
    intro i hi hi'
    rw [get_pref]
    unfold x
    rw [if_pos (by simpa using hi : i < t),pad,getD_lt hi']
  exact ⟨x,a,by rw [z]; exact e hv⟩

def initial : Cond Club.nil where
  grid := grid
  P := {x | Fits widths x ∧ Obeys grid x}
  ec := (EC.fitsC C.widthsC).inter (EC.obeys grid)
  legal x h := by
    refine ⟨h.1,fun n => ?_⟩
    have u := h.2 n (n+1) (free n).1
    rw [(free n).2] at u
    have v := (Finset.mem_filter.mp u).2
    rwa [take_pref x (Nat.le_succ _),pad_pref (Nat.lt_succ_self _)] at v
  obey _ h := h.2
  room := room.obey (EC.fitsC C.widthsC) (fun _ h => h)

end Start

namespace Cond

theorem marker (D : Cond a) (F : Listing) (h : D.grid.Free r) :
    ∃ E : Cond a, E.P ⊆ D.P ∧ ∀ x ∈ E.P, Blocked F a r x := by
  have room : Room (D.P ∩ {x | Blocked F a r x}) (D.grid.tail (r+1)) := by
    intro s t X q
    have e : Demand D.grid s t X := q.of_refines (D.grid.tail_refines _)
    have rs : Interval D.grid.cut r s := ⟨h.1.left,e.int.left,q.int.left.1⟩
    have ht (j : ℕ) : ∃ m, j < m ∧ r < m ∧ ∃ x ∈ D.P,
        pref x t ∈ X.E ∧ Avoid F a r (pref x m) := by
      obtain ⟨m,hm,tj⟩ := D.grid.later (max j t)
      have lt := e.int.lt
      have l := rs.lt
      obtain ⟨Y,d,_,b⟩ := e.after hm (by omega)
      have g := (D.grid.original rs).comp d
      have ma := (h.marked rs).comp (D.grid.valid rs) d.st
      obtain ⟨Z,st,dz,av⟩ := avoid_block g.st ma
        (by rw [Bl.comp_grade,h.grade rs,G_eq]) F
      obtain ⟨x,hx,hz⟩ := D.room (g.shrink st dz)
      have t₀ := b _ (Bl.comp_E.mp (dz.ext hz)).1
      rw [take_pref _ (by omega : t ≤ m)] at t₀
      exact ⟨_,by omega,by omega,_,hx,t₀,av _ hz⟩
    choose m l u f p xg b using ht
    obtain ⟨x,v⟩ := extract_fits (f:=f) (s:=widths)
      (Filter.Eventually.of_forall fun j => (D.legal _ (p j)).1)
    refine ⟨x,⟨D.ec.limit v (Filter.Eventually.of_forall p),?_⟩,?_⟩
    · intro n hn
      obtain ⟨j,a,b'⟩ := ((late n).and (v n)).exists
      rw [← b']
      exact (b j).down hn (a.trans (l j).le)
    · obtain ⟨j,tj⟩ := (v t).exists
      rw [← tj]; exact xg j
  exact ⟨(D.tail (r+1)).cut (EC.blocked F a r) room,fun _ h => h.1,fun _ h => h.2⟩

end Cond
end Yates

end

end

/-! ## File Yates/Upgrade.lean -/

section

/-!
# Grids for a new guide

Add one reference on each block and use alternate fresh levels
for coding. Addition alone imposes no new restriction on the histories.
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

namespace Grid

def nextCut (A : Grid a) (r : ℕ) := Nat.find (A.later r)

@[fun_prop] theorem nextC (A : Grid a) : C A.nextCut := by
  exact C.findN (p:=fun r s => A.cut s ∧ r < s) (by fun_prop) A.later

theorem next_spec (A : Grid a) (r) : A.cut (A.nextCut r) ∧ r < A.nextCut r :=
  Nat.find_spec (A.later r)

theorem adj_next (q : Adj A.cut r s) : A.nextCut r = s := by
  have l : A.nextCut r ≤ s := Nat.find_min' (A.later r) ⟨q.1.right,q.1.lt⟩
  exact l.eq_or_lt.elim id (fun h => (q.2 _ (A.next_spec r).2 h (A.next_spec r).1).elim)

structure Split (A : Grid a) where
  on : ℕ → ℕ
  flag : ℕ → Prop
  comp : C on
  eff : C flag
  le : ∀ j, j < on j
  active : ∀ j, flag (on j)
  safe : ∀ n, flag n → A.Free n
  spare : ∀ j, ∃ n ≥ j, A.Free n ∧ ¬ flag n

attribute [fun_prop] Split.comp Split.eff

theorem split_exists (A : Grid a) : Nonempty (Split A) := by
  obtain ⟨g,hg,t⟩ := C.choose (p:=fun j n => j < n ∧ A.Free n)
    (by fun_prop) (fun j => A.plentiful (j+1))
  let f (j : ℕ) := loop (g 0) (fun _ y => g y) j
  have c : C f := by unfold f; fun_prop
  have p (i : ℕ) : i < f i ∧ A.Free (f i) := by
    induction i with
    | zero => exact t 0
    | succ i ih =>
      have r := t (f i)
      exact ⟨lt_of_le_of_lt ih.1 r.1,r.2⟩
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun i => (t (f i)).1
  let flag (n : ℕ) := ExLT n (fun m => f (2*m) = n)
  refine ⟨⟨fun i => f (2*i),flag,by fun_prop,by unfold flag; fun_prop,
    fun i => lt_of_le_of_lt (by omega : i ≤ 2*i) (p _).1,
    fun i => ⟨i,lt_of_le_of_lt (by omega : i ≤ 2*i) (p _).1,rfl⟩,?_,?_⟩⟩
  · rintro n ⟨m,_,rfl⟩; exact (p _).2
  · intro j
    refine ⟨f (2*j+1),le_trans (by omega : j ≤ 2*j+1) (p _).1.le,(p _).2,?_⟩
    rintro ⟨n,_,h⟩
    have := mono.injective h; omega

end Grid

variable {l : ℕ} {p : Table}

def raiseBl (a : Club) (X : Bl) : Bl :=
  ⟨X.grade,X.L,pref (fun i => mux (i = a.size) X.L (X.ref i)) (a.size+1),X.E⟩

@[fun_prop] theorem raiseC (a : Club) : C (raiseBl a) := by unfold raiseBl; fun_prop

theorem raise_old (X : Bl) (hi : i < a.size) : (raiseBl a X).ref i = X.ref i := by
  unfold Bl.ref raiseBl
  simp only [getD_pref _ (by omega : i < a.size+1),mux,if_neg hi.ne]; rfl

theorem raise_new (a : Club) (X : Bl) : (raiseBl a X).ref a.size = X.L := by
  unfold Bl.ref raiseBl
  simp only [getD_pref _ (Nat.lt_succ_self _),mux,if_pos rfl,if_true]

theorem raise_state (g : State a r t X) (d : (a.add p l).Ready r) :
    State (a.add p l) r t (raiseBl a X) := by
  have rel : ∀ i < (a.add p l).size,
      Local r t ((raiseBl a X).ref i) ∧ X.L ≤ (raiseBl a X).ref i := by
    intro i hi
    rw [size_add] at hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|e
    · rw [raise_new]; exact ⟨g.loc,le_rfl⟩
    · rw [raise_old _ e]; exact g.rel _ e
  refine ⟨g.lt,d,g.grade,g.loc,g.norm,rel,g.sub,?_⟩
  intro h hh U q
  apply g.prod h hh U
  intro w hw
  constructor
  · intro _
    rcases (a.add p l).ordinary_or h w with o|⟨i,s⟩
    · exact (q _ hw).1 o
    · exact ((q _ hw).2 i s.1 s).pos (rel _ s.1).2 (g.norm _ (V_sub hh hw)) (b_lt_B _ _)
  · intro i hi h
    rw [← raise_old X hi]
    exact (q _ hw).2 _ (by rw [size_add];omega) ((old_iff hi).mpr h)

theorem raise_fresh (a : Club) (p : Table) (l n : ℕ) :
    raiseBl a (fresh a n) = fresh (a.add p l) n := by
  unfold raiseBl
  have z : pref (fun i => mux (i = a.size) (fresh a n).L ((fresh a n).ref i)) (a.size+1) =
      pref (fun _ => single n) (a.size+1) := by
    apply pref_eq.mpr
    intro i hi
    unfold mux
    split
    · rfl
    · exact fresh_ref (by omega : i < a.size)
  rw [z]; rfl

structure Raised (a : Club) (X Y : Bl) : Prop where
  below : Bl.Below a Y X
  newref : Y.ref a.size = X.L

theorem raised (a : Club) (X : Bl) : Raised a X (raiseBl a X) :=
  ⟨⟨le_rfl,le_rfl,fun _ hi => raise_old X hi,Finset.Subset.refl _⟩,raise_new _ _⟩

theorem Raised.comp {D E : Bl} (d : Raised a X D) (e : Raised a Y E) (p : Table)
    (l s : ℕ) : Raised a (Bl.comp a s X Y) (Bl.comp (a.add p l) s D E) := by
  have h : Bl.Below a (Bl.comp (a.add p l) s D E) (Bl.comp a s D E) := by
    refine ⟨le_rfl,le_rfl,fun i hi => ?_,Finset.Subset.refl _⟩
    rw [Bl.comp_ref (show i < (a.add p l).size by rw [size_add]; omega),Bl.comp_ref hi]
  refine ⟨h.trans (d.below.comp e.below s),?_⟩
  rw [Bl.comp_ref (show a.size < (a.add p l).size by rw [size_add];omega),d.newref,e.newref]
  rfl

theorem Raised.lower (d : Raised a X Y) (e : Bl.Below (a.add p l) Z Y) :
    Raised a X Z := by
  refine ⟨(show Bl.Below a Z Y from ⟨e.grade,e.ord,fun i hi =>
    e.ref _ (by rw [size_add];omega),e.ext⟩).trans d.below,?_⟩
  rw [e.ref _ (by rw [size_add];omega),d.newref]

namespace Grid.Split

variable (d : A.Split) (p : Table) (l : ℕ)

def added (n : ℕ) : Bl :=
  mux (d.flag n) (coding (a.add p l) a.size n) (raiseBl a (A.span n (A.nextCut n)))

@[fun_prop] theorem addedC : C (d.added p l) := by unfold added; fun_prop

theorem on_free (q : A.Free n) (h : ¬ d.flag n) :
    d.added p l n = fresh (a.add p l) n := by
  rw [added,mux,if_neg h,adj_next q.1.adj,q.2,raise_fresh]

variable (ready : ∀ r, A.cut r → (a.add p l).Ready r)

theorem add_edge (e : Adj A.cut r t) :
    d.added p l r = mux (d.flag r) (coding (a.add p l) a.size r) (raiseBl a (A.span r t)) := by
  rw [added,adj_next e]

include ready in
theorem valid (e : Adj A.cut r t) : State (a.add p l) r t (d.added p l r) := by
  rw [d.add_edge _ _ e,mux]
  split
  · next h =>
    have z := d.safe _ h
    have k := (adj_next e).symm.trans (adj_next z.1.adj)
    rw [k]; exact coding_state (ready _ e.1.left) _
  · exact raise_state (A.valid e.1) (ready _ e.1.left)

def up : Grid (a.add p l) :=
  Grid.ofEdge (a.add p l) A.cut (d.added p l) A.cutC (d.addedC p l) (fun _ _ h =>
    d.valid p l ready h) (by
      intro j
      obtain ⟨n,b,q,e⟩ := d.spare j
      exact ⟨_,b,q.1,d.on_free p l q e⟩)

theorem up_span (e : Interval A.cut r t) :
    Raised a (A.span r t) ((d.up p l ready).span r t) := by
  refine interval_induction (P:=fun r t => Raised a (A.span r t) ((d.up p l ready).span r t)) e ?_ ?_
  · intro r t h
    rw [up,Grid.ofEdge_adj h,d.add_edge _ _ h,mux]
    split
    · next u =>
      have z := d.safe _ u
      have e := (adj_next h).symm.trans (adj_next z.1.adj)
      rw [e,z.2]
      have k := raised a (fresh a r)
      rw [raise_fresh a p l] at k
      exact k.lower (coding_below _ _ _)
    · exact raised _ _
  · intro r s t e f h k
    rw [A.join e f,(d.up p l ready).join e f]
    exact h.comp k _ _ _

theorem read_coding {n : ℕ} (e : d.flag n) :
    (d.up p l ready).span n (n+1) = coding (a.add p l) a.size n := by
  rw [up,Grid.ofEdge_adj (d.safe _ e).1.adj,added,mux,if_pos e]

theorem recover {j : ℕ} (hx : Legal x) (sep : (a.add p l).Separate x l)
    (ob : Obeys ((d.up p l ready).tail j) x) :
    x ≼ₜ follow x (p.bits.eval x) := by
  let f (i : ℕ) := d.on (j+i)
  have cf : C f := by unfold f; fun_prop
  have lt i : j+i < f i := d.le _
  refine decode_tr cf (fun i => by have := lt i; omega) ?_
  intro i
  have s : d.flag (f i) := d.active _
  have e := (d.safe _ s).1
  have le := lt i
  have b := ob (f i) (f i+1)
    ⟨⟨by omega,e.left⟩,⟨by omega,e.right⟩,e.lt⟩
  change pref x (f i+1) ∈ ((d.up p l ready).span (f i) (f i+1)).E at b
  rw [d.read_coding p l ready s] at b
  have z := recover_level hx sep (show a.size < (a.add p l).size by simp)
    (cut_add a p l) (ready _ e.left) b
  rw [dir_add] at z
  exact z

end Grid.Split
end Yates

end

end

/-! ## File Yates/Activate.lean -/

section

/-!
# Activating a new guide

If every sufficiently late start failed, disjoint failed intervals could be
combined into one admissible demand with no realization, contradicting room.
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

namespace Trials

variable {p : Table} {l K N : ℕ}

/-- Failed intervals can be placed at arbitrary distances from the origin. -/
def Repeated (P : Set RealN) (A : Grid a) (p : Table) (l : ℕ) :=
  ∀ t, ∃ u v Y, t < u ∧ Interval A.cut u v ∧ Failed P a p l u v (A.span u v) Y

theorem assemble (d : Repeated P A p l) (h : A.Free r)
    (e : (a.add p l).Ready r) (lt : K < B r (G r)) (n : ℕ) :
    ∃ t f, Interval A.cut r t ∧
      Bundle a r r t (b r (G r)) K (A.span r t) f ∧
      ∀ i < n, ∀ x ∈ P, pref x t ∉ (f i).E := by
  have o := A.ready h.1.left
  induction n with
  | zero =>
    have z := plain (A.valid h.1) le_rfl o (k:=b r (G r)) (K:=K)
      (by rw [h.grade h.1]) (by rwa [h.grade h.1])
    exact ⟨_,_,h.1,z,by simp⟩
  | succ n ih =>
    obtain ⟨t,f,rt,F,g⟩ := ih
    obtain ⟨u,v,Y,tu,uv,q⟩ := d t
    have t₁ : Interval A.cut t u := ⟨rt.right,uv.left,tu⟩
    have z := A.valid t₁
    have y := B_later rt.lt (le_refl (G r)) (A.span t u).grade
    have c := b_lt_B r (G r)
    have c' := b_lt_B t (A.span t u).grade
    have T := plain z rt.le o (k:=b r (G r)) (K:=K) (by omega) (by omega)
    have R := q.bundle (A.valid uv) (le_refl (G r)) e o (rt.join t₁).lt lt n
    have D := F.comp T (A.valid rt) le_rfl o
    rw [← A.join rt t₁] at D
    have W := D.comp R (A.valid (rt.join t₁)) le_rfl o
    rw [← A.join (rt.join t₁) uv] at W
    refine ⟨_,_,(rt.join t₁).join uv,W,?_⟩
    intro i hi x hx h'
    obtain ⟨b,c⟩ := Bl.comp_E.mp h'
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|p
    · simp only [variant,if_pos rfl,if_true] at b
      exact q.exclude x hx b
    · rw [take_pref x uv.le,Bl.comp_E,take_pref x t₁.le] at c
      exact g _ p x hx c.2

theorem cannot_repeat (d : Repeated P A p l) (h : A.Free r) (e : (a.add p l).Ready r)
    (u : Room P A) : False := by
  let K := B r (G r)-1
  have t₀ := B_min r (G r)
  have b : K+1 = B r (G r) := by dsimp [K]; omega
  obtain ⟨t,f,g,z,q⟩ := assemble d h e (by omega : K < B r (G r)) (2^r*K)
  rw [← h.grade g] at z
  obtain ⟨Y,p,le,eq⟩ := z.combine (A.valid g) (by rw [h.grade g]; exact b)
    (le_refl (2^r*K))
  obtain ⟨x,hx,v⟩ := u (r:=r) (t:=t) (X:=Y) ⟨g,p,le⟩
  rw [eq] at v
  obtain ⟨i,hi,d⟩ := Finset.mem_biUnion.mp v
  exact q _ (Finset.mem_range.mp hi) _ hx d

theorem upgrade_room (room : Room P A) (d : A.Split)
    (e : ∀ n, A.cut n → (a.add p l).Ready n) :
    ∃ n, Room P ((d.up p l e).tail n) := by
  by_contra! h
  have q : Repeated P A p l := by
    intro t
    obtain ⟨u,v,Y,H,n⟩ := not_room.mp (h (t+1))
    have f : Demand (d.up p l e) u v Y := H.of_refines (Grid.tail_refines _ _)
    have b : Interval A.cut u v := f.int
    have k := (d.up_span p l e b).lower f.below
    exact ⟨u,v,Y,H.int.left.1,b,f.st,k.below,k.newref,n⟩
  obtain ⟨r,_,g,a⟩ := A.plentiful 0
  exact cannot_repeat q (r:=r) ⟨g,a⟩ (e _ g.left) room

end Trials

namespace Cond

variable {p q : Table} {l : ℕ}

/-- The new guide is distinct from all old guides on this class.
The cutoff is already fixed, so activation works after an arbitrary
further restriction preserving this separation. -/
theorem activate (D : Cond a) (sep : ∀ x ∈ D.P, (a.add p l).Separate x l) :
    ∃ E : Cond (a.add p l), E.P ⊆ D.P ∧
      ∀ x ∈ E.P, x ≼ₜ follow x (p.bits.eval x) := by
  obtain ⟨n,h⟩ := a.seen_soon l
  let A := D.grid.tail (max n (p.bits.bound l))
  have rdy (t) (ht : A.cut t) : (a.add p l).Ready t := by
    have b : max n (p.bits.bound l) ≤ t := ht.1
    exact (A.ready ht).add (h.mono (by omega)) (by omega)
  obtain ⟨d⟩ := A.split_exists
  have room : Room D.P A := D.room.refine (D.grid.tail_refines _)
  obtain ⟨j,g⟩ := Trials.upgrade_room room d rdy
  exact ⟨ofRoom _ D.P D.ec D.legal g,fun _ h => h.1,
    fun x q => d.recover p l rdy (D.legal _ q.1) (sep _ q.1) q.2⟩

theorem distinguish (D : Cond a) (p q : Table) (h : ∀ x ∈ D.P, p.eval x ≠ q.eval x) :
    ∃ n, ∀ x ∈ D.P, pref (p.eval x) n ≠ pref (q.eval x) n := by
  by_contra! bad
  choose f hf e using bad
  obtain ⟨x,t⟩ := extract_fits (s:=widths) (f:=f)
    (Filter.Eventually.of_forall fun n => (D.legal _ (hf n)).1)
  apply h _ (D.ec.limit t (Filter.Eventually.of_forall hf))
  exact (t.table p).eq (t.table q) fun n => (late n).mono fun j hj => pref_mono (e j) hj

theorem compare (D : Cond a) (p : Table) (n : ℕ) :
    ∃ E : Cond a, E.P ⊆ D.P ∧
      ((∃ i < n, ∀ x ∈ E.P, p.bits.eval x = (a.dir i).eval x) ∨
       ∃ l, ∀ i < n, ∀ x ∈ E.P, pref (p.bits.eval x) l ≠ pref ((a.dir i).eval x) l) := by
  induction n with
  | zero => exact ⟨D,Set.Subset.rfl,.inr ⟨0,by simp⟩⟩
  | succ n ih =>
    obtain ⟨E,q,⟨i,b,t⟩|⟨l,g⟩⟩ := ih
    · exact ⟨E,q,.inl ⟨i,by omega,t⟩⟩
    obtain ⟨T,b,y|y⟩ := E.decide (EC.tableEq p.bits (a.dir n))
    · exact ⟨T,b.trans q,.inl ⟨n,by omega,fun _ h => y h⟩⟩
    obtain ⟨k,c⟩ := T.distinguish p.bits (a.dir n) y
    refine ⟨T,b.trans q,.inr ⟨max k l,?_⟩⟩
    intro i hi x hx h
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
    · exact c x hx (pref_mono h (le_max_left _ _))
    · exact g i hi x (b hx) (pref_mono h (le_max_right _ _))

end Cond

namespace Club

theorem Separate.add (s : a.Separate x n) {p : Table} {l : ℕ}
    (e : ∀ i < a.size, pref (p.bits.eval x) m ≠ pref ((a.dir i).eval x) m)
    (hn : n ≤ l) (hm : m ≤ l) : (a.add p l).Separate x l := by
  intro i hi j hj ne
  rw [size_add] at hi hj
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with eq|b <;>
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with eq'|b'
  · exact (ne (eq.trans eq'.symm)).elim
  · rw [eq,dir_add,dir_old b']; exact fun h => e j b' (pref_mono h hm)
  · rw [eq',dir_add,dir_old b]; exact fun h => e i b (pref_mono h.symm hm)
  · rw [dir_old b,dir_old b']; exact s.mono hn i b j b' ne

structure Extends (a d : Club) : Prop where
  size : a.size ≤ d.size
  dir : ∀ i < a.size, d.dir i = a.dir i

theorem Extends.add (a : Club) (p : Table) (l : ℕ) : Extends a (a.add p l) :=
  ⟨by simp,fun _ hi => dir_old hi⟩

theorem Extends.refl (a : Club) : Extends a a := ⟨le_rfl,fun _ _ => rfl⟩

end Club
end Yates

end

end

/-! ## File Yates/Stages.lean -/

section

/-!
# Construction by nested conditions

Stages and extraction of the final assignment. The two remaining
density statements are parameters of the assembly theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset Pull.dPull Bl.dBl

structure Stage where
  a : Club
  D : Cond a
  len : ℕ
  sep : ∀ x ∈ D.P, a.Separate x len
  code : ∀ i < a.size, ∀ x ∈ D.P, x ≼ₜ follow x ((a.dir i).eval x)

namespace Stage

def init : Stage where
  a := Club.nil
  D := Start.initial
  len := 0
  sep _ _ i h := (Nat.not_lt_zero i h).elim
  code i h := (Nat.not_lt_zero i h).elim

def reduce (S : Stage) (D : Cond S.a) (e : D.P ⊆ S.D.P) : Stage :=
  ⟨S.a,D,S.len, fun _ h => S.sep _ (e h),fun _ hi _ h => S.code _ hi _ (e h)⟩

def P (S : Stage) := S.D.P

/-- Separation of the enlarged list is arranged before the marker.
The marker only grants exceptions to members of the old list. -/
structure Transition (F : Listing) (p : Table) (j : ℕ) (S T : Stage) : Prop where
  sub : T.P ⊆ S.P
  keep : S.a.Extends T.a
  growth : S.len ≤ T.len
  length : j ≤ T.len
  recover : ∀ x ∈ T.P, x ≼ₜ follow x (p.bits.eval x)
  marker : ∃ r ≥ j, S.a.Seen r T.len ∧ ∀ x ∈ T.P, Blocked F S.a r x

variable {S T : Stage} {F : Listing} {p : Table} {i j n : ℕ} {x y : RealN}

theorem mark (D : Cond S.a) (F : Listing) (l j : ℕ) :
    ∃ E : Cond S.a, E.P ⊆ D.P ∧ ∃ r ≥ j, S.a.Seen r l ∧ ∀ x ∈ E.P, Blocked F S.a r x := by
  obtain ⟨n,h⟩ := S.a.seen_soon l
  obtain ⟨r,b,q,t⟩ := D.grid.plentiful (max n j)
  obtain ⟨E,u,e⟩ := D.marker F (r:=r) ⟨q,t⟩
  exact ⟨_,u,r,by omega,h.mono (by omega),e⟩

theorem transition (S : Stage) (F : Listing) (p : Table) (j : ℕ) :
    ∃ T, Transition F p j S T := by
  obtain ⟨D,d,c⟩ := S.D.compare p S.a.size
  rcases c with ⟨i,hi,e⟩|⟨n,q⟩
  · let l := max S.len j
    obtain ⟨E,u,m⟩ := mark (S:=S) D F l j
    have h : E.P ⊆ S.P := u.trans d
    let T : Stage := ⟨S.a,E,l,fun x a => (S.sep _ (h a)).mono (le_max_left _ _),
        fun i hi _ a => S.code i hi _ (h a)⟩
    refine ⟨T,h,Club.Extends.refl _,le_max_left _ _,le_max_right _ _,?_,m⟩
    intro x hx; rw [e _ (u hx)]; exact S.code i hi x (h hx)
  · let l := max (max S.len n) j
    obtain ⟨E,u,r,t,v,m⟩ := mark (S:=S) D F l j
    have b : S.len ≤ l := by unfold l; omega
    have e : j ≤ l := le_max_right _ _
    have a : n ≤ l := by unfold l; omega
    have sep (x) (h : x ∈ E.P) : (S.a.add p l).Separate x l :=
      (S.sep _ (d (u h))).add (fun i hi => q i hi x (u h)) b a
    obtain ⟨C,h,z⟩ := E.activate sep
    have c : C.P ⊆ S.P := (h.trans u).trans d
    have code : ∀ i < (S.a.add p l).size, ∀ x ∈ C.P,
        x ≼ₜ follow x (((S.a.add p l).dir i).eval x) := by
      intro i hi x hx
      rw [Club.size_add] at hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
      · rw [Club.dir_add]; exact z _ hx
      · rw [Club.dir_old hi]; exact S.code i hi _ (c hx)
    let T : Stage := ⟨_,C,l,fun _ hx => sep _ (h hx),code⟩
    exact ⟨T,c,Club.Extends.add _ _ _,b,e,z,r,t,v,fun _ hx => m _ (h hx)⟩

theorem Transition.pull {D : Cond S.a} (h : D.P ⊆ S.P)
    (e : Transition F p j (S.reduce D h) T) : Transition F p j S T :=
  ⟨e.sub.trans h,e.keep,e.growth,e.length,e.recover,e.marker⟩

theorem Transition.no_zero (e : Transition F p j S T) (hx : x ∈ T.P)
    (hi : i ≤ j) : ¬ Computes (F i) Zero (marks x) := by
  obtain ⟨_,h,_,m⟩ := e.marker
  exact no_predict (m _ hx) (hi.trans h)

theorem Transition.track (e : Transition F p j S T) (hx : x ∈ T.P)
    (hy : Path x y) (hi : i ≤ j) (t : Computes (F i) y (marks x)) :
    ∃ k < S.a.size, pref (route x y) T.len = pref ((S.a.dir k).eval x) T.len := by
  obtain ⟨r,n,g,m⟩ := e.marker
  obtain ⟨k,w⟩ := must_special (m _ hx) (hi.trans n) hy t
  exact ⟨k,w.1,w.track (T.D.legal _ hx).1 hy g⟩

variable {f : ℕ → Stage} {q : ℕ → Table}

theorem fixed_guide (seq : ∀ j, Transition F (q j) j (f j) (f (j+1)))
    (hx : ∀ j, x ∈ (f j).P) (hy : Path x y)
    (e : Computes (F i) y (marks x)) :
    ∃ k < (f i).a.size, route x y = ((f i).a.dir k).eval x := by
  obtain ⟨k,hk,b⟩ := (seq i).track (hx _) hy le_rfl e
  have step (n : ℕ) (hn : i ≤ n) : k < (f n).a.size ∧ (f n).a.dir k = (f i).a.dir k ∧
      pref (route x y) (f (n+1)).len = pref (((f n).a.dir k).eval x) (f (n+1)).len := by
    induction n,hn using Nat.le_induction with
    | base => exact ⟨hk,rfl,b⟩
    | succ j h ih =>
      obtain ⟨a,c,d⟩ := ih
      have s := seq j
      have p := seq (j+1)
      have ks := lt_of_lt_of_le a s.keep.size
      have g := s.keep.dir _ a
      obtain ⟨l,u,z⟩ := p.track (hx _) hy (by omega : i ≤ j+1) e
      have r : k = l := by
        by_contra w
        apply (f (j+1)).sep _ (hx _) k ks l u w
        rw [g,← d]; exact pref_mono z p.growth
      exact ⟨ks,g.trans c,r.symm ▸ z⟩
  refine ⟨k,hk,pref_unique fun n => ?_⟩
  have a := step (max i n) (le_max_left _ _)
  have r := pref_mono a.2.2 ((le_max_right i n).trans (seq _).length)
  rwa [a.2.1] at r

theorem chain_target (seq : ∀ j, Transition F (q j) j (f j) (f (j+1)))
    (sur : Function.Surjective F) (all : Function.Surjective q)
    (st : ∀ j, ∀ x ∈ (f (j+1)).P, Settled (F j) x)
    (tt : ∀ j, ∀ x ∈ (f (j+1)).P, Handles (q j).bits x) :
    ∃ x, Target x := by
  have sub : Antitone fun j => (f j).P := antitone_nat_of_succ_le fun j => (seq j).sub
  obtain ⟨x,hx⟩ := EC.nested (P:=fun j => (f j).P)
    (fun j => (f j).D.ec) sub (fun j => (f j).D.nonempty)
    (s:=widths) (fun _ h => ((f 0).D.legal _ h).1)
  have l := (f 0).D.legal _ (hx 0)
  refine ⟨x,l,?_,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨u,t⟩ := ((marks_tr x).trans h).program
    obtain ⟨i,rfl⟩ := sur u
    exact (seq i).no_zero (hx _) le_rfl t
  · apply ttBelow_of_settled
    intro e
    obtain ⟨i,rfl⟩ := sur e
    exact st _ _ (hx _)
  · intro e
    obtain ⟨i,rfl⟩ := all e
    exact tt _ _ (hx _)
  · intro e
    obtain ⟨i,rfl⟩ := all e
    exact (seq i).recover _ (hx _)
  · intro y hy xy
    obtain ⟨u,t⟩ := ((marks_tr x).trans xy).program
    obtain ⟨i,rfl⟩ := sur u
    obtain ⟨k,_,eq⟩ := fixed_guide seq hx hy t
    have a := hy.follow_route l.1
    rw [eq] at a
    rw [← a]
    exact follow_tr (TR.refl _) (Table.tr _ _)

end Stage

def Bounding := ∀ {a : Club} (D : Cond a) (e : Prog),
  ∃ E : Cond a, E.P ⊆ D.P ∧ ∀ x ∈ E.P, Settled e x

def Separation := ∀ {a : Club} (D : Cond a) (p : Table),
  ∃ E : Cond a, E.P ⊆ D.P ∧ ∀ x ∈ E.P, Handles p.bits x

theorem assembly (bound : Bounding) (sep : Separation) : ∃ x, Target x := by
  obtain ⟨F,sur⟩ := exists_surjective_nat Prog
  obtain ⟨q,all⟩ := exists_surjective_nat Table
  have one (j : ℕ) (S : Stage) : ∃ T, Stage.Transition F (q j) j S T ∧
      (∀ x ∈ T.P, Settled (F j) x) ∧ ∀ x ∈ T.P, Handles (q j).bits x := by
    obtain ⟨D,h,e⟩ := bound S.D (F j)
    obtain ⟨E,k,v⟩ := sep D (q j)
    have b : E.P ⊆ S.P := k.trans h
    obtain ⟨T,t⟩ := (S.reduce E b).transition F (q j) j
    exact ⟨T,Stage.Transition.pull b t,fun _ g => e _ (k (t.sub g)),fun _ g => v _ (t.sub g)⟩
  choose g h using one
  let f := loop Stage.init g
  exact Stage.chain_target (f:=f) (fun i => (h i (f i)).1) sur all
    (fun i => (h i (f i)).2.1) (fun i => (h i (f i)).2.2)

end Yates

end

end

/-! ## File Yates/Batch.lean -/

section

/-!
# Disjoint refinements by computable search

Taking an infinite, computable batch of disjoint refinements
while keeping infinitely many fresh levels.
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

structure Gaps (A : Grid a) where
  start : ℕ → ℕ
  bl : ℕ → Bl
  sc : C start
  bc : C bl
  free : ∀ i, A.Free (start i)
  change : ∀ i, Demand A (start i+1) (start (i+1)) (bl i)

namespace Gaps

attribute [fun_prop] sc bc

variable (d : Gaps A)

theorem step (i : ℕ) : d.start i + 1 < d.start (i+1) := (d.change i).int.lt

theorem mono : StrictMono d.start :=
  strictMono_nat_of_lt_succ fun i => lt_trans (Nat.lt_succ_self _) (d.step i)

theorem grow (i) : i ≤ d.start i := d.mono.id_le i

def bound (n : ℕ) := Nat.find (show ∃ i, n ≤ d.start i from ⟨n,d.grow n⟩)

@[fun_prop] theorem cbound : C d.bound := by
  exact C.findN (p:=fun n i => n ≤ d.start i) (by fun_prop) fun n => ⟨n,d.grow n⟩

@[simp] theorem bound_start (i) : d.bound (d.start i) = i := by
  unfold bound
  refine le_antisymm (Nat.find_min' _ le_rfl) (d.mono.le_iff_le.mp ?_)
  exact Nat.find_spec (show ∃ j, d.start i ≤ d.start j from ⟨i,le_rfl⟩)

def cut (n : ℕ) := ExLT (n+1) (fun i => n = d.start i ∨ n = d.start i+1)
def edge (n : ℕ) := mux (n = d.start (d.bound n)) (fresh a n) (d.bl (d.bound (n-1)))

theorem ccut : C d.cut := by unfold cut; fun_prop
theorem cedge : C d.edge := by unfold edge; fun_prop

theorem pt (i) : Interval d.cut (d.start i) (d.start i+1) :=
  ⟨⟨i,Nat.lt_succ_of_le (d.grow i),.inl rfl⟩,
    ⟨i,Nat.lt_succ_of_le (le_trans (d.grow _) (Nat.le_succ _)),.inr rfl⟩,Nat.lt_succ_self _⟩

theorem inA (n) (h : d.cut n) : A.cut n := by
  obtain ⟨i,_,rfl|rfl⟩ := h
  · exact (d.free i).1.left
  · exact (d.free i).1.right

theorem adj (i) : Adj d.cut (d.start i+1) (d.start (i+1)) := by
  refine ⟨⟨(d.pt i).right,(d.pt (i+1)).left,d.step i⟩,?_⟩
  intro j p q h
  obtain ⟨k,_,g⟩ := h
  rcases le_or_gt k i with e|e
  · have := d.mono.monotone e; omega
  · have : d.start (i+1) ≤ d.start k := d.mono.monotone e; omega

theorem edge_start (i) : d.edge (d.start i) = fresh a (d.start i) := by simp [edge,mux]

theorem edge_gap (i) : d.edge (d.start i+1) = d.bl i := by
  have h : d.start i+1 ≠ d.start (d.bound (d.start i+1)) := by
    generalize d.bound _ = j
    rcases le_or_gt j i with e|e
    · have := d.mono.monotone e; omega
    · have t : d.start (i+1) ≤ d.start j := d.mono.monotone e; have := d.step i; omega
  simp [edge,mux,h]

theorem edge_ok (p : Adj d.cut r t) : Demand A r t (d.edge r) := by
  obtain ⟨i,_,g⟩ := p.1.left
  have l := p.1.lt
  rcases g with rfl|rfl
  · have e : t = d.start i + 1 := by
      by_contra h
      exact p.2 _ (Nat.lt_succ_self _) (by omega) (d.pt i).right
    rw [d.edge_start,e,← (d.free _).2]
    exact A.original (d.free _).1
  · have e : t = d.start (i+1) := by
      rcases lt_trichotomy t (d.start (i+1)) with x|x|x
      · exact ((d.adj i).2 _ l x p.1.right).elim
      · exact x
      · exact (p.2 _ (d.step i) x (d.pt _).left).elim
    rw [d.edge_gap,e]; exact d.change _

def grid : Grid a :=
  Grid.ofEdge _ d.cut d.edge d.ccut d.cedge (fun _ _ p => (d.edge_ok p).st)
    (fun j => ⟨_,d.grow j,d.pt j,d.edge_start j⟩)

theorem refines : d.grid.Refines A := by
  refine Grid.refine_of_adj d.inA ?_
  intro r t p
  change Adj d.cut r t at p
  rw [grid,Grid.ofEdge_adj p]
  exact (d.edge_ok p).below

theorem holds {x : RealN} (h : Obeys d.grid x) (i : ℕ) :
    pref x (d.start (i+1)) ∈ (d.bl i).E := by
  have e := h _ _ (d.adj i).1
  rwa [grid,Grid.ofEdge_adj (d.adj i),d.edge_gap] at e

end Gaps

scoped notation "BatchTest" => (ℕ × ℕ × ℕ × Bl × ℕ → Prop)
abbrev BatchData := ℕ × ℕ × Bl × ℕ

namespace Batch

def Valid (A : Grid a) (p : BatchTest) (q : ℕ × ℕ) (z : BatchData) :=
  q.2+1 < z.1 ∧ Demand A z.1 z.2.1 z.2.2.1 ∧ p (q.1,z)

theorem validC {p : BatchTest} (hp : C p) (A : Grid a) :
    C fun u : (ℕ × ℕ) × BatchData => Valid A p u.1 u.2 := by unfold Valid; fun_prop

variable {p : BatchTest}
  {g : ℕ × ℕ → BatchData} {f : ℕ → ℕ} {d : ℕ → ℕ}

def beginAt (u : ℕ) (f : ℕ → ℕ) (g : ℕ × ℕ → BatchData) (i : ℕ) :=
  loop u (fun j r => f (g (j,r)).2.1) i

theorem beginC (u : ℕ) (hf : C f) (hg : C g) : C (beginAt u f g) := by
  unfold beginAt; fun_prop

def gap (A : Grid a) (d : ℕ → ℕ) (g : ℕ × ℕ → BatchData) (i : ℕ) :=
  let z := g (i,d i)
  Bl.comp a z.2.1 (Bl.comp a z.1 (A.span (d i+1) z.1) z.2.2.1) (A.span z.2.1 (d (i+1)))

theorem gapC (A : Grid a) (hd : C d) (hg : C g) : C (gap A d g) := by
  unfold gap; fun_prop

theorem change (v : ∀ q, Valid A p q (g q)) (fr : ∀ i, A.Free (d i))
    (lt : ∀ i, (g (i,d i)).2.1 < d (i+1)) (i : ℕ) :
    Demand A (d i+1) (d (i+1)) (gap A d g i) := by
  obtain ⟨b,q,_⟩ := v (i,d i)
  exact ((A.original ⟨(fr i).1.right,q.int.left,b⟩).comp q).comp
    (A.original ⟨q.int.right,(fr _).1.left,lt i⟩)

theorem mid (lt : ∀ i, (g (i,d i)).2.1 < d (i+1)) {i : ℕ}
    (h : pref x (d (i+1)) ∈ (gap A d g i).E) :
    pref x (g (i,d i)).2.1 ∈ (g (i,d i)).2.2.1.E := by
  unfold gap at h
  dsimp only at h
  rw [Bl.comp_E,take_pref _ (lt i).le,Bl.comp_E] at h
  exact h.2.1

end Batch

open Batch in
theorem Cond.batch (D : Cond a) {p : BatchTest} (hp : C p)
    (h : ∀ i j : ℕ, ∃ r t X b, j+1 < r ∧ Demand D.grid r t X ∧ p (i,r,t,X,b)) :
    ∃ E : Cond a, E.P ⊆ D.P ∧ ∃ m u : ℕ → ℕ, C m ∧ C u ∧ ∀ i, i ≤ m i ∧
      ∃ t X, Demand D.grid (m i) t X ∧ p (i,m i,t,X,u i) ∧ ∀ x ∈ E.P, pref x t ∈ X.E := by
  obtain ⟨g,hg,v⟩ := C.choose (p:=Valid D.grid p) (validC hp _) (by
    intro q
    obtain ⟨r,t,X,b,f⟩ := h q.1 q.2
    exact ⟨(r,t,X,b),f⟩)
  obtain ⟨f,hf,s⟩ := C.choose (p:=fun i n => i < n ∧ D.grid.Free n)
    (by fun_prop) (fun j => D.grid.plentiful (j+1))
  let d := beginAt (f 0) f g
  have hd : C d := beginC _ hf hg
  have fr (i) : D.grid.Free (d i) := by
    cases i with
    | zero => exact (s 0).2
    | succ i => exact (s _).2
  have lt (i) : (g (i,d i)).2.1 < d (i+1) := (s _).1
  let B : Gaps D.grid := ⟨d,gap D.grid d g,hd,gapC _ hd hg,fr,change v fr lt⟩
  let E := D.refine B.refines
  have m : C (fun i => (g (i,d i)).1) := by fun_prop
  have u : C (fun i => (g (i,d i)).2.2.2) := by fun_prop
  refine ⟨E,fun _ z => z.1,_,_,m,u,?_⟩
  intro i
  obtain ⟨b,q,t⟩ := v (i,d i)
  have r : i ≤ d i := B.grow i
  refine ⟨r.trans ((Nat.le_succ _).trans b.le),_,_,q,t,?_⟩
  intro x e
  exact mid (d:=d) (A:=D.grid) (i:=i) lt (B.holds e.2 i)

end Yates

end

end

/-! ## File Yates/Bound.lean -/

section

/-!
# Bounding total computations

Uniform bounds along a condition. Either divergence on one
input has room on a tail, or the finite convergence certificates
can be found on disjoint intervals by total computable searches.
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

def Never (e : Prog) (i : ℕ) (x : RealN) := ∀ k, ans e i (pref x k) = 0

theorem EC.never (e : Prog) (i : ℕ) : EC {x | Never e i x} :=
  ⟨fun w => ans e i w = 0,by fun_prop,fun _ => Iff.rfl⟩

namespace Approx

def Halt (A : Approx P) (e : Prog) (i t : ℕ) (X : Bl) (m : ℕ) : Prop :=
  t ≤ m ∧ All (A.level m) (fun w => IfP (w.take t ∈ X.E) (ans e i w ≠ 0))

@[fun_prop] theorem haltC (A : Approx P) (e : Prog) {i t m : I → ℕ} {X : I → Bl}
    (hi : C i) (ht : C t) (hX : C X) (hm : C m) :
    C fun z => A.Halt e (i z) (t z) (X z) (m z) := by unfold Halt; fun_prop

variable {B : Approx P} {e : Prog}

theorem Halt.correct (h : B.Halt e i t X m) (p : x ∈ P) (u : pref x t ∈ X.E) :
    ans e i (pref x m) ≠ 0 := h.2 _ (B.path p m) (by rwa [take_pref x h.1])

theorem halt_of (B : Approx P) (e : Prog)
    (h : ∀ x ∈ P, pref x t ∈ X.E → ¬ Never e i x) : ∃ m, B.Halt e i t X m := by
  by_contra! bad
  have p (j : ℕ) : ∃ w ∈ B.level (max t j), w.take t ∈ X.E ∧ ans e i w = 0 := by
    by_contra! q
    exact bad (max t j) ⟨le_max_left _ _,q⟩
  choose w hw s f using p
  obtain ⟨x,hx,g⟩ := B.compact' hw (fun _ => le_max_right _ _)
  have b (j) : t ≤ (w j).length ∧ j ≤ (w j).length := by rw [B.len (hw j)];omega
  apply h _ hx
  · obtain ⟨j,a⟩ := (g t).exists
    rw [← a,pref_pad_of_le (b j).1]; exact s j
  · intro k
    obtain ⟨j,u,v⟩ := ((late k).and (g k)).exists
    rw [← v,pref_pad_of_le (u.trans (b j).2)]
    by_contra r
    exact r ((ans_mono r).symm.trans (f j))

end Approx

theorem bounding : Bounding := by
  intro a D e
  by_cases p : ∃ i n, Room (D.P ∩ {x | Never e i x}) (D.grid.tail n)
  · obtain ⟨i,n,h⟩ := p
    exact ⟨(D.tail n).cut (EC.never e i) h,fun _ x => x.1,fun _ x => .inl ⟨i,x.2⟩⟩
  push_neg at p
  obtain ⟨B⟩ := D.levels
  let test : BatchTest := fun z => B.Halt e z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have c : C test := by unfold test; fun_prop
  have g (i j : ℕ) : ∃ r t X b, j+1 < r ∧ Demand D.grid r t X ∧ test (i,r,t,X,b) := by
    obtain ⟨r,t,X,h,v⟩ := not_room.mp (p i (j+2))
    have l := h.of_refines (D.grid.tail_refines _)
    have d (x) (hx : x ∈ D.P) (u : pref x t ∈ X.E) : ¬ Never e i x :=
      fun z => v x ⟨hx,z⟩ u
    obtain ⟨m,a⟩ := B.halt_of e d
    exact ⟨_,_,_,m,h.int.left.1,l,a⟩
  obtain ⟨E,h,m,u,_,b,l⟩ := D.batch c g
  refine ⟨E,h,fun x hx => .inr ⟨u,b,?_⟩⟩
  intro i
  obtain ⟨t,X,_,a,q⟩ := (l i).2
  exact Approx.Halt.correct (B:=B) (e:=e) (i:=i) (m:=u i) (t:=t) (X:=X) a (h hx) (q x hx)

end Yates

end

end

/-! ## File Yates/Site.lean -/

section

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

end

end

/-! ## File Yates/Separate.lean -/

section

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

end

end

/-! ## File Yates/Degrees.lean -/

section

/-!
# The ordinary Turing degrees

Mathlib's `TuringDegree` allows partial oracle functions. We take its
suborder of degrees of characteristic functions. Every total function
represents an element of this suborder, using the set coding its graph.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R

variable {x y z : RealN} {A B : Set ℕ}

def chi (A : Set ℕ) (i : ℕ) : ℕ := if i ∈ A then 1 else 0

def setClass (A : Set ℕ) : TuringDegree :=
  toAntisymmetrization TuringReducible (tot (chi A))

abbrev Degree := ↥(Set.range setClass)

def setDegree (A : Set ℕ) : Degree := ⟨setClass A,A,rfl⟩

def degree (x : RealN) : Degree :=
  ⟨toAntisymmetrization TuringReducible (tot x),by
    let A := {n : ℕ | x n.unpair.1 = n.unpair.2}
    have c : chi A = graph x := by funext n; simp [chi,A,graph,mux]
    refine ⟨A,?_⟩
    unfold setClass; rw [c]
    apply le_antisymm
    · exact graph_tr x
    · exact tr_graph x⟩

theorem setDegree_eq (A : Set ℕ) : setDegree A = degree (chi A) := rfl

theorem setDegree_surjective : Function.Surjective setDegree := by
  rintro ⟨_,A,rfl⟩
  exact ⟨A,rfl⟩

theorem degree_surjective : Function.Surjective degree := by
  intro a
  obtain ⟨A,rfl⟩ := setDegree_surjective a
  exact ⟨chi A,rfl⟩

theorem degree_le : degree x ≤ degree y ↔ x ≼ₜ y := Iff.rfl

theorem degree_lt : degree x < degree y ↔ Strict x y := by
  rw [lt_iff_le_not_ge,degree_le,degree_le]; rfl

theorem setDegree_le : setDegree A ≤ setDegree B ↔
    TuringReducible (tot (chi A)) (tot (chi B)) := Iff.rfl

instance degreeBot : OrderBot Degree where
  bot := degree Zero
  bot_le a := by
    obtain ⟨x,rfl⟩ := degree_surjective a
    exact degree_le.mpr (R.toTR (C.const 0).rel)

theorem degree_zero : degree Zero = ⊥ := rfl

theorem setDegree_empty : setDegree ∅ = ⊥ := by
  have t : chi ∅ = Zero := by funext n; simp [chi,Zero]
  rw [setDegree_eq,t,degree_zero]

theorem degree_eq_bot : degree x = ⊥ ↔ x ≼ₜ Zero := by
  rw [← le_bot_iff,← degree_zero,degree_le]

theorem degree_atom : IsAtom (degree x) ↔ Minimal x := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun h => a (degree_eq_bot.mpr h),fun y l => ?_⟩
    by_cases q : x ≼ₜ y
    · exact Or.inr q
    · exact Or.inl (degree_eq_bot.mp (b _ (degree_lt.mpr ⟨l,q⟩)))
  · rintro ⟨a,b⟩
    refine ⟨fun h => a (degree_eq_bot.mp h),fun u l => ?_⟩
    obtain ⟨y,rfl⟩ := degree_surjective u
    have g := degree_lt.mp l
    exact degree_eq_bot.mpr ((b y g.1).resolve_right g.2)

def pairReal (x y : RealN) : RealN := fun n => Nat.pair (x n) (y n)

theorem pairReal_le : pairReal x y ≼ₜ z ↔ x ≼ₜ z ∧ y ≼ₜ z := by
  constructor
  · intro h
    have l : C (fun i : ℕ => i.unpair.1) := by fun_prop
    have r : C (fun i : ℕ => i.unpair.2) := by fun_prop
    have b := (R.oracle _).trans h
    constructor
    · apply R.toTR; exact (l.compR b).of_eq (by simp [pairReal])
    · apply R.toTR; exact (r.compR b).of_eq (by simp [pairReal])
  · rintro ⟨l,r⟩
    have a := ((R.oracle _).trans l).pair ((R.oracle _).trans r)
    unfold R at a
    exact a

theorem leastJoin (a b : Degree) :
    ∃ c, a ≤ c ∧ b ≤ c ∧ ∀ d, a ≤ d → b ≤ d → c ≤ d := by
  obtain ⟨x,rfl⟩ := degree_surjective a
  obtain ⟨y,rfl⟩ := degree_surjective b
  have h := pairReal_le.mp (TR.refl (pairReal x y))
  refine ⟨degree (pairReal x y),degree_le.mpr h.1,degree_le.mpr h.2,?_⟩
  intro d p q
  obtain ⟨z,rfl⟩ := degree_surjective d
  exact degree_le.mpr (pairReal_le.mpr ⟨degree_le.mp p,degree_le.mp q⟩)

instance degreeSup : SemilatticeSup Degree where
  sup a b := (leastJoin a b).choose
  le_sup_left a b := (leastJoin a b).choose_spec.1
  le_sup_right a b := (leastJoin a b).choose_spec.2.1
  sup_le a b := (leastJoin a b).choose_spec.2.2

theorem degree_pair (x y : RealN) : degree (pairReal x y) = degree x ⊔ degree y := by
  apply le_antisymm
  · obtain ⟨z,e⟩ := degree_surjective (degree x ⊔ degree y)
    rw [← e]
    exact degree_le.mpr (pairReal_le.mpr ⟨degree_le.mp (by rw [e]; exact le_sup_left),
      degree_le.mp (by rw [e]; exact le_sup_right)⟩)
  · have h := pairReal_le.mp (TR.refl (pairReal x y))
    exact sup_le (degree_le.mpr h.1) (degree_le.mpr h.2)

/-- The pointwise version of computable domination, equivalent to
eventual domination since finitely many values can be hard-coded. -/
def HyperimmuneFree (a : Degree) : Prop :=
  ∀ f : ℕ → ℕ, degree f ≤ a → ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, f n ≤ g n

theorem Target.hyperimmuneFree (h : Target x) : HyperimmuneFree (degree x) := by
  intro f l
  obtain ⟨p,rfl⟩ := h.bound _ (degree_le.mp l)
  let g := fun i => (H (p.useN i)).sup fun w => p.run (i,w)
  have c : C g := by unfold g; fun_prop
  exact ⟨g,c.toComp,fun i => Finset.le_sup (f:=fun w => p.run (i,w)) (h.legal.hist _)⟩

/-- The cupping witness follows a prescribed binary address of degree
strictly above the constructed one. The address can be recovered from
the join by reading off the choices made on the path. -/
theorem Target.cupAt {d : RealN} (h : Target x) (hd : Binary d)
    (e : degree x < degree d) :
    degree (follow x d) < degree d ∧ degree x ⊔ degree (follow x d) = degree d := by
  have a : x ≼ₜ d := degree_le.mp e.le
  have b : degree (follow x d) ≤ degree d := degree_le.mpr (follow_tr a (TR.refl _))
  have u : degree x ⊔ degree (follow x d) = degree d := by
    refine le_antisymm (sup_le e.le b) ?_
    obtain ⟨z,t⟩ := degree_surjective (degree x ⊔ degree (follow x d))
    rw [← t]
    have l : degree x ≤ degree z := by rw [t]; exact le_sup_left
    have r : degree (follow x d) ≤ degree z := by rw [t]; exact le_sup_right
    have q := route_tr (degree_le.mp l) (degree_le.mp r)
    rw [route_follow h.legal.1 hd] at q
    exact degree_le.mpr q
  refine ⟨lt_of_le_not_ge b (fun k => ?_),u⟩
  have c := h.exclude _ (follow_path _ hd) (degree_le.mp (e.le.trans k))
  exact e.not_ge (k.trans (degree_le.mpr c))

def Cupping (a : Degree) : Prop := ∀ b : Degree, a < b → ∃ c < b, a ⊔ c = b

theorem chi_binary (A : Set ℕ) : Binary (chi A) := by
  intro n
  unfold chi
  split <;> decide

theorem Target.cupping (h : Target x) : Cupping (degree x) := by
  intro b e
  obtain ⟨A,rfl⟩ := setDegree_surjective b
  exact ⟨_,h.cupAt (chi_binary A) e⟩

theorem Cupping.noStrongCover {a : Degree} (h : Cupping a) :
    ¬∃ b : Degree, a < b ∧ ∀ c < b, c ≤ a := by
  rintro ⟨b,l,t⟩
  obtain ⟨c,g,e⟩ := h b l
  exact l.ne ((sup_eq_left.mpr (t c g)).symm.trans e)

end Yates

end

end

/-! ## File Yates.lean -/

section

/-!
# A minimal Turing degree without a strong minimal cover

* `Yates.main` gives a hyperimmune-free atom with the cupping property.
* `Yates.yates` and `Yates.negative_answer` answer the question in the degree order.
* `Yates.yates_sets` states the conclusion entirely in terms of sets of naturals
  and mathlib's Turing reducibility.

The proof of existence is in `Yates.Separate`. The order on degrees of sets
and its connection to total functions are in `Yates.Degrees`.
-/

set_option autoImplicit false
open Classical
namespace Yates

/-- A minimal hyperimmune-free degree with the cupping property. -/
theorem main :
    ∃ a : Degree, IsAtom a ∧ HyperimmuneFree a ∧ Cupping a := by
  obtain ⟨x,hx⟩ := exists_target
  exact ⟨_,degree_atom.mpr hx.minimal,hx.hyperimmuneFree,hx.cupping⟩

/-- Negative answer to Yates' question in the ordinary Turing degrees. -/
theorem yates :
    ∃ a : Degree, IsAtom a ∧ ¬ ∃ b : Degree, a < b ∧ ∀ c < b, c ≤ a := by
  obtain ⟨a,m,_,c⟩ := main
  exact ⟨a,m,c.noStrongCover⟩

theorem negative_answer :
    ¬ ∀ a : Degree, IsAtom a → ∃ b : Degree, a < b ∧ ∀ c < b, c ≤ a := by
  obtain ⟨a,m,n⟩ := yates
  exact fun h => n (h a m)

/-- The same result using just sets and mathlib's reducibility. The
statement expands both characteristic functions and both strict
inequalities. It does not mention any auxiliary definition of this project. -/
theorem yates_sets :
    let R := fun A B : Set ℕ => TuringReducible
      (fun n => Part.some (if n ∈ A then 1 else 0))
      (fun n => Part.some (if n ∈ B then 1 else 0))
    ∃ A : Set ℕ, ¬ R A ∅ ∧
      (∀ C : Set ℕ, R C A → R C ∅ ∨ R A C) ∧
      ¬ ∃ B : Set ℕ, R A B ∧ ¬ R B A ∧
        ∀ C : Set ℕ, R C B → ¬ R B C → R C A := by
  obtain ⟨a,m,q⟩ := yates
  obtain ⟨A,rfl⟩ := setDegree_surjective a
  refine ⟨A,?_,?_,?_⟩
  · intro t
    have l : setDegree A ≤ setDegree ∅ := setDegree_le.mpr t
    rw [setDegree_empty] at l
    exact m.1 (le_bot_iff.mp l)
  · intro C h
    rcases (setDegree_le.mpr h).eq_or_lt with e|e
    · exact Or.inr (setDegree_le.mp e.ge)
    · exact Or.inl (setDegree_le.mp (by rw [setDegree_empty,m.2 _ e]))
  · rintro ⟨B,h,k,u⟩
    apply q
    refine ⟨setDegree B,lt_of_le_not_ge (setDegree_le.mpr h)
      (fun g => k (setDegree_le.mp g)),?_⟩
    intro c l
    obtain ⟨C,rfl⟩ := setDegree_surjective c
    exact setDegree_le.mpr (u C (setDegree_le.mp l.le) (fun b => l.not_ge (setDegree_le.mpr b)))

end Yates

end

/-! ## File Yates/Antichain.lean -/

section

/-!
# Cupping by a whole antichain

Two distinct paths in the tree recover the history together. This
gives infinitely many pairwise incomparable witnesses below each
strict upper bound, with any two of them joining to that bound.
-/

set_option autoImplicit false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset

variable {x y z v d e : RealN} {n m : ℕ}

def jointHistory (n a b : ℕ) : Word :=
  (pick ((edges n).filter fun t => a ∈ vals t.2 ∧ b ∈ vals t.2)).1

theorem jointHistory_eq (hx : Legal x) (py : Path x y) (pz : Path x z) (u : y n ≠ z n) :
    jointHistory n (y n) (z n) = pref x n := by
  let E := (edges n).filter fun t => y n ∈ vals t.2 ∧ z n ∈ vals t.2
  have h : (pref x n,labels (x n)) ∈ E :=
    Finset.mem_filter.mpr ⟨hx.2 _,py.lab_mem hx n,pz.lab_mem hx n⟩
  obtain ⟨l,a,b⟩ := Finset.mem_filter.mp (pick_mem (s:=E) ⟨_,h⟩)
  have r : pick E = (pref x n,labels (x n)) := by
    by_contra! t
    have k := (rich n).2.1 _ l _ (hx.2 _) t
    exact u (Finset.card_le_one.mp k _
      (Finset.mem_inter.mpr ⟨a,py.lab_mem hx n⟩) _
      (Finset.mem_inter.mpr ⟨b,pz.lab_mem hx n⟩))
  exact congrArg Prod.fst r

theorem two_paths_tr (hx : Legal x) (py : Path x y) (pz : Path x z) (ne : y ≠ z)
    (a : y ≼ₜ v) (b : z ≼ₜ v) : x ≼ₜ v := by
  obtain ⟨k,g⟩ := ne_pref ne
  have f : C fun i : ℕ => i+k+1 := by fun_prop
  have r : C fun t : ℕ × ℕ × ℕ => pad (jointHistory (t.1+k+1) t.2.1 t.2.2) t.1 := by
    unfold jointHistory
    fun_prop
  have A := ((R.oracle _).trans a).comp f.rel
  have B := ((R.oracle _).trans b).comp f.rel
  refine R.toTR ((r.compR ((C.id (X:=ℕ)).rel.pair (A.pair B))).of_eq ?_)
  intro i
  have q : y (i+k+1) ≠ z (i+k+1) :=
    fun h => g (pref_mono (py.last_eq pz hx h) (by omega))
  rw [jointHistory_eq hx py pz q,pad_pref (by omega)]

theorem two_paths_degree (hx : Legal x) (py : Path x y) (pz : Path x z) (ne : y ≠ z) :
    degree x ≤ degree y ⊔ degree z := by
  obtain ⟨v,h⟩ := degree_surjective (degree y ⊔ degree z)
  rw [← h]
  exact degree_le.mpr (two_paths_tr hx py pz ne
    (degree_le.mp (by rw [h]; exact le_sup_left))
    (degree_le.mp (by rw [h]; exact le_sup_right)))

def tag (i : ℕ) (d : RealN) (j : ℕ) :=
  mux (j < i) 0 (mux (j = i) 1 (d (j-(i+1))))

theorem tag_binary (hd : Binary d) (i : ℕ) : Binary (tag i d) := by
  intro j
  unfold tag mux
  split
  · decide
  · split
    · decide
    · exact hd _

theorem tag_ne (d : RealN) (b : n < m) : tag n d ≠ tag m d := by
  intro h
  have := congrFun h n
  simp [tag,mux,b] at this

theorem tag_degree (i : ℕ) (d : RealN) : degree (tag i d) = degree d := by
  apply le_antisymm
  · have c : C fun p : ℕ × ℕ => mux (p.1 < i) 0 (mux (p.1 = i) 1 p.2) := by fun_prop
    have r : C fun j : ℕ => j-(i+1) := by fun_prop
    exact degree_le.mpr (c.compR ((C.id (X:=ℕ)).rel.pair ((R.oracle d).comp r.rel))).toTR
  · have c : C fun j : ℕ => j+(i+1) := by fun_prop
    refine degree_le.mpr (R.toTR (((R.oracle (tag i d)).comp c.rel).of_eq ?_))
    intro j
    have a : i < j+(i+1) := by omega
    simp [tag,mux,a.ne',a.not_ge,show ¬j+(i+1) < i from by omega]

theorem Target.path_join (h : Target x) (hd : Binary d) (he : Binary e)
    (ne : d ≠ e) (l : degree x < degree d) (q : degree d = degree e) :
    degree (follow x d) ⊔ degree (follow x e) = degree d := by
  have a := h.cupAt hd l
  have b := h.cupAt he (l.trans_eq q)
  have n : follow x d ≠ follow x e := by
    intro p
    apply ne
    rw [← route_follow h.legal.1 hd,← route_follow h.legal.1 he,p]
  have c := two_paths_degree h.legal (follow_path _ hd) (follow_path _ he) n
  refine le_antisymm (sup_le a.1.le (b.1.le.trans q.ge)) ?_
  exact a.2.ge.trans (sup_le c le_sup_left)

def FullAntichain (a b : Degree) : Prop :=
  ∃ f : ℕ → Degree, f 0 = a ∧ (∀ i, f i < b) ∧
    ∀ i j, i ≠ j → ¬ f i ≤ f j ∧ f i ⊔ f j = b

theorem Target.antichain (h : Target x) {b : Degree} (l : degree x < b) :
    FullAntichain (degree x) b := by
  obtain ⟨A,rfl⟩ := setDegree_surjective b
  let d := chi A
  let f : ℕ → Degree
    | 0 => degree x
    | i+1 => degree (follow x (tag i d))
  have val (i) : degree (tag i d) = setDegree A := tag_degree _ _
  have low (i) : f i < setDegree A := by
    cases i with
    | zero => exact l
    | succ i => exact (h.cupAt (tag_binary (chi_binary A) i)
        (l.trans_eq (val i).symm)).1.trans_eq (val i)
  have join (i j) (e : i ≠ j) : f i ⊔ f j = setDegree A := by
    have step (i) : f 0 ⊔ f (i+1) = setDegree A :=
      (h.cupAt (tag_binary (chi_binary A) i) (l.trans_eq (val i).symm)).2.trans (val i)
    match i,j with
    | 0,0 => contradiction
    | 0,j+1 => exact step j
    | i+1,0 => rw [sup_comm]; exact step i
    | i+1,j+1 =>
      have ne : tag i d ≠ tag j d := by
        rcases lt_or_gt_of_ne (show i ≠ j by omega) with a|a
        · exact tag_ne d a
        · exact (tag_ne d a).symm
      exact (h.path_join (tag_binary (chi_binary A) i) (tag_binary (chi_binary A) j) ne
        (l.trans_eq (val i).symm) ((val i).trans (val j).symm)).trans (val i)
  refine ⟨f,rfl,low,fun i j e => ⟨?_,join i j e⟩⟩
  intro k
  exact (low j).ne ((sup_eq_right.mpr k).symm.trans (join i j e))

theorem antichain :
    ∃ a : Degree, IsAtom a ∧ HyperimmuneFree a ∧ ∀ b > a, FullAntichain a b := by
  obtain ⟨x,h⟩ := exists_target
  exact ⟨degree x,degree_atom.mpr h.minimal,h.hyperimmuneFree,fun _ => h.antichain⟩

end Yates

end

end

/-! ## File Yates/Avoidance.lean -/

section

/-!
# Avoiding incorrect guesses

A wrong guess for the edge at row n is compatible with at most one
address of length n+1. We avoid these addresses, and an arbitrary
countable list of further reals, by diagonalizing with two surviving
prefixes at each level.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

namespace Escape

open Filter

theorem two_prefixes (B : ℕ → Finset Word) (b : ∀ n, (B n).card ≤ 2) (k : ℕ) :
    ∃ S : Finset Word, 2 ≤ S.card ∧
      ∀ u ∈ S, u ∈ Addr (k+1) ∧ ∀ n, 0 < n → n ≤ k → u.take (n+1) ∉ B n := by
  induction k with
  | zero => exact ⟨Addr 1,by simp [card_Addr],fun _ h => ⟨h,by intro n h h'; omega⟩⟩
  | succ k ih =>
    obtain ⟨S,c,q⟩ := ih
    let T := nextS S (Finset.range 2)
    refine ⟨T \ B (k+1),?_,?_⟩
    · have u := Finset.le_card_sdiff (B (k+1)) T
      have w : T.card = S.card * 2 := by simp [T]
      have := b (k+1)
      omega
    intro u hu
    obtain ⟨hu,h⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨w,hw,j,hj,rfl⟩ := mem_nextS.mp hu
    have g := q w hw
    have r := addr_len g.1
    refine ⟨Addr_extend.mpr ⟨g.1,Finset.mem_range.mp hj⟩,fun n hn l => ?_⟩
    rcases l.eq_or_lt with rfl|l
    · rwa [List.take_of_length_le (by simp [r])]
    · rw [List.take_append_of_le_length (by omega : n+1 ≤ w.length)]
      exact g.2 _ hn (by omega)

theorem escape (B : ℕ → Finset Word) (b : ∀ n, (B n).card ≤ 2) :
    ∃ d : RealN, Binary d ∧ ∀ n, 0 < n → pref d (n+1) ∉ B n := by
  have ok (k : ℕ) : ∃ u ∈ Addr (k+1),
      ∀ n, 0 < n → n ≤ k → u.take (n+1) ∉ B n := by
    obtain ⟨S,c,g⟩ := two_prefixes B b k
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨u,g _ hu⟩
  choose w hw g using ok
  have a (i : ℕ) : ∀ᶠ j in U, pad (w j) i ∈ Finset.range 2 := by
    filter_upwards [late i] with j hj
    exact vec_pad (s:=fun _ => Finset.range 2) (hw j) i (by omega)
  obtain ⟨d,q⟩ := extract (f:=fun j => pad (w j)) (fun i => ⟨_,a i⟩)
  refine ⟨d,fun i => Finset.mem_range.mp (q.fits (s:=fun _ => Finset.range 2) a i),?_⟩
  intro n hn
  obtain ⟨j,hj,r⟩ := ((late n).and (q (n+1))).exists
  rw [← r,pref_pad_of_le (by rw [addr_len (hw j)];omega)]
  exact g j n hn hj

theorem avoid (h : Target x) (B : ℕ → Finset Word) (b : ∀ n, (B n).card ≤ 1) :
    ∃ d : RealN, Binary d ∧ ¬ d ≼ₜ x ∧ ∀ n, 0 < n → pref d (n+1) ∉ B n := by
  obtain ⟨p,s⟩ := exists_surjective_nat Table
  let T := fun n => insert (pref ((p (n-1)).eval x) (n+1)) (B n)
  have t (n) : (T n).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (b n))
  obtain ⟨d,hd,f⟩ := escape T t
  refine ⟨d,hd,?_,fun n hn u => f n hn (Finset.mem_insert_of_mem u)⟩
  intro v
  obtain ⟨g,rfl⟩ := h.bound d v
  obtain ⟨i,rfl⟩ := s g
  apply f (i+1) (by omega)
  exact Finset.mem_insert.mpr (Or.inl rfl)

def guess (x : RealN) (n : ℕ) : Edge := (pref x n,labels (x n))
def code (x : RealN) (n : ℕ) := num (guess x n)

theorem guess_tr (x : RealN) : code x ≼ₜ x := by
  have c : C (fun p : Word × ℕ => num (p.1,labels p.2)) := by fun_prop
  exact (c.compR ((R.oracle x).prefR.pair (R.oracle x))).toTR

variable {φ : ℕ →. ℕ}

def wrong (x : RealN) (φ : ℕ →. ℕ) (n : ℕ) :=
  (Addr (n+1)).filter fun u => ∃ a ∈ φ n, ∃ t : Edge, t = readN a ∧
    t ∈ edges n ∧ t ≠ guess x n ∧ lab (labels (x n)) u ∈ vals t.2

theorem wrong_size (hx : Legal x) (φ : ℕ →. ℕ) (n : ℕ) : (wrong x φ n).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨p,a,g,_,rfl,y,ne,c⟩ := Finset.mem_filter.mp hu
  obtain ⟨q,b,h,_,rfl,_,_,d⟩ := Finset.mem_filter.mp hv
  obtain rfl := Part.mem_unique g h
  have f := edge_tuple (hx.2 n)
  exact f.injective p q (Finset.card_le_one.mp ((rich n).2.1 _ y _ (hx.2 n) ne)
    _ (Finset.mem_inter.mpr ⟨c,f.val p⟩) _ (Finset.mem_inter.mpr ⟨d,f.val q⟩))

theorem match_right (hd : Binary d) (u : ∀ n, 0 < n → pref d (n+1) ∉ wrong x φ n)
    {a : ℕ} (ha : a ∈ φ n) (hn : 0 < n) (c : readN a ∈ edges n)
    (v : follow x d n ∈ vals (readN (X:=Edge) a).2) :
    readN a = guess x n := by
  by_contra e
  exact u _ hn (Finset.mem_filter.mpr ⟨addr_pref hd _,a,ha,_,rfl,c,e,v⟩)

def Hit (e : Prog) (m : ℕ) : Edge :=
  readN (e.val (m.unpair.1,pref Zero m.unpair.2) - 1)

def Pass (e : Prog) (i m v : ℕ) : Prop :=
  i < m.unpair.1 ∧ 0 < e.val (m.unpair.1,pref Zero m.unpair.2) ∧
  Hit e m ∈ edges m.unpair.1 ∧ v ∈ vals (Hit e m).2

@[fun_prop] theorem hitC (e : Prog) : C (Hit e) := by
  have h := e.property
  unfold Hit Zero
  fun_prop

theorem passC (e : Prog) : C (fun q : (ℕ × ℕ) × ℕ => Pass e q.1.1 q.1.2 q.2) := by
  have h := e.property
  unfold Pass Zero
  fun_prop
theorem decode (h : Target x) (hd : Binary d)
    (wrong_guesses : ∀ n, 0 < n → pref d (n+1) ∉ wrong x φ n)
    (comp : Nat.Partrec φ) (often : ∀ i, ∃ n > i, code x n ∈ φ n) :
    x ≼ₜ follow x d := by
  obtain ⟨e,t⟩ := simulate (x:=Zero) comp.turingReducible
  let y := follow x d
  have p := follow_path x hd
  have useC : C (fun z : ℕ × ℕ => z.2.unpair.1) := by fun_prop
  have getC : C (fun z : ℕ × ℕ => pad (Hit e z.2).1 z.1) := by fun_prop
  apply R.toTR
  refine R.search (p:=fun i m => Pass e i m (y m.unpair.1))
    (f:=fun i m => pad (Hit e m).1 i)
    ((passC e).compR (C.id.rel.pair ((R.oracle y).comp useC.rel))) getC.rel ?_ ?_
  · intro i
    obtain ⟨n,hn,r⟩ := often i
    obtain ⟨s,b⟩ := ((t n).2 _ r).exists
    have q : Hit e (Nat.pair n s) = guess x n := by simp [Hit,b,code]
    refine ⟨Nat.pair n s, ?_⟩
    dsimp only [Pass] at ⊢
    dsimp only at b
    rw [q,Nat.unpair_pair,b]
    exact ⟨hn,Nat.succ_pos _,h.legal.2 n,p.lab_mem h.legal n⟩
  · intro i m g
    have t₁ := g.2.1
    have a := (t m.unpair.1).1 m.unpair.2 _ (Nat.sub_add_cancel (show 1 ≤ _ from t₁)).symm
    have r : Hit e m = guess x m.unpair.1 := match_right hd wrong_guesses a
      (Nat.zero_lt_of_lt g.1) g.2.2.1 (by simpa only [y,Hit] using g.2.2.2)
    dsimp only
    rw [r]
    exact pad_pref g.1

theorem eventual (h : Target x) (comp : Nat.Partrec φ) :
    ∃ N, ∀ n > N, code x n ∉ φ n := by
  obtain ⟨d,hd,v,w⟩ := avoid h (wrong x φ) (wrong_size h.legal φ)
  by_contra! often
  have q := h.exclude _ (follow_path _ hd) (decode h hd w comp often)
  have g := route_tr (TR.refl x) q
  rw [route_follow h.legal.1 hd] at g
  exact v g

end Escape

/-- An eventually different function with respect to *partial*
computable predictors. -/
theorem Target.avoidance (h : Target x) :
    ∃ f : RealN, f ≼ₜ x ∧ ∀ φ, Nat.Partrec φ → ∃ N, ∀ n > N, f n ∉ φ n :=
  ⟨Escape.code x, Escape.guess_tr x,fun _ => Escape.eventual h⟩

/-- The diagonal of mathlib's standard enumeration of partial recursive functions. -/
def diagonal (n : ℕ) : Part ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code n).eval n

theorem diagonal_part : Nat.Partrec diagonal :=
  Partrec.nat_iff.mp (Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) Computable.id)

def DNR (f : RealN) : Prop := ∀ n, f n ∉ diagonal n

theorem Target.dnr (h : Target x) : ∃ f, f ≼ₜ x ∧ DNR f := by
  obtain ⟨f,t,d⟩ := h.avoidance
  obtain ⟨N,b⟩ := d _ diagonal_part
  have e (i : ℕ) : ∃ k : ℕ, k ∉ diagonal i := by
    by_cases g : 0 ∈ diagonal i
    · exact ⟨1,fun h => Nat.zero_ne_one (Part.mem_unique g h)⟩
    · exact ⟨0,g⟩
  choose a ha using e
  let g (i : ℕ) := mux (N < i) (f i) (pad (pref a (N+1)) i)
  refine ⟨g,?_,?_⟩
  · have c : C fun p : ℕ × ℕ => mux (N < p.1) p.2 (pad (pref a (N+1)) p.1) := by fun_prop
    exact (c.compR (C.id.rel.pair ((R.oracle _).trans t))).toTR
  · intro i
    by_cases l : N < i
    · simpa [g,mux,l] using b _ l
    · simpa [g,mux,l,pad_pref (show i < N+1 by omega)] using ha i

/-- A map on program indices which changes the partial function computed. -/
def FPF (f : RealN) : Prop :=
  ∀ n, (Denumerable.ofNat Nat.Partrec.Code (f n)).eval ≠
    (Denumerable.ofNat Nat.Partrec.Code n).eval

theorem Target.fixedPointFree (h : Target x) : ∃ f, f ≼ₜ x ∧ FPF f := by
  obtain ⟨g,u,b⟩ := h.dnr
  let c := fun i => Encodable.encode (Nat.Partrec.Code.const i)
  have a : C c := by
    change C (fun i => Encodable.encode (Nat.Partrec.Code.const i))
    unfold C
    exact (Primrec.encode.comp Nat.Partrec.Code.primrec_const).to_comp
  refine ⟨fun n => c (g n),(a.compR ((R.oracle g).trans u)).toTR,?_⟩
  intro n e
  apply b n
  unfold diagonal
  rw [← e]
  simp [c,Nat.Partrec.Code.eval_const]

end Yates

end

end

/-! ## File Yates/Trees.lean -/

section

/-!
# Perfect trees and effective construction of branches

A tree is presented by a test on finite binary sequences. We allow a
perfect set of nodes to omit some prefixes. Our positive constructions
meet the given set of nodes at arbitrarily long prefixes. Our negative
results apply even to paths through the full downward closure.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

variable {T S : Word → Prop} {u w r : Word} {I J : Type} [D I] [D J]

theorem R.choose {p : I → J → Prop} (hp : R x fun z : I × J => p z.1 z.2)
    (h : ∀ i, ∃ j, p i j) : ∃ f : I → J, R x f ∧ ∀ i, p i (f i) := by
  have e (i) : ∃ n : ℕ, p i (readN n) := by
    obtain ⟨j,hj⟩ := h i
    exact ⟨num j,by simpa using hj⟩
  have c : C (fun z : I × ℕ => (z.1,readN (X:=J) z.2)) := by fun_prop
  exact ⟨_,C.readC.compR (R.findN (p:=fun i n => p i (readN n)) (hp.comp c.rel) e),
    fun i => Nat.find_spec (e i)⟩

theorem R.and {p q : I → Prop} (hp : R x p) (hq : R x q) :
    R x fun i => p i ∧ q i := by
  have c : C (fun z : Prop × Prop => z.1 ∧ z.2) := by fun_prop
  exact c.compR (hp.pair hq)

theorem R.implies {p q : I → Prop} (hp : R x p) (hq : R x q) :
    R x fun i => p i → q i := by
  have c : C (fun z : Prop × Prop => IfP z.1 z.2) := by fun_prop
  exact c.compR (hp.pair hq)

namespace Tree

def Ext (u w : Word) := u.length ≤ w.length ∧ w.take u.length = u

def Incomp (u w : Word) := ¬Ext u w ∧ ¬Ext w u

def On (y : RealN) (u : Word) := pref y u.length = u

def Fork (u v w : Word) := Ext u v ∧ Ext u w ∧ Incomp v w

structure Perfect (T : Word → Prop) : Prop where
  nonempty : ∃ u, T u
  binary : ∀ ⦃u⦄, T u → u ∈ Addr u.length
  split : ∀ ⦃u⦄, T u → ∃ v w, T v ∧ T w ∧ Fork u v w

def Branch (T : Word → Prop) (y : RealN) :=
  ∀ n, ∃ k ≥ n, T (pref y k)

def Through (T : Word → Prop) (y : RealN) :=
  ∀ n, ∃ u, T u ∧ Ext (pref y n) u

theorem Branch.through (h : Branch T y) : Through T y := by
  intro n
  obtain ⟨k,l,p⟩ := h n
  exact ⟨_,p,by simp [Ext,l,take_pref y l]⟩

theorem Branch.binary (h : Branch T y) (p : Perfect T) : Binary y := by
  intro i
  obtain ⟨k,l,m⟩ := h (i+1)
  have q := p.binary m
  rw [len_pref] at q
  exact Finset.mem_range.mp (pref_vec.mp q i l)

@[fun_prop] theorem extC {f g : I → Word} (hf : C f) (hg : C g) :
    C fun i => Ext (f i) (g i) := by unfold Ext; fun_prop

@[fun_prop] theorem forkC {f g j : I → Word} (hf : C f) (hg : C g) (hj : C j) :
    C fun i => Fork (f i) (g i) (j i) := by unfold Fork Incomp; fun_prop

@[refl] theorem Ext.refl (u : Word) : Ext u u := ⟨le_rfl,by simp⟩

theorem Ext.trans (p : Ext u w) (q : Ext w r) : Ext u r := by
  refine ⟨p.1.trans q.1,?_⟩
  have g := congrArg (List.take u.length) q.2
  simpa only [List.take_take,min_eq_left p.1,p.2] using g

theorem Ext.of_len (p : Ext u w) (e : u.length = w.length) : u = w :=
  p.2.symm.trans (List.take_of_length_le e.ge)

theorem Ext.by_len (p : Ext u r) (q : Ext w r) (e : u.length ≤ w.length) : Ext u w := by
  refine ⟨e,?_⟩
  rw [← q.2,List.take_take,min_eq_left e,p.2]

theorem On.restrict (p : On y w) (q : Ext u w) : On y u := by
  unfold On at *
  rw [← take_pref _ q.1,p,q.2]

theorem On.by_len (p : On y u) (q : On y w) (e : u.length ≤ w.length) : Ext u w := by
  refine ⟨e,?_⟩
  nth_rw 1 [← q]
  rw [take_pref _ e,p]

theorem on_pref (y : RealN) (n : ℕ) : On y (pref y n) := by simp [On]

theorem Fork.left (p : Fork u w r) : u.length < w.length :=
  lt_of_le_of_ne p.1.1 (fun e => p.2.2.1 (p.1.of_len e ▸ p.2.1))

theorem Fork.flip (p : Fork u w r) : Fork u r w := ⟨p.2.1,p.1,p.2.2.symm⟩

theorem Fork.miss (p : Fork u w r) (y : RealN) : ¬ On y w ∨ ¬ On y r := by
  by_contra! h
  rcases le_total w.length r.length with l|l
  · exact p.2.2.1 (h.1.by_len h.2 l)
  · exact p.2.2.2 (h.2.by_len h.1 l)

variable {l : ℕ → Word}

structure Chain (T : Word → Prop) (l : ℕ → Word) : Prop where
  mem : ∀ n, T (l n)
  ext : ∀ n, Ext (l n) (l (n+1))
  grow : ∀ n, (l n).length < (l (n+1)).length

def limit (l : ℕ → Word) (i : ℕ) := pad (l (i+1)) i

theorem Chain.on (h : Chain T l) (i : ℕ) : On (limit l) (l i) := by
  have a : StrictMono fun n => (l n).length := strictMono_nat_of_lt_succ h.grow
  have b {i j} (t : i ≤ j) : Ext (l i) (l j) := by
    induction j,t using Nat.le_induction with
    | base => exact Ext.refl _
    | succ j _ ih => exact ih.trans (h.ext j)
  unfold On
  rw [← pref_pad (l i)]
  rw [len_pref]
  apply pref_eq.mpr
  intro j hj
  have u : j < (l (j+1)).length := a.id_le _
  have p {m n} (e : m ≤ n) (w : j < (l m).length) : pad (l m) j = pad (l n) j := by
    have r : On (pad (l n)) (l n) := pref_pad _
    have q := r.restrict (b e)
    nth_rw 1 [← q]
    exact pad_pref w
  rcases le_total (j+1) i with e|e
  · exact p e u
  · exact (p e hj).symm

theorem Chain.branch (h : Chain T l) : Branch T (limit l) := by
  have a : StrictMono fun n => (l n).length := strictMono_nat_of_lt_succ h.grow
  intro n
  exact ⟨_,a.id_le n,by rw [h.on]; exact h.mem _⟩

theorem limit_tr (h : R x l) : limit l ≼ₜ x := by
  have c : C (fun z : Word × ℕ => pad z.1 z.2) := by fun_prop
  have e : C fun i : ℕ => i+1 := by fun_prop
  exact (c.compR ((h.comp e.rel).pair C.id.rel)).toTR

theorem chain_of (h : T u) {f : ℕ → Word → Word}
    (q : ∀ n w, T w → T (f n w) ∧ Ext w (f n w) ∧ w.length < (f n w).length) :
    Chain T (loop u f) := by
  have t (n) : T (loop u f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact (q n _ ih).1
  exact ⟨t,fun n => (q n _ (t n)).2.1,fun n => (q n _ (t n)).2.2⟩

theorem loopR {f : ℕ → Word → Word}
    (c : R x fun z : ℕ × Word => f z.1 z.2) (v : Word) : R x (loop v f) := by
  have d : C (fun z : ℕ × ℕ × Word => z.2) := by fun_prop
  exact R.loopC (f:=fun _ => f) (C.const v).rel (c.comp d.rel) C.id.rel

theorem Perfect.splitR (p : Perfect T) (t : R x T) :
    ∃ f : Word → Word × Word, R x f ∧
      ∀ u, T u → T (f u).1 ∧ T (f u).2 ∧ Fork u (f u).1 (f u).2 := by
  have c : C (fun q : Word × Word × Word => q.1) := by fun_prop
  have l : C (fun q : Word × Word × Word => q.2.1) := by fun_prop
  have r : C (fun q : Word × Word × Word => q.2.2) := by fun_prop
  have e : C (fun q : Word × Word × Word => Fork q.1 q.2.1 q.2.2) := by fun_prop
  apply R.choose (p:=fun u w => T u → T w.1 ∧ T w.2 ∧ Fork u w.1 w.2)
    ((t.comp c.rel).implies ((t.comp l.rel).and ((t.comp r.rel).and e.rel)))
  intro u
  by_cases h : T u
  · obtain ⟨v,w,k⟩ := p.split h
    exact ⟨(v,w),fun _ => k⟩
  · exact ⟨([],[]),fun q => (h q).elim⟩

theorem Perfect.has_branch (p : Perfect T) (t : R x T) (h : T u) :
    ∃ y, y ≼ₜ x ∧ Branch T y ∧ On y u := by
  obtain ⟨f,c,q⟩ := p.splitR t
  let fn : ℕ → Word → Word := fun _ w => (f w).1
  have e : Chain T (loop u fn) := chain_of h (fun _ w hw =>
    ⟨(q w hw).1,(q w hw).2.2.1,(q w hw).2.2.left⟩)
  have a : C (fun q : Word × Word => q.1) := by fun_prop
  have b : C (fun q : ℕ × Word => q.2) := by fun_prop
  have g : R x (loop u fn) := loopR (f:=fn) (a.compR (c.comp b.rel)) u
  exact ⟨_,limit_tr g,e.branch,e.on 0⟩

theorem Perfect.diagonal (p : Perfect T) (list : ℕ → RealN) :
    ∃ y, Branch T y ∧ ∀ i, y ≠ list i := by
  have d (n : ℕ) (w : Word) : ∃ r,
      T w → T r ∧ Ext w r ∧ w.length < r.length ∧ ¬On (list n) r := by
    by_cases h : T w
    · obtain ⟨v,w,a,b,g⟩ := p.split h
      rcases g.miss (list n) with k|k
      · exact ⟨v,fun _ => ⟨a,g.1,g.left,k⟩⟩
      · exact ⟨w,fun _ => ⟨b,g.flip.1,g.flip.left,k⟩⟩
    · exact ⟨[],fun e => (h e).elim⟩
  choose f g using d
  obtain ⟨u,h⟩ := p.nonempty
  have e : Chain T (loop u f) := chain_of h fun n w b =>
    ⟨(g n w b).1,(g n w b).2.1,(g n w b).2.2.1⟩
  refine ⟨_,e.branch,fun i l => (g i _ (e.mem i)).2.2.2 ?_⟩
  rw [← l]
  exact e.on (i+1)

def oracle (T : Word → Prop) (n : ℕ) := num (T (readN n))
def deg (T : Word → Prop) := degree (oracle T)

theorem red : deg T ≤ degree x ↔ R x T := by
  rw [deg,degree_le]
  unfold R; rfl

theorem self (T : Word → Prop) : R (oracle T) T := red.mp le_rfl

def Pointed (T : Word → Prop) := ∀ y, Branch T y → deg T ≤ degree y

def TreeBasis (a : Degree) := ∀ T : Word → Prop, Perfect T → deg T ≤ a →
  ∃ S : Word → Prop, Perfect S ∧ deg S ≤ a ∧ (∀ w, S w → T w) ∧ Pointed S

def PerfectlyConeAvoiding (a : Degree) :=
  ∃ T : Word → Prop, Perfect T ∧ deg T ≤ a ∧
    ∀ y, Branch T y → ¬ a ≤ degree y

theorem no_pointed (h : Target x) (t : Perfect T) (p : Pointed T)
    (l : deg T ≤ degree x)
    (cmp : ∀ y, Branch T y → (y ≼ₜ x ↔ x ≼ₜ y)) : False := by
  obtain ⟨u,b⟩ := t.nonempty
  obtain ⟨y,d,r,_⟩ := t.has_branch (self T) b
  have c : x ≼ₜ oracle T :=
    ((cmp _ r).mp (d.trans (degree_le.mp l))).trans d
  obtain ⟨q,s⟩ := exists_surjective_nat Table
  obtain ⟨z,g,n⟩ := t.diagonal (fun i => (q i).eval x)
  have e := (cmp _ g).mpr (c.trans (degree_le.mp (p _ g)))
  obtain ⟨a,f⟩ := h.bound _ e
  obtain ⟨i,rfl⟩ := s a
  exact n i f.symm

end Tree
end Yates

end

end

/-! ## File Yates/LabelTree.lean -/

section

/-!
# The perfect tree of binary encodings of label paths

The first n bits of the graph of a numerical path depend on only its
first n values. We use this to convert the label tree into a binary tree
without changing the degrees of the individual paths.
-/

set_option autoImplicit false
set_option maxHeartbeats 40000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

variable {T S : Word → Prop} {u w r : Word} {I J : Type} [D I] [D J]

theorem Target.compare_path (h : Target x) (p : Path x y) :
    y ≼ₜ x ↔ x ≼ₜ y := by
  refine ⟨fun e => ?_,h.exclude y p⟩
  obtain ⟨q,t⟩ := h.bound _ (route_tr (TR.refl x) e)
  have g := h.recover q
  have b : Binary (q.eval x) := t.symm ▸ p.binary h.legal.1
  rw [Table.bits_eq_of_binary b,t,p.follow_route h.legal.1] at g
  exact g

namespace Tree

def labelsAt (x : RealN) (u : Word) :=
  Ex (V (pref x u.length)) (fun w => pref (graph (pad w)) u.length = u)

theorem labelsAt_red (x : RealN) : R x (labelsAt x) := by
  have c : C fun z : Word × Word =>
      Ex (V z.2) (fun w => pref (graph (pad w)) z.1.length = z.1) := by
    unfold graph
    fun_prop
  have q : C (fun w : Word => w.length) := by fun_prop
  unfold labelsAt
  have t := c.compR ((C.id (X:=Word)).rel.pair ((R.oracle x).prefR.comp q.rel))
  exact t

theorem pref_graph (x : RealN) (n : ℕ) :
    pref (graph (pad (pref x n))) n = pref (graph x) n := by
  apply pref_eq.mpr
  intro i hi
  unfold graph
  rw [pad_pref ((Nat.unpair_left_le _).trans_lt hi)]

theorem labelsAt_pref (p : Path x y) (n) : labelsAt x (pref (graph y) n) := by
  unfold labelsAt
  rw [len_pref]
  exact ⟨_,p n,pref_graph y n⟩

theorem labelsAt_spec :
    labelsAt x u ↔ ∃ d, Binary d ∧ On (graph (follow x d)) u := by
  constructor
  · rintro ⟨w,hw,b⟩
    obtain ⟨v,hv,rfl⟩ := (memV _ _).mp hw
    rw [len_pref] at hv
    have t : Binary (pad v) := by
      intro i
      by_cases e : i < v.length
      · exact Finset.mem_range.mp (vec_pad (s:=fun _ => Finset.range 2) hv i
          (e.trans_eq (addr_len hv)))
      · rw [pad,getD_ge (le_of_not_gt e)]; decide
    refine ⟨pad v,t,?_⟩
    unfold On
    rw [← pref_graph,follow_pref,show pref (pad v) u.length = v from
      (congrArg (pref (pad v)) (addr_len hv).symm).trans (pref_pad v)]
    exact b
  · rintro ⟨d,hd,h⟩
    exact (show pref (graph (follow x d)) u.length = u from h) ▸
      labelsAt_pref (follow_path x hd) u.length

theorem labelsAt_ext (b : labelsAt x w) (e : Ext u w) : labelsAt x u := by
  obtain ⟨d,hd,g⟩ := labelsAt_spec.mp b
  exact labelsAt_spec.mpr ⟨d,hd,g.restrict e⟩

theorem binary_of_on (h : Binary y) (g : On y u) : u ∈ Addr u.length := by
  have t := addr_pref h u.length
  rwa [g] at t

theorem graph_fixed (x : RealN) (h : On (graph (follow x d)) u)
    (q : pref d u.length = pref e u.length) : On (graph (follow x e)) u := by
  unfold On at *
  rw [← pref_graph] at h ⊢
  rw [follow_pref,q,← follow_pref] at h
  exact h

def change (d : RealN) (n a : ℕ) : RealN := fun i => if i = n then a else d i

theorem change_binary (h : Binary d) (n : ℕ) (b : m < 2) : Binary (change d n m) := by
  intro i
  unfold change
  split
  · exact b
  · exact h _

theorem change_prefix (d : RealN) (n m : ℕ) :
    pref d n = pref (change d n m) n :=
  pref_eq.mpr fun _ hi => (if_neg hi.ne).symm

theorem pref_incomp (u : pref y n ≠ pref z n) : Incomp (pref y n) (pref z n) :=
  ⟨fun e => u (e.of_len (by simp)),fun e => u (e.of_len (by simp)).symm⟩

theorem labelsAt_perfect (l : Legal x) : Perfect (labelsAt x) := by
  have a : Binary Zero := by intro; exact Nat.zero_lt_succ _
  refine ⟨⟨_,labelsAt_pref (follow_path x a) 0⟩,?_,?_⟩
  · intro u h
    obtain ⟨d,_,g⟩ := labelsAt_spec.mp h
    exact binary_of_on (graph_binary _) g
  intro u h
  obtain ⟨d,hd,g⟩ := labelsAt_spec.mp h
  let f := fun i => graph (follow x (change d u.length i))
  have p (i) (b : i < 2) := follow_path x (change_binary hd u.length b)
  have v (i) : On (f i) u := graph_fixed x g (change_prefix d _ i)
  have ne : f 0 ≠ f 1 := by
    intro e
    have q : Function.Injective graph := by
      intro y z r
      funext i
      have o := congrFun r (Nat.pair i (z i))
      simpa [graph,mux] using o
    have eq := q e
    have r := congrArg (route x) eq
    rw [route_follow l.1 (change_binary hd _ (by decide : 0 < 2)),
        route_follow l.1 (change_binary hd _ (by decide : 1 < 2))] at r
    simpa [change] using congrFun r u.length
  obtain ⟨n,t⟩ := ne_pref ne
  let k := max n u.length
  have r (i) : Ext u (pref (f i) k) :=
    (v i).by_len (on_pref _ _) (by simp [k])
  exact ⟨_,_,labelsAt_pref (p 0 (by decide)) k,labelsAt_pref (p 1 (by decide)) k,
    r 0,r 1,pref_incomp (fun e => t (pref_mono e (le_max_left _ _)))⟩

theorem label_limit (l : Legal x) (p : Through (labelsAt x) y) :
    ∃ z, Path x z ∧ graph z = y := by
  have e (n : ℕ) : ∃ w ∈ V (pref x n), pref (graph (pad w)) n = pref y n := by
    obtain ⟨u,hu,g⟩ := p n
    have t := labelsAt_ext hu g
    unfold labelsAt at t
    rwa [len_pref] at t
  choose w hw q using e
  obtain ⟨z,t⟩ := extract_words (m:=fun j => j)
    (fun j => V_sub (l.hist _) (hw j)) (fun _ => le_rfl)
  refine ⟨z,lim_memV (f:=fun _ => x) (m:=fun j => j) hw (fun _ => le_rfl)
    (fun _ => by simp) t,?_⟩
  funext i
  obtain ⟨j,b,r⟩ := ((later i).and (t.at i.unpair.1)).exists
  have v := pref_eq.mp (q j) i b
  unfold graph at *
  rwa [r] at v

theorem compare (h : Target x) (p : Through (labelsAt x) y) : y ≼ₜ x ↔ x ≼ₜ y := by
  obtain ⟨z,hz,rfl⟩ := label_limit h.legal p
  exact ⟨fun b => ((h.compare_path hz).mp ((tr_graph z).trans b)).trans (tr_graph z),
    fun b => (graph_tr z).trans ((h.compare_path hz).mpr (b.trans (graph_tr z)))⟩

theorem no_subtree (h : Target x) (s : Perfect S) (l : deg S ≤ degree x)
    (sub : ∀ y, Branch S y → Through (labelsAt x) y) : ¬Pointed S :=
  fun p => no_pointed h s p l (fun y hy => compare h (sub y hy))

end Tree

theorem Target.not_basis (h : Target x) : ¬Tree.TreeBasis (degree x) := by
  intro b
  obtain ⟨U,p,d,u,q⟩ := b _ (Tree.labelsAt_perfect h.legal) (Tree.red.mpr (Tree.labelsAt_red x))
  refine Tree.no_subtree h p d ?_ q
  intro y hy n
  obtain ⟨v,a,t⟩ := hy.through n
  exact ⟨_,u _ a,t⟩

end Yates

end

end

/-! ## File Yates/Schedule.lean -/

section

/-!
# Computable bounds on splitting

For a perfect tree computable in a hyperimmune-free degree, alternate
levels are reserved for extending a node sufficiently far and for
choosing a fork. The two steps allow trees that omit intermediate nodes.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

variable {T S : Word → Prop} {u w r : Word} {I J : Type} [D I] [D J]

namespace Tree

structure Schedule (T : Word → Prop) where
  g : ℕ → ℕ
  c : C g
  inc : StrictMono g
  fork : ∀ k u, T u → u.length ≤ g k →
    ∃ v w, T v ∧ T w ∧ Fork u v w ∧ v.length ≤ g (k+1) ∧ w.length ≤ g (k+1)

attribute [fun_prop] Schedule.c

theorem Perfect.schedule (p : Perfect T) (t : R x T) (hx : HyperimmuneFree (degree x)) :
    Nonempty (Schedule T) := by
  obtain ⟨f,a,e⟩ := p.splitR t
  let r := fun z : Word × Word => max z.1.length z.2.length
  have c : C r := by unfold r; fun_prop
  let b : ℕ → ℕ := fun i => r (f (readN i))
  have q : b ≼ₜ x := by
    have k := c.compR a
    unfold R at k
    exact k
  obtain ⟨h,ch,hb⟩ := hx b (degree_le.mpr q)
  have cc : C h := by unfold C; exact ch
  let G (n : ℕ) :=
    n+1 + ((Finset.range (n+1)).biUnion Addr).sup (fun v => h (num v))
  have cG : C G := by unfold G; fun_prop
  let g := loop 0 (fun _ => G)
  have cg : C g := by unfold g; fun_prop
  have inc : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro i
    change g i < G (g i)
    unfold G
    omega
  refine ⟨⟨g,cg,inc,?_⟩⟩
  intro k u hu l
  have a := hb (num u)
  unfold b at a
  rw [D.read_num] at a
  have v : h (num u) ≤ g (k+1) := by
    change h (num u) ≤ G (g k)
    exact le_trans (Finset.le_sup (f:=fun v => h (num v))
      (Finset.mem_biUnion.mpr ⟨u.length,Finset.mem_range.mpr (Nat.lt_succ_of_le l),
        p.binary hu⟩)) (Nat.le_add_left _ _)
  obtain ⟨l,r,h⟩ := e u hu
  exact ⟨_,_,l,r,h,(max_le_iff.mp (a.trans v)).1,(max_le_iff.mp (a.trans v)).2⟩

namespace Schedule

def time (L : Schedule T) (k : ℕ) := L.g (2*k)
def cap (L : Schedule T) (k : ℕ) := L.g (2*k+1)
def Slot (L : Schedule T) (k : ℕ) (w : Word) :=
  T w ∧ L.time k ≤ w.length ∧ w.length ≤ L.cap k

variable (L : Schedule T)

@[fun_prop] theorem timeC : C L.time := by unfold time; fun_prop
@[fun_prop] theorem capC : C L.cap := by unfold cap; fun_prop

theorem mono : StrictMono L.time := fun _ _ a => L.inc (by omega)
theorem cap_mono : StrictMono L.cap := fun _ _ a => L.inc (by omega)
theorem early (k : ℕ) : L.time k < L.cap k := L.inc (by omega)
theorem gap (k : ℕ) : L.cap k < L.time (k+1) := L.inc (by omega)

theorem reach (k : ℕ) (hu : T u) (l : u.length ≤ L.g k) :
    ∃ w, T w ∧ Ext u w ∧ L.g k ≤ w.length ∧ w.length ≤ L.g (k+1) := by
  generalize e : L.g k - u.length = d
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    rcases l.eq_or_lt with b|b
    · exact ⟨u,hu,Ext.refl _,b.ge,b.le.trans (L.inc.monotone (by omega))⟩
    obtain ⟨v,w,hv,_,s,j,_⟩ := L.fork k u hu l
    rcases le_total (L.g k) v.length with q|q
    · exact ⟨v,hv,s.1,q,j⟩
    have := s.left
    obtain ⟨z,y,a,c,r⟩ := ih (L.g k-v.length) (by omega) hv q rfl
    exact ⟨z,y,s.1.trans a,c,r⟩

theorem steer (k : ℕ) (hu : T u) (l : u.length ≤ L.cap k) (z : RealN) :
    ∃ w, Ext u w ∧ L.Slot (k+1) w ∧ w.take (L.time (k+1)) ≠ pref z (L.time (k+1)) := by
  have a : ∃ v, T v ∧ Ext u v ∧ v.length ≤ L.time (k+1) ∧ ¬On z v := by
    obtain ⟨v,w,hv,hw,f,b,c⟩ := L.fork _ _ hu l
    rw [show 2*k+1+1 = 2*(k+1) by omega] at b c
    rcases f.miss z with r|r
    · exact ⟨_,hv,f.1,b,r⟩
    · exact ⟨_,hw,f.flip.1,c,r⟩
  obtain ⟨v,hv,e,d,f⟩ := a
  obtain ⟨w,hw,b,c,m⟩ := L.reach _ hv d
  refine ⟨w,e.trans b,⟨hw,c,m⟩,?_⟩
  intro j
  apply f
  unfold On
  rw [← take_pref z d,← j,List.take_take,min_eq_left d,b.2]

theorem stepR (t : R x T) :
    ∃ f : ℕ × Word → Word, R x f ∧
      ∀ z : ℕ × Word, (T z.2 ∧ z.2.length ≤ L.cap z.1) →
        Ext z.2 (f z) ∧ L.Slot (z.1+1) (f z) := by
  let P (z : ℕ × Word) (w : Word) :=
    (T z.2 ∧ z.2.length ≤ L.cap z.1) → Ext z.2 w ∧ L.Slot (z.1+1) w
  have h : R x fun q : (ℕ × Word) × Word => P q.1 q.2 := by
    have c : C fun q : (ℕ × Word) × Word => q.1.2 := by fun_prop
    have r : C fun q : (ℕ × Word) × Word => q.2 := by fun_prop
    unfold P Slot
    exact ((t.comp c.rel).and (C.rel (by fun_prop))).implies
      ((C.rel (by fun_prop)).and ((t.comp r.rel).and (C.rel (by fun_prop))))
  apply R.choose (p:=P) h
  intro z
  by_cases g : T z.2 ∧ z.2.length ≤ L.cap z.1
  · obtain ⟨w,b,q,_⟩ := L.steer _ g.1 g.2 Zero
    exact ⟨w,fun _ => ⟨b,q⟩⟩
  · exact ⟨[],fun u => (g u).elim⟩

/-- The branch has a sample in every sufficiently late slot. -/
theorem trace (t : R x T) (h : T u) :
    ∃ y, y ≼ₜ x ∧ Branch T y ∧ On y u ∧
      ∀ k > u.length, ∃ v, On y v ∧ L.Slot k v := by
  obtain ⟨f,c,q⟩ := L.stepR t
  let fn (i : ℕ) (w : Word) := f (u.length+i,w)
  let l := loop u fn
  have ok (i) : T (l i) ∧ (l i).length ≤ L.cap (u.length+i) := by
    induction i with
    | zero => exact ⟨h,L.cap_mono.id_le _⟩
    | succ i ih =>
      have a := (q (u.length+i,l i) ih).2
      exact ⟨a.1,a.2.2⟩
  have s (i) : Ext (l i) (l (i+1)) ∧ L.Slot (u.length+i+1) (l (i+1)) :=
    q (u.length+i,l i) (ok i)
  have ch : Chain T l := ⟨fun i => (ok i).1,fun i => (s i).1,fun i =>
    ((ok i).2.trans_lt (L.gap _)).trans_le (s i).2.2.1⟩
  have b : C (fun q : ℕ × Word => (u.length+q.1,q.2)) := by fun_prop
  have d := loopR (f:=fn) (c.comp b.rel) u
  refine ⟨_,limit_tr d,ch.branch,ch.on 0,?_⟩
  intro k e
  obtain ⟨i,a⟩ := Nat.exists_eq_add_of_le (show u.length+1 ≤ k from e)
  rw [show k = u.length+i+1 by omega]
  exact ⟨_,ch.on _,(s i).2⟩

end Schedule
end Tree
end Yates

end

end

/-! ## File Yates/Programs.lean -/

section

/-!
# Finite computations of the standard numbered programs

At a computable sequence y, a fixed least index eventually has no
competitor of smaller index on its initial segments.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

variable {T S : Word → Prop} {u w r : Word} {I J : Type} [D I] [D J]

namespace Numbering
open Nat.Partrec Encodable Denumerable

variable {i j s t k : ℕ}

def prog (i : ℕ) := (ofNat Code i).eval

def out (i s j : ℕ) := encode (Code.evaln s (ofNat Code i) j)

theorem outC : C fun p : ℕ × ℕ × ℕ => out p.1 p.2.1 p.2.2 := by
  let a : ℕ → ℕ := fun n => n.unpair.1
  let b : ℕ → ℕ := fun n => n.unpair.2
  have ha : Computable a := Computable.fst.comp Computable.unpair
  have hb : Computable b := Computable.snd.comp Computable.unpair
  have r := Primrec.encode.to_comp.comp (Code.primrec_evaln.to_comp.comp
    (((ha.comp hb).pair ((Computable.ofNat Code).comp ha)).pair (hb.comp hb)))
  unfold C
  simpa only [show ∀ n, readN (X:=ℕ × ℕ × ℕ) n =
    (a n,a (b n),b (b n)) from by
      intro n
      unfold dProd
      rfl,num_nat] using r

@[fun_prop] theorem runC {f g h : I → ℕ} (hf : C f) (hg : C g) (hh : C h) :
    C fun r => out (f r) (g r) (h r) := outC.comp (hf.pair (hg.pair hh))

def approx (i s j : ℕ) := out i s j - 1

def Done (i s n : ℕ) := AllLT n fun j => 0 < out i s j

@[fun_prop] theorem approxC {f g h : I → ℕ} (hf : C f) (hg : C g) (hh : C h) :
    C fun r => approx (f r) (g r) (h r) := by unfold approx; fun_prop

@[fun_prop] theorem doneC {f g h : I → ℕ} (hf : C f) (hg : C g) (hh : C h) :
    C fun r => Done (f r) (g r) (h r) := by unfold Done; fun_prop

theorem mem_iff {v : ℕ} : v ∈ Code.evaln s (ofNat Code i) j ↔ out i s j = v+1 := by
  unfold out
  cases Code.evaln s (ofNat Code i) j <;> simp

theorem Done.sound (e : Done i s n) (b : j < n) : approx i s j ∈ prog i j :=
  Code.evaln_sound ((mem_iff (s:=s)).mpr (by unfold approx; have := e j b; omega))

theorem Done.agree (a : Done i s n) (b : Done i t n) :
    pref (approx i s) n = pref (approx i t) n :=
  pref_eq.mpr fun _ l => Part.mem_unique (a.sound l) (b.sound l)

def Index (i : ℕ) (y : RealN) := ∀ j, y j ∈ prog i j

theorem Index.matching (a : Index i y) (h : Done i s n) :
    pref (approx i s) n = pref y n :=
  pref_eq.mpr fun j hj => Part.mem_unique (h.sound hj) (a j)

theorem Index.halt (a : Index i y) (n : ℕ) : ∃ s, Done i s n := by
  induction n with
  | zero => exact ⟨0,fun j l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨s,b⟩ := ih
    obtain ⟨t,e⟩ := Code.evaln_complete.mp (a n)
    refine ⟨max s t,?_⟩
    intro j hj
    have h : y j ∈ Code.evaln (max s t) (ofNat Code i) j := by
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|l
      · exact Code.evaln_mono (le_max_right _ _) e
      have u := pref_eq.mp (a.matching b) j l
      rw [← u]
      apply Code.evaln_mono (le_max_left _ _)
      apply mem_iff.mpr
      unfold approx; have := b _ l; omega
    rw [mem_iff.mp h]; omega

theorem has_index (c : C y) : ∃ i, Index i y := by
  obtain ⟨e,h⟩ := Code.exists_code.mp (Partrec.nat_iff.mp c.toComp)
  refine ⟨encode e,fun n => ?_⟩
  simp [prog,h,tot]
theorem least (c : C y) : ∃ i k, Index i y ∧
    ∀ j < i, ∀ n ≥ k, ∀ s, Done j s n → pref (approx j s) n ≠ pref y n := by
  let i := Nat.find (has_index c)
  have low (j) (b : j < i) : ∃ t, y t ∉ prog j t := by
    by_contra! h
    exact Nat.find_min (has_index c) b h
  choose! t g using low
  let k := (Finset.range i).sup t + 1
  refine ⟨i,k,Nat.find_spec (has_index c),fun j b n hn s d e => ?_⟩
  have u : t j < n := lt_of_lt_of_le (Nat.lt_succ_of_le
    (Finset.le_sup (f:=t) (Finset.mem_range.mpr b))) hn
  exact g j b ((pref_eq.mp e _ u) ▸ d.sound u)

end Numbering
end Yates

end

end

/-! ## File Yates/PathColor.lean -/

section

/-!
# Reading finitely many colors along computable paths

We adapt the partial coloring idea from Lemma 2.5 of A. E. M. Lewis,
*On a question of Slaman and Groszek*. For each input we use a separate
search. Our application only needs to read one number on infinitely
many inputs, so we can omit the nested enumeration of tree guesses.

Index i is allotted a block of consecutive splitting intervals. A trial
is a pair of a program and a stage. The first successful trial has a
simulation long enough for its block and agrees up to the block's start.
Its color records how long the agreement lasts.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

variable {T S : Word → Prop} {u w r : Word} {I J : Type} [D I] [D J]

namespace Tree

open Numbering

structure Reader (T : Word → Prop) extends Schedule T where
  K : ℕ → ℕ
  ck : C K

attribute [fun_prop] Reader.ck

namespace Reader

variable (L : Reader T) {i j k s r a : ℕ}

def base (n i : ℕ) := n+i*(L.K n+2)
def depth (n i : ℕ) := L.time (L.base n i)
def upto (n i a : ℕ) := L.time (L.base n i+a)

theorem start (n i) : n ≤ L.base n i := Nat.le_add_right _ _

theorem next (n i) : L.base n (i+1) = L.base n i + L.K n + 2 := by
  unfold base
  rw [Nat.succ_mul]
  omega

theorem base_inc (n : ℕ) : StrictMono (L.base n) :=
  strictMono_nat_of_lt_succ (fun i => by rw [L.next]; omega)

theorem depth_inc (n : ℕ) : StrictMono (L.depth n) := L.mono.comp (L.base_inc n)
theorem least_depth (n i) : n ≤ L.depth n i :=
  (L.start n i).trans (L.mono.id_le _)

theorem within (h : a ≤ L.K n) (i : ℕ) : L.upto n i (a+1) < L.depth n (i+1) := by
  apply L.mono
  rw [L.next]
  omega

theorem upto_mono (n i) : StrictMono (L.upto n i) :=
  fun _ _ h => L.mono (Nat.add_lt_add_left h _)

@[fun_prop] theorem depthC {i j : I → ℕ} (hi : C i) (hj : C j) :
    C fun z => L.depth (i z) (j z) := by unfold depth base; fun_prop

@[fun_prop] theorem uptoC {i j k : I → ℕ} (hi : C i) (hj : C j) (hk : C k) :
    C fun z => L.upto (i z) (j z) (k z) := by unfold upto base; fun_prop

def Runs (n r : ℕ) := Done r.unpair.1 r.unpair.2 (L.depth n (r.unpair.1+1))

def Agrees (n r : ℕ) (y : RealN) (a : ℕ) :=
  pref y (L.upto n r.unpair.1 a) =
  pref (approx r.unpair.1 r.unpair.2) (L.upto n r.unpair.1 a)

def Works (n r : ℕ) (y : RealN) := L.Runs n r ∧ L.Agrees n r y 0

def First (n r : ℕ) (y : RealN) :=
  L.Works n r y ∧ AllLT r (fun q => ¬L.Works n q y)

def color (n r : ℕ) (y : RealN) :=
  ((Finset.range (L.K n+1)).filter (L.Agrees n r y)).sup (fun i => i)

def Win (n r a : ℕ) (w : Word) :=
  L.depth n (r+1) ≤ w.length ∧ L.First n r (pad w) ∧ L.color n r (pad w) = a

section
variable {f g h : I → ℕ} {z : I → ℕ → ℕ}

@[fun_prop] theorem runsC (hf : C f) (hg : C g) :
    C fun i => L.Runs (f i) (g i) := by unfold Runs; fun_prop

@[fun_prop] theorem agreesC (hf : C f) (hg : C g)
    (hz : C fun p : I × ℕ => z p.1 p.2) (hh : C h) :
    C fun i => L.Agrees (f i) (g i) (z i) (h i) := by unfold Agrees; fun_prop

@[fun_prop] theorem worksC (hf : C f) (hg : C g)
    (hz : C fun p : I × ℕ => z p.1 p.2) :
    C fun i => L.Works (f i) (g i) (z i) := by unfold Works; fun_prop

@[fun_prop] theorem firstC (hf : C f) (hg : C g)
    (hz : C fun p : I × ℕ => z p.1 p.2) :
    C fun i => L.First (f i) (g i) (z i) := by unfold First; fun_prop

@[fun_prop] theorem colorC (hf : C f) (hg : C g)
    (hz : C fun p : I × ℕ => z p.1 p.2) :
    C fun i => L.color (f i) (g i) (z i) := by unfold color; fun_prop

@[fun_prop] theorem winC {v : I → Word} (hf : C f) (hg : C g) (hh : C h) (hv : C v) :
    C fun i => L.Win (f i) (g i) (h i) (v i) := by unfold Win; fun_prop

end
theorem agree_zero : L.Agrees n r y 0 ↔
    pref y (L.depth n r.unpair.1) = pref (approx r.unpair.1 r.unpair.2) (L.depth n r.unpair.1) :=
  Iff.rfl

theorem color_eq (b : a ≤ L.K n) (e : L.Agrees n r y a)
    (f : ¬L.Agrees n r y (a+1)) : L.color n r y = a := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    by_contra! s
    exact f (pref_mono (Finset.mem_filter.mp hi).2 ((L.upto_mono _ _).monotone s))
  · exact Finset.le_sup (f:=fun i => i)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le b),e⟩)

theorem works_match (b : i ≤ r) (t : pref y (L.depth n (r+1)) = pref z (L.depth n (r+1))) :
    L.Works n i y ↔ L.Works n i z := by
  unfold Works
  rw [L.agree_zero,L.agree_zero,pref_mono t ((L.depth_inc n).monotone
    ((Nat.unpair_left_le i).trans (b.trans (Nat.le_succ _))))]

theorem color_match (t : pref y (L.depth n (r+1)) = pref z (L.depth n (r+1))) :
    L.color n r y = L.color n r z := by
  unfold color
  congr 1
  apply Finset.filter_congr
  intro i h
  have b := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  have e : L.upto n r.unpair.1 i ≤ L.depth n (r+1) := by
    exact le_trans ((L.upto_mono _ _).monotone (Nat.le_succ i))
      ((L.within b _).le.trans ((L.depth_inc _).monotone (Nat.succ_le_succ (Nat.unpair_left_le _))))
  unfold Agrees
  rw [pref_mono t e]

variable {L} in
theorem Win.read (e : L.Win n r a w) (h : On y w) : L.First n r y ∧ L.color n r y = a := by
  have t := pref_mono ((pref_pad w).trans h.symm) e.1
  obtain ⟨_,⟨b,q⟩,g⟩ := e
  refine ⟨⟨(L.works_match le_rfl t).mp b,fun i hi u => q _ hi ?_⟩,?_⟩
  · exact (L.works_match hi.le t).mpr u
  · exact (L.color_match t).symm.trans g

theorem unique (p : L.First n i y) (q : L.First n j y) : i = j := by
  rcases lt_trichotomy i j with b|b|b
  · exact (q.2 i b p.1).elim
  · exact b
  · exact (p.2 j b q.1).elim

theorem succeed (h : Index i y) (s : ℕ) (t : Done i s (L.depth n (i+1))) :
    L.Works n (Nat.pair i s) y := by
  unfold Works Runs
  rw [L.agree_zero,Nat.unpair_pair]
  exact ⟨t,pref_mono (h.matching t).symm ((L.depth_inc n).monotone (Nat.le_succ _))⟩

theorem total {y : ℕ → ℕ} (c : C y) :
    ∃ g : ℕ → ℕ, C g ∧ ∀ n r a w, L.Win n r a w → On y w → g n = a := by
  obtain ⟨i,d⟩ := has_index c
  have e (n) : ∃ r, L.Works n r y := by
    obtain ⟨s,t⟩ := d.halt (L.depth n (i+1))
    exact ⟨_,L.succeed d _ t⟩
  let f := fun n => Nat.find (e n)
  have hc : C f := C.findN (p:=fun n r => L.Works n r y) (by fun_prop) e
  refine ⟨fun n => L.color n (f n) y,by fun_prop,fun n r a w b h => ?_⟩
  have u : L.First n (f n) y := ⟨Nat.find_spec (e n),fun _ l => Nat.find_min (e n) l⟩
  have t := b.read h
  dsimp only
  rw [L.unique u t.1]; exact t.2

end Reader
end Tree
end Yates

end

end

/-! ## File Yates/ColorDensity.lean -/

section

/-!
# Density of prescribed colors

Follow a computable branch long enough that smaller program indices
cannot match it. Split off in the requested interval of its least
program. Each later index threatens only one prefix, and distinct
indices are assigned disjoint intervals, leaving time to avoid them.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

variable {T S : Word → Prop} {u w r : Word} {I J : Type} [D I] [D J]

namespace Tree
open Numbering

theorem Ext.take (h : Ext u w) (e : n ≤ u.length) : w.take n = u.take n := by
  simpa only [List.take_take,min_eq_left e] using congrArg (List.take n) h.2

namespace Reader

variable (L : Reader T) {i j k s a : ℕ}

def Stop (n j : ℕ) (w : Word) :=
  ∀ s, Done j s (L.depth n (j+1)) →
    w.take (L.depth n j) ≠ pref (approx j s) (L.depth n j)

theorem stop_next (d : L.Slot k w) (n : ℕ) :
    ∃ z, Ext w z ∧ L.Slot (k+1) z ∧
      ∀ j, L.base n j = k+1 → L.Stop n j z := by
  by_cases b : ∃ j s, L.base n j = k+1 ∧ Done j s (L.depth n (j+1))
  · obtain ⟨j,s,e,f⟩ := b
    obtain ⟨z,q,u,v⟩ := L.steer k d.1 d.2.2 (approx j s)
    refine ⟨z,q,u,fun i t m g => ?_⟩
    obtain rfl := (L.base_inc n).injective (t.trans e.symm)
    have p := pref_mono (g.agree f) ((L.depth_inc n).monotone (Nat.le_succ i))
    rw [p,depth,t]; exact v
  · obtain ⟨z,q,u,_⟩ := L.steer k d.1 d.2.2 Zero
    exact ⟨z,q,u,fun j t m h => (b ⟨j,m,t,h⟩).elim⟩

theorem evade (d : L.Slot k w) (h : k ≤ m) (n : ℕ) :
    ∃ z, Ext w z ∧ L.Slot m z ∧
      ∀ j, k < L.base n j → L.base n j ≤ m → L.Stop n j z := by
  induction m,h using Nat.le_induction with
  | base => exact ⟨w,.refl _,d,fun _ c t => (c.not_ge t).elim⟩
  | succ m _ ih =>
    obtain ⟨v,b,c,r⟩ := ih
    obtain ⟨z,f,g,t⟩ := L.stop_next c n
    refine ⟨z,b.trans f,g,fun j a h => ?_⟩
    rcases h.eq_or_lt with e|l
    · exact t _ e
    have v := Nat.le_of_lt_succ l
    intro s h
    rw [f.take (n:=L.depth n j) ((L.mono.monotone v).trans c.2.1)]
    exact r _ a v _ h

theorem displace (b : a ≤ L.K n) (u₀ : On y w) (d : L.Slot (L.base n i+a) w)
    (m : ℕ) (h : i ≤ m) :
    ∃ z, T z ∧ Ext w z ∧ L.depth n (m+1) ≤ z.length ∧
      pref (pad z) (L.upto n i a) = pref y (L.upto n i a) ∧
      pref (pad z) (L.upto n i (a+1)) ≠ pref y (L.upto n i (a+1)) ∧
      ∀ j, i < j → j ≤ m → L.Stop n j z := by
  obtain ⟨v,bv,cv,tv⟩ := L.steer _ d.1 d.2.2 y
  have l : L.base n i+a+1 < L.base n (i+1) := by rw [L.next]; omega
  have u := l.le.trans ((L.base_inc n).monotone (Nat.succ_le_succ h))
  obtain ⟨z,q,f,g⟩ := L.evade cv u n
  have e := bv.trans q
  refine ⟨z,f.1,e,f.2.1,?_,?_,fun j l' h' => g _ (l.trans_le ((L.base_inc n).monotone l'))
    ((L.base_inc n).monotone (h'.trans (Nat.le_succ _)))⟩
  · have t : On (pad z) z := pref_pad _
    have y := t.restrict e
    exact pref_mono (Eq.trans y u₀.symm) d.2.1
  · have a : L.upto n i (a+1) ≤ v.length := cv.2.1
    rw [pref_pad_of_le (a.trans q.1),q.take a]
    exact tv

theorem select (b : a ≤ L.K n) (p : Index i y)
    (min : ∀ j < i, ∀ s, Done j s (L.depth n j) →
      pref (approx j s) (L.depth n j) ≠ pref y (L.depth n j))
    (t : Done i s (L.depth n (i+1)))
    (len : L.depth n (Nat.pair i s+1) ≤ w.length)
    (eq : pref (pad w) (L.upto n i a) = pref y (L.upto n i a))
    (ne : pref (pad w) (L.upto n i (a+1)) ≠ pref y (L.upto n i (a+1)))
    (late : ∀ j, i < j → j ≤ Nat.pair i s → L.Stop n j w) :
    ∃ r, L.Win n r a w := by
  have start : pref (pad w) (L.depth n i) = pref y (L.depth n i) :=
    pref_mono eq (L.mono.monotone (Nat.le_add_right _ _))
  have ok : L.Works n (Nat.pair i s) (pad w) := by
    unfold Works Runs
    rw [L.agree_zero,Nat.unpair_pair]
    exact ⟨t,start.trans (pref_mono (p.matching t).symm ((L.depth_inc n).monotone
      (Nat.le_succ _)))⟩
  have e : ∃ r, L.Works n r (pad w) := ⟨_,ok⟩
  let r := Nat.find e
  have hr : L.First n r (pad w) := ⟨Nat.find_spec e,fun _ v => Nat.find_min e v⟩
  have bound : r ≤ Nat.pair i s := Nat.find_min' e ok
  have u : L.depth n (r+1) ≤ w.length :=
    ((L.depth_inc _).monotone (Nat.succ_le_succ bound)).trans len
  have run := hr.1.1
  have match₀ := L.agree_zero.mp hr.1.2
  unfold Runs at run
  have h : r.unpair.1 = i := by
    rcases lt_trichotomy r.unpair.1 i with l|l|l
    · have v : Done r.unpair.1 r.unpair.2 (L.depth n r.unpair.1) := by
        intro k hk
        exact run _ (hk.trans ((L.depth_inc _) (Nat.lt_succ_self _)))
      exact (min _ l _ v (match₀.symm.trans (pref_mono start ((L.depth_inc n).monotone l.le)))).elim
    · exact l
    · have a := (Nat.unpair_left_le r).trans bound
      have c := late _ l a _ run
      rw [pref_pad_of_le (((L.depth_inc _).monotone (a.trans (Nat.le_succ _))).trans len)] at match₀
      exact (c match₀).elim
  rw [h] at run
  have g := p.matching run
  have v := L.within b i
  refine ⟨r,u,hr,L.color_eq b ?_ ?_⟩
  · unfold Agrees
    rw [h]
    exact eq.trans (pref_mono g.symm (((L.upto_mono n i) (Nat.lt_succ_self a)).trans v).le)
  · unfold Agrees
    rw [h,pref_mono g v.le]
    exact ne

theorem dense (t : R x T) (all : ∀ y, y ≼ₜ x → Branch T y → C y)
    {f : RealN} (b : ∀ n, f n ≤ L.K n) (hu : T u) (l : ℕ) :
    ∃ w n r, T w ∧ Ext u w ∧ u.length < w.length ∧ l ≤ n ∧ L.Win n r (f n) w := by
  obtain ⟨y,yx,h,hy,d⟩ := L.trace t hu
  obtain ⟨i,k,idx,min⟩ := Numbering.least (all _ yx h)
  let n := max l (max (u.length+1) k)
  have a : u.length < n := by unfold n; omega
  have g : n ≤ L.base n i + f n := (L.start _ _).trans (Nat.le_add_right _ _)
  obtain ⟨p,hp,bp⟩ := d _ (a.trans_le g)
  obtain ⟨s,hs⟩ := idx.halt (L.depth n (i+1))
  obtain ⟨z,hz,e,len,q,c,v⟩ := L.displace (b n) hp bp _ (Nat.left_le_pair i s)
  have r := L.select (b n) idx (fun j hj =>
    min j hj _ ((by unfold n; omega : k ≤ n).trans (L.least_depth n j))) hs len q c v
  obtain ⟨m,hm⟩ := r
  have pl : u.length < p.length :=
    ((a.trans_le g).trans_le (L.mono.id_le _)).trans_le bp.2.1
  exact ⟨_,n,m,hz,(hy.by_len hp pl.le).trans e,pl.trans_le e.1,le_max_left _ _,hm⟩

def Good (f : RealN) (a : ℕ × Word) (b : Word × ℕ × ℕ) :=
  T a.2 → T b.1 ∧ Ext a.2 b.1 ∧ a.2.length < b.1.length ∧ a.1 ≤ b.2.1 ∧
    L.Win b.2.1 b.2.2 (f b.2.1) b.1

theorem goodR (t : R x T) {f : RealN} (g : f ≼ₜ x) :
    R x fun z : (ℕ × Word) × Word × ℕ × ℕ => L.Good f z.1 z.2 := by
  have c : C fun z : ((ℕ × Word) × Word × ℕ × ℕ) × ℕ =>
      Ext z.1.1.2 z.1.2.1 ∧ z.1.1.2.length < z.1.2.1.length ∧ z.1.1.1 ≤ z.1.2.2.1 ∧
      L.Win z.1.2.2.1 z.1.2.2.2 z.2 z.1.2.1 := by fun_prop
  have d : C fun z : (ℕ × Word) × Word × ℕ × ℕ => z.2.2.1 := by fun_prop
  have a : C fun z : (ℕ × Word) × Word × ℕ × ℕ => z.1.2 := by fun_prop
  have b : C fun z : (ℕ × Word) × Word × ℕ × ℕ => z.2.1 := by fun_prop
  have r := c.compR (C.id.rel.pair (((R.oracle f).trans g).comp d.rel))
  exact (t.comp a.rel).implies ((t.comp b.rel).and r)

theorem guess_often (p : Perfect T) (t : R x T)
    (all : ∀ y, y ≼ₜ x → Branch T y → C y)
    {f : RealN} (g : f ≼ₜ x) (b : ∀ n, f n ≤ L.K n) :
    ∃ q : ℕ → ℕ, C q ∧ ∀ l, ∃ n ≥ l, q n = f n := by
  have e (a) : ∃ z, L.Good f a z := by
    by_cases hu : T a.2
    · obtain ⟨w,n,r,k⟩ := L.dense t all b hu a.1
      exact ⟨(w,n,r),fun _ => k⟩
    · exact ⟨([],0,0),fun u => (hu u).elim⟩
  obtain ⟨G,u,z⟩ := R.choose (p:=L.Good f) (L.goodR t g) e
  obtain ⟨w,hw⟩ := p.nonempty
  let step := fun i v => (G (i,v)).1
  let l := loop w step
  have a : Chain T l := chain_of hw (f:=step) fun i v t =>
    ⟨(z (i,v) t).1,(z (i,v) t).2.1,(z (i,v) t).2.2.1⟩
  have c : C fun z : Word × ℕ × ℕ => z.1 := by fun_prop
  have d : R x l := loopR (f:=step) (c.compR u) w
  obtain ⟨q,r,k⟩ := L.total (all _ (limit_tr d) a.branch)
  refine ⟨q,r,fun i => ?_⟩
  have v := (z (i,l i) (a.mem i)).2.2.2
  exact ⟨_,v.1,k _ _ _ _ v.2 (a.on (i+1))⟩

end Reader
end Tree

/-- In the constructed degree every computable-in-x perfect tree
has a branch of degree exactly that of x. -/
theorem Target.branch (h : Target x) (p : Tree.Perfect T) (t : Tree.deg T ≤ degree x) :
    ∃ y, Tree.Branch T y ∧ degree y = degree x := by
  by_contra! neg
  have all (y) (e : y ≼ₜ x) (r : Tree.Branch T y) : C y := by
    apply TR.bottom_iff.mp
    exact (h.minimal.2 y e).resolve_right
      (fun b => neg y r (le_antisymm (degree_le.mpr e) (degree_le.mpr b)))
  obtain ⟨f,u,d⟩ := h.avoidance
  obtain ⟨K,c,b⟩ := h.hyperimmuneFree f (degree_le.mpr u)
  obtain ⟨S⟩ := p.schedule (Tree.red.mp t) h.hyperimmuneFree
  have q : C K := by unfold C; exact c
  let L : Tree.Reader T := ⟨S,K,q⟩
  obtain ⟨g,r,a⟩ := L.guess_often p (Tree.red.mp t) all u b
  obtain ⟨N,j⟩ := d (tot g) (Partrec.nat_iff.mp r.toComp)
  obtain ⟨n,t,e⟩ := a (N+1)
  exact j n t (by simp [tot,e])

theorem Target.not_perfectly_cone_avoiding (h : Target x) :
    ¬ Tree.PerfectlyConeAvoiding (degree x) := by
  rintro ⟨T,p,l,v⟩
  obtain ⟨y,r,e⟩ := h.branch p l
  exact v y r e.ge

/-- A single counterexample to the tree dichotomy and to the
equivalence of cupping and perfect cone avoidance. -/
theorem tree_counterexample :
    ∃ a : Degree, IsAtom a ∧ Cupping a ∧ ¬Tree.TreeBasis a ∧ ¬Tree.PerfectlyConeAvoiding a := by
  obtain ⟨x,h⟩ := exists_target
  exact ⟨_,degree_atom.mpr h.minimal,h.cupping,h.not_basis,h.not_perfectly_cone_avoiding⟩

end Yates

end

end

/-! ## File Yates/Universal.lean -/

section

/-!
# A uniform enumeration of oracle computations

On input i, a finite oracle string w supplies both a time bound and prefixes.
An ordinary program on (i, prefix) may signal success with a positive answer.
Taking the earliest successful stage makes the oracle computation persistent.
The enumeration contains a realizer for every total oracle computation.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z : RealN} {e i j k m n s t : ℕ} {w : Word} {I X Y Z : Type} [D I] [D X] [D Y] [D Z]

open Numbering Nat.Partrec Denumerable

def runAt (e i : ℕ) (w : Word) : ℕ :=
  (Finset.range (w.length+1)).sup fun k => approx e w.length (num (i,w.take k))

@[fun_prop] theorem runAtC {a b : I → ℕ} {u : I → Word} (ha : C a) (hb : C b) (hu : C u) :
    C fun r => runAt (a r) (b r) (u r) := by unfold runAt; fun_prop

def progAt (e : ℕ) : Prog := ⟨fun p => runAt e p.1 p.2,by fun_prop⟩

@[fun_prop] theorem foundAtC {a b : I → ℕ} {u : I → Word} (ha : C a) (hb : C b) (hu : C u) :
    C fun r => Found (progAt (a r)) (b r) (u r) := by
  have c : C fun r => ExLT ((u r).length+1) fun k =>
      runAt (a r) (b r) ((u r).take k) ≠ 0 := by fun_prop
  exact c.of_eq (by simp [Found,ExLT,Nat.lt_succ_iff,progAt])

@[fun_prop] theorem ansAtC {a b : I → ℕ} {u : I → Word} (ha : C a) (hb : C b) (hu : C u) :
    C fun r => ans (progAt (a r)) (b r) (u r) := by
  let p (r : I) (k : ℕ) := k ≤ (u r).length ∧ runAt (a r) (b r) ((u r).take k) ≠ 0
  have he (r : I) : ∃ k, p r k ∨ ¬Found (progAt (a r)) (b r) (u r) := by
    by_cases h : Found (progAt (a r)) (b r) (u r)
    · obtain ⟨k,hk⟩ := h; exact ⟨k,.inl hk⟩
    · exact ⟨0,.inr h⟩
  have h' : C fun r => Nat.find (he r) := by
    refine C.findN (p:=fun r k => p r k ∨ ¬Found (progAt (a r)) (b r) (u r)) ?_ he
    unfold p; fun_prop
  have c : C fun r => mux (Found (progAt (a r)) (b r) (u r))
      (runAt (a r) (b r) ((u r).take (Nat.find (he r)))) 0 := by fun_prop
  refine c.of_eq (fun r => ?_)
  unfold mux ans
  split
  · next h =>
    have eq : Nat.find (he r) = Nat.find h := Nat.find_congr' (by simp only [p,h,not_true_eq_false,or_false]; rfl)
    rw [eq]; rfl
  · next h => simp [h]

def Stops (x : RealN) (e i s : ℕ) := ans (progAt e) i (pref x s) ≠ 0

theorem Stops.mono (h : Stops x e i s) (b : s ≤ t) : Stops x e i t := by
  have a : ans (progAt e) i ((pref x t).take s) ≠ 0 := by rwa [take_pref x b]
  unfold Stops; rw [ans_mono a]; exact a

def Halt (x : RealN) (e i : ℕ) := ∃ s, Stops x e i s

theorem read_positive (h : Stops x e i s) :
    ∃ k, ans (progAt e) i (pref x s) ∈ prog e (num (i,pref x k)) := by
  obtain ⟨m,b,a,_⟩ := ans_of (ans_ne.mp h)
  rw [len_pref] at b
  rw [take_pref x b] at a
  change _ = runAt e i (pref x m) at a
  unfold runAt at a
  rw [len_pref] at a
  obtain ⟨k,b,r⟩ := Finset.exists_mem_eq_sup (Finset.range (m+1))
    ⟨0,Finset.mem_range.mpr (by omega)⟩ (fun k => approx e m (num (i,(pref x m).take k)))
  rw [r,take_pref x (Nat.lt_succ_iff.mp (Finset.mem_range.mp b))] at a
  refine ⟨k,Code.evaln_sound (k:=m) (mem_iff.mpr ?_)⟩
  unfold Stops at h
  unfold approx at a
  omega

theorem halt_iff :
    Halt x e i ↔ ∃ k a, a ∈ prog e (num (i,pref x k)) ∧ a ≠ 0 := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨k,a⟩ := read_positive h
    exact ⟨_,_,a,h⟩
  · rintro ⟨k,a,r,b⟩
    obtain ⟨t,g⟩ := Code.evaln_complete.mp r
    let s := max k t
    have u : k ≤ s := le_max_left _ _
    have v : t ≤ s := le_max_right _ _
    refine ⟨s,ans_ne.mpr ⟨s,by simp,?_⟩⟩
    change runAt e i ((pref x s).take s) ≠ 0
    rw [take_pref x le_rfl]
    unfold runAt
    rw [len_pref]
    apply Nat.ne_of_gt
    apply lt_of_lt_of_le _ (Finset.le_sup (f:=fun j => approx e s (num (i,(pref x s).take j)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le u)))
    dsimp only
    rw [take_pref x u]
    unfold approx
    rw [mem_iff.mp (Code.evaln_mono v g)]
    omega

/-- Parameterized compiler, with a natural number parameter. -/
theorem compile {f : ℕ → ℕ → Word → ℕ}
    (c : C fun z : ℕ × ℕ × Word => f z.1 z.2.1 z.2.2) :
    ∃ d : ℕ → ℕ, C d ∧ ∀ a i w, prog (d a) (num (i,w)) = Part.some (f a i w) := by
  obtain ⟨g,h⟩ := Code.exists_code.mp (Partrec.nat_iff.mp c.run)
  refine ⟨fun a => Encodable.encode (g.curry a),?_,fun a i w => ?_⟩
  · unfold C
    exact (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const g) Primrec.id)).to_comp
  · simp only [prog,ofNat_encode,Code.eval_curry,h,tot]
    have eq : Nat.pair a (num (i,w)) = num (a,i,w) := rfl
    rw [eq]
    change Part.some (f (readN (X:=ℕ × ℕ × Word) (num (a,i,w))).1
      (readN (X:=ℕ × ℕ × Word) (num (a,i,w))).2.1 (readN (X:=ℕ × ℕ × Word) (num (a,i,w))).2.2) = _
    rw [D.read_num]

theorem universal (h : y ≼ₜ x) : ∃ e, Computes (progAt e) x y := by
  obtain ⟨p,q⟩ := h.program
  obtain ⟨d,_,a⟩ := compile (f:=fun _ i w => ans p i w) (by fun_prop)
  refine ⟨d 0,fun i => ?_⟩
  obtain ⟨k,b⟩ := q i
  have r : Halt x (d 0) i := halt_iff.mpr ⟨k,y i+1,by rw [a,b]; simp,by omega⟩
  obtain ⟨s,t⟩ := r
  obtain ⟨j,l⟩ := read_positive t
  rw [a,Part.mem_some_iff] at l
  exact ⟨s,l.trans (q.sound (l ▸ (show ans (progAt (d 0)) i (pref x s) ≠ 0 from t)))⟩

theorem search_compile {P : I → X → Prop} (p : R x fun r : I × X => P r.1 r.2) :
    ∃ e : ℕ, ∀ a, Halt x e (num a) ↔ ∃ j, P a j := by
  unfold R at p
  obtain ⟨g,h⟩ := p.program
  let f (a : ℕ) (w : Word) :=
    pn (ExLT (w.length+1) fun j => ans g (Nat.pair a j) w = 2)
  have c : C fun z : ℕ × ℕ × Word => f z.2.1 z.2.2 := by
    change C fun z : ℕ × ℕ × Word => num
      (ExLT (z.2.2.length+1) fun j => ans g (Nat.pair z.2.1 j) z.2.2 = 2)
    fun_prop
  obtain ⟨d,_,b⟩ := compile (f:=fun _ => f) c
  refine ⟨d 0,fun a => ?_⟩
  rw [halt_iff]
  have r (k : ℕ) : readN (X:=I × X) (Nat.pair (num a) k) = (a,readN k) := by
    unfold dProd
    change (readN (Nat.pair (num a) k).unpair.1,readN (Nat.pair (num a) k).unpair.2) = _
    simp
  constructor
  · rintro ⟨s,u,y,q⟩
    rw [b,Part.mem_some_iff] at y
    subst u
    change num (ExLT ((pref x s).length+1) fun j => ans g (Nat.pair (num a) j) (pref x s) = 2) ≠ 0 at q
    rw [Ne,num_zero,not_not] at q
    obtain ⟨k,_,v⟩ := q
    have l := h.sound (i:=Nat.pair (num a) k) (m:=s) (by rw [v]; omega)
    rw [r,v] at l
    exact ⟨readN k, (num_one _).mp (by dsimp at l; omega)⟩
  · rintro ⟨j,q⟩
    obtain ⟨m,v⟩ := h (Nat.pair (num a) (num j))
    simp only [r,D.read_num,(num_one _).mpr q] at v
    let s := max m (num j)
    refine ⟨s,_,by rw [b]; exact Part.mem_some _,?_⟩
    change num (ExLT ((pref x s).length+1) fun j => ans g (Nat.pair (num a) j) (pref x s) = 2) ≠ 0
    rw [Ne,num_zero,not_not]
    refine ⟨num j,by rw [len_pref]; exact Nat.lt_succ_of_le (le_max_right _ _),?_⟩
    have u : (pref x s).take m = pref x m := take_pref x (le_max_left _ _)
    dsimp only
    rw [ans_mono (e:=g) (i:=Nat.pair (num a) (num j)) (w:=pref x s) (m:=m) (by rw [u,v]; omega),u,v]

theorem specialize (e : ℕ) :
    ∃ d : ℕ → ℕ, C d ∧ ∀ a i, Halt x (d a) i ↔ Halt x e (Nat.pair a i) := by
  obtain ⟨d,c,b⟩ := compile (f:=fun a i w => ans (progAt e) (Nat.pair a i) w) (by fun_prop)
  refine ⟨d,c,fun a i => ?_⟩
  rw [halt_iff]
  simp only [b,Part.mem_some_iff,exists_eq_left]
  rfl

end Yates

end

end

/-! ## File Yates/Jump.lean -/

section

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

end

end

/-! ## File Yates/Names.lean -/

section

/-!
# Computations on names of infinite objects

A name can be an index of a total computable function. Valid names need
not be decidable. An effective map acts on valid names by a transformation
with a total extension on numbers, relative to the specified oracle.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

class Named (A : Type) where
  name : A → ℕ

export Named (name)

instance (priority := low) dName {A : Type} [D A] : Named A := ⟨num⟩
instance prodName {A B : Type} [Named A] [Named B] : Named (A × B) :=
  ⟨fun p => Nat.pair (name p.1) (name p.2)⟩
instance subName {A : Type} [Named A] {p : A → Prop} : Named (Subtype p) :=
  ⟨fun a => name a.val⟩

attribute [local irreducible] C R TR
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
  {I A B G : Type} [Named I] [Named A] [Named B] [Named G]
  {X Y Z : Type} [D X] [D Y] [D Z]

@[simp] theorem name_pair (a : A) (b : B) :
    name (a,b) = Nat.pair (name a) (name b) := rfl
@[simp] theorem name_nat (i : ℕ) : name i = i := rfl
@[simp] theorem name_sub {p : A → Prop} (i : Subtype p) : name i = name i.val := rfl

@[fun_prop] def E (x : RealN) (f : I → A) : Prop :=
  ∃ g : RealN, g ≼ₜ x ∧ ∀ i, g (name i) = name (f i)

theorem R.eff {f : X → Y} (h : R x f) : E x f := by
  unfold R at h
  exact ⟨_,h,fun i => by change num (f (readN (num i))) = num (f i); simp⟩

theorem C.eff {f : X → Y} (h : C f) : E x f := h.rel.eff

theorem TR.eff (h : y ≼ₜ x) : E x y := h.rel.eff

namespace E

theorem rel {f : X → Y} (h : E x f) : R x f := by
  obtain ⟨g,r,e⟩ := h
  have a : C (fun i : X => num i) := C.numC
  refine (C.readC.compR (r.rel.comp a.rel)).of_eq (fun i => ?_)
  change ∀ i, g (num i) = num (f i) at e
  rw [e,D.read_num]

theorem tr (h : E x y) : y ≼ₜ x := h.rel.toTR

theorem of_eq {f g : I → A} (h : E x f) (e : ∀ i, f i = g i) : E x g := funext e ▸ h

theorem trans {f : I → A} (h : E x f) (b : x ≼ₜ y) : E y f := by
  obtain ⟨g,a,t⟩ := h
  exact ⟨_,a.trans b,t⟩

theorem up {f : I → A} (h : E x f) : E (jump x) f := h.trans (le_jump x)

@[fun_prop] theorem id : E x (fun i : I => i) :=
  ⟨_,(C.id (X:=ℕ)).rel.toTR,fun _ => rfl⟩

@[fun_prop] theorem const (a : A) : E x (fun _ : I => a) :=
  ⟨_,(C.const (X:=ℕ) (name a)).rel.toTR,fun _ => rfl⟩

@[fun_prop] theorem comp {f : A → B} {g : I → A} (hf : E x f) (hg : E x g) :
    E x fun i => f (g i) := by
  obtain ⟨u,h,r⟩ := hf
  obtain ⟨v,k,t⟩ := hg
  exact ⟨_,(h.rel.comp k.rel).toTR,fun i => by rw [t,r]⟩

@[fun_prop] theorem pair {f : I → A} {g : I → B} (hf : E x f) (hg : E x g) :
    E x fun i => (f i,g i) := by
  obtain ⟨u,h,r⟩ := hf
  obtain ⟨v,k,t⟩ := hg
  have p : C fun z : ℕ × ℕ => Nat.pair z.1 z.2 := by fun_prop
  exact ⟨_,(p.compR (h.rel.pair k.rel)).toTR,fun i => by rw [r,t,name_pair]⟩

@[fun_prop] theorem fst {f : I → A × B} (h : E x f) : E x fun i => (f i).1 := by
  obtain ⟨g,r,t⟩ := h
  have a : C fun n : ℕ => n.unpair.1 := by fun_prop
  refine ⟨_,(a.compR r.rel).toTR,fun i => ?_⟩
  rw [t]
  change (Nat.pair (name (f i).1) (name (f i).2)).unpair.1 = _
  simp

@[fun_prop] theorem snd {f : I → A × B} (h : E x f) : E x fun i => (f i).2 := by
  obtain ⟨g,r,t⟩ := h
  have a : C fun n : ℕ => n.unpair.2 := by fun_prop
  refine ⟨_,(a.compR r.rel).toTR,fun i => ?_⟩
  rw [t]
  change (Nat.pair (name (f i).1) (name (f i).2)).unpair.2 = _
  simp

@[fun_prop] theorem write : E x (fun i : I => name i) :=
  ⟨_,(C.id (X:=ℕ)).rel.toTR,fun _ => rfl⟩

@[fun_prop] theorem val {p : A → Prop} {f : I → Subtype p} (h : E x f) :
    E x fun i => (f i).val := h.imp fun _ a => a

theorem sub {p : A → Prop} {f : I → Subtype p} (h : E x fun i => (f i).val) : E x f :=
  h.imp fun _ a => a

theorem allJ {P : I → X → Prop} (p : E x fun z : I × X => P z.1 z.2) :
    E (jump x) fun a => ∀ i, P a i := by
  obtain ⟨g,h,e⟩ := p
  let Q (a : ℕ) (i : X) := readN (X:=Prop) (g (Nat.pair a (num i)))
  have t : C fun z : ℕ × X => Nat.pair z.1 (num z.2) := by fun_prop
  have w : R x fun z : ℕ × X => Q z.1 z.2 := C.readC.compR (h.rel.comp t.rel)
  refine ((R.forallU (P:=Q) w).eff.comp write).of_eq fun a => propext (forall_congr' fun i => ?_)
  have eq : g (Nat.pair (name a) (num i)) = num (P a i) := e (a,i)
  simp only [Q,eq,D.read_num]

theorem loops {a : I → A} {f : I → ℕ → A → A} {n : I → ℕ}
    (ha : E x a) (hf : E x fun z : I × ℕ × A => f z.1 z.2.1 z.2.2)
    (hn : E x n) : E x fun i => loop (a i) (f i) (n i) := by
  obtain ⟨u,c,v⟩ := ha
  obtain ⟨g,h,e⟩ := hf
  obtain ⟨m,d,b⟩ := hn
  let F (i j k : ℕ) := g (Nat.pair i (Nat.pair j k))
  have p : C fun z : ℕ × ℕ × ℕ => Nat.pair z.1 (Nat.pair z.2.1 z.2.2) := by fun_prop
  have r := R.loopC (a:=u) (f:=F) (n:=m) c.rel (h.rel.comp p.rel) d.rel
  refine ⟨_,r.toTR,fun i => ?_⟩
  rw [v,b,name_nat]
  dsimp only
  generalize n i = l
  induction l with
  | zero => rfl
  | succ j ih =>
    rw [loop_succ,ih]
    exact e (i,j,loop (a i) (f i) j)

theorem iter {f : ℕ → A → A} (h : E x fun z : ℕ × A => f z.1 z.2) (a : A) :
    E x (loop a f) := by
  have u : E x fun z : ℕ × ℕ × A => z.2 := by fun_prop
  exact loops (f:=fun (_ : ℕ) => f) (const a) (h.comp u) id

theorem unary (F : X → Y) (p : C F) {f : I → X} (u : E x f) :
    E x fun i => F (f i) := p.eff.comp u

theorem binary (F : X → Y → Z) (p : C fun z : X × Y => F z.1 z.2)
    {f : I → X} {g : I → Y} (u : E x f) (v : E x g) :
    E x fun i => F (f i) (g i) := p.eff.comp (u.pair v)

theorem ternary {W : Type} [D W] (F : X → Y → Z → W)
    (p : C fun z : X × Y × Z => F z.1 z.2.1 z.2.2)
    {f : I → X} {g : I → Y} {k : I → Z} (u : E x f) (v : E x g) (w : E x k) :
    E x fun i => F (f i) (g i) (k i) := p.eff.comp (u.pair (v.pair w))

theorem of_name {f : I → A} (h : E x fun i => name (f i)) : E x f := by
  obtain ⟨g,r,t⟩ := h
  exact ⟨_,r,t⟩

@[fun_prop] theorem muxE {p : I → Prop} {f g : I → A}
    (hp : E x p) (hf : E x f) (hg : E x g) :
    E x fun i => mux (p i) (f i) (g i) := by
  have c := ternary (x:=x) (mux (X:=ℕ)) (by fun_prop) hp (write.comp hf) (write.comp hg)
  exact of_name (c.of_eq fun i => by unfold mux; split <;> rfl)

end E

/-- Types whose names have a total normalization in the double jump. -/
class Presented (A : Type) [Named A] where
  parse : ℕ → A
  inverse : ∀ a : A, parse (name a) = a
  eff : E J₂ parse

export Presented (parse)
attribute [simp] Presented.inverse
attribute [fun_prop] Presented.eff

instance pNat : Presented ℕ := ⟨_root_.id,fun _ => rfl,E.id⟩

instance pProd [Presented A] [Presented B] : Presented (A × B) where
  parse n := (parse n.unpair.1, parse n.unpair.2)
  inverse := by rintro ⟨a,b⟩; simp
  eff := by
    have a : E J₂ fun i : ℕ => i.unpair := (show C fun i : ℕ => i.unpair by fun_prop).eff
    exact (Presented.eff.comp a.fst).pair (Presented.eff.comp a.snd)

def pSub [Presented A] {P : A → Prop} (h : E J₂ P) (a : Subtype P) :
    Presented (Subtype P) where
  parse n := if r : P (parse n) then ⟨parse n,r⟩ else a
  inverse := by intro i; simp [i.property]
  eff := by
    apply E.sub
    exact (E.muxE (h.comp Presented.eff) Presented.eff (E.const a.val)).of_eq fun i => by
      unfold mux
      split <;> rfl

theorem E.choose [Presented I] [Presented A] {P : I → A → Prop}
    (p : E J₂ fun z : I × A => P z.1 z.2)
    (h : ∀ i, ∃ a, P i a) : ∃ f : I → A, E J₂ f ∧ ∀ i, P i (f i) := by
  let Q (i j : ℕ) := P (parse i) (parse j)
  have r : E J₂ fun z : ℕ × ℕ => Q z.1 z.2 :=
    p.comp ((Presented.eff.comp E.id.fst).pair (Presented.eff.comp E.id.snd))
  have t (n : ℕ) : ∃ j, Q n j := by
    obtain ⟨a,u⟩ := h (parse n)
    exact ⟨name a,by simpa [Q] using u⟩
  obtain ⟨f,d,u⟩ := R.choose (p:=Q) r.rel t
  exact ⟨fun i => parse (f (name i)),Presented.eff.comp (d.eff.comp E.write),
    fun i => by simpa [Q] using u (name i)⟩

end Yates

end

end

/-! ## File Yates/Effective.lean -/

section

/-!
# Effective finite operations on named inputs

In particular, finite quantification over a set computed from a parameter
does not cost an extra jump.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
  {I A B G : Type} [Named I] [Named A] [Named B] [Named G]
  {X Y Z : Type} [D X] [D Y] [D Z]

namespace E

@[fun_prop] theorem add {f : I → ℕ} {g : I → ℕ}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i + g i :=
  binary (fun a b : ℕ => a+b) (by fun_prop) u0 u1

@[fun_prop] theorem subN {f : I → ℕ} {g : I → ℕ}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i - g i :=
  binary (fun a b : ℕ => a-b) (by fun_prop) u0 u1

@[fun_prop] theorem mul {f : I → ℕ} {g : I → ℕ}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i * g i :=
  binary (fun a b : ℕ => a*b) (by fun_prop) u0 u1

@[fun_prop] theorem mod {f : I → ℕ} {g : I → ℕ}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i % g i :=
  binary (fun a b : ℕ => a%b) (by fun_prop) u0 u1

@[fun_prop] theorem max {f : I → ℕ} {g : I → ℕ}
    (u0 : E x f) (u1 : E x g) : E x fun i => max (f i) (g i) :=
  binary (fun a b : ℕ => Max.max a b) (by fun_prop) u0 u1

@[fun_prop] theorem pairN {f : I → ℕ} {g : I → ℕ}
    (u0 : E x f) (u1 : E x g) : E x fun i => Nat.pair (f i) (g i) :=
  binary (Nat.pair) (by fun_prop) u0 u1

@[fun_prop] theorem unpair {f : I → ℕ}
    (u0 : E x f) : E x fun i => (f i).unpair :=
  unary (Nat.unpair) (by fun_prop) u0

@[fun_prop] theorem and {f : I → Prop} {g : I → Prop}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i ∧ g i :=
  binary (And) (by fun_prop) u0 u1

@[fun_prop] theorem or {f : I → Prop} {g : I → Prop}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i ∨ g i :=
  binary (Or) (by fun_prop) u0 u1

@[fun_prop] theorem not {f : I → Prop}
    (u0 : E x f) : E x fun i => ¬f i :=
  unary (Not) (by fun_prop) u0

@[fun_prop] theorem iff {f : I → Prop} {g : I → Prop}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i ↔ g i :=
  binary (Iff) (by fun_prop) u0 u1

@[fun_prop] theorem lt {f : I → ℕ} {g : I → ℕ}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i < g i :=
  binary (fun a b : ℕ => a < b) (by fun_prop) u0 u1

@[fun_prop] theorem le {f : I → ℕ} {g : I → ℕ}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i ≤ g i :=
  binary (fun a b : ℕ => a ≤ b) (by fun_prop) u0 u1

@[fun_prop] theorem eq {f : I → X} {g : I → X}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i = g i :=
  binary (@Eq X) (by fun_prop) u0 u1

@[fun_prop] theorem ne {f : I → X} {g : I → X}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i ≠ g i :=
  binary (@Ne X) (by fun_prop) u0 u1

@[fun_prop] theorem imp {f : I → Prop} {g : I → Prop}
    (u0 : E x f) (u1 : E x g) : E x fun i => IfP (f i) (g i) :=
  binary (IfP) (by fun_prop) u0 u1

@[fun_prop] theorem len {f : I → List X}
    (u0 : E x f) : E x fun i => (f i).length :=
  unary (@List.length X) (by fun_prop) u0

@[fun_prop] theorem getD {f : I → List X} {g : I → ℕ} {h : I → X}
    (u0 : E x f) (u1 : E x g) (u2 : E x h) : E x fun i => (f i).getD (g i) (h i) :=
  ternary (@List.getD X) (by fun_prop) u0 u1 u2

@[fun_prop] theorem take {f : I → ℕ} {g : I → List X}
    (u0 : E x f) (u1 : E x g) : E x fun i => (g i).take (f i) :=
  binary (@List.take X) (by fun_prop) u0 u1

@[fun_prop] theorem range {f : I → ℕ}
    (u0 : E x f) : E x fun i => Finset.range (f i) :=
  unary (Finset.range) (by fun_prop) u0

@[fun_prop] theorem mem {f : I → X} {g : I → Finset X}
    (u0 : E x f) (u1 : E x g) : E x fun i => f i ∈ g i :=
  binary (fun (a : X) (b : Finset X) => a ∈ b) (by fun_prop) u0 u1

@[fun_prop] theorem disjoint {f : I → Finset X} {g : I → Finset X}
    (u0 : E x f) (u1 : E x g) : E x fun i => Disjoint (f i) (g i) :=
  binary (fun a b : Finset X => Disjoint a b) (by fun_prop) u0 u1

@[fun_prop] theorem number : E x (num (X:=X)) := C.numC.eff
@[fun_prop] theorem read : E x (readN (X:=X)) := C.readC.eff

@[fun_prop] theorem prefE {f : I → ℕ → X} {n : I → ℕ}
    (hf : E x fun z : I × ℕ => f z.1 z.2) (hn : E x n) :
    E x fun i => pref (f i) (n i) := by
  have u : E x fun z : I × ℕ × List X => (z.1,z.2.1) := by fun_prop
  have v : E x fun z : I × ℕ × List X => z.2.2 := by fun_prop
  have c := binary (fun (l : List X) b => l ++ [b]) (by fun_prop) v (hf.comp u)
  refine (loops (f:=fun i j l => l ++ [f i j]) (const []) c hn).of_eq (fun i => ?_)
  generalize n i = m
  induction m with
  | zero => rfl
  | succ j ih => rw [loop_succ,ih,pref_succ]

theorem fin {s : I → Finset X} {f : I → X → Y}
    (hs : E x s) (hf : E x fun z : I × X => f z.1 z.2)
    (F : Finset X → (X → Y) → Z)
    (congr : ∀ S a b, (∀ u ∈ S, a u = b u) → F S a = F S b)
    (c : C fun z : Finset X × List Y => F z.1 fun u => z.2.getD (num u) (readN 0)) :
    E x fun i => F (s i) (f i) := by
  have h := unary (fun S : Finset X => S.sup num + 1) (by fun_prop) hs
  have p : E x fun z : I × ℕ => (z.1,readN (X:=X) z.2) := by fun_prop
  have r := prefE (f:=fun i j => f i (readN j)) (hf.comp p) h
  refine (c.eff.comp (hs.pair r)).of_eq fun i => congr _ _ _ (fun u hu => ?_)
  have b : num u < (s i).sup num + 1 := Nat.lt_succ_of_le (Finset.le_sup (f:=num) hu)
  dsimp only
  rw [getD_pref _ b,D.read_num]

@[fun_prop] theorem all {s : I → Finset X} {p : I → X → Prop}
    (hs : E x s) (hp : E x fun z : I × X => p z.1 z.2) :
    E x fun i => All (s i) (p i) := by
  refine fin hs hp All ?_ (by fun_prop)
  intro S a b h
  unfold All
  exact propext (forall_congr' fun u => forall_congr' fun t => iff_of_eq (h u t))

@[fun_prop] theorem ex {s : I → Finset X} {p : I → X → Prop}
    (hs : E x s) (hp : E x fun z : I × X => p z.1 z.2) :
    E x fun i => Ex (s i) (p i) :=
  ((all (p:=fun i u => ¬p i u) hs hp.not).not).of_eq (by simp [All,Ex])

@[fun_prop] theorem allLT {n : I → ℕ} {p : I → ℕ → Prop}
    (hn : E x n) (hp : E x fun z : I × ℕ => p z.1 z.2) :
    E x fun i => AllLT (n i) (p i) := (all hn.range hp).of_eq (by simp [All,AllLT])

@[fun_prop] theorem exLT {n : I → ℕ} {p : I → ℕ → Prop}
    (hn : E x n) (hp : E x fun z : I × ℕ => p z.1 z.2) :
    E x fun i => ExLT (n i) (p i) := (ex hn.range hp).of_eq (by simp [Ex,ExLT])

@[fun_prop] theorem sup {s : I → Finset X} {f : I → X → ℕ}
    (hs : E x s) (hf : E x fun z : I × X => f z.1 z.2) :
    E x fun i => (s i).sup (f i) := by
  refine fin hs hf (fun S g => S.sup g) ?_ (by fun_prop)
  intro S a b h
  exact Finset.sup_congr rfl h

theorem exJ {P : I → X → Prop} (p : E x fun z : I × X => P z.1 z.2) :
    E (jump x) fun a => ∃ i, P a i := by
  have r := allJ (P:=fun a i => ¬ P a i) p.not
  exact r.not.of_eq (by simp)

theorem implies {p q : I → Prop} (h : E x p) (k : E x q) :
    E x fun i => p i → q i := h.imp k

end E
end Yates

end

end

/-! ## File Yates/Indices.lean -/

section

/-!
# Total indices

Total ordinary programs have names decidable by the second jump.
The oracle for evaluating a *variable* total index is the first jump.
Each fixed total index operates with no oracle at all.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
  {I A B G : Type} [Named I] [Named A] [Named B] [Named G]
  {X Y Z : Type} [D X] [D Y] [D Z]

open Numbering Nat.Partrec

def Returns (e i : ℕ) := ∃ s, 0 < out e s i
def Whole (e : ℕ) := ∀ i, Returns e i

theorem returnsE : E J₁ fun z : ℕ × ℕ => Returns z.1 z.2 := by
  have p : C fun z : (ℕ × ℕ) × ℕ => 0 < out z.1.1 z.2 z.1.2 := by fun_prop
  exact E.exJ (P:=fun (r : ℕ × ℕ) s => 0 < out r.1 s r.2) p.eff

theorem wholeE : E J₂ Whole := E.allJ (P:=Returns) returnsE

abbrev Full := {e // Whole e}

namespace Full

def value (q : Full) (n : ℕ) := approx q.val (Nat.find (q.property n)) n

theorem result {e s n : ℕ} (h : 0 < out e s n) : approx e s n ∈ prog e n := by
  apply Code.evaln_sound (k:=s)
  apply mem_iff.mpr
  unfold approx
  omega

theorem sound (q : Full) (n : ℕ) : q.value n ∈ prog q.val n :=
  result (Nat.find_spec (q.property n))

@[fun_prop] theorem vC (q : Full) : C q.value := by
  have c : C fun n => Nat.find (q.property n) := by
    exact C.findN (p:=fun n s => 0 < out q.val s n) (by fun_prop) q.property
  unfold value
  fun_prop

def eval (q : Full) (a : X) : Y := readN (q.value (num a))

@[fun_prop] theorem evalC (q : Full) : C (q.eval (X:=X) (Y:=Y)) := by
  unfold eval
  fun_prop

theorem complete {f : X → Y} (c : C f) : ∃ q : Full, q.eval = f := by
  have d : C (fun n : ℕ => num (f (readN n))) := by fun_prop
  obtain ⟨e,r⟩ := has_index d
  have w : Whole e := by
    intro i
    obtain ⟨s,h⟩ := r.halt (i+1)
    exact ⟨s,h i (by omega)⟩
  let q : Full := ⟨e,w⟩
  refine ⟨q,funext fun a => ?_⟩
  have t : q.value (num a) = num (f (readN (num a))) :=
    Part.mem_unique (q.sound (num a)) (r (num a))
  simp only [eval,t,D.read_num]

instance : Nonempty Full := ⟨(complete (C.id (X:=ℕ))).choose⟩

instance : Presented Full := pSub wholeE (Classical.arbitrary Full)

theorem vE : E J₁ fun z : Full × ℕ => z.1.value z.2 := by
  let P (z : ℕ × ℕ) (s : ℕ) := IfP (Returns z.1 z.2) (0 < out z.1 s z.2)
  have h (z : ℕ × ℕ) : ∃ s, P z s := by
    by_cases b : Returns z.1 z.2
    · obtain ⟨s,u⟩ := b
      exact ⟨s,fun _ => u⟩
    exact ⟨0,fun r => (b r).elim⟩
  have c : C fun r : (ℕ × ℕ) × ℕ => 0 < out r.1.1 r.2 r.1.2 := by fun_prop
  have u : E J₁ fun r : (ℕ × ℕ) × ℕ => P r.1 r.2 :=
    (returnsE.comp E.id.fst).imp c.eff
  obtain ⟨f,d,a⟩ := R.choose (p:=P) u.rel h
  have l : C fun z : (ℕ × ℕ) × ℕ => approx z.1.1 z.2 z.1.2 := by fun_prop
  have p : E J₁ fun z : Full × ℕ => (z.1.val,z.2) := by fun_prop
  refine (l.eff.comp (p.pair (d.eff.comp p))).of_eq fun z => ?_
  exact Part.mem_unique (result (a (z.1.val,z.2) (z.1.property _))) (z.1.sound _)

@[fun_prop] theorem evalE {q : I → Full} {f : I → X} (hq : E J₁ q) (hf : E J₁ f) :
    E J₁ fun i => (q i).eval (f i) (Y:=Y) :=
  E.read.comp (vE.comp (hq.pair (E.number.comp hf)))

def tt (q : Full) : Table where
  useN i := (q.eval (Y:=ℕ × ℕ) (i,([]:Word))).1
  run z := (q.eval (Y:=ℕ × ℕ) z).2
  cu := by fun_prop
  cr := by fun_prop

theorem onto (p : Table) : ∃ q : Full, q.tt = p := by
  have c : C fun z : ℕ × Word => (p.useN z.1,p.run z) := by fun_prop
  obtain ⟨q,t⟩ := complete c
  refine ⟨q,?_⟩
  unfold tt
  simp only [t]

@[fun_prop] theorem useE {q : I → Full} {n : I → ℕ} (hq : E J₁ q) (hn : E J₁ n) :
    E J₁ fun i => (q i).tt.useN (n i) := (evalE (Y:=ℕ × ℕ) hq (hn.pair (E.const ([]:Word)))).fst

@[fun_prop] theorem runE {q : I → Full} {f : I → ℕ × Word} (hq : E J₁ q) (hf : E J₁ f) :
    E J₁ fun i => (q i).tt.run (f i) := (evalE (Y:=ℕ × ℕ) hq hf).snd

end Full

def listTT (j : ℕ) := (parse (A:=Full) j).tt

theorem listTT_onto : Function.Surjective listTT := by
  intro p
  obtain ⟨q,h⟩ := Full.onto p
  exact ⟨name q,by rw [listTT,Presented.inverse,h]⟩

end Yates

end

end

/-! ## File Yates/ClassCode.lean -/

section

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

end

end

/-! ## File Yates/GuideCode.lean -/

section

/-!
# Uniform access to finite lists of guides

One total index stores all the tables in a list. Another stores the
cutoffs. The tables can be evaluated on arbitrary finite data.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR J₁ J₂ dList dFinset Pull.dPull Bl.dBl
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
  {I A B G : Type} [Named I] [Named A] [Named B] [Named G]
  {X Y Z : Type} [D X] [D Y] [D Z]

abbrev GuideCode := ℕ × Full × Full

namespace GuideCode

def read (d : GuideCode) (i : ℕ) : Table where
  useN j := (d.2.2.eval (Y:=ℕ × ℕ) (i,j,([]:Word))).1
  run z := (d.2.2.eval (Y:=ℕ × ℕ) (i,z)).2
  cu := by fun_prop
  cr := by fun_prop

def club (d : GuideCode) : Club := ⟨d.1,read d,d.2.1.eval⟩

variable {g : I → GuideCode} {i j n : I → ℕ} {r : I → ℕ × Word} {u v : I → Word}

@[fun_prop] theorem sizeE (hg : E J₁ g) :
    E J₁ fun z => (club (g z)).size := hg.fst

@[fun_prop] theorem cutE (hg : E J₁ g) (hi : E J₁ i) :
    E J₁ fun z => (club (g z)).cut (i z) := Full.evalE hg.snd.fst hi

@[fun_prop] theorem useE (hg : E J₁ g) (hi : E J₁ i) (hj : E J₁ j) :
    E J₁ fun z => ((club (g z)).dir (i z)).useN (j z) :=
  (Full.evalE (Y:=ℕ × ℕ) hg.snd.snd (hi.pair (hj.pair (E.const ([]:Word))))).fst

@[fun_prop] theorem runE (hg : E J₁ g) (hi : E J₁ i) (hr : E J₁ r) :
    E J₁ fun z => ((club (g z)).dir (i z)).run (r z) :=
  (Full.evalE (Y:=ℕ × ℕ) hg.snd.snd (hi.pair hr)).snd.mod (E.const 2)

@[fun_prop] theorem boundE (hg : E J₁ g) (hi : E J₁ i) (hn : E J₁ n) :
    E J₁ fun z => ((club (g z)).dir (i z)).bound (n z) := by
  unfold Table.bound
  exact E.sup (f:=fun z => ((club (g z)).dir (i z)).useN) hn.range
    (useE (hg.comp E.id.fst) (hi.comp E.id.fst) E.id.snd)

@[fun_prop] theorem segmentE (hg : E J₁ g) (hi : E J₁ i) (hu : E J₁ u) (hn : E J₁ n) :
    E J₁ fun z => ((club (g z)).dir (i z)).segment (u z) (n z) := by
  unfold Table.segment Table.atW
  fun_prop

@[fun_prop] theorem enabledE (hg : E J₁ g) (hi : E J₁ i) (hu : E J₁ u) :
    E J₁ fun z => (club (g z)).Enabled (i z) (u z) := by
  unfold Club.Enabled
  change E J₁ fun z => AllLT (i z) fun j =>
    ((club (g z)).dir (i z)).segment (u z) ((club (g z)).cut (i z)) ≠
    ((club (g z)).dir j).segment (u z) ((club (g z)).cut (i z))
  fun_prop

@[fun_prop] theorem addrE (hu : E J₁ u) (hv : E J₁ v) :
    E J₁ fun z => addr (u z) (v z) := E.binary addr (by fun_prop) hu hv

@[fun_prop] theorem specialE (hg : E J₁ g) (hi : E J₁ i) (hu : E J₁ u) (hv : E J₁ v) :
    E J₁ fun z => (club (g z)).Special (i z) (u z) (v z) := by
  unfold Club.Special Club.MatchAt
  fun_prop

@[fun_prop] theorem ordinaryE (hg : E J₁ g) (hu : E J₁ u) (hv : E J₁ v) :
    E J₁ fun z => (club (g z)).Ordinary (u z) (v z) := by
  change E J₁ fun z => AllLT (club (g z)).size fun j =>
    ¬ (club (g z)).Special j (u z) (v z)
  fun_prop

@[fun_prop] theorem readyE (hg : E J₁ g) (hn : E J₁ n) :
    E J₁ fun z => (club (g z)).Ready (n z) := by
  have h : E J₁ fun z => AllLT (club (g z)).size fun i =>
      (club (g z)).cut i ≤ n z ∧ AllLT (i+1) fun j =>
      ((club (g z)).dir j).bound ((club (g z)).cut i) ≤ n z := by fun_prop
  exact h.of_eq (by simp [Club.Ready,AllLT,Nat.lt_succ_iff])

@[fun_prop] theorem seenE (hg : E J₁ g) (hi : E J₁ i) (hn : E J₁ n) :
    E J₁ fun z => (club (g z)).Seen (i z) (n z) := by
  change E J₁ fun z => n z ≤ i z ∧ AllLT (club (g z)).size fun j =>
    ((club (g z)).dir j).bound (n z) ≤ i z
  fun_prop

theorem table_ext {p q : Table} (u : p.useN = q.useN) (r : p.run = q.run) : p = q := by
  cases p; cases q; cases u; cases r; rfl

@[fun_prop] theorem extendsE {d : I → GuideCode} (hg : E J₁ g) (hd : E J₁ d) :
    E J₂ fun z => (club (g z)).Extends (club (d z)) := by
  let P (z : I) (r : ℕ × Word) :=
    (club (g z)).size ≤ (club (d z)).size ∧ AllLT (club (g z)).size fun j =>
      ((club (d z)).dir j).useN r.1 = ((club (g z)).dir j).useN r.1 ∧
      ((club (d z)).dir j).run r = ((club (g z)).dir j).run r
  have h : E J₁ fun r : I × ℕ × Word => P r.1 r.2 := by unfold P; fun_prop
  unfold J₂
  refine (E.allJ (P:=P) h).of_eq fun z => propext ⟨fun k => ?_,fun k => ?_⟩
  · refine ⟨(k (0,[])).1,fun j b => table_ext (funext fun i => ?_) (funext fun r => ?_)⟩
    · exact ((k (i,[])).2 j b).1
    · exact ((k r).2 j b).2
  · intro r
    exact ⟨k.size,fun j b => by dsimp only; rw [k.dir j b]; exact ⟨rfl,rfl⟩⟩

end GuideCode

structure UniformClub (a : Club) : Prop where
  cut : C a.cut
  useN : C fun z : ℕ × ℕ => (a.program z.1).useN z.2
  run : C fun z : ℕ × ℕ × Word => (a.program z.1).run z.2

theorem UniformClub.nil : UniformClub Club.nil where
  cut := C.const 0
  useN := C.const 0
  run := C.const 0

theorem UniformClub.add {a : Club} (h : UniformClub a) (p : Table) (l : ℕ) :
    UniformClub (a.add p l) := by
  obtain ⟨c,u,r⟩ := h
  refine ⟨?_,?_,?_⟩
  · refine (C.muxC (f:=fun _ => l) (g:=a.cut) (p:=fun i => i = a.size)
      (by fun_prop) (C.const _) c).of_eq (fun i => ?_)
    by_cases b : i = a.size <;> simp [mux,Club.add,b]
  · refine (C.muxC (p:=fun z : ℕ × ℕ => z.1 = a.size)
      (f:=fun z => p.useN z.2) (by fun_prop) (by fun_prop) u).of_eq (fun z => ?_)
    by_cases b : z.1 = a.size <;> simp [mux,Club.add,b]
  · refine (C.muxC (p:=fun z : ℕ × ℕ × Word => z.1 = a.size)
      (f:=fun z => p.run z.2) (by fun_prop) (by fun_prop) r).of_eq (fun z => ?_)
    by_cases b : z.1 = a.size <;> simp [mux,Club.add,b]

theorem UniformClub.index {a : Club} (h : UniformClub a) :
    ∃ d, GuideCode.club d = a := by
  obtain ⟨q,t⟩ := Full.complete h.cut
  have b : C fun z : ℕ × ℕ × Word => (z.1,z.2.1) := by fun_prop
  obtain ⟨v,u⟩ := Full.complete ((h.useN.comp b).pair h.run)
  have i : GuideCode.read (a.size,q,v) = a.program := by
    funext j
    apply GuideCode.table_ext
    · funext k; simp only [GuideCode.read,u]
    · funext r; simp only [GuideCode.read,u]
  exact ⟨(a.size,q,v),by rw [GuideCode.club,i]; simp only [t]⟩

attribute [local irreducible] GuideCode.club Full.tt Full.eval
namespace Full
variable {q : I → Full} {n : I → ℕ} {u : I → Word}

@[fun_prop] theorem boundE (h : E J₁ q) (k : E J₁ n) :
    E J₁ fun i => (q i).tt.bound (n i) := by
  exact E.sup (f:=fun i => (q i).tt.useN) k.range (useE (h.comp E.id.fst) E.id.snd)

@[fun_prop] theorem segE (h : E J₁ q) (a : E J₁ u) (k : E J₁ n) :
    E J₁ fun i => (q i).tt.segment (u i) (n i) := by
  unfold Table.segment Table.atW
  exact E.prefE (f:=fun i j => (q i).tt.run (j,(u i).take ((q i).tt.useN j)))
    (runE (h.comp E.id.fst) (E.id.snd.pair ((useE (h.comp E.id.fst) E.id.snd).take (a.comp E.id.fst)))) k

@[fun_prop] theorem bitsSegE (h : E J₁ q) (a : E J₁ u) (k : E J₁ n) :
    E J₁ fun i => (q i).tt.bits.segment (u i) (n i) := by
  have r : E J₁ fun z : I × ℕ => (q z.1).tt.run (z.2,(u z.1).take ((q z.1).tt.useN z.2)) :=
    runE (h.comp E.id.fst) (E.id.snd.pair ((useE (h.comp E.id.fst) E.id.snd).take (a.comp E.id.fst)))
  exact E.prefE (f:=fun i j => (q i).tt.bits.atW (u i) j) (r.mod (E.const 2)) k

end Full

end Yates

end

end

/-! ## File Yates/StateCode.lean -/

section

/-!
# Uniform verification of a block

Only finitely many requests need be tested, even when the number of
guides is itself part of the input.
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

namespace GuideCode

@[fun_prop] theorem histE {v0 : I → ℕ}
    (h0 : E J₁ v0) :
    E J₁ fun i => H (v0 i) := by
  have c : C fun z : ℕ => H z := by fun_prop
  exact c.eff.comp h0

@[fun_prop] theorem wordE {v0 : I → ℕ}
    (h0 : E J₁ v0) :
    E J₁ fun i => W (v0 i) := by
  have c : C fun z : ℕ => W z := by fun_prop
  exact c.eff.comp h0

@[fun_prop] theorem viewsE {v0 : I → Word}
    (h0 : E J₁ v0) :
    E J₁ fun i => V (v0 i) := by
  have c : C fun z : Word => V z := by fun_prop
  exact c.eff.comp h0

@[fun_prop] theorem powerE {v0 : I → WS}
    (h0 : E J₁ v0) :
    E J₁ fun i => (v0 i).powerset := by
  have c : C fun z : WS => z.powerset := by fun_prop
  exact c.eff.comp h0

@[fun_prop] theorem gradeE {v0 : I → Bl}
    (h0 : E J₁ v0) :
    E J₁ fun i => (v0 i).grade := by
  have c : C fun z : Bl => z.grade := by fun_prop
  exact c.eff.comp h0

@[fun_prop] theorem allowedE {v0 : I → Bl}
    (h0 : E J₁ v0) :
    E J₁ fun i => (v0 i).E := by
  have c : C fun z : Bl => z.E := by fun_prop
  exact c.eff.comp h0

@[fun_prop] theorem smallE {v0 : I → ℕ} {v1 : I → ℕ}
    (h0 : E J₁ v0) (h1 : E J₁ v1) :
    E J₁ fun i => b (v0 i) (v1 i) := by
  have c : C fun z : ℕ × ℕ => b z.1 z.2 := by fun_prop
  exact c.eff.comp (h0.pair h1)

@[fun_prop] theorem inOrdE {v0 : I → Bl} {v1 : I → Word} {v2 : I → WS}
    (h0 : E J₁ v0) (h1 : E J₁ v1) (h2 : E J₁ v2) :
    E J₁ fun i => (v1 i) ∈ (v0 i).L (v2 i) := by
  have c : C fun z : Bl × Word × WS => z.2.1 ∈ z.1.L z.2.2 := by fun_prop
  exact c.eff.comp (h0.pair (h1.pair h2))

@[fun_prop] theorem coE {v0 : I → ℕ} {v1 : I → Bl} {v2 : I → ℕ} {v3 : I → Word} {v4 : I → ℕ} {v5 : I → WS}
    (h0 : E J₁ v0) (h1 : E J₁ v1) (h2 : E J₁ v2) (h3 : E J₁ v3) (h4 : E J₁ v4) (h5 : E J₁ v5) :
    E J₁ fun i => Co (v0 i) ((v1 i).ref (v2 i)) (v3 i) (v4 i) (v5 i) := by
  have c : C fun z : ℕ × Bl × ℕ × Word × ℕ × WS => Co z.1 (z.2.1.ref z.2.2.1) z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 := by fun_prop
  exact c.eff.comp (h0.pair (h1.pair (h2.pair (h3.pair (h4.pair h5)))))

@[fun_prop] theorem solveE {v0 : I → ℕ} {v1 : I → WS} {v2 : I → Word} {v3 : I → WS}
    (h0 : E J₁ v0) (h1 : E J₁ v1) (h2 : E J₁ v2) (h3 : E J₁ v3) :
    E J₁ fun i => Solves (v0 i) (v1 i) (v2 i) (v3 i) := by
  have c : C fun z : ℕ × WS × Word × WS => Solves z.1 z.2.1 z.2.2.1 z.2.2.2 := by fun_prop
  exact c.eff.comp (h0.pair (h1.pair (h2.pair h3)))

variable {g : I → GuideCode} {r s t k : I → ℕ} {f q : I → Bl} {u w : I → Word} {S : I → WS}

@[fun_prop] theorem getSize (hg : E J₁ g) : E J₁ fun i => (club (g i)).size := sizeE hg

@[fun_prop] theorem askE (hg : E J₁ g) (ht : E J₁ t) (hk : E J₁ k)
    (hf : E J₁ f) (hu : E J₁ u) (hw : E J₁ w) (hs : E J₁ S) :
    E J₁ fun i => Ask (club (g i)) (t i) (k i) (f i) (u i) (w i) (w i) (S i) := by
  change E J₁ fun i => IfP ((club (g i)).Ordinary (u i) (w i)) (w i ∈ (f i).L (S i)) ∧
    AllLT (club (g i)).size fun j => IfP ((club (g i)).Special j (u i) (w i))
      (Co (t i) ((f i).ref j) (w i) (k i) (S i))
  exact E.and ((ordinaryE hg hu hw).imp (inOrdE hf hw hs)) (by fun_prop)

@[fun_prop] theorem requestE (hg : E J₁ g) (ht : E J₁ t) (hk : E J₁ k)
    (hf : E J₁ f) (hu : E J₁ u) (hs : E J₁ S) :
    E J₁ fun i => Request (club (g i)) (t i) (k i) (f i) (u i) (S i) := by
  change E J₁ fun i => All (V (u i)) fun w =>
    Ask (club (g i)) (t i) (k i) (f i) (u i) w w (S i)
  fun_prop

@[fun_prop] theorem productE (hg : E J₁ g) (hr : E J₁ r) (ht : E J₁ t) (hk : E J₁ k)
    (hf : E J₁ f) :
    E J₁ fun i => ProductTest (club (g i)) (r i) (t i) (k i) (f i) := by
  unfold ProductTest
  fun_prop

def locals (m r t : ℕ) (X : Bl) :=
  r < t ∧ X.grade ≤ G r ∧ Local r t X.L ∧ Norm r t X.L (B r X.grade) ∧
  AllLT m (fun i => Local r t (X.ref i) ∧ X.L ≤ X.ref i) ∧ X.E ⊆ H t

@[fun_prop] theorem localsE {v0 : I → ℕ} {v1 : I → ℕ} {v2 : I → ℕ} {v3 : I → Bl}
    (h0 : E J₁ v0) (h1 : E J₁ v1) (h2 : E J₁ v2) (h3 : E J₁ v3) :
    E J₁ fun i => locals (v0 i) (v1 i) (v2 i) (v3 i) := by
  have c : C fun z : ℕ × ℕ × ℕ × Bl => locals z.1 z.2.1 z.2.2.1 z.2.2.2 := by unfold locals; fun_prop
  exact c.eff.comp (h0.pair (h1.pair (h2.pair h3)))

@[fun_prop] theorem stateE (hg : E J₁ g) (hr : E J₁ r) (ht : E J₁ t) (hf : E J₁ f) :
    E J₁ fun i => State (club (g i)) (r i) (t i) (f i) := by
  have e : E J₁ fun i => (club (g i)).Ready (r i) ∧
      locals (club (g i)).size (r i) (t i) (f i) ∧
      ProductTest (club (g i)) (r i) (t i) (b (r i) (f i).grade) (f i) := by fun_prop
  refine e.of_eq (fun i => propext ⟨?_,?_⟩)
  · rintro ⟨v,⟨l,a,u,h,m,s⟩,p⟩
    exact ⟨l,v,a,u,h,m,s,(product_iff u).mpr p⟩
  · rintro ⟨l,v,a,u,h,m,s,p⟩
    exact ⟨v,⟨l,a,u,h,m,s⟩,(product_iff u).mp p⟩

def belowSize (m : ℕ) (X Y : Bl) := X.grade ≤ Y.grade ∧ X.L ≤ Y.L ∧
    AllLT m (fun i => X.ref i = Y.ref i) ∧ X.E ⊆ Y.E

@[fun_prop] theorem belowSizeE {v0 : I → ℕ} {v1 : I → Bl} {v2 : I → Bl}
    (h0 : E J₁ v0) (h1 : E J₁ v1) (h2 : E J₁ v2) :
    E J₁ fun i => belowSize (v0 i) (v1 i) (v2 i) := by
  have c : C fun z : ℕ × Bl × Bl => belowSize z.1 z.2.1 z.2.2 := by unfold belowSize; fun_prop
  exact c.eff.comp (h0.pair (h1.pair h2))

@[fun_prop] theorem belowE (hg : E J₁ g) (hf : E J₁ f) (hq : E J₁ q) :
    E J₁ fun i => Bl.Below (club (g i)) (f i) (q i) :=
  (belowSizeE (sizeE hg) hf hq).of_eq fun _ => propext ⟨
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩, fun h => ⟨h.grade,h.ord,h.ref,h.ext⟩⟩

def dummy (m : ℕ) : Club := {Club.nil with size := m}

@[fun_prop] theorem freshSizeE {v0 : I → ℕ} {v1 : I → ℕ}
    (h0 : E J₁ v0) (h1 : E J₁ v1) :
    E J₁ fun i => fresh (dummy (v0 i)) (v1 i) := by
  have c : C fun z : ℕ × ℕ => fresh (dummy z.1) z.2 := by dsimp only [fresh,dummy]; fun_prop
  exact c.eff.comp (h0.pair h1)

@[fun_prop] theorem compSizeE {v0 : I → ℕ} {v1 : I → ℕ} {v2 : I → Bl} {v3 : I → Bl}
    (h0 : E J₁ v0) (h1 : E J₁ v1) (h2 : E J₁ v2) (h3 : E J₁ v3) :
    E J₁ fun i => Bl.comp (dummy (v0 i)) (v1 i) (v2 i) (v3 i) := by
  have c : C fun z : ℕ × ℕ × Bl × Bl => Bl.comp (dummy z.1) z.2.1 z.2.2.1 z.2.2.2 := by dsimp only [Bl.comp,dummy]; fun_prop
  exact c.eff.comp (h0.pair (h1.pair (h2.pair h3)))

@[fun_prop] theorem freshE (hg : E J₁ g) (hr : E J₁ r) :
    E J₁ fun i => fresh (club (g i)) (r i) := freshSizeE (sizeE hg) hr

@[fun_prop] theorem compE (hg : E J₁ g) (hs : E J₁ s) (hf : E J₁ f) (hq : E J₁ q) :
    E J₁ fun i => Bl.comp (club (g i)) (s i) (f i) (q i) :=
  compSizeE (sizeE hg) hs hf hq

end GuideCode
end Yates

end

end

/-! ## File Yates/GridCode.lean -/

section

/-!
# Verifying an infinite grid

We retain an index for a computable supply of fresh levels. This turns
plentifulness into a universal test, on a par with validity and composition.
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

theorem E.raise {f : I → A} (h : E J₁ f) : E J₂ f := by unfold J₂; exact h.up

theorem E.forall₁ {P : I → X → Prop} (h : E J₁ fun z : I × X => P z.1 z.2) :
    E J₂ fun i => ∀ j, P i j := by unfold J₂; exact E.allJ (P:=P) h

theorem E.forall₂ {P : I → X → Y → Prop}
    (h : E J₁ fun z : I × X × Y => P z.1 z.2.1 z.2.2) :
    E J₂ fun i => ∀ j k, P i j k :=
  (E.forall₁ (P:=fun i (p : X × Y) => P i p.1 p.2) h).of_eq (by simp)

theorem E.forall₃ {P : I → X → Y → Z → Prop}
    (h : E J₁ fun z : I × X × Y × Z => P z.1 z.2.1 z.2.2.1 z.2.2.2) :
    E J₂ fun i => ∀ j k l, P i j k l :=
  (E.forall₁ (P:=fun i (p : X × Y × Z) => P i p.1 p.2.1 p.2.2) h).of_eq (by simp)

abbrev GridCode := Full × Full × Full

namespace GridCode

def cut (d : GridCode) (n : ℕ) : Prop := d.1.eval n
def span (d : GridCode) (r t : ℕ) : Bl := d.2.1.eval (r,t)
def free (d : GridCode) (j : ℕ) : ℕ := d.2.2.eval j

variable {d : I → GridCode} {g : I → GuideCode} {r t : I → ℕ} {D : GridCode} {a : Club}

@[fun_prop] theorem cutE (hd : E J₁ d) (hr : E J₁ r) :
    E J₁ fun i => cut (d i) (r i) := Full.evalE hd.fst hr

@[fun_prop] theorem spanE (hd : E J₁ d) (hr : E J₁ r) (ht : E J₁ t) :
    E J₁ fun i => span (d i) (r i) (t i) := Full.evalE hd.snd.fst (hr.pair ht)

@[fun_prop] theorem freeE (hd : E J₁ d) (hr : E J₁ r) :
    E J₁ fun i => free (d i) (r i) := Full.evalE hd.snd.snd hr

@[fun_prop] theorem intervalE (hd : E J₁ d) (hr : E J₁ r) (ht : E J₁ t) :
    E J₁ fun i => Interval (cut (d i)) (r i) (t i) :=
  ((cutE hd hr).and ((cutE hd ht).and (hr.lt ht))).of_eq fun _ => propext
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.left,h.right,h.lt⟩⟩

def Valid (a : Club) (D : GridCode) :=
  (∀ r t, IfP (Interval (cut D) r t) (State a r t (span D r t))) ∧
  (∀ r s t, IfP (Interval (cut D) r s ∧ Interval (cut D) s t)
    (span D r t = Bl.comp a s (span D r s) (span D s t))) ∧
  (∀ j, j ≤ free D j ∧ Interval (cut D) (free D j) (free D j+1) ∧
    span D (free D j) (free D j+1) = fresh a (free D j))

def decode (h : Valid a D) : Grid a where
  cut := cut D
  span := span D
  cutC := Full.evalC _
  spanC := Full.evalC _
  valid _ _ := h.1 _ _
  join r s t b c := h.2.1 r s t ⟨b,c⟩
  plentiful j := ⟨_,h.2.2 j⟩

@[fun_prop] theorem validE (hg : E J₁ g) (hd : E J₁ d) :
    E J₂ fun i => Valid (club (g i)) (d i) := by
  unfold Valid
  refine E.and (E.forall₂ ?_) (E.and (E.forall₃ ?_) (E.forall₁ ?_)) <;> fun_prop

theorem index (L : Grid a) : ∃ D, ∃ h : Valid a D, decode h = L := by
  obtain ⟨f,c,u⟩ := C.choose (p:=fun j n => j ≤ n ∧ L.Free n) (by fun_prop) L.plentiful
  obtain ⟨p,v⟩ := Full.complete L.cutC
  obtain ⟨q,b⟩ := Full.complete L.spanC
  obtain ⟨r,w⟩ := Full.complete c
  let D := (p,q,r)
  have ac : cut D = L.cut := v
  have as' : span D = L.span := funext fun i => funext fun j => congrFun b (i,j)
  have af : free D = f := w
  have h : Valid a D := by
    rw [Valid,ac,as',af]
    exact ⟨fun _ _ t => L.valid t,fun _ _ _ t => L.join t.1 t.2,u⟩
  refine ⟨D,h,?_⟩
  cases L
  simp only [decode,ac,as']

open ClassCode

def Meets (a : Club) (D : GridCode) (e : ℕ) :=
  ∀ r t X, IfP (Interval (cut D) r t ∧ State a r t X ∧ Bl.Below a X (span D r t))
    (Ex X.E (Live e))

theorem meets_iff {e : ℕ} (h : Valid a D) :
    Meets a D e ↔ Room (body e) (decode h) := by
  constructor
  · intro u r t X p
    exact (live_level (n:=t) (fun _ b => H_len (p.st.sub b))).mp
      (u r t X ⟨p.int,p.st,p.below⟩)
  · rintro u r t X ⟨b,p,q⟩
    exact (live_level (n:=t) (fun _ v => H_len (p.sub v))).mpr (u ⟨b,p,q⟩)

@[fun_prop] theorem meetsE {e : I → ℕ} (hg : E J₁ g) (hd : E J₁ d) (he : E J₁ e) :
    E J₂ fun i => Meets (club (g i)) (d i) (e i) := by
  unfold Meets
  refine E.forall₃ ?_
  fun_prop

def Obedient (D : GridCode) (e : ℕ) :=
  ∀ x ∈ body e, ∀ z : ℕ × ℕ, IfP (Interval (cut D) z.1 z.2)
    (pref x z.2 ∈ (span D z.1 z.2).E)

theorem obey_iff {e : ℕ} (h : Valid a D) : Obedient D e ↔ ∀ x ∈ body e, Obeys (decode h) x :=
  ⟨fun v x b r s => v x b (r,s),fun v x b r => v x b r.1 r.2⟩

@[fun_prop] theorem obeyE {e : I → ℕ} (hd : E J₁ d) (he : E J₁ e) :
    E J₂ fun i => Obedient (d i) (e i) := by
  unfold Obedient
  apply on_paths (u:=fun _ (z : ℕ × ℕ) => z.2)
    (fun i z w => IfP (Interval (cut (d i)) z.1 z.2) (w ∈ (span (d i) z.1 z.2).E))
    (fun _ _ _ => Iff.rfl) he <;> fun_prop

end GridCode
end Yates

end

end

/-! ## File Yates/PathTests.lean -/

section

/-!
# Testing legality, separation and recovery on closed classes

For recovery we ask for a computable supply of levels at which the path
explicitly decodes the initial segment. The construction already provides
this stronger form of its Turing reductions.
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

def ReadAt (x : RealN) (p : Table) (n : ℕ) :=
  decode n (follow x (p.eval x) n) = pref x n

def Recovers (a : Club) (P : Set RealN) (f : ℕ × ℕ → ℕ) :=
  ∀ x ∈ P, ∀ z : ℕ × ℕ, IfP (z.1 < a.size)
    (z.2 < f z ∧ ReadAt x (a.dir z.1) (f z))

theorem Recovers.tr {a : Club} {P : Set RealN} {f : ℕ × ℕ → ℕ}
    (u : Recovers a P f) (c : C f) (hi : i < a.size) (h : x ∈ P) :
    x ≼ₜ follow x ((a.dir i).eval x) :=
  decode_tr (f:=fun j => f (i,j)) (by fun_prop) (fun j => (u _ h (i,j) hi).1)
    (fun j => (u _ h (i,j) hi).2)

namespace ClassCode

def LocalLegal (n : ℕ) (w : Word) := (w.take n,labels (pad w n)) ∈ edges n

@[fun_prop] theorem localLegalE {v0 : I → ℕ} {v1 : I → Word}
    (h0 : E J₁ v0) (h1 : E J₁ v1) :
    E J₁ fun i => LocalLegal (v0 i) (v1 i) := by
  have c : C fun z : ℕ × Word => LocalLegal z.1 z.2 := by unfold LocalLegal; fun_prop
  exact c.eff.comp (h0.pair h1)

theorem legalE {e : I → ℕ} (he : E J₁ e) :
    E J₂ fun i => ∀ x ∈ body (e i), Legal x := by
  have t := on_paths (a:=e) (u:=fun _ j => j+1)
    (p:=fun _ j x => (pref x j,labels (x j)) ∈ edges j)
    (fun _ j w => LocalLegal j w)
    (fun i j x => by dsimp only [LocalLegal]; rw [take_pref _ (Nat.le_succ _),pad_pref (Nat.lt_succ_self _)])
    he (by fun_prop) (by fun_prop)
  exact t.of_eq fun _ => propext
    ⟨fun h _ r => ⟨fits r,h _ r⟩,fun h _ r => (h _ r).2⟩

variable {e n : I → ℕ} {g : I → GuideCode} {f : I → Full}

theorem sepE (hg : E J₁ g) (he : E J₁ e) (hn : E J₁ n) :
    E J₂ fun i => ∀ x ∈ body (e i), (club (g i)).Separate x (n i) := by
  let p (i : I) (z : ℕ × ℕ) (x : RealN) :=
    IfP (z.1 < (club (g i)).size ∧ z.2 < (club (g i)).size ∧ z.1 ≠ z.2)
      (pref (((club (g i)).dir z.1).eval x) (n i) ≠ pref (((club (g i)).dir z.2).eval x) (n i))
  let u (i : I) (z : ℕ × ℕ) :=
    max (((club (g i)).dir z.1).bound (n i)) (((club (g i)).dir z.2).bound (n i))
  let t (i : I) (z : ℕ × ℕ) (w : Word) :=
    IfP (z.1 < (club (g i)).size ∧ z.2 < (club (g i)).size ∧ z.1 ≠ z.2)
      (((club (g i)).dir z.1).segment w (n i) ≠ ((club (g i)).dir z.2).segment w (n i))
  have b : E J₁ fun r : I × ℕ × ℕ => u r.1 r.2 := by unfold u; fun_prop
  have c : E J₁ fun r : I × (ℕ × ℕ) × Word => t r.1 r.2.1 r.2.2 := by unfold t; fun_prop
  have h : E J₂ fun i => ∀ x ∈ body (e i), ∀ z, p i z x := by
    apply on_paths (u:=u) t _ he b c
    intro i z x
    unfold t u p
    rw [Table.segment_pref _ _ (le_max_left _ _),Table.segment_pref _ _ (le_max_right _ _)]
  refine h.of_eq fun i => propext ⟨?_,?_⟩
  · exact fun r x a j b k c d => r _ a (j,k) ⟨b,c,d⟩
  · exact fun r x a z h => r _ a z.1 h.1 z.2 h.2.1 h.2.2

def ReadWord (n : ℕ) (w v : Word) := decode n (lab (labels (pad w n)) v) = w.take n

attribute [local irreducible] ReadWord decode

@[fun_prop] theorem readWordE {v0 : I → ℕ} {v1 : I → Word} {v2 : I → Word}
    (h0 : E J₁ v0) (h1 : E J₁ v1) (h2 : E J₁ v2) :
    E J₁ fun i => ReadWord (v0 i) (v1 i) (v2 i) := by
  have c : C fun z : ℕ × Word × Word => ReadWord z.1 z.2.1 z.2.2 := by unfold ReadWord; fun_prop
  exact c.eff.comp (h0.pair (h1.pair h2))

def reading (p : Table) (n : ℕ) := max (n+1) (p.bound (n+1))

theorem check_read (p : Table) (n : ℕ) (x : RealN) :
    ReadWord n (pref x (reading p n)) (p.segment (pref x (reading p n)) (n+1)) ↔
      ReadAt x p n := by
  have b : n < reading p n := Nat.lt_of_succ_le (le_max_left _ _)
  have a : p.bound (n+1) ≤ reading p n := le_max_right _ _
  rw [ReadWord,Table.segment_pref _ _ a,take_pref _ b.le,pad_pref b]
  rfl

@[fun_prop] theorem recoversE (hg : E J₁ g) (he : E J₁ e) (hf : E J₁ f) :
    E J₂ fun i => Recovers (club (g i)) (body (e i)) (f i).eval := by
  let k (i : I) (z : ℕ × ℕ) : ℕ := (f i).eval z
  let p (i : I) (z : ℕ × ℕ) := (club (g i)).dir z.1
  let u (i : I) (z : ℕ × ℕ) := reading (p i z) (k i z)
  let t (i : I) (z : ℕ × ℕ) (w : Word) :=
    IfP (z.1 < (club (g i)).size)
      (z.2 < k i z ∧ ReadWord (k i z) w ((p i z).segment w (k i z+1)))
  have b : E J₁ fun r : I × ℕ × ℕ => u r.1 r.2 := by unfold u reading k p; fun_prop
  have c : E J₁ fun r : I × (ℕ × ℕ) × Word => t r.1 r.2.1 r.2.2 := by
    unfold t k p; fun_prop
  unfold Recovers
  refine on_paths (u:=u) t ?_ he b c
  intro i z x
  unfold t u
  rw [check_read]

end ClassCode
end Yates

end

end

/-! ## File Yates/Frame.lean -/

section

/-!
# A presentation of stages

A name records closed-class, guide, grid and decoder indices. Correctness
is decidable in the second jump. Every stage used below has such a name.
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
open ClassCode

abbrev Frame := ℕ × ℕ × GuideCode × GridCode × Full

namespace Frame

def Valid (s : Frame) :=
  GridCode.Valid (club s.2.2.1) s.2.2.2.1 ∧
  GridCode.Meets (club s.2.2.1) s.2.2.2.1 s.1 ∧
  GridCode.Obedient s.2.2.2.1 s.1 ∧
  (∀ x ∈ body s.1, Legal x) ∧
  (∀ x ∈ body s.1, (club s.2.2.1).Separate x s.2.1) ∧
  Recovers (club s.2.2.1) (body s.1) s.2.2.2.2.eval

theorem validE : E J₂ Valid := by
  unfold Valid
  exact E.and (GridCode.validE (by fun_prop) (by fun_prop)) <| E.and
    (GridCode.meetsE (by fun_prop) (by fun_prop) (by fun_prop)) <| E.and
    (GridCode.obeyE (by fun_prop) (by fun_prop)) <| E.and (legalE (by fun_prop)) <| E.and
    (sepE (by fun_prop) (by fun_prop) (by fun_prop))
    (recoversE (by fun_prop) (by fun_prop) (by fun_prop))

end Frame

abbrev StageCode := Subtype Frame.Valid

namespace StageCode

def stage (s : StageCode) : Stage where
  a := club s.val.2.2.1
  D := ⟨GridCode.decode s.property.1,body s.val.1,closed _,s.property.2.2.2.1,
    (GridCode.obey_iff s.property.1).mp s.property.2.2.1,
    (GridCode.meets_iff s.property.1).mp s.property.2.1⟩
  len := s.val.2.1
  sep := s.property.2.2.2.2.1
  code _ hi _ h := s.property.2.2.2.2.2.tr (Full.evalC _) hi h

def bitPlace (s : StageCode) := GridCode.free s.val.2.2.2.1 0

theorem bitFree (s : StageCode) : s.stage.D.grid.Free s.bitPlace :=
  (s.property.1.2.2 0).2

@[fun_prop] theorem bitE : E J₁ bitPlace := by unfold bitPlace; fun_prop

end StageCode

def Prepared (S : Stage) :=
  UniformClub S.a ∧ ∃ f : ℕ × ℕ → ℕ, C f ∧ Recovers S.a S.P f

theorem Prepared.init : Prepared Stage.init :=
  ⟨UniformClub.nil,fun _ => 0,C.const _,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Prepared.index {S : Stage} (h : Prepared S) : ∃ s : StageCode, s.stage = S := by
  rcases S with ⟨a,D,l,sep,code⟩
  obtain ⟨u,f,c,r⟩ := h
  change UniformClub a at u
  obtain ⟨g,rfl⟩ := u.index
  obtain ⟨e,v⟩ := exhaustive D.ec (fun _ h => (D.legal _ h).1)
  obtain ⟨q,d,t⟩ := GridCode.index D.grid
  obtain ⟨p,b⟩ := Full.complete c
  rcases D with ⟨A,P,cl,leg,ob,room⟩
  change body e = P at v
  change GridCode.decode d = A at t
  subst P A
  have w : Frame.Valid (e,l,g,q,p) := by
    refine ⟨d,(GridCode.meets_iff d).mpr room,(GridCode.obey_iff d).mpr ob,leg,sep,?_⟩
    change Recovers (club g) (body e) p.eval
    rw [b]
    exact r
  exact ⟨⟨_,w⟩,rfl⟩

def startCode := Classical.choose Prepared.init.index

theorem start_eq : startCode.stage = Stage.init := Classical.choose_spec Prepared.init.index

instance : Presented StageCode := pSub Frame.validE startCode

theorem StageCode.prepared (s : StageCode) : Prepared s.stage := by
  let d := s.val.2.2.1
  have u : UniformClub (club d) := by
    unfold club
    refine ⟨Full.evalC _,?_,?_⟩
    · dsimp only [GuideCode.read]; fun_prop
    · dsimp only [GuideCode.read]; fun_prop
  exact ⟨u,_,Full.evalC _,s.property.2.2.2.2.2⟩

theorem Prepared.reduce {S : Stage} (h : Prepared S) (D : Cond S.a) (b : D.P ⊆ S.P) :
    Prepared (S.reduce D b) := by
  obtain ⟨u,f,c,r⟩ := h
  exact ⟨u,f,c,fun x p => r x (b p)⟩

end Yates

end

end

/-! ## File Yates/Prepared.lean -/

section

/-!
# Preserving names when the list of guides grows

The decoding levels come from the computable split of the old free
levels. We also prescribe an auxiliary bit at a named free level.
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
open Club

variable {a : Club} {p : Table} {l : ℕ} {S : Stage}

theorem Cond.activateLevels (D : Cond a) (sep : ∀ x ∈ D.P, (a.add p l).Separate x l) :
    ∃ E : Cond (a.add p l), E.P ⊆ D.P ∧
      ∃ f : ℕ → ℕ, C f ∧ ∀ x ∈ E.P, ∀ i, i < f i ∧ ReadAt x p.bits (f i) := by
  obtain ⟨n,h⟩ := a.seen_soon l
  let A := D.grid.tail (max n (p.bits.bound l))
  have rdy (t) (ht : A.cut t) : (a.add p l).Ready t := by
    have b : max n (p.bits.bound l) ≤ t := ht.1
    exact (A.ready ht).add (h.mono (by omega)) (by omega)
  obtain ⟨d⟩ := A.split_exists
  have room : Room D.P A := D.room.refine (D.grid.tail_refines _)
  obtain ⟨j,g⟩ := Trials.upgrade_room room d rdy
  refine ⟨ofRoom _ D.P D.ec D.legal g,fun _ h => h.1,?_⟩
  let f (i : ℕ) := d.on (j+i)
  have cf : C f := by unfold f; fun_prop
  have lt i : j+i < f i := d.le _
  refine ⟨_,cf,fun x q i => ⟨by have := lt i; omega,?_⟩⟩
  have hx := D.legal x q.1
  have sp := sep x q.1
  have ob : Obeys ((d.up p l rdy).tail j) x := q.2
  have s : d.flag (f i) := d.active _
  have e := (d.safe _ s).1
  have le := lt i
  have b := ob (f i) (f i+1)
    ⟨⟨by omega,e.left⟩,⟨by omega,e.right⟩,e.lt⟩
  change pref x (f i+1) ∈ ((d.up p l rdy).span (f i) (f i+1)).E at b
  rw [d.read_coding p l rdy s] at b
  have z := recover_level hx sp (show a.size < (a.add p l).size by simp)
    (cut_add a p l) (rdy _ e.left) b
  rw [dir_add] at z
  exact z

theorem Cond.writeBit (D : Cond a) {r : ℕ} (h : D.grid.Free r) (j : ℕ) :
    ∃ T : Cond a, T.P ⊆ D.P ∧ ∀ x ∈ T.P, mark (x r) = j % 2 := by
  let X := D.grid.span r (r+1)
  have J : j % 2 ∈ Zset r := by
    apply Finset.mem_range.mpr
    unfold Zsize
    have v : 0 < (r+1)*(2^r+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  let Y := X.change X.grade X.L (X.E.filter fun w => mark (pad w r) = j%2)
  have A : State a r (r+1) X := D.grid.valid h.1
  have B : State a r (r+1) Y := by
    apply A.change le_rfl le_rfl (Finset.filter_subset _ _) A.loc A.norm
    intro w b U p
    obtain ⟨v,hv,t,u,z⟩ := h.marked h.1 _ J _ b U p
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,z⟩,t,u⟩
  have e : Demand D.grid r (r+1) Y :=
    ⟨h.1,B,Bl.change_below le_rfl le_rfl (Finset.filter_subset _ _)⟩
  refine ⟨D.demand e,fun _ p => p.1,fun x p => ?_⟩
  have m : mark (pad (pref x (r+1)) r) = j%2 := (Finset.mem_filter.mp p.2).2
  rwa [pad_pref (Nat.lt_succ_self _)] at m

theorem Prepared.add {D : Cond (a.add p l)} {P : Set RealN} {f : ℕ × ℕ → ℕ}
    (h : Recovers a P f) (cf : C f) (c : D.P ⊆ P)
    {u : ℕ → ℕ} (cu : C u) (e : ∀ x ∈ D.P, ∀ i, i < u i ∧ ReadAt x p.bits (u i)) :
    ∃ g : ℕ × ℕ → ℕ, C g ∧ Recovers (a.add p l) D.P g := by
  let g (z : ℕ × ℕ) := mux (z.1 = a.size) (u z.2) (f z)
  refine ⟨g,by unfold g; fun_prop,fun x hx z hi => ?_⟩
  rw [size_add] at hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with eq|b
  · simpa only [g,mux,if_pos eq,eq,dir_add] using e x hx z.2
  · dsimp only [g,mux]
    rw [if_neg b.ne,dir_old b]
    exact h x (c hx) z b

theorem Prepared.transition (h : Prepared S) (p : Table) (j : ℕ) :
    ∃ T, Stage.Transition progAt p j S T ∧ Prepared T ∧
      ∃ i < T.a.size, ∀ x ∈ T.P, p.bits.eval x = (T.a.dir i).eval x := by
  obtain ⟨D,d,c⟩ := S.D.compare p S.a.size
  rcases c with ⟨i,hi,e⟩|⟨n,q⟩
  · let l := max S.len j
    obtain ⟨E,u,m⟩ := Stage.mark (S:=S) D progAt l j
    have b : E.P ⊆ S.P := u.trans d
    let T : Stage := ⟨S.a,E,l,fun x a => (S.sep _ (b a)).mono (le_max_left _ _),
        fun i hi _ a => S.code i hi _ (b a)⟩
    refine ⟨T,⟨b,Club.Extends.refl _,le_max_left _ _,le_max_right _ _,?_,m⟩,
      h.reduce E b,i,hi,fun x hx => e _ (u hx)⟩
    intro x hx; rw [e _ (u hx)]; exact S.code i hi x (b hx)
  · let l := max (max S.len n) j
    obtain ⟨E,u,r,t,v,m⟩ := Stage.mark (S:=S) D progAt l j
    have b : S.len ≤ l := by unfold l; omega
    have e : j ≤ l := le_max_right _ _
    have a : n ≤ l := by unfold l; omega
    have sep (x) (h : x ∈ E.P) : (S.a.add p l).Separate x l :=
      (S.sep _ (d (u h))).add (fun i hi => q i hi x (u h)) b a
    obtain ⟨R,k,z,cz,w⟩ := E.activateLevels sep
    have c : R.P ⊆ S.P := (k.trans u).trans d
    obtain ⟨g,f,cf,hf⟩ := h
    obtain ⟨y,cy,hy⟩ := Prepared.add hf cf c cz w
    let T : Stage := ⟨_,R,l,fun _ hx => sep _ (k hx),fun i hi _ b => hy.tr cy hi b⟩
    have t' : S.a.size < (S.a.add p l).size := by simp
    refine ⟨T,⟨c,Club.Extends.add _ _ _,b,e,?_,r,t,v,fun _ hx => m _ (k hx)⟩,
      ⟨g.add _ _,y,cy,hy⟩,S.a.size,t',?_⟩
    · intro x hx
      have s := hy.tr cy t' hx
      rwa [dir_add] at s
    · intro x _
      change _ = ((S.a.add p l).dir S.a.size).eval x
      rw [dir_add]

end Yates

end

end

/-! ## File Yates/Witnesses.lean -/

section

/-!
# Uniform witnesses for the two density statements

A successful bound, or a single input witnessing partiality, suffices
to decide totality. For separation we retain the two computable functions
provided by the batch construction.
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

variable {a : Club} {P Q' : Set RealN} {r : ℕ} {p : Table}

abbrev BoundData := ℕ × Full

def Bounds (j : ℕ) (P : Set RealN) (v : BoundData) :=
  (v.1 = 0 ∧ ∀ x ∈ P, ∀ i, Stops x j i (v.2.eval i)) ∨
  (v.1 ≠ 0 ∧ ∀ x ∈ P, Never (progAt j) (v.1-1) x)

namespace Bounds
variable {v : BoundData}

theorem mono (b : Bounds j P v) (h : Q' ⊆ P) : Bounds j Q' v :=
  b.imp (fun r => ⟨r.1,fun x t => r.2 x (h t)⟩) (fun r => ⟨r.1,fun x t => r.2 x (h t)⟩)

theorem settled (b : Bounds j P v) (h : x ∈ P) : Settled (progAt j) x :=
  b.elim (fun r => .inr ⟨_,Full.evalC _,r.2 x h⟩) (fun r => .inl ⟨_,r.2 x h⟩)

theorem total (b : Bounds j P v) (h : x ∈ P) : TotalAt x j ↔ v.1 = 0 := by
  rcases b with ⟨u,c⟩|⟨u,c⟩
  · exact ⟨fun _ => u,fun _ i => ⟨_,c x h i⟩⟩
  · refine ⟨fun g => ?_,fun f => (u f).elim⟩
    obtain ⟨s,t⟩ := g (v.1-1)
    exact (t (c x h s)).elim

theorem exists_sub (D : Cond a) (j : ℕ) :
    ∃ E : Cond a, E.P ⊆ D.P ∧ ∃ v, Bounds j E.P v := by
  by_cases p : ∃ i n, Room (D.P ∩ {x | Never (progAt j) i x}) (D.grid.tail n)
  · obtain ⟨i,n,h⟩ := p
    exact ⟨(D.tail n).cut (EC.never (progAt j) i) h,fun _ x => x.1,(i+1,Classical.arbitrary Full),
      .inr ⟨Nat.succ_ne_zero _,fun x hx => hx.2⟩⟩
  push_neg at p
  obtain ⟨B⟩ := D.levels
  let test : BatchTest := fun z => B.Halt (progAt j) z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have c : C test := by unfold test; fun_prop
  have g (i k : ℕ) : ∃ r t X b, k+1 < r ∧ Demand D.grid r t X ∧ test (i,r,t,X,b) := by
    obtain ⟨r,t,X,h,v⟩ := not_room.mp (p i (k+2))
    have l := h.of_refines (D.grid.tail_refines _)
    have d (x) (hx : x ∈ D.P) (u : pref x t ∈ X.E) : ¬ Never (progAt j) i x :=
      fun z => v x ⟨hx,z⟩ u
    obtain ⟨m,a⟩ := B.halt_of (progAt j) d
    exact ⟨_,_,_,m,h.int.left.1,l,a⟩
  obtain ⟨E,h,m,u,_,b,l⟩ := D.batch c g
  obtain ⟨q,y⟩ := Full.complete b
  refine ⟨E,h,(0,q),.inl ⟨rfl,?_⟩⟩
  dsimp only
  rw [y]
  intro x hx i
  obtain ⟨t,X,_,a,q⟩ := (l i).2
  exact Approx.Halt.correct (B:=B) (e:=progAt j) (i:=i) (m:=u i) (t:=t) (X:=X) a (h hx) (q x hx)

end Bounds

abbrev SepData := Full × Full
def Resolves (p : Table) (P : Set RealN) (m u : RealN) :=
  ∀ i, i ≤ m i ∧ ∀ x ∈ P, ∀ y ∈ P,
    pref (p.eval x) (u i) = pref (p.eval y) (u i) →
    ¬Disjoint (V (pref x (m i))) (V (pref y (m i)))

def Separates (p : Table) (P : Set RealN) (v : SepData) :=
  (∀ x ∈ P, p.eval x = v.1.eval) ∨ Resolves p P v.1.eval v.2.eval

theorem Approx.Cert.prefix_good {X : Bl} {B : Approx P} (h : B.Cert p r t X n) (e : r ≤ t) :
    ∀ x ∈ P, pref x t ∈ X.E → ∀ y ∈ P, pref y t ∈ X.E →
      pref (p.eval x) n = pref (p.eval y) n →
      ¬ Disjoint (V (pref x r)) (V (pref y r)) := by
  intro x hx u y hy v eq
  have l : t ≤ Approx.lengthAt p t n := le_max_left _ _
  have d : p.bound n ≤ Approx.lengthAt p t n := by unfold Approx.lengthAt; omega
  have b := h _ (B.path hx _) _ (B.path hy _)
  unfold IfP at b
  rw [take_pref _ l,take_pref _ l,p.segment_pref x d,p.segment_pref y d,eq,
    take_pref _ (e.trans l),take_pref _ (e.trans l)] at b
  exact b ⟨u,v,rfl⟩

namespace Separates
variable {v : SepData}

theorem mono (b : Separates p P v) (h : Q' ⊆ P) : Separates p Q' v := by
  rcases b with b|b
  · exact .inl fun _ r => b _ (h r)
  exact .inr fun i => ⟨(b i).1,fun _ r _ s => (b i).2 _ (h r) _ (h s)⟩

theorem handles {D : Cond a} (b : Separates p D.P v) (h : x ∈ D.P) : Handles p x := by
  rcases b with b|b
  · exact .inl (by rw [b x h]; exact Full.evalC _)
  refine .inr ⟨D.P,h,D.ec,D.legal,fun x hx y hy e => ?_⟩
  apply meet_of_levels (m:=v.1.eval) (fun i => (b i).1) (D.legal _ hx).1
  intro i
  exact (b i).2 _ hx _ hy (by rw [e])

theorem exists_sub (F : Cond a) (p : Table) :
    ∃ E : Cond a, E.P ⊆ F.P ∧ ∃ v, Separates p.bits E.P v := by
  by_cases e : ConstantOnSub F p.bits
  · obtain ⟨E,u,w,c,h⟩ := e
    obtain ⟨q,b⟩ := Full.complete c
    exact ⟨E,u,(q,q),.inl (fun x hx => (h x hx).trans b.symm)⟩
  obtain ⟨B⟩ := F.levels
  let test : BatchTest := fun z => B.Cert p.bits z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hp : C test := by unfold test; fun_prop
  have available (i j : ℕ) : ∃ r t X b, j+1 < r ∧ Demand F.grid r t X ∧ test (i,r,t,X,b) := by
    obtain ⟨r,h,u⟩ := F.grid.plentiful (j+2)
    obtain ⟨t,X,d,g⟩ := good_block p.binary e u
    obtain ⟨b,s⟩ := B.certify d.int.le g
    exact ⟨r,t,X,b,h,d,s⟩
  obtain ⟨E,h,m,u,cm,cu,k⟩ := F.batch hp available
  obtain ⟨q,bq⟩ := Full.complete cm
  obtain ⟨r,br⟩ := Full.complete cu
  refine ⟨E,h,(q,r),.inr ?_⟩
  dsimp only [Resolves]
  rw [bq,br]
  refine fun i => ⟨(k i).1,fun x hx y hy eq => ?_⟩
  obtain ⟨t,X,d,v,b⟩ := (k i).2
  have c : B.Cert p.bits (m i) t X (u i) := v
  exact c.prefix_good d.int.le x (h hx) (b _ hx) y (h hy) (b _ hy) eq

end Separates
end Yates

end

end

/-! ## File Yates/CheckWitnesses.lean -/

section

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

end

end

/-! ## File Yates/StepTests.lean -/

section

/-!
# Checking a transition

A marker, a guide index for the current table, and the two uniform
witnesses suffice to check a transition between named stages.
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
open ClassCode

namespace ClassCode
variable {a j r : I → ℕ} {q : I → Full} {g : I → GuideCode}

@[fun_prop] theorem zeroE {v0 : I → ℕ}
    (h0 : E J₁ v0) :
    E J₁ fun i => pref Zero (v0 i) := by
  have c : C fun z : ℕ => pref Zero z := by unfold Zero; fun_prop
  exact c.eff.comp h0

attribute [local irreducible] mark
@[fun_prop] theorem readMarkE {v0 : I → Word} {v1 : I → ℕ}
    (h0 : E J₁ v0) (h1 : E J₁ v1) :
    E J₁ fun i => mark (pad (v0 i) (v1 i)) := by
  have c : C fun z : Word × ℕ => mark (pad z.1 z.2) := by fun_prop
  exact c.eff.comp (h0.pair h1)

@[fun_prop] theorem avoidE {u : I → Word} (hg : E J₁ g) (hr : E J₁ r) (hu : E J₁ u) :
    E J₁ fun i => Avoid progAt (club (g i)) (r i) (u i) := by
  change E J₁ fun i => AllLT (r i+1) fun k =>
    ans (progAt k) (r i) (pref Zero (u i).length) ≠ mark (pad (u i) (r i))+1 ∧
    All (V (u i)) fun v => IfP ((club (g i)).Ordinary ((u i).take (r i)) (v.take (r i)))
      (ans (progAt k) (r i) v ≠ mark (pad (u i) (r i))+1)
  fun_prop

theorem blockedE (hg : E J₁ g) (hr : E J₁ r) (ha : E J₁ a) :
    E J₂ fun i => ∀ x ∈ body (a i), Blocked progAt (club (g i)) (r i) x := by
  unfold Blocked
  refine on_paths (u:=fun _ j => j)
    (fun i j w => IfP (r i < j) (Avoid progAt (club (g i)) (r i) w))
    (fun _ _ _ => Iff.rfl) ha ?_ ?_ <;> fun_prop

theorem matchE (hg : E J₁ g) (hj : E J₁ j) (hq : E J₁ q) (ha : E J₁ a) :
    E J₂ fun i => ∀ x ∈ body (a i), (q i).tt.bits.eval x =
      ((club (g i)).dir (j i)).eval x := by
  let d (i : I) := (club (g i)).dir (j i)
  let n (i : I) (k : ℕ) := max ((q i).tt.bound k) ((d i).bound k)
  let f (i : I) (k : ℕ) (w : Word) := (q i).tt.bits.segment w k = (d i).segment w k
  have h : E J₂ fun i => ∀ x ∈ body (a i), ∀ k,
      pref ((q i).tt.bits.eval x) k = pref ((d i).eval x) k := by
    refine on_paths (u:=n) f ?_ ha (by unfold n d; fun_prop) (by unfold f d; fun_prop)
    intro i k x
    have u : (q i).tt.bits.bound k ≤ n i k := le_max_left ((q i).tt.bound k) _
    have v : (d i).bound k ≤ n i k := le_max_right _ _
    unfold f
    rw [Table.segment_pref _ _ u,Table.segment_pref _ _ v]
  exact h.of_eq fun _ => propext
    ⟨fun t x b => pref_unique (t x b),fun t x b k => congrArg (fun y => pref y k) (t x b)⟩

theorem markedE (ha : E J₁ a) (hr : E J₁ r) (hj : E J₁ j) :
    E J₂ fun i => ∀ x ∈ body (a i), mark (x (r i)) = j i % 2 := by
  have h : E J₂ fun i => ∀ x ∈ body (a i), ∀ _ : ℕ, mark (x (r i)) = j i % 2 := by
    refine on_paths (u:=fun i _ => r i + 1)
      (fun i _ w => mark (pad w (r i)) = j i % 2)
      ?_ ha (by fun_prop) (by fun_prop)
    intro i k x
    dsimp only
    rw [pad_pref (Nat.lt_succ_self _)]
  exact h.of_eq (by simp)

end ClassCode

def Record (j : ℕ) (S T : Stage) (p : Table) (r i : ℕ) :=
  T.P ⊆ S.P ∧ S.a.Extends T.a ∧ S.len ≤ T.len ∧ j ≤ T.len ∧
  j ≤ r ∧ S.a.Seen r T.len ∧ (∀ x ∈ T.P, Blocked progAt S.a r x) ∧
  i < T.a.size ∧ ∀ x ∈ T.P, p.bits.eval x = (T.a.dir i).eval x

theorem Record.transition {S T : Stage} {p : Table} {r : ℕ} (h : Record j S T p r i) :
    Stage.Transition progAt p j S T := by
  obtain ⟨sub,keep,growth,len,b,seen,block,c,d⟩ := h
  exact ⟨sub,keep,growth,len,fun x hx => by rw [d _ hx]; exact T.code i c x hx,
    r,b,seen,block⟩

theorem recordE {S T : I → StageCode} {q : I → Full} {j r k : I → ℕ}
    (hj : E J₁ j) (hs : E J₁ S) (ht : E J₁ T) (hq : E J₁ q) (hr : E J₁ r) (hk : E J₁ k) :
    E J₂ fun i => Record (j i) (S i).stage (T i).stage (q i).tt (r i) (k i) := by
  have a := hs.val.snd.snd.fst
  have b := ht.val.snd.snd.fst
  have m := hs.val.snd.fst
  have n := ht.val.snd.fst
  have u := ht.val.fst
  exact E.and (subE u hs.val.fst) <| E.and (extendsE a b) <| E.and (m.le n).raise <|
    E.and (hj.le n).raise <| E.and (hj.le hr).raise <| E.and (seenE a hr n).raise <|
    E.and (blockedE a hr u) <| E.and (hk.lt (sizeE b)).raise (matchE b hk hq u)

abbrev RequestData := ℕ × StageCode × Full × ℕ
abbrev StepData := StageCode × ℕ × ℕ × BoundData × SepData

namespace StepData

def Checks (a : RequestData) (b : StepData) :=
  Record a.1 a.2.1.stage b.1.stage a.2.2.1.tt b.2.1 b.2.2.1 ∧
  (∀ x ∈ b.1.stage.P, mark (x a.2.1.bitPlace) = a.2.2.2 % 2) ∧
  Bounds a.1 b.1.stage.P b.2.2.2.1 ∧
  Separates a.2.2.1.tt.bits b.1.stage.P b.2.2.2.2

theorem checksE : E J₂ fun z : RequestData × StepData => Checks z.1 z.2 := by
  have a : E J₁ fun z : RequestData × StepData => z.1 := E.id.fst
  have b : E J₁ fun z : RequestData × StepData => z.2 := E.id.snd
  have p := a.snd.snd.fst
  have c := b.fst.val.fst
  exact E.and (recordE a.fst a.snd.fst b.fst p b.snd.fst b.snd.snd.fst) <|
    E.and (markedE c (StageCode.bitE.comp a.snd.fst) a.snd.snd.snd) <|
    E.and (boundsE a.fst c b.snd.snd.snd.fst) (separatesE p c b.snd.snd.snd.snd)

theorem available (a : RequestData) : ∃ b, Checks a b := by
  rcases a with ⟨j,s,q,k⟩
  obtain ⟨D,u,d⟩ := s.stage.D.writeBit s.bitFree k
  obtain ⟨E,v,f,w⟩ := Bounds.exists_sub D j
  obtain ⟨F,l,g,t⟩ := Separates.exists_sub E q.tt
  have h : F.P ⊆ s.stage.P := (l.trans v).trans u
  obtain ⟨T,m,c,i,b,e⟩ := (s.prepared.reduce F h).transition q.tt j
  obtain ⟨r,rfl⟩ := c.index
  have n := Stage.Transition.pull h m
  obtain ⟨z,hz,zs,zb⟩ := n.marker
  have o : r.stage.P ⊆ F.P := m.sub
  exact ⟨(r,z,i,f,g),⟨n.sub,n.keep,n.growth,n.length,hz,zs,zb,b,e⟩,
    fun _ p => d _ (v (l (o p))),w.mono (o.trans l),t.mono o⟩

theorem selection : ∃ f : RequestData → StepData, E J₂ f ∧ ∀ a, Checks a (f a) :=
  E.choose (P:=Checks) checksE available

end StepData
end Yates

end

end

/-! ## File Yates/Run.lean -/

section

/-!
# Running the construction and reading it back

We fix the *same* effective selection function in both computations.
For the reverse computation the current stage locates the bit, before
the next stage needs to be known.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR J₁ J₂ dList dFinset Pull.dPull Bl.dBl
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
attribute [local irreducible] GuideCode.club Full.eval Full.tt
open GuideCode

theorem ttBelow_of_universal (h : ∀ e, Settled (progAt e) x) : TTBelow x := by
  intro y hy
  obtain ⟨e,he⟩ := universal hy
  rcases h e with ⟨i,hi⟩|⟨b,hb,t⟩
  · obtain ⟨k,hk⟩ := he i
    rw [hi] at hk
    contradiction
  · refine ⟨⟨b,fun q => ans (progAt e) q.1 q.2 - 1,hb,by fun_prop⟩,?_⟩
    funext i
    change ans (progAt e) i (pref x (b i)) - 1 = _
    simp [he.sound (t i)]

namespace Stage
variable {f : ℕ → Stage} {q : ℕ → Table}

theorem named_target (seq : ∀ j, Transition progAt (q j) j (f j) (f (j+1)))
    (all : Function.Surjective q)
    (st : ∀ j, ∀ x ∈ (f (j+1)).P, Settled (progAt j) x)
    (tt : ∀ j, ∀ x ∈ (f (j+1)).P, Handles (q j).bits x) :
    ∃ x, (∀ j, x ∈ (f j).P) ∧ Target x := by
  have sub : Antitone fun j => (f j).P := antitone_nat_of_succ_le fun j => (seq j).sub
  obtain ⟨x,hx⟩ := EC.nested (P:=fun j => (f j).P)
    (fun j => (f j).D.ec) sub (fun j => (f j).D.nonempty)
    (s:=widths) (fun _ h => ((f 0).D.legal _ h).1)
  have l := (f 0).D.legal _ (hx 0)
  refine ⟨x,hx,l,?_,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨i,t⟩ := universal ((marks_tr x).trans h)
    exact (seq i).no_zero (hx _) le_rfl t
  · exact ttBelow_of_universal (fun i => st i x (hx _))
  · intro e
    obtain ⟨i,rfl⟩ := all e
    exact tt _ _ (hx _)
  · intro e
    obtain ⟨i,rfl⟩ := all e
    exact (seq i).recover _ (hx _)
  · intro y hy xy
    obtain ⟨i,t⟩ := universal ((marks_tr x).trans xy)
    obtain ⟨k,_,eq⟩ := fixed_guide seq hx hy t
    have a := hy.follow_route l.1
    rw [eq] at a
    rw [← a]
    exact follow_tr (TR.refl _) (Table.tr _ _)

end Stage

namespace Construction
variable {d : RealN}

def step (j : ℕ) (s : StageCode) (k : ℕ) : StepData :=
  StepData.selection.choose (j,s,parse j,k)

def stageAt (d : RealN) : ℕ → StageCode :=
  loop startCode fun j s => (step j s (d j)).1

def action (d : RealN) (j : ℕ) := step j (stageAt d j) (d j)

def Stages (d : RealN) (j : ℕ) := (stageAt d j).stage

def InAll (d x : RealN) := ∀ j, x ∈ (Stages d j).P

theorem correct (d : RealN) (j : ℕ) :
    StepData.Checks (j,stageAt d j,parse j,d j) (action d j) :=
  StepData.selection.choose_spec.2 _

theorem transition (d : RealN) (j : ℕ) :
    Stage.Transition progAt (listTT j) j (Stages d j) (Stages d (j+1)) :=
  (correct d j).1.transition

theorem outcome (d : RealN) : ∃ x, InAll d x ∧ Target x :=
  Stage.named_target (transition d) listTT_onto
    (fun j _ h => (correct d j).2.2.1.settled h)
    (fun j _ h => (correct d j).2.2.2.handles (D:=(Stages d (j+1)).D) h)

theorem stepE (h : J₂ ≼ₜ x) :
    E x fun z : ℕ × StageCode × ℕ => step z.1 z.2.1 z.2.2 := by
  have p : E x (parse (A:=Full)) := Presented.eff.trans h
  exact (StepData.selection.choose_spec.1.trans h).comp
    (E.id.fst.pair (E.id.snd.fst.pair ((p.comp E.id.fst).pair E.id.snd.snd)))

theorem runE (h : J₂ ≼ₜ d) : E d (stageAt d) := by
  have a : E d fun z : ℕ × StageCode => (z.1,z.2,d z.1) :=
    E.id.fst.pair (E.id.snd.pair ((TR.refl d).eff.comp E.id.fst))
  exact E.iter (f:=fun j s => (step j s (d j)).1) ((stepE h).comp a).fst startCode

theorem actionE (h : J₂ ≼ₜ d) : E d (action d) :=
  (stepE h).comp (E.id.pair ((runE h).pair (TR.refl d).eff))

theorem totality_tr (h : J₂ ≼ₜ d) (u : InAll d x) : totality x ≼ₜ d := by
  have a := (actionE h).snd.snd.snd.fst.fst
  have c := E.number.comp (a.eq (E.const 0))
  apply E.tr
  refine c.of_eq (fun j => ?_)
  exact congrArg num (propext ((correct d j).2.2.1.total (u (j+1))).symm)

def bit (x : RealN) (s : StageCode) := mark (x s.bitPlace)

theorem bit_correct (b : Binary d) (u : InAll d x) (j : ℕ) :
    bit x (stageAt d j) = d j :=
  ((correct d j).2.1 x (u (j+1))).trans (Nat.mod_eq_of_lt (b j))

def replay (x : RealN) : ℕ → StageCode :=
  loop startCode fun j s => (step j s (bit x s)).1

theorem replay_eq (b : Binary d) (u : InAll d x) (j : ℕ) : replay x j = stageAt d j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (step j (replay x j) (bit x (replay x j))).1 = (step j (stageAt d j) (d j)).1
    rw [ih,bit_correct b u]

theorem bitE (hx : x ≼ₜ y) (h : J₂ ≼ₜ y) : E y (bit x) :=
  (C.markC.eff).comp (hx.eff.comp (StageCode.bitE.raise.trans h))

theorem replayE (hx : x ≼ₜ y) (h : J₂ ≼ₜ y) : E y (replay x) := by
  have a : E y fun z : ℕ × StageCode => (z.1,z.2,bit x z.2) :=
    E.id.fst.pair (E.id.snd.pair ((bitE hx h).comp E.id.snd))
  exact E.iter (f:=fun j s => (step j s (bit x s)).1) ((stepE h).comp a).fst startCode

theorem read_back (b : Binary d) (u : InAll d x) (hx : x ≼ₜ y) (h : J₂ ≼ₜ y) : d ≼ₜ y :=
  (((bitE hx h).comp (replayE hx h)).of_eq fun j => by rw [replay_eq b u,bit_correct b u]).tr

end Construction

/-- The jump as an operation on ordinary degrees. -/
def degreeJump (a : Degree) := degree (jump (degree_surjective a).choose)

theorem degreeJump_eq (x : RealN) : degreeJump (degree x) = degree (jump x) := by
  have e := (degree_surjective (degree x)).choose_spec
  exact le_antisymm (degree_le.mpr (jump_mono (degree_le.mp e.le)))
    (degree_le.mpr (jump_mono (degree_le.mp e.ge)))

theorem degreeJump_mono : Monotone degreeJump := by
  intro a b h
  obtain ⟨x,rfl⟩ := degree_surjective a
  obtain ⟨y,rfl⟩ := degree_surjective b
  rw [degreeJump_eq,degreeJump_eq]
  exact degree_le.mpr (jump_mono (degree_le.mp h))

theorem degreeJump_strict (a : Degree) : a < degreeJump a := by
  obtain ⟨x,rfl⟩ := degree_surjective a
  rw [degreeJump_eq]
  exact degree_lt.mpr (jump_strict x)

theorem double_zero : degreeJump (degreeJump ⊥) = degree J₂ := by
  rw [← degree_zero,degreeJump_eq,degreeJump_eq,J₂,J₁]

theorem double_bound (a : Degree) :
    a ⊔ degree J₂ ≤ degreeJump (degreeJump a) := by
  apply sup_le
  · exact ((degreeJump_strict a).trans (degreeJump_strict _)).le
  rw [← double_zero]
  exact degreeJump_mono (degreeJump_mono bot_le)

open Construction in
/-- Exact jump control. The lower bound on the join is obtained by reading
the construction back. The upper bound on the jump uses totality. -/
theorem jump_control (d : Degree) (b : degree J₂ ≤ d) :
    ∃ x, Target x ∧ degreeJump (degreeJump (degree x)) = d ∧ degree x ⊔ degree J₂ = d := by
  obtain ⟨A,rfl⟩ := setDegree_surjective d
  rw [setDegree_eq] at b ⊢
  obtain ⟨x,h,t⟩ := outcome (chi A)
  have upper : degreeJump (degreeJump (degree x)) ≤ degree (chi A) := by
    rw [degreeJump_eq,degreeJump_eq,double_eq_totality]
    exact degree_le.mpr (totality_tr (degree_le.mp b) h)
  have lower : degree (chi A) ≤ degree x ⊔ degree J₂ := by
    rw [← degree_pair]
    have r := pairReal_le.mp (TR.refl (pairReal x J₂))
    exact degree_le.mpr (read_back (chi_binary A) h r.1 r.2)
  have mid := double_bound (degree x)
  exact ⟨x,t,le_antisymm upper (lower.trans mid),le_antisymm (mid.trans upper) lower⟩

theorem low₂_target :
    ∃ x, Target x ∧ degree (jump (jump x)) = degree J₂ := by
  obtain ⟨x,t,h,_⟩ := jump_control (degree J₂) le_rfl
  rw [degreeJump_eq,degreeJump_eq] at h
  exact ⟨x,t,h⟩

end Yates

end

end

/-! ## File Yates/Comparability.lean -/

section

/-!
# Comparing paths and the oracle

Computable domination converts a relative search for a halting stage
into a truth table. Thus all comparable paths have both reductions by
truth tables. Such paths are dense in the tree of labels.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

def TTEq (x y : RealN) := (∃ p : Table, p.eval x = y) ∧ ∃ p : Table, p.eval y = x

theorem tables_of_domination (h : HyperimmuneFree (degree x)) : TTBelow x := by
  intro y r
  obtain ⟨p,t⟩ := r.program
  let Q (i j : ℕ) := ans p i (pref x j) ≠ 0
  have c : C fun r : ℕ × Word => ans p r.1 r.2 ≠ 0 := by fun_prop
  have a : C fun z : ℕ × ℕ => z.1 := by fun_prop
  have b : C fun z : ℕ × ℕ => z.2 := by fun_prop
  have u : R x fun z : ℕ × ℕ => Q z.1 z.2 :=
    c.compR (a.rel.pair ((R.oracle x).prefR.comp b.rel))
  have g (i) : ∃ j, Q i j := by
    obtain ⟨j,w⟩ := t i
    exact ⟨j,by unfold Q; rw [w]; omega⟩
  obtain ⟨f,s,l⟩ := R.choose (p:=Q) u g
  obtain ⟨B,k,w⟩ := h f (degree_le.mpr s.toTR)
  have v : C B := by unfold C; exact k
  refine ⟨⟨B,fun r => ans p r.1 r.2 - 1,v,by fun_prop⟩,funext fun i => ?_⟩
  have q : ans p i ((pref x (B i)).take (f i)) ≠ 0 := by
    rw [take_pref _ (w i)]
    exact l i
  change ans p i (pref x (B i)) - 1 = _
  rw [ans_mono q,take_pref _ (w i),t.sound (l i),Nat.add_sub_cancel]

theorem TTEq.degree_eq (h : TTEq x y) : degree x = degree y := by
  obtain ⟨⟨p,u⟩,q,v⟩ := h
  apply le_antisymm
  · exact degree_le.mpr (v ▸ q.tr y)
  · exact degree_le.mpr (u ▸ p.tr x)

theorem Target.path_tt (h : Target x) (p : Path x y) :
    TTEq x y ↔ y ≼ₜ x := by
  refine ⟨fun t => degree_le.mp t.degree_eq.ge,fun u => ?_⟩
  have v := (h.compare_path p).mp u
  have a : degree x = degree y := le_antisymm (degree_le.mpr v) (degree_le.mpr u)
  exact ⟨h.bound y u,tables_of_domination (a ▸ h.hyperimmuneFree) x v⟩

theorem Target.dense_paths (h : Target x) {w : Word} (u : w ∈ V (pref x n)) :
    ∃ y, Path x y ∧ pref y n = w ∧ TTEq x y := by
  obtain ⟨a,b,t⟩ := (memV _ _).mp u
  rw [len_pref] at b
  have e : Binary (pad a) := by
    intro i
    rcases lt_or_ge i n with l|l
    · exact Finset.mem_range.mp (vec_pad (s:=fun _ => Finset.range 2) b _ l)
    · rw [pad,getD_ge (by rwa [addr_len b])]
      decide
  have c : C (pad a) := by unfold pad; fun_prop
  have p := follow_path x e
  refine ⟨_,p,?_,(h.path_tt p).mpr (follow_tr (TR.refl _) c.rel.toTR)⟩
  rw [follow_pref,show pref (pad a) n = a by rw [← addr_len b,pref_pad],t]

theorem Target.only_path (h : Target x) (p : Path x y) (q : Path x z)
    (inc : ¬x ≼ₜ y) (u : z ≼ₜ y) : y = z :=
  by_contra fun ne => inc (two_paths_tr h.legal p q ne (TR.refl _) u)

end Yates

end

end

/-! ## File Yates/JumpSpecification.lean -/

section

/-!
# Characterization of the jump without choosing a machine model

The degree of the jump is the greatest degree of a domain of a
partial function recursive in the oracle, in mathlib's sense.
The proof also gives completeness by computable many-one reductions.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

def domSet (f : ℕ →. ℕ) : Set ℕ := {n | (f n).Dom}
def haltSet (x : RealN) : Set ℕ := {n | Halt x n.unpair.1 n.unpair.2}

theorem jump_characteristic (x : RealN) : jump x = chi (haltSet x) := by
  funext n
  by_cases h : Halt x n.unpair.1 n.unpair.2
  · rw [chi,if_pos (show n ∈ haltSet x from h)]
    exact (num_one _).mpr h
  · rw [chi,if_neg (show n ∉ haltSet x from h)]
    exact (num_zero _).mpr h

theorem complete_domain {f : ℕ →. ℕ} (u : TuringReducible f (tot x)) :
    ∃ g : RealN, Computable g ∧ ∀ i, i ∈ domSet f ↔ g i ∈ haltSet x := by
  obtain ⟨p,b⟩ := simulate u
  obtain ⟨d,_,a⟩ := compile (f:=fun _ i w => p.val (i,w)) (by fun_prop)
  have c : C fun i => Nat.pair (d 0) i := by fun_prop
  refine ⟨_,c.toComp,fun i => ?_⟩
  simp only [haltSet,Set.mem_setOf_eq,Nat.unpair_pair,halt_iff,a,Part.mem_some_iff,
    exists_eq_left]
  constructor
  · intro h
    obtain ⟨k,t⟩ := ((b i).2 _ (Part.get_mem (show (f i).Dom from h))).exists
    exact ⟨k,by dsimp only at t; rw [t]; omega⟩
  · rintro ⟨k,t⟩
    exact ((b i).1 k (p.val (i,pref x k)-1) (by dsimp only; omega)).1

theorem jump_domain (x : RealN) :
    ∃ f : ℕ →. ℕ, TuringReducible f (tot x) ∧ domSet f = haltSet x := by
  let a (n : ℕ) := num (¬ Stops x n.unpair.1.unpair.1 n.unpair.1.unpair.2 n.unpair.2)
  have c : C fun i : ℕ => (i.unpair.1.unpair,i.unpair.2) := by fun_prop
  have h : a ≼ₜ x := (C.numC.compR ((stopsR x).comp c.rel).not).toTR
  unfold TR at h
  let f (n : ℕ) := Nat.rfind fun s => (fun m => m = 0) <$> tot a (Nat.pair n s)
  refine ⟨f,RecursiveIn.rfind h,Set.ext fun n => ?_⟩
  have z (s : ℕ) : a (Nat.pair n s) = 0 ↔ Stops x n.unpair.1 n.unpair.2 s := by
    simp [a]
  change (f n).Dom ↔ Halt x n.unpair.1 n.unpair.2
  constructor
  · intro t
    have q := Part.get_mem t
    unfold f at q
    rw [Nat.mem_rfind] at q
    exact ⟨_,(z _).mp (by simpa [tot] using q.1)⟩
  · intro h
    have r : Nat.find h ∈ f n := by
      unfold f
      rw [Nat.mem_rfind]
      constructor
      · simpa [tot] using (z _).mpr (Nat.find_spec h)
      · intro s t
        simpa [tot] using mt (z s).mp (Nat.find_min h t)
    exact r.1

theorem domain_le_jump {f : ℕ →. ℕ} (u : TuringReducible f (tot x)) :
    setDegree (domSet f) ≤ degree (jump x) := by
  obtain ⟨g,c,t⟩ := complete_domain u
  have q : C g := by unfold C; exact c
  rw [jump_characteristic,setDegree_eq,degree_le]
  refine ((R.oracle (chi (haltSet x))).comp q.rel).of_eq (g:=chi (domSet f)) ?_ |>.toTR
  intro i
  by_cases h : i ∈ domSet f
  · simp [chi,h,(t i).mp h]
  · simp [chi,h,mt (t i).mpr h]

/-- Every set representative of the starting degree gives the same maximum. -/
def GreatestDomain (a b : Degree) :=
  ∀ A : Set ℕ, setDegree A = a →
    (∃ f : ℕ →. ℕ, TuringReducible f (tot (chi A)) ∧ setDegree (domSet f) = b) ∧
    ∀ f : ℕ →. ℕ, TuringReducible f (tot (chi A)) → setDegree (domSet f) ≤ b

theorem degreeJump_spec (a : Degree) : GreatestDomain a (degreeJump a) := by
  rintro A rfl
  rw [setDegree_eq,degreeJump_eq]
  obtain ⟨f,t,v⟩ := jump_domain (chi A)
  exact ⟨⟨f,t,by rw [v,jump_characteristic,setDegree_eq]⟩,fun _ g => domain_le_jump g⟩

theorem greatestDomain_iff {a b : Degree} : GreatestDomain a b ↔ b = degreeJump a := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ degreeJump_spec a⟩
  obtain ⟨A,rfl⟩ := setDegree_surjective a
  obtain ⟨⟨f,c,t⟩,m⟩ := h A rfl
  obtain ⟨⟨g,d,v⟩,n⟩ := degreeJump_spec _ A rfl
  exact le_antisymm (t ▸ n _ c) (v ▸ m _ d)

end Yates

end

end

/-! ## File Yates/SetForm.lean -/

section

/-!
# Restating the results directly on sets of natural numbers

The definitions below use only characteristic functions, reducibility
in mathlib and quantification over sets or functions. In particular no
description of stages or machines occurs in the statement.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Classical
namespace Yates.SetForm

def red (A B : Set ℕ) := TuringReducible (tot (chi A)) (tot (chi B))

def jumpRep (A B : Set ℕ) :=
  (∃ f : ℕ →. ℕ, TuringReducible f (tot (chi A)) ∧ red (domSet f) B ∧ red B (domSet f)) ∧
  ∀ f : ℕ →. ℕ, TuringReducible f (tot (chi A)) → red (domSet f) B

def joinRep (A B C : Set ℕ) :=
  red A C ∧ red B C ∧ ∀ D, red A D → red B D → red C D

def minimalSet (A : Set ℕ) :=
  ¬ red A ∅ ∧ ∀ B, red B A → red B ∅ ∨ red A B

def noCover (A : Set ℕ) :=
  ¬ ∃ B, red A B ∧ ¬ red B A ∧ ∀ C, red C B → ¬ red B C → red C A

def dominated (A : Set ℕ) :=
  ∀ f : ℕ → ℕ, TuringReducible (tot f) (tot (chi A)) →
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, f n ≤ g n

def cups (A : Set ℕ) :=
  ∀ B, red A B → ¬ red B A → ∃ C, red C B ∧ ¬ red B C ∧ joinRep A C B

variable {A B C : Set ℕ}

theorem red_iff : red A B ↔ setDegree A ≤ setDegree B := Iff.rfl

theorem jump_iff : jumpRep A B ↔ setDegree B = degreeJump (setDegree A) := by
  obtain ⟨⟨f,t,v⟩,k⟩ := degreeJump_spec _ A rfl
  constructor
  · rintro ⟨⟨g,h,_,q⟩,m⟩
    exact le_antisymm ((red_iff.mp q).trans (k _ h)) (v ▸ red_iff.mp (m _ t))
  · intro e
    have b := v.trans e.symm
    exact ⟨⟨f,t,red_iff.mpr b.le,red_iff.mpr b.ge⟩,
      fun g r => red_iff.mpr ((k g r).trans e.ge)⟩

theorem hasJump (A : Set ℕ) : ∃ B, jumpRep A B := by
  obtain ⟨B,h⟩ := setDegree_surjective (degreeJump (setDegree A))
  exact ⟨_,jump_iff.mpr h⟩

theorem join_iff : joinRep A B C ↔ setDegree A ⊔ setDegree B = setDegree C := by
  constructor
  · rintro ⟨u,v,t⟩
    refine le_antisymm (sup_le (red_iff.mp u) (red_iff.mp v)) ?_
    obtain ⟨D,e⟩ := setDegree_surjective (setDegree A ⊔ setDegree B)
    rw [← e]
    exact red_iff.mp (t D (red_iff.mpr (by rw [e]; exact le_sup_left))
      (red_iff.mpr (by rw [e]; exact le_sup_right)))
  · intro h
    exact ⟨red_iff.mpr (le_sup_left.trans h.le),red_iff.mpr (le_sup_right.trans h.le),
      fun _ u v => red_iff.mpr (h.ge.trans (sup_le (red_iff.mp u) (red_iff.mp v)))⟩

theorem to_sets (m : IsAtom (setDegree A)) (u : HyperimmuneFree (setDegree A))
    (c : Cupping (setDegree A)) : minimalSet A ∧ noCover A ∧ dominated A ∧ cups A := by
  refine ⟨⟨?_,?_⟩,?_,fun f t => u f t,?_⟩
  · intro h
    have b := red_iff.mp h
    rw [setDegree_empty] at b
    exact m.1 (le_bot_iff.mp b)
  · intro B t
    rcases (red_iff.mp t).eq_or_lt with e|e
    · exact .inr (red_iff.mpr e.ge)
    exact .inl (red_iff.mpr (by rw [setDegree_empty,m.2 _ e]))
  · rintro ⟨B,t,n,v⟩
    apply c.noStrongCover
    refine ⟨_,lt_of_le_not_ge (red_iff.mp t) (mt red_iff.mpr n),?_⟩
    intro d l
    obtain ⟨D,rfl⟩ := setDegree_surjective d
    exact red_iff.mp (v _ (red_iff.mpr l.le) (mt red_iff.mp l.not_ge))
  · intro B t n
    obtain ⟨d,l,e⟩ := c _ (lt_of_le_not_ge (red_iff.mp t) (mt red_iff.mpr n))
    obtain ⟨D,rfl⟩ := setDegree_surjective d
    exact ⟨D,red_iff.mpr l.le,mt red_iff.mp l.not_ge,join_iff.mpr e⟩

/-- The upper degree is arbitrary above the double jump of the empty set.
The first clause ensures the hypotheses can be realized. -/
theorem extended_sets :
    (∀ A, ∃ B, jumpRep A B) ∧
    ∀ U V D, jumpRep ∅ U → jumpRep U V → red V D →
      ∃ A W, minimalSet A ∧ noCover A ∧ dominated A ∧ cups A ∧
        jumpRep A W ∧ jumpRep W D ∧ joinRep A V D := by
  refine ⟨hasJump,?_⟩
  intro U V D a b c
  have h : setDegree V = degree J₂ := by
    rw [jump_iff.mp b,jump_iff.mp a,setDegree_empty,double_zero]
  obtain ⟨x,m,e,r⟩ := jump_control _ (h.ge.trans (red_iff.mp c))
  obtain ⟨A,p⟩ := setDegree_surjective (degree x)
  obtain ⟨W,q⟩ := hasJump A
  have g : IsAtom (setDegree A) := by rw [p]; exact degree_atom.mpr m.minimal
  obtain ⟨s,t,v,z⟩ := to_sets g (by rw [p]; exact m.hyperimmuneFree)
    (by rw [p]; exact m.cupping)
  refine ⟨A,W,s,t,v,z,q,jump_iff.mpr ?_,join_iff.mpr ?_⟩
  · rw [jump_iff.mp q,p,e]
  · rw [p,h,r]

end Yates.SetForm

end

end

/-! ## File Yates/Further.lean -/

section

/-!
# Further conclusions for the same witness

The degree jump is characterized by `degreeJump_spec` in terms of the
domains of partial functions recursive in a set. See also
`SetForm.extended_sets` for the main results on sets without a degree type.

The tree results use Lewis's partial coloring idea in `Yates.PathColor`.
-/

set_option autoImplicit false
noncomputable section
open Classical
namespace Yates

/-- Additional properties, all for the very same minimal degree. -/
structure ExampleDegree (a : Degree) : Prop where
  minimal : IsAtom a
  no_cover : ¬∃ b : Degree, a < b ∧ ∀ c < b, c ≤ a
  dominated : HyperimmuneFree a
  cups : Cupping a
  antichains : ∀ b > a, FullAntichain a b
  diagonal : ∃ f, degree f ≤ a ∧ DNR f
  changes : ∃ f, degree f ≤ a ∧ FPF f
  avoids : ∃ f, degree f ≤ a ∧ ∀ φ, Nat.Partrec φ → ∃ N, ∀ n > N, f n ∉ φ n
  no_basis : ¬Tree.TreeBasis a
  no_avoidance : ¬Tree.PerfectlyConeAvoiding a
  branch : ∀ T, Tree.Perfect T → Tree.deg T ≤ a → ∃ y, Tree.Branch T y ∧ degree y = a

theorem Target.properties {x : RealN} (h : Target x) : ExampleDegree (degree x) :=
  ⟨degree_atom.mpr h.minimal,h.cupping.noStrongCover,h.hyperimmuneFree,h.cupping,
    fun _ => h.antichain,h.dnr,h.fixedPointFree,h.avoidance,h.not_basis,
    h.not_perfectly_cone_avoiding,fun _ => h.branch⟩

/-- Every degree at least zero double jump occurs as both the double jump
of the example and its join with zero double jump. -/
theorem prescribed_jump (d : Degree) (b : degreeJump (degreeJump ⊥) ≤ d) :
    ∃ a, ExampleDegree a ∧ degreeJump (degreeJump a) = d ∧
      a ⊔ degreeJump (degreeJump ⊥) = d := by
  rw [double_zero] at b ⊢
  obtain ⟨x,h,e,r⟩ := jump_control _ b
  exact ⟨_,h.properties,e,r⟩

theorem low₂_example :
    ∃ a, ExampleDegree a ∧ degreeJump (degreeJump a) = degreeJump (degreeJump ⊥) := by
  obtain ⟨a,h,e,_⟩ := prescribed_jump _ le_rfl
  exact ⟨a,h,e⟩

theorem low₂_counterexample :
    ∃ a : Degree, IsAtom a ∧ degreeJump (degreeJump a) = degreeJump (degreeJump ⊥) ∧
      ¬∃ b : Degree, a < b ∧ ∀ c < b, c ≤ a := by
  obtain ⟨a,h,e⟩ := low₂_example
  exact ⟨a,h.minimal,e,h.no_cover⟩

end Yates

end

end

#check Yates.main
#check Yates.yates
#check Yates.negative_answer
#check Yates.yates_sets
#print axioms Yates.exists_target
#print axioms Yates.minimal_without_strong_minimal_cover
#print axioms Yates.main
#print axioms Yates.yates
#print axioms Yates.negative_answer
#print axioms Yates.yates_sets
#print Yates.ExampleDegree
#check Yates.prescribed_jump
#check Yates.low₂_example
#check Yates.low₂_counterexample
#check Yates.tree_counterexample
#check Yates.antichain
#check Yates.jump_control
#check Yates.degreeJump_spec
#check Yates.complete_domain
#check Yates.SetForm.extended_sets
#print axioms Yates.prescribed_jump
#print axioms Yates.low₂_example
#print axioms Yates.low₂_counterexample
#print axioms Yates.tree_counterexample
#print axioms Yates.antichain
#print axioms Yates.jump_control
#print axioms Yates.degreeJump_spec
#print axioms Yates.complete_domain
#print axioms Yates.SetForm.extended_sets
#print axioms Yates.greatestDomain_iff
#print axioms Yates.Target.path_tt
#print axioms Yates.Target.dense_paths
#print axioms Yates.Target.only_path
#print axioms Yates.Target.avoidance
#print axioms Yates.Target.dnr
#print axioms Yates.Target.fixedPointFree
#print axioms Yates.Target.branch
#print axioms Yates.Target.not_basis
#print axioms Yates.Target.not_perfectly_cone_avoiding
