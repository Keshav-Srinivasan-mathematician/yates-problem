import Yates.Finite
import Mathlib.Data.Countable.Basic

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
