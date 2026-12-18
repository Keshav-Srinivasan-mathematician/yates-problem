import Yates.Effective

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
