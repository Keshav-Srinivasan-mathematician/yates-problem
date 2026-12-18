import Yates.Schedule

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
