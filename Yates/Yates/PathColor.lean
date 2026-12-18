import Yates.Programs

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
