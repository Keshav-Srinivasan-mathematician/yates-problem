import Yates.GridCode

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
