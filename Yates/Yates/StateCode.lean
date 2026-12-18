import Yates.GuideCode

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
