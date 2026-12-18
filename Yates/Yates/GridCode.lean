import Yates.StateCode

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
