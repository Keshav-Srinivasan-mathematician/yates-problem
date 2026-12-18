import Yates.Jump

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
