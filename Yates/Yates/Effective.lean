import Yates.Names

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
