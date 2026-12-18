import Yates.Lists
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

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
