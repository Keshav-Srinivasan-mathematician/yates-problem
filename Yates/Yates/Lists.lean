import Yates.Recur

/-!
# Lists and canonical codes for finite sets

A finite set is coded by the least code of any list enumerating it. This makes its
code independent of order and repetition.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

theorem getD_lt {a : X} {l : List X} {i : ℕ} (hi : i < l.length) :
    l.getD i a = l[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem getD_ge {a : X} {l : List X} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i a = a := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

theorem map_getD (f : X → Y) (l : List X) (i : ℕ) (a : X) :
    (l.map f).getD i (f a) = f (l.getD i a) := by
  by_cases h : i < l.length
  · rw [getD_lt (by simpa using h), getD_lt h, List.getElem_map]
  · rw [getD_ge (by simpa using Nat.le_of_not_lt h), getD_ge (Nat.le_of_not_lt h)]

theorem map_range_getD (f : X → Y) (l : List X) (a : X) :
    (List.range l.length).map (fun i => f (l.getD i a)) = l.map f := by
  apply List.ext_getElem (by simp)
  intro i _ h
  simp only [List.getElem_map, List.getElem_range, getD_lt (by simpa using h : i < l.length)]

private theorem compMap {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun l : List ℕ => l.map f) := by
  let g := fun l : List ℕ => fun z : ℕ × List ℕ => z.2 ++ [f (l.getD z.1 0)]
  have hg : Computable₂ g :=
    Computable₂.mk <| Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp ((Primrec.list_getD 0).to_comp.comp Computable.fst
        (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec Computable.list_length (Computable.const []) hg).of_eq ?_
  intro l
  rw [← map_range_getD f l 0]
  generalize l.length = m
  induction m with
  | zero => rfl
  | succ j ih => simp only [Nat.rec, ih, List.range_succ, List.map_append, List.map_singleton, g]

def nlist (n : ℕ) : List ℕ := (Encodable.decode n).getD []
theorem compNList : Computable nlist := Primrec.decode.to_comp.option_getD (Computable.const [])

instance dList : D (List X) where
  num l := Encodable.encode (l.map num)
  readN n := (nlist n).map readN
  read_num l := by simp [nlist, List.map_map, Function.comp_def]
  norm := (Primrec.encode.to_comp.comp ((compMap (D.norm (X:=X))).comp compNList)).of_eq
    (fun n => by simp [List.map_map, Function.comp_def])

theorem num_list (l : List X) : num l = Encodable.encode (l.map num) := rfl

theorem C.onList {l : I → List X} (hl : C l) :
    Computable fun n => (l (readN n)).map num :=
  (compNList.comp hl.run).of_eq (by simp [nlist,num_list])

namespace C

theorem ofList {l : I → List X}
    (h : Computable fun n => (l (readN n)).map num) : C l :=
  Primrec.encode.to_comp.comp h

@[fun_prop] theorem len {l : I → List X} (hl : C l) :
    C fun i => (l i).length :=
  (Computable.list_length.comp hl.onList).of_eq (by simp)

@[fun_prop] theorem cons {x : I → X} {l : I → List X} (hx : C x) (hl : C l) :
    C fun i => x i :: l i :=
  ofList <| (Computable.list_cons.comp hx.run hl.onList).of_eq (by simp)

@[fun_prop] theorem append {l m : I → List X} (hl : C l) (hm : C m) :
    C fun i => l i ++ m i :=
  ofList <| (Computable.list_append.comp hl.onList hm.onList).of_eq (by simp)

@[fun_prop] theorem getD {l : I → List X} {n : I → ℕ} {a : I → X}
    (hl : C l) (hn : C n) (ha : C a) : C fun i => (l i).getD (n i) (a i) := by
  refine ((Computable.list_getElem?.comp hl.onList hn.run).option_getD ha.run).of_eq ?_
  intro m
  exact map_getD num _ _ _

@[fun_prop] theorem range {n : I → ℕ} (hn : C n) : C fun i => List.range (n i) :=
  ofList <| (Primrec.list_range.to_comp.comp hn.run).of_eq
    (by simp [show num (X:=ℕ) = _root_.id from rfl])

@[fun_prop] theorem tabulate {n : I → ℕ} {f : I → ℕ → X}
    (hn : C n) (hf : C fun z : I × ℕ => f z.1 z.2) :
    C fun i => (List.range (n i)).map (f i) := by
  let g := fun i j (l : List X) => l ++ [f i j]
  have hg : C fun z : I × ℕ × List X => g z.1 z.2.1 z.2.2 := by
    have r : C (fun z : I × ℕ × List X => (z.1,z.2.1)) := by fun_prop
    have s := C.comp hf r
    exact append (by fun_prop) (s.cons (C.const []))
  refine (loopC (C.const []) hg hn).of_eq ?_
  intro i
  generalize n i = m
  induction m with
  | zero => rfl
  | succ j ih => simp [g, ih, List.range_succ]

@[fun_prop] theorem map {l : I → List X} {f : I → X → Y}
    (hl : C l) (hf : C fun z : I × X => f z.1 z.2) :
    C fun i => (l i).map (f i) := by
  have h : C fun z : I × ℕ => (z.1, (l z.1).getD z.2 (readN 0)) := by fun_prop
  have h' := C.comp hf h
  refine (tabulate (f:=fun i n => f i ((l i).getD n (readN 0))) hl.len h').of_eq ?_
  intro i
  exact map_range_getD _ _ _

@[fun_prop] theorem take {l : I → List X} {n : I → ℕ} (hl : C l) (hn : C n) :
    C fun i => (l i).take (n i) := by
  have h : C fun i => (List.range (Min.min (n i) (l i).length)).map
      (fun j => (l i).getD j (readN 0)) := by fun_prop
  refine h.of_eq (fun i => ?_)
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  exact getD_lt (lt_of_lt_of_le hj (List.length_take_le' _ _))

end C

def Every (l : List X) (p : X → Prop) : Prop := ∀ x ∈ l, p x
def AnyIn (l : List X) (p : X → Prop) : Prop := ∃ x ∈ l, p x

@[fun_prop] theorem C.every {l : I → List X} {p : I → X → Prop}
    (hl : C l) (hp : C fun z : I × X => p z.1 z.2) :
    C fun i => Every (l i) (p i) := by
  have h : C fun z : I × ℕ => (z.1,(l z.1).getD z.2 (readN 0)) := by fun_prop
  have h' := C.comp hp h
  refine (C.allLT (p:=fun i j => p i ((l i).getD j (readN 0))) hl.len h').of_eq (fun i => ?_)
  apply propext
  constructor
  · intro ht x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    simpa only [getD_lt hj] using ht j hj
  · intro ht j hj
    rw [getD_lt hj]
    exact ht _ (List.getElem_mem _)

@[fun_prop] theorem C.anyIn {l : I → List X} {p : I → X → Prop}
    (hl : C l) (hp : C fun z : I × X => p z.1 z.2) :
    C fun i => AnyIn (l i) (p i) :=
  ((C.every (p:=fun i x => ¬p i x) hl hp.not).not).of_eq (by simp [AnyIn,Every])

@[fun_prop] theorem C.memList {l : I → List X} {x : I → X} (hx : C x) (hl : C l) :
    C fun i => x i ∈ l i := by
  have h : C fun i => AnyIn (l i) (fun a => x i = a) := by fun_prop
  exact h.of_eq (by simp [AnyIn])

theorem C.sameList {l m : I → List X} (hl : C l) (hm : C m) :
    C fun i => (l i).toFinset = (m i).toFinset := by
  have h : C fun i => Every (l i) (fun x => x ∈ m i) ∧ Every (m i) (fun x => x ∈ l i) := by
    fun_prop
  refine h.of_eq (fun i => propext ⟨fun r => ?_, fun r => ?_⟩)
  · ext x; simpa using (show x ∈ l i ↔ x ∈ m i from ⟨r.1 x, r.2 x⟩)
  · constructor <;> intro x hx
    · simpa using (show x ∈ (m i).toFinset by rw [← r]; simpa)
    · have e : x ∈ (l i).toFinset := by rw [r]; simpa
      simpa using e

private theorem hasCode (s : Finset X) : ∃ n, (readN (X:=List X) n).toFinset = s :=
  ⟨num s.toList, by rw [D.read_num]; simp⟩

def setN (s : Finset X) : ℕ := Nat.find (hasCode s)

@[simp] theorem setN_spec (s : Finset X) :
    (readN (X:=List X) (setN s)).toFinset = s := Nat.find_spec (hasCode s)

theorem setN_list : C (fun l : List X => setN l.toFinset) := by
  refine C.findN (p:=fun (l : List X) n => (readN (X:=List X) n).toFinset = l.toFinset) ?_
    (fun l => hasCode l.toFinset)
  exact C.sameList (by fun_prop) (by fun_prop)

instance dFinset : D (Finset X) where
  num := setN
  readN n := (readN (X:=List X) n).toFinset
  read_num := setN_spec
  norm := setN_list.run

def reprL (s : Finset X) : List X := readN (num s)
@[simp] theorem set_repr (s : Finset X) : (reprL s).toFinset = s := setN_spec _
@[simp] theorem mem_repr {s : Finset X} {x : X} : x ∈ reprL s ↔ x ∈ s :=
  (List.mem_toFinset.symm.trans (by rw [set_repr]))

@[fun_prop] theorem C.repr {f : I → Finset X} (hf : C f) : C fun i => reprL (f i) :=
  C.readC.comp (C.numC.comp hf)

@[fun_prop] theorem C.toFinset [DecidableEq X] {l : I → List X} (hl : C l) :
    C fun i => (l i).toFinset := by
  have h := C.comp (setN_list (X:=X)) hl
  change Computable (fun n => setN ((l (readN n)).toFinset))
  convert h.run using 1
  funext n
  exact congrArg setN (by ext; simp)

end Yates
