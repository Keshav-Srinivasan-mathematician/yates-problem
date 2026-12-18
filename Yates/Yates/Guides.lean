import Yates.Cover

/-!
# Designated directions

Each guide consists of a table and the cutoff used when it was
admitted. On arbitrary histories it is enabled if its prefix differs
from the prefixes of all earlier guides at that cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset Pull.dPull

structure Club where
  size : ℕ
  program : ℕ → Table
  cut : ℕ → ℕ

theorem C.all_fixed {I : Type} [D I] (n : ℕ) {p : I → ℕ → Prop}
    (h : ∀ i < n, C (fun x => p x i)) : C fun x => ∀ i < n, p x i := by
  induction n with
  | zero => exact (C.const True).of_eq (by simp)
  | succ n ih =>
    exact ((ih fun i hi => h i (by omega)).and (h n (by omega))).of_eq
      (fun _ => propext Nat.forall_lt_succ_right.symm)

theorem C.any_fixed {I : Type} [D I] (n : ℕ) {p : I → ℕ → Prop}
    (h : ∀ i < n, C (fun x => p x i)) : C fun x => ∃ i < n, p x i :=
  (C.all_fixed n (p:=fun x i => ¬p x i) (fun i hi => (h i hi).not)).not.of_eq (by simp)

namespace Club

def nil : Club := ⟨0,fun _ => default,fun _ => 0⟩
def add (a : Club) (p : Table) (l : ℕ) : Club :=
  ⟨a.size+1,fun i => if i = a.size then p else a.program i,
    fun i => if i = a.size then l else a.cut i⟩

def dir (a : Club) (i : ℕ) := (a.program i).bits
def Ready (a : Club) (n : ℕ) :=
  ∀ i < a.size, a.cut i ≤ n ∧ ∀ j ≤ i, (a.dir j).bound (a.cut i) ≤ n

def Seen (a : Club) (n l : ℕ) :=
  l ≤ n ∧ ∀ i < a.size, (a.dir i).bound l ≤ n

def Enabled (a : Club) (i : ℕ) (h : Word) :=
  ∀ j < i, (a.dir i).segment h (a.cut i) ≠ (a.dir j).segment h (a.cut i)

def MatchAt (p : Table) (h w : Word) :=
  AllLT (h.length+1) (fun l => IfP (p.bound l ≤ h.length)
    ((addr h w).take l = p.segment h l))

def Special (a : Club) (i : ℕ) (h w : Word) :=
  i < a.size ∧ a.Enabled i h ∧ MatchAt (a.dir i) h w

def Ordinary (a : Club) (h w : Word) := ∀ i < a.size, ¬a.Special i h w

def Separate (a : Club) (x : RealN) (l : ℕ) :=
  ∀ i < a.size, ∀ j < a.size, i ≠ j →
    pref ((a.dir i).eval x) l ≠ pref ((a.dir j).eval x) l

variable {a : Club} {p : Table} {m n i j k l : ℕ}
    {h w v : Word} {x y : RealN} {I : Type} [D I]

theorem cEnabled (a : Club) (i : ℕ) : C (a.Enabled i) := by
  unfold Enabled; apply C.all_fixed; intro; intro; fun_prop

attribute [fun_prop] cEnabled

@[fun_prop] theorem cMatch (p : Table) {h w : I → Word} (hh : C h) (hw : C w) :
    C fun j => MatchAt p (h j) (w j) := by unfold MatchAt; fun_prop

@[fun_prop] theorem cSp (a : Club) (i : ℕ) {h w : I → Word} (hh : C h) (hw : C w) :
    C fun j => a.Special i (h j) (w j) := by unfold Special; fun_prop

@[fun_prop] theorem cOrd (a : Club) {h w : I → Word} (hh : C h) (hw : C w) :
    C fun j => a.Ordinary (h j) (w j) := by
  unfold Ordinary; apply C.all_fixed; intro; intro; fun_prop

@[simp] theorem size_add (a : Club) (p : Table) (l : ℕ) : (a.add p l).size = a.size+1 := rfl

@[simp] theorem dir_add (a : Club) (p : Table) (l : ℕ) : (a.add p l).dir a.size = p.bits := by
  simp [dir,add]

theorem dir_old (e : i < a.size) : (a.add p l).dir i = a.dir i := by simp [dir,add,e.ne]
@[simp] theorem cut_add (a : Club) (p : Table) (l : ℕ) : (a.add p l).cut a.size = l := by
  simp [add]

theorem cut_old (e : i < a.size) : (a.add p l).cut i = a.cut i := by simp [add,e.ne]

theorem old_iff (e : i < a.size) :
    (a.add p l).Special i h w ↔ a.Special i h w := by
  unfold Special Enabled
  simp only [size_add, show i < a.size+1 by omega, e, true_and, dir_old e, cut_old e]
  exact and_congr (forall_congr' fun j => forall_congr' fun h => by rw [dir_old (h.trans e)]) Iff.rfl

theorem Ready.mono (h : a.Ready n) (e : n ≤ m) : a.Ready m :=
  fun i hi => ⟨(h i hi).1.trans e,fun j hj => ((h i hi).2 j hj).trans e⟩

theorem Seen.mono (h : a.Seen n l) (e : n ≤ m) : a.Seen m l :=
  ⟨h.1.trans e,fun i hi => (h.2 i hi).trans e⟩

theorem seen_soon (a : Club) (l : ℕ) : ∃ n, a.Seen n l := by
  refine ⟨max l ((Finset.range a.size).sup fun i => (a.dir i).bound l),
    le_max_left _ _,fun i hi => ?_⟩
  exact (Finset.le_sup (f:=fun j => (a.dir j).bound l) (Finset.mem_range.mpr hi)).trans
    (le_max_right _ _)

theorem Ready.add (h : a.Ready n) (e : a.Seen n l) (v : p.bits.bound l ≤ n) :
    (a.add p l).Ready n := by
  intro i hi
  rw [size_add] at hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
  · rw [cut_add]
    refine ⟨e.1,fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl|hj
    · rw [dir_add]; exact v
    · rw [dir_old hj]; exact e.2 _ hj
  · rw [cut_old hi]
    refine ⟨(h i hi).1,fun j hj => ?_⟩
    rw [dir_old (hj.trans_lt hi)]
    exact (h i hi).2 j hj

theorem segment_take {p : Table} (k : p.bound l ≤ m) (e : m ≤ h.length) :
    p.segment (h.take m) l = p.segment h l := by
  rw [← pref_pad_of_le e,p.segment_pref _ k]
  exact (by rw [← p.segment_pref _ (k.trans e),pref_pad])

theorem Special.segment (s : a.Special i h w) (k : l ≤ h.length)
    (t : (a.dir i).bound l ≤ h.length) : (addr h w).take l = (a.dir i).segment h l :=
  s.2.2 _ (Nat.lt_succ_of_le k) t

theorem Special.unique (r : a.Ready h.length) (s : a.Special i h w) (t : a.Special j h w) :
    i = j := by
  rcases lt_trichotomy i j with ij|e|ji
  · have b := r _ t.1
    exact (t.2.1 i ij ((t.segment b.1 (b.2 _ le_rfl)).symm.trans
      (s.segment b.1 (b.2 i ij.le)))).elim
  · exact e
  · have b := r _ s.1
    exact (s.2.1 j ji ((s.segment b.1 (b.2 _ le_rfl)).symm.trans
      (t.segment b.1 (b.2 j ji.le)))).elim

theorem Special.take (s : a.Special i h w) (r : a.Ready m)
    (hh : h ∈ H n) (hw : w ∈ V h) (e : m ≤ n) : a.Special i (h.take m) (w.take m) := by
  have le : m ≤ h.length := by rwa [H_len hh]
  have l : (h.take m).length = m := by rw [List.length_take,min_eq_left le]
  refine ⟨s.1,?_,?_⟩
  · intro j hj
    rw [segment_take ((r _ s.1).2 i le_rfl) le,segment_take ((r _ s.1).2 j hj.le) le]
    exact s.2.1 j hj
  · intro k hk tk
    rw [l] at hk tk
    rw [addr_take_eq hh hw e,List.take_take,min_eq_left (by omega : k ≤ m),segment_take tk le]
    exact s.segment (by omega) (tk.trans le)

theorem Ordinary.desc (o : a.Ordinary (h.take m) (w.take m)) (r : a.Ready m)
    (hh : h ∈ H n) (hw : w ∈ V h) (e : m ≤ n) : a.Ordinary h w :=
  fun i hi s => o i hi (s.take r hh hw e)

theorem ordinary_or (a : Club) (h w : Word) : a.Ordinary h w ∨ ∃ i, a.Special i h w := by
  by_cases e : a.Ordinary h w
  · exact .inl e
  · unfold Ordinary at e
    push_neg at e
    obtain ⟨i,_,t⟩ := e
    exact .inr ⟨i,t⟩

theorem Special.not_ord (s : a.Special i h w) : ¬ a.Ordinary h w := fun e => e _ s.1 s

theorem Special.track (h : a.Special i (pref x n) (pref y n)) (a' : Fits widths x)
    (hy : Path x y) (t : a.Seen n l) :
    pref (route x y) l = pref ((a.dir i).eval x) l := by
  have e := h.segment (l:=l) (by simpa using t.1) (by simpa using t.2 i h.1)
  rwa [← route_pref a' hy,take_pref _ t.1,Table.segment_pref _ _ (t.2 i h.1)] at e

theorem special_follow (r : a.Ready n) (hx : Fits widths x) (s : a.Separate x l)
    (e : a.cut i = l) (hi : i < a.size) :
    a.Special i (pref x n) (pref (follow x ((a.dir i).eval x)) n) := by
  have b := r i hi
  rw [e] at b
  refine ⟨hi,?_,?_⟩
  · intro j hj
    rw [e, Table.segment_pref _ _ (b.2 i le_rfl),Table.segment_pref _ _ (b.2 j hj.le)]
    exact s i hi j (hj.trans hi) hj.ne'
  · intro k hk t
    rw [len_pref] at hk t
    have d : Binary ((a.dir i).eval x) := Table.binary _ _
    rw [← route_pref hx (follow_path _ d),route_follow hx d,take_pref _ (Nat.le_of_lt_succ hk),
      Table.segment_pref _ _ t]

theorem Separate.mono (s : a.Separate x l) (e : l ≤ m) : a.Separate x m :=
  fun _ hi _ hj q r => s _ hi _ hj q (pref_mono r e)

theorem special_new (r : (a.add p l).Ready h.length)
    (s : (a.add p l).Special a.size h w) : a.Ordinary h w :=
  fun _ hi b => hi.ne (Special.unique r ((old_iff hi).mpr b) s)
end Club
end Yates
