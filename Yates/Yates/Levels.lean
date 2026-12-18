import Yates.Sparse

/-!
# Level parameters and alphabets

The finite data for the next level depend only on the current depth,
the possible histories so far, and the last absolute threshold.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R dProd dList dFinset

def Addr (n : ℕ) : Finset Word := vec (fun _ => Finset.range 2) n
def Zsize (n : ℕ) := (n+1)*(2^n+1)+1
def Zset (n : ℕ) := Finset.range (Zsize n)
def colors (n : ℕ) := (Zsize n+1)^(n+1)

abbrev Seed := Finset Word × ℕ

namespace Raw

def grades (s : Seed) := s.1.card^2+1
def small (s : Seed) (k : ℕ) := (s.2+2)*8^k
def tests (s : Seed) := 8*s.1.card
def big (n : ℕ) (s : Seed) (k : ℕ) : ℕ :=
  loop (4*small s 0+4) (fun j B => 4*small s (j+1)+4 + (colors n*B+2) +
    (B+2*B^(2^tests s))) k
def ratio (n : ℕ) (s : Seed) :=
  big n s (grades s) + (s.1.sup num + 1)*(small s (grades s)+1)
def data (n : ℕ) (s : Seed) := incidence s.1 (Addr (n+1)) (ratio n s)
def codes (n : ℕ) (s : Seed) : Finset ℕ :=
  (((data n s).2).product (Zset n)).image (fun z => num (z.1.2,z.2))
def step (n : ℕ) (s : Seed) : Seed :=
  (nextS s.1 (codes n s),big n s (grades s))

end Raw

def seed (n : ℕ) : Seed := loop ({[]},0) Raw.step n
def H (n : ℕ) := (seed n).1
def G (n : ℕ) := Raw.grades (seed n)
def b (n k : ℕ) := Raw.small (seed n) k
def B (n k : ℕ) := Raw.big n (seed n) k
def budget (n : ℕ) := Raw.tests (seed n)
def ratio (n : ℕ) := Raw.ratio n (seed n)
def cutoff (n : ℕ) := (Raw.data n (seed n)).1
def edges (n : ℕ) := (Raw.data n (seed n)).2
def Q (n : ℕ) := Finset.range (ratio n * cutoff n)
def widths (n : ℕ) := Raw.codes n (seed n)
def W (n : ℕ) := vec Q n
def unitSize (n : ℕ) := (b n (G n)+1)*cutoff n
def decode (n y : ℕ) : Word := readN (y / unitSize n)
def row (v : Link) (z : ℕ) := num (v,z)
def labels (r : ℕ) := (readN (X:=Link × ℕ) r).1
def mark (r : ℕ) := (readN (X:=Link × ℕ) r).2
def marks (x : RealN) (i : ℕ) := mark (x i)

variable {n m j k : ℕ} {I : Type} [D I]

@[fun_prop] theorem C.addr : C Addr := by unfold Addr; fun_prop
@[fun_prop] theorem C.zsize : C Zsize := by unfold Zsize; fun_prop
@[fun_prop] theorem C.zset : C Zset := by unfold Zset; fun_prop
@[fun_prop] theorem C.colorsC : C colors := by unfold colors; fun_prop

open Raw in
@[fun_prop] theorem C.seedC : C seed := by
  unfold seed step codes data Raw.ratio big small grades tests
  fun_prop

@[fun_prop] theorem C.HC : C H := by unfold H; fun_prop
@[fun_prop] theorem C.GC : C G := by unfold G Raw.grades; fun_prop

@[fun_prop] theorem C.bC {n k : I → ℕ} (hn : C n) (hk : C k) :
    C fun i => b (n i) (k i) := by unfold b Raw.small; fun_prop

@[fun_prop] theorem C.BC {n k : I → ℕ} (hn : C n) (hk : C k) :
    C fun i => B (n i) (k i) := by unfold B Raw.big Raw.tests Raw.small; fun_prop

@[fun_prop] theorem C.ratioC : C ratio := by
  change C (fun n => B n (G n) + ((H n).sup num+1)*(b n (G n)+1))
  fun_prop

@[fun_prop] theorem C.cutoffC : C cutoff := by
  change C (fun n => (incidence (H n) (Addr (n+1)) (ratio n)).1)
  fun_prop

@[fun_prop] theorem C.edgesC : C edges := by
  change C (fun n => (incidence (H n) (Addr (n+1)) (ratio n)).2)
  fun_prop

@[fun_prop] theorem C.QC : C Q := by unfold Q; fun_prop
@[fun_prop] theorem C.WC : C W := by unfold W; fun_prop
@[fun_prop] theorem C.unitSizeC : C unitSize := by unfold unitSize; fun_prop
@[fun_prop] theorem C.decodeC {n y : I → ℕ} (hn : C n) (hy : C y) :
    C fun i => decode (n i) (y i) := by unfold decode; fun_prop

@[fun_prop] theorem C.rowC {v : I → Link} {z : I → ℕ} (hv : C v) (hz : C z) :
    C fun i => row (v i) (z i) := by unfold row; fun_prop
@[fun_prop] theorem C.labelsC : C labels := by unfold labels; fun_prop
@[fun_prop] theorem C.markC : C mark := by unfold mark; fun_prop
@[fun_prop] theorem C.widthsC : C widths := by
  change C (fun n => ((edges n).product (Zset n)).image (fun z => row z.1.2 z.2))
  fun_prop

theorem marks_tr (x : RealN) : marks x ≼ₜ x :=
  R.toTR (C.markC.compR (R.oracle x))

@[simp] theorem labels_row (v : Link) (z : ℕ) : labels (row v z) = v := by
  unfold labels row; rw [D.read_num]
@[simp] theorem mark_row (v : Link) (z : ℕ) : mark (row v z) = z := by
  unfold mark row; rw [D.read_num]
@[simp] theorem row_split (r : ℕ) (h : ∃ v z, r = row v z) : row (labels r) (mark r) = r := by
  obtain ⟨v,z,rfl⟩ := h; simp

theorem G_eq (n) : G n = (H n).card^2+1 := rfl
theorem G_pos (n) : 0 < G n := Nat.succ_pos _

theorem b_zero (n) : b n 0 = (seed n).2+2 := by simp [b,Raw.small]
theorem b_succ (n k) : b n (k+1) = 8*b n k := by
  unfold b Raw.small; rw [pow_succ]; ring

theorem b_min (n k) : 2 ≤ b n k := by
  induction k with
  | zero => rw [b_zero]; omega
  | succ k ih => rw [b_succ]; omega

theorem b_mono (n) : Monotone (b n) := by
  apply monotone_nat_of_le_succ
  intro k; rw [b_succ]; omega

theorem B_zero (n) : B n 0 = 4*b n 0+4 := rfl
theorem B_succ (n k) : B n (k+1) = 4*b n (k+1)+4 + (colors n*B n k+2) +
    (B n k+2*B n k^(2^budget n)) := rfl

theorem B_mono (n) : Monotone (B n) := by
  apply monotone_nat_of_le_succ
  intro k; rw [B_succ]; omega

theorem B_lb (n k) : 4*b n k+4 ≤ B n k := by
  cases k with
  | zero => rw [B_zero]
  | succ k => rw [B_succ]; omega

theorem B_min (n k) : 12 ≤ B n k := by
  have := B_lb n k; have := b_min n k; omega

theorem b_lt_B (n k) : b n k+1 < B n k := by have := B_lb n k; omega

theorem B_colors (n k) : colors n * B n k < B n (k+1) := by
  rw [B_succ]; omega

theorem B_budget (n k) : 2*B n k^(2^budget n) ≤ B n (k+1) := by
  rw [B_succ]; omega

theorem b_next (n) : b (n+1) 0 = B n (G n)+2 := by rw [b_zero]; rfl

theorem B_later (h : n < m) (hk : k ≤ G n) (j) : B n k < b m j := by
  induction m, h using Nat.le_induction generalizing j with
  | base =>
    exact lt_of_lt_of_le (by rw [b_next]; have := B_mono n hk; omega)
      (b_mono _ (Nat.zero_le j))
  | succ m hm ih =>
    have t : B n k < b m 0 := ih 0
    have z := b_lt_B m 0
    have e := B_mono m (Nat.zero_le (G m))
    have r := b_mono (m+1) (Nat.zero_le j)
    rw [b_next] at r
    omega

theorem ratio_eq (n) : ratio n = B n (G n)+((H n).sup num + 1)*(b n (G n)+1) := rfl
theorem ratio_ge (n) : B n (G n) ≤ ratio n := by rw [ratio_eq]; omega
theorem ratio_pos (n) : 0 < ratio n := by
  have := B_min n (G n); have := ratio_ge n; omega

theorem cutoff_pos (n) : 0 < cutoff n :=
  (incidence_spec (H n) (Addr (n+1)) (ratio_pos n)).1
theorem rich (n) : Rich (H n) (Addr (n+1)) (Q n) (cutoff n) (edges n) :=
  (incidence_spec (H n) (Addr (n+1)) (ratio_pos n)).2

theorem card_Q (n) : (Q n).card = ratio n * cutoff n := Finset.card_range _
theorem card_Zset (n) : (Zset n).card = Zsize n := Finset.card_range _
theorem unitSize_pos (n) : 0 < unitSize n := Nat.mul_pos (Nat.succ_pos _) (cutoff_pos _)
theorem card_Addr (n) : (Addr n).card = 2^n := by simp [Addr,card_vec_const]
theorem H_succ (n) : H (n+1) = nextS (H n) (widths n) := rfl
theorem H_vec (n) : H n = vec widths n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [H_succ,ih,vec_succ]

variable {h w v : Word} {g : Link} {r z : ℕ}

theorem H_len (a : h ∈ H n) : h.length = n := vec_len (H_vec n ▸ a : h ∈ vec widths n)
theorem H_take (a : h ∈ H n) (e : m ≤ n) : h.take m ∈ H m := by
  rw [H_vec] at a ⊢; exact vec_take a e

theorem W_len (a : w ∈ W n) : w.length = n := vec_len (s:=Q) a
theorem W_take (a : w ∈ W n) (e : m ≤ n) : w.take m ∈ W m := vec_take (s:=Q) a e
theorem addr_len (a : v ∈ Addr n) : v.length = n := vec_len (s:=fun _ => Finset.range 2) a
theorem addr_take (a : v ∈ Addr n) (e : m ≤ n) : v.take m ∈ Addr m :=
  vec_take (s:=fun _ => Finset.range 2) a e

theorem addr_pref {x : RealN} (h : Binary x) (n) : pref x n ∈ Addr n :=
  pref_vec.mpr fun i _ => Finset.mem_range.mpr (h i)

theorem addr_ne (n) : (Addr n).Nonempty :=
  ⟨pref Zero n,addr_pref (x:=Zero) (fun _ => by exact Nat.zero_lt_succ _) n⟩

@[simp] theorem H_extend : h ++ [r] ∈ H (n+1) ↔ h ∈ H n ∧ r ∈ widths n :=
  mem_nextS_snoc
@[simp] theorem W_extend : w ++ [r] ∈ W (n+1) ↔ w ∈ W n ∧ r ∈ Q n :=
  mem_nextS_snoc
@[simp] theorem Addr_extend : v ++ [r] ∈ Addr (n+1) ↔ v ∈ Addr n ∧ r < 2 := by
  unfold Addr
  rw [vec_succ, mem_nextS_snoc, Finset.mem_range]

theorem edge_tuple (a : (h,g) ∈ edges n) : Tuple (Addr (n+1)) (Q n) g := ((rich n).1 _ a).2

theorem row_mem (a : (h,g) ∈ edges n) (b : z ∈ Zset n) : row g z ∈ widths n :=
  Finset.mem_image.mpr ⟨((h,g),z),Finset.mem_product.mpr ⟨a,b⟩,rfl⟩

theorem width_spec (a : r ∈ widths n) :
    Tuple (Addr (n+1)) (Q n) (labels r) ∧ mark r ∈ Zset n := by
  obtain ⟨⟨⟨u,g⟩,z⟩,h,rfl⟩ := Finset.mem_image.mp a
  change Tuple _ _ (labels (row g z)) ∧ mark (row g z) ∈ _
  rw [labels_row,mark_row]
  exact ⟨edge_tuple (Finset.mem_product.mp h).1, (Finset.mem_product.mp h).2⟩

theorem H_row (a : h ∈ H n) (i : ℕ) (hi : i < n) : pad h i ∈ widths i :=
  vec_pad (s:=widths) (by rwa [← H_vec]) i hi

def fiber (n : ℕ) (h : Word) := (Q n).filter fun y => decode n y = h

theorem fiber_large (a : h ∈ H n) : unitSize n ≤ (fiber n h).card := by
  let f := fun y : ℕ => unitSize n * num h + y
  have e : (Finset.range (unitSize n)).image f ⊆ fiber n h := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have t := Finset.mem_range.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩
    · have l : num h ≤ (H n).sup num := Finset.le_sup (f:=num) a
      calc
        f j < unitSize n * (num h + 1) := by dsimp [f]; rw [Nat.mul_succ]; omega
        _ ≤ unitSize n * ((H n).sup num + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = ((H n).sup num + 1)*(b n (G n)+1) * cutoff n := by unfold unitSize; ring
        _ ≤ ratio n * cutoff n := Nat.mul_le_mul_right _ (by rw [ratio_eq]; omega)
    · simp only [decode, f, Nat.mul_add_div (unitSize_pos n), Nat.div_eq_of_lt t,
        Nat.add_zero,D.read_num]
  have c := Finset.card_le_card e
  rwa [Finset.card_image_of_injective _
    (show Function.Injective f from fun _ _ ht => Nat.add_left_cancel ht),Finset.card_range] at c

def lab (g : Link) (u : Word) : ℕ := pick ((g.filter (fun z => z.1 = u)).image Prod.snd)
@[fun_prop] theorem C.labC {g : I → Link} {u : I → Word} (hg : C g) (hu : C u) :
    C fun i => lab (g i) (u i) := by unfold lab; fun_prop

variable {A : Finset Word} {T : Finset ℕ} {u : Word} {y : ℕ}

theorem Tuple.hit (t : Tuple A T g) (a : u ∈ A) : (u,lab g u) ∈ g := by
  have ne : ((g.filter (fun z => z.1 = u)).image Prod.snd).Nonempty := by
    rw [← t.1] at a
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp a
    exact ⟨_, Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hp,rfl⟩)⟩
  have h : lab g u ∈ _ := pick_mem ne
  obtain ⟨⟨w,v⟩,h',e⟩ := Finset.mem_image.mp h
  obtain ⟨hh,h₁⟩ := Finset.mem_filter.mp h'
  dsimp at h₁ e
  rwa [← e, ← h₁] -- rewrite the graph entry

theorem Tuple.injective (t : Tuple A T g) (a : u ∈ A) (b : v ∈ A) (e : lab g u = lab g v) :
    u = v := by
  have i : Set.InjOn Prod.snd (↑g : Set (Word × ℕ)) :=
    Finset.card_image_iff.mp (t.2.2.2.trans t.2.2.1.symm)
  exact congrArg Prod.fst (i (t.hit a) (t.hit b) e)

theorem Tuple.val (t : Tuple A T g) (a : u ∈ A) : lab g u ∈ vals g :=
  Finset.mem_image_of_mem Prod.snd (t.hit a)

theorem Tuple.mem (t : Tuple A T g) (a : u ∈ A) : lab g u ∈ T := t.2.1 (t.val a)

/-- A request for each address with at least the cutoff many labels
has a simultaneous solution using a single edge of the designated tag. -/
theorem realize_row (a : h ∈ H n) (s : Word → Finset ℕ)
    (hQ : ∀ u ∈ Addr (n+1), s u ⊆ Q n)
    (hc : ∀ u ∈ Addr (n+1), cutoff n ≤ (s u).card) :
    ∃ g, (h,g) ∈ edges n ∧ ∀ u ∈ Addr (n+1), lab g u ∈ s u := by
  let d := ((Addr (n+1)).product (Q n)).filter (fun z => z.2 ∈ s z.1)
  have hd : Dense (Addr (n+1)) (Q n) (cutoff n) d := by
    intro i hi
    apply (hc _ hi).trans
    apply Finset.card_le_card
    intro y hy
    exact Finset.mem_filter.mpr ⟨hQ i hi hy,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hQ i hi hy⟩,hy⟩⟩
  obtain ⟨⟨h',g⟩,he,eq,r⟩ := (rich n).2.2.2 _ a d
    (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hd
  dsimp only at eq r
  subst h'
  exact ⟨g,he,fun u hu => (Finset.mem_filter.mp (r ((edge_tuple he).hit hu))).2⟩
end Yates
