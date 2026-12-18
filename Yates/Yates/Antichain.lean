import Yates.Degrees

/-!
# Cupping by a whole antichain

Two distinct paths in the tree recover the history together. This
gives infinitely many pairwise incomparable witnesses below each
strict upper bound, with any two of them joining to that bound.
-/

set_option autoImplicit false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset

variable {x y z v d e : RealN} {n m : ℕ}

def jointHistory (n a b : ℕ) : Word :=
  (pick ((edges n).filter fun t => a ∈ vals t.2 ∧ b ∈ vals t.2)).1

theorem jointHistory_eq (hx : Legal x) (py : Path x y) (pz : Path x z) (u : y n ≠ z n) :
    jointHistory n (y n) (z n) = pref x n := by
  let E := (edges n).filter fun t => y n ∈ vals t.2 ∧ z n ∈ vals t.2
  have h : (pref x n,labels (x n)) ∈ E :=
    Finset.mem_filter.mpr ⟨hx.2 _,py.lab_mem hx n,pz.lab_mem hx n⟩
  obtain ⟨l,a,b⟩ := Finset.mem_filter.mp (pick_mem (s:=E) ⟨_,h⟩)
  have r : pick E = (pref x n,labels (x n)) := by
    by_contra! t
    have k := (rich n).2.1 _ l _ (hx.2 _) t
    exact u (Finset.card_le_one.mp k _
      (Finset.mem_inter.mpr ⟨a,py.lab_mem hx n⟩) _
      (Finset.mem_inter.mpr ⟨b,pz.lab_mem hx n⟩))
  exact congrArg Prod.fst r

theorem two_paths_tr (hx : Legal x) (py : Path x y) (pz : Path x z) (ne : y ≠ z)
    (a : y ≼ₜ v) (b : z ≼ₜ v) : x ≼ₜ v := by
  obtain ⟨k,g⟩ := ne_pref ne
  have f : C fun i : ℕ => i+k+1 := by fun_prop
  have r : C fun t : ℕ × ℕ × ℕ => pad (jointHistory (t.1+k+1) t.2.1 t.2.2) t.1 := by
    unfold jointHistory
    fun_prop
  have A := ((R.oracle _).trans a).comp f.rel
  have B := ((R.oracle _).trans b).comp f.rel
  refine R.toTR ((r.compR ((C.id (X:=ℕ)).rel.pair (A.pair B))).of_eq ?_)
  intro i
  have q : y (i+k+1) ≠ z (i+k+1) :=
    fun h => g (pref_mono (py.last_eq pz hx h) (by omega))
  rw [jointHistory_eq hx py pz q,pad_pref (by omega)]

theorem two_paths_degree (hx : Legal x) (py : Path x y) (pz : Path x z) (ne : y ≠ z) :
    degree x ≤ degree y ⊔ degree z := by
  obtain ⟨v,h⟩ := degree_surjective (degree y ⊔ degree z)
  rw [← h]
  exact degree_le.mpr (two_paths_tr hx py pz ne
    (degree_le.mp (by rw [h]; exact le_sup_left))
    (degree_le.mp (by rw [h]; exact le_sup_right)))

def tag (i : ℕ) (d : RealN) (j : ℕ) :=
  mux (j < i) 0 (mux (j = i) 1 (d (j-(i+1))))

theorem tag_binary (hd : Binary d) (i : ℕ) : Binary (tag i d) := by
  intro j
  unfold tag mux
  split
  · decide
  · split
    · decide
    · exact hd _

theorem tag_ne (d : RealN) (b : n < m) : tag n d ≠ tag m d := by
  intro h
  have := congrFun h n
  simp [tag,mux,b] at this

theorem tag_degree (i : ℕ) (d : RealN) : degree (tag i d) = degree d := by
  apply le_antisymm
  · have c : C fun p : ℕ × ℕ => mux (p.1 < i) 0 (mux (p.1 = i) 1 p.2) := by fun_prop
    have r : C fun j : ℕ => j-(i+1) := by fun_prop
    exact degree_le.mpr (c.compR ((C.id (X:=ℕ)).rel.pair ((R.oracle d).comp r.rel))).toTR
  · have c : C fun j : ℕ => j+(i+1) := by fun_prop
    refine degree_le.mpr (R.toTR (((R.oracle (tag i d)).comp c.rel).of_eq ?_))
    intro j
    have a : i < j+(i+1) := by omega
    simp [tag,mux,a.ne',a.not_ge,show ¬j+(i+1) < i from by omega]

theorem Target.path_join (h : Target x) (hd : Binary d) (he : Binary e)
    (ne : d ≠ e) (l : degree x < degree d) (q : degree d = degree e) :
    degree (follow x d) ⊔ degree (follow x e) = degree d := by
  have a := h.cupAt hd l
  have b := h.cupAt he (l.trans_eq q)
  have n : follow x d ≠ follow x e := by
    intro p
    apply ne
    rw [← route_follow h.legal.1 hd,← route_follow h.legal.1 he,p]
  have c := two_paths_degree h.legal (follow_path _ hd) (follow_path _ he) n
  refine le_antisymm (sup_le a.1.le (b.1.le.trans q.ge)) ?_
  exact a.2.ge.trans (sup_le c le_sup_left)

def FullAntichain (a b : Degree) : Prop :=
  ∃ f : ℕ → Degree, f 0 = a ∧ (∀ i, f i < b) ∧
    ∀ i j, i ≠ j → ¬ f i ≤ f j ∧ f i ⊔ f j = b

theorem Target.antichain (h : Target x) {b : Degree} (l : degree x < b) :
    FullAntichain (degree x) b := by
  obtain ⟨A,rfl⟩ := setDegree_surjective b
  let d := chi A
  let f : ℕ → Degree
    | 0 => degree x
    | i+1 => degree (follow x (tag i d))
  have val (i) : degree (tag i d) = setDegree A := tag_degree _ _
  have low (i) : f i < setDegree A := by
    cases i with
    | zero => exact l
    | succ i => exact (h.cupAt (tag_binary (chi_binary A) i)
        (l.trans_eq (val i).symm)).1.trans_eq (val i)
  have join (i j) (e : i ≠ j) : f i ⊔ f j = setDegree A := by
    have step (i) : f 0 ⊔ f (i+1) = setDegree A :=
      (h.cupAt (tag_binary (chi_binary A) i) (l.trans_eq (val i).symm)).2.trans (val i)
    match i,j with
    | 0,0 => contradiction
    | 0,j+1 => exact step j
    | i+1,0 => rw [sup_comm]; exact step i
    | i+1,j+1 =>
      have ne : tag i d ≠ tag j d := by
        rcases lt_or_gt_of_ne (show i ≠ j by omega) with a|a
        · exact tag_ne d a
        · exact (tag_ne d a).symm
      exact (h.path_join (tag_binary (chi_binary A) i) (tag_binary (chi_binary A) j) ne
        (l.trans_eq (val i).symm) ((val i).trans (val j).symm)).trans (val i)
  refine ⟨f,rfl,low,fun i j e => ⟨?_,join i j e⟩⟩
  intro k
  exact (low j).ne ((sup_eq_right.mpr k).symm.trans (join i j e))

theorem antichain :
    ∃ a : Degree, IsAtom a ∧ HyperimmuneFree a ∧ ∀ b > a, FullAntichain a b := by
  obtain ⟨x,h⟩ := exists_target
  exact ⟨degree x,degree_atom.mpr h.minimal,h.hyperimmuneFree,fun _ => h.antichain⟩

end Yates
