import Yates.Color

/-!
# Excluding predictions

Forbidding correct predictions of the auxiliary integer. At a
fixed level we only need the finitely many programs of index at most
that level. We never need the listing to be uniform.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset Pull.dPull Bl.dBl
open Club

variable {a : Club} {n r s t i j k m : ℕ} {X Y Z : Bl} {h u v w : Word}
    {S T U : WS} {I : Type} [D I]

abbrev Listing := ℕ → Prog

def Avoid (P : Listing) (a : Club) (r : ℕ) (x : Word) :=
  ∀ i < r+1, ans (P i) r (pref Zero x.length) ≠ mark (pad x r)+1 ∧
    All (V x) (fun v => IfP (a.Ordinary (x.take r) (v.take r))
      (ans (P i) r v ≠ mark (pad x r)+1))

def Blocked (P : Listing) (a : Club) (r : ℕ) (x : RealN) :=
  ∀ t > r, Avoid P a r (pref x t)

variable {P : Listing} {x y : RealN}

@[fun_prop] theorem avoidC (P : Listing) (a : Club) (r : ℕ) : C (Avoid P a r) := by
  have z : C (pref Zero) := C.pref_of_c (C.const 0)
  unfold Avoid
  apply C.all_fixed
  intro i hi; fun_prop

theorem EC.blocked (P : Listing) (a : Club) (r : ℕ) : EC {x | Blocked P a r x} := by
  refine ⟨fun w => IfP (r < w.length) (Avoid P a r w),by fun_prop,?_⟩
  simp [IfP,Blocked]

theorem v_extend {x : RealN} {k t : ℕ} (le : k ≤ t) (hv : v ∈ V (pref x k)) :
    ∃ w ∈ V (pref x t), w.take k = v := by
  induction t, le using Nat.le_induction with
  | base => exact ⟨v,hv,List.take_of_length_le ((V_len hv).trans (len_pref _ _)).le⟩
  | succ n hn ih =>
    obtain ⟨w,hw,rfl⟩ := ih
    obtain ⟨z,hz⟩ := V_extend_one hw (x n)
    rw [pref_succ]
    refine ⟨_,hz,?_⟩
    have a := (V_len hw).trans (len_pref _ _)
    rw [List.take_append_of_le_length (by omega)]

theorem Avoid.down (av : Avoid P a r (pref x t)) (e : r < k) (l : k ≤ t) :
    Avoid P a r (pref x k) := by
  intro i hi
  obtain ⟨z,h⟩ := av i hi
  simp only [len_pref,pad_pref e,pad_pref (e.trans_le l),take_pref x e.le,
    take_pref x (e.trans_le l).le] at z h ⊢
  constructor
  · intro f
    have m : ans (P i) r ((pref Zero t).take k) ≠ 0 := by rw [take_pref Zero l,f]; simp
    exact z ((ans_mono m).trans (by rwa [take_pref Zero l]))
  · intro v hv o f
    obtain ⟨w,hw,g⟩ := v_extend l hv
    subst v
    rw [List.take_take,min_eq_left e.le] at o
    exact h w hw o ((ans_mono (by rw [f]; simp)).trans f)

theorem no_predict (b : Blocked P a r x) (e : i ≤ r)
    (h : Computes (P i) Zero (marks x)) : False := by
  obtain ⟨m,t⟩ := h r
  let k := max (r+1) m
  have p : r < k := le_max_left (r+1) m
  have v : ans (P i) r ((pref Zero k).take m) ≠ 0 := by
    rw [take_pref Zero (le_max_right _ _),t]; simp
  have q := (b k p i (Nat.lt_succ_of_le e)).1
  rw [len_pref,pad_pref p] at q
  exact q ((ans_mono v).trans (by rw [take_pref Zero (le_max_right _ _)]; exact t))

theorem must_special (b : Blocked P a r x) (e : i ≤ r) (hy : Path x y)
    (h : Computes (P i) y (marks x)) :
    ∃ j, a.Special j (pref x r) (pref y r) := by
  rcases a.ordinary_or (pref x r) (pref y r) with o|s
  · obtain ⟨m,t⟩ := h r
    let k := max (r+1) m
    have p : r < k := le_max_left (r+1) m
    have v : ans (P i) r ((pref y k).take m) ≠ 0 := by
      rw [take_pref y (le_max_right _ _),t]; simp
    have q := (b k p i (Nat.lt_succ_of_le e)).2 _ (hy k)
    unfold IfP at q
    rw [pad_pref p,take_pref x p.le,take_pref y p.le] at q
    exact (q o ((ans_mono v).trans (by rw [take_pref y (le_max_right _ _)]; exact t))).elim
  · exact s
namespace Prediction

def cap (r z : ℕ) := if z ≤ Zsize r then z else 0

def vector (P : Listing) (r : ℕ) (w : Word) :=
  pref (fun i => cap r (ans (P i) r w)) (r+1)

def possible (r : ℕ) := vec (fun _ => Finset.range (Zsize r+1)) (r+1)

theorem card_possible (r : ℕ) : (possible r).card = colors r := by
  simp [possible,card_vec_const,colors]

theorem vector_mem (P : Listing) (r : ℕ) (w : Word) : vector P r w ∈ possible r := by
  apply pref_vec.mpr
  intro i hi
  apply Finset.mem_range.mpr
  unfold cap; split <;> omega

theorem cap_ok (hz : j ∈ Zset r) (hi : i < r+1) (e : ans (P i) r v = j+1) :
    pad (vector P r v) i = j+1 := by
  have a : j < Zsize r := Finset.mem_range.mp hz
  rw [vector,pad_pref hi,e,cap,if_pos (show j+1 ≤ Zsize r from a)]

theorem dodge (r : ℕ) (S : WS) (h : S.card ≤ 2^r+1) :
    ∃ j ∈ Zset r, ∀ w ∈ S, ∀ i < r+1, pad w i ≠ j+1 := by
  let A := ((Finset.range (r+1)).product S).image (fun q => pad q.2 q.1 - 1)
  have c : A.card < (Zset r).card := by
    apply lt_of_le_of_lt Finset.card_image_le
    rw [show ((Finset.range (r+1)).product S).card = _ from Finset.card_product _ _,
      Finset.card_range,card_Zset]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ h)
  obtain ⟨j,hj,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card c
  refine ⟨j,hj,?_⟩
  intro w hw i hi e
  exact ne (Finset.mem_image.mpr ⟨(i,w),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,hw⟩,
    by simp [e]⟩)

theorem reservoir (st : State a r t X) (g : X.grade = k+1) (P : Listing)
    (hw : w ∈ W r) :
    ∃ z ∈ possible r, Thick X.L w (B r k) ((Cone t w).filter (fun v => vector P r v = z)) := by
  refine (st.norm _ hw).some (possible r) (fun z =>
    (Cone t w).filter (fun v => vector P r v = z)) ?_ ?_
  · intro v hv
    exact ⟨_,vector_mem P r v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  · rw [g,card_possible]; exact B_colors _ _

theorem choose_cell (st : State a r t X) (g : X.grade = k+1) (P : Listing) :
    ∃ f : Word → Word, ∀ w ∈ W r,
      Thick X.L w (B r k) ((Cone t w).filter (fun v => vector P r v = f w)) := by
  choose! f _ p using fun w hw => reservoir st g P (w:=w) hw
  exact ⟨f,p⟩
def trim (P : Listing) (a : Club) (r : ℕ) (h : Word) (f : Word → Word) (U : WS) :=
  U.filter (fun v => a.Ordinary h (v.take r) → vector P r v = f (v.take r))

theorem trim_request (hh : h ∈ H r) {P : Listing}
    {k : ℕ} (gr : X.grade = k+1) (f : Word → Word)
    {D : Word → WS} (e : ∀ w, D w = (Cone t w).filter (fun v => vector P r v = f w))
    {E : WS}
    (q : Request a t (b r k) (X.change k (narrow r t X.L D 2) E) h U) :
    Request a t (b r X.grade) X h (trim P a r h f U) := by
  intro w hw
  have z := V_sub hh hw
  constructor
  · intro o
    have b := ((mem_narrow.mp ((q _ hw).1 o)).2).pos (by omega)
    apply X.L.mono _ b
    intro v hv
    have k := (Finset.mem_inter.mp hv)
    refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp k.2).1,?_⟩
    have c := k.1
    rw [e] at c
    rw [cone_root (Finset.mem_filter.mp c).1 z]
    exact fun _ => (Finset.mem_filter.mp c).2
  · intro i hi s
    have p : Co t (X.ref i) w (b r k) U := (q _ hw).2 i hi s
    apply Co.mono (k:=b r k) _ (b_mono r (by omega)) (Finset.Subset.refl _)
    apply p.push
    intro v hv
    obtain ⟨v₀,v₁⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_filter.mpr ⟨v₀,?_⟩
    rw [cone_root v₁ z]
    exact fun o => (s.not_ord o).elim

theorem avoid_of {P : Listing} (f : Word → Word) (hv : v ∈ H t)
    (e : v.take r = h) (hz : j ∈ Zset r) (z : mark (pad v r) = j)
    (d : ∀ s ∈ insert (vector P r (pref Zero t)) ((V h).image f),
      ∀ i < r+1, pad s i ≠ j+1)
    (c : V v ⊆ trim P a r h f U) (le : r < t) : Avoid P a r v := by
  intro i hi
  rw [z,H_len hv,e]
  constructor
  · intro p
    exact d _ (Finset.mem_insert_self _ _) i hi (cap_ok hz hi p)
  · intro w hw o p
    have vs := V_take hw (m:=r) (by rw [H_len hv]; exact le.le)
    rw [e] at vs
    have vc := (Finset.mem_filter.mp (c hw)).2 o
    have v₁ : f (w.take r) ∈ insert (vector P r (pref Zero t)) ((V h).image f) :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem f vs)
    rw [← vc] at v₁
    exact d _ v₁ i hi (cap_ok hz hi p)

end Prediction

/-- On an interval whose first marker is free, all the finite prohibitions
can be imposed simultaneously, losing just one grade. -/
theorem avoid_block (st : State a r t X) (m : Marked a r t X) (g : X.grade = k+1)
    (P : Listing) :
    ∃ Y, State a r t Y ∧ Bl.Below a Y X ∧ ∀ x ∈ Y.E, Avoid P a r x := by
  obtain ⟨f,hf⟩ := Prediction.choose_cell st g P
  let D (w : Word) := (Cone t w).filter (fun v => Prediction.vector P r v = f w)
  let L := narrow r t X.L D 2
  let E := X.E.filter (Avoid P a r)
  have d : ∀ w ∈ W r, D w ⊆ Cone t w := fun _ _ => Finset.filter_subset _ _
  have l : L ≤ X.L := narrow_le (by decide)
  have e : E ⊆ X.E := Finset.filter_subset _ _
  have n : Norm r t L (B r k) :=
    narrow_norm d (by decide) (by simpa [D] using hf)
  have b : k ≤ X.grade := by omega
  refine ⟨X.change k L E,?_,Bl.change_below b l e,fun v hv => (Finset.mem_filter.mp hv).2⟩
  apply st.change b l e (narrow_local (by decide)) n
  intro h hh U q
  have c := Prediction.trim_request hh (P:=P) g f (D:=D) (fun _ => rfl) q
  have p : (insert (Prediction.vector P r (pref Zero t)) ((V h).image f)).card ≤ 2^r + 1 := by
    apply (Finset.card_insert_le _ _).trans
    rw [← H_len hh]
    -- only the numerical bound depends on the length
    exact Nat.add_le_add_right (Finset.card_image_le.trans (V_card_le h)) 1
  obtain ⟨z,hz,u⟩ := Prediction.dodge r _ p
  obtain ⟨v,hv,t',a,z'⟩ := m _ hz _ hh _ c
  have av := Prediction.avoid_of f (st.sub hv) t' hz z' u a st.lt
  exact ⟨v,Finset.mem_filter.mpr ⟨hv,av⟩,t',a.trans (Finset.filter_subset _ _)⟩

end Yates
