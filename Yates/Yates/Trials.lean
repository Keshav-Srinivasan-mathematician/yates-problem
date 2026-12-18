import Yates.Marker

/-!
# Putting disjoint trials together

Disjoint trials. The simultaneous covering property tracks a
different modification for each set in a small cover. It is preserved
by composition and each factor may have a single exceptional index.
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

namespace Trials

def Joint (r t K : ℕ) (f : ℕ → Bl) :=
  ∀ A : Finset WS, A.card ≤ K → ∀ ι : WS → ℕ, Set.InjOn ι ↑A →
    ∀ (u : WS → WS), ∀ w ∈ W r, (∀ v ∈ Cone t w, ∃ x ∈ A, v ∈ u x) →
      ∃ x ∈ A, w ∈ (f (ι x)).L (u x)

variable {f g : ℕ → Bl} {K N : ℕ} {P : Set RealN}

theorem Joint.comp (a : Club) (p : Joint r s K f) (q : Joint s t K g) :
    Joint r t K (fun i => Bl.comp a s (f i) (g i)) := by
  intro A b ι h u w hw e
  have m (v) (hv : v ∈ Cone s w) : ∃ x ∈ A, v ∈ (g (ι x)).L (u x) :=
    q A b ι h u v (cone_mem.mp hv).1 (fun _ hz => e _ (cone_prefix_of hv hz))
  obtain ⟨x,hx,t⟩ := p A b ι h (fun x => (g (ι x)).L (u x)) w hw m
  exact ⟨x,hx,by simpa using t⟩

theorem joint_const (p : Norm r t X.L j) (e : K < j) : Joint r t K (fun _ => X) := by
  intro A b ι _ u w hw a
  by_contra! h
  exact p w hw _ (b.trans_lt e) (Cover.by_sets A u h a)

theorem joint_switch (p : Norm r t X.L j) (e : K < j)
    (i : ℕ) (eq : Y.L = guardPull r t X.L K) :
    Joint r t K (fun n => if n = i then Y else X) := by
  intro A b ι h u w hw a
  by_contra! c
  by_cases t : ∃ x ∈ A, ι x = i
  · obtain ⟨x,hx,rfl⟩ := t
    have d : Co t X.L w K (u x) := by
      refine Cover.mono (Cover.by_sets (A.erase x) u ?_ ?_)
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans b) (Finset.Subset.refl _)
      · intro y hy
        obtain ⟨ne,ht⟩ := Finset.mem_erase.mp hy
        have r : ι y ≠ ι x := fun v => ne (h ht hx v)
        simpa [r] using c y ht
      · intro v hv
        obtain ⟨g,k⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨y,hy,he⟩ := a _ g
        exact ⟨y,Finset.mem_erase.mpr ⟨fun r => k (r ▸ he),hy⟩,he⟩
    have z := c x hx
    simp only [if_pos rfl,if_true,eq] at z
    exact z (mem_guard.mpr ⟨hw,d⟩)
  · push_neg at t
    exact p _ hw _ (b.trans_lt e) (Cover.by_sets A u
      (fun y hy => by simpa [t y hy] using c y hy) a)

theorem distinct {α : Type} (A : Finset α) (f : α → Finset ℕ)
    (h : ∀ x ∈ A, A.card ≤ (f x).card) :
    ∃ ι : α → ℕ, Set.InjOn ι ↑A ∧ ∀ x ∈ A, ι x ∈ f x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨ι,e,t⟩ := ih (fun y hy => (Finset.card_le_card (Finset.subset_insert x _)).trans
      (h _ (Finset.mem_insert_of_mem hy)))
    have d := h x (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hx] at d
    obtain ⟨j,hj,u⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (Finset.card_image_le (f:=ι)) (show A.card < (f x).card from d))
    refine ⟨fun y => if y = x then j else ι y,?_,?_⟩
    · intro v hv w hw he
      simp only [Finset.mem_coe,Finset.mem_insert] at hv hw
      rcases hv with rfl|hv <;> rcases hw with rfl|hw
      · rfl
      · have b : w ≠ v := by rintro rfl; contradiction
        simp only [if_pos rfl,if_true,if_neg b] at he
        exact (u (he.symm ▸ Finset.mem_image_of_mem ι hw)).elim
      · have b : v ≠ w := by rintro rfl; contradiction
        simp only [if_pos rfl,if_true,if_neg b] at he
        exact (u (he ▸ Finset.mem_image_of_mem ι hv)).elim
      · apply e hv hw
        simpa only [if_neg (show v ≠ x by rintro rfl; contradiction),
          if_neg (show w ≠ x by rintro rfl; contradiction)] using he
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · simpa using hj
      · simpa [show v ≠ x by rintro rfl; contradiction] using t v hv

def failed (f : ℕ → Bl) (N : ℕ) (w : Word) (U : WS) : Finset ℕ :=
  (Finset.range N).filter (fun i => w ∉ (f i).L U)

def common (r t N K : ℕ) (f : ℕ → Bl) :=
  build r t (fun w U => (failed f N w U).card < K)

theorem fail_anti (h : U ⊆ S) : failed f N w S ⊆ failed f N w U := by
  intro i z
  obtain ⟨e,c⟩ := Finset.mem_filter.mp z
  exact Finset.mem_filter.mpr ⟨e,fun t => c ((f i).L.mono h t)⟩

theorem mem_common (p : ∀ i, Local r t (f i).L) :
    w ∈ common r t N K f U ↔ w ∈ W r ∧ (failed f N w U).card < K := by
  unfold common
  rw [mem_build (p:=fun w U => (failed f N w U).card < K)
    (fun _ _ _ _ e b => lt_of_le_of_lt (Finset.card_le_card (fail_anti e)) b)]
  have c : failed f N w (U ∩ Cone t w) = failed f N w U := by
    apply Finset.Subset.antisymm _ (fail_anti Finset.inter_subset_left)
    intro i h
    obtain ⟨e,q⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨e, fun u => q ((p _).cut u)⟩
  rw [c]

theorem common_local (p : ∀ i, Local r t (f i).L) (b : K ≤ N) :
    Local r t (common r t N K f) := by
  refine local_build
    (fun _ _ _ _ e c => lt_of_le_of_lt (Finset.card_le_card (fail_anti e)) c) ?_
  intro w _
  have h : failed f N w ∅ = Finset.range N :=
    Finset.filter_true_of_mem (fun i _ => by simp [(p i).empty])
  rw [h,Finset.card_range]; omega

theorem common_le (p : ∀ i, Local r t (f i).L) (b : K ≤ N)
    (q : ∀ i, (f i).L ≤ X.L) : common r t N K f ≤ X.L := by
  intro U w h
  have c := ((mem_common p).mp h).2
  obtain ⟨j,hj,e⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_eq (c.trans_le b) (Finset.card_range N).symm)
  have u : w ∈ (f j).L U := by
    by_contra n
    exact e (Finset.mem_filter.mpr ⟨by assumption,n⟩)
  exact Pull.le_iff.mp (q j) _ u

theorem common_norm (p : ∀ i, Local r t (f i).L) (d : Joint r t K f) :
    Norm r t (common r t N K f) (K+1) := by
  intro w hw m hm c
  obtain ⟨A,b,z,g⟩ := c
  have u : A.card ≤ K := by omega
  have l (T) (h : T ∈ A) : A.card ≤ (failed f N w T).card := by
    apply u.trans; exact le_of_not_gt (fun k => z _ h ((mem_common p).mpr ⟨hw,k⟩))
  obtain ⟨ι,hι,e⟩ := distinct A _ l
  obtain ⟨V,hV,t⟩ := d A u ι hι id w hw (fun _ h => Finset.mem_biUnion.mp (g h))
  exact (Finset.mem_filter.mp (e V hV)).2 t

theorem shared_index (p : ∀ i, Local r t (f i).L) (hk : K > 0) (n : 2^r*K ≤ N)
    {S : WS} (s : S.card ≤ 2^r) (h : ∀ w ∈ S, w ∈ common r t N K f U) :
    ∃ i < N, ∀ w ∈ S, w ∈ (f i).L U := by
  let A := S.biUnion (fun w => failed f N w U)
  have b : A.card ≤ S.card * (K-1) :=
    Finset.card_biUnion_le_card_mul _ _ _ fun w hw => by
      have := ((mem_common p).mp (h w hw)).2; omega
  have c : A.card < (Finset.range N).card := by
    rw [Finset.card_range]
    exact lt_of_lt_of_le (lt_of_le_of_lt (b.trans (Nat.mul_le_mul_right _ s))
      (Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by decide) _))) n
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_notMem_of_card_lt_card c
  refine ⟨i,Finset.mem_range.mp hi,fun w hw => ?_⟩
  by_contra t
  exact e (Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_filter.mpr ⟨hi,t⟩⟩)

/-- In each bundle the ith alternative serves the same root types as
the other alternatives. The ordinary pulls satisfy joint covering. -/
structure Bundle (a : Club) (r s t k K : ℕ) (X : Bl) (f : ℕ → Bl) : Prop where
  small : ∀ i, Bl.Below a (f i) X
  loc : ∀ i, Local s t (f i).L
  serve : ∀ i, Serves a r s t k (f i)
  joint : Joint s t K f

theorem plain (x : State a s t X) (lr : r ≤ s) (rdy : a.Ready r)
    (le : k ≤ b s X.grade) (lt : K < B s X.grade) :
    Bundle a r s t k K X (fun _ => X) :=
  ⟨fun _ => Bl.Below.refl _ _,fun _ => x.loc,fun _ => x.serves lr rdy le,joint_const x.norm lt⟩

theorem Bundle.comp {m : ℕ}
    (p : Bundle a r m s k K X f) (q : Bundle a r s t k K Y g)
    (x : State a m s X) (l : r ≤ m) (rd : a.Ready r) :
    Bundle a r m t k K (Bl.comp a s X Y) (fun i => Bl.comp a s (f i) (g i)) :=
  ⟨fun i => (p.small i).comp (q.small i) s, fun i => (p.loc i).comp (q.loc i),
    fun i => (p.serve i).comp (q.serve i) x.lt.le (p.loc i)
      ((p.small i).ext.trans x.sub) rd l,p.joint.comp a q.joint⟩

def UnionE (N : ℕ) (f : ℕ → Bl) : WS := (Finset.range N).biUnion fun i => (f i).E

theorem Bundle.combine (d : Bundle a r r t (b r X.grade) K X f) (x : State a r t X)
    (hk : K+1 = B r X.grade) (n : 2^r*K ≤ N) :
    ∃ Y, State a r t Y ∧ Bl.Below a Y X ∧ Y.E = UnionE N f := by
  have b : K ≤ N := (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)).trans n
  have p : 0 < K := by have := B_min r X.grade; omega
  let L := common r t N K f
  have q : L ≤ X.L := common_le d.loc b fun i => (d.small i).ord
  have e : UnionE N f ⊆ X.E := by
    intro v hv
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
    exact (d.small i).ext hi
  refine ⟨X.change X.grade L (UnionE N f),?_,Bl.change_below le_rfl q e,rfl⟩
  apply x.change le_rfl q e (common_local d.loc b)
  · rw [← hk]; exact common_norm d.loc d.joint
  intro h hh U req
  let S := (V h).filter (a.Ordinary h)
  have hs : S.card ≤ 2^r := by
    apply (Finset.card_filter_le _ _).trans; simpa [H_len hh] using V_card_le h
  obtain ⟨i,hi,t'⟩ := shared_index (U:=U) d.loc p n hs (fun w hw =>
    (req _ (Finset.mem_filter.mp hw).1).1 (Finset.mem_filter.mp hw).2)
  have r : Request a t (Yates.b r X.grade) (f i) h U := by
    intro w hw
    refine ⟨fun o => t' _ (Finset.mem_filter.mpr ⟨hw,o⟩),fun j hj s => ?_⟩
    rw [(d.small i).ref _ hj]
    exact (req _ hw).2 j hj s
  obtain ⟨u,hu,g,v⟩ := (d.serve i).toProduct _ hh _ r
  exact ⟨u,Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hu⟩,g,v⟩

/-- A single failure after adding p. Its reference for p is the old
ordinary map, exactly; this is needed before applying the covering lemma. -/
structure Failed (P : Set RealN) (a : Club) (p : Table) (l s t : ℕ) (X Y : Bl) : Prop where
  state : State (a.add p l) s t Y
  below : Bl.Below a Y X
  newref : Y.ref a.size = X.L
  exclude : ∀ x ∈ P, pref x t ∉ Y.E

variable {p : Table} {l : ℕ}

def switch (s t K : ℕ) (X Y : Bl) := X.change X.grade (guardPull s t X.L K) Y.E

theorem Failed.serve (q : Failed P a p l s t X Y)
    (rdy : (a.add p l).Ready r) (le : r ≤ s)
    (hK : K ≤ b s Y.grade) (hk : k ≤ b s Y.grade) :
    Serves a r s t k (switch s t K X Y) := by
  intro h hh U req
  apply q.state.prod _ hh U
  have t₀ := b_lt_B s Y.grade
  have ready : (a.add p l).Ready (h.take r).length := by
    rwa [List.length_take,H_len hh,min_eq_left le]
  intro w hw
  have root := req _ hw
  have co (o : a.Ordinary (h.take r) (w.take r)) : Co t X.L w K U :=
    (mem_guard.mp (root.1 o)).2
  have priv (i) (hi : i < a.size) (v : a.Special i (h.take r) (w.take r)) :
      Co t (Y.ref i) w (b s Y.grade) U := by
    rw [q.below.ref i hi]
    exact Co.mono (root.2 _ hi v) hk (Finset.Subset.refl _)
  constructor
  · intro _
    have e := q.state.norm _ (V_sub hh hw)
    rcases a.ordinary_or (h.take r) (w.take r) with o|⟨i,u⟩
    · exact (co o).pos q.below.ord e (by omega)
    · exact (priv i u.1 u).pos (q.state.rel i (by rw [size_add]; have := u.1; omega)).2 e t₀
  · intro i hi v
    have d := v.take rdy hh hw le
    rw [size_add] at hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
    · rw [q.newref]
      exact (co (special_new ready d)).mono hK (Finset.Subset.refl _)
    · exact priv _ hi ((old_iff hi).mp d)
def variant (s t K : ℕ) (X Y : Bl) (i n : ℕ) :=
  if n = i then switch s t K X Y else X

theorem Failed.bundle (q : Failed P a p l s t X Y) (x : State a s t X)
    {g : ℕ} (e : g ≤ G r)
    (rd : (a.add p l).Ready r) (o : a.Ready r) (le : r < s)
    (hK : K < B r g) (i : ℕ) :
    Bundle a r s t (b r g) K X (variant s t K X Y i) := by
  have yb := B_later le e Y.grade
  have xb := B_later le e X.grade
  have u := b_lt_B r g
  have v := b_lt_B s X.grade
  constructor
  · intro j
    unfold variant
    split
    · exact Bl.change_below le_rfl (guard_le x.norm (by omega) le_rfl) q.below.ext
    · exact Bl.Below.refl _ _
  · intro j
    unfold variant
    split
    · exact guard_local x.norm (by omega)
    · exact x.loc
  · intro j
    unfold variant
    split
    · exact q.serve rd le.le (by omega) (by omega)
    · exact x.serves le.le o (by omega)
  · exact joint_switch x.norm (by omega) i rfl

end Trials
end Yates
