import Yates.Blocks

/-!
# Fresh levels and coding levels

On a fresh level the marker may be prescribed independently. On a coding level
a special endpoint for the designated guide must encode the entire earlier history.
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

def kids (n : ℕ) (w : Word) (U : WS) :=
  (Q n).filter fun y => w ++ [y] ∈ U

def single (n : ℕ) := build n (n+1) (fun w S => cutoff n ≤ (kids n w S).card)

def allowed (n : ℕ) :=
  (H (n+1)).filter (fun x => (x.take n, labels (pad x n)) ∈ edges n)

def CodesAt (a : Club) (i n : ℕ) (x : Word) :=
  All (V x) (fun w => IfP (a.Special i (x.take n) (w.take n))
    (decode n (pad w n) = x.take n))

def fresh (a : Club) (n : ℕ) : Bl :=
  ⟨G n,single n,pref (fun _ => single n) a.size,allowed n⟩

def coding (a : Club) (i n : ℕ) : Bl :=
  {fresh a n with E := (allowed n).filter (CodesAt a i n)}

@[fun_prop] theorem kidsC {n : I → ℕ} {w : I → Word} {U : I → WS} (hn : C n) (hw : C w)
    (hu : C U) : C fun j => kids (n j) (w j) (U j) := by unfold kids; fun_prop
@[fun_prop] theorem singleC : C single := by unfold single; fun_prop
@[fun_prop] theorem allowedC : C allowed := by unfold allowed; fun_prop
@[fun_prop] theorem codesC (a : Club) (i : ℕ) {n : I → ℕ} {x : I → Word} (hn : C n) (hx : C x) :
    C fun j => CodesAt a i (n j) (x j) := by unfold CodesAt; fun_prop
@[fun_prop] theorem freshC (a : Club) : C (fresh a) := by unfold fresh; fun_prop
@[fun_prop] theorem codingC (a : Club) (i : ℕ) : C (coding a i) := by unfold coding fresh; fun_prop

theorem kids_mono (n : ℕ) (w : Word) (a : S ⊆ U) : kids n w S ⊆ kids n w U :=
  fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,a (Finset.mem_filter.mp h).2⟩

@[simp] theorem mem_kids : i ∈ kids n w U ↔ i ∈ Q n ∧ w ++ [i] ∈ U := Finset.mem_filter

theorem cone_kids (h : w ∈ W n) (t : i ∈ Q n) : w ++ [i] ∈ Cone (n+1) w :=
  cone_mem.mpr ⟨W_extend.mpr ⟨h,t⟩,List.take_left⟩

theorem mem_single (hw : w ∈ W n) :
    w ∈ single n U ↔ cutoff n ≤ (kids n w U).card := by
  unfold single
  rw [mem_build (p:=fun w S => cutoff n ≤ (kids n w S).card)
    (fun w _ _ _ e p => p.trans (Finset.card_le_card (kids_mono _ _ e)))]
  have t : kids n w (U ∩ Cone (n+1) w) = kids n w U := by
    ext i; simp only [mem_kids,Finset.mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,cone_kids hw h.1⟩⟩
  simp only [t,hw,true_and]

theorem single_local (n : ℕ) : Local n (n+1) (single n) := by
  unfold single
  refine local_build
    (fun w _ _ _ e p => p.trans (Finset.card_le_card (kids_mono _ _ e))) ?_
  intro w _
  simpa [kids] using (cutoff_pos n).ne'

theorem cover_kids (hw : w ∈ W n) (c : Cover (single n) w k U) :
    (kids n w U).card ≤ k * cutoff n := by
  obtain ⟨A,t,s,e⟩ := c
  have a : kids n w U ⊆ A.biUnion (kids n w) := by
    intro i hi
    obtain ⟨g,b⟩ := mem_kids.mp hi
    obtain ⟨B,u,v⟩ := Finset.mem_biUnion.mp (e b)
    exact Finset.mem_biUnion.mpr ⟨B,u,mem_kids.mpr ⟨g,v⟩⟩
  refine (Finset.card_le_card a).trans ((Finset.card_biUnion_le_card_mul A _
    (cutoff n) ?_).trans (Nat.mul_le_mul_right _ t))
  intro S h
  exact (lt_of_not_ge (fun g => s _ h ((mem_single hw).mpr g))).le

theorem single_norm (n : ℕ) : Norm n (n+1) (single n) (B n (G n)) := by
  intro w hw m hm c
  have a := cover_kids hw c
  have t : kids n w (Cone (n+1) w) = Q n :=
    Finset.filter_true_of_mem (fun _ h => cone_kids hw h)
  rw [t,card_Q] at a
  exact hm.not_ge ((ratio_ge n).trans (Nat.le_of_mul_le_mul_right a (cutoff_pos n)))

theorem fiber_kids (hh : h ∈ H n) (hw : w ∈ W n)
    (c : Co (n+1) (single n) w (b n (G n)) U) :
    cutoff n ≤ (kids n w U ∩ fiber n h).card := by
  have a := cover_kids hw c
  have p : fiber n h ⊆ (kids n w U ∩ fiber n h) ∪ kids n w (Cone (n+1) w \ U) := by
    intro y hy
    have q := (Finset.mem_filter.mp hy).1
    by_cases t : w ++ [y] ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨mem_kids.mpr ⟨q,t⟩,hy⟩)
    · exact Finset.mem_union_right _ (mem_kids.mpr ⟨q,Finset.mem_sdiff.mpr ⟨cone_kids hw q,t⟩⟩)
  have u := (fiber_large hh).trans ((Finset.card_le_card p).trans (Finset.card_union_le _ _))
  unfold unitSize at u
  rw [add_mul,one_mul] at u
  omega

theorem snoc_pad (h : Word) (r : ℕ) : pad (h ++ [r]) h.length = r := by
  simp [pad,List.getD_eq_getElem?_getD]
theorem snoc_take (e : h.length = n) (r : ℕ) : (h ++ [r]).take n = h := by
  rw [← e,List.take_left]
theorem snoc_at (e : h.length = n) (r : ℕ) : pad (h ++ [r]) n = r := by rw [← e,snoc_pad]

theorem allowed_of (hh : h ∈ H n) {g : Link} (a : (h,g) ∈ edges n) (z : i ∈ Zset n) :
    h ++ [row g i] ∈ allowed n := by
  refine Finset.mem_filter.mpr ⟨H_extend.mpr ⟨hh,row_mem a z⟩,?_⟩
  rwa [snoc_take (H_len hh),snoc_at (H_len hh),labels_row]

theorem allowed_of_legal (x : RealN) (h : Legal x) (n : ℕ) :
    pref x (n+1) ∈ allowed n := by
  refine Finset.mem_filter.mpr ⟨h.hist _,?_⟩
  rw [take_pref _ (Nat.le_succ _),pad_pref (Nat.lt_succ_self _)]
  exact h.2 _

theorem fresh_ref (hi : i < a.size) : (fresh a n).ref i = single n :=
  getD_pref (fun _ => single n) hi _

theorem fresh_solve (a : Club) (hh : h ∈ H n) (hz : j ∈ Zset n)
    (q : Request a (n+1) (b n (G n)) (fresh a n) h U) :
    ∃ x ∈ allowed n, x.take n = h ∧ V x ⊆ U ∧ mark (pad x n) = j ∧
      ∀ i, CodesAt a i n x := by
  let T (w : Word) := if a.Ordinary h w then kids n w U else kids n w U ∩ fiber n h
  have e (w) (hw : w ∈ V h) : cutoff n ≤ (T w).card := by
    rcases a.ordinary_or h w with o|⟨i,s⟩
    · simpa only [T,if_pos o] using (mem_single (V_sub hh hw)).mp ((q w hw).1 o)
    · have c := (q w hw).2 i s.1 s
      rw [fresh_ref s.1] at c
      simpa only [T,if_neg s.not_ord] using fiber_kids hh (V_sub hh hw) c
  have a₁ (u) (hu : u ∈ Addr (n+1)) : walk h (u.take n) ∈ V h :=
    walk_mem _ (by rw [H_len hh]; exact addr_take hu (Nat.le_succ _))
  have sub (w) : T w ⊆ kids n w U := by
    unfold T; split
    · exact Finset.Subset.refl _
    · exact Finset.inter_subset_left
  obtain ⟨g,hg,t⟩ := realize_row hh (fun u => T (walk h (u.take n)))
    (fun _ _ => (sub _).trans (Finset.filter_subset _ _)) (fun u hu => e _ (a₁ u hu))
  refine ⟨_,allowed_of hh hg hz,snoc_take (H_len hh) _,?_,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := walk_mem_last hv (H_len hh)
    rw [labels_row]
    exact (mem_kids.mp (sub _ (t _ hu))).2
  · rw [snoc_at (H_len hh),mark_row]
  · intro i v hv b
    obtain ⟨u,hu,rfl⟩ := walk_mem_last hv (H_len hh)
    have l : (walk h (u.take n)).length = n := (walk_len _ _).trans (H_len hh)
    rw [snoc_take (H_len hh),snoc_take l] at b
    rw [snoc_at l,labels_row,snoc_take (H_len hh)]
    have d := t u hu
    rw [show T (walk h (u.take n)) = _ from if_neg b.not_ord] at d
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp d).2).2

theorem z_zero (n : ℕ) : 0 ∈ Zset n := Finset.mem_range.mpr (Nat.succ_pos _)

theorem fresh_state (e : a.Ready n) : State a n (n+1) (fresh a n) := by
  refine ⟨Nat.lt_succ_self _,e,le_rfl,single_local n,single_norm n,?_,
    Finset.filter_subset _ _,?_⟩
  · intro i hi; rw [fresh_ref hi]; exact ⟨single_local n,le_rfl⟩
  · intro h hh U q
    obtain ⟨v,hv,t,u,_⟩ := fresh_solve a hh (z_zero n) q
    exact ⟨v,hv,t,u⟩

theorem coding_state (e : a.Ready n) (i : ℕ) : State a n (n+1) (coding a i n) := by
  have g := fresh_state e
  refine ⟨g.lt,e,g.grade,g.loc,g.norm,g.rel,(Finset.filter_subset _ _).trans g.sub,?_⟩
  intro h hh U q
  obtain ⟨v,hv,t,u,_,b⟩ := fresh_solve a hh (z_zero n) q
  exact ⟨v,Finset.mem_filter.mpr ⟨hv,b i⟩,t,u⟩

theorem coding_below (a : Club) (i n : ℕ) : Bl.Below a (coding a i n) (fresh a n) :=
  ⟨le_rfl,le_rfl,fun _ _ => rfl,Finset.filter_subset _ _⟩

def Marked (a : Club) (r t : ℕ) (X : Bl) :=
  ∀ j ∈ Zset r, ∀ h ∈ H r, ∀ U, Request a t (b r X.grade) X h U →
    ∃ v ∈ X.E, v.take r = h ∧ V v ⊆ U ∧ mark (pad v r) = j

theorem fresh_marked (a : Club) (r : ℕ) : Marked a r (r+1) (fresh a r) := by
  intro j hj h hh U q
  obtain ⟨v,hv,t,u,z,_⟩ := fresh_solve a hh hj q
  exact ⟨v,hv,t,u,z⟩

theorem pad_take {m i : ℕ} {w : Word} (e : i < m) :
    pad (w.take m) i = pad w i := by
  by_cases h : i < w.length
  · rw [pad,pad,getD_lt (by simp [h,e]),getD_lt h,List.getElem_take]
  · rw [pad,pad,getD_ge (by simp; omega),getD_ge (by omega)]

theorem Marked.comp (A : State a r s X) (M : Marked a r s X) (D : State a s t Y) :
    Marked a r t (Bl.comp a s X Y) := by
  intro j hj h hh U q
  let X' := X.change X.grade X.L (X.E.filter (fun v => mark (pad v r) = j))
  have st : State a r s X' := by
    apply A.change le_rfl le_rfl (Finset.filter_subset _ _) A.loc A.norm
    intro h b W p
    obtain ⟨v,hv,t,u,z⟩ := M j hj _ b W p
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,z⟩,t,u⟩
  obtain ⟨v,hv,t,u⟩ := (st.comp D).prod _ hh U q
  rw [Bl.comp_E] at hv
  obtain ⟨e,z⟩ := Finset.mem_filter.mp hv.2
  rw [pad_take A.lt] at z
  exact ⟨_,Bl.comp_E.mpr ⟨hv.1,e⟩,t,u,z⟩

theorem recover_level {x : RealN} (hx : Legal x) (sp : a.Separate x m) (hi : i < a.size)
    (u : a.cut i = m) (rdy : a.Ready n)
    (h : pref x (n+1) ∈ (coding a i n).E) :
    decode n (follow x ((a.dir i).eval x) n) = pref x n := by
  let y := follow x ((a.dir i).eval x)
  have v : Path x y := follow_path x (Table.binary _ _)
  have c := (Finset.mem_filter.mp h).2 _ (v (n+1))
  unfold IfP at c
  rw [take_pref x (Nat.le_succ _),take_pref y (Nat.le_succ _),pad_pref (Nat.lt_succ_self _)] at c
  exact c (Club.special_follow rdy hx.1 sp u hi)

theorem decode_tr {x y : RealN} {f : ℕ → ℕ} (hf : C f) (le : ∀ i, i < f i)
    (h : ∀ i, decode (f i) (y (f i)) = pref x (f i)) : x ≼ₜ y := by
  have c : C (fun z : ℕ × ℕ => pad (decode (f z.1) z.2) z.1) := by fun_prop
  have t := c.compR ((C.id (X:=ℕ)).rel.pair ((R.oracle y).comp hf.rel))
  apply R.toTR
  exact t.of_eq (fun i => by simp only [h,pad_pref (le i)])

end Yates
