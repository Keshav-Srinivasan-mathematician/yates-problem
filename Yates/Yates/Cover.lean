import Yates.Pull

/-!
# Covering numbers and composition

Lower bounds for covering numbers are stated without infinities.
Cover F w k S means that k or fewer requests rejected by F at w
suffice to cover S. This definition permits arbitrary sets of words,
but the witnesses may be taken to consist of subsets of S.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset

def Cover (F : Pull) (w : Word) (k : ℕ) (S : WS) :=
  ∃ C : Finset WS, C.card ≤ k ∧ (∀ U ∈ C, w ∉ F U) ∧ S ⊆ C.biUnion id

def Thick (F : Pull) (w : Word) (k : ℕ) (S : WS) :=
  ∀ m < k, ¬Cover F w m S

def Norm (r t : ℕ) (F : Pull) (k : ℕ) :=
  ∀ w ∈ W r, Thick F w k (Cone t w)

def Co (t : ℕ) (F : Pull) (w : Word) (k : ℕ) (S : WS) :=
  Cover F w k (Cone t w \ S)

variable {F G : Pull} {w u v : Word} {r s t j k l : ℕ} {U S T : WS} {I : Type} [D I]

theorem cover_iff :
    Cover F w k S ↔ Ex S.powerset.powerset (fun A =>
      A.card ≤ k ∧ All A (fun U => w ∉ F U) ∧ S ⊆ A.biUnion id) := by
  constructor
  · rintro ⟨A,e,a,t⟩
    refine ⟨A.image (fun x => x ∩ S),Finset.mem_powerset.mpr ?_,
      Finset.card_image_le.trans e,?_,?_⟩
    · intro x hx
      obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · intro x hx b
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hx
      exact a _ hV (F.mono Finset.inter_subset_left b)
    · intro x hx
      obtain ⟨V,hV,b⟩ := Finset.mem_biUnion.mp (t hx)
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hV,Finset.mem_inter.mpr ⟨b,hx⟩⟩
  · rintro ⟨A,_,h⟩
    exact ⟨_,h⟩

@[fun_prop] theorem C.cover {f : I → Pull} {u : I → Word} {n : I → ℕ} {s : I → WS}
    (hf : C f) (hu : C u) (hn : C n) (hs : C s) :
    C fun i => Cover (f i) (u i) (n i) (s i) := by
  simp_rw [cover_iff]; fun_prop

@[fun_prop] theorem C.thick {f : I → Pull} {u : I → Word} {n : I → ℕ} {s : I → WS}
    (hf : C f) (hu : C u) (hn : C n) (hs : C s) :
    C fun i => Thick (f i) (u i) (n i) (s i) := by
  change C fun i => AllLT (n i) (fun m => ¬Cover (f i) (u i) m (s i))
  fun_prop

@[fun_prop] theorem C.normC {n m : I → ℕ} {f : I → Pull} {k : I → ℕ}
    (hn : C n) (hm : C m) (hf : C f) (hk : C k) :
    C fun i => Norm (n i) (m i) (f i) (k i) := by
  change C fun i => All (W (n i)) (fun w => Thick (f i) w (k i) (Cone (m i) w))
  fun_prop

@[fun_prop] theorem C.coC {t : I → ℕ} {f : I → Pull} {u : I → Word}
    {n : I → ℕ} {s : I → WS} (ht : C t)
    (hf : C f) (hu : C u) (hn : C n) (hs : C s) :
    C fun i => Co (t i) (f i) (u i) (n i) (s i) := by unfold Co; fun_prop

namespace Cover

theorem empty (F : Pull) (w : Word) (k : ℕ) : Cover F w k ∅ :=
  ⟨∅,by simp⟩

theorem one (h : w ∉ F S) : Cover F w 1 S := ⟨{S},by simp [h]⟩

theorem mono (h : Cover F w k S) (e : k ≤ l) (a : T ⊆ S) : Cover F w l T := by
  obtain ⟨A,r,p,q⟩ := h
  exact ⟨A,r.trans e,p,a.trans q⟩

theorem weaken (h : Cover F w k S) (a : G ≤ F) : Cover G w k S := by
  obtain ⟨A,r,p,q⟩ := h
  exact ⟨A,r,fun U e v => p _ e (Pull.le_iff.mp a _ v),q⟩

theorem union (a : Cover F w k S) (b : Cover F w l T) : Cover F w (k+l) (S ∪ T) := by
  obtain ⟨A,ka,pa,sa⟩ := a
  obtain ⟨B,kb,pb,sb⟩ := b
  refine ⟨A ∪ B, (Finset.card_union_le _ _).trans (Nat.add_le_add ka kb),?_,?_⟩
  · intro U h
    exact (Finset.mem_union.mp h).elim (pa _) (pb _)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨V,hV,u⟩ := Finset.mem_biUnion.mp (sa hx)
      exact Finset.mem_biUnion.mpr ⟨V,Finset.mem_union_left _ hV,u⟩
    · obtain ⟨V,hV,u⟩ := Finset.mem_biUnion.mp (sb hx)
      exact Finset.mem_biUnion.mpr ⟨V,Finset.mem_union_right _ hV,u⟩

theorem by_sets {X : Type} (A : Finset X) (f : X → WS) (small : ∀ x ∈ A, w ∉ F (f x))
    (e : ∀ v ∈ S, ∃ x ∈ A, v ∈ f x) : Cover F w A.card S := by
  refine ⟨A.image f, Finset.card_image_le,?_,?_⟩
  · intro U h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact small _ hx
  · intro v hv
    obtain ⟨x,hx,t⟩ := e _ hv
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem f hx,t⟩

theorem combine {X : Type} (A : Finset X) (f : X → WS) (h : ∀ i ∈ A, Cover F w k (f i))
    (e : ∀ v ∈ S, ∃ i ∈ A, v ∈ f i) : Cover F w (A.card*k) S := by
  classical
  suffices Cover F w (A.card*k) (A.biUnion f) from
    this.mono le_rfl (fun v hv => Finset.mem_biUnion.mpr (e v hv))
  clear e
  induction A using Finset.induction_on with
  | empty => simp [empty]
  | @insert i A hi ih =>
    rw [Finset.card_insert_of_notMem hi,add_mul,one_mul,Finset.biUnion_insert,
      Finset.union_comm]
    exact (ih fun j hj => h j (Finset.mem_insert_of_mem hj)).union (h i (Finset.mem_insert_self _ _))

end Cover

theorem not_thick : ¬ Thick F w k S ↔ ∃ m < k, Cover F w m S := by simp [Thick]

theorem Thick.mono (h : Thick F w k S) (a : l ≤ k) (s : S ⊆ T) : Thick F w l T :=
  fun m hm e => h m (hm.trans_le a) (e.mono le_rfl s)

theorem Thick.pos (h : Thick F w k S) (hk : 1 < k) : w ∈ F S :=
  by_contra fun a => h 1 hk (Cover.one a)

theorem Thick.ne (h : Thick F w k S) (hk : 0 < k) : S.Nonempty := by
  by_contra! t
  exact h 0 hk ((Finset.not_nonempty_iff_eq_empty.mp t).symm ▸ Cover.empty F w 0)

theorem Thick.some {X : Type} (h : Thick F w k S) (A : Finset X) (f : X → WS)
    (e : ∀ v ∈ S, ∃ i ∈ A, v ∈ f i) (a : A.card*l < k) :
    ∃ i ∈ A, Thick F w l (f i) := by
  by_contra! q
  refine h _ a (Cover.combine A f ?_ e)
  intro i hi
  obtain ⟨m,b,r⟩ := not_thick.mp (q i hi)
  exact r.mono b.le (Finset.Subset.refl _)

theorem Norm.mono (h : Norm r t F k) (e : l ≤ k) : Norm r t F l :=
  fun _ hw => (h _ hw).mono e (Finset.Subset.refl _)

theorem Norm.full (h : Norm r t F k) (e : 1 < k) (hw : w ∈ W r) : w ∈ F (W t) :=
  F.mono (cone_sub t w) ((h _ hw).pos e)

theorem Co.full (t : ℕ) (F : Pull) (w : Word) (k : ℕ) : Co t F w k (W t) := by
  unfold Co
  rw [Finset.sdiff_eq_empty_iff_subset.mpr (cone_sub t w)]
  exact Cover.empty _ _ _

theorem Co.mono (h : Co t F w k S) (a : k ≤ l) (e : S ⊆ T) : Co t F w l T :=
  Cover.mono h a (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) e)

theorem Co.push (h : Co t F w k S) (e : S ∩ Cone t w ⊆ T) : Co t F w k T := by
  refine Cover.mono h le_rfl ?_
  intro v hv
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hv
  exact Finset.mem_sdiff.mpr ⟨a,fun p => b (e (Finset.mem_inter.mpr ⟨p,a⟩))⟩

theorem Co.inter (h : Co t F w k S) (a : Co t F w l T) : Co t F w (k+l) (S ∩ T) := by
  refine Cover.mono (Cover.union h a) le_rfl ?_
  intro v hv
  simp only [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union] at hv ⊢
  by_cases hs : v ∈ S
  · exact .inr ⟨hv.1,fun ht => hv.2 ⟨hs,ht⟩⟩
  · exact .inl ⟨hv.1,hs⟩

theorem Co.pos (h : Co t G w k S) (a : F ≤ G)
    (b : Thick F w l (Cone t w)) (c : k+1 < l) : w ∈ F S := by
  by_contra e
  refine b _ c (((Cover.weaken h a).union (Cover.one e)).mono le_rfl ?_)
  intro v hv
  by_cases p : v ∈ S
  · exact Finset.mem_union_right _ p
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,p⟩)
theorem Norm.comp (h : Norm r s F k) (g : Norm s t G k) : Norm r t (F.comp G) k := by
  intro w hw m em c
  obtain ⟨A,ha,hb,hc⟩ := c
  apply h _ hw A.card (ha.trans_lt em)
  refine Cover.by_sets A G.act (fun U h => ?_) ?_
  · simpa using hb U h
  intro v hv
  by_contra! a
  apply g _ (cone_mem.mp hv).1 A.card (ha.trans_lt em)
  exact ⟨A,le_rfl,a,(cone_prefix_of hv).trans hc⟩

def guardSet (r t : ℕ) (F : Pull) (k : ℕ) (S : WS) :=
  (W r).filter (fun w => Co t F w k S)

theorem Co.comp (h : Co t (F.comp G) w k S) (s : ℕ) :
    Co s F w k (guardSet s t G k S) := by
  obtain ⟨A,a,b,c⟩ := h
  refine Cover.mono (Cover.by_sets (S:=Cone s w \ guardSet s t G k S) A G.act
    (fun U h => by simpa using b U h) ?_) a (Finset.Subset.refl _)
  intro v hv
  obtain ⟨hv,e⟩ := Finset.mem_sdiff.mp hv
  by_contra! p
  apply e
  refine Finset.mem_filter.mpr ⟨(cone_mem.mp hv).1,A,a,p,?_⟩
  exact (Finset.sdiff_subset_sdiff (cone_prefix_of hv) (Finset.Subset.refl _)).trans c

theorem Co.iInter {X : Type} (A : Finset X) (f : X → WS)
    (a : ∀ i ∈ A, Co t F w k (f i))
    (e : ∀ v ∈ Cone t w, (∀ i ∈ A, v ∈ f i) → v ∈ U) : Co t F w (A.card*k) U := by
  refine Cover.combine A (fun i => Cone t w \ f i) a ?_
  intro v hv
  obtain ⟨hv,p⟩ := Finset.mem_sdiff.mp hv
  have b := mt (e v hv) p
  push_neg at b
  obtain ⟨i,hi,g⟩ := b
  exact ⟨i,hi,Finset.mem_sdiff.mpr ⟨hv,g⟩⟩

def guardPull (r t : ℕ) (F : Pull) (k : ℕ) :=
  build r t (fun w S => Co t F w k S)

theorem mem_guard : w ∈ guardPull r t F k U ↔ w ∈ W r ∧ Co t F w k U := by
  rw [guardPull, mem_build (p:=fun w S => Co t F w k S) (fun _ _ _ _ e a => Co.mono a le_rfl e)]
  exact and_congr Iff.rfl ⟨fun a => a.mono le_rfl Finset.inter_subset_left,
    fun a => a.push (Finset.Subset.refl _)⟩

theorem guard_local (h : Norm r t F l) (e : k < l) : Local r t (guardPull r t F k) := by
  unfold guardPull
  refine local_build (fun _ _ _ _ s a => Co.mono a le_rfl s) ?_
  intro w hw a
  apply h _ hw k e
  simpa [Co] using a

theorem guard_le (h : Norm r t G l) (e : k+1 < l) (a : G ≤ F) :
    guardPull r t F k ≤ G := by
  intro U w hw
  obtain ⟨hw,t⟩ := mem_guard.mp hw
  exact t.pos a (h _ hw) e

/-- Restrict all requests to local reservoirs, moving the threshold. -/
def narrow (r t : ℕ) (F : Pull) (S : Word → WS) (e : ℕ) :=
  build r t (fun w U => Thick F w e (S w ∩ U))

variable {D : Word → WS} {e : ℕ}

theorem mem_narrow : w ∈ narrow r t F D e U ↔
    w ∈ W r ∧ Thick F w e (D w ∩ (U ∩ Cone t w)) := by
  exact mem_build (p:=fun w U => Thick F w e (D w ∩ U))
    (fun _ _ _ _ j h => h.mono le_rfl (Finset.inter_subset_inter (Finset.Subset.refl _) j))

theorem narrow_local (p : 1 < e) : Local r t (narrow r t F D e) := by
  refine local_build
    (fun _ _ _ _ j h => h.mono le_rfl (Finset.inter_subset_inter (Finset.Subset.refl _) j)) ?_
  intro w hw h
  exact h 0 (by omega) (by simp [Cover.empty])

theorem narrow_le (p : 1 < e) : narrow r t F D e ≤ F := by
  intro U w h
  obtain ⟨_,v⟩ := mem_narrow.mp h
  exact F.mono (Finset.inter_subset_right.trans Finset.inter_subset_left) (v.pos p)

theorem narrow_norm (sub : ∀ w ∈ W r, D w ⊆ Cone t w)
    (p : 1 < e) (h : ∀ w ∈ W r, Thick F w ((e-1)*k) (D w)) :
    Norm r t (narrow r t F D e) k := by
  intro w hw m hm a
  obtain ⟨A,b,c,d⟩ := a
  refine h w hw (A.card*(e-1)) ?_ (Cover.combine A
    (fun U => D w ∩ (U ∩ Cone t w)) ?_ ?_)
  · rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (b.trans_lt hm) (by omega)
  · intro U hu
    have a : ¬Thick F w e (D w ∩ (U ∩ Cone t w)) :=
      fun v => c _ hu (mem_narrow.mpr ⟨hw,v⟩)
    obtain ⟨l,hl,cc⟩ := not_thick.mp a
    exact cc.mono (by omega) (Finset.Subset.refl _)
  · intro v hv
    have t := sub w hw hv
    obtain ⟨U,hU,a⟩ := Finset.mem_biUnion.mp (d t)
    exact ⟨U,hU,Finset.mem_inter.mpr ⟨hv,Finset.mem_inter.mpr ⟨a,t⟩⟩⟩

end Yates
