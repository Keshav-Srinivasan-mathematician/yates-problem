import Yates.Paths

/-!
# Finite monotone maps

Finitely presented monotone maps on sets of words. Maps are
extensional, so composition is strictly associative. An effective
presentation uses a finite list of sufficient requests.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset

abbrev WS := Finset Word
abbrev Base := Finset (Word × WS)

def runBase (g : Base) (U : WS) : WS := (g.filter (fun z => z.2 ⊆ U)).image Prod.fst
theorem mem_run {g : Base} {U : WS} {w : Word} :
    w ∈ runBase g U ↔ ∃ V, (w,V) ∈ g ∧ V ⊆ U := by
  simp only [runBase,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,S⟩,⟨t,e⟩,rfl⟩; exact ⟨_,t,e⟩
  · rintro ⟨V,h,e⟩; exact ⟨(w,V),⟨h,e⟩,rfl⟩

theorem runBase_mono (g : Base) : Monotone (runBase g) := by
  intro U V le w h
  obtain ⟨A,a,t⟩ := mem_run.mp h
  exact mem_run.mpr ⟨_,a,t.trans le⟩

structure Pull where
  act : WS → WS
  presentation : ∃ g, runBase g = act

namespace Pull

instance : CoeFun Pull (fun _ => WS → WS) where coe := act

theorem inj : Function.Injective act := by
  rintro ⟨a,f⟩ ⟨b,g⟩ t
  dsimp at t; subst a; rfl

@[ext] theorem ext {F G : Pull} (h : ∀ U, F U = G U) : F = G := inj (funext h)

def ofBase (g : Base) : Pull := ⟨runBase g,g,rfl⟩

theorem ofBase_surj : Function.Surjective ofBase :=
  fun F => let ⟨g,h⟩ := F.presentation; ⟨g,inj h⟩

theorem mono (F : Pull) : Monotone F.act := by
  obtain ⟨g,h⟩ := F.presentation
  rw [← h]
  exact runBase_mono g

instance : PartialOrder Pull := PartialOrder.lift act inj
instance : Inhabited Pull := ⟨ofBase ∅⟩

theorem le_iff {F G : Pull} : F ≤ G ↔ ∀ U, F U ⊆ G U := Iff.rfl

theorem base_le {g : Base} {F : Pull} :
    ofBase g ≤ F ↔ All g (fun a => a.1 ∈ F a.2) := by
  constructor
  · intro e a h; exact le_iff.mp e _ (mem_run.mpr ⟨_,h,Finset.Subset.refl _⟩)
  · intro e U x hx
    obtain ⟨V,v,t⟩ := mem_run.mp hx
    exact F.mono t (show x ∈ F V from e (x,V) v)

theorem numEx (F : Pull) : ∃ n, ofBase (readN n) = F := by
  obtain ⟨g,rfl⟩ := ofBase_surj F
  exact ⟨num g, by rw [D.read_num]⟩

def index (F : Pull) := Nat.find (numEx F)

theorem index_spec (F : Pull) : ofBase (readN (index F)) = F := Nat.find_spec (numEx F)

end Pull

variable {I : Type} [D I] {F G J : Pull} {U T S : WS} {w v : Word} {r s t : ℕ}

@[fun_prop] theorem C.runBaseC {g : I → Base} {u : I → WS} (hg : C g) (hu : C u) :
    C fun i => runBase (g i) (u i) := by unfold runBase; fun_prop

namespace Pull

theorem indexC : C (fun g => index (ofBase g)) := by
  refine C.findN (p:=fun g n => ofBase (readN n) = ofBase g) ?_ (fun g => numEx (ofBase g))
  have a : C fun z : Base × ℕ =>
      All (readN (X:=Base) z.2) (fun q => q.1 ∈ runBase z.1 q.2) ∧
      All z.1 (fun q => q.1 ∈ runBase (readN z.2) q.2) := by fun_prop
  exact a.of_eq (fun z => propext (by dsimp only; rw [le_antisymm_iff,base_le,base_le]; rfl))

instance dPull : D Pull where
  num := index
  readN n := ofBase (readN n)
  read_num := index_spec
  norm := indexC.run

def basis (F : Pull) : Base := readN (num F)

@[simp] theorem of_basis (F : Pull) : ofBase F.basis = F := index_spec F

theorem act_basis (F : Pull) (U : WS) : runBase F.basis U = F U :=
  congrArg (fun L : Pull => L U) (of_basis F)

theorem mem_act : w ∈ F U ↔ ∃ V, (w,V) ∈ F.basis ∧ V ⊆ U := by
  rw [← act_basis F U,mem_run]

theorem below : F ≤ G ↔ All F.basis (fun a => a.1 ∈ G a.2) := by
  rw [← base_le,of_basis]

end Pull

@[fun_prop] theorem C.ofBaseC : C Pull.ofBase := by unfold C; exact Pull.indexC.run
@[fun_prop] theorem C.basisC : C Pull.basis :=
  C.readC.comp C.numC

@[fun_prop] theorem C.actC {f : I → Pull} {u : I → WS} (hf : C f) (hu : C u) :
    C fun i => f i (u i) :=
  (runBaseC (basisC.comp hf) hu).of_eq (fun _ => Pull.act_basis _ _)

@[fun_prop] theorem C.pullLe {f g : I → Pull} (hf : C f) (hg : C g) :
    C fun i => f i ≤ g i := by
  have e : C fun i => All (f i).basis (fun q => q.1 ∈ g i q.2) := by fun_prop
  exact e.of_eq (by simp [Pull.below])
namespace Pull

/-- Package a family of tests on the subsets of T as a monotone map. -/
def pack (T : WS) (f : WS → WS) := ofBase <|
  T.powerset.biUnion (fun U => (f U).image (fun w => (w,U)))

theorem mem_pack {f : WS → WS} : w ∈ pack T f U ↔
    ∃ V, V ⊆ T ∧ V ⊆ U ∧ w ∈ f V := by
  unfold pack ofBase
  simp only [mem_run,Finset.mem_biUnion,Finset.mem_image,Finset.mem_powerset,Prod.mk.injEq]
  constructor
  · rintro ⟨V,⟨u,t,a,h,rfl,rfl⟩,p⟩
    exact ⟨_,t,p,h⟩
  · rintro ⟨V,s,t,h⟩
    exact ⟨V,⟨V,s,w,h,rfl,rfl⟩,t⟩

theorem pack_apply {f : WS → WS} (m : Monotone f) (U : WS) :
    pack T f U = f (U ∩ T) := by
  ext w
  rw [mem_pack]
  exact ⟨fun ⟨_,s,t,h⟩ => m (Finset.subset_inter t s) h,
    fun h => ⟨_,Finset.inter_subset_right,Finset.inter_subset_left,h⟩⟩

def dom (F : Pull) := F.basis.biUnion Prod.snd

theorem restrict (F : Pull) (U : WS) : F (U ∩ F.dom) = F U := by
  apply Finset.Subset.antisymm (F.mono Finset.inter_subset_left)
  intro a h
  obtain ⟨V,t,v⟩ := mem_act.mp h
  exact mem_act.mpr ⟨V,t,Finset.subset_inter v
    (fun x hx => Finset.mem_biUnion.mpr ⟨(a,V),t,hx⟩)⟩

def comp (F G : Pull) : Pull := pack G.dom (fun U => F (G U))

@[simp] theorem comp_apply (F G : Pull) (U : WS) : F.comp G U = F (G U) := by
  rw [comp,pack_apply (f:=fun U => F (G U)) (F.mono.comp G.mono),restrict]

theorem assoc (F G J : Pull) : (F.comp G).comp J = F.comp (G.comp J) := by
  ext U w; simp

theorem comp_mono {F' G' : Pull} (p : F ≤ F') (q : G ≤ G') :
    F.comp G ≤ F'.comp G' := by
  intro U
  rw [comp_apply,comp_apply]
  exact (F'.mono (le_iff.mp q _)).trans' (le_iff.mp p _)

end Pull

@[fun_prop] theorem C.pack {T : I → WS} {f : I → WS → WS} (hT : C T)
    (hf : C fun z : I × WS => f z.1 z.2) :
    C fun i => Pull.pack (T i) (f i) := by unfold Pull.pack; fun_prop

@[fun_prop] theorem C.dom : C Pull.dom := by unfold Pull.dom; fun_prop

@[fun_prop] theorem C.pullComp {f g : I → Pull} (hf : C f) (hg : C g) :
    C fun i => (f i).comp (g i) := by unfold Pull.comp; fun_prop
def Cone (t : ℕ) (w : Word) := (W t).filter fun v => v.take w.length = w

@[simp] theorem cone_mem : v ∈ Cone t w ↔ v ∈ W t ∧ v.take w.length = w := Finset.mem_filter
theorem cone_sub (t : ℕ) (w : Word) : Cone t w ⊆ W t := Finset.filter_subset _ _

theorem cone_prefix {x : Word} (h : v ∈ Cone s w) (a : x ∈ Cone t v) : x ∈ Cone t w := by
  obtain ⟨_,e⟩ := cone_mem.mp h
  have l : w.length ≤ v.length := by
    have := congrArg List.length e
    rw [List.length_take] at this; omega
  obtain ⟨hx,g⟩ := cone_mem.mp a
  apply cone_mem.mpr
  refine ⟨hx,?_⟩
  calc
    _ = (x.take v.length).take w.length := by rw [List.take_take,min_eq_left l]
    _ = w := by rw [g,e]

theorem cone_prefix_of (hv : v ∈ Cone s w) :
    Cone t v ⊆ Cone t w := fun _ h => cone_prefix hv h

theorem cone_root (hv : v ∈ Cone t w) (hw : w ∈ W r) : v.take r = w := by
  simpa only [W_len hw] using (cone_mem.mp hv).2

theorem cone_unique {a : Word} (hw : w ∈ W r) (ha : a ∈ W r)
    (p : v ∈ Cone t w) (q : v ∈ Cone t a) : w = a :=
  (cone_root p hw).symm.trans (cone_root q ha)

theorem cone_of (hv : v ∈ W t) (le : r ≤ t) : v ∈ Cone t (v.take r) := by
  exact cone_mem.mpr ⟨hv, by rw [List.length_take,W_len hv,min_eq_left le]⟩

@[fun_prop] theorem C.cone {m : I → ℕ} {f : I → Word} (hm : C m) (hf : C f) :
    C fun i => Cone (m i) (f i) := by unfold Cone; fun_prop

structure Local (r t : ℕ) (F : Pull) : Prop where
  sub : ∀ U, F U ⊆ W r
  empty : F ∅ = ∅
  cut : ∀ ⦃w U⦄, w ∈ F U → w ∈ F (U ∩ Cone t w)

theorem local_iff : Local r t F ↔ F ∅ = ∅ ∧
    All F.basis (fun q => q.1 ∈ W r ∧ q.1 ∈ F (q.2 ∩ Cone t q.1)) := by
  constructor
  · intro h
    refine ⟨h.empty,fun a ha => ?_⟩
    have e : a.1 ∈ F a.2 := Pull.mem_act.mpr ⟨_,ha,Finset.Subset.refl _⟩
    exact ⟨h.sub _ e,h.cut e⟩
  · rintro ⟨h,g⟩
    refine ⟨?_,h,?_⟩
    · intro U w hw
      obtain ⟨v,a,_⟩ := Pull.mem_act.mp hw
      exact (g _ a).1
    · intro w U hw
      obtain ⟨v,a,b⟩ := Pull.mem_act.mp hw
      exact F.mono (Finset.inter_subset_inter b (Finset.Subset.refl _)) (g _ a).2

@[fun_prop] theorem C.localC {n m : I → ℕ} {f : I → Pull} (hn : C n) (hm : C m) (hf : C f) :
    C fun i => Local (n i) (m i) (f i) := by
  simp_rw [local_iff]; fun_prop

theorem Local.push (l : Local r t F) (h : w ∈ F U) (e : U ∩ Cone t w ⊆ S) :
    w ∈ F S := F.mono e (l.cut h)

theorem Local.restrict (l : Local r t F) (U) : F (U ∩ W t) = F U := by
  apply Finset.Subset.antisymm (F.mono Finset.inter_subset_left)
  exact fun _ h => l.push h (Finset.inter_subset_inter (Finset.Subset.refl _) (cone_sub t _))

theorem Local.comp (hf : Local r s F) (hg : Local s t G) : Local r t (F.comp G) := by
  refine ⟨fun U => by rw [Pull.comp_apply]; exact hf.sub _,by simp [hg.empty,hf.empty],?_⟩
  intro w U h
  rw [Pull.comp_apply] at h ⊢
  apply hf.push h
  intro v hv
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
  exact hg.push a (Finset.inter_subset_inter (Finset.Subset.refl _) (cone_prefix_of b))
/-- Truncate any monotone predicate to the relevant cones. -/
def build (r t : ℕ) (p : Word → WS → Prop) : Pull :=
  Pull.pack (W t) (fun U => (W r).filter (fun w => p w (U ∩ Cone t w)))

theorem mem_build {p : Word → WS → Prop}
    (hm : ∀ w ∈ W r, ∀ S T : WS, S ⊆ T → p w S → p w T) :
    w ∈ build r t p U ↔ w ∈ W r ∧ p w (U ∩ Cone t w) := by
  rw [build, Pull.mem_pack]
  constructor
  · rintro ⟨S,_,e,h⟩
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact ⟨a,hm _ a _ _ (Finset.inter_subset_inter e (Finset.Subset.refl _)) b⟩
  · rintro ⟨a,b⟩
    exact ⟨_,(Finset.inter_subset_right.trans (cone_sub t w)),Finset.inter_subset_left,
      Finset.mem_filter.mpr ⟨a,by simpa [Finset.inter_assoc] using b⟩⟩

theorem local_build {p : Word → WS → Prop}
    (hm : ∀ w ∈ W r, ∀ S T : WS, S ⊆ T → p w S → p w T)
    (he : ∀ w ∈ W r, ¬p w ∅) : Local r t (build r t p) := by
  constructor
  · exact fun _ _ h => ((mem_build hm).mp h).1
  · ext w
    simp only [mem_build hm,Finset.empty_inter,Finset.notMem_empty,iff_false,not_and]
    exact he _
  · intro w U h
    rwa [mem_build hm,Finset.inter_assoc,Finset.inter_self,← mem_build hm]

@[fun_prop] theorem C.buildC {n m : I → ℕ} {p : I → Word → WS → Prop} (hn : C n) (hm : C m)
    (hp : C fun z : I × Word × WS => p z.1 z.2.1 z.2.2) :
    C fun i => build (n i) (m i) (p i) := by unfold build; fun_prop

end Yates
