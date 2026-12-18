import Yates.Table
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Compactness and effective inversion

All limits use one fixed ultrafilter on the indices. Finite approximations to
a closed class can include dead ends. If the fiber is a singleton, searching
for agreement of sufficiently long approximations computes its member.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R dProd dList dFinset
variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

open Filter

/-- One fixed ultrafilter for all extractions. This makes simultaneous limits painless. -/
abbrev U : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ)).toFilter

theorem late (n : ℕ) : ∀ᶠ j in U, n ≤ j :=
  (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)

theorem later (n : ℕ) : ∀ᶠ j in U, n < j :=
  (eventually_gt_atTop n).filter_mono (Ultrafilter.of_le _)

theorem ev_choice {f : ℕ → X} {s : Finset X} (h : ∀ᶠ j in U, f j ∈ s) :
    ∃ a ∈ s, ∀ᶠ j in U, f j = a := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨i,hi⟩ := h.exists; simp at hi
  | @insert a s _ ih =>
    simp only [Finset.mem_insert] at h
    rcases Ultrafilter.eventually_or.mp h with h|h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨b,hb,t⟩ := ih h
      exact ⟨b, Finset.mem_insert_of_mem hb,t⟩

def Tend (f : ℕ → RealN) (x : RealN) :=
  ∀ n, ∀ᶠ j in U, pref (f j) n = pref x n

variable {f g : ℕ → RealN} {x y : RealN}

theorem Tend.at (h : Tend f x) (i : ℕ) : ∀ᶠ j in U, f j i = x i := by
  filter_upwards [h (i+1)] with j hj
  exact pref_eq.mp hj _ (Nat.lt_succ_self _)

theorem extract (h : ∀ i, ∃ s : Finset ℕ, ∀ᶠ j in U, f j i ∈ s) :
    ∃ x, Tend f x := by
  have e (i) : ∃ a, ∀ᶠ j in U, f j i = a := by
    obtain ⟨s,hs⟩ := h i
    obtain ⟨a,_,ha⟩ := ev_choice (f:=fun j => f j i) hs
    exact ⟨a,ha⟩
  choose x hx using e
  refine ⟨x,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih,hx n] with j hj hj'
    rw [pref_succ,pref_succ,hj,hj']

theorem Tend.table (h : Tend f x) (p : Table) : Tend (fun j => p.eval (f j)) (p.eval x) := by
  intro n
  filter_upwards [h (p.bound n)] with j hj using p.congr hj le_rfl

theorem Tend.eq (hf : Tend f x) (hg : Tend g y)
    (h : ∀ n, ∀ᶠ j in U, pref (f j) n = pref (g j) n) : x = y := by
  apply pref_unique
  intro n
  obtain ⟨j,t,a,b⟩ := ((h n).and ((hf n).and (hg n))).exists
  exact a.symm.trans (t.trans b)

scoped notation "Alphabet" => (ℕ → Finset ℕ)
def Fits (s : Alphabet) (x : RealN) := ∀ i, x i ∈ s i

theorem extract_fits {s : Alphabet} (h : ∀ᶠ j in U, Fits s (f j)) :
    ∃ x, Tend f x := by
  apply extract
  intro i
  exact ⟨s i,h.mono fun _ r => r i⟩

theorem Tend.fits {s : Alphabet} (h : Tend f x)
    (hs : ∀ i, ∀ᶠ j in U, f j i ∈ s i) : Fits s x := by
  intro i
  obtain ⟨j,t,a⟩ := ((h.at i).and (hs i)).exists
  exact t ▸ a

def nextS (s : Finset (List X)) (t : Finset X) : Finset (List X) :=
  s.biUnion fun l => t.image (fun x => l ++ [x])

@[fun_prop] theorem C.nextSC {s : I → Finset (List X)} {t : I → Finset X}
    (hs : C s) (ht : C t) : C fun i => nextS (s i) (t i) := by
  unfold nextS; fun_prop

def vec (s : ℕ → Finset X) (n : ℕ) : Finset (List X) :=
  loop {[]} (fun i t => nextS t (s i)) n

@[fun_prop] theorem C.vecC {s : I → ℕ → Finset X} {n : I → ℕ}
    (hs : C fun z : I × ℕ => s z.1 z.2) (hn : C n) : C fun i => vec (s i) (n i) := by
  unfold vec; fun_prop

@[simp] theorem vec_zero (s : ℕ → Finset X) : vec s 0 = {[]} := rfl
theorem vec_succ (s : ℕ → Finset X) (n : ℕ) :
    vec s (n+1) = nextS (vec s n) (s n) := rfl

theorem mem_nextS {s : Finset (List X)} {t : Finset X} {w : List X} :
    w ∈ nextS s t ↔ ∃ l ∈ s, ∃ x ∈ t, l ++ [x] = w := by
  simp [nextS]

theorem vec_len {s : ℕ → Finset X} {n : ℕ} {w : List X} (h : w ∈ vec s n) :
    w.length = n := by
  induction n generalizing w with
  | zero => simp at h; simp [h]
  | succ n ih =>
    obtain ⟨l,hl,a,_,rfl⟩ := mem_nextS.mp h
    simp [ih hl]

theorem snoc_eq {l m : List X} {a b : X} :
    l ++ [a] = m ++ [b] ↔ l = m ∧ a = b := by
  constructor
  · intro t
    have := congrArg List.reverse t
    simpa [and_comm] using this
  · rintro ⟨rfl,rfl⟩; rfl

@[simp] theorem mem_nextS_snoc {s : Finset (List X)} {t : Finset X} {l : List X} {a : X} :
    l ++ [a] ∈ nextS s t ↔ l ∈ s ∧ a ∈ t := by
  simp [mem_nextS,snoc_eq]

theorem pref_vec {s : ℕ → Finset X} {a : ℕ → X} {n : ℕ} :
    pref a n ∈ vec s n ↔ ∀ i < n, a i ∈ s i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pref_succ,vec_succ,mem_nextS_snoc,ih,Nat.forall_lt_succ_right]

theorem Fits.pref {s : Alphabet} (h : Fits s x) (n : ℕ) : Yates.pref x n ∈ vec s n :=
  pref_vec.mpr fun i _ => h i

theorem vec_pad {s : Alphabet} {n : ℕ} {w : Word} (h : w ∈ vec s n) :
    ∀ i < n, pad w i ∈ s i :=
  pref_vec.mp (by rw [← vec_len h,pref_pad,vec_len h]; exact h)

theorem vec_take {s : Alphabet} {m n : ℕ} {w : Word} (h : w ∈ vec s n) (h' : m ≤ n) :
    w.take m ∈ vec s m := by
  rw [← pref_pad_of_le (h'.trans_eq (vec_len h).symm)]
  exact pref_vec.mpr fun i hi => vec_pad h _ (hi.trans_le h')

@[simp] theorem card_nextS (s : Finset (List X)) (t : Finset X) :
    (nextS s t).card = s.card * t.card := by
  have r : nextS s t = (s.product t).image (fun z => z.1 ++ [z.2]) := by
    ext l
    simp [mem_nextS]
    exact ⟨fun ⟨a,h,b,k,t⟩ => ⟨a,b,⟨h,k⟩,t⟩,fun ⟨a,b,⟨h,k⟩,t⟩ => ⟨a,h,b,k,t⟩⟩
  rw [r,Finset.card_image_iff.mpr]
  · exact Finset.card_product _ _
  rintro ⟨l,a⟩ _ ⟨m,b⟩ _ h
  obtain ⟨rfl,rfl⟩ := snoc_eq.mp h
  rfl

theorem card_vec_const (s : Finset X) (n : ℕ) :
    (vec (fun _ => s) n).card = s.card ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [vec_succ,card_nextS,ih,pow_succ]

theorem pad_pref {x : RealN} {i n : ℕ} (h : i < n) : pad (pref x n) i = x i :=
  getD_pref x h _

/-- A compact domain and a finite test form the data used in searches.
The test need only be decidable. Persistence is obtained by checking all prefixes. -/
def EC (P : Set RealN) :=
  ∃ ok : Word → Prop, C ok ∧ ∀ x, x ∈ P ↔ ∀ n, ok (pref x n)

variable {P Q : Set RealN} {s : Alphabet}

theorem EC.congr (h : EC P) (e : ∀ x, x ∈ P ↔ x ∈ Q) : EC Q := Set.ext e ▸ h

theorem EC.inter (h : EC P) (k : EC Q) : EC (P ∩ Q) := by
  obtain ⟨p,hp,a⟩ := h
  obtain ⟨q,hq,b⟩ := k
  exact ⟨_,hp.and hq,by simp [a,b,forall_and]⟩

theorem EC.of_test {u : ℕ → ℕ} {p : ℕ × Word → Prop}
    (hu : C u) (hp : C p) (e : ∀ x, x ∈ P ↔ ∀ i, p (i,pref x (u i))) : EC P := by
  refine ⟨fun w => AllLT w.length (fun i => IfP (u i ≤ w.length) (p (i,w.take (u i)))),
    by fun_prop, fun x => ?_⟩
  rw [e]
  simp only [AllLT,IfP,len_pref]
  constructor
  · intro h n i _ hi; rw [take_pref x hi]; exact h i
  · intro h i
    have r := h (i+u i+1) i (by omega) (by omega)
    rwa [take_pref x (by omega : u i ≤ i+u i+1)] at r

theorem EC.fitsC (hs : C s) : EC {x | Fits s x} := by
  refine EC.of_test (u:=fun i => i+1) (p:=fun q => pad q.2 q.1 ∈ s q.1)
    (by fun_prop) (by fun_prop) ?_
  simp [Fits,pad_pref]

theorem EC.cyl (w : Word) : EC {x | pref x w.length = w} := by
  refine EC.of_test (u:=fun _ => w.length) (p:=fun q => q.2 = w)
    (by fun_prop) (by fun_prop) ?_
  simp

theorem EC.tableEq (p q : Table) : EC {x | p.eval x = q.eval x} := by
  refine EC.of_test (u:=fun n => max (p.bound n) (q.bound n))
    (p:=fun z => p.segment z.2 z.1 = q.segment z.2 z.1) (by fun_prop) (by fun_prop) ?_
  intro x
  simp only [Set.mem_setOf_eq, Table.segment_pref _ _ (le_max_left _ _),
    Table.segment_pref _ _ (le_max_right _ _)]
  exact ⟨fun e n => congrArg (fun y => pref y n) e, pref_unique⟩

theorem EC.limit (h : EC P) (t : Tend f x) (hf : ∀ᶠ j in U, f j ∈ P) : x ∈ P := by
  obtain ⟨p,_,r⟩ := h
  apply (r _).mpr
  intro n
  obtain ⟨j,e,v⟩ := (hf.and (t n)).exists
  rw [← v]
  exact (r _).mp e n

theorem EC.nested {P : ℕ → Set RealN} (ec : ∀ j, EC (P j)) (h : Antitone P)
    (ne : ∀ j, (P j).Nonempty) (b : ∀ x ∈ P 0, Fits s x) :
    ∃ x, ∀ j, x ∈ P j := by
  choose f hf using ne
  obtain ⟨x,hx⟩ := extract_fits (s:=s) (f:=f)
    (Eventually.of_forall fun j => b _ (h (Nat.zero_le j) (hf j)))
  exact ⟨x,fun i => (ec i).limit hx ((late i).mono fun j hj => h hj (hf j))⟩

/-- Trees used for finite searches can have dead nodes at every depth. -/
structure Approx (P : Set RealN) where
  level : ℕ → Finset Word
  c : C level
  len : ∀ ⦃n w⦄, w ∈ level n → w.length = n
  path : ∀ ⦃x⦄, x ∈ P → ∀ n, pref x n ∈ level n
  complete : ∀ {x}, (∀ n, pref x n ∈ level n) → x ∈ P
  take : ∀ ⦃m n w⦄, w ∈ level n → m ≤ n → List.take m w ∈ level m

attribute [fun_prop] Approx.c

theorem EC.approx (h : EC P) (hs : C s) (hr : ∀ x ∈ P, Fits s x) :
    Nonempty (Approx P) := by
  obtain ⟨p,hp,a⟩ := h
  refine ⟨⟨fun n => (vec s n).filter (fun w => AllLT (n+1) (fun k => p (w.take k))),
    by fun_prop, ?_,?_,?_,?_⟩⟩
  · exact fun _ _ r => vec_len (Finset.mem_filter.mp r).1
  · intro x hx n
    refine Finset.mem_filter.mpr ⟨(hr _ hx).pref n,fun i hi => ?_⟩
    dsimp only
    rw [take_pref x (Nat.le_of_lt_succ hi)]
    exact (a x).mp hx i
  · intro x t
    apply (a _).mpr
    intro n
    have v := (Finset.mem_filter.mp (t n)).2 n (by omega)
    simpa only [take_pref x le_rfl] using v
  · intro m n w hw hmn
    obtain ⟨t,u⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨vec_take t hmn,fun i hi => ?_⟩
    dsimp only
    rw [List.take_take,min_eq_left (by omega : i ≤ m)]
    exact u i (by omega)

theorem Approx.compact (A : Approx P) {w : ℕ → Word}
    (hw : ∀ j, w j ∈ A.level j) : ∃ x ∈ P, Tend (fun j => pad (w j)) x := by
  have ht (n : ℕ) : ∀ᶠ j in U, pref (pad (w j)) n ∈ A.level n := by
    filter_upwards [late n] with j hj
    rw [pref_pad_of_le (by rwa [A.len (hw j)])]
    exact A.take (hw j) hj
  have e : ∀ i, ∃ s : Finset ℕ, ∀ᶠ j in U, pad (w j) i ∈ s := by
    intro i
    refine ⟨(A.level (i+1)).image (fun u => pad u i),?_⟩
    filter_upwards [ht (i+1)] with j hj
    exact Finset.mem_image.mpr ⟨_,hj,pad_pref (by omega)⟩
  obtain ⟨x,t⟩ := extract (f:=fun j => pad (w j)) e
  refine ⟨x,A.complete ?_,t⟩
  intro n
  obtain ⟨j,a,b⟩ := ((t n).and (ht n)).exists
  exact a ▸ b

theorem Approx.compact' (A : Approx P) {w : ℕ → Word} {m : ℕ → ℕ}
    (hw : ∀ j, w j ∈ A.level (m j)) (hm : ∀ j, j ≤ m j) :
    ∃ x ∈ P, Tend (fun j => pad (w j)) x := by
  obtain ⟨x,hx,t⟩ := A.compact (w:=fun j => (w j).take j) (fun j => A.take (hw j) (hm j))
  refine ⟨x,hx,fun n => ?_⟩
  filter_upwards [t n,late n] with j hj r
  have a : j ≤ (w j).length := by rw [A.len (hw j)]; exact hm _
  rw [pref_pad_of_le (by rw [List.length_take,min_eq_left a]; exact r),
    List.take_take,min_eq_left r] at hj
  rw [pref_pad_of_le (le_trans r a)]
  exact hj

theorem Approx.empty (A : Approx P) (h : ¬P.Nonempty) : ∃ j, A.level j = ∅ := by
  by_contra! e
  choose w hw using fun j => Finset.nonempty_iff_ne_empty.mpr (e j)
  obtain ⟨x,hx,_⟩ := A.compact hw
  exact h ⟨x,hx⟩
theorem unique_of_finite {B : ℕ → Finset Word} (hB : R x B)
    (hy : ∀ m, pref y m ∈ B m)
    (lim : ∀ w : ℕ → Word, (∀ m, w m ∈ B m) → Tend (fun j => pad (w j)) y) :
    y ≼ₜ x := by
  let p (q : ℕ × ℕ × Finset Word) :=
    q.1 < q.2.1 ∧ All q.2.2 (fun w => pad w q.1 = pad (pick q.2.2) q.1)
  have hp : C p := by unfold p; fun_prop
  have r : C (fun q : ℕ × ℕ × Finset Word => pad (pick q.2.2) q.1) := by fun_prop
  have t : C (fun q : ℕ × ℕ => q.2) := by fun_prop
  have v : C (fun q : ℕ × ℕ => q.1) := by fun_prop
  have g := R.pair (x:=x) v.rel (t.rel.pair (hB.comp t.rel))
  apply R.toTR
  refine R.search (p:=fun i m => p (i,m,B m)) (f:=fun i m => pad (pick (B m)) i) ?_ ?_ ?_ ?_
  · exact hp.compR g
  · exact r.compR g
  · intro i
    have e : ∃ m, i < m ∧ ∀ w ∈ B m, pad w i = y i := by
      by_contra! h
      have a (m) : ∃ w ∈ B m, i < m → pad w i ≠ y i := by
        by_cases hm : i < m
        · obtain ⟨w,hw,t'⟩ := h m hm
          exact ⟨w,hw,fun _ => t'⟩
        · exact ⟨_,hy m,fun c => (hm c).elim⟩
      choose w hw ht using a
      obtain ⟨j,c,d⟩ := ((later i).and ((lim w hw).at i)).exists
      exact ht _ c d
    obtain ⟨m,hm,e⟩ := e
    exact ⟨m,hm,fun w hw => (e _ hw).trans (e _ (pick_mem ⟨_,hy m⟩)).symm⟩
  · intro i m h
    exact (h.2 _ (hy m)).symm.trans (pad_pref h.1)

theorem EC.constOutput (p : Table) {w : ℕ → ℕ} (hw : C w) :
    EC {x | p.eval x = w} := by
  refine EC.of_test (u:=p.bound) (p:=fun z => p.segment z.2 z.1 = pref w z.1)
    (by fun_prop) (by fun_prop) ?_
  intro x
  simp only [Set.mem_setOf_eq, Table.segment_pref _ _ le_rfl]
  exact ⟨fun e n => congrArg (fun y => pref y n) e, pref_unique⟩

def Approx.slice (A : Approx P) (p : Table) (w : RealN) (n : ℕ) :=
  (A.level (max n (p.bound n))).filter (fun v => p.segment v n = pref w n)

theorem Approx.sliceR (A : Approx P) (p : Table) (w : RealN) : R w (A.slice p w) := by
  have c : C (fun z : ℕ × Word => (A.level (max z.1 (p.bound z.1))).filter
      (fun v => p.segment v z.1 = z.2)) := by fun_prop
  exact c.compR ((C.id (X:=ℕ)).rel.pair (R.oracle w).prefR)

theorem Approx.slice_mem (A : Approx P) (p : Table) (hx : x ∈ P) (n : ℕ) :
    pref x (max n (p.bound n)) ∈ A.slice p (p.eval x) n :=
  Finset.mem_filter.mpr ⟨A.path hx _, p.segment_pref _ (le_max_right _ _)⟩

theorem Approx.slice_lim (A : Approx P) (p : Table) {w : RealN} {l : ℕ → Word}
    (hl : ∀ n, l n ∈ A.slice p w n) :
    ∃ x ∈ P, p.eval x = w ∧ Tend (fun n => pad (l n)) x := by
  have h n := Finset.mem_filter.mp (hl n)
  obtain ⟨x,hx,t⟩ := A.compact' (w:=l) (m:=fun n => max n (p.bound n))
    (fun n => (h n).1) (fun _ => le_max_left _ _)
  refine ⟨x,hx,?_,t⟩
  apply pref_unique
  intro k
  obtain ⟨n,hn,a⟩ := ((late k).and ((t.table p) k)).exists
  have e : pref (p.eval (pad (l n))) n = pref w n := by
    rw [← (h n).2, ← p.segment_pref _ (show p.bound n ≤ (l n).length by
      rw [A.len (h n).1]; exact le_max_right _ _),pref_pad]
  exact a.symm.trans (pref_mono e hn)

theorem Approx.inverse (A : Approx P) (p : Table) (hx : x ∈ P)
    (h : ∀ y ∈ P, p.eval y = p.eval x → y = x) : x ≼ₜ p.eval x := by
  have c : C (fun q : ℕ × Finset Word => q.2.image (fun v => v.take q.1)) := by fun_prop
  have r := c.compR ((C.id (X:=ℕ)).rel.pair (A.sliceR p (p.eval x)))
  apply unique_of_finite r
  · intro m
    exact Finset.mem_image.mpr ⟨_, A.slice_mem p hx m,take_pref x (le_max_left _ _)⟩
  · intro l hl
    choose v hv ht using fun n => Finset.mem_image.mp (hl n)
    obtain ⟨y,hy,e,t⟩ := A.slice_lim p hv
    obtain rfl := h y hy e
    intro n
    filter_upwards [late n,t n] with j hj tj
    have a : j ≤ (v j).length := by
      rw [A.len (Finset.mem_filter.mp (hv j)).1]; exact le_max_left _ _
    have b : (v j).take j = l j := ht j
    rw [← b,pref_pad_of_le (by rw [List.length_take,min_eq_left a]; exact hj),
        List.take_take,min_eq_left hj]
    rwa [pref_pad_of_le (hj.trans a)] at tj
end Yates
