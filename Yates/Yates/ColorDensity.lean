import Yates.PathColor

/-!
# Density of prescribed colors

Follow a computable branch long enough that smaller program indices
cannot match it. Split off in the requested interval of its least
program. Each later index threatens only one prefix, and distinct
indices are assigned disjoint intervals, leaving time to avoid them.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

variable {T S : Word → Prop} {u w r : Word} {I J : Type} [D I] [D J]

namespace Tree
open Numbering

theorem Ext.take (h : Ext u w) (e : n ≤ u.length) : w.take n = u.take n := by
  simpa only [List.take_take,min_eq_left e] using congrArg (List.take n) h.2

namespace Reader

variable (L : Reader T) {i j k s a : ℕ}

def Stop (n j : ℕ) (w : Word) :=
  ∀ s, Done j s (L.depth n (j+1)) →
    w.take (L.depth n j) ≠ pref (approx j s) (L.depth n j)

theorem stop_next (d : L.Slot k w) (n : ℕ) :
    ∃ z, Ext w z ∧ L.Slot (k+1) z ∧
      ∀ j, L.base n j = k+1 → L.Stop n j z := by
  by_cases b : ∃ j s, L.base n j = k+1 ∧ Done j s (L.depth n (j+1))
  · obtain ⟨j,s,e,f⟩ := b
    obtain ⟨z,q,u,v⟩ := L.steer k d.1 d.2.2 (approx j s)
    refine ⟨z,q,u,fun i t m g => ?_⟩
    obtain rfl := (L.base_inc n).injective (t.trans e.symm)
    have p := pref_mono (g.agree f) ((L.depth_inc n).monotone (Nat.le_succ i))
    rw [p,depth,t]; exact v
  · obtain ⟨z,q,u,_⟩ := L.steer k d.1 d.2.2 Zero
    exact ⟨z,q,u,fun j t m h => (b ⟨j,m,t,h⟩).elim⟩

theorem evade (d : L.Slot k w) (h : k ≤ m) (n : ℕ) :
    ∃ z, Ext w z ∧ L.Slot m z ∧
      ∀ j, k < L.base n j → L.base n j ≤ m → L.Stop n j z := by
  induction m,h using Nat.le_induction with
  | base => exact ⟨w,.refl _,d,fun _ c t => (c.not_ge t).elim⟩
  | succ m _ ih =>
    obtain ⟨v,b,c,r⟩ := ih
    obtain ⟨z,f,g,t⟩ := L.stop_next c n
    refine ⟨z,b.trans f,g,fun j a h => ?_⟩
    rcases h.eq_or_lt with e|l
    · exact t _ e
    have v := Nat.le_of_lt_succ l
    intro s h
    rw [f.take (n:=L.depth n j) ((L.mono.monotone v).trans c.2.1)]
    exact r _ a v _ h

theorem displace (b : a ≤ L.K n) (u₀ : On y w) (d : L.Slot (L.base n i+a) w)
    (m : ℕ) (h : i ≤ m) :
    ∃ z, T z ∧ Ext w z ∧ L.depth n (m+1) ≤ z.length ∧
      pref (pad z) (L.upto n i a) = pref y (L.upto n i a) ∧
      pref (pad z) (L.upto n i (a+1)) ≠ pref y (L.upto n i (a+1)) ∧
      ∀ j, i < j → j ≤ m → L.Stop n j z := by
  obtain ⟨v,bv,cv,tv⟩ := L.steer _ d.1 d.2.2 y
  have l : L.base n i+a+1 < L.base n (i+1) := by rw [L.next]; omega
  have u := l.le.trans ((L.base_inc n).monotone (Nat.succ_le_succ h))
  obtain ⟨z,q,f,g⟩ := L.evade cv u n
  have e := bv.trans q
  refine ⟨z,f.1,e,f.2.1,?_,?_,fun j l' h' => g _ (l.trans_le ((L.base_inc n).monotone l'))
    ((L.base_inc n).monotone (h'.trans (Nat.le_succ _)))⟩
  · have t : On (pad z) z := pref_pad _
    have y := t.restrict e
    exact pref_mono (Eq.trans y u₀.symm) d.2.1
  · have a : L.upto n i (a+1) ≤ v.length := cv.2.1
    rw [pref_pad_of_le (a.trans q.1),q.take a]
    exact tv

theorem select (b : a ≤ L.K n) (p : Index i y)
    (min : ∀ j < i, ∀ s, Done j s (L.depth n j) →
      pref (approx j s) (L.depth n j) ≠ pref y (L.depth n j))
    (t : Done i s (L.depth n (i+1)))
    (len : L.depth n (Nat.pair i s+1) ≤ w.length)
    (eq : pref (pad w) (L.upto n i a) = pref y (L.upto n i a))
    (ne : pref (pad w) (L.upto n i (a+1)) ≠ pref y (L.upto n i (a+1)))
    (late : ∀ j, i < j → j ≤ Nat.pair i s → L.Stop n j w) :
    ∃ r, L.Win n r a w := by
  have start : pref (pad w) (L.depth n i) = pref y (L.depth n i) :=
    pref_mono eq (L.mono.monotone (Nat.le_add_right _ _))
  have ok : L.Works n (Nat.pair i s) (pad w) := by
    unfold Works Runs
    rw [L.agree_zero,Nat.unpair_pair]
    exact ⟨t,start.trans (pref_mono (p.matching t).symm ((L.depth_inc n).monotone
      (Nat.le_succ _)))⟩
  have e : ∃ r, L.Works n r (pad w) := ⟨_,ok⟩
  let r := Nat.find e
  have hr : L.First n r (pad w) := ⟨Nat.find_spec e,fun _ v => Nat.find_min e v⟩
  have bound : r ≤ Nat.pair i s := Nat.find_min' e ok
  have u : L.depth n (r+1) ≤ w.length :=
    ((L.depth_inc _).monotone (Nat.succ_le_succ bound)).trans len
  have run := hr.1.1
  have match₀ := L.agree_zero.mp hr.1.2
  unfold Runs at run
  have h : r.unpair.1 = i := by
    rcases lt_trichotomy r.unpair.1 i with l|l|l
    · have v : Done r.unpair.1 r.unpair.2 (L.depth n r.unpair.1) := by
        intro k hk
        exact run _ (hk.trans ((L.depth_inc _) (Nat.lt_succ_self _)))
      exact (min _ l _ v (match₀.symm.trans (pref_mono start ((L.depth_inc n).monotone l.le)))).elim
    · exact l
    · have a := (Nat.unpair_left_le r).trans bound
      have c := late _ l a _ run
      rw [pref_pad_of_le (((L.depth_inc _).monotone (a.trans (Nat.le_succ _))).trans len)] at match₀
      exact (c match₀).elim
  rw [h] at run
  have g := p.matching run
  have v := L.within b i
  refine ⟨r,u,hr,L.color_eq b ?_ ?_⟩
  · unfold Agrees
    rw [h]
    exact eq.trans (pref_mono g.symm (((L.upto_mono n i) (Nat.lt_succ_self a)).trans v).le)
  · unfold Agrees
    rw [h,pref_mono g v.le]
    exact ne

theorem dense (t : R x T) (all : ∀ y, y ≼ₜ x → Branch T y → C y)
    {f : RealN} (b : ∀ n, f n ≤ L.K n) (hu : T u) (l : ℕ) :
    ∃ w n r, T w ∧ Ext u w ∧ u.length < w.length ∧ l ≤ n ∧ L.Win n r (f n) w := by
  obtain ⟨y,yx,h,hy,d⟩ := L.trace t hu
  obtain ⟨i,k,idx,min⟩ := Numbering.least (all _ yx h)
  let n := max l (max (u.length+1) k)
  have a : u.length < n := by unfold n; omega
  have g : n ≤ L.base n i + f n := (L.start _ _).trans (Nat.le_add_right _ _)
  obtain ⟨p,hp,bp⟩ := d _ (a.trans_le g)
  obtain ⟨s,hs⟩ := idx.halt (L.depth n (i+1))
  obtain ⟨z,hz,e,len,q,c,v⟩ := L.displace (b n) hp bp _ (Nat.left_le_pair i s)
  have r := L.select (b n) idx (fun j hj =>
    min j hj _ ((by unfold n; omega : k ≤ n).trans (L.least_depth n j))) hs len q c v
  obtain ⟨m,hm⟩ := r
  have pl : u.length < p.length :=
    ((a.trans_le g).trans_le (L.mono.id_le _)).trans_le bp.2.1
  exact ⟨_,n,m,hz,(hy.by_len hp pl.le).trans e,pl.trans_le e.1,le_max_left _ _,hm⟩

def Good (f : RealN) (a : ℕ × Word) (b : Word × ℕ × ℕ) :=
  T a.2 → T b.1 ∧ Ext a.2 b.1 ∧ a.2.length < b.1.length ∧ a.1 ≤ b.2.1 ∧
    L.Win b.2.1 b.2.2 (f b.2.1) b.1

theorem goodR (t : R x T) {f : RealN} (g : f ≼ₜ x) :
    R x fun z : (ℕ × Word) × Word × ℕ × ℕ => L.Good f z.1 z.2 := by
  have c : C fun z : ((ℕ × Word) × Word × ℕ × ℕ) × ℕ =>
      Ext z.1.1.2 z.1.2.1 ∧ z.1.1.2.length < z.1.2.1.length ∧ z.1.1.1 ≤ z.1.2.2.1 ∧
      L.Win z.1.2.2.1 z.1.2.2.2 z.2 z.1.2.1 := by fun_prop
  have d : C fun z : (ℕ × Word) × Word × ℕ × ℕ => z.2.2.1 := by fun_prop
  have a : C fun z : (ℕ × Word) × Word × ℕ × ℕ => z.1.2 := by fun_prop
  have b : C fun z : (ℕ × Word) × Word × ℕ × ℕ => z.2.1 := by fun_prop
  have r := c.compR (C.id.rel.pair (((R.oracle f).trans g).comp d.rel))
  exact (t.comp a.rel).implies ((t.comp b.rel).and r)

theorem guess_often (p : Perfect T) (t : R x T)
    (all : ∀ y, y ≼ₜ x → Branch T y → C y)
    {f : RealN} (g : f ≼ₜ x) (b : ∀ n, f n ≤ L.K n) :
    ∃ q : ℕ → ℕ, C q ∧ ∀ l, ∃ n ≥ l, q n = f n := by
  have e (a) : ∃ z, L.Good f a z := by
    by_cases hu : T a.2
    · obtain ⟨w,n,r,k⟩ := L.dense t all b hu a.1
      exact ⟨(w,n,r),fun _ => k⟩
    · exact ⟨([],0,0),fun u => (hu u).elim⟩
  obtain ⟨G,u,z⟩ := R.choose (p:=L.Good f) (L.goodR t g) e
  obtain ⟨w,hw⟩ := p.nonempty
  let step := fun i v => (G (i,v)).1
  let l := loop w step
  have a : Chain T l := chain_of hw (f:=step) fun i v t =>
    ⟨(z (i,v) t).1,(z (i,v) t).2.1,(z (i,v) t).2.2.1⟩
  have c : C fun z : Word × ℕ × ℕ => z.1 := by fun_prop
  have d : R x l := loopR (f:=step) (c.compR u) w
  obtain ⟨q,r,k⟩ := L.total (all _ (limit_tr d) a.branch)
  refine ⟨q,r,fun i => ?_⟩
  have v := (z (i,l i) (a.mem i)).2.2.2
  exact ⟨_,v.1,k _ _ _ _ v.2 (a.on (i+1))⟩

end Reader
end Tree

/-- In the constructed degree every computable-in-x perfect tree
has a branch of degree exactly that of x. -/
theorem Target.branch (h : Target x) (p : Tree.Perfect T) (t : Tree.deg T ≤ degree x) :
    ∃ y, Tree.Branch T y ∧ degree y = degree x := by
  by_contra! neg
  have all (y) (e : y ≼ₜ x) (r : Tree.Branch T y) : C y := by
    apply TR.bottom_iff.mp
    exact (h.minimal.2 y e).resolve_right
      (fun b => neg y r (le_antisymm (degree_le.mpr e) (degree_le.mpr b)))
  obtain ⟨f,u,d⟩ := h.avoidance
  obtain ⟨K,c,b⟩ := h.hyperimmuneFree f (degree_le.mpr u)
  obtain ⟨S⟩ := p.schedule (Tree.red.mp t) h.hyperimmuneFree
  have q : C K := by unfold C; exact c
  let L : Tree.Reader T := ⟨S,K,q⟩
  obtain ⟨g,r,a⟩ := L.guess_often p (Tree.red.mp t) all u b
  obtain ⟨N,j⟩ := d (tot g) (Partrec.nat_iff.mp r.toComp)
  obtain ⟨n,t,e⟩ := a (N+1)
  exact j n t (by simp [tot,e])

theorem Target.not_perfectly_cone_avoiding (h : Target x) :
    ¬ Tree.PerfectlyConeAvoiding (degree x) := by
  rintro ⟨T,p,l,v⟩
  obtain ⟨y,r,e⟩ := h.branch p l
  exact v y r e.ge

/-- A single counterexample to the tree dichotomy and to the
equivalence of cupping and perfect cone avoidance. -/
theorem tree_counterexample :
    ∃ a : Degree, IsAtom a ∧ Cupping a ∧ ¬Tree.TreeBasis a ∧ ¬Tree.PerfectlyConeAvoiding a := by
  obtain ⟨x,h⟩ := exists_target
  exact ⟨_,degree_atom.mpr h.minimal,h.cupping,h.not_basis,h.not_perfectly_cone_avoiding⟩

end Yates
