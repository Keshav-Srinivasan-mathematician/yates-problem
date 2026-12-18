import Yates.Activate

/-!
# Construction by nested conditions

Stages and extraction of the final assignment. The two remaining
density statements are parameters of the assembly theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset Pull.dPull Bl.dBl

structure Stage where
  a : Club
  D : Cond a
  len : ℕ
  sep : ∀ x ∈ D.P, a.Separate x len
  code : ∀ i < a.size, ∀ x ∈ D.P, x ≼ₜ follow x ((a.dir i).eval x)

namespace Stage

def init : Stage where
  a := Club.nil
  D := Start.initial
  len := 0
  sep _ _ i h := (Nat.not_lt_zero i h).elim
  code i h := (Nat.not_lt_zero i h).elim

def reduce (S : Stage) (D : Cond S.a) (e : D.P ⊆ S.D.P) : Stage :=
  ⟨S.a,D,S.len, fun _ h => S.sep _ (e h),fun _ hi _ h => S.code _ hi _ (e h)⟩

def P (S : Stage) := S.D.P

/-- Separation of the enlarged list is arranged before the marker.
The marker only grants exceptions to members of the old list. -/
structure Transition (F : Listing) (p : Table) (j : ℕ) (S T : Stage) : Prop where
  sub : T.P ⊆ S.P
  keep : S.a.Extends T.a
  growth : S.len ≤ T.len
  length : j ≤ T.len
  recover : ∀ x ∈ T.P, x ≼ₜ follow x (p.bits.eval x)
  marker : ∃ r ≥ j, S.a.Seen r T.len ∧ ∀ x ∈ T.P, Blocked F S.a r x

variable {S T : Stage} {F : Listing} {p : Table} {i j n : ℕ} {x y : RealN}

theorem mark (D : Cond S.a) (F : Listing) (l j : ℕ) :
    ∃ E : Cond S.a, E.P ⊆ D.P ∧ ∃ r ≥ j, S.a.Seen r l ∧ ∀ x ∈ E.P, Blocked F S.a r x := by
  obtain ⟨n,h⟩ := S.a.seen_soon l
  obtain ⟨r,b,q,t⟩ := D.grid.plentiful (max n j)
  obtain ⟨E,u,e⟩ := D.marker F (r:=r) ⟨q,t⟩
  exact ⟨_,u,r,by omega,h.mono (by omega),e⟩

theorem transition (S : Stage) (F : Listing) (p : Table) (j : ℕ) :
    ∃ T, Transition F p j S T := by
  obtain ⟨D,d,c⟩ := S.D.compare p S.a.size
  rcases c with ⟨i,hi,e⟩|⟨n,q⟩
  · let l := max S.len j
    obtain ⟨E,u,m⟩ := mark (S:=S) D F l j
    have h : E.P ⊆ S.P := u.trans d
    let T : Stage := ⟨S.a,E,l,fun x a => (S.sep _ (h a)).mono (le_max_left _ _),
        fun i hi _ a => S.code i hi _ (h a)⟩
    refine ⟨T,h,Club.Extends.refl _,le_max_left _ _,le_max_right _ _,?_,m⟩
    intro x hx; rw [e _ (u hx)]; exact S.code i hi x (h hx)
  · let l := max (max S.len n) j
    obtain ⟨E,u,r,t,v,m⟩ := mark (S:=S) D F l j
    have b : S.len ≤ l := by unfold l; omega
    have e : j ≤ l := le_max_right _ _
    have a : n ≤ l := by unfold l; omega
    have sep (x) (h : x ∈ E.P) : (S.a.add p l).Separate x l :=
      (S.sep _ (d (u h))).add (fun i hi => q i hi x (u h)) b a
    obtain ⟨C,h,z⟩ := E.activate sep
    have c : C.P ⊆ S.P := (h.trans u).trans d
    have code : ∀ i < (S.a.add p l).size, ∀ x ∈ C.P,
        x ≼ₜ follow x (((S.a.add p l).dir i).eval x) := by
      intro i hi x hx
      rw [Club.size_add] at hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
      · rw [Club.dir_add]; exact z _ hx
      · rw [Club.dir_old hi]; exact S.code i hi _ (c hx)
    let T : Stage := ⟨_,C,l,fun _ hx => sep _ (h hx),code⟩
    exact ⟨T,c,Club.Extends.add _ _ _,b,e,z,r,t,v,fun _ hx => m _ (h hx)⟩

theorem Transition.pull {D : Cond S.a} (h : D.P ⊆ S.P)
    (e : Transition F p j (S.reduce D h) T) : Transition F p j S T :=
  ⟨e.sub.trans h,e.keep,e.growth,e.length,e.recover,e.marker⟩

theorem Transition.no_zero (e : Transition F p j S T) (hx : x ∈ T.P)
    (hi : i ≤ j) : ¬ Computes (F i) Zero (marks x) := by
  obtain ⟨_,h,_,m⟩ := e.marker
  exact no_predict (m _ hx) (hi.trans h)

theorem Transition.track (e : Transition F p j S T) (hx : x ∈ T.P)
    (hy : Path x y) (hi : i ≤ j) (t : Computes (F i) y (marks x)) :
    ∃ k < S.a.size, pref (route x y) T.len = pref ((S.a.dir k).eval x) T.len := by
  obtain ⟨r,n,g,m⟩ := e.marker
  obtain ⟨k,w⟩ := must_special (m _ hx) (hi.trans n) hy t
  exact ⟨k,w.1,w.track (T.D.legal _ hx).1 hy g⟩

variable {f : ℕ → Stage} {q : ℕ → Table}

theorem fixed_guide (seq : ∀ j, Transition F (q j) j (f j) (f (j+1)))
    (hx : ∀ j, x ∈ (f j).P) (hy : Path x y)
    (e : Computes (F i) y (marks x)) :
    ∃ k < (f i).a.size, route x y = ((f i).a.dir k).eval x := by
  obtain ⟨k,hk,b⟩ := (seq i).track (hx _) hy le_rfl e
  have step (n : ℕ) (hn : i ≤ n) : k < (f n).a.size ∧ (f n).a.dir k = (f i).a.dir k ∧
      pref (route x y) (f (n+1)).len = pref (((f n).a.dir k).eval x) (f (n+1)).len := by
    induction n,hn using Nat.le_induction with
    | base => exact ⟨hk,rfl,b⟩
    | succ j h ih =>
      obtain ⟨a,c,d⟩ := ih
      have s := seq j
      have p := seq (j+1)
      have ks := lt_of_lt_of_le a s.keep.size
      have g := s.keep.dir _ a
      obtain ⟨l,u,z⟩ := p.track (hx _) hy (by omega : i ≤ j+1) e
      have r : k = l := by
        by_contra w
        apply (f (j+1)).sep _ (hx _) k ks l u w
        rw [g,← d]; exact pref_mono z p.growth
      exact ⟨ks,g.trans c,r.symm ▸ z⟩
  refine ⟨k,hk,pref_unique fun n => ?_⟩
  have a := step (max i n) (le_max_left _ _)
  have r := pref_mono a.2.2 ((le_max_right i n).trans (seq _).length)
  rwa [a.2.1] at r

theorem chain_target (seq : ∀ j, Transition F (q j) j (f j) (f (j+1)))
    (sur : Function.Surjective F) (all : Function.Surjective q)
    (st : ∀ j, ∀ x ∈ (f (j+1)).P, Settled (F j) x)
    (tt : ∀ j, ∀ x ∈ (f (j+1)).P, Handles (q j).bits x) :
    ∃ x, Target x := by
  have sub : Antitone fun j => (f j).P := antitone_nat_of_succ_le fun j => (seq j).sub
  obtain ⟨x,hx⟩ := EC.nested (P:=fun j => (f j).P)
    (fun j => (f j).D.ec) sub (fun j => (f j).D.nonempty)
    (s:=widths) (fun _ h => ((f 0).D.legal _ h).1)
  have l := (f 0).D.legal _ (hx 0)
  refine ⟨x,l,?_,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨u,t⟩ := ((marks_tr x).trans h).program
    obtain ⟨i,rfl⟩ := sur u
    exact (seq i).no_zero (hx _) le_rfl t
  · apply ttBelow_of_settled
    intro e
    obtain ⟨i,rfl⟩ := sur e
    exact st _ _ (hx _)
  · intro e
    obtain ⟨i,rfl⟩ := all e
    exact tt _ _ (hx _)
  · intro e
    obtain ⟨i,rfl⟩ := all e
    exact (seq i).recover _ (hx _)
  · intro y hy xy
    obtain ⟨u,t⟩ := ((marks_tr x).trans xy).program
    obtain ⟨i,rfl⟩ := sur u
    obtain ⟨k,_,eq⟩ := fixed_guide seq hx hy t
    have a := hy.follow_route l.1
    rw [eq] at a
    rw [← a]
    exact follow_tr (TR.refl _) (Table.tr _ _)

end Stage

def Bounding := ∀ {a : Club} (D : Cond a) (e : Prog),
  ∃ E : Cond a, E.P ⊆ D.P ∧ ∀ x ∈ E.P, Settled e x

def Separation := ∀ {a : Club} (D : Cond a) (p : Table),
  ∃ E : Cond a, E.P ⊆ D.P ∧ ∀ x ∈ E.P, Handles p.bits x

theorem assembly (bound : Bounding) (sep : Separation) : ∃ x, Target x := by
  obtain ⟨F,sur⟩ := exists_surjective_nat Prog
  obtain ⟨q,all⟩ := exists_surjective_nat Table
  have one (j : ℕ) (S : Stage) : ∃ T, Stage.Transition F (q j) j S T ∧
      (∀ x ∈ T.P, Settled (F j) x) ∧ ∀ x ∈ T.P, Handles (q j).bits x := by
    obtain ⟨D,h,e⟩ := bound S.D (F j)
    obtain ⟨E,k,v⟩ := sep D (q j)
    have b : E.P ⊆ S.P := k.trans h
    obtain ⟨T,t⟩ := (S.reduce E b).transition F (q j) j
    exact ⟨T,Stage.Transition.pull b t,fun _ g => e _ (k (t.sub g)),fun _ g => v _ (t.sub g)⟩
  choose g h using one
  let f := loop Stage.init g
  exact Stage.chain_target (f:=f) (fun i => (h i (f i)).1) sur all
    (fun i => (h i (f i)).2.1) (fun i => (h i (f i)).2.2)

end Yates
