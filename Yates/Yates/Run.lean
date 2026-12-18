import Yates.StepTests

/-!
# Running the construction and reading it back

We fix the *same* effective selection function in both computations.
For the reverse computation the current stage locates the bit, before
the next stage needs to be known.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR J₁ J₂ dList dFinset Pull.dPull Bl.dBl
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
attribute [local irreducible] GuideCode.club Full.eval Full.tt
open GuideCode

theorem ttBelow_of_universal (h : ∀ e, Settled (progAt e) x) : TTBelow x := by
  intro y hy
  obtain ⟨e,he⟩ := universal hy
  rcases h e with ⟨i,hi⟩|⟨b,hb,t⟩
  · obtain ⟨k,hk⟩ := he i
    rw [hi] at hk
    contradiction
  · refine ⟨⟨b,fun q => ans (progAt e) q.1 q.2 - 1,hb,by fun_prop⟩,?_⟩
    funext i
    change ans (progAt e) i (pref x (b i)) - 1 = _
    simp [he.sound (t i)]

namespace Stage
variable {f : ℕ → Stage} {q : ℕ → Table}

theorem named_target (seq : ∀ j, Transition progAt (q j) j (f j) (f (j+1)))
    (all : Function.Surjective q)
    (st : ∀ j, ∀ x ∈ (f (j+1)).P, Settled (progAt j) x)
    (tt : ∀ j, ∀ x ∈ (f (j+1)).P, Handles (q j).bits x) :
    ∃ x, (∀ j, x ∈ (f j).P) ∧ Target x := by
  have sub : Antitone fun j => (f j).P := antitone_nat_of_succ_le fun j => (seq j).sub
  obtain ⟨x,hx⟩ := EC.nested (P:=fun j => (f j).P)
    (fun j => (f j).D.ec) sub (fun j => (f j).D.nonempty)
    (s:=widths) (fun _ h => ((f 0).D.legal _ h).1)
  have l := (f 0).D.legal _ (hx 0)
  refine ⟨x,hx,l,?_,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨i,t⟩ := universal ((marks_tr x).trans h)
    exact (seq i).no_zero (hx _) le_rfl t
  · exact ttBelow_of_universal (fun i => st i x (hx _))
  · intro e
    obtain ⟨i,rfl⟩ := all e
    exact tt _ _ (hx _)
  · intro e
    obtain ⟨i,rfl⟩ := all e
    exact (seq i).recover _ (hx _)
  · intro y hy xy
    obtain ⟨i,t⟩ := universal ((marks_tr x).trans xy)
    obtain ⟨k,_,eq⟩ := fixed_guide seq hx hy t
    have a := hy.follow_route l.1
    rw [eq] at a
    rw [← a]
    exact follow_tr (TR.refl _) (Table.tr _ _)

end Stage

namespace Construction
variable {d : RealN}

def step (j : ℕ) (s : StageCode) (k : ℕ) : StepData :=
  StepData.selection.choose (j,s,parse j,k)

def stageAt (d : RealN) : ℕ → StageCode :=
  loop startCode fun j s => (step j s (d j)).1

def action (d : RealN) (j : ℕ) := step j (stageAt d j) (d j)

def Stages (d : RealN) (j : ℕ) := (stageAt d j).stage

def InAll (d x : RealN) := ∀ j, x ∈ (Stages d j).P

theorem correct (d : RealN) (j : ℕ) :
    StepData.Checks (j,stageAt d j,parse j,d j) (action d j) :=
  StepData.selection.choose_spec.2 _

theorem transition (d : RealN) (j : ℕ) :
    Stage.Transition progAt (listTT j) j (Stages d j) (Stages d (j+1)) :=
  (correct d j).1.transition

theorem outcome (d : RealN) : ∃ x, InAll d x ∧ Target x :=
  Stage.named_target (transition d) listTT_onto
    (fun j _ h => (correct d j).2.2.1.settled h)
    (fun j _ h => (correct d j).2.2.2.handles (D:=(Stages d (j+1)).D) h)

theorem stepE (h : J₂ ≼ₜ x) :
    E x fun z : ℕ × StageCode × ℕ => step z.1 z.2.1 z.2.2 := by
  have p : E x (parse (A:=Full)) := Presented.eff.trans h
  exact (StepData.selection.choose_spec.1.trans h).comp
    (E.id.fst.pair (E.id.snd.fst.pair ((p.comp E.id.fst).pair E.id.snd.snd)))

theorem runE (h : J₂ ≼ₜ d) : E d (stageAt d) := by
  have a : E d fun z : ℕ × StageCode => (z.1,z.2,d z.1) :=
    E.id.fst.pair (E.id.snd.pair ((TR.refl d).eff.comp E.id.fst))
  exact E.iter (f:=fun j s => (step j s (d j)).1) ((stepE h).comp a).fst startCode

theorem actionE (h : J₂ ≼ₜ d) : E d (action d) :=
  (stepE h).comp (E.id.pair ((runE h).pair (TR.refl d).eff))

theorem totality_tr (h : J₂ ≼ₜ d) (u : InAll d x) : totality x ≼ₜ d := by
  have a := (actionE h).snd.snd.snd.fst.fst
  have c := E.number.comp (a.eq (E.const 0))
  apply E.tr
  refine c.of_eq (fun j => ?_)
  exact congrArg num (propext ((correct d j).2.2.1.total (u (j+1))).symm)

def bit (x : RealN) (s : StageCode) := mark (x s.bitPlace)

theorem bit_correct (b : Binary d) (u : InAll d x) (j : ℕ) :
    bit x (stageAt d j) = d j :=
  ((correct d j).2.1 x (u (j+1))).trans (Nat.mod_eq_of_lt (b j))

def replay (x : RealN) : ℕ → StageCode :=
  loop startCode fun j s => (step j s (bit x s)).1

theorem replay_eq (b : Binary d) (u : InAll d x) (j : ℕ) : replay x j = stageAt d j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (step j (replay x j) (bit x (replay x j))).1 = (step j (stageAt d j) (d j)).1
    rw [ih,bit_correct b u]

theorem bitE (hx : x ≼ₜ y) (h : J₂ ≼ₜ y) : E y (bit x) :=
  (C.markC.eff).comp (hx.eff.comp (StageCode.bitE.raise.trans h))

theorem replayE (hx : x ≼ₜ y) (h : J₂ ≼ₜ y) : E y (replay x) := by
  have a : E y fun z : ℕ × StageCode => (z.1,z.2,bit x z.2) :=
    E.id.fst.pair (E.id.snd.pair ((bitE hx h).comp E.id.snd))
  exact E.iter (f:=fun j s => (step j s (bit x s)).1) ((stepE h).comp a).fst startCode

theorem read_back (b : Binary d) (u : InAll d x) (hx : x ≼ₜ y) (h : J₂ ≼ₜ y) : d ≼ₜ y :=
  (((bitE hx h).comp (replayE hx h)).of_eq fun j => by rw [replay_eq b u,bit_correct b u]).tr

end Construction

/-- The jump as an operation on ordinary degrees. -/
def degreeJump (a : Degree) := degree (jump (degree_surjective a).choose)

theorem degreeJump_eq (x : RealN) : degreeJump (degree x) = degree (jump x) := by
  have e := (degree_surjective (degree x)).choose_spec
  exact le_antisymm (degree_le.mpr (jump_mono (degree_le.mp e.le)))
    (degree_le.mpr (jump_mono (degree_le.mp e.ge)))

theorem degreeJump_mono : Monotone degreeJump := by
  intro a b h
  obtain ⟨x,rfl⟩ := degree_surjective a
  obtain ⟨y,rfl⟩ := degree_surjective b
  rw [degreeJump_eq,degreeJump_eq]
  exact degree_le.mpr (jump_mono (degree_le.mp h))

theorem degreeJump_strict (a : Degree) : a < degreeJump a := by
  obtain ⟨x,rfl⟩ := degree_surjective a
  rw [degreeJump_eq]
  exact degree_lt.mpr (jump_strict x)

theorem double_zero : degreeJump (degreeJump ⊥) = degree J₂ := by
  rw [← degree_zero,degreeJump_eq,degreeJump_eq,J₂,J₁]

theorem double_bound (a : Degree) :
    a ⊔ degree J₂ ≤ degreeJump (degreeJump a) := by
  apply sup_le
  · exact ((degreeJump_strict a).trans (degreeJump_strict _)).le
  rw [← double_zero]
  exact degreeJump_mono (degreeJump_mono bot_le)

open Construction in
/-- Exact jump control. The lower bound on the join is obtained by reading
the construction back. The upper bound on the jump uses totality. -/
theorem jump_control (d : Degree) (b : degree J₂ ≤ d) :
    ∃ x, Target x ∧ degreeJump (degreeJump (degree x)) = d ∧ degree x ⊔ degree J₂ = d := by
  obtain ⟨A,rfl⟩ := setDegree_surjective d
  rw [setDegree_eq] at b ⊢
  obtain ⟨x,h,t⟩ := outcome (chi A)
  have upper : degreeJump (degreeJump (degree x)) ≤ degree (chi A) := by
    rw [degreeJump_eq,degreeJump_eq,double_eq_totality]
    exact degree_le.mpr (totality_tr (degree_le.mp b) h)
  have lower : degree (chi A) ≤ degree x ⊔ degree J₂ := by
    rw [← degree_pair]
    have r := pairReal_le.mp (TR.refl (pairReal x J₂))
    exact degree_le.mpr (read_back (chi_binary A) h r.1 r.2)
  have mid := double_bound (degree x)
  exact ⟨x,t,le_antisymm upper (lower.trans mid),le_antisymm (mid.trans upper) lower⟩

theorem low₂_target :
    ∃ x, Target x ∧ degree (jump (jump x)) = degree J₂ := by
  obtain ⟨x,t,h,_⟩ := jump_control (degree J₂) le_rfl
  rw [degreeJump_eq,degreeJump_eq] at h
  exact ⟨x,t,h⟩

end Yates
