import Yates.PathTests

/-!
# A presentation of stages

A name records closed-class, guide, grid and decoder indices. Correctness
is decidable in the second jump. Every stage used below has such a name.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR J₁ J₂ dList dFinset Pull.dPull Bl.dBl
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
  {I A : Type} [Named I] [Named A]
  {X Y Z : Type} [D X] [D Y] [D Z]
attribute [local irreducible] GuideCode.club Full.eval Full.tt
open GuideCode
open ClassCode

abbrev Frame := ℕ × ℕ × GuideCode × GridCode × Full

namespace Frame

def Valid (s : Frame) :=
  GridCode.Valid (club s.2.2.1) s.2.2.2.1 ∧
  GridCode.Meets (club s.2.2.1) s.2.2.2.1 s.1 ∧
  GridCode.Obedient s.2.2.2.1 s.1 ∧
  (∀ x ∈ body s.1, Legal x) ∧
  (∀ x ∈ body s.1, (club s.2.2.1).Separate x s.2.1) ∧
  Recovers (club s.2.2.1) (body s.1) s.2.2.2.2.eval

theorem validE : E J₂ Valid := by
  unfold Valid
  exact E.and (GridCode.validE (by fun_prop) (by fun_prop)) <| E.and
    (GridCode.meetsE (by fun_prop) (by fun_prop) (by fun_prop)) <| E.and
    (GridCode.obeyE (by fun_prop) (by fun_prop)) <| E.and (legalE (by fun_prop)) <| E.and
    (sepE (by fun_prop) (by fun_prop) (by fun_prop))
    (recoversE (by fun_prop) (by fun_prop) (by fun_prop))

end Frame

abbrev StageCode := Subtype Frame.Valid

namespace StageCode

def stage (s : StageCode) : Stage where
  a := club s.val.2.2.1
  D := ⟨GridCode.decode s.property.1,body s.val.1,closed _,s.property.2.2.2.1,
    (GridCode.obey_iff s.property.1).mp s.property.2.2.1,
    (GridCode.meets_iff s.property.1).mp s.property.2.1⟩
  len := s.val.2.1
  sep := s.property.2.2.2.2.1
  code _ hi _ h := s.property.2.2.2.2.2.tr (Full.evalC _) hi h

def bitPlace (s : StageCode) := GridCode.free s.val.2.2.2.1 0

theorem bitFree (s : StageCode) : s.stage.D.grid.Free s.bitPlace :=
  (s.property.1.2.2 0).2

@[fun_prop] theorem bitE : E J₁ bitPlace := by unfold bitPlace; fun_prop

end StageCode

def Prepared (S : Stage) :=
  UniformClub S.a ∧ ∃ f : ℕ × ℕ → ℕ, C f ∧ Recovers S.a S.P f

theorem Prepared.init : Prepared Stage.init :=
  ⟨UniformClub.nil,fun _ => 0,C.const _,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Prepared.index {S : Stage} (h : Prepared S) : ∃ s : StageCode, s.stage = S := by
  rcases S with ⟨a,D,l,sep,code⟩
  obtain ⟨u,f,c,r⟩ := h
  change UniformClub a at u
  obtain ⟨g,rfl⟩ := u.index
  obtain ⟨e,v⟩ := exhaustive D.ec (fun _ h => (D.legal _ h).1)
  obtain ⟨q,d,t⟩ := GridCode.index D.grid
  obtain ⟨p,b⟩ := Full.complete c
  rcases D with ⟨A,P,cl,leg,ob,room⟩
  change body e = P at v
  change GridCode.decode d = A at t
  subst P A
  have w : Frame.Valid (e,l,g,q,p) := by
    refine ⟨d,(GridCode.meets_iff d).mpr room,(GridCode.obey_iff d).mpr ob,leg,sep,?_⟩
    change Recovers (club g) (body e) p.eval
    rw [b]
    exact r
  exact ⟨⟨_,w⟩,rfl⟩

def startCode := Classical.choose Prepared.init.index

theorem start_eq : startCode.stage = Stage.init := Classical.choose_spec Prepared.init.index

instance : Presented StageCode := pSub Frame.validE startCode

theorem StageCode.prepared (s : StageCode) : Prepared s.stage := by
  let d := s.val.2.2.1
  have u : UniformClub (club d) := by
    unfold club
    refine ⟨Full.evalC _,?_,?_⟩
    · dsimp only [GuideCode.read]; fun_prop
    · dsimp only [GuideCode.read]; fun_prop
  exact ⟨u,_,Full.evalC _,s.property.2.2.2.2.2⟩

theorem Prepared.reduce {S : Stage} (h : Prepared S) (D : Cond S.a) (b : D.P ⊆ S.P) :
    Prepared (S.reduce D b) := by
  obtain ⟨u,f,c,r⟩ := h
  exact ⟨u,f,c,fun x p => r x (b p)⟩

end Yates
