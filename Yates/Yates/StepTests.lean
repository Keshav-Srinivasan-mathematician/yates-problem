import Yates.CheckWitnesses

/-!
# Checking a transition

A marker, a guide index for the current table, and the two uniform
witnesses suffice to check a transition between named stages.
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

namespace ClassCode
variable {a j r : I → ℕ} {q : I → Full} {g : I → GuideCode}

@[fun_prop] theorem zeroE {v0 : I → ℕ}
    (h0 : E J₁ v0) :
    E J₁ fun i => pref Zero (v0 i) := by
  have c : C fun z : ℕ => pref Zero z := by unfold Zero; fun_prop
  exact c.eff.comp h0

attribute [local irreducible] mark
@[fun_prop] theorem readMarkE {v0 : I → Word} {v1 : I → ℕ}
    (h0 : E J₁ v0) (h1 : E J₁ v1) :
    E J₁ fun i => mark (pad (v0 i) (v1 i)) := by
  have c : C fun z : Word × ℕ => mark (pad z.1 z.2) := by fun_prop
  exact c.eff.comp (h0.pair h1)

@[fun_prop] theorem avoidE {u : I → Word} (hg : E J₁ g) (hr : E J₁ r) (hu : E J₁ u) :
    E J₁ fun i => Avoid progAt (club (g i)) (r i) (u i) := by
  change E J₁ fun i => AllLT (r i+1) fun k =>
    ans (progAt k) (r i) (pref Zero (u i).length) ≠ mark (pad (u i) (r i))+1 ∧
    All (V (u i)) fun v => IfP ((club (g i)).Ordinary ((u i).take (r i)) (v.take (r i)))
      (ans (progAt k) (r i) v ≠ mark (pad (u i) (r i))+1)
  fun_prop

theorem blockedE (hg : E J₁ g) (hr : E J₁ r) (ha : E J₁ a) :
    E J₂ fun i => ∀ x ∈ body (a i), Blocked progAt (club (g i)) (r i) x := by
  unfold Blocked
  refine on_paths (u:=fun _ j => j)
    (fun i j w => IfP (r i < j) (Avoid progAt (club (g i)) (r i) w))
    (fun _ _ _ => Iff.rfl) ha ?_ ?_ <;> fun_prop

theorem matchE (hg : E J₁ g) (hj : E J₁ j) (hq : E J₁ q) (ha : E J₁ a) :
    E J₂ fun i => ∀ x ∈ body (a i), (q i).tt.bits.eval x =
      ((club (g i)).dir (j i)).eval x := by
  let d (i : I) := (club (g i)).dir (j i)
  let n (i : I) (k : ℕ) := max ((q i).tt.bound k) ((d i).bound k)
  let f (i : I) (k : ℕ) (w : Word) := (q i).tt.bits.segment w k = (d i).segment w k
  have h : E J₂ fun i => ∀ x ∈ body (a i), ∀ k,
      pref ((q i).tt.bits.eval x) k = pref ((d i).eval x) k := by
    refine on_paths (u:=n) f ?_ ha (by unfold n d; fun_prop) (by unfold f d; fun_prop)
    intro i k x
    have u : (q i).tt.bits.bound k ≤ n i k := le_max_left ((q i).tt.bound k) _
    have v : (d i).bound k ≤ n i k := le_max_right _ _
    unfold f
    rw [Table.segment_pref _ _ u,Table.segment_pref _ _ v]
  exact h.of_eq fun _ => propext
    ⟨fun t x b => pref_unique (t x b),fun t x b k => congrArg (fun y => pref y k) (t x b)⟩

theorem markedE (ha : E J₁ a) (hr : E J₁ r) (hj : E J₁ j) :
    E J₂ fun i => ∀ x ∈ body (a i), mark (x (r i)) = j i % 2 := by
  have h : E J₂ fun i => ∀ x ∈ body (a i), ∀ _ : ℕ, mark (x (r i)) = j i % 2 := by
    refine on_paths (u:=fun i _ => r i + 1)
      (fun i _ w => mark (pad w (r i)) = j i % 2)
      ?_ ha (by fun_prop) (by fun_prop)
    intro i k x
    dsimp only
    rw [pad_pref (Nat.lt_succ_self _)]
  exact h.of_eq (by simp)

end ClassCode

def Record (j : ℕ) (S T : Stage) (p : Table) (r i : ℕ) :=
  T.P ⊆ S.P ∧ S.a.Extends T.a ∧ S.len ≤ T.len ∧ j ≤ T.len ∧
  j ≤ r ∧ S.a.Seen r T.len ∧ (∀ x ∈ T.P, Blocked progAt S.a r x) ∧
  i < T.a.size ∧ ∀ x ∈ T.P, p.bits.eval x = (T.a.dir i).eval x

theorem Record.transition {S T : Stage} {p : Table} {r : ℕ} (h : Record j S T p r i) :
    Stage.Transition progAt p j S T := by
  obtain ⟨sub,keep,growth,len,b,seen,block,c,d⟩ := h
  exact ⟨sub,keep,growth,len,fun x hx => by rw [d _ hx]; exact T.code i c x hx,
    r,b,seen,block⟩

theorem recordE {S T : I → StageCode} {q : I → Full} {j r k : I → ℕ}
    (hj : E J₁ j) (hs : E J₁ S) (ht : E J₁ T) (hq : E J₁ q) (hr : E J₁ r) (hk : E J₁ k) :
    E J₂ fun i => Record (j i) (S i).stage (T i).stage (q i).tt (r i) (k i) := by
  have a := hs.val.snd.snd.fst
  have b := ht.val.snd.snd.fst
  have m := hs.val.snd.fst
  have n := ht.val.snd.fst
  have u := ht.val.fst
  exact E.and (subE u hs.val.fst) <| E.and (extendsE a b) <| E.and (m.le n).raise <|
    E.and (hj.le n).raise <| E.and (hj.le hr).raise <| E.and (seenE a hr n).raise <|
    E.and (blockedE a hr u) <| E.and (hk.lt (sizeE b)).raise (matchE b hk hq u)

abbrev RequestData := ℕ × StageCode × Full × ℕ
abbrev StepData := StageCode × ℕ × ℕ × BoundData × SepData

namespace StepData

def Checks (a : RequestData) (b : StepData) :=
  Record a.1 a.2.1.stage b.1.stage a.2.2.1.tt b.2.1 b.2.2.1 ∧
  (∀ x ∈ b.1.stage.P, mark (x a.2.1.bitPlace) = a.2.2.2 % 2) ∧
  Bounds a.1 b.1.stage.P b.2.2.2.1 ∧
  Separates a.2.2.1.tt.bits b.1.stage.P b.2.2.2.2

theorem checksE : E J₂ fun z : RequestData × StepData => Checks z.1 z.2 := by
  have a : E J₁ fun z : RequestData × StepData => z.1 := E.id.fst
  have b : E J₁ fun z : RequestData × StepData => z.2 := E.id.snd
  have p := a.snd.snd.fst
  have c := b.fst.val.fst
  exact E.and (recordE a.fst a.snd.fst b.fst p b.snd.fst b.snd.snd.fst) <|
    E.and (markedE c (StageCode.bitE.comp a.snd.fst) a.snd.snd.snd) <|
    E.and (boundsE a.fst c b.snd.snd.snd.fst) (separatesE p c b.snd.snd.snd.snd)

theorem available (a : RequestData) : ∃ b, Checks a b := by
  rcases a with ⟨j,s,q,k⟩
  obtain ⟨D,u,d⟩ := s.stage.D.writeBit s.bitFree k
  obtain ⟨E,v,f,w⟩ := Bounds.exists_sub D j
  obtain ⟨F,l,g,t⟩ := Separates.exists_sub E q.tt
  have h : F.P ⊆ s.stage.P := (l.trans v).trans u
  obtain ⟨T,m,c,i,b,e⟩ := (s.prepared.reduce F h).transition q.tt j
  obtain ⟨r,rfl⟩ := c.index
  have n := Stage.Transition.pull h m
  obtain ⟨z,hz,zs,zb⟩ := n.marker
  have o : r.stage.P ⊆ F.P := m.sub
  exact ⟨(r,z,i,f,g),⟨n.sub,n.keep,n.growth,n.length,hz,zs,zb,b,e⟩,
    fun _ p => d _ (v (l (o p))),w.mono (o.trans l),t.mono o⟩

theorem selection : ∃ f : RequestData → StepData, E J₂ f ∧ ∀ a, Checks a (f a) :=
  E.choose (P:=Checks) checksE available

end StepData
end Yates
