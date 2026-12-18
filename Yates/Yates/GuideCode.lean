import Yates.ClassCode

/-!
# Uniform access to finite lists of guides

One total index stores all the tables in a list. Another stores the
cutoffs. The tables can be evaluated on arbitrary finite data.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR J₁ J₂ dList dFinset Pull.dPull Bl.dBl
variable {x y z : RealN} {i j k m n s t : ℕ} {w : Word}
  {I A B G : Type} [Named I] [Named A] [Named B] [Named G]
  {X Y Z : Type} [D X] [D Y] [D Z]

abbrev GuideCode := ℕ × Full × Full

namespace GuideCode

def read (d : GuideCode) (i : ℕ) : Table where
  useN j := (d.2.2.eval (Y:=ℕ × ℕ) (i,j,([]:Word))).1
  run z := (d.2.2.eval (Y:=ℕ × ℕ) (i,z)).2
  cu := by fun_prop
  cr := by fun_prop

def club (d : GuideCode) : Club := ⟨d.1,read d,d.2.1.eval⟩

variable {g : I → GuideCode} {i j n : I → ℕ} {r : I → ℕ × Word} {u v : I → Word}

@[fun_prop] theorem sizeE (hg : E J₁ g) :
    E J₁ fun z => (club (g z)).size := hg.fst

@[fun_prop] theorem cutE (hg : E J₁ g) (hi : E J₁ i) :
    E J₁ fun z => (club (g z)).cut (i z) := Full.evalE hg.snd.fst hi

@[fun_prop] theorem useE (hg : E J₁ g) (hi : E J₁ i) (hj : E J₁ j) :
    E J₁ fun z => ((club (g z)).dir (i z)).useN (j z) :=
  (Full.evalE (Y:=ℕ × ℕ) hg.snd.snd (hi.pair (hj.pair (E.const ([]:Word))))).fst

@[fun_prop] theorem runE (hg : E J₁ g) (hi : E J₁ i) (hr : E J₁ r) :
    E J₁ fun z => ((club (g z)).dir (i z)).run (r z) :=
  (Full.evalE (Y:=ℕ × ℕ) hg.snd.snd (hi.pair hr)).snd.mod (E.const 2)

@[fun_prop] theorem boundE (hg : E J₁ g) (hi : E J₁ i) (hn : E J₁ n) :
    E J₁ fun z => ((club (g z)).dir (i z)).bound (n z) := by
  unfold Table.bound
  exact E.sup (f:=fun z => ((club (g z)).dir (i z)).useN) hn.range
    (useE (hg.comp E.id.fst) (hi.comp E.id.fst) E.id.snd)

@[fun_prop] theorem segmentE (hg : E J₁ g) (hi : E J₁ i) (hu : E J₁ u) (hn : E J₁ n) :
    E J₁ fun z => ((club (g z)).dir (i z)).segment (u z) (n z) := by
  unfold Table.segment Table.atW
  fun_prop

@[fun_prop] theorem enabledE (hg : E J₁ g) (hi : E J₁ i) (hu : E J₁ u) :
    E J₁ fun z => (club (g z)).Enabled (i z) (u z) := by
  unfold Club.Enabled
  change E J₁ fun z => AllLT (i z) fun j =>
    ((club (g z)).dir (i z)).segment (u z) ((club (g z)).cut (i z)) ≠
    ((club (g z)).dir j).segment (u z) ((club (g z)).cut (i z))
  fun_prop

@[fun_prop] theorem addrE (hu : E J₁ u) (hv : E J₁ v) :
    E J₁ fun z => addr (u z) (v z) := E.binary addr (by fun_prop) hu hv

@[fun_prop] theorem specialE (hg : E J₁ g) (hi : E J₁ i) (hu : E J₁ u) (hv : E J₁ v) :
    E J₁ fun z => (club (g z)).Special (i z) (u z) (v z) := by
  unfold Club.Special Club.MatchAt
  fun_prop

@[fun_prop] theorem ordinaryE (hg : E J₁ g) (hu : E J₁ u) (hv : E J₁ v) :
    E J₁ fun z => (club (g z)).Ordinary (u z) (v z) := by
  change E J₁ fun z => AllLT (club (g z)).size fun j =>
    ¬ (club (g z)).Special j (u z) (v z)
  fun_prop

@[fun_prop] theorem readyE (hg : E J₁ g) (hn : E J₁ n) :
    E J₁ fun z => (club (g z)).Ready (n z) := by
  have h : E J₁ fun z => AllLT (club (g z)).size fun i =>
      (club (g z)).cut i ≤ n z ∧ AllLT (i+1) fun j =>
      ((club (g z)).dir j).bound ((club (g z)).cut i) ≤ n z := by fun_prop
  exact h.of_eq (by simp [Club.Ready,AllLT,Nat.lt_succ_iff])

@[fun_prop] theorem seenE (hg : E J₁ g) (hi : E J₁ i) (hn : E J₁ n) :
    E J₁ fun z => (club (g z)).Seen (i z) (n z) := by
  change E J₁ fun z => n z ≤ i z ∧ AllLT (club (g z)).size fun j =>
    ((club (g z)).dir j).bound (n z) ≤ i z
  fun_prop

theorem table_ext {p q : Table} (u : p.useN = q.useN) (r : p.run = q.run) : p = q := by
  cases p; cases q; cases u; cases r; rfl

@[fun_prop] theorem extendsE {d : I → GuideCode} (hg : E J₁ g) (hd : E J₁ d) :
    E J₂ fun z => (club (g z)).Extends (club (d z)) := by
  let P (z : I) (r : ℕ × Word) :=
    (club (g z)).size ≤ (club (d z)).size ∧ AllLT (club (g z)).size fun j =>
      ((club (d z)).dir j).useN r.1 = ((club (g z)).dir j).useN r.1 ∧
      ((club (d z)).dir j).run r = ((club (g z)).dir j).run r
  have h : E J₁ fun r : I × ℕ × Word => P r.1 r.2 := by unfold P; fun_prop
  unfold J₂
  refine (E.allJ (P:=P) h).of_eq fun z => propext ⟨fun k => ?_,fun k => ?_⟩
  · refine ⟨(k (0,[])).1,fun j b => table_ext (funext fun i => ?_) (funext fun r => ?_)⟩
    · exact ((k (i,[])).2 j b).1
    · exact ((k r).2 j b).2
  · intro r
    exact ⟨k.size,fun j b => by dsimp only; rw [k.dir j b]; exact ⟨rfl,rfl⟩⟩

end GuideCode

structure UniformClub (a : Club) : Prop where
  cut : C a.cut
  useN : C fun z : ℕ × ℕ => (a.program z.1).useN z.2
  run : C fun z : ℕ × ℕ × Word => (a.program z.1).run z.2

theorem UniformClub.nil : UniformClub Club.nil where
  cut := C.const 0
  useN := C.const 0
  run := C.const 0

theorem UniformClub.add {a : Club} (h : UniformClub a) (p : Table) (l : ℕ) :
    UniformClub (a.add p l) := by
  obtain ⟨c,u,r⟩ := h
  refine ⟨?_,?_,?_⟩
  · refine (C.muxC (f:=fun _ => l) (g:=a.cut) (p:=fun i => i = a.size)
      (by fun_prop) (C.const _) c).of_eq (fun i => ?_)
    by_cases b : i = a.size <;> simp [mux,Club.add,b]
  · refine (C.muxC (p:=fun z : ℕ × ℕ => z.1 = a.size)
      (f:=fun z => p.useN z.2) (by fun_prop) (by fun_prop) u).of_eq (fun z => ?_)
    by_cases b : z.1 = a.size <;> simp [mux,Club.add,b]
  · refine (C.muxC (p:=fun z : ℕ × ℕ × Word => z.1 = a.size)
      (f:=fun z => p.run z.2) (by fun_prop) (by fun_prop) r).of_eq (fun z => ?_)
    by_cases b : z.1 = a.size <;> simp [mux,Club.add,b]

theorem UniformClub.index {a : Club} (h : UniformClub a) :
    ∃ d, GuideCode.club d = a := by
  obtain ⟨q,t⟩ := Full.complete h.cut
  have b : C fun z : ℕ × ℕ × Word => (z.1,z.2.1) := by fun_prop
  obtain ⟨v,u⟩ := Full.complete ((h.useN.comp b).pair h.run)
  have i : GuideCode.read (a.size,q,v) = a.program := by
    funext j
    apply GuideCode.table_ext
    · funext k; simp only [GuideCode.read,u]
    · funext r; simp only [GuideCode.read,u]
  exact ⟨(a.size,q,v),by rw [GuideCode.club,i]; simp only [t]⟩

attribute [local irreducible] GuideCode.club Full.tt Full.eval
namespace Full
variable {q : I → Full} {n : I → ℕ} {u : I → Word}

@[fun_prop] theorem boundE (h : E J₁ q) (k : E J₁ n) :
    E J₁ fun i => (q i).tt.bound (n i) := by
  exact E.sup (f:=fun i => (q i).tt.useN) k.range (useE (h.comp E.id.fst) E.id.snd)

@[fun_prop] theorem segE (h : E J₁ q) (a : E J₁ u) (k : E J₁ n) :
    E J₁ fun i => (q i).tt.segment (u i) (n i) := by
  unfold Table.segment Table.atW
  exact E.prefE (f:=fun i j => (q i).tt.run (j,(u i).take ((q i).tt.useN j)))
    (runE (h.comp E.id.fst) (E.id.snd.pair ((useE (h.comp E.id.fst) E.id.snd).take (a.comp E.id.fst)))) k

@[fun_prop] theorem bitsSegE (h : E J₁ q) (a : E J₁ u) (k : E J₁ n) :
    E J₁ fun i => (q i).tt.bits.segment (u i) (n i) := by
  have r : E J₁ fun z : I × ℕ => (q z.1).tt.run (z.2,(u z.1).take ((q z.1).tt.useN z.2)) :=
    runE (h.comp E.id.fst) (E.id.snd.pair ((useE (h.comp E.id.fst) E.id.snd).take (a.comp E.id.fst)))
  exact E.prefE (f:=fun i j => (q i).tt.bits.atW (u i) j) (r.mod (E.const 2)) k

end Full

end Yates
