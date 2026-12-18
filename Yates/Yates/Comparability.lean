import Yates.Run

/-!
# Comparing paths and the oracle

Computable domination converts a relative search for a halting stage
into a truth table. Thus all comparable paths have both reductions by
truth tables. Such paths are dense in the tree of labels.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

def TTEq (x y : RealN) := (∃ p : Table, p.eval x = y) ∧ ∃ p : Table, p.eval y = x

theorem tables_of_domination (h : HyperimmuneFree (degree x)) : TTBelow x := by
  intro y r
  obtain ⟨p,t⟩ := r.program
  let Q (i j : ℕ) := ans p i (pref x j) ≠ 0
  have c : C fun r : ℕ × Word => ans p r.1 r.2 ≠ 0 := by fun_prop
  have a : C fun z : ℕ × ℕ => z.1 := by fun_prop
  have b : C fun z : ℕ × ℕ => z.2 := by fun_prop
  have u : R x fun z : ℕ × ℕ => Q z.1 z.2 :=
    c.compR (a.rel.pair ((R.oracle x).prefR.comp b.rel))
  have g (i) : ∃ j, Q i j := by
    obtain ⟨j,w⟩ := t i
    exact ⟨j,by unfold Q; rw [w]; omega⟩
  obtain ⟨f,s,l⟩ := R.choose (p:=Q) u g
  obtain ⟨B,k,w⟩ := h f (degree_le.mpr s.toTR)
  have v : C B := by unfold C; exact k
  refine ⟨⟨B,fun r => ans p r.1 r.2 - 1,v,by fun_prop⟩,funext fun i => ?_⟩
  have q : ans p i ((pref x (B i)).take (f i)) ≠ 0 := by
    rw [take_pref _ (w i)]
    exact l i
  change ans p i (pref x (B i)) - 1 = _
  rw [ans_mono q,take_pref _ (w i),t.sound (l i),Nat.add_sub_cancel]

theorem TTEq.degree_eq (h : TTEq x y) : degree x = degree y := by
  obtain ⟨⟨p,u⟩,q,v⟩ := h
  apply le_antisymm
  · exact degree_le.mpr (v ▸ q.tr y)
  · exact degree_le.mpr (u ▸ p.tr x)

theorem Target.path_tt (h : Target x) (p : Path x y) :
    TTEq x y ↔ y ≼ₜ x := by
  refine ⟨fun t => degree_le.mp t.degree_eq.ge,fun u => ?_⟩
  have v := (h.compare_path p).mp u
  have a : degree x = degree y := le_antisymm (degree_le.mpr v) (degree_le.mpr u)
  exact ⟨h.bound y u,tables_of_domination (a ▸ h.hyperimmuneFree) x v⟩

theorem Target.dense_paths (h : Target x) {w : Word} (u : w ∈ V (pref x n)) :
    ∃ y, Path x y ∧ pref y n = w ∧ TTEq x y := by
  obtain ⟨a,b,t⟩ := (memV _ _).mp u
  rw [len_pref] at b
  have e : Binary (pad a) := by
    intro i
    rcases lt_or_ge i n with l|l
    · exact Finset.mem_range.mp (vec_pad (s:=fun _ => Finset.range 2) b _ l)
    · rw [pad,getD_ge (by rwa [addr_len b])]
      decide
  have c : C (pad a) := by unfold pad; fun_prop
  have p := follow_path x e
  refine ⟨_,p,?_,(h.path_tt p).mpr (follow_tr (TR.refl _) c.rel.toTR)⟩
  rw [follow_pref,show pref (pad a) n = a by rw [← addr_len b,pref_pad],t]

theorem Target.only_path (h : Target x) (p : Path x y) (q : Path x z)
    (inc : ¬x ≼ₜ y) (u : z ≼ₜ y) : y = z :=
  by_contra fun ne => inc (two_paths_tr h.legal p q ne (TR.refl _) u)

end Yates
