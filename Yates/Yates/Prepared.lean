import Yates.Frame

/-!
# Preserving names when the list of guides grows

The decoding levels come from the computable split of the old free
levels. We also prescribe an auxiliary bit at a named free level.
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
open Club

variable {a : Club} {p : Table} {l : ℕ} {S : Stage}

theorem Cond.activateLevels (D : Cond a) (sep : ∀ x ∈ D.P, (a.add p l).Separate x l) :
    ∃ E : Cond (a.add p l), E.P ⊆ D.P ∧
      ∃ f : ℕ → ℕ, C f ∧ ∀ x ∈ E.P, ∀ i, i < f i ∧ ReadAt x p.bits (f i) := by
  obtain ⟨n,h⟩ := a.seen_soon l
  let A := D.grid.tail (max n (p.bits.bound l))
  have rdy (t) (ht : A.cut t) : (a.add p l).Ready t := by
    have b : max n (p.bits.bound l) ≤ t := ht.1
    exact (A.ready ht).add (h.mono (by omega)) (by omega)
  obtain ⟨d⟩ := A.split_exists
  have room : Room D.P A := D.room.refine (D.grid.tail_refines _)
  obtain ⟨j,g⟩ := Trials.upgrade_room room d rdy
  refine ⟨ofRoom _ D.P D.ec D.legal g,fun _ h => h.1,?_⟩
  let f (i : ℕ) := d.on (j+i)
  have cf : C f := by unfold f; fun_prop
  have lt i : j+i < f i := d.le _
  refine ⟨_,cf,fun x q i => ⟨by have := lt i; omega,?_⟩⟩
  have hx := D.legal x q.1
  have sp := sep x q.1
  have ob : Obeys ((d.up p l rdy).tail j) x := q.2
  have s : d.flag (f i) := d.active _
  have e := (d.safe _ s).1
  have le := lt i
  have b := ob (f i) (f i+1)
    ⟨⟨by omega,e.left⟩,⟨by omega,e.right⟩,e.lt⟩
  change pref x (f i+1) ∈ ((d.up p l rdy).span (f i) (f i+1)).E at b
  rw [d.read_coding p l rdy s] at b
  have z := recover_level hx sp (show a.size < (a.add p l).size by simp)
    (cut_add a p l) (rdy _ e.left) b
  rw [dir_add] at z
  exact z

theorem Cond.writeBit (D : Cond a) {r : ℕ} (h : D.grid.Free r) (j : ℕ) :
    ∃ T : Cond a, T.P ⊆ D.P ∧ ∀ x ∈ T.P, mark (x r) = j % 2 := by
  let X := D.grid.span r (r+1)
  have J : j % 2 ∈ Zset r := by
    apply Finset.mem_range.mpr
    unfold Zsize
    have v : 0 < (r+1)*(2^r+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  let Y := X.change X.grade X.L (X.E.filter fun w => mark (pad w r) = j%2)
  have A : State a r (r+1) X := D.grid.valid h.1
  have B : State a r (r+1) Y := by
    apply A.change le_rfl le_rfl (Finset.filter_subset _ _) A.loc A.norm
    intro w b U p
    obtain ⟨v,hv,t,u,z⟩ := h.marked h.1 _ J _ b U p
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,z⟩,t,u⟩
  have e : Demand D.grid r (r+1) Y :=
    ⟨h.1,B,Bl.change_below le_rfl le_rfl (Finset.filter_subset _ _)⟩
  refine ⟨D.demand e,fun _ p => p.1,fun x p => ?_⟩
  have m : mark (pad (pref x (r+1)) r) = j%2 := (Finset.mem_filter.mp p.2).2
  rwa [pad_pref (Nat.lt_succ_self _)] at m

theorem Prepared.add {D : Cond (a.add p l)} {P : Set RealN} {f : ℕ × ℕ → ℕ}
    (h : Recovers a P f) (cf : C f) (c : D.P ⊆ P)
    {u : ℕ → ℕ} (cu : C u) (e : ∀ x ∈ D.P, ∀ i, i < u i ∧ ReadAt x p.bits (u i)) :
    ∃ g : ℕ × ℕ → ℕ, C g ∧ Recovers (a.add p l) D.P g := by
  let g (z : ℕ × ℕ) := mux (z.1 = a.size) (u z.2) (f z)
  refine ⟨g,by unfold g; fun_prop,fun x hx z hi => ?_⟩
  rw [size_add] at hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with eq|b
  · simpa only [g,mux,if_pos eq,eq,dir_add] using e x hx z.2
  · dsimp only [g,mux]
    rw [if_neg b.ne,dir_old b]
    exact h x (c hx) z b

theorem Prepared.transition (h : Prepared S) (p : Table) (j : ℕ) :
    ∃ T, Stage.Transition progAt p j S T ∧ Prepared T ∧
      ∃ i < T.a.size, ∀ x ∈ T.P, p.bits.eval x = (T.a.dir i).eval x := by
  obtain ⟨D,d,c⟩ := S.D.compare p S.a.size
  rcases c with ⟨i,hi,e⟩|⟨n,q⟩
  · let l := max S.len j
    obtain ⟨E,u,m⟩ := Stage.mark (S:=S) D progAt l j
    have b : E.P ⊆ S.P := u.trans d
    let T : Stage := ⟨S.a,E,l,fun x a => (S.sep _ (b a)).mono (le_max_left _ _),
        fun i hi _ a => S.code i hi _ (b a)⟩
    refine ⟨T,⟨b,Club.Extends.refl _,le_max_left _ _,le_max_right _ _,?_,m⟩,
      h.reduce E b,i,hi,fun x hx => e _ (u hx)⟩
    intro x hx; rw [e _ (u hx)]; exact S.code i hi x (b hx)
  · let l := max (max S.len n) j
    obtain ⟨E,u,r,t,v,m⟩ := Stage.mark (S:=S) D progAt l j
    have b : S.len ≤ l := by unfold l; omega
    have e : j ≤ l := le_max_right _ _
    have a : n ≤ l := by unfold l; omega
    have sep (x) (h : x ∈ E.P) : (S.a.add p l).Separate x l :=
      (S.sep _ (d (u h))).add (fun i hi => q i hi x (u h)) b a
    obtain ⟨R,k,z,cz,w⟩ := E.activateLevels sep
    have c : R.P ⊆ S.P := (k.trans u).trans d
    obtain ⟨g,f,cf,hf⟩ := h
    obtain ⟨y,cy,hy⟩ := Prepared.add hf cf c cz w
    let T : Stage := ⟨_,R,l,fun _ hx => sep _ (k hx),fun i hi _ b => hy.tr cy hi b⟩
    have t' : S.a.size < (S.a.add p l).size := by simp
    refine ⟨T,⟨c,Club.Extends.add _ _ _,b,e,?_,r,t,v,fun _ hx => m _ (k hx)⟩,
      ⟨g.add _ _,y,cy,hy⟩,S.a.size,t',?_⟩
    · intro x hx
      have s := hy.tr cy t' hx
      rwa [dir_add] at s
    · intro x _
      change _ = ((S.a.add p l).dir S.a.size).eval x
      rw [dir_add]

end Yates
