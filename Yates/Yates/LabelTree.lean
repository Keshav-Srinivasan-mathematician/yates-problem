import Yates.Trees

/-!
# The perfect tree of binary encodings of label paths

The first n bits of the graph of a numerical path depend on only its
first n values. We use this to convert the label tree into a binary tree
without changing the degrees of the individual paths.
-/

set_option autoImplicit false
set_option maxHeartbeats 40000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

variable {T S : Word → Prop} {u w r : Word} {I J : Type} [D I] [D J]

theorem Target.compare_path (h : Target x) (p : Path x y) :
    y ≼ₜ x ↔ x ≼ₜ y := by
  refine ⟨fun e => ?_,h.exclude y p⟩
  obtain ⟨q,t⟩ := h.bound _ (route_tr (TR.refl x) e)
  have g := h.recover q
  have b : Binary (q.eval x) := t.symm ▸ p.binary h.legal.1
  rw [Table.bits_eq_of_binary b,t,p.follow_route h.legal.1] at g
  exact g

namespace Tree

def labelsAt (x : RealN) (u : Word) :=
  Ex (V (pref x u.length)) (fun w => pref (graph (pad w)) u.length = u)

theorem labelsAt_red (x : RealN) : R x (labelsAt x) := by
  have c : C fun z : Word × Word =>
      Ex (V z.2) (fun w => pref (graph (pad w)) z.1.length = z.1) := by
    unfold graph
    fun_prop
  have q : C (fun w : Word => w.length) := by fun_prop
  unfold labelsAt
  have t := c.compR ((C.id (X:=Word)).rel.pair ((R.oracle x).prefR.comp q.rel))
  exact t

theorem pref_graph (x : RealN) (n : ℕ) :
    pref (graph (pad (pref x n))) n = pref (graph x) n := by
  apply pref_eq.mpr
  intro i hi
  unfold graph
  rw [pad_pref ((Nat.unpair_left_le _).trans_lt hi)]

theorem labelsAt_pref (p : Path x y) (n) : labelsAt x (pref (graph y) n) := by
  unfold labelsAt
  rw [len_pref]
  exact ⟨_,p n,pref_graph y n⟩

theorem labelsAt_spec :
    labelsAt x u ↔ ∃ d, Binary d ∧ On (graph (follow x d)) u := by
  constructor
  · rintro ⟨w,hw,b⟩
    obtain ⟨v,hv,rfl⟩ := (memV _ _).mp hw
    rw [len_pref] at hv
    have t : Binary (pad v) := by
      intro i
      by_cases e : i < v.length
      · exact Finset.mem_range.mp (vec_pad (s:=fun _ => Finset.range 2) hv i
          (e.trans_eq (addr_len hv)))
      · rw [pad,getD_ge (le_of_not_gt e)]; decide
    refine ⟨pad v,t,?_⟩
    unfold On
    rw [← pref_graph,follow_pref,show pref (pad v) u.length = v from
      (congrArg (pref (pad v)) (addr_len hv).symm).trans (pref_pad v)]
    exact b
  · rintro ⟨d,hd,h⟩
    exact (show pref (graph (follow x d)) u.length = u from h) ▸
      labelsAt_pref (follow_path x hd) u.length

theorem labelsAt_ext (b : labelsAt x w) (e : Ext u w) : labelsAt x u := by
  obtain ⟨d,hd,g⟩ := labelsAt_spec.mp b
  exact labelsAt_spec.mpr ⟨d,hd,g.restrict e⟩

theorem binary_of_on (h : Binary y) (g : On y u) : u ∈ Addr u.length := by
  have t := addr_pref h u.length
  rwa [g] at t

theorem graph_fixed (x : RealN) (h : On (graph (follow x d)) u)
    (q : pref d u.length = pref e u.length) : On (graph (follow x e)) u := by
  unfold On at *
  rw [← pref_graph] at h ⊢
  rw [follow_pref,q,← follow_pref] at h
  exact h

def change (d : RealN) (n a : ℕ) : RealN := fun i => if i = n then a else d i

theorem change_binary (h : Binary d) (n : ℕ) (b : m < 2) : Binary (change d n m) := by
  intro i
  unfold change
  split
  · exact b
  · exact h _

theorem change_prefix (d : RealN) (n m : ℕ) :
    pref d n = pref (change d n m) n :=
  pref_eq.mpr fun _ hi => (if_neg hi.ne).symm

theorem pref_incomp (u : pref y n ≠ pref z n) : Incomp (pref y n) (pref z n) :=
  ⟨fun e => u (e.of_len (by simp)),fun e => u (e.of_len (by simp)).symm⟩

theorem labelsAt_perfect (l : Legal x) : Perfect (labelsAt x) := by
  have a : Binary Zero := by intro; exact Nat.zero_lt_succ _
  refine ⟨⟨_,labelsAt_pref (follow_path x a) 0⟩,?_,?_⟩
  · intro u h
    obtain ⟨d,_,g⟩ := labelsAt_spec.mp h
    exact binary_of_on (graph_binary _) g
  intro u h
  obtain ⟨d,hd,g⟩ := labelsAt_spec.mp h
  let f := fun i => graph (follow x (change d u.length i))
  have p (i) (b : i < 2) := follow_path x (change_binary hd u.length b)
  have v (i) : On (f i) u := graph_fixed x g (change_prefix d _ i)
  have ne : f 0 ≠ f 1 := by
    intro e
    have q : Function.Injective graph := by
      intro y z r
      funext i
      have o := congrFun r (Nat.pair i (z i))
      simpa [graph,mux] using o
    have eq := q e
    have r := congrArg (route x) eq
    rw [route_follow l.1 (change_binary hd _ (by decide : 0 < 2)),
        route_follow l.1 (change_binary hd _ (by decide : 1 < 2))] at r
    simpa [change] using congrFun r u.length
  obtain ⟨n,t⟩ := ne_pref ne
  let k := max n u.length
  have r (i) : Ext u (pref (f i) k) :=
    (v i).by_len (on_pref _ _) (by simp [k])
  exact ⟨_,_,labelsAt_pref (p 0 (by decide)) k,labelsAt_pref (p 1 (by decide)) k,
    r 0,r 1,pref_incomp (fun e => t (pref_mono e (le_max_left _ _)))⟩

theorem label_limit (l : Legal x) (p : Through (labelsAt x) y) :
    ∃ z, Path x z ∧ graph z = y := by
  have e (n : ℕ) : ∃ w ∈ V (pref x n), pref (graph (pad w)) n = pref y n := by
    obtain ⟨u,hu,g⟩ := p n
    have t := labelsAt_ext hu g
    unfold labelsAt at t
    rwa [len_pref] at t
  choose w hw q using e
  obtain ⟨z,t⟩ := extract_words (m:=fun j => j)
    (fun j => V_sub (l.hist _) (hw j)) (fun _ => le_rfl)
  refine ⟨z,lim_memV (f:=fun _ => x) (m:=fun j => j) hw (fun _ => le_rfl)
    (fun _ => by simp) t,?_⟩
  funext i
  obtain ⟨j,b,r⟩ := ((later i).and (t.at i.unpair.1)).exists
  have v := pref_eq.mp (q j) i b
  unfold graph at *
  rwa [r] at v

theorem compare (h : Target x) (p : Through (labelsAt x) y) : y ≼ₜ x ↔ x ≼ₜ y := by
  obtain ⟨z,hz,rfl⟩ := label_limit h.legal p
  exact ⟨fun b => ((h.compare_path hz).mp ((tr_graph z).trans b)).trans (tr_graph z),
    fun b => (graph_tr z).trans ((h.compare_path hz).mpr (b.trans (graph_tr z)))⟩

theorem no_subtree (h : Target x) (s : Perfect S) (l : deg S ≤ degree x)
    (sub : ∀ y, Branch S y → Through (labelsAt x) y) : ¬Pointed S :=
  fun p => no_pointed h s p l (fun y hy => compare h (sub y hy))

end Tree

theorem Target.not_basis (h : Target x) : ¬Tree.TreeBasis (degree x) := by
  intro b
  obtain ⟨U,p,d,u,q⟩ := b _ (Tree.labelsAt_perfect h.legal) (Tree.red.mpr (Tree.labelsAt_red x))
  refine Tree.no_subtree h p d ?_ q
  intro y hy n
  obtain ⟨v,a,t⟩ := hy.through n
  exact ⟨_,u _ a,t⟩

end Yates
