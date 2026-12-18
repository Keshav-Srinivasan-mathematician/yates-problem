import Yates.Machine

/-!
# Truth tables, graphs and finite uses

A truth table asks for a computably bounded prefix, measured in
whole entries. Its table is total even on strings of the wrong length.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R dProd dList dFinset
variable {X Y Z I : Type} [D X] [D Y] [D Z] [D I]

structure Table where
  useN : ℕ → ℕ
  run : ℕ × Word → ℕ
  cu : C useN
  cr : C run

attribute [fun_prop] Table.cu Table.cr

variable {x y z : RealN} {p q : Table} {m n : ℕ}

instance : Inhabited Table := ⟨Table.mk (fun _ => 0) (fun _ => 0) (C.const 0) (C.const 0)⟩

instance : Countable Table := by
  let F (r : Table) : {f : ℕ → ℕ // C f} × Prog := (⟨r.useN,r.cu⟩,⟨r.run,r.cr⟩)
  refine Function.Injective.countable (f:=F) ?_
  rintro ⟨u,f,hu,hf⟩ ⟨v,g,hv,hg⟩ h
  simp [F] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

def Table.atW (p : Table) (w : Word) (i : ℕ) :=
  p.run (i,w.take (p.useN i))
def Table.eval (p : Table) (x : RealN) (i : ℕ) := p.run (i,pref x (p.useN i))

def Table.bound (p : Table) (m : ℕ) := (Finset.range m).sup p.useN
def Table.segment (p : Table) (w : Word) (n : ℕ) : Word := pref (p.atW w) n

@[fun_prop] theorem C.prefC {f : I → ℕ → X} {n : I → ℕ}
    (hf : C fun z : I × ℕ => f z.1 z.2) (hn : C n) :
    C fun i => pref (f i) (n i) := C.tabulate hn hf

@[fun_prop] theorem C.atW {w : I → Word} {n : I → ℕ}
    (hw : C w) (hn : C n) : C fun i => p.atW (w i) (n i) := by
  unfold Table.atW; fun_prop

@[fun_prop] theorem C.bound (p : Table) : C p.bound := by unfold Table.bound; fun_prop
@[fun_prop] theorem C.segment {w : I → Word} {n : I → ℕ}
    (hw : C w) (hn : C n) : C fun i => p.segment (w i) (n i) := by
  unfold Table.segment; fun_prop

theorem Table.use_le (p : Table) {j n : ℕ} (h : j < n) : p.useN j ≤ p.bound n :=
  Finset.le_sup (f:=p.useN) (Finset.mem_range.mpr h)

theorem Table.segment_pref (p : Table) (x : RealN) (h : p.bound n ≤ m) :
    p.segment (pref x m) n = pref (p.eval x) n := by
  apply pref_eq.mpr
  intro j hj
  unfold atW eval
  rw [take_pref x (le_trans (p.use_le hj) h)]

theorem Table.tr (p : Table) (x : RealN) : p.eval x ≼ₜ x :=
  R.toTR (p.cr.compR (R.pair (C.id (X:=ℕ)).rel ((R.oracle x).prefR.comp p.cu.rel)))

def TTBelow (x : RealN) := ∀ y, y ≼ₜ x → ∃ p : Table, p.eval x = y

def Settled (e : Prog) (x : RealN) :=
  (∃ i, ∀ k, ans e i (pref x k) = 0) ∨ (∃ b : RealN, C b ∧ ∀ i, ans e i (pref x (b i)) ≠ 0)

theorem ttBelow_of_settled (h : ∀ e, Settled e x) : TTBelow x := by
  intro y hy
  obtain ⟨e,he⟩ := hy.program
  rcases h e with ⟨i,hi⟩|⟨b,hb,t⟩
  · obtain ⟨k,hk⟩ := he i
    rw [hi] at hk
    contradiction
  · refine ⟨⟨b,fun q => ans e q.1 q.2 - 1,hb,by fun_prop⟩,?_⟩
    funext i
    change ans e i (pref x (b i)) - 1 = _
    simp [he.sound (t i)]

def Binary (x : RealN) : Prop := ∀ i, x i < 2

def Table.bits (p : Table) : Table :=
  ⟨p.useN,fun q => p.run q % 2,p.cu,by fun_prop⟩

@[simp] theorem Table.binary (p : Table) (x : RealN) : Binary (p.bits.eval x) :=
  fun _ => Nat.mod_lt _ (by decide)

theorem Table.bits_eq_of_binary (h : Binary (p.eval x)) : p.bits.eval x = p.eval x :=
  funext fun n => Nat.mod_eq_of_lt (h n)

def graph (x : RealN) (n : ℕ) : ℕ := mux (x n.unpair.1 = n.unpair.2) 1 0

theorem graph_binary (x : RealN) : Binary (graph x) := by
  intro i
  unfold graph mux
  split <;> decide

theorem graph_tr (x : RealN) : graph x ≼ₜ x := by
  have a : C (fun n : ℕ => n.unpair.1) := by fun_prop
  have b : C (fun n : ℕ => n.unpair.2) := by fun_prop
  have c : C (fun q : ℕ × ℕ => mux (q.1 = q.2) 1 (0:ℕ)) := by fun_prop
  exact R.toTR (c.compR (((R.oracle x).comp a.rel).pair b.rel))

theorem tr_graph (x : RealN) : x ≼ₜ graph x := by
  let p (i n : ℕ) := graph x (Nat.pair i n) = 1
  have hp (i n) : p i n ↔ x i = n := by simp [p,graph,mux]
  have h : C fun q : ℕ × ℕ => Nat.pair q.1 q.2 := by fun_prop
  have t : C (fun n : ℕ => n = 1) := by fun_prop
  have s := t.compR ((R.oracle (graph x)).comp h.rel)
  have r := R.findN (p:=p) s (fun i => ⟨x i,(hp _ _).mpr rfl⟩)
  refine R.toTR (r.of_eq (fun i => ?_))
  exact ((hp i _).mp (Nat.find_spec _)).symm

theorem C.pref_of_c {a : ℕ → X} (ha : C a) : C (pref a) := by
  apply C.prefC (f:=fun _ => a) _ C.id
  fun_prop

theorem pref_unique {a b : ℕ → X} (h : ∀ n, pref a n = pref b n) : a = b :=
  funext fun i => pref_eq.mp (h (i+1)) i (by omega)

def pad (w : Word) (i : ℕ) := w.getD i 0

@[fun_prop] theorem C.padC {w : I → Word} {j : I → ℕ}
    (hw : C w) (hj : C j) : C fun i => pad (w i) (j i) := by unfold pad; fun_prop

@[simp] theorem pref_pad (w : Word) : pref (pad w) w.length = w := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [get_pref,pad,getD_lt hi]

theorem pref_pad_of_le {w : Word} {k : ℕ} (h : k ≤ w.length) :
    pref (pad w) k = w.take k := by rw [← take_pref (pad w) h,pref_pad]

theorem pref_mono (h : pref x n = pref y n) (hm : m ≤ n) : pref x m = pref y m := by
  rw [← take_pref x hm,h,take_pref y hm]

theorem ne_pref {x y : RealN} (h : x ≠ y) : ∃ n, pref x n ≠ pref y n := by
  by_contra! r; exact h (pref_unique r)

theorem Table.congr (p : Table) (h : pref x m = pref y m) (t : p.bound n ≤ m) :
    pref (p.eval x) n = pref (p.eval y) n := by
  rw [← p.segment_pref x t,h,p.segment_pref y t]

end Yates
