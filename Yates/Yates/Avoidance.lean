import Yates.Antichain

/-!
# Avoiding incorrect guesses

A wrong guess for the edge at row n is compatible with at most one
address of length n+1. We avoid these addresses, and an arbitrary
countable list of further reals, by diagonalizing with two surviving
prefixes at each level.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z v d e : RealN} {n m : ℕ}

namespace Escape

open Filter

theorem two_prefixes (B : ℕ → Finset Word) (b : ∀ n, (B n).card ≤ 2) (k : ℕ) :
    ∃ S : Finset Word, 2 ≤ S.card ∧
      ∀ u ∈ S, u ∈ Addr (k+1) ∧ ∀ n, 0 < n → n ≤ k → u.take (n+1) ∉ B n := by
  induction k with
  | zero => exact ⟨Addr 1,by simp [card_Addr],fun _ h => ⟨h,by intro n h h'; omega⟩⟩
  | succ k ih =>
    obtain ⟨S,c,q⟩ := ih
    let T := nextS S (Finset.range 2)
    refine ⟨T \ B (k+1),?_,?_⟩
    · have u := Finset.le_card_sdiff (B (k+1)) T
      have w : T.card = S.card * 2 := by simp [T]
      have := b (k+1)
      omega
    intro u hu
    obtain ⟨hu,h⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨w,hw,j,hj,rfl⟩ := mem_nextS.mp hu
    have g := q w hw
    have r := addr_len g.1
    refine ⟨Addr_extend.mpr ⟨g.1,Finset.mem_range.mp hj⟩,fun n hn l => ?_⟩
    rcases l.eq_or_lt with rfl|l
    · rwa [List.take_of_length_le (by simp [r])]
    · rw [List.take_append_of_le_length (by omega : n+1 ≤ w.length)]
      exact g.2 _ hn (by omega)

theorem escape (B : ℕ → Finset Word) (b : ∀ n, (B n).card ≤ 2) :
    ∃ d : RealN, Binary d ∧ ∀ n, 0 < n → pref d (n+1) ∉ B n := by
  have ok (k : ℕ) : ∃ u ∈ Addr (k+1),
      ∀ n, 0 < n → n ≤ k → u.take (n+1) ∉ B n := by
    obtain ⟨S,c,g⟩ := two_prefixes B b k
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨u,g _ hu⟩
  choose w hw g using ok
  have a (i : ℕ) : ∀ᶠ j in U, pad (w j) i ∈ Finset.range 2 := by
    filter_upwards [late i] with j hj
    exact vec_pad (s:=fun _ => Finset.range 2) (hw j) i (by omega)
  obtain ⟨d,q⟩ := extract (f:=fun j => pad (w j)) (fun i => ⟨_,a i⟩)
  refine ⟨d,fun i => Finset.mem_range.mp (q.fits (s:=fun _ => Finset.range 2) a i),?_⟩
  intro n hn
  obtain ⟨j,hj,r⟩ := ((late n).and (q (n+1))).exists
  rw [← r,pref_pad_of_le (by rw [addr_len (hw j)];omega)]
  exact g j n hn hj

theorem avoid (h : Target x) (B : ℕ → Finset Word) (b : ∀ n, (B n).card ≤ 1) :
    ∃ d : RealN, Binary d ∧ ¬ d ≼ₜ x ∧ ∀ n, 0 < n → pref d (n+1) ∉ B n := by
  obtain ⟨p,s⟩ := exists_surjective_nat Table
  let T := fun n => insert (pref ((p (n-1)).eval x) (n+1)) (B n)
  have t (n) : (T n).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (b n))
  obtain ⟨d,hd,f⟩ := escape T t
  refine ⟨d,hd,?_,fun n hn u => f n hn (Finset.mem_insert_of_mem u)⟩
  intro v
  obtain ⟨g,rfl⟩ := h.bound d v
  obtain ⟨i,rfl⟩ := s g
  apply f (i+1) (by omega)
  exact Finset.mem_insert.mpr (Or.inl rfl)

def guess (x : RealN) (n : ℕ) : Edge := (pref x n,labels (x n))
def code (x : RealN) (n : ℕ) := num (guess x n)

theorem guess_tr (x : RealN) : code x ≼ₜ x := by
  have c : C (fun p : Word × ℕ => num (p.1,labels p.2)) := by fun_prop
  exact (c.compR ((R.oracle x).prefR.pair (R.oracle x))).toTR

variable {φ : ℕ →. ℕ}

def wrong (x : RealN) (φ : ℕ →. ℕ) (n : ℕ) :=
  (Addr (n+1)).filter fun u => ∃ a ∈ φ n, ∃ t : Edge, t = readN a ∧
    t ∈ edges n ∧ t ≠ guess x n ∧ lab (labels (x n)) u ∈ vals t.2

theorem wrong_size (hx : Legal x) (φ : ℕ →. ℕ) (n : ℕ) : (wrong x φ n).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨p,a,g,_,rfl,y,ne,c⟩ := Finset.mem_filter.mp hu
  obtain ⟨q,b,h,_,rfl,_,_,d⟩ := Finset.mem_filter.mp hv
  obtain rfl := Part.mem_unique g h
  have f := edge_tuple (hx.2 n)
  exact f.injective p q (Finset.card_le_one.mp ((rich n).2.1 _ y _ (hx.2 n) ne)
    _ (Finset.mem_inter.mpr ⟨c,f.val p⟩) _ (Finset.mem_inter.mpr ⟨d,f.val q⟩))

theorem match_right (hd : Binary d) (u : ∀ n, 0 < n → pref d (n+1) ∉ wrong x φ n)
    {a : ℕ} (ha : a ∈ φ n) (hn : 0 < n) (c : readN a ∈ edges n)
    (v : follow x d n ∈ vals (readN (X:=Edge) a).2) :
    readN a = guess x n := by
  by_contra e
  exact u _ hn (Finset.mem_filter.mpr ⟨addr_pref hd _,a,ha,_,rfl,c,e,v⟩)

def Hit (e : Prog) (m : ℕ) : Edge :=
  readN (e.val (m.unpair.1,pref Zero m.unpair.2) - 1)

def Pass (e : Prog) (i m v : ℕ) : Prop :=
  i < m.unpair.1 ∧ 0 < e.val (m.unpair.1,pref Zero m.unpair.2) ∧
  Hit e m ∈ edges m.unpair.1 ∧ v ∈ vals (Hit e m).2

@[fun_prop] theorem hitC (e : Prog) : C (Hit e) := by
  have h := e.property
  unfold Hit Zero
  fun_prop

theorem passC (e : Prog) : C (fun q : (ℕ × ℕ) × ℕ => Pass e q.1.1 q.1.2 q.2) := by
  have h := e.property
  unfold Pass Zero
  fun_prop
theorem decode (h : Target x) (hd : Binary d)
    (wrong_guesses : ∀ n, 0 < n → pref d (n+1) ∉ wrong x φ n)
    (comp : Nat.Partrec φ) (often : ∀ i, ∃ n > i, code x n ∈ φ n) :
    x ≼ₜ follow x d := by
  obtain ⟨e,t⟩ := simulate (x:=Zero) comp.turingReducible
  let y := follow x d
  have p := follow_path x hd
  have useC : C (fun z : ℕ × ℕ => z.2.unpair.1) := by fun_prop
  have getC : C (fun z : ℕ × ℕ => pad (Hit e z.2).1 z.1) := by fun_prop
  apply R.toTR
  refine R.search (p:=fun i m => Pass e i m (y m.unpair.1))
    (f:=fun i m => pad (Hit e m).1 i)
    ((passC e).compR (C.id.rel.pair ((R.oracle y).comp useC.rel))) getC.rel ?_ ?_
  · intro i
    obtain ⟨n,hn,r⟩ := often i
    obtain ⟨s,b⟩ := ((t n).2 _ r).exists
    have q : Hit e (Nat.pair n s) = guess x n := by simp [Hit,b,code]
    refine ⟨Nat.pair n s, ?_⟩
    dsimp only [Pass] at ⊢
    dsimp only at b
    rw [q,Nat.unpair_pair,b]
    exact ⟨hn,Nat.succ_pos _,h.legal.2 n,p.lab_mem h.legal n⟩
  · intro i m g
    have t₁ := g.2.1
    have a := (t m.unpair.1).1 m.unpair.2 _ (Nat.sub_add_cancel (show 1 ≤ _ from t₁)).symm
    have r : Hit e m = guess x m.unpair.1 := match_right hd wrong_guesses a
      (Nat.zero_lt_of_lt g.1) g.2.2.1 (by simpa only [y,Hit] using g.2.2.2)
    dsimp only
    rw [r]
    exact pad_pref g.1

theorem eventual (h : Target x) (comp : Nat.Partrec φ) :
    ∃ N, ∀ n > N, code x n ∉ φ n := by
  obtain ⟨d,hd,v,w⟩ := avoid h (wrong x φ) (wrong_size h.legal φ)
  by_contra! often
  have q := h.exclude _ (follow_path _ hd) (decode h hd w comp often)
  have g := route_tr (TR.refl x) q
  rw [route_follow h.legal.1 hd] at g
  exact v g

end Escape

/-- An eventually different function with respect to *partial*
computable predictors. -/
theorem Target.avoidance (h : Target x) :
    ∃ f : RealN, f ≼ₜ x ∧ ∀ φ, Nat.Partrec φ → ∃ N, ∀ n > N, f n ∉ φ n :=
  ⟨Escape.code x, Escape.guess_tr x,fun _ => Escape.eventual h⟩

/-- The diagonal of mathlib's standard enumeration of partial recursive functions. -/
def diagonal (n : ℕ) : Part ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code n).eval n

theorem diagonal_part : Nat.Partrec diagonal :=
  Partrec.nat_iff.mp (Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) Computable.id)

def DNR (f : RealN) : Prop := ∀ n, f n ∉ diagonal n

theorem Target.dnr (h : Target x) : ∃ f, f ≼ₜ x ∧ DNR f := by
  obtain ⟨f,t,d⟩ := h.avoidance
  obtain ⟨N,b⟩ := d _ diagonal_part
  have e (i : ℕ) : ∃ k : ℕ, k ∉ diagonal i := by
    by_cases g : 0 ∈ diagonal i
    · exact ⟨1,fun h => Nat.zero_ne_one (Part.mem_unique g h)⟩
    · exact ⟨0,g⟩
  choose a ha using e
  let g (i : ℕ) := mux (N < i) (f i) (pad (pref a (N+1)) i)
  refine ⟨g,?_,?_⟩
  · have c : C fun p : ℕ × ℕ => mux (N < p.1) p.2 (pad (pref a (N+1)) p.1) := by fun_prop
    exact (c.compR (C.id.rel.pair ((R.oracle _).trans t))).toTR
  · intro i
    by_cases l : N < i
    · simpa [g,mux,l] using b _ l
    · simpa [g,mux,l,pad_pref (show i < N+1 by omega)] using ha i

/-- A map on program indices which changes the partial function computed. -/
def FPF (f : RealN) : Prop :=
  ∀ n, (Denumerable.ofNat Nat.Partrec.Code (f n)).eval ≠
    (Denumerable.ofNat Nat.Partrec.Code n).eval

theorem Target.fixedPointFree (h : Target x) : ∃ f, f ≼ₜ x ∧ FPF f := by
  obtain ⟨g,u,b⟩ := h.dnr
  let c := fun i => Encodable.encode (Nat.Partrec.Code.const i)
  have a : C c := by
    change C (fun i => Encodable.encode (Nat.Partrec.Code.const i))
    unfold C
    exact (Primrec.encode.comp Nat.Partrec.Code.primrec_const).to_comp
  refine ⟨fun n => c (g n),(a.compR ((R.oracle g).trans u)).toTR,?_⟩
  intro n e
  apply b n
  unfold diagonal
  rw [← e]
  simp [c,Nat.Partrec.Code.eval_const]

end Yates
