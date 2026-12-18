import Yates.ColorDensity

/-!
# A uniform enumeration of oracle computations

On input i, a finite oracle string w supplies both a time bound and prefixes.
An ordinary program on (i, prefix) may signal success with a positive answer.
Taking the earliest successful stage makes the oracle computation persistent.
The enumeration contains a realizer for every total oracle computation.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R TR dProd dList dFinset
variable {x y z : RealN} {e i j k m n s t : ℕ} {w : Word} {I X Y Z : Type} [D I] [D X] [D Y] [D Z]

open Numbering Nat.Partrec Denumerable

def runAt (e i : ℕ) (w : Word) : ℕ :=
  (Finset.range (w.length+1)).sup fun k => approx e w.length (num (i,w.take k))

@[fun_prop] theorem runAtC {a b : I → ℕ} {u : I → Word} (ha : C a) (hb : C b) (hu : C u) :
    C fun r => runAt (a r) (b r) (u r) := by unfold runAt; fun_prop

def progAt (e : ℕ) : Prog := ⟨fun p => runAt e p.1 p.2,by fun_prop⟩

@[fun_prop] theorem foundAtC {a b : I → ℕ} {u : I → Word} (ha : C a) (hb : C b) (hu : C u) :
    C fun r => Found (progAt (a r)) (b r) (u r) := by
  have c : C fun r => ExLT ((u r).length+1) fun k =>
      runAt (a r) (b r) ((u r).take k) ≠ 0 := by fun_prop
  exact c.of_eq (by simp [Found,ExLT,Nat.lt_succ_iff,progAt])

@[fun_prop] theorem ansAtC {a b : I → ℕ} {u : I → Word} (ha : C a) (hb : C b) (hu : C u) :
    C fun r => ans (progAt (a r)) (b r) (u r) := by
  let p (r : I) (k : ℕ) := k ≤ (u r).length ∧ runAt (a r) (b r) ((u r).take k) ≠ 0
  have he (r : I) : ∃ k, p r k ∨ ¬Found (progAt (a r)) (b r) (u r) := by
    by_cases h : Found (progAt (a r)) (b r) (u r)
    · obtain ⟨k,hk⟩ := h; exact ⟨k,.inl hk⟩
    · exact ⟨0,.inr h⟩
  have h' : C fun r => Nat.find (he r) := by
    refine C.findN (p:=fun r k => p r k ∨ ¬Found (progAt (a r)) (b r) (u r)) ?_ he
    unfold p; fun_prop
  have c : C fun r => mux (Found (progAt (a r)) (b r) (u r))
      (runAt (a r) (b r) ((u r).take (Nat.find (he r)))) 0 := by fun_prop
  refine c.of_eq (fun r => ?_)
  unfold mux ans
  split
  · next h =>
    have eq : Nat.find (he r) = Nat.find h := Nat.find_congr' (by simp only [p,h,not_true_eq_false,or_false]; rfl)
    rw [eq]; rfl
  · next h => simp [h]

def Stops (x : RealN) (e i s : ℕ) := ans (progAt e) i (pref x s) ≠ 0

theorem Stops.mono (h : Stops x e i s) (b : s ≤ t) : Stops x e i t := by
  have a : ans (progAt e) i ((pref x t).take s) ≠ 0 := by rwa [take_pref x b]
  unfold Stops; rw [ans_mono a]; exact a

def Halt (x : RealN) (e i : ℕ) := ∃ s, Stops x e i s

theorem read_positive (h : Stops x e i s) :
    ∃ k, ans (progAt e) i (pref x s) ∈ prog e (num (i,pref x k)) := by
  obtain ⟨m,b,a,_⟩ := ans_of (ans_ne.mp h)
  rw [len_pref] at b
  rw [take_pref x b] at a
  change _ = runAt e i (pref x m) at a
  unfold runAt at a
  rw [len_pref] at a
  obtain ⟨k,b,r⟩ := Finset.exists_mem_eq_sup (Finset.range (m+1))
    ⟨0,Finset.mem_range.mpr (by omega)⟩ (fun k => approx e m (num (i,(pref x m).take k)))
  rw [r,take_pref x (Nat.lt_succ_iff.mp (Finset.mem_range.mp b))] at a
  refine ⟨k,Code.evaln_sound (k:=m) (mem_iff.mpr ?_)⟩
  unfold Stops at h
  unfold approx at a
  omega

theorem halt_iff :
    Halt x e i ↔ ∃ k a, a ∈ prog e (num (i,pref x k)) ∧ a ≠ 0 := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨k,a⟩ := read_positive h
    exact ⟨_,_,a,h⟩
  · rintro ⟨k,a,r,b⟩
    obtain ⟨t,g⟩ := Code.evaln_complete.mp r
    let s := max k t
    have u : k ≤ s := le_max_left _ _
    have v : t ≤ s := le_max_right _ _
    refine ⟨s,ans_ne.mpr ⟨s,by simp,?_⟩⟩
    change runAt e i ((pref x s).take s) ≠ 0
    rw [take_pref x le_rfl]
    unfold runAt
    rw [len_pref]
    apply Nat.ne_of_gt
    apply lt_of_lt_of_le _ (Finset.le_sup (f:=fun j => approx e s (num (i,(pref x s).take j)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le u)))
    dsimp only
    rw [take_pref x u]
    unfold approx
    rw [mem_iff.mp (Code.evaln_mono v g)]
    omega

/-- Parameterized compiler, with a natural number parameter. -/
theorem compile {f : ℕ → ℕ → Word → ℕ}
    (c : C fun z : ℕ × ℕ × Word => f z.1 z.2.1 z.2.2) :
    ∃ d : ℕ → ℕ, C d ∧ ∀ a i w, prog (d a) (num (i,w)) = Part.some (f a i w) := by
  obtain ⟨g,h⟩ := Code.exists_code.mp (Partrec.nat_iff.mp c.run)
  refine ⟨fun a => Encodable.encode (g.curry a),?_,fun a i w => ?_⟩
  · unfold C
    exact (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const g) Primrec.id)).to_comp
  · simp only [prog,ofNat_encode,Code.eval_curry,h,tot]
    have eq : Nat.pair a (num (i,w)) = num (a,i,w) := rfl
    rw [eq]
    change Part.some (f (readN (X:=ℕ × ℕ × Word) (num (a,i,w))).1
      (readN (X:=ℕ × ℕ × Word) (num (a,i,w))).2.1 (readN (X:=ℕ × ℕ × Word) (num (a,i,w))).2.2) = _
    rw [D.read_num]

theorem universal (h : y ≼ₜ x) : ∃ e, Computes (progAt e) x y := by
  obtain ⟨p,q⟩ := h.program
  obtain ⟨d,_,a⟩ := compile (f:=fun _ i w => ans p i w) (by fun_prop)
  refine ⟨d 0,fun i => ?_⟩
  obtain ⟨k,b⟩ := q i
  have r : Halt x (d 0) i := halt_iff.mpr ⟨k,y i+1,by rw [a,b]; simp,by omega⟩
  obtain ⟨s,t⟩ := r
  obtain ⟨j,l⟩ := read_positive t
  rw [a,Part.mem_some_iff] at l
  exact ⟨s,l.trans (q.sound (l ▸ (show ans (progAt (d 0)) i (pref x s) ≠ 0 from t)))⟩

theorem search_compile {P : I → X → Prop} (p : R x fun r : I × X => P r.1 r.2) :
    ∃ e : ℕ, ∀ a, Halt x e (num a) ↔ ∃ j, P a j := by
  unfold R at p
  obtain ⟨g,h⟩ := p.program
  let f (a : ℕ) (w : Word) :=
    pn (ExLT (w.length+1) fun j => ans g (Nat.pair a j) w = 2)
  have c : C fun z : ℕ × ℕ × Word => f z.2.1 z.2.2 := by
    change C fun z : ℕ × ℕ × Word => num
      (ExLT (z.2.2.length+1) fun j => ans g (Nat.pair z.2.1 j) z.2.2 = 2)
    fun_prop
  obtain ⟨d,_,b⟩ := compile (f:=fun _ => f) c
  refine ⟨d 0,fun a => ?_⟩
  rw [halt_iff]
  have r (k : ℕ) : readN (X:=I × X) (Nat.pair (num a) k) = (a,readN k) := by
    unfold dProd
    change (readN (Nat.pair (num a) k).unpair.1,readN (Nat.pair (num a) k).unpair.2) = _
    simp
  constructor
  · rintro ⟨s,u,y,q⟩
    rw [b,Part.mem_some_iff] at y
    subst u
    change num (ExLT ((pref x s).length+1) fun j => ans g (Nat.pair (num a) j) (pref x s) = 2) ≠ 0 at q
    rw [Ne,num_zero,not_not] at q
    obtain ⟨k,_,v⟩ := q
    have l := h.sound (i:=Nat.pair (num a) k) (m:=s) (by rw [v]; omega)
    rw [r,v] at l
    exact ⟨readN k, (num_one _).mp (by dsimp at l; omega)⟩
  · rintro ⟨j,q⟩
    obtain ⟨m,v⟩ := h (Nat.pair (num a) (num j))
    simp only [r,D.read_num,(num_one _).mpr q] at v
    let s := max m (num j)
    refine ⟨s,_,by rw [b]; exact Part.mem_some _,?_⟩
    change num (ExLT ((pref x s).length+1) fun j => ans g (Nat.pair (num a) j) (pref x s) = 2) ≠ 0
    rw [Ne,num_zero,not_not]
    refine ⟨num j,by rw [len_pref]; exact Nat.lt_succ_of_le (le_max_right _ _),?_⟩
    have u : (pref x s).take m = pref x m := take_pref x (le_max_left _ _)
    dsimp only
    rw [ans_mono (e:=g) (i:=Nat.pair (num a) (num j)) (w:=pref x s) (m:=m) (by rw [u,v]; omega),u,v]

theorem specialize (e : ℕ) :
    ∃ d : ℕ → ℕ, C d ∧ ∀ a i, Halt x (d a) i ↔ Halt x e (Nat.pair a i) := by
  obtain ⟨d,c,b⟩ := compile (f:=fun a i w => ans (progAt e) (Nat.pair a i) w) (by fun_prop)
  refine ⟨d,c,fun a i => ?_⟩
  rw [halt_iff]
  simp only [b,Part.mem_some_iff,exists_eq_left]
  rfl

end Yates
