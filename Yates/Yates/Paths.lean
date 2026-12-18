import Yates.Levels

/-!
# Label paths and the degree argument

The no-triangle and linearity properties of the incidence systems turn pairwise
intersection into a common path. The Target lemmas at the end give the degree
argument without using the internal details of the forcing construction.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R dProd dList dFinset

def walk (h u : Word) : Word :=
  pref (fun i => lab (labels (pad h i)) (u.take (i+1))) h.length

def V (h : Word) := (Addr h.length).image (walk h)

def addr (h w : Word) : Word :=
  pick ((Addr h.length).filter fun u => walk h u = w)

def follow (x d : RealN) : RealN := fun i => lab (labels (x i)) (pref d (i+1))
def route (x y : RealN) : RealN :=
  fun i => pad (addr (pref x (i+1)) (pref y (i+1))) i

def Legal (x : RealN) := Fits widths x ∧ ∀ n, (pref x n,labels (x n)) ∈ edges n
def Path (x y : RealN) := ∀ n, pref y n ∈ V (pref x n)

variable {I : Type} [D I] {m n i r : ℕ} {h u v w : Word} {x y z d : RealN}

@[fun_prop] theorem C.walkC {f g : I → Word} (hf : C f) (hg : C g) :
    C fun i => walk (f i) (g i) := by unfold walk; fun_prop
@[fun_prop] theorem C.VC : C V := by unfold V; fun_prop
@[fun_prop] theorem C.addrC {f g : I → Word} (hf : C f) (hg : C g) :
    C fun i => Yates.addr (f i) (g i) := by unfold Yates.addr; fun_prop

theorem EC.legal : EC {x | Legal x} := by
  have r : EC {x | ∀ n, (pref x n,labels (x n)) ∈ edges n} := by
    refine EC.of_test (u:=fun n => n+1)
      (p:=fun q => (q.2.take q.1,labels (pad q.2 q.1)) ∈ edges q.1) (by fun_prop)
      (by fun_prop) ?_
    simp [take_pref _ (Nat.le_succ _),pad_pref]
  exact (EC.fitsC C.widthsC).inter r

theorem Fits.hist (hx : Fits widths x) (n : ℕ) : Yates.pref x n ∈ H n := by rw [H_vec]; exact hx.pref _
theorem Legal.hist (hx : Legal x) (n : ℕ) : pref x n ∈ H n := hx.1.hist _

@[simp] theorem walk_len (h u : Word) : (walk h u).length = h.length := len_pref _ _

theorem walk_at (u : Word) (a : i < h.length) :
    pad (walk h u) i = lab (labels (pad h i)) (u.take (i+1)) := pad_pref a

theorem walk_take (h u : Word) (m : ℕ) :
    (walk h u).take m = walk (h.take m) (u.take m) := by
  unfold walk
  have e (f : ℕ → ℕ) : (pref f h.length).take m = pref f (min m h.length) := by
    rw [← take_pref f (min_le_right m h.length)]
    rcases le_total m h.length with a|a
    · rw [min_eq_left a]
    · rw [min_eq_right a, List.take_of_length_le (by simpa using a),
        List.take_of_length_le (by simp)]
  rw [e,List.length_take]
  apply pref_eq.mpr
  intro i hi
  obtain ⟨t,b⟩ := lt_min_iff.mp hi
  have c : pad (h.take m) i = pad h i := by
    unfold pad
    rw [getD_lt (by simp [t,b]),getD_lt b,List.getElem_take]
  rw [c,List.take_take,min_eq_left t]

theorem walk_last (a : h.length = n) (r : ℕ) (u : Word) :
    walk (h ++ [r]) u = walk h (u.take n) ++
      [lab (labels r) (u.take (n+1))] := by
  let f := fun i => lab (labels (pad (h ++ [r]) i)) (u.take (i+1))
  have len : (h ++ [r]).length = n+1 := by simp [a]
  have p : pref f n = walk h (u.take n) := by
    rw [← take_pref f (show n ≤ (h ++ [r]).length by omega)]
    change (walk (h ++ [r]) u).take n = _
    rw [walk_take,← a,List.take_left]
  have t : pad (h ++ [r]) n = r := by
    rw [pad,getD_lt (by omega)]
    simp [← a]
  change pref f (h ++ [r]).length = _
  rw [len,pref_succ,p]
  simp [f,t]
theorem memV (h w) : w ∈ V h ↔ ∃ u ∈ Addr h.length, walk h u = w := Finset.mem_image
theorem V_len (a : w ∈ V h) : w.length = h.length := by
  obtain ⟨u,_,rfl⟩ := (memV _ _).mp a; simp
theorem V_addr (a : w ∈ V h) : addr h w ∈ Addr h.length ∧ walk h (addr h w) = w := by
  obtain ⟨u,hu,e⟩ := (memV _ _).mp a
  exact Finset.mem_filter.mp (pick_mem ⟨u,Finset.mem_filter.mpr ⟨hu,e⟩⟩)
theorem walk_mem (h : Word) (a : u ∈ Addr h.length) : walk h u ∈ V h :=
  Finset.mem_image_of_mem _ a
theorem V_nonempty (h : Word) : (V h).Nonempty :=
  (addr_ne h.length).image _
theorem V_card_le (h : Word) : (V h).card ≤ 2^h.length :=
  Finset.card_image_le.trans (card_Addr _).le

theorem V_take (a : w ∈ V h) (e : m ≤ h.length) : w.take m ∈ V (h.take m) := by
  obtain ⟨u,hu,rfl⟩ := (memV _ _).mp a
  rw [walk_take]
  exact walk_mem _ (by rw [List.length_take,min_eq_left e]; exact addr_take hu e)

theorem H_addr {i} (a : h ∈ H n) (b : u ∈ Addr h.length) (hi : i < n) :
    pad (walk h u) i ∈ vals (labels (pad h i)) := by
  have r := H_len a
  rw [walk_at u (by omega)]
  exact (width_spec (H_row a i hi)).1.val (addr_take b (by omega))

theorem V_sub (a : h ∈ H n) : V h ⊆ W n := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := (memV _ _).mp hw
  have c : pref (pad (walk h u)) n = walk h u := by
    have l := (walk_len h u).trans (H_len a)
    rw [← l,pref_pad]
  exact c ▸ (show pref (pad (walk h u)) n ∈ W n from
    pref_vec.mpr fun i hi => (width_spec (H_row a i hi)).1.2.1 (H_addr a hu hi))

theorem addr_of_eq (a : h ∈ H n) (p : u ∈ Addr h.length) (q : v ∈ Addr h.length)
    (e : walk h u = walk h v) : u = v := by
  obtain rfl := H_len a
  by_cases t : h.length = 0
  · have a := addr_len p; have b := addr_len q
    simp [List.length_eq_zero_iff.mp (a.trans t),List.length_eq_zero_iff.mp (b.trans t)]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero t
    have b : k < h.length := by omega
    have l := congrArg (fun w => pad w k) e
    dsimp only at l
    rw [walk_at u b,walk_at v b] at l
    have r := (width_spec (H_row a k b)).1.injective (addr_take p b) (addr_take q b) l
    rwa [List.take_of_length_le (by rw [addr_len p,hk]),
         List.take_of_length_le (by rw [addr_len q,hk])] at r

theorem addr_walk (a : h ∈ H n) (p : u ∈ Addr h.length) :
    addr h (walk h u) = u :=
  addr_of_eq a (V_addr (walk_mem h p)).1 p (V_addr (walk_mem h p)).2

theorem addr_take_eq (a : h ∈ H n) (b : w ∈ V h) (le : m ≤ n) :
    addr (h.take m) (w.take m) = (addr h w).take m := by
  obtain ⟨u,p,rfl⟩ := (memV _ _).mp b
  have t : m ≤ h.length := by rwa [H_len a]
  rw [walk_take,addr_walk a p]
  exact addr_walk (H_take a le) (by rw [List.length_take,min_eq_left t]; exact addr_take p t)

theorem follow_pref (x d : RealN) (n : ℕ) :
    pref (follow x d) n = walk (pref x n) (pref d n) := by
  unfold walk; rw [len_pref]
  apply pref_eq.mpr
  intro i hi
  rw [pad_pref hi,take_pref d hi]
  rfl

theorem follow_path (x : RealN) (hd : Binary d) : Path x (follow x d) := by
  intro n
  rw [follow_pref]
  exact walk_mem _ (by rw [len_pref]; exact addr_pref hd n)

theorem route_pref (a : Fits widths x) (p : Path x y) (n : ℕ) :
    pref (route x y) n = addr (pref x n) (pref y n) := by
  have e : (addr (pref x n) (pref y n)).length = n :=
    (addr_len (V_addr (p n)).1).trans (len_pref _ _)
  apply List.ext_getElem (by simp [e])
  intro i hi hi'
  have t : i+1 ≤ n := by omega
  rw [get_pref,route]
  have b := addr_take_eq (a.hist n) (p n) t
  rw [take_pref x t,take_pref y t] at b
  rw [b,pad,getD_lt (by simp [e];omega),List.getElem_take]

theorem Path.binary (p : Path x y) (a : Fits widths x) : Binary (route x y) := by
  intro i
  have v := (V_addr (p (i+1))).1
  rw [← route_pref a p,len_pref] at v
  exact Finset.mem_range.mp (pref_vec.mp v i (by omega))

theorem Path.follow_route (p : Path x y) (a : Fits widths x) : follow x (route x y) = y := by
  apply pref_unique
  intro n
  rw [follow_pref,route_pref a p]
  exact (V_addr (p n)).2

theorem route_follow (a : Fits widths x) (hd : Binary d) : route x (follow x d) = d := by
  apply pref_unique
  intro n
  rw [route_pref a (follow_path _ hd),follow_pref]
  exact addr_walk (a.hist n) (by rw [len_pref]; exact addr_pref hd _)

attribute [local irreducible] TR
set_option maxHeartbeats 85000

theorem follow_tr (hx : x ≼ₜ z) (hd : d ≼ₜ z) : follow x d ≼ₜ z := by
  have hp : C (fun q : ℕ × Word => lab (labels q.1) q.2) := by fun_prop
  have hi : C (fun i : ℕ => i+1) := by fun_prop
  have r := hp.compR (((R.oracle x).trans hx).pair
    (((R.oracle d).trans hd).prefR.comp hi.rel))
  exact r.toTR

theorem route_tr (hx : x ≼ₜ z) (hy : y ≼ₜ z) : route x y ≼ₜ z := by
  have hp : C (fun q : ℕ × Word × Word => pad (addr q.2.1 q.2.2) q.1) := by fun_prop
  have hi : C (fun i : ℕ => i+1) := by fun_prop
  have r := ((R.oracle x).trans hx).prefR.comp hi.rel
  have s := ((R.oracle y).trans hy).prefR.comp hi.rel
  have k := hp.compR ((C.id (X:=ℕ)).rel.pair (r.pair s))
  exact k.toTR

theorem Path.fits (p : Path x y) (a : Fits widths x) : Fits Q y := by
  intro i
  have e := V_sub (a.hist (i+1)) (p _)
  exact pref_vec.mp e i (by omega)

theorem Path.limit {f g : ℕ → RealN} (hf : Tend f x) (hg : Tend g y)
    (h : ∀ n, ∀ᶠ j in U, pref (g j) n ∈ V (pref (f j) n)) : Path x y := by
  intro n
  obtain ⟨j,a,b,c⟩ := ((hf n).and ((hg n).and (h n))).exists
  rw [← a,← b]
  exact c

theorem walk_mem_last {v : Word} {a : ℕ} (hv : v ∈ V (h ++ [a])) (e : h.length = n) :
    ∃ u ∈ Addr (n+1), v = walk h (u.take n) ++ [lab (labels a) u] := by
  obtain ⟨u,h',rfl⟩ := (memV _ _).mp hv
  simp only [List.length_append,e,List.length_singleton] at h'
  exact ⟨u,h',by rw [walk_last e,List.take_of_length_le (addr_len h').le]⟩

theorem walk_snoc (h : Word) (r : ℕ) {u : Word} (hu : u ∈ Addr (h.length+1)) :
    walk (h ++ [r]) u = walk h (u.take h.length) ++ [lab (labels r) u] := by
  rw [walk_last rfl,List.take_of_length_le (addr_len hu).le]

theorem V_extend_one (a : w ∈ V h) (r : ℕ) : ∃ y, w ++ [y] ∈ V (h ++ [r]) := by
  obtain ⟨u,hu,rfl⟩ := (memV _ _).mp a
  have e : u ++ [0] ∈ Addr (h.length+1) := Addr_extend.mpr ⟨hu,by decide⟩
  have t := walk_mem (h ++ [r]) (u:=u ++ [0]) (by simpa using e)
  have k : (u ++ [0]).take h.length = u := by rw [← addr_len hu,List.take_left]
  rw [walk_snoc h r e,k] at t
  exact ⟨_,t⟩

theorem Path.lab_mem (p : Path x y) (hx : Legal x) (n : ℕ) :
    y n ∈ vals (labels (x n)) := by
  obtain ⟨u,hu,e⟩ := (memV _ _).mp (p (n+1))
  have t := H_addr (hx.hist _) hu (i:=n) (by omega)
  rwa [e,pad_pref (Nat.lt_succ_self n),pad_pref (Nat.lt_succ_self n)] at t

theorem Path.last_eq (p : Path x y) (q : Path x z) (hx : Legal x)
    (h : y n = z n) : pref y (n+1) = pref z (n+1) := by
  have hp := p (n+1)
  have hq := q (n+1)
  rw [pref_succ x] at hp hq
  obtain ⟨u,hu,e⟩ := walk_mem_last hp (len_pref _ _)
  obtain ⟨v,hv,e'⟩ := walk_mem_last hq (len_pref _ _)
  have he := (snoc_eq.mp ((pref_succ y n).symm.trans e)).2
  have he' := (snoc_eq.mp ((pref_succ z n).symm.trans e')).2
  have b := (width_spec (hx.1 n)).1.injective hu hv (he.symm.trans (h.trans he'))
  rw [e,e',b]

theorem Path.separate (p : Path x y) (q : Path x z) (hx : Legal x)
    (h : y ≠ z) : ∀ᶠ n in U, y n ≠ z n := by
  obtain ⟨m,hm⟩ := ne_pref h
  filter_upwards [late m] with n hn
  exact fun e => hm (pref_mono (p.last_eq q hx e) (by omega))

theorem sep_history (h : x ≠ y) : ∀ᶠ n in U,
    (pref x n,labels (x n)) ≠ (pref y n,labels (y n)) := by
  obtain ⟨m,hm⟩ := ne_pref h
  filter_upwards [late m] with n hn
  exact fun e => hm (pref_mono (congrArg Prod.fst e) hn)

theorem pair_path_unique {a b : RealN} (hx : Legal x) (hy : Legal y) (h : x ≠ y)
    (px : Path x a) (py : Path y a) (qx : Path x b) (qy : Path y b) : a = b := by
  by_contra e
  obtain ⟨n,u,v⟩ := ((sep_history h).and (px.separate qx hx e)).exists
  have l := (rich n).2.1 _ (hx.2 n) _ (hy.2 n) u
  exact v (Finset.card_le_one.mp l _
    (Finset.mem_inter.mpr ⟨px.lab_mem hx n,py.lab_mem hy n⟩) _
    (Finset.mem_inter.mpr ⟨qx.lab_mem hx n,qy.lab_mem hy n⟩))

theorem triangle_path {a b c : RealN} (hx : Legal x) (hy : Legal y) (hz : Legal z)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (px : Path x a) (py : Path y a) (qy : Path y b) (qz : Path z b)
    (rz : Path z c) (rx : Path x c) : Path z a := by
  by_cases ab : a = b
  · exact ab.symm ▸ qz
  by_cases ca : c = a
  · exact ca ▸ rz
  have bc : b ≠ c := by
    intro e; subst c
    exact ab (pair_path_unique hx hy xy px py rx qy)
  obtain ⟨n,k,l,m,u,v,w⟩ := ((sep_history xy).and ((sep_history yz).and
    ((sep_history zx).and ((py.separate qy hy ab).and
    ((qz.separate rz hz bc).and (rx.separate px hx ca)))))).exists
  have t := (rich n).2.2.1 _ (hx.2 n) _ (hy.2 n) _ (hz.2 n) ⟨k,l,m⟩
    (a n) (Finset.mem_inter.mpr ⟨px.lab_mem hx n,py.lab_mem hy n⟩)
    (b n) (Finset.mem_inter.mpr ⟨qy.lab_mem hy n,qz.lab_mem hz n⟩)
    (c n) (Finset.mem_inter.mpr ⟨rz.lab_mem hz n,rx.lab_mem hx n⟩)
  exact False.elim (t.elim u (fun e => e.elim v w))

def Meet (x y : RealN) := ∃ z, Path x z ∧ Path y z

theorem common_path {P : Set RealN} (L : ∀ t ∈ P, Legal t)
    (M : ∀ v ∈ P, ∀ w ∈ P, Meet v w)
    (hx : x ∈ P) (hy : y ∈ P) (ne : x ≠ y) : ∃ a, ∀ t ∈ P, Path t a := by
  obtain ⟨a,px,py⟩ := M _ hx _ hy
  refine ⟨a,fun z hz => ?_⟩
  by_cases yz : y = z
  · exact yz ▸ py
  by_cases zx : z = x
  · exact zx.symm ▸ px
  obtain ⟨b,qy,qz⟩ := M _ hy _ hz
  obtain ⟨c,rz,rx⟩ := M _ hz _ hx
  exact triangle_path (L _ hx) (L _ hy) (L _ hz) ne yz zx px py qy qz rz rx

theorem extract_words {l : ℕ → Word} {m : ℕ → ℕ} (h : ∀ j, l j ∈ W (m j))
    (e : ∀ j, j ≤ m j) : ∃ z, Tend (fun j => pad (l j)) z := by
  apply extract
  intro i
  refine ⟨Q i,?_⟩
  filter_upwards [later i] with j hj
  exact vec_pad (s:=Q) (h j) _ (hj.trans_le (e j))

theorem lim_memV {l : ℕ → Word} {f : ℕ → RealN} {m : ℕ → ℕ}
    (h : ∀ j, l j ∈ V (pref (f j) (m j))) (e : ∀ j, j ≤ m j)
    (t : Tend f x) (u : Tend (fun j => pad (l j)) y) : Path x y := by
  apply Path.limit t u
  intro n
  filter_upwards [late n] with j hj
  have a := hj.trans (e j)
  have b : n ≤ (pref (f j) (m j)).length := by simpa using a
  have v := V_take (h j) b
  rw [take_pref _ a] at v
  rw [pref_pad_of_le (by rwa [V_len (h j)])]
  exact v

theorem meet_of_levels {m : ℕ → ℕ} (e : ∀ j, j ≤ m j) (hx : Fits widths x)
    (h : ∀ j, ¬Disjoint (V (pref x (m j))) (V (pref y (m j)))) : Meet x y := by
  choose l u v using fun j => Finset.not_disjoint_iff.mp (h j)
  obtain ⟨z,t⟩ := extract_words (fun j => V_sub (hx.hist _) (u j)) e
  exact ⟨z,lim_memV (f:=fun _ => x) u e (fun _ => by simp) t,
    lim_memV (f:=fun _ => y) v e (fun _ => by simp) t⟩

def commonWords (r n : ℕ) (s : Finset Word) : Finset Word :=
  (((s.product s).filter (fun q => n < r ∨ q.1.take r ≠ q.2.take r)).biUnion
    (fun q => V (q.1.take n) ∩ V (q.2.take n))) ∩ W n

@[fun_prop] theorem C.commonC (r : ℕ) {n : I → ℕ} {s : I → Finset Word} (hn : C n) (hs : C s) :
    C fun i => commonWords r (n i) (s i) := by unfold commonWords; fun_prop

@[simp] theorem mem_prod {X Y : Type} {s : Finset X} {t : Finset Y} {z : X × Y} :
    z ∈ s.product t ↔ z.1 ∈ s ∧ z.2 ∈ t := Finset.mem_product

theorem mem_commonWords {s : Finset Word} :
    w ∈ commonWords r n s ↔ w ∈ W n ∧ ∃ a ∈ s, ∃ b ∈ s,
      (n < r ∨ a.take r ≠ b.take r) ∧ w ∈ V (a.take n) ∧ w ∈ V (b.take n) := by
  simp only [commonWords,Finset.mem_inter,Finset.mem_biUnion,Finset.mem_filter,mem_prod]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨⟨ha,hb⟩,k⟩,x,y⟩,e⟩
    exact ⟨e,a,ha,b,hb,k,x,y⟩
  · rintro ⟨e,a,ha,b,hb,k,x,y⟩
    exact ⟨⟨(a,b),⟨⟨ha,hb⟩,k⟩,x,y⟩,e⟩

theorem Approx.common_compute {P : Set RealN} (A : Approx P) (p : Table)
    (L : ∀ t ∈ P, Legal t)
    (hx : x ∈ P) (hy : y ∈ P) (ne : x ≠ y) (eq : p.eval y = p.eval x)
    (h : ∀ t ∈ P, p.eval t = p.eval x → Path t z) : z ≼ₜ p.eval x := by
  obtain ⟨r,hr⟩ := ne_pref ne
  let F := A.slice p (p.eval x)
  have c : C (fun q : ℕ × Finset Word => commonWords r q.1 q.2) := by fun_prop
  have t := c.compR ((C.id (X:=ℕ)).rel.pair (A.sliceR p (p.eval x)))
  apply unique_of_finite t
  · intro n
    have a : pref y (max n (p.bound n)) ∈ F n := by
      unfold F; rw [← eq]; exact A.slice_mem p hy n
    refine mem_commonWords.mpr ⟨((h _ hx rfl).fits (L _ hx).1).pref n,
      _, A.slice_mem p hx n, _,a,?_,?_,?_⟩
    · by_cases b : n < r
      · exact Or.inl b
      · have l : r ≤ max n (p.bound n) := by omega
        right; rwa [take_pref x l,take_pref y l]
    · rw [take_pref x (le_max_left _ _)]; exact h _ hx rfl n
    · rw [take_pref y (le_max_left _ _)]; exact h _ hy eq n
  · intro l hl
    have b j := mem_commonWords.mp (hl j)
    choose u hu v hv e a d using fun j => (b j).2
    obtain ⟨x',hx',ex',tx⟩ := A.slice_lim p hu
    obtain ⟨y',hy',ey',ty⟩ := A.slice_lim p hv
    have su (j) : j ≤ (u j).length := by
      rw [A.len (Finset.mem_filter.mp (hu j)).1]; exact le_max_left _ _
    have sv (j) : j ≤ (v j).length := by
      rw [A.len (Finset.mem_filter.mp (hv j)).1]; exact le_max_left _ _
    have neq : x' ≠ y' := by
      rintro rfl
      obtain ⟨j,hj,h₁,h₂⟩ := ((late r).and ((tx r).and (ty r))).exists
      rw [pref_pad_of_le (hj.trans (su j))] at h₁
      rw [pref_pad_of_le (hj.trans (sv j))] at h₂
      exact ((e j).resolve_left (not_lt.mpr hj)) (h₁.trans h₂.symm)
    obtain ⟨z',tz⟩ := extract_words (m:=fun i => i) (fun j => (b j).1) (fun _ => le_rfl)
    have px : Path x' z' := lim_memV (m:=fun i => i)
      (fun j => by rw [pref_pad_of_le (su j)]; exact a j) (fun _ => le_rfl) tx tz
    have py : Path y' z' := lim_memV (m:=fun i => i)
      (fun j => by rw [pref_pad_of_le (sv j)]; exact d j) (fun _ => le_rfl) ty tz
    have k := pair_path_unique (L _ hx') (L _ hy') neq px py (h _ hx' ex') (h _ hy' ey')
    exact k ▸ tz

/-- The output requirement for binary tables. Either the value is
computable, or its entire fiber in a fixed compact class has the
pairwise intersection property. -/
def Handles (p : Table) (x : RealN) : Prop :=
  C (p.eval x) ∨ ∃ P : Set RealN, x ∈ P ∧ EC P ∧ (∀ t ∈ P, Legal t) ∧
    ∀ a ∈ P, ∀ b ∈ P, p.eval a = p.eval b → Meet a b

theorem Handles.path_or_inverse {p : Table} (h : Handles p x) (nc : ¬p.eval x ≼ₜ Zero)
    (ni : ¬x ≼ₜ p.eval x) : ∃ z, Path x z ∧ z ≼ₜ p.eval x := by
  rcases h with hc|⟨P,hx,hP,L,M⟩
  · exact (nc (TR.bottom_iff.mpr hc)).elim
  obtain ⟨A⟩ := hP.approx C.widthsC (fun t ht => (L _ ht).1)
  have e : ∃ y ∈ P, p.eval y = p.eval x ∧ x ≠ y := by
    by_contra! k
    exact ni (A.inverse p hx (fun y hy t => (k _ hy t).symm))
  obtain ⟨y,hy,t,ne⟩ := e
  let F := {a | a ∈ P ∧ p.eval a = p.eval x}
  obtain ⟨z,hz⟩ := common_path (P:=F) (fun _ k => L _ k.1)
    (fun _ a _ b => M _ a.1 _ b.1 (a.2.trans b.2.symm)) ⟨hx,rfl⟩ ⟨hy,t⟩ ne
  exact ⟨z,hz x ⟨hx,rfl⟩,A.common_compute p L hx hy ne t (fun _ h r => hz _ ⟨h,r⟩)⟩

structure Target (x : RealN) : Prop where
  legal : Legal x
  noncomp : ¬x ≼ₜ Zero
  bound : TTBelow x
  handles : ∀ p : Table, Handles p.bits x
  recover : ∀ p : Table, x ≼ₜ follow x (p.bits.eval x)
  exclude : ∀ y, Path x y → x ≼ₜ y → y ≼ₜ x

theorem Target.minimal (h : Target x) : Minimal x := by
  refine ⟨h.noncomp, fun y hy => ?_⟩
  by_contra! k
  have a : graph y ≼ₜ x := (graph_tr _).trans hy
  obtain ⟨p,hp⟩ := h.bound _ a
  have eq : p.bits.eval x = graph y :=
    (Table.bits_eq_of_binary (by rw [hp]; exact graph_binary _)).trans hp
  have b : ¬p.bits.eval x ≼ₜ Zero := by
    rw [eq]; exact fun e => k.1 ((tr_graph y).trans e)
  have c : ¬x ≼ₜ p.bits.eval x := by
    rw [eq]; exact fun e => k.2 (e.trans (graph_tr _))
  obtain ⟨v,hv,t⟩ := (h.handles p).path_or_inverse b c
  rw [eq] at t
  have r := route_tr (TR.refl x) (t.trans a)
  obtain ⟨q,hq⟩ := h.bound _ r
  have u : q.bits.eval x = route x v :=
    (Table.bits_eq_of_binary (by rw [hq]; exact hv.binary h.legal.1)).trans hq
  have z := h.recover q
  rw [u,hv.follow_route h.legal.1] at z
  exact k.2 (z.trans (t.trans (graph_tr y)))

theorem Target.cups (h : Target x) (hy : Strict x y) :
    ∃ z, Strict z y ∧ ¬ z ≼ₜ x ∧ ¬ x ≼ₜ z := by
  let d := graph y
  let z := follow x d
  have a : z ≼ₜ y := follow_tr hy.1 (graph_tr _)
  have b : ¬z ≼ₜ x := by
    intro e
    have t : route x z ≼ₜ x := route_tr (TR.refl _) e
    rw [route_follow h.legal.1 (graph_binary y)] at t
    exact hy.2 ((tr_graph _).trans t)
  have c : ¬x ≼ₜ z := fun e => b (h.exclude z (follow_path _ (graph_binary _)) e)
  exact ⟨z,⟨a,fun e => c (hy.1.trans e)⟩,b,c⟩

theorem Target.no_cover (h : Target x) : ¬ ∃ y, StrongMinimalCover x y := by
  rintro ⟨y,hy,t⟩
  obtain ⟨z,hz,e,_⟩ := h.cups hy
  exact e (t _ hz)
end Yates
