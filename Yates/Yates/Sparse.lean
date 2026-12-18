import Yates.Compact
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-!
# Sparse incidence systems

Finite incidence lemma by a deterministic greedy construction.
Each row is a labelled matching from addresses to labels. A chosen edge
must avoid creating cycles of lengths two and three in the hypergraph.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace Yates

attribute [local irreducible] C R dProd dList dFinset

abbrev Link := Finset (Word × ℕ)
abbrev Edge := Word × Link
abbrev Pool := Finset Edge

def vals (g : Link) : Finset ℕ := g.image Prod.snd
def source (g : Link) : Finset Word := g.image Prod.fst

/-- A tuple enumerated by the elements of A. -/
def Tuple (A : Finset Word) (Q : Finset ℕ) (g : Link) : Prop :=
  source g = A ∧ vals g ⊆ Q ∧ g.card = A.card ∧ (vals g).card = A.card

def Linear (E : Pool) : Prop :=
  All E (fun a => All E (fun b => IfP (a ≠ b)
    (((vals a.2) ∩ (vals b.2)).card ≤ 1)))

def Acyclic3 (E : Pool) : Prop :=
  All E (fun a => All E (fun b => All E (fun c =>
    IfP (a ≠ b ∧ b ≠ c ∧ c ≠ a)
    (All (vals a.2 ∩ vals b.2) (fun x =>
      All (vals b.2 ∩ vals c.2) (fun y =>
        All (vals c.2 ∩ vals a.2) (fun z => x = y ∨ y = z ∨ z = x)))))))

def Dense (A : Finset Word) (Q : Finset ℕ) (l : ℕ) (g : Link) :=
  All A (fun a => l ≤ (Q.filter (fun j => (a,j) ∈ g)).card)

def Rich (H A : Finset Word) (Q : Finset ℕ) (l : ℕ) (E : Pool) :=
  All E (fun e => e.1 ∈ H ∧ Tuple A Q e.2) ∧ Linear E ∧ Acyclic3 E ∧
    All H (fun h => All ((A.product Q).powerset) (fun g =>
      IfP (Dense A Q l g) (Ex E (fun e => e.1 = h ∧ e.2 ⊆ g))))

namespace Inc

variable {A H : Finset Word} {Q : Finset ℕ} {E : Pool} {a b c : Edge} {x y z l d D : ℕ}

def incident (E : Pool) (x : ℕ) : Pool := E.filter fun e => x ∈ vals e.2
def near (E : Pool) (x : ℕ) := (incident E x).biUnion fun e => vals e.2
def ball (E : Pool) (x : ℕ) := insert x ((near E x).biUnion (near E))
def Safe (E : Pool) (t : Finset ℕ) := ∀ x ∈ t, ∀ y ∈ t, x ≠ y → y ∉ ball E x

theorem near_of (ha : a ∈ E) (hx : x ∈ vals a.2) (hy : y ∈ vals a.2) : y ∈ near E x :=
  Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha,hx⟩,hy⟩

theorem ball_of (xy : y ∈ near E x) (yz : z ∈ near E y) : z ∈ ball E x :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,xy,yz⟩)

theorem near_symm (h : y ∈ near E x) : x ∈ near E y := by
  obtain ⟨e,he,t⟩ := Finset.mem_biUnion.mp h
  exact near_of (Finset.mem_filter.mp he).1 t (Finset.mem_filter.mp he).2

theorem ball_symm (h : y ∈ ball E x) : x ∈ ball E y := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Finset.mem_insert_self _ _
  · obtain ⟨b,r,s⟩ := Finset.mem_biUnion.mp h
    exact ball_of (near_symm s) (near_symm r)

theorem Safe.insert {t : Finset ℕ} (h : Safe E t) (hx : x ∉ t.biUnion (ball E)) :
    Safe E (Insert.insert x t) := by
  intro a ha b hb e u
  simp only [Finset.mem_insert] at ha hb
  rcases ha with rfl|ha <;>
    rcases hb with rfl|hb
  · exact e rfl
  · exact hx (Finset.mem_biUnion.mpr ⟨_,hb,ball_symm u⟩)
  · exact hx (Finset.mem_biUnion.mpr ⟨_,ha,u⟩)
  · exact h a ha b hb e u

theorem pair_le (h : Safe E (vals a.2)) (hb : b ∈ E) :
    (vals a.2 ∩ vals b.2).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
  by_contra t
  exact h x hx y hy t (ball_of (near_of hb hx' hy') (near_of hb hy' hy'))

theorem linear_add (g : Linear E) (h : Safe E (vals a.2)) : Linear (insert a E) := by
  intro b hb c hc bc
  simp only [Finset.mem_insert] at hb hc
  rcases hb with rfl|hb <;>
    rcases hc with rfl|hc
  · exact (bc rfl).elim
  · exact pair_le h hc
  · rw [Finset.inter_comm]; exact pair_le h hb
  · exact g _ hb _ hc bc

theorem triangle (h : Safe E (vals a.2)) (hb : b ∈ E) (hc : c ∈ E)
    (hx : x ∈ vals a.2 ∩ vals b.2) (hy : y ∈ vals b.2 ∩ vals c.2)
    (hz : z ∈ vals c.2 ∩ vals a.2) : x = z := by
  obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
  obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
  by_contra t
  exact h x hx z hz' t (ball_of (near_of hb hx' hy) (near_of hc hy' hz))

theorem acyc_add (g : Acyclic3 E) (h : Safe E (vals a.2)) : Acyclic3 (insert a E) := by
  intro b hb c hc e he r x hx y hy z hz
  simp only [Finset.mem_insert] at hb hc he
  obtain ⟨bc,ce,eb⟩ := r
  rcases hb with rfl|hb <;>
    rcases hc with rfl|hc <;>
    rcases he with rfl|he
  all_goals try contradiction
  · exact .inr (.inr (triangle h hc he hx hy hz).symm)
  · exact .inl (triangle h he hb hy hz hx).symm
  · exact .inr (.inl (triangle h hb hc hz hx hy).symm)
  · exact g _ hb _ hc _ he ⟨bc,ce,eb⟩ _ hx _ hy _ hz

structure Good (H A : Finset Word) (Q : Finset ℕ) (D : ℕ) (E : Pool) : Prop where
  proper : ∀ e ∈ E, e.1 ∈ H ∧ Tuple A Q e.2
  linear : Linear E
  acyc : Acyclic3 E
  maxDeg : ∀ x, (incident E x).card ≤ D

def hot (Q : Finset ℕ) (D : ℕ) (E : Pool) :=
  Q.filter fun x => D ≤ (incident E x).card

theorem Good.add (g : Good H A Q D E) (ha : a.1 ∈ H) (t : Tuple A Q a.2)
    (h : Safe E (vals a.2)) (l : ∀ x ∈ vals a.2, x ∉ hot Q D E) :
    Good H A Q D (insert a E) := by
  refine ⟨?_,linear_add g.linear h,acyc_add g.acyc h,?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact ⟨ha,t⟩
    · exact g.proper _ he
  · intro x
    unfold incident
    rw [Finset.filter_insert]
    split
    · next hx =>
      exact (Finset.card_insert_le _ _).trans
        (lt_of_not_ge fun hn => l x hx (Finset.mem_filter.mpr ⟨t.2.1 hx,hn⟩))
    · exact g.maxDeg x

theorem Good.val_card (g : Good H A Q D E) (ha : a ∈ E) :
    (vals a.2).card = A.card := (g.proper _ ha).2.2.2.2

theorem Good.near_le (g : Good H A Q D E) (x : ℕ) :
    (near E x).card ≤ D * A.card :=
  (Finset.card_biUnion_le_card_mul (incident E x) (fun e => vals e.2) A.card
    (fun _ h => le_of_eq (g.val_card (Finset.mem_filter.mp h).1))).trans
      (Nat.mul_le_mul_right _ (g.maxDeg x))

theorem Good.ball_le (g : Good H A Q D E) (x : ℕ) :
    (ball E x).card ≤ D * A.card * (D * A.card) + 1 := by
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right ((Finset.card_biUnion_le_card_mul _ _ _
    (fun y _ => g.near_le y)).trans (Nat.mul_le_mul_right _ (g.near_le x))) _

theorem Good.hot_le (g : Good H A Q D E) :
    (hot Q D E).card * D ≤ E.card * A.card := by
  apply Finset.card_mul_le_card_mul (fun x e => x ∈ vals e.2)
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro e he
    rw [← g.val_card he]
    exact Finset.card_le_card fun j hj => ((Finset.mem_bipartiteBelow _).mp hj).2

theorem double {α β : Type} (s : Finset α) (t : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] (ht : t.Nonempty)
    (m : ℕ) (h : ∀ a ∈ s, m ≤ (t.filter (r a)).card) :
    ∃ b ∈ t, s.card*m ≤ t.card*(s.filter fun a => r a b).card := by
  obtain ⟨b,hb,e⟩ := t.exists_max_image (fun b => (s.filter fun a => r a b).card) ht
  exact ⟨b,hb,Finset.card_mul_le_card_mul r h e⟩
variable {M R : ℕ}

theorem next_label (hM : 0 < M) (hq : Q.card = 4 * R * M) (hR : R > 0)
    {T : Pool} (hT : T.Nonempty) {i : Word}
    (h : ∀ a ∈ T, 4*M ≤ (Q.filter (fun y => (i,y) ∈ a.2)).card)
    {F : Finset ℕ} (hf : F.card ≤ 2*M) :
    ∃ y ∈ Q, y ∉ F ∧ ∃ U : Pool, U ⊆ T ∧ (∀ a ∈ U, (i,y) ∈ a.2) ∧
      T.card ≤ 2*R*U.card := by
  have hq' : Q.Nonempty := Finset.card_pos.mp (hq.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hR) hM)
  let r (a : Edge) (y : ℕ) := (i,y) ∈ a.2 ∧ y ∉ F
  have h' (a) (ha : a ∈ T) : 2*M ≤ (Q.filter (r a)).card := by
    let t := Q.filter (fun y => (i,y) ∈ a.2)
    have b : t ⊆ Q.filter (r a) ∪ F := by
      intro y hy
      obtain ⟨g,k⟩ := Finset.mem_filter.mp hy
      by_cases he : y ∈ F
      · exact Finset.mem_union.mpr (Or.inr he)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨g,k,he⟩))
    have v := (Finset.card_le_card b).trans (Finset.card_union_le _ _)
    have t' : 4*M ≤ t.card := h _ ha
    omega
  obtain ⟨y,hy,a⟩ := double T Q r hq' (2*M) h'
  let U := T.filter fun e => r e y
  have b : T.card ≤ 2*R*U.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*M by omega)
    rw [hq] at a
    exact a.trans_eq (by dsimp [U]; ring)
  have c : U.Nonempty := by
    by_contra! h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0] at b
    simp at b
    exact hT.ne_empty b
  obtain ⟨e,he⟩ := c
  exact ⟨y,hy,(Finset.mem_filter.mp he).2.2,U, Finset.filter_subset _ _,
    fun _ h => (Finset.mem_filter.mp h).2.1,b⟩

theorem tuple_insert {g : Link} (t : Tuple A Q g) {i : Word} (hi : i ∉ A)
    (h : y ∈ Q) (hy : y ∉ vals g) :
    Tuple (insert i A) Q (insert (i,y) g) := by
  obtain ⟨s,v,c,e⟩ := t
  have z : (i,y) ∉ g := fun he => hy (Finset.mem_image_of_mem Prod.snd he)
  have a : source (insert (i,y) g) = insert i (source g) := by simp [source]
  have b : vals (insert (i,y) g) = insert y (vals g) := by simp [vals]
  unfold Tuple
  rw [a,b,s,Finset.card_insert_of_notMem z,Finset.card_insert_of_notMem hy,
    Finset.card_insert_of_notMem hi,c,e]
  exact ⟨rfl,Finset.insert_subset h v,rfl,rfl⟩

theorem select_tuple (g : Good H A Q D E) (hM : A.card*(D*A.card*(D*A.card)+1) < M)
    (hq : Q.card = 4*R*M) (hR : 0 < R) (hotle : (hot Q D E).card ≤ M)
    {T : Pool} (hT : T.Nonempty) (dense : ∀ a ∈ T, Dense A Q (4*M) a.2)
    (B : Finset Word) (hB : B ⊆ A) :
    ∃ v : Link, Tuple B Q v ∧ Safe E (vals v) ∧ (∀ y ∈ vals v, y ∉ hot Q D E) ∧
      ∃ U : Pool, U ⊆ T ∧ (∀ a ∈ U, v ⊆ a.2) ∧ T.card ≤ (2*R)^B.card * U.card := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨∅,by simp [Tuple,source,vals],by simp [Safe,vals],by simp [vals],
      T,Finset.Subset.refl _, by simp,by simp⟩
  | @insert i B hi ih =>
    have ha : B ⊆ A := Finset.Subset.trans (Finset.subset_insert _ _) hB
    obtain ⟨v,t,s,k,U,u,r,b⟩ := ih ha
    have ne : U.Nonempty := by
      by_contra! a
      rw [Finset.not_nonempty_iff_eq_empty.mp a] at b
      simp at b
      exact hT.ne_empty b
    have bc : ((vals v).biUnion (ball E)).card ≤ M := by
      apply (Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => g.ball_le x)).trans
      rw [t.2.2.2]
      exact (Nat.mul_le_mul_right _ (Finset.card_le_card ha)).trans hM.le
    have fc : (hot Q D E ∪ (vals v).biUnion (ball E)).card ≤ 2*M :=
      (Finset.card_union_le _ _).trans (by omega)
    obtain ⟨y,hy,f,U',u',r',b'⟩ := next_label (by omega : 0 < M) hq hR ne
      (i:=i) (fun a he => dense _ (u he) i (hB (Finset.mem_insert_self _ _))) fc
    simp only [Finset.mem_union,not_or] at f
    have yn : y ∉ vals v :=
      fun he => f.2 (Finset.mem_biUnion.mpr ⟨y,he,Finset.mem_insert_self _ _⟩)
    have val : vals (insert (i,y) v) = insert y (vals v) := by simp [vals]
    refine ⟨insert (i,y) v, tuple_insert t hi hy yn, ?_,?_,U',u'.trans u, ?_, ?_⟩
    · rw [val]; exact s.insert f.2
    · rw [val]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact f.1
      · exact k x hx
    · intro a he; exact Finset.insert_subset (r' _ he) (r _ (u' he))
    · rw [Finset.card_insert_of_notMem hi,pow_succ,mul_assoc]
      exact b.trans (Nat.mul_le_mul_left _ b')

def requests (H A : Finset Word) (Q : Finset ℕ) (l : ℕ) : Pool :=
  (H.product ((A.product Q).powerset)).filter (fun e => Dense A Q l e.2)

def hits (a b : Edge) := a.1 = b.1 ∧ a.2 ⊆ b.2

def remain (S E : Pool) : Pool := S.filter (fun b => ¬ ∃ a ∈ E, hits a b)

theorem remain_insert {T S : Pool} (u : T ⊆ remain S E) (h : ∀ b ∈ T, hits a b) :
    (remain S (insert a E)).card + T.card ≤ (remain S E).card := by
  have d : Disjoint (remain S (insert a E)) T := by
    rw [Finset.disjoint_left]
    intro b hb ht
    exact (Finset.mem_filter.mp hb).2 ⟨_,Finset.mem_insert_self _ _,h _ ht⟩
  rw [← Finset.card_union_of_disjoint d]
  apply Finset.card_le_card
  intro b hb
  rcases Finset.mem_union.mp hb with hb|hb
  · obtain ⟨s,hn⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨s,?_⟩
    rintro ⟨v,t,r⟩
    exact hn ⟨_,Finset.mem_insert_of_mem t,r⟩
  · exact u hb

theorem select_edge (g : Good H A Q D E) (hM : A.card*(D*A.card*(D*A.card)+1) < M)
    (hq : Q.card = 4*R*M) (hR : 0 < R) (hotle : (hot Q D E).card ≤ M)
    {T : Pool} (hT : T.Nonempty) (s : T ⊆ requests H A Q (4*M)) :
    ∃ a : Edge, Good H A Q D (insert a E) ∧
      ∃ U : Pool, U ⊆ T ∧ (∀ b ∈ U, hits a b) ∧
        T.card ≤ (H.card+1)*(2*R)^A.card * U.card := by
  have tag (b) (hb : b ∈ T) : b.1 ∈ H :=
    (Finset.mem_product.mp (Finset.mem_filter.mp (s hb)).1).1
  have ne : H.Nonempty := ⟨_,tag _ hT.choose_spec⟩
  obtain ⟨h,hh,t⟩ := double T H (fun b u => b.1 = u) ne 1
    (fun b hb => Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨tag b hb,rfl⟩⟩)
  let V := T.filter (fun b => b.1 = h)
  have e : T.card ≤ H.card * V.card := by simpa [V] using t
  have ve : V.Nonempty := by
    by_contra! a
    rw [Finset.not_nonempty_iff_eq_empty.mp a] at e
    simp at e
    exact hT.ne_empty e
  obtain ⟨v,pt,sv,kl,U,us,u,bd⟩ := select_tuple g hM hq hR hotle ve
    (fun b hb => (Finset.mem_filter.mp (s (Finset.mem_filter.mp hb).1)).2)
    A (Finset.Subset.refl _)
  refine ⟨(h,v),g.add hh pt sv kl,U,us.trans (Finset.filter_subset _ _),?_,?_⟩
  · intro b hb; exact ⟨(Finset.mem_filter.mp (us hb)).2.symm,u _ hb⟩
  · rw [mul_assoc]
    exact e.trans (Nat.mul_le_mul (Nat.le_succ _) bd)

structure Plan (H A : Finset Word) (Q : Finset ℕ) (R M D cost dur : ℕ) : Prop where
  pos : 0 < R
  width : Q.card = 4*R*M
  room : A.card*(D*A.card*(D*A.card)+1) < M
  price : cost = (H.card+1)*(2*R)^A.card
  cap : cost*dur*A.card ≤ M*D
  dpos : 0 < D

variable {P n : ℕ}

theorem grow (h : Plan H A Q R M D P n) {S : Pool} (hs : S = requests H A Q (4*M))
    (g : Good H A Q D E) (size : E.card ≤ P*n) :
    ∃ E', Good H A Q D E' ∧ E'.card ≤ E.card+1 ∧
      (P+1)*(remain S E').card ≤ P*(remain S E).card := by
  have hotle : (hot Q D E).card ≤ M :=
    Nat.le_of_mul_le_mul_right
      (g.hot_le.trans ((Nat.mul_le_mul_right _ size).trans h.cap)) h.dpos
  by_cases a : (remain S E).Nonempty
  · have r : remain S E ⊆ requests H A Q (4*M) := hs ▸ Finset.filter_subset _ _
    obtain ⟨b,gb,T,ht,k,t⟩ := select_edge g h.room h.width h.pos hotle a r
    rw [← h.price] at t
    have e := remain_insert ht k
    have l := Nat.mul_le_mul_left P e
    rw [mul_add] at l
    refine ⟨_,gb,Finset.card_insert_le _ _,?_⟩
    rw [add_mul,one_mul]
    omega
  · exact ⟨_,g,Nat.le_succ _,by simp [Finset.not_nonempty_iff_eq_empty.mp a]⟩

theorem Plan.pp (h : Plan H A Q R M D P n) : 0 < P := by
  rw [h.price]
  exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.mul_pos (by decide) h.pos) _)

theorem batch (h : Plan H A Q R M D P n) {S : Pool} (hs : S = requests H A Q (4*M))
    (g : Good H A Q D E) (j : ℕ) (size : E.card+j ≤ P*n) :
    ∃ E', Good H A Q D E' ∧ E'.card ≤ E.card+j ∧
      (P+j)*(remain S E').card ≤ P*(remain S E).card := by
  induction j with
  | zero => exact ⟨_,g,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨E',g',sz,t⟩ := ih (by omega)
    obtain ⟨E'',g'',sz',t'⟩ := grow h hs g' (by omega)
    refine ⟨_,g'',by omega,?_⟩
    have l : (remain S E'').card ≤ (remain S E').card := by
      exact Nat.le_of_mul_le_mul_left
        ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans t') h.pp
    apply le_trans _ t
    have r := Nat.mul_le_mul_left j l
    rw [add_mul,one_mul] at t'
    rw [add_mul,add_mul,add_mul,one_mul]
    omega

theorem batches (h : Plan H A Q R M D P n) {S : Pool} (hs : S = requests H A Q (4*M))
    {k : ℕ} (hk : k ≤ n) : ∃ E, Good H A Q D E ∧ E.card ≤ P*k ∧
      2^k * (remain S E).card ≤ S.card := by
  induction k with
  | zero =>
    have g : Good H A Q D ∅ := by
      constructor <;> simp [Linear,Acyclic3,All,incident]
    exact ⟨_,g,by simp,by simp [remain]⟩
  | succ k ih =>
    obtain ⟨E,g,t,r⟩ := ih (by omega)
    have e : E.card + P ≤ P*n := by
      apply le_trans _ (Nat.mul_le_mul_left _ hk)
      rw [Nat.mul_succ]
      omega
    obtain ⟨E',g',a,b⟩ := batch h hs g P e
    have s : 2*(remain S E').card ≤ (remain S E).card := by
      apply Nat.le_of_mul_le_mul_left _ h.pp
      rw [← mul_assoc, mul_two]; exact b
    refine ⟨_,g',by rw [Nat.mul_succ]; omega,?_⟩
    rw [pow_succ,mul_assoc]; exact (Nat.mul_le_mul_left _ s).trans r

theorem runPlan (h : Plan H A Q R M D P n)
    (dur : n = (A.card + H.card + 1) * Q.card) : ∃ E, Rich H A Q (4*M) E := by
  let S := requests H A Q (4*M)
  have cm : 0 < M := Nat.zero_lt_of_lt h.room
  have cq : 0 < Q.card := by rw [h.width]; exact Nat.mul_pos (Nat.mul_pos (by decide) h.pos) cm
  have b : S.card < 2^n := by
    have a : S.card ≤ H.card * 2^(A.card*Q.card) := by
      apply le_trans (Finset.card_filter_le _ _)
      rw [show ∀ (t : Finset Word) (z : Finset Link), (t.product z).card = t.card*z.card
          from Finset.card_product,Finset.card_powerset]
      exact le_of_eq (by rw [show (A.product Q).card = _ from Finset.card_product _ _])
    apply lt_of_le_of_lt a
    calc
      _ < 2^H.card * 2^(A.card*Q.card) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (pow_pos (by decide) _)
      _ ≤ 2^n := by
        rw [← pow_add,dur,add_mul,add_mul,one_mul]
        have e := Nat.mul_le_mul_left H.card cq
        exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨E,g,_,k⟩ := batches h (S:=S) rfl le_rfl
  have z : remain S E = ∅ := by
    by_contra he
    have t : 0 < (remain S E).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have u := Nat.mul_le_mul_left (2^n) t
    omega
  refine ⟨E,g.proper,g.linear,g.acyc,?_⟩
  intro h' hh l hl hd
  by_contra e
  have q : (h',l) ∈ remain S E :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hh,hl⟩,hd⟩,e⟩
  simp [z] at q

end Inc

theorem rich_exists (H A : Finset Word) (R : ℕ) (hR : 0 < R) :
    ∃ l E, 0 < l ∧ Rich H A (Finset.range (R*l)) l E := by
  let P := (H.card+1)*(2*R)^A.card
  let D := P * (A.card+H.card+1) * 4 * R * A.card + 1
  let M := A.card*(D*A.card*(D*A.card)+1)+1
  let Q := Finset.range (R*(4*M))
  let n := (A.card+H.card+1) * Q.card
  have p : Inc.Plan H A Q R M D P n := by
    refine ⟨hR,by dsimp [Q]; rw [Finset.card_range]; ring,Nat.lt_succ_self _,rfl,?_,Nat.succ_pos _⟩
    dsimp [n,Q,D]; rw [Finset.card_range]
    rw [mul_add M _ 1,mul_one]
    apply le_add_right
    exact le_of_eq (by ring)
  obtain ⟨E,hE⟩ := Inc.runPlan p rfl
  exact ⟨_,_,Nat.mul_pos (by decide) (Nat.succ_pos _),hE⟩

variable {I : Type} [D I]

@[fun_prop] theorem C.valsC : C vals := by unfold vals; fun_prop
@[fun_prop] theorem C.sourceC : C source := by unfold source; fun_prop

@[fun_prop] theorem C.tupleC {A : I → Finset Word} {Q : I → Finset ℕ} {g : I → Link}
    (ha : C A) (hq : C Q) (hg : C g) : C fun i => Tuple (A i) (Q i) (g i) := by
  unfold Tuple; fun_prop

@[fun_prop] theorem C.linearC : C Linear := by unfold Linear; fun_prop
@[fun_prop] theorem C.acyclicC : C Acyclic3 := by unfold Acyclic3; fun_prop
@[fun_prop] theorem C.denseC {A : I → Finset Word} {Q : I → Finset ℕ}
    {l : I → ℕ} {g : I → Link} (ha : C A) (hq : C Q) (hl : C l) (hg : C g) :
    C fun i => Dense (A i) (Q i) (l i) (g i) := by unfold Dense; fun_prop

@[fun_prop] theorem C.richC {H A : I → Finset Word} {Q : I → Finset ℕ}
    {l : I → ℕ} {E : I → Pool} (hh : C H) (ha : C A) (hq : C Q) (hl : C l) (he : C E) :
    C fun i => Rich (H i) (A i) (Q i) (l i) (E i) := by unfold Rich; fun_prop

private theorem effRich :
    ∃ f : Finset Word × Finset Word × ℕ → ℕ × Pool, C f ∧
      ∀ z, 0 < (f z).1 ∧ Rich z.1 z.2.1
        (Finset.range (max 1 z.2.2 * (f z).1)) (f z).1 (f z).2 := by
  let p (z : Finset Word × Finset Word × ℕ) (v : ℕ × Pool) :=
    0 < v.1 ∧ Rich z.1 z.2.1 (Finset.range (max 1 z.2.2 * v.1)) v.1 v.2
  refine C.choose (p:=p) (by unfold p; fun_prop) ?_
  intro z
  obtain ⟨l,E,e,h⟩ := rich_exists z.1 z.2.1 (max 1 z.2.2) (by omega)
  exact ⟨(l,E),e,h⟩

def incidence (H A : Finset Word) (R : ℕ) : ℕ × Pool := effRich.choose (H,A,R)
theorem incidence_spec (H A : Finset Word) {R : ℕ} (h : 0 < R) :
    0 < (incidence H A R).1 ∧ Rich H A (Finset.range (R*(incidence H A R).1))
      (incidence H A R).1 (incidence H A R).2 := by
  simpa only [max_eq_right (show 1 ≤ R from h),incidence] using effRich.choose_spec.2 (H,A,R)

@[fun_prop] theorem C.incidenceC {H A : I → Finset Word} {R : I → ℕ}
    (hh : C H) (ha : C A) (hr : C R) :
    C fun i => incidence (H i) (A i) (R i) :=
  effRich.choose_spec.1.comp (hh.pair (ha.pair hr))

end Yates
