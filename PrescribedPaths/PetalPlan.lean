import PrescribedPaths.FourStage
import PrescribedPaths.FreeLink
import PrescribedPaths.ArcPieces

/- Cheap -/
section
/- A family of pairwise anticomplete satellite cliques that have just
   one neighbor inside the component gives an additive lower bound on
   the sum of the attachment capacities. -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u s : V} {n k b : ℕ} {R S Y I H M K : Finset V} {P : Finset (Finset V)}

omit [Fintype V] in
theorem capacity_positive (h : Hits G s H) : 1 ≤ capacity G s H := by
  obtain ⟨v,hv,e⟩ := h
  have t : Sprout G (insert s {v}) :=
    .grow (.start v) s v (fun h => e.ne (mem_singleton.mp h))
      (mem_singleton_self _) e (fun _ h _ => mem_singleton.mp h)
  simpa only [card_singleton] using capacity_ge (singleton_subset_iff.mpr hv) t

omit [Fintype V] in
theorem contact_load (G : SimpleGraph V) (H S : Finset V) :
    (piecesAt G H S).card ≤ loadAt G S H := by
  have hs : piecesAt G H S ⊆ S := fun _ h => (mem_piecesAt.mp h).1
  calc
    _ = ∑ _x ∈ piecesAt G H S, 1 := by simp
    _ ≤ ∑ x ∈ piecesAt G H S, capacity G x H :=
      sum_le_sum fun _ h => capacity_positive (mem_piecesAt.mp h).2
    _ ≤ _ := sum_le_sum_of_subset hs

omit [Fintype V] in
theorem multiple_load (h : P ⊆ pieces G K) (hs : K ⊆ H) :
    ∑ T ∈ P, loadAt G S T ≤ loadAt G S H := by
  unfold loadAt
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  obtain ⟨A,hA,he,hsub⟩ := attach_all (G := G) P
    (fun _ ha _ hb => (mem_pieces.mp (h ha)).apart (mem_pieces.mp (h hb))) x
  rw [← he]
  refine capacity_ge ?_ hA
  intro v hv
  obtain ⟨T,hT,hvT⟩ := hsub v hv
  exact hs ((mem_pieces.mp (h hT)).sub hvT)

noncomputable def cheap (G : SimpleGraph V) (H M : Finset V) :=
  (pieces G (H \ M)).filter fun K => (collar G M K).card = 1

theorem Narrow.cheap_load (h : Narrow G k S Y I H)
    (d : Sides G R S Y I) (hs : CutBound G k) (c : CollarData G H M) :
    (cheap G H M).card * (k-1) ≤ loadAt G S H := by
  have sub : cheap G H M ⊆ pieces G (H \ M) := filter_subset _ _
  apply le_trans _ (multiple_load sub sdiff_subset)
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  refine sum_le_sum ?_
  intro T ht
  obtain ⟨hT,hc⟩ := mem_filter.mp ht
  apply le_trans _ (contact_load G T S)
  have := h.collar_cut d hs c hT
  omega

private theorem cheap_arith (hk : 4 ≤ k) (hb : 4 ≤ b) :
    (2*k-1)*k*b ≤ 2*(k-1)*((2*b-2)*(k-1)) + 2*(2*k) := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hb
  subst k b
  rw [show 2*(4+x)-1 = 7+2*x by omega, show 4+x-1 = 3+x by omega,
    show 2*(4+y)-2 = 6+2*y by omega]
  have e : 2*(3+x)*((6+2*y)*(3+x))+2*(2*(4+x)) =
      (7+2*x)*(4+x)*(4+y) + (12+16*x+4*x*x+8*y+9*x*y+2*x*x*y) := by ring
  rw [e]
  exact Nat.le_add_right _ _

theorem Narrow.few_cheap (h : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hk : 4 ≤ k) (hs : CutBound G k) (hb : 4 ≤ (I ∩ H).card) (c : CollarData G H M) :
    (cheap G H M).card < 2 * (I ∩ H).card - 2 := by
  by_contra! hmany
  have he := h.cheap_load d hs c
  have hl := (Nat.mul_le_mul_right (k-1) hmany).trans he
  have ht : 2*k ≤ peakLoad G k S H := by
    rw [Nat.mul_comm]
    exact peak_lower h.boundary (fun _ h1 h2 => h.hit_ge_two d (mem_piecesAt.mpr ⟨h1,h2⟩))
  exact h.deficit.not_ge ((cheap_arith hk hb).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ ht)))

end Wow199

end

/- PetalPlan -/
section
open SimpleGraph Finset
namespace Wow199

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {M H S T U D : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
  {r : ManyRuns G p n S H b} {X K : Finset (Fin b)} {col : V → Option C}

structure Petals (G : SimpleGraph V) (H M : Finset V) (col : V → Option C) : Prop where
  inside : M ⊆ H
  small : K3.independenceNumber G M ≤ 2
  base : ∀ v ∈ H, col v = none → v ∈ M
  cross : CompleteAcross G M col
  petal : ∀ c, (sliceOf col (H \ M) (some c)).Nonempty
  core : ∀ c, (sliceOf col M (some c)).Nonempty
  clique : ∀ c, K3.Clique G (sliceOf col (H \ M) (some c))
  attach : ∀ c, K3.CompleteTo G (sliceOf col M (some c)) (sliceOf col (H \ M) (some c))
  local_edge : ∀ x ∈ H \ M, ∀ y ∈ H, G.Adj x y → col x = col y

namespace ManyRuns
def left (r : ManyRuns G p n S H b) : Finset V := univ.image r.L
def right (r : ManyRuns G p n S H b) : Finset V := univ.image r.R

theorem left_sub (r : ManyRuns G p n S H b) : r.left ⊆ H := by
  unfold left
  rw [r.starts_eq]
  exact opener_sub

theorem right_sub (r : ManyRuns G p n S H b) : r.right ⊆ H := by
  unfold right
  rw [r.finishes_eq]
  exact opener_sub

theorem left_stable (r : ManyRuns G p n S H b) : Stable G r.left := by
  unfold left
  rw [r.starts_eq]
  exact r.gate.independent

theorem right_stable (r : ManyRuns G p n S H b) : Stable G r.right := by
  unfold right
  rw [r.finishes_eq]
  exact r.gate.reverse.independent

theorem left_card (r : ManyRuns G p n S H b) : r.left.card = b := by
  rw [left,card_image_of_injective _ r.left_inj,card_univ,Fintype.card_fin]

theorem right_card (r : ManyRuns G p n S H b) : r.right.card = b := by
  rw [right,card_image_of_injective _ r.right_inj,card_univ,Fintype.card_fin]

theorem L_in (r : ManyRuns G p n S H b) (i : Fin b) : r.L i ∈ r.left :=
  mem_image_of_mem _ (mem_univ _)

theorem R_in (r : ManyRuns G p n S H b) (i : Fin b) : r.R i ∈ r.right :=
  mem_image_of_mem _ (mem_univ _)

def eligible (r : ManyRuns G p n S H b) (M : Finset V) (col : V → Option C) (i : Fin b) : Prop :=
  r.L i ∈ M ∨ (∃ j, r.R j ∉ M ∧ col (r.R j) = col (r.L i)) ∨
    2 ≤ (sliceOf col M (col (r.L i))).card

def bonus (r : ManyRuns G p n S H b) (M : Finset V) (col : V → Option C) (i : Fin b) : Prop :=
  r.L i ∉ M ∧ (∃ j, r.R j ∉ M ∧ col (r.R j) = col (r.L i)) ∧
    2 ≤ (sliceOf col M (col (r.L i))).card

noncomputable def exceptions (r : ManyRuns G p n S H b) (M : Finset V)
    (col : V → Option C) : Finset (Fin b) := by
  classical
  exact univ.filter (r.eligible M col)

def shut (r : ManyRuns G p n S H b) (X : Finset (Fin b))
    (col : V → Option C) : Finset (Fin b) :=
  (univ \ X).filter (fun i => col (r.L i) = col (r.R i))

theorem mem_shut {i : Fin b} : i ∈ r.shut X col ↔
    i ∉ X ∧ col (r.L i) = col (r.R i) := by
  simp [shut]

theorem mem_exceptions {i : Fin b} : i ∈ r.exceptions M col ↔ r.eligible M col i := by
  classical
  simp [exceptions]

end ManyRuns

structure ChooseTwo (r : ManyRuns G p n S H b) (M : Finset V) (col : V → Option C)
    (X : Finset (Fin b)) : Prop where
  size : X.card = 2
  all_core : ∀ i, r.L i ∈ M → i ∈ X
  eligible : ∀ i ∈ X, r.eligible M col i
  phase : (∀ i ∈ X, r.L i ∈ M) ∨
    ((r.left ∩ M).card ≤ 1 ∧ (r.right ∩ M).card ≤ 1 ∧
      ∀ i ∈ X, r.L i ∉ M → ∀ j ∉ X, r.bonus M col j → r.bonus M col i)

end Wow199

end

/- SelectionCost -/
section
open SimpleGraph Finset
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {M H S T U D : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
  {r : ManyRuns G p n S H b} {X K : Finset (Fin b)} {col : V → Option C}

namespace ManyRuns

def terminals (r : ManyRuns G p n S H b) (X : Finset (Fin b)) (col : V → Option C) :=
  r.demand X (r.shut X col)

def closedAt (r : ManyRuns G p n S H b) (X : Finset (Fin b))
    (col : V → Option C) (c : Option C) : Prop :=
  ∃ i ∈ r.shut X col, col (r.L i) = c

def lossAt (r : ManyRuns G p n S H b) (M : Finset V) (X : Finset (Fin b))
    (col : V → Option C) (c : Option C) : Prop :=
  ∃ i ∈ r.shut X col, col (r.L i) = c ∧ r.R i ∈ M

def gainAt (r : ManyRuns G p n S H b) (M : Finset V) (X : Finset (Fin b))
    (col : V → Option C) (c : Option C) : Prop :=
  (∃ i ∈ X, col (r.L i) = c ∧ r.bonus M col i) ∨
  ((∀ i ∈ X, r.L i ∈ M) ∧ (∃ i ∈ X, col (r.L i) = c) ∧
    ∃ d, d ≠ c ∧ r.lossAt M X col d)

end ManyRuns

structure CostAt (r : ManyRuns G p n S H b) (M : Finset V) (X : Finset (Fin b))
    (col : V → Option C) (c : Option C) (m : ℕ) : Prop where
  basic : (sliceOf col (r.terminals X col) c).card ≤ m
  core : m ≤ (sliceOf col M c).card
  closed : r.closedAt X col c → ¬r.lossAt M X col c →
    (sliceOf col (r.terminals X col) c).card + 1 ≤ m
  gain : r.gainAt M X col c → (sliceOf col (r.terminals X col) c).card + 1 ≤ m

def Costs (r : ManyRuns G p n S H b) (M : Finset V) (X : Finset (Fin b))
    (col : V → Option C) (U : Finset V) : Prop :=
  ∀ c, CostAt r M X col c (sliceOf col U c).card

namespace Petals

theorem core_in (dz : Petals G H M col) {x : V} (hx : x ∈ H \ M) :
    ∃ c, col x = some c := Option.ne_none_iff_exists'.mp
  (fun he => (mem_sdiff.mp hx).2 (dz.base _ (mem_sdiff.mp hx).1 he))

theorem root_adj (dz : Petals G H M col) {x y : V} (hx : x ∈ H \ M) (hy : y ∈ H)
    (he : col x = col y) (hne : x ≠ y) : G.Adj x y := by
  obtain ⟨c,hc⟩ := dz.core_in hx
  have h1 := mem_sliceOf.mpr ⟨hx,hc⟩
  by_cases h : y ∈ M
  · exact (dz.attach c y (mem_sliceOf.mpr ⟨h,he.symm.trans hc⟩) _ h1).symm
  exact dz.clique c _ h1 y (mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨hy,h⟩,he.symm.trans hc⟩) hne

theorem left_ne (dz : Petals G H M col) (r : ManyRuns G p n S H b) {i j : Fin b}
    (hi : r.L i ∉ M) (hne : i ≠ j) : col (r.L i) ≠ col (r.L j) :=
  fun h => r.left_stable _ (r.L_in i) _ (r.L_in j)
    (dz.root_adj (mem_sdiff.mpr ⟨r.left_sub (r.L_in i),hi⟩)
      (r.left_sub (r.L_in j)) h (r.tips_ne hne).1)

theorem right_ne (dz : Petals G H M col) (r : ManyRuns G p n S H b) {i j : Fin b}
    (hi : r.R i ∉ M) (hne : i ≠ j) : col (r.R i) ≠ col (r.R j) :=
  fun h => r.right_stable _ (r.R_in i) _ (r.R_in j)
    (dz.root_adj (mem_sdiff.mpr ⟨r.right_sub (r.R_in i),hi⟩)
      (r.right_sub (r.R_in j)) h (r.tips_ne hne).2.2.2)

theorem left_eq (dz : Petals G H M col) (r : ManyRuns G p n S H b) {i j : Fin b}
    (hi : r.L i ∈ M) (hj : r.L j ∈ M) : col (r.L i) = col (r.L j) :=
  by by_contra he; exact r.left_stable _ (r.L_in i) _ (r.L_in j) (dz.cross _ hi _ hj he)

theorem right_eq (dz : Petals G H M col) (r : ManyRuns G p n S H b) {i j : Fin b}
    (hi : r.R i ∈ M) (hj : r.R j ∈ M) : col (r.R i) = col (r.R j) :=
  by by_contra he; exact r.right_stable _ (r.R_in i) _ (r.R_in j) (dz.cross _ hi _ hj he)

end Petals
end Wow199

end

/- ClassRoom -/
section
open SimpleGraph Finset
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {M H S T U D A B E : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
  {r : ManyRuns G p n S H b} {X K : Finset (Fin b)} {col : V → Option C}

/-- The core A can be spent on linking an optional clique B to the
    prescribed routes. E is the subset of that clique that must be used. -/
structure Room (A B E D : Finset V) (bonus : Prop) : Prop where
  required : E ⊆ B
  within : D ⊆ A ∪ B
  separate : Disjoint A B
  leaves : (D ∩ B).card ≤ 2
  two : (D ∩ B).card = 2 → 2 ≤ (A \ D).card
  one : (D ∩ B).card = 1 → 1 ≤ (A \ D).card
  zero : (D ∩ B).card = 0 → E.Nonempty → 2 ≤ A.card ∧ 1 ≤ (A \ D).card
  spare : bonus → (D ∩ B).card + 1 ≤ (A \ D).card
  extra : bonus → (D ∩ B).card = 0 → E.Nonempty → 2 ≤ (A \ D).card

/-- The vertices used in a retained closed slot of index i. -/
def ManyRuns.fill (r : ManyRuns G p n S H b) (M : Finset V) (col : V → Option C)
    (i : Fin b) : Finset V :=
  if r.L i = r.R i then {r.L i} else
    insert (r.R i) (sliceOf col (H \ M) (col (r.L i)))

def ManyRuns.taken (r : ManyRuns G p n S H b) (M : Finset V)
    (X : Finset (Fin b)) (col : V → Option C) : Finset V :=
  (r.shut X col).biUnion (r.fill M col)

def ManyRuns.reserveAt (r : ManyRuns G p n S H b) (M : Finset V)
    (X : Finset (Fin b)) (col : V → Option C) (c : Option C) : Prop :=
  (r.closedAt X col c ∧ ¬r.lossAt M X col c) ∨ r.gainAt M X col c

def HasRoom (r : ManyRuns G p n S H b) (M : Finset V) (X : Finset (Fin b))
    (col : V → Option C) (c : Option C) : Prop :=
  Room (sliceOf col (M \ r.taken M X col) c)
    (sliceOf col ((H \ M) \ r.taken M X col) c)
    (sliceOf col ((r.used \ M) \ r.taken M X col) c)
    (sliceOf col (r.terminals X col) c) (r.reserveAt M X col c)

end Wow199

end

/- PetalVisit -/
section
open SimpleGraph Finset Wow190
namespace Wow199.ManyRuns
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {H M S : Finset V} {p f : ℕ → V} {n m t b : ℕ} [NeZero b]
  {col : V → Option C} {c : C} {x y : V} {i j : Fin b}

theorem indexed_run (r : ManyRuns G p n S H b) (i : Fin b) :
    ∃ f m, Line G f m ∧ f 0 = r.L i ∧ f m = r.R i ∧ ∀ v, On f m v ↔ v ∈ r.Q i := by
  obtain ⟨l,hl,he,hx,hy⟩ := r.run i
  obtain ⟨a,b,w,hw,hpath⟩ := K3.pathList_to_walk hl
  have hx' : a = r.L i := by simpa [← hw,List.head?_eq_some_head] using hx
  have hy' : b = r.R i := by simpa [← hw,List.getLast?_eq_some_getLast] using hy
  refine ⟨w.getVert,w.length,⟨fun _ _ u v => hpath.getVert_injOn u v,
    fun _ h => w.adj_getVert_succ h⟩,w.getVert_zero.trans hx',w.getVert_length.trans hy',?_⟩
  intro v
  rw [← he,List.mem_toFinset,← hw,Walk.mem_support_iff_exists_getVert]
  simp only [On,and_comm]

private theorem exit_core (d : Petals G H M col) (hx : x ∈ sliceOf col (H \ M) (some c))
    (hy : y ∈ H) (e : G.Adj x y) (hn : y ∉ sliceOf col (H \ M) (some c)) :
    y ∈ sliceOf col M (some c) := by
  obtain ⟨h,he⟩ := mem_sliceOf.mp hx
  have hc := (d.local_edge _ h _ hy e).symm.trans he
  exact mem_sliceOf.mpr ⟨by by_contra h'; exact hn (mem_sliceOf.mpr
    ⟨mem_sdiff.mpr ⟨hy,h'⟩,hc⟩),hc⟩

private theorem passage (d : Petals G H M col) (hf : Line G f m)
    (sub : ∀ a, a ≤ m → f a ∈ H) (ht : t ≤ m)
    (hu : f t ∈ sliceOf col (H \ M) (some c))
    (j : ℕ) (hj : j ≤ m) (hn : f j ∉ sliceOf col (H \ M) (some c)) :
    ∃ a, ((j ≤ a ∧ a < t) ∨ (t < a ∧ a ≤ j)) ∧ f a ∈ sliceOf col M (some c) := by
  rcases le_total t j with h | h
  · induction j, h using Nat.le_induction with
    | base => exact (hn hu).elim
    | succ j h ih =>
      by_cases h' : f j ∈ sliceOf col (H \ M) (some c)
      · exact ⟨j+1,.inr ⟨by omega,le_rfl⟩,exit_core d h' (sub _ hj) (hf.adj _ hj) hn⟩
      obtain ⟨a,ha,ha'⟩ := ih (by omega) h'
      exact ⟨a,by omega,ha'⟩
  induction h using Nat.decreasingInduction with
  | self => exact (hn hu).elim
  | of_succ j h ih =>
    by_cases h' : f (j+1) ∈ sliceOf col (H \ M) (some c)
    · exact ⟨j,.inl ⟨le_rfl,h⟩,exit_core d h' (sub _ hj) (hf.adj j (by omega)).symm hn⟩
    obtain ⟨a,ha,ha'⟩ := ih (by omega) h'
    exact ⟨a,by omega,ha'⟩

theorem petal_visit (r : ManyRuns G p n S H b) (d : Petals G H M col)
    (hx : x ∈ r.Q i) (hu : x ∈ sliceOf col (H \ M) (some c))
    (hl : r.L i ∉ sliceOf col (H \ M) (some c))
    (hr : r.R i ∉ sliceOf col (H \ M) (some c)) :
    ∃ a ∈ r.Q i, ∃ b ∈ r.Q i, a ≠ b ∧
      a ∈ sliceOf col M (some c) ∧ b ∈ sliceOf col M (some c) := by
  obtain ⟨f,m,hf,h0,hm,hq⟩ := r.indexed_run i
  obtain ⟨t,ht,rfl⟩ := (hq _).mpr hx
  have inside (a) (ha : a ≤ m) : f a ∈ r.Q i := (hq _).mp ⟨a,ha,rfl⟩
  have step := passage d hf (fun a ha => r.inside _ (inside a ha)) ht hu
  obtain ⟨a,ha,ha'⟩ := step 0 (Nat.zero_le _) (by rwa [h0])
  obtain ⟨b,hb,hb'⟩ := step m le_rfl (by rwa [hm])
  exact ⟨f a,inside a (by omega),f b,inside b (by omega),
    fun e => by have := hf.inj (by omega) (by omega) e; omega,ha',hb'⟩

theorem leaves_core (r : ManyRuns G p n S H b) (d : Petals G H M col)
    (hl : r.L i ∈ sliceOf col (H \ M) (some c))
    (hr : r.R i ∉ sliceOf col (H \ M) (some c)) :
    ∃ x ∈ r.Q i, x ∈ sliceOf col M (some c) := by
  obtain ⟨f,m,hf,h0,hm,hq⟩ := r.indexed_run i
  obtain ⟨a,h,h'⟩ := passage d hf (fun k hk => r.inside i ((hq _).mp ⟨k,hk,rfl⟩))
    (Nat.zero_le m) (by rwa [h0]) m le_rfl (by rwa [hm])
  exact ⟨_,(hq _).mp ⟨_,by omega,rfl⟩,h'⟩

theorem enters_core (r : ManyRuns G p n S H b) (d : Petals G H M col)
    (hr : r.R i ∈ sliceOf col (H \ M) (some c))
    (hl : r.L i ∉ sliceOf col (H \ M) (some c)) :
    ∃ x ∈ r.Q i, x ∈ sliceOf col M (some c) := by
  obtain ⟨f,m,hf,h0,hm,hq⟩ := r.indexed_run i
  obtain ⟨a,h,h'⟩ := passage d hf (fun k hk => r.inside i ((hq _).mp ⟨k,hk,rfl⟩))
    le_rfl (by rwa [hm]) 0 (Nat.zero_le _) (by rwa [h0])
  exact ⟨_,(hq _).mp ⟨_,by omega,rfl⟩,h'⟩

end Wow199.ManyRuns

end

/- PetalLift -/
section
/- A value-two mask labels the private cliques without imposing a lower
   bound on their collars. Keep the exact fibers for counting singletons. -/

open SimpleGraph Finset
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {H M R S Y I : Finset V} {k : ℕ}

namespace CollarData

private theorem petal_labels (d : CollarData G H M) :
    ∃ col : Option V → Option ↥(pieces G (H \ M)),
      ∀ x : V, ∀ K : ↥(pieces G (H \ M)),
        col (some x) = some K ↔ x ∈ K.val ∨ x ∈ collar G M K.val := by
  classical
  let P := ↥(pieces G (H \ M))
  let region (x : V) (K : P) := x ∈ K.val ∨ x ∈ collar G M K.val
  have uniq {x : V} {K L : P} (hk : region x K) (hl : region x L) : K = L := by
    apply Subtype.ext
    by_contra hne
    have pk := mem_pieces.mp K.property
    have pl := mem_pieces.mp L.property
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · exact Finset.disjoint_left.mp (pk.apart pl hne).1 hk hl
    · exact (mem_sdiff.mp (pk.sub hk)).2 (mem_inter.mp hl).2
    · exact (mem_sdiff.mp (pl.sub hl)).2 (mem_inter.mp hk).2
    exact Finset.disjoint_left.mp (d.disjoint K.property L.property hne) hk hl
  let lab (x : V) := if h : ∃ K : P, region x K then some h.choose else none
  refine ⟨fun x => x.bind lab,?_⟩
  intro x K
  change lab x = some K ↔ region x K
  unfold lab
  split
  · rename_i h
    exact ⟨fun he => Option.some.inj he ▸ h.choose_spec,
      fun hk => congrArg some (uniq h.choose_spec hk)⟩
  rename_i h
  exact ⟨fun he => (by cases he), fun hk => (h ⟨K,hk⟩).elim⟩

/-- The colors on the universal extension retain exactly the two original
    sets of each arm, even for a collar consisting of a single vertex. -/
theorem to_petals (d : CollarData G H M) :
    ∃ col : Option V → Option ↥(pieces G (H \ M)),
      Petals (K3.plus G) (H.image some) (M.image some) col ∧
      ∀ K : ↥(pieces G (H \ M)),
        sliceOf col (M.image some) (some K) = (collar G M K.val).image some ∧
        sliceOf col (H.image some \ M.image some) (some K) = K.val.image some := by
  classical
  obtain ⟨col,label⟩ := d.petal_labels
  have mdiff : H.image some \ M.image some = (H \ M).image some := by
    ext x
    cases x <;> simp
  have mark {x : V} (hx : x ∈ M) (K : ↥(pieces G (H \ M))) :
      col (some x) = some K ↔ x ∈ collar G M K.val := by
    rw [label]
    exact ⟨fun h => h.resolve_left (fun h' =>
      (mem_sdiff.mp ((mem_pieces.mp K.property).sub h')).2 hx),Or.inr⟩
  have fibers (K : ↥(pieces G (H \ M))) :
      sliceOf col (M.image some) (some K) = (collar G M K.val).image some ∧
      sliceOf col (H.image some \ M.image some) (some K) = K.val.image some := by
    rw [mdiff]
    constructor
    · ext v
      rw [mem_sliceOf]
      constructor
      · rintro ⟨hv,he⟩
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
        exact mem_image_of_mem some ((mark hx K).mp he)
      intro hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      have hm := (mem_inter.mp hx).2
      exact ⟨mem_image_of_mem some hm,(mark hm K).mpr hx⟩
    ext v
    rw [mem_sliceOf]
    constructor
    · rintro ⟨hv,he⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem some ((label x K).mp he |>.resolve_right (fun h =>
        (mem_sdiff.mp hx).2 (mem_inter.mp h).2))
    intro hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨mem_image_of_mem some ((mem_pieces.mp K.property).sub hx),
      (label x K).mpr (.inl hx)⟩
  refine ⟨col,⟨image_subset_image d.inside,?_,?_,?_,?_,?_,?_,?_,?_⟩,fibers⟩
  · apply Finset.sup_le
    intro A hA
    obtain ⟨ha,hi⟩ := mem_filter.mp hA
    obtain ⟨B,hB,rfl,hcard⟩ := take_some (mem_powerset.mp ha)
    rw [hcard]
    exact d.stable_marks hB (some_stable.mp hi)
  · intro v hv he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    suffices x ∈ M from mem_image_of_mem some this
    by_contra hn
    obtain ⟨K,hK,hxK⟩ := piece_of_mem (G := G) (mem_sdiff.mpr ⟨hx,hn⟩)
    have bad := he.symm.trans ((label x ⟨K,hK⟩).mpr (.inl hxK))
    cases bad
  · have edge {x y : V} (hx : x ∈ M) (hy : y ∈ M) {K : ↥(pieces G (H \ M))}
        (he : col (some x) = some K) (hne : col (some x) ≠ col (some y)) : G.Adj x y :=
      d.complete_rest K.property x ((mark hx K).mp he) y
        (mem_sdiff.mpr ⟨hy,fun h => hne (he.trans ((mark hy K).mpr h).symm)⟩)
    intro v hv w hw hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    cases he : col (some x) with
    | some K => exact edge hx hy he hne
    | none =>
      cases he' : col (some y) with
      | some K => exact (edge hy hx he' hne.symm).symm
      | none => exact (hne (he.trans he'.symm)).elim
  · intro K
    rw [(fibers K).2]
    exact (mem_pieces.mp K.property).nonempty.image some
  · intro K
    rw [(fibers K).1]
    exact (d.nonempty K.property).image some
  · intro K
    rw [(fibers K).2]
    intro v hv w hw hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact (d.piece K.property).1 x hx y hy (fun he => hne (congrArg some he))
  · intro K
    rw [(fibers K).1,(fibers K).2]
    intro v hv w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact ((d.piece K.property).2.1 y hy x hx).symm
  rw [mdiff]
  intro v hv w hw e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  obtain ⟨K,hK,hxK⟩ := piece_of_mem (G := G) hx
  apply ((label x ⟨K,hK⟩).mpr (.inl hxK)).trans
  apply Eq.symm
  apply (label y ⟨K,hK⟩).mpr
  by_cases h : y ∈ K
  · exact .inl h
  exact .inr (d.marked_neighbor hK hxK hy h e)

end CollarData

variable {col : Option V → Option ↥(pieces G (H \ M))}

/-- Counting singleton core colors agrees with counting the original
    components with singleton collars. The neutral color is not counted. -/
theorem petal_cheap_count (hc : ∀ K : ↥(pieces G (H \ M)),
    sliceOf col (M.image some) (some K) = (collar G M K.val).image some) :
    (univ.filter fun K => (sliceOf col (M.image some) (some K)).card = 1).card =
      (cheap G H M).card := by
  let F := univ.filter fun K => (sliceOf col (M.image some) (some K)).card = 1
  have eq : F.image Subtype.val = cheap G H M := by
    ext L
    constructor
    · intro h
      obtain ⟨K,hK,rfl⟩ := mem_image.mp h
      have hx := (mem_filter.mp hK).2
      rw [hc,card_image_of_injective _ (Option.some_injective V)] at hx
      exact mem_filter.mpr ⟨K.property,hx⟩
    intro h
    obtain ⟨hL,hs⟩ := mem_filter.mp h
    refine mem_image.mpr ⟨⟨L,hL⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rw [hc,card_image_of_injective _ (Option.some_injective V)]
    exact hs
  exact (card_image_of_injective F Subtype.val_injective).symm.trans (congrArg card eq)

theorem Narrow.few_singletons (h : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hk : 4 ≤ k) (hs : CutBound G k) (hb : 4 ≤ (I ∩ H).card) (c : CollarData G H M)
    (hc : ∀ K : ↥(pieces G (H \ M)),
      sliceOf col (M.image some) (some K) = (collar G M K.val).image some) :
    (univ.filter fun K => (sliceOf col (M.image some) (some K)).card = 1).card <
      2 * (I ∩ H).card - 2 := by
  rw [petal_cheap_count hc]
  exact h.few_cheap d hk hs hb c

theorem Narrow.petal_lift (h : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hk : 4 ≤ k) (hs : CutBound G k) (hb : 4 ≤ (I ∩ H).card) (c : CollarData G H M) :
    ∃ col : Option V → Option ↥(pieces G (H \ M)),
      Petals (K3.plus G) (H.image some) (M.image some) col ∧
      (univ.filter fun K => (sliceOf col (M.image some) (some K)).card = 1).card <
        2 * (I ∩ H).card - 2 := by
  obtain ⟨lab,dz,hc⟩ := c.to_petals
  exact ⟨lab,dz,h.few_singletons d hk hs hb c (fun K => (hc K).1)⟩

end Wow199

end

/- PetalPick -/
section
/- On either side, select all core tips first. If fewer than two of
   these are present, prefer tips whose petals have both the matching
   finish and a second core vertex. The unselected ineligible colors
   are counted in both orientations without choosing any default color. -/

open SimpleGraph Finset Wow190
namespace Wow199.ManyRuns
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {S H M : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
  {col : V → Option C} {i : Fin b}

def NoPick (r : ManyRuns G p n S H b) (M : Finset V) (col : V → Option C) : Prop :=
  ∀ X, ¬ChooseTwo r M col X

private def marked (r : ManyRuns G p n S H b) (M : Finset V) : Finset (Fin b) :=
  univ.filter fun i => r.L i ∈ M

private theorem mem_marked {r : ManyRuns G p n S H b} :
    i ∈ r.marked M ↔ r.L i ∈ M := by simp [marked]

private theorem marked_card (r : ManyRuns G p n S H b) (M : Finset V) :
    (r.marked M).card = (r.left ∩ M).card := by
  rw [left,← filter_mem_eq_inter,filter_image,card_image_of_injective _ r.left_inj]
  rfl

/-- Phase one releases both core starts, regardless of the other side. -/
theorem pick_core (r : ManyRuns G p n S H b) (dz : Petals G H M col)
    (h : 2 ≤ (r.left ∩ M).card) : ∃ X, ChooseTwo r M col X := by
  have hu : (r.left ∩ M).card ≤ 2 :=
    (stable_le_independence inter_subset_right
      (fun _ ha _ hb => r.left_stable _ (mem_inter.mp ha).1 _ (mem_inter.mp hb).1)).trans dz.small
  exact ⟨r.marked M,(r.marked_card M).trans (le_antisymm hu h),fun _ => mem_marked.mpr,
    fun _ hi => .inl (mem_marked.mp hi),.inl fun _ hi => mem_marked.mp hi⟩

/-- Fill up to two places, using bonus starts before other eligible
    starts. The intermediate set can be either enlarged or trimmed. -/
theorem pick_priority (r : ManyRuns G p n S H b)
    (hl : (r.left ∩ M).card ≤ 1) (hr : (r.right ∩ M).card ≤ 1)
    (he : 2 ≤ (r.exceptions M col).card) : ∃ X, ChooseTwo r M col X := by
  classical
  let P := univ.filter fun i => r.L i ∈ M ∨ r.bonus M col i
  have memP : ∀ i, i ∈ P ↔ r.L i ∈ M ∨ r.bonus M col i := by simp [P]
  have low : r.marked M ⊆ P := fun i hi => (memP i).mpr (.inl (mem_marked.mp hi))
  have high : P ⊆ r.exceptions M col := by
    intro i hi
    apply mem_exceptions.mpr
    exact ((memP i).mp hi).imp_right fun h => .inl h.2.1
  rcases le_total 2 P.card with hp | hp
  · obtain ⟨X,hX,hP,h2⟩ := exists_subsuperset_card_eq low
      ((r.marked_card M).le.trans (by omega : (r.left ∩ M).card ≤ 2)) hp
    exact ⟨X,h2,fun _ h => hX (mem_marked.mpr h),
      fun _ h => mem_exceptions.mp (high (hP h)),
      .inr ⟨hl,hr,fun i hi hn _ _ _ => ((memP i).mp (hP hi)).resolve_left hn⟩⟩
  obtain ⟨X,hP,hX,h2⟩ := exists_subsuperset_card_eq high hp he
  exact ⟨X,h2,fun i h => hP ((memP i).mpr (.inl h)),
    fun _ h => mem_exceptions.mp (hX h),
    .inr ⟨hl,hr,fun _ _ _ j hn h => (hn (hP ((memP j).mpr (.inr h)))).elim⟩⟩

theorem no_pick_iff (r : ManyRuns G p n S H b) (dz : Petals G H M col) :
    r.NoPick M col ↔ (r.left ∩ M).card ≤ 1 ∧
      ((r.right ∩ M).card ≤ 1 → (r.exceptions M col).card ≤ 1) := by
  constructor
  · intro h
    have hl : (r.left ∩ M).card ≤ 1 := by
      by_contra! hge
      obtain ⟨X,hX⟩ := r.pick_core dz hge
      exact h X hX
    refine ⟨hl,fun hr => ?_⟩
    by_contra! hge
    obtain ⟨X,hX⟩ := r.pick_priority hl hr hge
    exact h X hX
  rintro ⟨hl,he⟩ X h
  rcases h.phase with ha | ha
  · have sub : X ⊆ r.marked M := fun i hi => mem_marked.mpr (ha i hi)
    have hn := card_le_card sub
    rw [h.size,r.marked_card] at hn
    omega
  have sub : X ⊆ r.exceptions M col := fun i hi => mem_exceptions.mpr (h.eligible i hi)
  have hn := (card_le_card sub).trans (he ha.2.1)
  rw [h.size] at hn
  omega

private theorem outside_data (r : ManyRuns G p n S H b) (dz : Petals G H M col)
    (ho : i ∉ r.exceptions M col) :
    r.L i ∉ M ∧ (∀ v ∈ r.right, v ∉ M → col v ≠ col (r.L i)) ∧
    ∃ c, col (r.L i) = some c ∧ (sliceOf col M (some c)).card = 1 := by
  have h : ¬r.eligible M col i := mt mem_exceptions.mpr ho
  have hm : r.L i ∉ M := fun hx => h (.inl hx)
  refine ⟨hm,?_,?_⟩
  · intro v hv hn he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact h (.inr (.inl ⟨j,hn,he⟩))
  cases hc : col (r.L i) with
  | none => exact (hm (dz.base _ (r.left_sub (r.L_in i)) hc)).elim
  | some c =>
    have hl := card_pos.mpr (dz.core c)
    have hu : ¬ 2 ≤ (sliceOf col M (some c)).card := by
      intro hge
      exact h (.inr (.inr (by rwa [hc])))
    exact ⟨c,rfl,by omega⟩

private noncomputable def privateColors (r : ManyRuns G p n S H b)
    (M : Finset V) (col : V → Option C) : Finset (Option C) :=
  (r.exceptions M col)ᶜ.image (fun i => col (r.L i))

private theorem private_card (r : ManyRuns G p n S H b) (dz : Petals G H M col) :
    (r.privateColors M col).card + (r.exceptions M col).card = b := by
  have inj : Set.InjOn (fun i => col (r.L i)) (↑(r.exceptions M col)ᶜ : Set (Fin b)) := by
    intro i hi j hj he
    obtain ⟨h₁,_,c,hc,_⟩ := r.outside_data dz (mem_compl.mp hi)
    have h₂ := (r.outside_data dz (mem_compl.mp hj)).1
    have hx := mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨r.left_sub (r.L_in i),h₁⟩,hc⟩
    have hy := mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨r.left_sub (r.L_in j),h₂⟩,he.symm.trans hc⟩
    by_contra hn
    exact r.left_stable _ (r.L_in i) _ (r.L_in j)
      (dz.clique c _ hx _ hy (r.tips_ne hn).1)
  rw [privateColors,card_image_of_injOn inj,card_compl_add_card,Fintype.card_fin]

private theorem private_sub [Fintype C] (r : ManyRuns G p n S H b) (dz : Petals G H M col) :
    r.privateColors M col ⊆
      (univ.filter (fun c : C => (sliceOf col M (some c)).card = 1)).image some := by
  intro _ hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨_,_,c,hc,he⟩ := r.outside_data dz (mem_compl.mp hi)
  exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,he⟩,hc.symm⟩

/-- Reversing the circuit may change all run indices. Its starts are
    still exactly the old finishes, and its finishes the old starts. -/
theorem singleton_petals_of_pair [Fintype C] (r : ManyRuns G p n S H b)
    (s : ManyRuns G (rev p n) n S H b) (dz : Petals G H M col)
    (hf : r.NoPick M col) (hs : s.NoPick M col) :
    2*b-2 ≤ (univ.filter (fun c : C => (sliceOf col M (some c)).card = 1)).card := by
  have hL : s.left = r.right := by rw [left,right,s.starts_eq,r.finishes_eq]
  have hR : s.right = r.left := by
    rw [right,left,s.finishes_eq,r.starts_eq]
    ext x
    simp only [mem_openers,Arc.rev_iff]
  obtain ⟨fr,er⟩ := (r.no_pick_iff dz).mp hf
  obtain ⟨fs,es⟩ := (s.no_pick_iff dz).mp hs
  have hr' := er (by rwa [← hL])
  have hs' := es (by rwa [hR])
  have hdis : Disjoint (r.privateColors M col) (s.privateColors M col) := by
    refine Finset.disjoint_left.mpr ?_
    intro _ ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,he⟩ := mem_image.mp hb
    have ri := r.outside_data dz (mem_compl.mp hi)
    have sj := s.outside_data dz (mem_compl.mp hj)
    exact ri.2.1 _ (hL ▸ s.L_in j) sj.1 he
  have hsize := card_le_card (union_subset (r.private_sub dz) (s.private_sub dz))
  rw [card_union_of_disjoint hdis,card_image_of_injective _ (Option.some_injective C)] at hsize
  have := r.private_card dz
  have := s.private_card dz
  omega

theorem singleton_petals [Fintype C] (r : ManyRuns G p n S H b) (dz : Petals G H M col)
    (hb : 4 ≤ b) (hf : r.NoPick M col)
    (hr : ∀ s : ManyRuns G (rev p n) n S H b, s.NoPick M col) :
    2*b-2 ≤ (univ.filter (fun c : C => (sliceOf col M (some c)).card = 1)).card := by
  have he : (openers p n S H).card = b := by rw [← r.starts_eq]; exact r.left_card
  obtain ⟨s⟩ := r.gate.reverse.many_runs hb (r.gate.equal_tips.trans he)
  exact r.singleton_petals_of_pair s dz hf (hr s)

end Wow199.ManyRuns

end
