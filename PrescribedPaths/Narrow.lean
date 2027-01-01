import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import PrescribedPaths.Thin

/- Equidistant -/
section
/- Equality in a sum of cut distances forces affine independence.
   One extra coordinate records the constant function. -/

open Finset
namespace Wow199

section
variable {I J : Type} [DecidableEq I] {S : Finset I} {P : Finset J}
  {f : J → I → ℕ} {A : J → Finset I} {k : ℕ}

private theorem two_class_sum_zero {X : Type} [Fintype X] (c w : X → ℚ)
    (p : X → Prop) [DecidablePred p]
    (hc : ∑ x, c x = 0) (h1 : ∑ x, c x * (if p x then 1 else 0) = 0)
    (hw : ∀ x y, (p x ↔ p y) → w x = w y) : ∑ x, c x * w x = 0 := by
  classical
  have hw' : ∃ a b : ℚ, ∀ x, w x = (if p x then 1 else 0) * a + b := by
    by_cases h : ∃ x, p x
    · obtain ⟨u,hu⟩ := h
      by_cases h' : ∃ x, ¬p x
      · obtain ⟨v,hv⟩ := h'
        refine ⟨w u - w v, w v, fun x => ?_⟩
        by_cases hx : p x
        · rw [hw x u (iff_of_true hx hu), ite_eq_left hx, one_mul, sub_add_cancel]
        rw [hw x v (iff_of_false hx hv), ite_eq_right hx, zero_mul, zero_add]
      push Not at h'
      exact ⟨0,w u,fun x => by rw [hw x u (iff_of_true (h' x) hu), mul_zero, zero_add]⟩
    push Not at h
    rcases isEmpty_or_nonempty X with hv | hv
    · exact ⟨0,0,fun x => isEmptyElim x⟩
    obtain ⟨v⟩ := hv
    exact ⟨0,w v,fun x => by rw [hw x v (iff_of_false (h x) (h v)), mul_zero, zero_add]⟩
  obtain ⟨a,b,h⟩ := hw'
  simp only [h, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, h1, hc, zero_mul, add_zero]

/-- An equidistant system of rows, each column having a fixed two-part
    partition, has at most one more row than columns. -/
theorem equidistant_card (hk : 0 < k)
    (hpart : ∀ j ∈ P, ∀ x ∈ S, ∀ y ∈ S, (x ∈ A j ↔ y ∈ A j) → f j x = f j y)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (∑ j ∈ P, Nat.dist (f j x) (f j y)) = k) :
    S.card ≤ P.card + 1 := by
  classical
  let v : S → (Option P → ℚ) := fun x o =>
    match o with
    | none => 1
    | some j => if x.val ∈ A j.val then 1 else 0
  have hi : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he x
    have van (j : Option P) : (∑ y : S, c y * v y j) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congrFun he j
    have hc : (∑ y : S, c y) = 0 := by simpa [v] using van none
    have hcol (j : J) (hj : j ∈ P) :
        (∑ y : S, c y * (Nat.dist (f j x.val) (f j y.val) : ℚ)) = 0 := by
      apply two_class_sum_zero c _ (fun y : S => y.val ∈ A j) hc (van (some ⟨j,hj⟩))
      intro y z hyz
      rw [hpart j hj _ y.property _ z.property hyz]
    have hsum : (∑ y : S, c y * (∑ j ∈ P, (Nat.dist (f j x.val) (f j y.val) : ℚ))) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_eq_zero hcol
    have hh (y : S) : (∑ j ∈ P, (Nat.dist (f j x.val) (f j y.val) : ℚ)) =
        (k : ℚ) - if y = x then (k : ℚ) else 0 := by
      by_cases h : y = x
      · subst y
        simp [Nat.dist]
      rw [ite_eq_right h, sub_zero, ← Nat.cast_sum,
        hd _ x.property _ y.property (fun a => h (Subtype.ext a.symm))]
    simp only [hh, mul_sub, sum_sub_distrib, ← sum_mul, hc, zero_mul,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, zero_sub, neg_eq_zero] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right (Nat.cast_ne_zero.mpr hk.ne')
  simpa only [Module.finrank_pi, Fintype.card_option, Fintype.card_coe] using
    hi.fintype_card_le_finrank

end
end Wow199

end

/- RowCount -/
section
open Finset
namespace Wow199

variable {I J : Type} [DecidableEq I] {S A : Finset I} {k : ℕ} {P : Finset J}

def rowSpread (S : Finset I) (f : I → ℕ) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, Nat.dist (f x) (f y)

noncomputable def topLoad (S : Finset I) (k : ℕ) (f : I → ℕ) : ℕ :=
  (powersetCard k S).sup (fun A => ∑ x ∈ A, f x)

omit [DecidableEq I] in
theorem top_exists (f : I → ℕ) (hk : k ≤ S.card) :
    ∃ A ⊆ S, A.card = k ∧ (∑ x ∈ A, f x) = topLoad S k f := by
  obtain ⟨A,hA,hle⟩ := (powersetCard k S).exists_max_image (fun A => ∑ x ∈ A, f x)
    (powersetCard_nonempty.mpr hk)
  exact ⟨A,(mem_powersetCard.mp hA).1,(mem_powersetCard.mp hA).2,
    le_antisymm (Finset.le_sup (f := fun A => ∑ x ∈ A, f x) hA) (Finset.sup_le hle)⟩

omit [DecidableEq I] in
theorem top_ge (f : I → ℕ) (ha : A ⊆ S) (hc : A.card = k) :
    (∑ x ∈ A, f x) ≤ topLoad S k f :=
  Finset.le_sup (f := fun A => ∑ x ∈ A, f x) (mem_powersetCard.mpr ⟨ha,hc⟩)

omit [DecidableEq I] in
theorem top_le_total (S : Finset I) (k : ℕ) (f : I → ℕ) :
    topLoad S k f ≤ ∑ x ∈ S, f x :=
  Finset.sup_le fun _ ha => sum_le_sum_of_subset (mem_powersetCard.mp ha).1

private def pickValue (A : Finset I) (f : I → ℕ) (x y : I) :=
  if x ∈ A then f y else 0

private theorem pick_self (f : I → ℕ) (ha : A ⊆ S) :
    ∑ x ∈ S, pickValue A f x x = ∑ x ∈ A, f x := by
  unfold pickValue
  rw [← sum_filter,filter_mem_eq_of_subset ha]

private theorem pick_any (f : I → ℕ) (ha : A ⊆ S) (y : I) :
    ∑ x ∈ S, pickValue A f x y = A.card * f y := by
  unfold pickValue
  rw [← sum_filter,filter_mem_eq_of_subset ha,sum_const,Nat.nsmul_eq_mul]

/-- Charging the distance between two rows pays for crossing a partition.
    Within either side equality forces constant entries. -/
theorem cut_spread (f : I → ℕ) (ha : A ⊆ S) :
    2*S.card*(∑ x ∈ A, f x) ≤ 2*A.card*(∑ x ∈ S, f x) + rowSpread S f ∧
    (2*S.card*(∑ x ∈ A, f x) = 2*A.card*(∑ x ∈ S, f x) + rowSpread S f →
      ∀ x ∈ S, ∀ y ∈ S, (x ∈ A ↔ y ∈ A) → f x = f y) := by
  let a := fun x y => pickValue A f x x + pickValue A f y y
  let b := fun x y => pickValue A f x y + pickValue A f y x + Nat.dist (f x) (f y)
  have hab : ∀ x ∈ S, ∀ y ∈ S, a x y ≤ b x y := by
    intro x _ y _
    simp only [a,b,pickValue,Nat.dist]
    split_ifs <;> omega
  have hl : (∑ x ∈ S, ∑ y ∈ S, a x y) = 2*S.card*(∑ x ∈ A, f x) := by
    simp only [a,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,pick_self f ha,
      ← mul_sum]
    ring
  have hr : (∑ x ∈ S, ∑ y ∈ S, b x y) =
      2*A.card*(∑ x ∈ S, f x) + rowSpread S f := by
    have hxy : (∑ x ∈ S, ∑ y ∈ S, pickValue A f x y) = A.card * ∑ x ∈ S, f x := by
      rw [sum_comm]
      simp only [pick_any f ha, ← mul_sum]
    simp only [b,sum_add_distrib,pick_any f ha,← mul_sum,hxy,rowSpread]
    ring
  rw [← hl, ← hr]
  have hab' := fun x hx => sum_le_sum (hab x hx)
  refine ⟨sum_le_sum hab', ?_⟩
  intro he x hx y hy hmem
  have h := (sum_eq_sum_iff_of_le hab').mp he x hx
  have hxy := (sum_eq_sum_iff_of_le (hab x hx)).mp h y hy
  by_cases hxa : x ∈ A
  · simp only [a,b,pickValue,ite_eq_left hxa,ite_eq_left (hmem.mp hxa),Nat.dist] at hxy
    omega
  simp only [a,b,pickValue,ite_eq_right hxa,ite_eq_right (mt hmem.mpr hxa),Nat.dist] at hxy
  omega

theorem top_spread (f : I → ℕ) (hk : k ≤ S.card) :
    2*S.card*topLoad S k f ≤ 2*k*(∑ x ∈ S, f x) + rowSpread S f := by
  obtain ⟨A,ha,hc,he⟩ := top_exists f hk
  rw [← he, ← hc]
  exact (cut_spread f ha).1

end Wow199

end

/- RowSpread -/
section
open Finset
namespace Wow199

section
variable {I J : Type} [DecidableEq I] {S : Finset I} {P : Finset J}
  {k : ℕ} {f : J → I → ℕ}

theorem total_spread (f : J → I → ℕ) (hpos : 1 ≤ S.card)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (∑ j ∈ P, Nat.dist (f j x) (f j y)) ≤ k) :
    (∑ j ∈ P, rowSpread S (f j)) ≤ S.card * ((S.card - 1) * k) ∧
    ((∑ j ∈ P, rowSpread S (f j)) = S.card * ((S.card - 1) * k) →
       ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (∑ j ∈ P, Nat.dist (f j x) (f j y)) = k) := by
  let d := fun x y => ∑ j ∈ P, Nat.dist (f j x) (f j y)
  let b := fun x y : I => if x = y then 0 else k
  have hle : ∀ x ∈ S, ∀ y ∈ S, d x y ≤ b x y := by
    intro x hx y hy
    by_cases h : x = y
    · subst y
      simp [d,b,Nat.dist]
    simpa only [b,ite_eq_right h] using hd x hx y hy
  have h1 : (∑ j ∈ P, rowSpread S (f j)) = ∑ x ∈ S, ∑ y ∈ S, d x y := by
    unfold rowSpread
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have h2 : (∑ x ∈ S, ∑ y ∈ S, b x y) = S.card * ((S.card - 1) * k) := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro x hx
    have hbx : (∑ y ∈ S, b x y) + k = S.card * k := by
      have he : (∑ y ∈ S, if x = y then k else 0) = k := by simp [hx]
      conv_lhs => rhs; rw [← he]
      rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun y _ => ?_
      unfold b
      split <;> simp
    rw [show S.card = S.card - 1 + 1 from (Nat.sub_add_cancel hpos).symm, add_mul,
      one_mul] at hbx
    exact Nat.add_right_cancel hbx
  rw [h1, ← h2]
  have hle' := fun x hx => sum_le_sum (hle x hx)
  refine ⟨sum_le_sum hle',fun he x hx y hy hne => ?_⟩
  have ht := (sum_eq_sum_iff_of_le hle').mp he _ hx
  have hv := (sum_eq_sum_iff_of_le (hle x hx)).mp ht _ hy
  simpa only [b,ite_eq_right hne] using hv

theorem total_truncation (f : J → I → ℕ) (hk : k ≤ S.card) (hp : 0 < k)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (∑ j ∈ P, Nat.dist (f j x) (f j y)) ≤ k) :
    2*S.card*(∑ j ∈ P, topLoad S k (f j)) ≤
      2*k*(∑ j ∈ P, ∑ x ∈ S, f j x) + S.card * ((S.card - 1) * k) ∧
    (2*S.card*(∑ j ∈ P, topLoad S k (f j)) =
      2*k*(∑ j ∈ P, ∑ x ∈ S, f j x) + S.card * ((S.card - 1) * k) →
      S.card ≤ P.card + 1) := by
  have hpS : 1 ≤ S.card := hp.trans_le hk
  obtain ⟨ht,he⟩ := total_spread f hpS hd
  let a := fun j => 2*S.card*topLoad S k (f j)
  let b := fun j => 2*k*(∑ x ∈ S, f j x) + rowSpread S (f j)
  have hc : ∀ j ∈ P, a j ≤ b j := fun j _ => top_spread (f j) hk
  have hc' := sum_le_sum hc
  have ht' : 2*S.card*(∑ j ∈ P, topLoad S k (f j)) ≤
      2*k*(∑ j ∈ P, ∑ x ∈ S, f j x) + ∑ j ∈ P, rowSpread S (f j) := by
    simpa only [a,b,sum_add_distrib,← mul_sum] using hc'
  refine ⟨ht'.trans (Nat.add_le_add_left ht _), ?_⟩
  intro hu
  have hdist := he (by omega)
  have heq : (∑ j ∈ P, a j) = ∑ j ∈ P, b j := by
    simp only [a,b,sum_add_distrib,← mul_sum]
    omega
  choose A ha hcard htop using fun j => top_exists (f j) hk
  refine equidistant_card (f := f) (A := A) hp ?_ hdist
  intro j hj
  apply (cut_spread (f j) (ha j)).2
  rw [hcard,htop]
  exact (sum_eq_sum_iff_of_le hc).mp heq j hj

end
end Wow199

end

/- Truncate -/
section
/- A strict averaging lemma. Rows have total at most k and their
   distances have a common upper bound k. The column weights b sum
   to one more than the number of rows. -/

open Finset
namespace Wow199
variable {I J : Type} [DecidableEq I] {S : Finset I} {P : Finset J}
  {k m L T : ℕ}

private theorem weighted_identity (hk : 0 < k) (hm : 0 < m) :
    m * ((2 * k - 1) * k * (m+1)) =
    m * (2 * (k - 1) * (m*k)) + (2*k*(m*k) + m*((m-1)*k)) := by
  cases m with
  | zero => omega
  | succ m =>
    cases k with
    | zero => omega
    | succ k =>
      rw [show 2*(k+1)-1=2*k+1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring

private theorem weighted_limit (hk : 0 < k) (hm : 0 < m) (hl : L ≤ m*k)
    (ht : 2*m*T ≤ 2*k*L + m*((m-1)*k))
    (hh : (2*k-1)*k*(m+1) ≤ 2*(k-1)*L + 2*T) :
    (2*k-1)*k*(m+1) = 2*(k-1)*L + 2*T ∧ 2*m*T = 2*k*L + m*((m-1)*k) := by
  have h1 := Nat.mul_le_mul_left m hh
  rw [weighted_identity hk hm, mul_add m, show m*(2*T)=2*m*T by ring] at h1
  have h2 := Nat.mul_le_mul_left m (Nat.mul_le_mul_left (2*(k-1)) hl)
  have h3 := Nat.mul_le_mul_left (2*k) hl
  refine ⟨le_antisymm hh (Nat.le_of_mul_le_mul_left ?_ hm),by omega⟩
  rw [weighted_identity hk hm, mul_add m, show m*(2*T)=2*m*T by ring]
  omega

/-- There is a strictly deficient column, even when only the largest k
    terms of its load are counted once in the weighted comparison. -/
theorem strict_truncation (f : J → I → ℕ) (b : J → ℕ)
    (hk : k ≤ S.card) (hp : 3 ≤ k) (hb : (∑ j ∈ P, b j) = S.card+1)
    (hs : (∑ j ∈ P, ∑ x ∈ S, f j x) ≤ S.card*k)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (∑ j ∈ P, Nat.dist (f j x) (f j y)) ≤ k)
    (hsmall : ∀ j ∈ P, b j ≤ 2 →
      (2*k-1)*k*b j < 2*(k-1)*(∑ x ∈ S, f j x) + 2*topLoad S k (f j)) :
    ∃ j ∈ P, 3 ≤ b j ∧
      2*(k-1)*(∑ x ∈ S, f j x) + 2*topLoad S k (f j) < (2*k-1)*k*b j := by
  let a := fun j => (2*k-1)*k*b j
  let c := fun j => 2*(k-1)*(∑ x ∈ S, f j x) + 2*topLoad S k (f j)
  by_contra! hn
  have h : ∀ j ∈ P, a j ≤ c j := by
    intro j hj
    rcases le_or_gt 3 (b j) with h | h
    · exact hn j hj h
    exact (hsmall j hj (by omega)).le
  have htot := sum_le_sum h
  simp only [a,c,sum_add_distrib,← mul_sum,hb] at htot
  obtain ⟨hu,he⟩ := total_truncation f hk (by omega) hd
  obtain ⟨hl,ht⟩ := weighted_limit (by omega) (by omega) hs hu htot
  have heq : (∑ j ∈ P, a j) = ∑ j ∈ P, c j := by
    simpa only [a,c,sum_add_distrib,← mul_sum,hb] using hl
  have hn3 : ∀ j ∈ P, 3 ≤ b j := by
    intro j hj
    by_contra! hh
    exact (hsmall j hj (by omega)).ne ((sum_eq_sum_iff_of_le h).mp heq j hj)
  have hcnt := sum_le_sum hn3
  rw [hb,sum_const,Nat.nsmul_eq_mul] at hcnt
  have := he ht
  omega

end Wow199

end

/- Narrow -/
section
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k b r : ℕ} {R S Y H I : Finset V}

noncomputable def peakLoad (G : SimpleGraph V) (k : ℕ) (S H : Finset V) : ℕ :=
  topLoad S k (fun s => capacity G s H)

omit [Fintype V] in
theorem peak_le_load (G : SimpleGraph V) (k : ℕ) (S H : Finset V) :
    peakLoad G k S H ≤ loadAt G S H :=
  top_le_total S k _

omit [Fintype V] in
theorem peak_lower (h : k ≤ (piecesAt G H S).card)
    (hl : ∀ s ∈ S, Hits G s H → r ≤ capacity G s H) :
    k*r ≤ peakLoad G k S H := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq h
  have hc' : A ⊆ S := fun _ hx => (mem_piecesAt.mp (ha hx)).1
  refine le_trans ?_ (top_ge (fun s => capacity G s H) hc' hc)
  rw [← hc, ← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => hl x (hc' hx) (mem_piecesAt.mp (ha hx)).2

omit [Fintype V] in
theorem peak_small_row (h : k ≤ (piecesAt G H S).card)
    (hl : peakLoad G k S H < k*r) :
    ∃ s ∈ S, Hits G s H ∧ capacity G s H < r := by
  by_contra! hn
  exact hl.not_ge (peak_lower h hn)

theorem Sides.peak_basic (d : Sides G R S Y I) (hs : CutBound G k)
    (hh : Piece G Y H) :
    k * min 2 (max 1 (I ∩ H).card) ≤ peakLoad G k S H := by
  apply peak_lower (hh.boundary d.exterior d.split d.left d.right d.cover hs)
  intro s hs' hit
  have ho : s ∉ H := fun hi => Finset.disjoint_left.mp d.left (hh.sub hi) hs'
  by_cases h2 : 1 < (I ∩ H).card
  · obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp h2
    obtain ⟨hxi,hxh⟩ := mem_inter.mp hx
    obtain ⟨hyi,hyh⟩ := mem_inter.mp hy
    exact le_trans (min_le_left _ _) (two_capacity hh.connected ho hit hxh hyh hne
      (d.stable _ hxi _ hyi))
  obtain ⟨x,hx⟩ := hh.nonempty
  have hl := half_capacity hh.connected ho hit (singleton_subset_iff.mpr hx) (.start _)
  rw [card_singleton] at hl
  omega

private theorem weight_top {L T : ℕ} (hp : 0 < k) (hl : T ≤ L) :
    2*k*T ≤ 2*(k-1)*L + 2*T := by
  have h := Nat.mul_le_mul_left (2*(k-1)) hl
  rw [show 2*k*T = 2*(k-1)*T + 2*T by
    cases k with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel]; ring]
  omega

private theorem weight_small {L T : ℕ} (hp : 0 < k) (hb : b ≤ 2)
    (hl : T ≤ L) (ht : k * min 2 (max 1 b) ≤ T) :
    (2*k-1)*k*b < 2*(k-1)*L + 2*T := by
  apply lt_of_lt_of_le _ (weight_top hp hl)
  rcases Nat.eq_zero_or_pos b with rfl|h
  · simp only [mul_zero]
    have ht' : 0 < T := lt_of_lt_of_le (Nat.mul_pos hp (by omega)) ht
    exact Nat.mul_pos (by omega) ht'
  rw [show min 2 (max 1 b) = b by omega] at ht
  rw [Nat.mul_assoc (2*k-1)]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : 2*k-1 < 2*k)
    (Nat.mul_pos hp h)) (Nat.mul_le_mul_left _ ht)

/-- Load is measured over every contact. Peak is the load of the k largest
    contacts. Both are attached to one and the same component. -/
structure Narrow (G : SimpleGraph V) (k : ℕ) (S Y I H : Finset V) : Prop where
  part : Piece G Y H
  multiple : 3 ≤ (I ∩ H).card
  deficit : 2*(k-1)*loadAt G S H + 2*peakLoad G k S H < (2*k-1)*k*(I ∩ H).card
  peak : 2*peakLoad G k S H < (2*k-1)*(I ∩ H).card
  boundary : k ≤ (piecesAt G H S).card
  sparse : ∃ s ∈ S, Hits G s H ∧ capacity G s H < (I ∩ H).card
  upper : ∀ T ⊆ H, Sprout G T → T.card + 2 ≤ 2 * (I ∩ H).card

theorem Sides.narrow (d : Sides G R S Y I) (hk : 3 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) (hw : k ≤ S.card) :
    ∃ H, Narrow G k S Y I H := by
  let f := fun (H : Finset V) (s : V) => capacity G s H
  let b := fun H => (I ∩ H).card
  have hsum : (∑ H ∈ pieces G Y, b H) = S.card+1 :=
    (count_pieces d.inner).trans d.size
  have hp : 0 < k := by omega
  have hn := strict_truncation f b hw hk hsum (d.total ht)
    (fun _ hx _ hy => d.row_distance ht hx hy)
    (fun _ hH hb => weight_small hp hb (peak_le_load ..) (d.peak_basic hs (mem_pieces.mp hH)))
  obtain ⟨H,hH,hb,hl⟩ := hn
  have part := mem_pieces.mp hH
  change 2*(k-1)*loadAt G S H + 2*peakLoad G k S H < (2*k-1)*k*b H at hl
  have hm := lt_of_le_of_lt (weight_top hp (peak_le_load ..)) hl
  rw [show 2*k*peakLoad G k S H = k*(2*peakLoad G k S H) by ring,
    show (2*k-1)*k*b H = k*((2*k-1)*b H) by ring] at hm
  have hpeak := Nat.lt_of_mul_lt_mul_left hm
  have hlt : peakLoad G k S H < k*b H := by
    have ht' := Nat.mul_le_mul_right (b H) (Nat.sub_le (2*k) 1)
    rw [Nat.mul_assoc] at ht'
    omega
  have hbound := part.boundary d.exterior d.split d.left d.right d.cover hs
  obtain ⟨s,hs',hit,hc⟩ := peak_small_row hbound hlt
  refine ⟨H,part,hb,hl,hpeak,hbound,⟨s,hs',hit,hc⟩,?_⟩
  intro T htH htree
  have ho : s ∉ H := fun hi => Finset.disjoint_left.mp d.left (part.sub hi) hs'
  have := half_capacity part.connected ho hit htH htree
  change _ ≤ 2*b H
  omega

end Wow199

end
