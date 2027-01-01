import PrescribedPaths.TightGlobal

/- A tree attaining the full order bound forces a large entry in
   every row meeting its component. A row missing the component
   has room for at least two further units in the original load. -/

open SimpleGraph Finset WowRadius84
namespace Wow199

def LargeTree {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (T : Finset V) : Prop :=
  ∃ A ⊆ T, Sprout G A ∧ k+2 ≤ A.card

namespace LargeTree
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {H T S R Y I : Finset V} {k : ℕ} {x y : V}

theorem high (t : LargeTree G k T) (d : Sides G R S Y I) (t' : Piece G Y T)
    (hx : x ∈ S) (hit : Hits G x T) : k + 2 ≤ 2 * capacity G x T := by
  obtain ⟨A,ha,hA,hs⟩ := t
  have hn : x ∉ T := fun h => Finset.disjoint_left.mp d.left (t'.sub h) hx
  exact hs.trans (half_capacity t'.connected hn hit ha hA)

theorem unique (t : LargeTree G k T) (h : LargeTree G k H) (d : Sides G R S Y I)
    (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (t' : Piece G Y T) (h' : Piece G Y H) : T = H := by
  by_contra ne
  have positive {A : Finset V} (ha : Piece G Y A) : (piecesAt G A S).Nonempty :=
    card_pos.mp ((show 0 < k by omega).trans_le
      (ha.boundary d.exterior d.split d.left d.right d.cover hs))
  have large {A : Finset V} (ha : LargeTree G k A) (hp : Piece G Y A) :
      ∀ z ∈ piecesAt G A S, (k+3)/2 ≤ capacity G z A := by
    intro z hz
    obtain ⟨hz',hit⟩ := mem_piecesAt.mp hz
    have := ha.high d hp hz' hit
    omega
  have := d.conflict ht t' h' ne (large t t') (large h h') (positive t') (positive h')
  omega

omit [Fintype V] in
private theorem zero_of_miss (hy : y ∉ T) (hm : ¬Hits G y T) : capacity G y T = 0 := by
  obtain ⟨A,ha,hA,he⟩ := capacity_witness G y T
  have all : ∀ z ∈ insert y A, z = y :=
    fun z hz => hA.uniform (fun v => v = y) (fun _ _ w hw e h =>
      (mem_insert.mp hw).resolve_right (fun h' => hm ⟨w,ha h',h ▸ e⟩))
      y (mem_insert_self ..) z hz rfl
  rw [← he,card_eq_zero]
  exact eq_empty_of_forall_notMem fun v hv =>
    hy (all v (mem_insert_of_mem hv) ▸ ha hv)

/-- On the omitted component the row distance counts the entire large
    entry. On all the other components it bounds the change in total. -/
theorem row_slack (t : LargeTree G k T) (d : Sides G R S Y I)
    (ht : TreeBound G k) (t' : Piece G Y T) (hx : x ∈ S) (hit : Hits G x T)
    (hy : y ∈ S) (hm : ¬Hits G y T) :
    (∑ J ∈ pieces G Y, capacity G y J) + 2 ≤ k := by
  have hmem := mem_pieces.mpr t'
  have hzero := zero_of_miss (fun h => Finset.disjoint_left.mp d.left (t'.sub h) hy) hm
  have hd := d.row_distance ht hx hy
  have hr := d.row ht hx
  have hh := t.high d t' hx hit
  have rest : (∑ J ∈ (pieces G Y).erase T, capacity G y J) ≤
      ∑ J ∈ (pieces G Y).erase T,
        (capacity G x J + Nat.dist (capacity G x J) (capacity G y J)) := by
    apply sum_le_sum
    intro J _
    unfold Nat.dist
    omega
  rw [sum_add_distrib] at rest
  rw [← add_sum_erase _ _ hmem] at hr hd ⊢
  rw [hzero,show Nat.dist (capacity G x T) 0 = capacity G x T by simp [Nat.dist]] at hd
  rw [hzero]
  omega

omit [Fintype V] in
private theorem total_of_slack (d : Sides G R S Y I) (ht : TreeBound G k)
    (hy : y ∈ S) (hrow : (∑ J ∈ pieces G Y, capacity G y J) + 2 ≤ k) :
    (∑ J ∈ pieces G Y, loadAt G S J) + 2 ≤ S.card*k := by
  have rest : (∑ z ∈ S.erase y, ∑ J ∈ pieces G Y, capacity G z J) ≤
      ∑ _z ∈ S.erase y, k := sum_le_sum fun _ hz => d.row ht (mem_of_mem_erase hz)
  unfold loadAt
  rw [sum_comm,← Nat.nsmul_eq_mul,← sum_const]
  rw [← add_sum_erase _ (fun z => ∑ J ∈ pieces G Y, capacity G z J) hy,
    ← add_sum_erase _ (fun _ => k) hy]
  omega

private theorem full_arith {m b L P : ℕ} (hk : 4 ≤ k)
    (hl : m*(k+2) ≤ 2*L) (hd : 2*(k-1)*L + 2*P < (2*k-1)*k*b) :
    m < 2*b := by
  by_contra! h
  have hb := (Nat.mul_le_mul_right (k+2) h).trans hl
  rw [Nat.mul_assoc] at hb
  have hL : b*(k+2) ≤ L := by omega
  have coeff : (2*k-1)*k ≤ 2*(k-1)*(k+2) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one, Nat.sub_mul, Nat.mul_add (2*k)]
    omega
  have bound : (2*k-1)*k*b ≤ 2*(k-1)*L := by
    apply (Nat.mul_le_mul_right b coeff).trans
    rw [Nat.mul_assoc (2*(k-1)),Nat.mul_comm (k+2)]
    exact Nat.mul_le_mul_left _ hL
  omega

theorem slack (t : LargeTree G k T) (d : Sides G R S Y I)
    (hk : 4 ≤ k) (ht : TreeBound G k) (h : Narrow G k S Y I T) :
    (∑ J ∈ pieces G Y, loadAt G S J) + 2 ≤ S.card*k ∨ S.card < 2*(I ∩ T).card := by
  by_cases hall : ∀ y ∈ S, Hits G y T
  · right
    have lower : S.card*(k+2) ≤ 2*loadAt G S T := by
      unfold loadAt
      rw [← Nat.nsmul_eq_mul,← sum_const,mul_sum]
      exact sum_le_sum fun x hx => t.high d h.part hx (hall x hx)
    exact full_arith hk lower h.deficit
  push Not at hall
  obtain ⟨y,hy,hm⟩ := hall
  obtain ⟨x,hx,hit,_⟩ := h.sparse
  exact .inl (total_of_slack d ht hy (t.row_slack d ht h.part hx hit hy hm))

end LargeTree
end Wow199
