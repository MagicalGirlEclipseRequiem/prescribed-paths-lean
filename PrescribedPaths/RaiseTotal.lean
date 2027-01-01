import PrescribedPaths.Sheet

open Finset
namespace Wow199.Bank

private theorem raised_rows_card {V : Type} [DecidableEq V] (S E : Finset V) :
    (rows S E).card = S.card + E.card := by
  have hd : Disjoint (S ×ˢ ({false} : Finset Bool)) (E ×ˢ ({true} : Finset Bool)) := by
    simp only [Finset.disjoint_left, mem_product, mem_singleton]
    intro x hx hy
    have h : false = true := hx.2.symm.trans hy.2
    contradiction
  rw [rows, card_union_of_disjoint hd]
  simp

private theorem raised_top_bound {V : Type} [DecidableEq V] {S E : Finset V} {k : ℕ}
    (a : Sheet V) (hw : k ≤ S.card) :
    2 * (S.card + E.card) * a.top k S E ≤
      2 * k * a.total S E + a.spread S E := by
  have hrows : k ≤ (rows S E).card := by rw [raised_rows_card]; omega
  have h := sum_le_sum (s := (univ : Finset (Fin a.n)))
    (fun i _ => top_spread (a.f i) hrows)
  simpa only [Sheet.top, Sheet.total, Sheet.spread, sum_add_distrib, ← mul_sum,
    raised_rows_card] using h

/-- Write the credit as e+d. For N=m+e at most 2k, the remainder
    divided by k is at least N(e+d). Otherwise it is at least 2k(e+d). -/
private theorem credit_remainder {k m e d : ℕ} (hk : 4 ≤ k) (hm : 0 < m)
    (he : e ≤ m) (big : 4 ≤ e+d) (hsmall : m < 2*(e+d)) :
    (m+e)*(2*k) < 2*k*k*e + (m+e)*k*d := by
  have bound : 2*(m+e) < 2*k*e + (m+e)*d := by
    rcases le_total (m+e) (2*k) with h | h
    · have h1 := Nat.mul_le_mul_right e h
      have h2 := Nat.mul_le_mul_left (m+e) big
      rw [mul_add, Nat.mul_comm (m+e) 4] at h2
      omega
    · have h1 := Nat.mul_le_mul_right d h
      have h2 : m+e < k*(e+d) :=
        lt_of_lt_of_le (by omega : m+e < 4*(e+d)) (Nat.mul_le_mul_right _ hk)
      have h3 := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < 2)
      rw [show 2 * (k*(e+d)) = 2*k*e + 2*k*d by ring] at h3
      omega
  rw [show (m+e)*(2*k) = k*(2*(m+e)) by ring,
    show 2*k*k*e + (m+e)*k*d = k*(2*k*e + (m+e)*d) by ring]
  exact Nat.mul_lt_mul_of_pos_left bound (by omega)

private theorem raised_arithmetic {k m e c L T : ℕ}
    (hk : 4 ≤ k) (hw : k ≤ m) (he : e ≤ m) (hcredit : e ≤ c) (big : 4 ≤ c)
    (caseH : L + 2 ≤ m*k ∨ m < 2*c)
    (hlow : (2*k-1)*k*(m+1)+k*c ≤ 2*(k-1)*L + 2*T + 2*k)
    (hl : L ≤ m*k) (ht : 2*(m+e)*T ≤ 2*k*L + (m+e)*((m+e-1)*k)) :
    False := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hcredit
  have hid : (m+e) * ((2*k-1)*k*(m+1) + k*(e+d)) =
      (m+e) * (2*(k-1)*(m*k)) + (2*k*(m*k) + (m+e)*((m+e-1)*k)) +
        (2*k*k*e + (m+e)*k*d) := by
    cases m with
    | zero => omega
    | succ m =>
      cases k with
      | zero => omega
      | succ k =>
        rw [show 2*(k+1)-1=2*k+1 by omega, show m+1+e-1=m+e by omega,
          Nat.add_sub_cancel]
        ring
  have hs := Nat.mul_le_mul_left (m+e) hlow
  rw [hid, mul_add (m+e) (2*(k-1)*L + 2*T), mul_add (m+e) (2*(k-1)*L),
    show (m+e)*(2*T) = 2*(m+e)*T by ring] at hs
  have hu := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (2*k) hl) _)
  rcases caseH with slack | small
  · have h1 := Nat.mul_le_mul_left (2*(k-1)) slack
    rw [mul_add, Nat.mul_comm (2*(k-1)) 2] at h1
    have h2 : 2*(k-1)*L + 2*k < 2*(k-1)*(m*k) := by omega
    have h3 := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < m+e)
    rw [mul_add] at h3
    omega
  · have h1 := credit_remainder hk (by omega) he big small
    have h2 := Nat.mul_le_mul_left (m+e) (Nat.mul_le_mul_left (2*(k-1)) hl)
    omega

/-- Either two unused units of real-row load or sufficiently much
    credit rules out the loss of one extra unit in the new columns. -/
theorem no_loss_scores {V J : Type} [DecidableEq V] {S E : Finset V} {k : ℕ}
    {P : Finset J} {p : J → Sheet V}
    (hk : 4 ≤ k) (hw : k ≤ S.card) (he : E ⊆ S)
    (he' : E.card ≤ ∑ j ∈ P, (p j).credit)
    (big : 4 ≤ ∑ j ∈ P, (p j).credit)
    (caseH : (∑ j ∈ P, (p j).total S E) + 2 ≤ S.card*k ∨
      S.card < 2*(∑ j ∈ P, (p j).credit))
    (hlow : (2*k-1)*k*(S.card+1)+k*(∑ j ∈ P, (p j).credit) ≤
      2*(k-1)*(∑ j ∈ P, (p j).total S E) + 2*(∑ j ∈ P, (p j).top k S E) + 2*k)
    (hl : (∑ j ∈ P, (p j).total S E) ≤ S.card*k)
    (hD : (∑ j ∈ P, (p j).spread S E) ≤
      (S.card+E.card)*((S.card+E.card-1)*k)) : False := by
  have htop := sum_le_sum (s := P) fun j _ => raised_top_bound (E := E) (p j) hw
  simp only [sum_add_distrib, ← mul_sum] at htop
  exact raised_arithmetic hk hw (card_le_card he) he' big caseH hlow hl
    (htop.trans (Nat.add_le_add_left hD _))

end Wow199.Bank
