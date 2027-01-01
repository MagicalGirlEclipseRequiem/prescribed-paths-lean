import PrescribedPaths.Sheet

open Finset
namespace Wow199.Bank

variable {V : Type} [DecidableEq V] {S E : Finset V} {k : ℕ}
    {J : Type} {P : Finset J} {p : J → Sheet V} {r : J → ℕ}

private theorem bank_rows_card (S E : Finset V) :
    (rows S E).card = S.card + E.card := by
  have hd : Disjoint (S ×ˢ ({false} : Finset Bool)) (E ×ˢ ({true} : Finset Bool)) := by
    simp only [Finset.disjoint_left, mem_product, mem_singleton]
    intro x hx hy
    have h : false = true := hx.2.symm.trans hy.2
    contradiction
  rw [rows, card_union_of_disjoint hd]
  simp

private theorem sheet_top_bound (a : Sheet V) (hw : k ≤ S.card) :
    2 * (S.card + E.card) * a.top k S E ≤
      2 * k * a.total S E + a.spread S E := by
  have hrows : k ≤ (rows S E).card := by rw [bank_rows_card]; omega
  have h := sum_le_sum (s := (univ : Finset (Fin a.n)))
    (fun i _ => top_spread (a.f i) hrows)
  simpa only [Sheet.top, Sheet.total, Sheet.spread, sum_add_distrib, ← mul_sum,
    bank_rows_card] using h

/-- After multiplying by the enlarged row count, either a new row or
    unused credit gives a strictly positive remainder. -/
private theorem bank_excess {m e c : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hc : 0 < c) (he : e ≤ c) :
    (m+e) * (2*(k-1)*(m*k)) + (2*k*(m*k) + (m+e)*((m+e-1)*k)) <
      (m+e) * ((2*k-1)*k*(m+1) + k*c) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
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
  have hp : 0 < 2*k*k*e + (m+e)*k*d := by
    rcases Nat.eq_zero_or_pos e with h | h
    · have hd : 0 < d := by omega
      exact Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos (by omega) hk) hd)
    exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hk) hk) h) _
  rw [hid]
  exact Nat.lt_add_of_pos_right hp

/-- Positive credit cannot be paid by sheets obeying both the load
    and the aggregate spread bounds on the enlarged row set. -/
theorem no_scores (hk : 3 ≤ k) (hw : k ≤ S.card)
    (hb : (∑ j ∈ P, r j) = S.card + 1)
    (hc : 0 < ∑ j ∈ P, (p j).credit)
    (he : E ⊆ S) (he' : E.card ≤ ∑ j ∈ P, (p j).credit)
    (hex : ∀ j ∈ P, (p j).more ⊆ E)
    (hs : ∀ j ∈ P, Scored S k (r j) (p j))
    (hl : (∑ j ∈ P, (p j).total S E) ≤ S.card*k)
    (hD : (∑ j ∈ P, (p j).spread S E) ≤ (S.card+E.card)*((S.card+E.card-1)*k)) :
    False := by
  have hscore := sum_le_sum (s := P) fun j hj => (hs j hj).score E (hex j hj) he
  simp only [sum_add_distrib, ← mul_sum, hb] at hscore
  have htop := sum_le_sum (s := P) fun j _ => sheet_top_bound (E := E) (p j) hw
  simp only [sum_add_distrib, ← mul_sum] at htop
  have hu := htop.trans (Nat.add_le_add (Nat.mul_le_mul_left (2*k) hl) hD)
  have hlow := Nat.mul_le_mul_left (S.card+E.card) hscore
  rw [mul_add (S.card+E.card) (2*(k-1)*_),
    show (S.card+E.card)*(2*(∑ j ∈ P, (p j).top k S E)) =
      2*(S.card+E.card)*(∑ j ∈ P, (p j).top k S E) by ring] at hlow
  exact (bank_excess (k := k) (by omega) (by omega) hc he').not_ge
    (hlow.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)) hu))

end Wow199.Bank
