import PrescribedPaths.Sheet

/- Sum ordered row pairs by their underlying real vertices. A pair of
   double groups can use the load bound even when one individual gap
   exceeds k. The comparison matrix is zero on the diagonal and k
   everywhere else. -/

open Finset
namespace Wow199.Bank
variable {V : Type} [DecidableEq V] {S E : Finset V} {k : ℕ}

omit [DecidableEq V] in
private theorem flags_disjoint (S E : Finset V) :
    Disjoint (S ×ˢ ({false} : Finset Bool)) (E ×ˢ ({true} : Finset Bool)) := by
  apply Finset.disjoint_left.mpr
  intro r hr hr'
  have e := (mem_singleton.mp (mem_product.mp hr).2).symm.trans
    (mem_singleton.mp (mem_product.mp hr').2)
  contradiction

private theorem flag_image (S : Finset V) (a : Bool) :
    S ×ˢ ({a} : Finset Bool) = S.image (fun x => (x,a)) := by
  ext r
  constructor
  · intro h
    obtain ⟨hx,ha⟩ := mem_product.mp h
    exact mem_image.mpr ⟨r.1,hx,Prod.ext rfl (mem_singleton.mp ha).symm⟩
  intro h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact mem_product.mpr ⟨hx,mem_singleton_self _⟩

private theorem row_sum (he : E ⊆ S) (f : V × Bool → ℕ) :
    (∑ r ∈ rows S E, f r) = ∑ x ∈ S, (f (x,false) + if x ∈ E then f (x,true) else 0) := by
  have inj (a : Bool) : Function.Injective (fun x : V => (x,a)) :=
    fun _ _ h => (Prod.mk.inj h).1
  rw [rows,sum_union (flags_disjoint S E),flag_image,flag_image,
    sum_image (inj false).injOn,sum_image (inj true).injOn,
    sum_add_distrib,← sum_filter,filter_mem_eq_of_subset he]

private def pairCost (E : Finset V) (d : V × Bool → V × Bool → ℕ) (x y : V) : ℕ :=
  (d (x,false) (y,false) + if y ∈ E then d (x,false) (y,true) else 0) +
    if x ∈ E then
      d (x,true) (y,false) + if y ∈ E then d (x,true) (y,true) else 0
    else 0

private theorem group_rows (he : E ⊆ S) (d : V × Bool → V × Bool → ℕ) :
    (∑ r ∈ rows S E, ∑ s ∈ rows S E, d r s) = ∑ x ∈ S, ∑ y ∈ S, pairCost E d x y := by
  rw [row_sum he]
  apply sum_congr rfl
  intro x _
  rw [row_sum he,row_sum he]
  by_cases h : x ∈ E <;> simp [pairCost,h,sum_add_distrib]

private def flat (k : ℕ) (r s : V × Bool) : ℕ := if r = s then 0 else k

private theorem group_bound (d : V × Bool → V × Bool → ℕ) (w : V × Bool → ℕ)
    (hz : ∀ r, d r r = 0) (hc : ∀ r s, d r s = d s r)
    (hd : ∀ r s, d r s ≤ w r + w s)
    (hw : ∀ x ∈ S, w (x,false) + w (x,true) ≤ k)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d (x,false) (y,false) ≤ k)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      d (x,false) (y,false) + d (x,true) (y,false) ≤ 2*k)
    (E : Finset V) (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
    pairCost E d x y ≤ pairCost E (flat k) x y := by
  by_cases eq : x = y
  · subst y
    by_cases h : x ∈ E
    · have h1 := hd (x,false) (x,true)
      have h2 := hd (x,true) (x,false)
      have wx := hw x hx
      simp [pairCost,flat,h,hz]
      omega
    simp [pairCost,flat,h,hz]
  by_cases hxE : x ∈ E
  · by_cases hyE : y ∈ E
    · have h00 := hd (x,false) (y,false)
      have h01 := hd (x,false) (y,true)
      have h10 := hd (x,true) (y,false)
      have h11 := hd (x,true) (y,true)
      have wx := hw x hx
      have wy := hw y hy
      simp [pairCost,flat,hxE,hyE,eq]
      omega
    have h := hp x hx y hy eq
    simp [pairCost,flat,hxE,hyE,eq]
    omega
  by_cases hyE : y ∈ E
  · have h := hp y hy x hx (Ne.symm eq)
    rw [hc (y,false) (x,false),hc (y,true) (x,false)] at h
    simp [pairCost,flat,hxE,hyE,eq]
    omega
  simpa [pairCost,flat,hxE,hyE,eq] using hs x hx y hy eq

private theorem flat_total (R : Finset (V × Bool)) (hm : 1 ≤ R.card) (k : ℕ) :
    (∑ r ∈ R, ∑ s ∈ R, flat k r s) = R.card * ((R.card - 1) * k) := by
  rw [← Nat.nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro r hr
  have hb : (∑ s ∈ R, flat k r s) + k = R.card * k := by
    have diag : (∑ s ∈ R, if r = s then k else 0) = k := by simp [hr]
    conv_lhs => rhs; rw [← diag]
    rw [← sum_add_distrib,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro s _
    unfold flat
    split <;> simp
  rw [show R.card = R.card - 1 + 1 from (Nat.sub_add_cancel hm).symm,
    Nat.add_mul, Nat.one_mul] at hb
  exact Nat.add_right_cancel hb

variable {J : Type} {P : Finset J} {p : J → Sheet V}

private theorem all_distances (p : J → Sheet V) (P : Finset J) (S E : Finset V) :
    (∑ j ∈ P, (p j).spread S E) =
      ∑ r ∈ rows S E, ∑ s ∈ rows S E, ∑ j ∈ P, (p j).gap r s := by
  have one (j : J) : (p j).spread S E =
      ∑ r ∈ rows S E, ∑ s ∈ rows S E, (p j).gap r s := by
    unfold Sheet.spread rowSpread Sheet.gap
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [one]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The single and mixed bounds control the total spread, with the
    load bound supplying all pairs within and across double groups. -/
theorem grouped_spread (he : E ⊆ S) (hm : 1 ≤ S.card)
    (_hz : ∀ j ∈ P, ∀ x ∉ E, ∀ i, (p j).f i (x,true) = 0)
    (hw : ∀ x ∈ S, (∑ j ∈ P, ((p j).wt (x,false) + (p j).wt (x,true))) ≤ k)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (∑ j ∈ P, (p j).gap (x,false) (y,false)) ≤ k)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (∑ j ∈ P, ((p j).gap (x,false) (y,false) + (p j).gap (x,true) (y,false))) ≤ 2*k) :
    (∑ j ∈ P, (p j).spread S E) ≤ (S.card + E.card)*((S.card + E.card - 1)*k) := by
  -- No entry outside the actual rows enters the distance argument.
  let d := fun r s => ∑ j ∈ P, (p j).gap r s
  let w := fun r => ∑ j ∈ P, (p j).wt r
  have zero (r) : d r r = 0 := by simp [d,Sheet.gap,Nat.dist]
  have sym (r s) : d r s = d s r := by
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    unfold Nat.dist
    omega
  have bound (r s) : d r s ≤ w r + w s := by
    unfold d w
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    unfold Sheet.gap Sheet.wt
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold Nat.dist
    omega
  have load : ∀ x ∈ S, w (x,false) + w (x,true) ≤ k := by
    intro x hx
    simpa only [w,sum_add_distrib] using hw x hx
  have mixed : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      d (x,false) (y,false) + d (x,true) (y,false) ≤ 2*k := by
    intro x hx y hy hxy
    simpa only [d,sum_add_distrib] using hp x hx y hy hxy
  have size : (rows S E).card = S.card + E.card := by
    rw [rows,card_union_of_disjoint (flags_disjoint S E)]
    simp
  have total := flat_total (rows S E) (by omega) k
  rw [size] at total
  rw [all_distances,← total,group_rows he,group_rows he]
  exact sum_le_sum fun x hx => sum_le_sum fun y hy =>
    group_bound d w zero sym bound load hs mixed E x hx y hy

end Wow199.Bank
