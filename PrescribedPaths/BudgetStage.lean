import PrescribedPaths.Ledger

/- BudgetStage -/
section
open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u x : V} {n k : ℕ} {R S Y I H T F : Finset V}

namespace Budget

omit [Fintype V] in
theorem Ribbon.paid {b : ℕ} (r : Ribbon G H S b) (hq : Quota G k S H)
    (hs : Disjoint S H) : k*b ≤ loadAt G S H := by
  obtain ⟨l⟩ := r.ledger
  exact l.paid hq hs (fun i => (l.strips i).pay l.classes)

def Admits (G : SimpleGraph V) (S H : Finset V) (b : ℕ) : Prop :=
  Nonempty (Ribbon (K3.plus G) (H.image some) (S.image some) b)

theorem Admits.lower {b : ℕ} (r : Admits G S H b) (d : Sides G R S Y I)
    (h : Piece G Y H) (hs : CutBound G k) : k*b ≤ loadAt G S H := by
  obtain ⟨a⟩ := r
  have sep : Disjoint (S.image some) (H.image some) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,e⟩ := mem_image.mp hw
    exact Finset.disjoint_left.mp d.left (h.sub hy) (Option.some.inj e ▸ hx)
  exact (a.paid (lift_quota d h hs) sep).trans (lift_load G S H)

end Budget

/-- A decomposition into ordered, chargeable classes cannot occur on
    any ordinary deficient component, without a bound on the run count. -/
theorem Thin.no_budget (t : Thin G k S Y I T) (d : Sides G R S Y I)
    (hs : CutBound G k) : ¬Budget.Admits G S T (I ∩ T).card := by
  intro r
  have := r.lower d t.part hs
  rw [Nat.mul_comm] at this
  exact t.deficit.not_ge this

theorem Tall.budget_peak (t : Tall G k S Y I T) (d : Sides G R S Y I)
    (hs : CutBound G k) (r : Budget.Admits G S T (I ∩ T).card) :
    2 * peakLoad G k S T < k*(I ∩ T).card := by
  have := Nat.mul_le_mul_left (2*(k-1)) (r.lower d t.part hs)
  have h := t.deficit
  cases k with
  | zero => simp at h
  | succ k =>
    rw [Nat.add_sub_cancel] at this h
    rw [show 2*(k+1)-1 = 2*k+1 by omega, Nat.mul_assoc (2*k+1), Nat.add_mul (2*k) 1,
      one_mul] at h
    omega

theorem Tall.budget_seven (t : Tall G k S Y I T) (d : Sides G R S Y I)
    (hs : CutBound G k) (r : Budget.Admits G S T (I ∩ T).card) :
    7 ≤ (I ∩ T).card := by
  have hh := t.budget_peak d hs r
  have hle : k*3 ≤ peakLoad G k S T := peak_lower t.boundary
    (fun x hx hit => t.high x (mem_piecesAt.mpr ⟨hx,hit⟩))
  by_contra! hn
  have := Nat.mul_le_mul_left k (show (I ∩ T).card ≤ 6 by omega)
  omega

def BudgetCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    2*k + 7 ≤ Fintype.card V → 7*k+14 ≤ 3*Fintype.card V →
    G.Connected → CutBound G k → TreeBound G k →
    ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2*k + 4 ≤ n+1 → ∀ R S Y I H, Configuration G p n k u R S Y I H →
    ∀ A B, Shadow G k A B → Frontier G k p n R S Y I →
    ∀ T, Tall G k S Y I T →
    (¬Budget.Admits G S H (I ∩ H).card) →
    (Budget.Admits G S T (I ∩ T).card →
      7 ≤ (I ∩ T).card ∧ 2 * peakLoad G k S T < k * (I ∩ T).card) → False

theorem to_budget (h : Frozen) : BudgetCase := by
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f T t _ _
  exact to_tall h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f T t

theorem of_budget (h : BudgetCase) : Frozen := by
  apply of_tall
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f T t
  exact h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f T t
    (c.thin.no_budget c.toSides hs)
    (fun r => ⟨t.budget_seven c.toSides hs r,t.budget_peak c.toSides hs r⟩)

theorem budget_iff : Frozen ↔ BudgetCase := ⟨to_budget,of_budget⟩

end Wow199

end
