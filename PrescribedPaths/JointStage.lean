import PrescribedPaths.BankMatrix

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u x : V} {n k : ℕ} {R S Y I H T F : Finset V}

namespace Bank

theorem strict_piece (d : Sides G R S Y I) (hk : 0 < k) (hs : CutBound G k)
    (part : Piece G Y T)
    (hl : 2*(k-1)*loadAt G S T + 2*peakLoad G k S T < (2*k-1)*k*(I ∩ T).card) :
    Narrow G k S Y I T := by
  let b := (I ∩ T).card
  have peak := peak_le_load G k S T
  have mul := Nat.mul_le_mul_left (2*(k-1)) peak
  have e : 2*k*peakLoad G k S T = 2*(k-1)*peakLoad G k S T + 2*peakLoad G k S T := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel]; ring
  have le : 2*k*peakLoad G k S T < (2*k-1)*k*b := by
    rw [e]
    exact lt_of_le_of_lt (Nat.add_le_add mul le_rfl) hl
  rw [show 2*k*peakLoad G k S T = k*(2*peakLoad G k S T) by ring,
    show (2*k-1)*k*b = k*((2*k-1)*b) by ring] at le
  have hpeak := Nat.lt_of_mul_lt_mul_left le
  have hlt : peakLoad G k S T < k*b := by
    have ht' := Nat.mul_le_mul_right b (Nat.sub_le (2*k) 1)
    rw [Nat.mul_assoc] at ht'
    omega
  have hbound := part.boundary d.exterior d.split d.left d.right d.cover hs
  have h3 : 3 ≤ b := by
    by_contra! hb
    have hbasic := d.peak_basic hs part
    exact hlt.not_ge ((Nat.mul_le_mul_left k (by unfold b at *; omega)).trans hbasic)
  obtain ⟨s,hs',hit,hc⟩ := peak_small_row hbound hlt
  refine ⟨part,h3,hl,hpeak,hbound,⟨s,hs',hit,hc⟩,?_⟩
  intro A ha ht
  have ho : s ∉ T := fun hv => Finset.disjoint_left.mp d.left (part.sub hv) hs'
  have := half_capacity part.connected ho hit ha ht
  change _ ≤ 2*b
  omega

/-- Every component that fails the original weighted comparison
    would have to pay positive credit. Such a family is impossible. -/
theorem select (d : Sides G R S Y I) (hk : 3 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (hw : k ≤ S.card) :
    ∃ T, Narrow G k S Y I T ∧
      ¬∃ p : Sheet V, Sound G S T p ∧ Scored S k (I ∩ T).card p ∧ 0 < p.credit := by
  classical
  by_contra! fail
  have step : ∀ T : Finset V, ∃ p : Sheet V,
      T ∈ pieces G Y → Sound G S T p ∧ Scored S k (I ∩ T).card p ∧
      (Narrow G k S Y I T → 0 < p.credit) := by
    intro T
    by_cases hh : Narrow G k S Y I T
    · obtain ⟨p,h1,h2,h3⟩ := fail T hh
      exact ⟨p,fun _ => ⟨h1,h2,fun _ => h3⟩⟩
    refine ⟨ordinary G T,fun hT => ⟨ordinary_sound ..,ordinary_scored hw ?_,
      fun h => (hh h).elim⟩⟩
    exact le_of_not_gt fun bad => hh (strict_piece d (by omega) hs (mem_pieces.mp hT) bad)
  choose p good using step
  obtain ⟨T,hT⟩ := d.narrow hk hs ht hw
  have mem := mem_pieces.mpr hT.part
  have pos : 0 < ∑ U ∈ pieces G Y, (p U).credit :=
    ((good T mem).2.2 hT).trans_le (single_le_sum (f := fun U => (p U).credit)
      (fun _ _ => Nat.zero_le _) mem)
  exact no_family d hk hw ht (fun _ h => (good _ h).1)
    (fun _ h => (good _ h).2.1) pos

end Bank

def Rigid (G : SimpleGraph V) (k : ℕ) (S I T : Finset V) : Prop :=
  ¬∃ p : Bank.Sheet V, Bank.Sound G S T p ∧
    Bank.Scored S k (I ∩ T).card p ∧ 0 < p.credit

structure Joint (G : SimpleGraph V) (k : ℕ) (S Y I T : Finset V) : Prop
    extends Tall G k S Y I T where
  surplus : Surplus G I T
  rigid : Rigid G k S I T

/-- In a single component there are more independent vertices than
    entries, a strict weighted deficit, and no positive credit sheet. -/
theorem Configuration.joint (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) : ∃ T, Joint G k S Y I T := by
  obtain ⟨T,t,bad⟩ := Bank.select d.toSides (by omega) hs ht d.wide
  have z := d.tall hp hn hk hs t
  refine ⟨T,z,?_,bad⟩
  by_contra hn'
  obtain ⟨tick⟩ := Bank.ticket_of_tight d hp hn hs t.part (by have := z.four; omega) hn'
  have hd : Disjoint S T := d.left.symm.mono_right t.part.sub
  exact bad ⟨tick.form,tick.sound hd,tick.scored (by omega) d.wide,
    show 0 < (I ∩ T).card from by have := z.four; omega⟩

def JointCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    2*k + 7 ≤ Fintype.card V → 7*k+14 ≤ 3*Fintype.card V →
    G.Connected → CutBound G k → TreeBound G k →
    ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2*k + 4 ≤ n+1 → ∀ R S Y I H, Configuration G p n k u R S Y I H →
    ∀ A B, Shadow G k A B → Frontier G k p n R S Y I →
    Surplus G I H → ∀ T, Joint G k S Y I T → False

theorem to_joint (h : Frozen) : JointCase := by
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t
  exact to_surplus h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T
    t.toTall (.inl t.surplus)

theorem of_joint (h : JointCase) : Frozen := by
  apply of_surplus
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a _ _ _
  obtain ⟨T,t⟩ := c.joint d.path (by omega) hk hs ht
  exact h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t

theorem joint_iff : Frozen ↔ JointCase := ⟨to_joint,of_joint⟩

end Wow199
