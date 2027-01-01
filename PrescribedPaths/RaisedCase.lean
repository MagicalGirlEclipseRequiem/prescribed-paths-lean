import PrescribedPaths.RaiseGate

open SimpleGraph Finset Wow190
namespace Wow199

def RaisedCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    2*k + 7 ≤ Fintype.card V → 7*k+14 ≤ 3*Fintype.card V →
    G.Connected → CutBound G k → TreeBound G k →
    ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2*k + 4 ≤ n+1 → ∀ R S Y I H, Configuration G p n k u R S Y I H →
    ∀ A B, Shadow G k A B → Frontier G k p n R S Y I →
    Surplus G I H → ∀ T, Firm G k S Y I T →
    (∀ x ∈ T, On p n x →
       Exposed (K3.plus G) (rise p) (n+1) (insert none (S.image some)) (T.image some) (some x) ∨
       ∃ J ⊆ T \ {x}, Stable G J ∧ (I ∩ T).card + 2 ≤ J.card) → False

theorem to_raised (h : Frozen) : RaisedCase := by
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t _
  exact to_joint h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T
    t.toJoint

theorem of_raised (h : RaisedCase) : Frozen := by
  apply of_joint
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a _ _
  obtain ⟨T,t⟩ := c.firm d.path (by omega) hk hs ht
  exact h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t
    (fun _ => t.expose_or_two c d.path (by omega) hk hs ht)

theorem raised_iff : Frozen ↔ RaisedCase := ⟨to_raised,of_raised⟩

end Wow199
