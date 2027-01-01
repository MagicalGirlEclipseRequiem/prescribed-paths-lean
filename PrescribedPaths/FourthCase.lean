import PrescribedPaths.AlphaLabels
import PrescribedPaths.AlphaMove
import PrescribedPaths.AlphaCross

/- AlphaResult -/
section
/- Independence three above the connectivity lower bound. If there
   are only k contacts, the space beyond them must itself contain
   at least k+3 independent vertices, in addition to any independent
   set chosen in the missed component. -/

open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k n : ℕ} {w u : V} {p : ℕ → V} {R S Y I H : Finset V}

theorem Configuration.gain_at_minimum (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (size : S.card = k) :
    ∃ A ⊆ Y, Stable G A ∧ k+3 ≤ A.card := by
  by_contra! fail
  have h3 := sealed_three hc (by omega) hs ht (Sealed.ofLong hp) (d.missed u d.outside)
  have b : Alpha.Board G w p n k R S Y :=
    ⟨hp,by rw [← d.indices]; exact d.toSides,d.missed,d.onPath,size,hk,
      fun _ h hi => Nat.le_of_lt_succ (fail _ h hi)⟩
  obtain ⟨q,dq,hq⟩ := b.find_cross hc hs ht h3
  obtain ⟨p,Q,W,c,s,y,r,j,b,a⟩ := dq.to_pin hq
  exact a.impossible b hs ht

theorem Configuration.large_inner (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) :
    ∃ A ⊆ Y, Stable G A ∧ k+3 ≤ A.card ∧ S.card+2 ≤ A.card := by
  rcases eq_or_lt_of_le d.wide with e | h
  · obtain ⟨A,hA,hi,hc⟩ := d.gain_at_minimum hp hc hk hs ht e.symm
    exact ⟨A,hA,hi,hc,by omega⟩
  have h3 := sealed_three hc (by omega) hs ht (Sealed.ofLong hp) (d.missed u d.outside)
  obtain ⟨A,hA,hi,hc⟩ := d.extra_independent hp h3
  refine ⟨A,?_,hi,by omega,hc⟩
  intro v hv
  obtain ⟨on,out⟩ := mem_sdiff.mp (hA hv)
  exact (d.cover v).resolve_right (fun h => d.missed _ (h.resolve_left out) (block_on le_rfl on))

theorem Configuration.add_outside (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) {J : Finset V} (hj : J ⊆ R) (hi : Stable G J) :
    ∃ A, J ⊆ A ∧ Stable G A ∧ k+3+J.card ≤ A.card ∧ S.card+2+J.card ≤ A.card := by
  obtain ⟨B,hB,hb,hk',hs'⟩ := d.large_inner hp hc hk hs ht
  have dis := d.split.1.mono hB hj
  refine ⟨B ∪ J,subset_union_right,?_,?_,?_⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g
    · exact hb _ h _ g e
    · exact d.split.2 _ (hB h) _ (hj g) e
    · exact d.split.2 _ (hB g) _ (hj h) e.symm
    exact hi _ h _ g e
  · rw [card_union_of_disjoint dis]
    omega
  rw [card_union_of_disjoint dis]
  omega

theorem Configuration.four_above (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) : ∃ A, Stable G A ∧ k+4 ≤ A.card := by
  have hi : Stable G {u} := fun _ h _ h' e =>
    e.ne ((mem_singleton.mp h).trans (mem_singleton.mp h').symm)
  obtain ⟨A,_,ha,h,_⟩ := d.add_outside hp hc hk hs ht (singleton_subset_iff.mpr d.outside) hi
  rw [card_singleton] at h
  exact ⟨A,ha,h⟩

/-- The graph is traceable when its independence number exceeds
    the connectivity lower bound by at most three. -/
theorem trace_of_stability_three (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ A : Finset V, Stable G A → A.card ≤ k+3) : Trace G := by
  by_contra no
  have four : 4 ≤ k := by
    by_contra! small
    exact no (small_connectivity hc hk hs ht (by omega))
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,u,b⟩ := barrier_at hc hk hs ht no w
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece b.path b.outside hk hs ht
  obtain ⟨A,hA,h⟩ := d.four_above b.path hc four hs ht
  have := ha A hA
  omega

theorem Configuration.omitted_at_four (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ A, Stable G A → A.card ≤ k+4) :
    K3.Clique G R ∧ S.card ≤ k+1 ∧ ∀ A ⊆ Y, Stable G A → A.card ≤ k+3 := by
  have bound : ∀ J ⊆ R, Stable G J → J.card ≤ 1 ∧ S.card + J.card ≤ k+2 := by
    intro J hj hi
    obtain ⟨A,_,hA,h,h'⟩ := d.add_outside hp hc hk hs ht hj hi
    have := ha A hA
    omega
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy ne
    by_contra h
    have sub : ({x,y} : Finset V) ⊆ R := insert_subset hx (singleton_subset_iff.mpr hy)
    have hi : Stable G {x,y} := by
      intro a ha b hb e
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact e.ne rfl
      · exact h e
      · exact h e.symm
      exact e.ne rfl
    have := (bound _ sub hi).1
    rw [card_pair ne] at this
    omega
  · have hi : Stable G {u} := fun _ h _ h' e =>
      e.ne ((mem_singleton.mp h).trans (mem_singleton.mp h').symm)
    have := (bound _ (singleton_subset_iff.mpr d.outside) hi).2
    rw [card_singleton] at this
    omega
  intro A hA hi
  have out : u ∉ A := fun h => Finset.disjoint_left.mp d.split.1 (hA h) d.outside
  have h := ha (insert u A) (by
    intro x hx y hy e
    rcases mem_insert.mp hx with ex | hx' <;> rcases mem_insert.mp hy with ey | hy'
    · exact e.ne (ex.trans ey.symm)
    · exact d.split.2 _ (hA hy') _ d.outside (ex ▸ e.symm)
    · exact d.split.2 _ (hA hx') _ d.outside (ey ▸ e)
    exact hi _ hx' _ hy' e)
  rw [card_insert_of_notMem out] at h
  omega

end Wow199

end

/- FourthCase -/
section
open SimpleGraph Finset Wow190
namespace Wow199

def FourthCase : Prop :=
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
       ∃ J ⊆ T \ {x}, Stable G J ∧ (I ∩ T).card + 2 ≤ J.card) →
    (ExtraTwo G I T ∨ ∀ x ∈ T, (I ∩ T).card ≤ (missedBy G x T).card + 1) →
    (∃ J ⊆ Y, Stable G J ∧ k+3 ≤ J.card ∧ S.card+2 ≤ J.card) →
    (∃ J, Stable G J ∧ k+4 ≤ J.card) → False

theorem to_fourth (h : Frozen) : FourthCase := by
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t x _ _ _
  exact to_raised h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t x

theorem of_fourth (h : FourthCase) : Frozen := by
  apply of_raised
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t x
  exact h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t x
    (t.alternative c d.path (by omega) hk hs ht) (c.large_inner d.path hc hk hs ht)
    (c.four_above d.path hc hk hs ht)

theorem fourth_iff : Frozen ↔ FourthCase := ⟨to_fourth,of_fourth⟩

end Wow199

end
