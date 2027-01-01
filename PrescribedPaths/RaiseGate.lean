import PrescribedPaths.RaiseStage

/- An admissible path contains every old vertex of the circuit and
   can use additional vertices only inside the distinguished region.
   No condition on how the outside segments are traversed is imposed. -/

open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V}
    {n m : ℕ} {S T U : Finset V} {x y : V}

def Through (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (T : Finset V) (x y : V) : Prop :=
  ∃ q m, Line G q m ∧ (∀ z, On p n z → On q m z) ∧
    (∀ z, On q m z → On p n z ∨ z ∈ T) ∧ q 0 = x ∧ q m = y

theorem Through.symm (h : Through G p n T x y) : Through G p n T y x := by
  obtain ⟨q,m,hq,hc,ha,rfl,rfl⟩ := h
  exact ⟨rev q m,m,(Reach.flip .base).line hq,
    fun z hz => rev_on.mpr (hc z hz),fun z hz => ha z (rev_on.mp hz),
    by simp [rev],by simp [rev]⟩

theorem Through.ne (h : Through G p n T x y) (c : Circuit G p n) : x ≠ y := by
  obtain ⟨q,m,hq,hc,_,rfl,rfl⟩ := h
  intro he
  have hm := hq.inj (Nat.zero_le _) le_rfl he
  obtain ⟨a,ha,h₁⟩ := hc (p 0) ⟨0,Nat.zero_le _,rfl⟩
  obtain ⟨b,hb,h₂⟩ := hc (p n) ⟨n,le_rfl,rfl⟩
  exact c.close.ne (h₂.symm.trans ((congrArg q (by omega : b = a)).trans h₁))

def Exposed (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (S T : Finset V) (x : V) : Prop :=
  ∃ y ∈ S, Through G p n T x y

namespace Gate
variable [DecidableEq V]

theorem promote (g : Gate G p n S T)
    (avoid : ∀ x ∈ U, ¬Exposed G p n S T x)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬Through G p n T x y) :
    Gate G p n (S ∪ U) (T \ U) := by
  refine ⟨g.toCircuit,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hv h
    obtain ⟨hT,hU⟩ := mem_sdiff.mp hv
    exact Finset.disjoint_left.mp g.split hT ((mem_union.mp h).resolve_right hU)
  · intro v hv z hz e
    rcases g.border v (mem_sdiff.mp hv).1 z hz e with h | h
    · by_cases hu : z ∈ U
      · exact .inr (mem_union_right _ hu)
      exact .inl (mem_sdiff.mpr ⟨h,hu⟩)
    exact .inr (mem_union_left _ h)
  intro q m hq hc ha hs he
  have allowed : ∀ z, On q m z → On p n z ∨ z ∈ T :=
    fun z hz => (ha z hz).imp_right (fun h => (mem_sdiff.mp h).1)
  have h : Through G p n T (q 0) (q m) := ⟨q,m,hq,hc,allowed,rfl,rfl⟩
  rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp he with he | he
  · exact g.blocked q m hq hc allowed hs he
  · exact avoid _ he ⟨_,hs,h.symm⟩
  · exact avoid _ hs ⟨_,he,h⟩
  exact pair _ hs _ he (h.ne g.toCircuit) h

theorem promote_one (g : Gate G p n S T) (avoid : ¬Exposed G p n S T x) :
    Gate G p n (S ∪ {x}) (T \ {x}) := by
  apply g.promote
  · intro v hv
    rwa [mem_singleton.mp hv]
  intro v hv w hw ne
  exact (ne ((mem_singleton.mp hv).trans (mem_singleton.mp hw).symm)).elim

end Gate

variable [DecidableEq V] [Fintype V] {w u : V} {k : ℕ} {H R Y I : Finset V}

/-- Failure of a single exposure forces at least two extra independent
    vertices, both gains measured against the original run count. -/
theorem Firm.expose_or_two_in {F : SimpleGraph (Option V)}
    (frame : Frame (K3.plus G) F ((T \ {x}).image some))
    (cycle : Circuit F (rise p) (n+1))
    (t : Firm G k S Y I T) (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (hx : x ∈ T) (on : On p n x) :
    Exposed F (rise p) (n+1) (insert none (S.image some)) (T.image some) (some x) ∨
      ∃ J ⊆ T \ {x}, Stable G J ∧ (I ∩ T).card + 2 ≤ J.card := by
  by_cases ex : Exposed F (rise p) (n+1)
      (insert none (S.image some)) (T.image some) (some x)
  · exact .inl ex
  right
  have hu : ({x} : Finset V) ⊆ T := singleton_subset_iff.mpr hx
  have hon : ∀ v ∈ ({x} : Finset V), On p n v := fun v hv => (mem_singleton.mp hv).symm ▸ on
  have gate := ((d.gate hp hn t.part).shrink frame.sub cycle).promote_one ex
  have gate' : Gate F (rise p) (n+1)
      (insert none ((S ∪ {x}).image some)) ((T \ {x}).image some) := by
    rw [image_union,image_sdiff _ _ (Option.some_injective V),image_singleton,← insert_union]
    exact gate
  obtain ⟨A,_,hA,he⟩ := inside_capacity (G := G) hu (mem_singleton_self _)
  have hle := ht A hA.tree
  have cost : (∑ v ∈ ({x} : Finset V), capacity G v (T \ {x})) ≤ k*({x} : Finset V).card+1 := by
    rw [sum_singleton,card_singleton,Nat.mul_one]
    omega
  obtain ⟨J,hJ,hj,hc⟩ := t.remaining_in frame d hp hn hk hs hu hon gate' cost
  rw [card_singleton] at hc
  exact ⟨J,hJ,hj,hc⟩

theorem Firm.expose_or_two (t : Firm G k S Y I T) (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (hx : x ∈ T) (on : On p n x) :
    Exposed (K3.plus G) (rise p) (n+1) (insert none (S.image some)) (T.image some) (some x) ∨
      ∃ J ⊆ T \ {x}, Stable G J ∧ (I ∩ T).card + 2 ≤ J.card :=
  t.expose_or_two_in (Frame.refl ..) (rise_circuit hp.toLine) d hp hn hk hs ht hx on

end Wow199
