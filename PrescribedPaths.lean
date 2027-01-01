import PrescribedPaths.FanFreeze

/- Public interface for the partial results in the accompanying note. -/
open Finset SimpleGraph Wow199 Wow190

namespace PrescribedPaths

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
  {M : Finset V} {u : V}

theorem obstruction (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (no : ¬Passes G M) (one : Passes G (M.erase u)) :
    ∃ J ⊆ M, u ∈ J ∧ Stable G J ∧ k + 4 ≤ J.card :=
  Fan.terminal_four hk hs ht no one

theorem prescribed (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (small : ∀ H ⊆ M, Stable G H → H.card ≤ k + 3) :
    Passes G M :=
  Fan.passes_three hc hk hs ht small

/-- Vertices lying in a sufficiently large independent subset of M. -/
noncomputable def core (G : SimpleGraph V) (k : ℕ) (M : Finset V) : Finset V := by
  classical
  exact M.filter fun v => ∃ H ⊆ M, v ∈ H ∧ Stable G H ∧ k + 4 ≤ H.card

theorem core_iff (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) : Passes G M ↔ Passes G (core G k M) := by
  classical
  constructor
  · intro h
    exact h.mono (by unfold core; exact filter_subset ..)
  intro h
  by_cases four : 4 ≤ k
  · apply Fan.extend_three four hs ht h
    intro H sub st lo v hv
    exact mem_filter.mpr ⟨sub hv, H, sub, hv, st, lo⟩
  have tr := small_connectivity hc hk hs ht (by omega)
  obtain ⟨x⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G x
  exact ⟨p,n,hp.toLine,fun v _ => long_spans tr hp v⟩

theorem large_sets (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k)
    (cover : ∀ H : Finset V, Stable G H → k + 4 ≤ H.card → H ⊆ M) :
    Trace G ↔ Passes G M :=
  Fan.trace_iff_large_four hc hk hs ht cover

theorem spanning [DecidableRel G.Adj] (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ H : Finset V, Stable G H → H.card ≤ k + 4) :
    Trace G :=
  Wow199.trace_of_stability_four hc hk hs ht ha

end PrescribedPaths
