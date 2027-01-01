import PrescribedPaths.Residual
import PrescribedPaths.K3.Imported

open SimpleGraph Finset

namespace Wow199

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- A positive lower bound on all separators excludes graphs of order zero and one. -/
theorem CutBound.nontrivial (hs : CutBound G k) (hk : 0 < k) : Nontrivial V := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  by_contra hn
  have h := hs ∅ (.inr (by rw [card_empty]; omega))
  rw [card_empty] at h
  omega

/-- An empty separator witnesses disconnection. -/
theorem CutBound.connected (hs : CutBound G k) (hk : 0 < k) : G.Connected := by
  by_contra h
  have h0 : IsSeparator G ∅ := by
    left
    rw [Finset.coe_empty, Set.compl_empty]
    exact mt G.induceUnivIso.connected_iff.mp h
  exact hk.not_ge (hs ∅ h0)

/-- Every admissible cut order bounds the infimum in the pinned definition. -/
theorem CutBound.le_connectivity (hs : CutBound G k) (hk : 0 < k) :
    k ≤ vertexConnectivity G := by
  classical
  have : Nontrivial V := hs.nontrivial hk
  rw [vertexConnectivity, ite_eq_right (not_le.mpr (Fintype.one_lt_card (α := V)))]
  apply le_csInf
  · obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact ⟨_, univ.erase v, rfl, .inr (by simp)⟩
  · rintro m ⟨C, rfl, hC⟩
    exact hs C hC

/-- A separator of order k makes a positive lower bound exact. -/
theorem CutBound.connectivity_eq (hs : CutBound G k) (hk : 0 < k)
    (hex : ∃ C : Finset V, IsSeparator G C ∧ C.card = k) :
    vertexConnectivity G = k := by
  have : Nontrivial V := hs.nontrivial hk
  obtain ⟨C, hC, he⟩ := hex
  refine le_antisymm ?_ (hs.le_connectivity hk)
  rw [vertexConnectivity, ite_eq_right (not_le.mpr (Fintype.one_lt_card (α := V)))]
  exact csInf_le' ⟨C, he, hC⟩

omit [Fintype V] in
/-- The supremum in the pinned definition obeys the bound on each induced tree. -/
theorem TreeBound.largest (ht : TreeBound G k) : largestInducedTreeSize G ≤ k + 2 := by
  apply csSup_le'
  rintro m ⟨S, rfl, hS⟩
  exact ht S hS

/-- A spanning family of one path and disjoint cycles, for all k at least three. -/
theorem path_cycles_cover (hk : 3 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) :
    Nonempty (K3.Cover G) := by
  classical
  have hpos : 0 < k := by omega
  have hc := hs.le_connectivity hpos
  exact K3.Imported.path_cycles_cover G (hs.connected hpos) (hk.trans hc)
    (ht.largest.trans (Nat.add_le_add_right hc 2))

end Wow199
