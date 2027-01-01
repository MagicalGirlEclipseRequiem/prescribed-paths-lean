import PrescribedPaths.K3.CoverBridge
import PrescribedPaths.K3.Main

open SimpleGraph

namespace Wow199

/-- The strengthened argument needs no witness attaining the cut bound. -/
theorem trace_at_three {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hs : CutBound G 3) (ht : TreeBound G 3) : Trace G :=
  K3.traceability_ge_three (hs.connected (by omega))
    (hs.le_connectivity (by omega)) ht.largest

/-- The separator and tree bounds of the project imply traceability
when the minimum cut order is exactly three. -/
theorem trace_at_three_exact {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hs : CutBound G 3) (hex : ∃ C : Finset V, IsSeparator G C ∧ C.card = 3)
    (ht : TreeBound G 3) : Trace G := by
  classical
  have hk : 0 < (3 : ℕ) := by omega
  have : Nontrivial V := hs.nontrivial hk
  exact WrittenOnTheWallII.GraphConjecture199.conjecture199_connectivity_three
    G (hs.connected hk) (hs.connectivity_eq hk hex) ht.largest

end Wow199
