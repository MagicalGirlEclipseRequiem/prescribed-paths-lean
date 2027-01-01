import PrescribedPaths.K3.ShortfallCore
import PrescribedPaths.K3.ShortfallSat
import PrescribedPaths.K3.ShortfallZero

/-
Adapted to version 4.36.0 from David Torcivia, conjecture-199, kappa3/lean,
commit 2f9153b34af4b06eaef4bc30156bd727307fbdb2.
Source module K3.Shortfall. Imports, proofs and module boundaries
have been adjusted for this version of Mathlib.

MIT License

Copyright (c) 2026 David Torcivia

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
/- k3hand/sec2_structure.tex: the shortfall theorem, assembled from the two cases. -/
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- thm:s-shortfall, sec2_structure.tex:133–137.
theorem component_weight_shortfall (s : Setup G) :
    ∃ H ∈ s.Hs, weight G H < s.b H := by
  by_contra hn
  have hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H := by
    intro H hH
    by_contra hlt
    exact hn ⟨H, hH, by omega⟩
  by_cases ha : s.saturated = ∅
  · exact shortfall_zero_case s hb ha
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr ha
    exact shortfall_saturated_case s hb u hu
end K3
