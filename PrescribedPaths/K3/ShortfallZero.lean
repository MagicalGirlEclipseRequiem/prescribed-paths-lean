import PrescribedPaths.K3.ShortfallZeroBase
import PrescribedPaths.K3.ShortfallZeroB

/-
Adapted to version 4.36.0 from David Torcivia, conjecture-199, kappa3/lean,
commit 2f9153b34af4b06eaef4bc30156bd727307fbdb2.
Source module K3.ShortfallZero. Imports, proofs and module boundaries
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
/- Assembly of the zero-saturated case from the base and clique-anchor proofs. -/
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- sec2_structure.tex, proof of thm:s-shortfall, the case a = 0.
theorem shortfall_zero_case (s : Setup G)
    (hb : ∀ H ∈ s.Hs, s.b H ≤ weight G H) (ha : s.saturated = ∅) : False := by
  have hi := zero_accounting s hb ha
  have hd := zero_delta_nonneg s
  have h₀ : zeroAbsent s .S₀ := by
    intro t ht
    have hc := zero_S₀_comparison s hb ha t ht
      (fun H hH hnc v hv => zero_S₀_meets s hb t v ht hv H hH hnc)
    exact zero_S₀_equality_hits s hb ha t ht (by omega) (by omega) (by omega)
  have h₁ : zeroAbsent s .S₁ := by
    intro t ht
    by_cases hall : ∀ v ∈ s.positiveIntervals, zeroRow s v .S₁
    · obtain ⟨h, hh, hc⟩ := zero_all_S₁_flanking s hb ha hall
      have he := ShortfallCases.single_S₁_correction h hh
      omega
    · push Not at hall
      obtain ⟨v, hv, hv₁⟩ := hall
      have hc := zero_mixed_S₁_comparison s hb ha h₀ t v ht hv hv₁
      omega
  have hnc : zeroAbsent s .deltaNC := by
    intro t ht
    have hc := ZeroB.zero_deltaNC_comparison s hb ha h₀ h₁ t ht
    omega
  have hα : zeroAbsent s .alpha := by
    intro t ht
    have hc := ZeroB.zero_alpha_comparison s hb ha h₀ h₁ t ht
    omega
  have hcl : zeroAbsent s .deltaCL := by
    intro t ht
    have hc := ZeroB.zero_deltaCL_comparison s hb ha h₀ h₁ hnc hα t ht
    exact ZeroB.zero_deltaCL_small s hb ha h₀ h₁ hnc hα t ht (by omega)
  have hall : ∀ t ∈ s.positiveIntervals, zeroRow s t .beta := by
    intro t ht
    obtain ⟨r, hr⟩ := zero_row_exhaustive s hb t ht
    cases r
    · exact (h₀ t hr).elim
    · exact (h₁ t hr).elim
    · exact (hα t hr).elim
    · exact (hnc t hr).elim
    · exact (hcl t hr).elim
    · exact hr
  have hc := ZeroB.zero_beta_comparison s hb ha hall
  exact ZeroB.zero_beta_small s hb ha hall (by omega)

end K3
