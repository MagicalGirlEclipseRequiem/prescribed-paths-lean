import PrescribedPaths.RaiseScore
import PrescribedPaths.BankSound

/- A certificate on the smaller region still works in the original
   component. On the original rows the two measured gaps are unchanged.
   The subtraction in the second estimate can only help. -/

open SimpleGraph Finset
namespace Wow199
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H S U A : Finset V}
  {k b q a c : ℕ} {x y : V}

theorem capacity_mono (h : A ⊆ H) : capacity G x A ≤ capacity G x H := by
  obtain ⟨T,ht,hT,he⟩ := capacity_witness G x A
  rw [← he]
  exact capacity_ge (ht.trans h) hT

namespace Bank

theorem Extendible.mono (t : Extendible G A x y a) (h : A ⊆ H) (hle : c ≤ a) :
    Extendible G H x y c := by
  intro B hB hx hy hd hc
  obtain ⟨T,ht,hT,he⟩ := t B hB hx hy (hd.mono_left h)
    (fun v hv => hc v (h hv))
  exact ⟨T,ht.trans h,hT,hle.trans he⟩

theorem reduced_sound [Fintype V] (t : Ticket G k (S ∪ U) (H \ U) (b+q))
    (hs : Disjoint S H) (hu : U ⊆ H) :
    Sound G S H (reduced b q t) := by
  have dis : Disjoint (S ∪ U) (H \ U) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hH,hU⟩ := mem_sdiff.mp hz'
    exact Finset.disjoint_left.mp hs ((mem_union.mp hz).resolve_right hU) hH
  have sound := t.sound dis
  have out : ∀ z ∈ S, z ∉ U := fun _ hz hn => Finset.disjoint_left.mp hs hz (hu hn)
  have sub : S ⊆ S ∪ U := subset_union_left
  have cap (z) : capacity G z (H \ U) ≤ capacity G z H := capacity_mono sdiff_subset
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hE,hU⟩ := mem_sdiff.mp hz
    exact (mem_union.mp (t.sub hE)).resolve_right hU
  · intro z hz i
    by_cases h : z ∈ U
    · simp [reduced,h]
    have hn : z ∉ t.form.more := fun hm => hz (mem_sdiff.mpr ⟨hm,h⟩)
    simpa only [reduced,h,and_false,ite_false] using sound.zero z hn i
  · intro z hz
    simpa only [Sheet.wt,reduced,out z hz,and_false,ite_false] using!
      (sound.charge z (sub hz)).trans (cap z)
  · intro z hz w hw ne
    simpa only [Sheet.gap,reduced,out z hz,out w hw,and_false,ite_false] using!
      (sound.single z (sub hz) w (sub hw) ne).mono (sdiff_subset : H \ U ⊆ H) le_rfl
  intro z hz w hw ne
  simpa only [Sheet.gap,reduced,out z hz,out w hw,and_false,ite_false] using!
    (sound.pair z (sub hz) w (sub hw) ne).mono (sdiff_subset : H \ U ⊆ H)
      (Nat.sub_le_sub_left (cap w) _)

end Bank
end Wow199
