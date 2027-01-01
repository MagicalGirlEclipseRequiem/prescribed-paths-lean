import PrescribedPaths.PetalRoom
import PrescribedPaths.FreeLink
import PrescribedPaths.PetalPlan

/- PetalProduce -/
section
open SimpleGraph Finset
namespace Wow199.ChooseTwo

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
    {H M S : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
    {r : ManyRuns G p n S H b} {X : Finset (Fin b)} {col : V → Option C}
    {c : Option C}

/-- Finish the routes of one color while keeping the retained runs
    disjoint. The last inequality is charged to the original core. -/
theorem produce_at (h : ChooseTwo r M col X) (dz : Petals G H M col) (c : Option C) :
    ∃ W U, sliceOf col (r.used \ r.taken M X col) c ⊆ W ∧
      W ⊆ sliceOf col (H \ r.taken M X col) c ∧
      Bundle G M col W (sliceOf col (r.terminals X col) c) U ∧
      CostAt r M X col c U.card := by
  let A := sliceOf col (M \ r.taken M X col) c
  let B := sliceOf col ((H \ M) \ r.taken M X col) c
  let E := sliceOf col ((r.used \ M) \ r.taken M X col) c
  have hA : A ⊆ M := (sliceOf_sub ..).trans sdiff_subset
  have hB : B ⊆ H \ M := (sliceOf_sub ..).trans sdiff_subset
  have hcol : ∀ x ∈ A ∪ B, col x = c := by
    intro x hx
    rcases mem_union.mp hx with ha | hb
    · exact (mem_sliceOf.mp ha).2
    exact (mem_sliceOf.mp hb).2
  have hc : K3.Clique G B := fun x hx y hy he => dz.root_adj (hB hx)
    (mem_sdiff.mp (hB hy)).1 ((mem_sliceOf.mp hx).2.trans (mem_sliceOf.mp hy).2.symm) he
  have ha : K3.CompleteTo G A B := by
    intro x hx y hy
    have ne : y ≠ x := fun e => (mem_sdiff.mp (hB hy)).2 (e.symm ▸ hA hx)
    exact (dz.root_adj (hB hy) (dz.inside (hA hx))
      ((mem_sliceOf.mp hy).2.trans (mem_sliceOf.mp hx).2.symm) ne).symm
  obtain ⟨W,U,hsub,hw,hp,hl,hu,hbonus⟩ := Room.bundle (h.room dz c) hA
    (fun x hx y hy => (hcol x hx).trans (hcol y hy).symm) hc ha
  refine ⟨W,U,?_,?_,hp,hl,hu.trans (card_le_card (sliceOf_mono sdiff_subset)),
    fun he hn => hbonus (.inl ⟨he,hn⟩),fun hg => hbonus (.inr hg)⟩
  · intro v hv
    obtain ⟨hv,he⟩ := mem_sliceOf.mp hv
    obtain ⟨hu',ht⟩ := mem_sdiff.mp hv
    apply hsub
    by_cases hm : v ∈ M
    · exact mem_union_left _ (mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨hm,ht⟩,he⟩)
    exact mem_union_right _ (mem_sliceOf.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu',hm⟩,ht⟩,he⟩)
  intro v hv
  refine mem_sliceOf.mpr ⟨?_,hcol v (hw hv)⟩
  rcases mem_union.mp (hw hv) with hv' | hv'
  · exact sdiff_subset_sdiff dz.inside (Subset.refl _) (mem_sliceOf.mp hv').1
  exact sdiff_subset_sdiff sdiff_subset (Subset.refl _) (mem_sliceOf.mp hv').1

theorem produce [Fintype C] (h : ChooseTwo r M col X) (dz : Petals G H M col) :
    ∃ T U, Release r M col X (r.shut X col) (r.fill M col) T U ∧ Costs r M X col U := by
  obtain ⟨T,U,hsub,ht,hp,hcost⟩ :=
    Bundle.assemble (CostAt r M X col) (h.produce_at dz)
  refine ⟨T,U,⟨h.size,?_,?_,h.closed dz,h.inside dz,h.sep dz,ht.trans sdiff_subset,
    ?_,?_,hp⟩,hcost⟩
  · exact Finset.disjoint_left.mpr fun _ hi => (ManyRuns.mem_shut.mp hi).1
  · exact fun _ hi hx e => hi (ManyRuns.mem_shut.mpr ⟨hx,congrArg col e⟩)
  · exact Finset.disjoint_right.mpr fun _ hv => (mem_sdiff.mp (ht hv)).2
  intro v hv
  by_cases hm : v ∈ r.taken M X col
  · exact mem_union_left _ hm
  exact mem_union_right _ (hsub (mem_sdiff.mpr ⟨hv,hm⟩))

theorem no_choice [Fintype C] (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hb : 4 ≤ b) : False := by
  obtain ⟨T,U,hrel,hcost⟩ := h.produce dz
  exact hrel.impossible dz.cross dz.small (h.fair dz hb hrel.pieces.support.1 hcost)

end Wow199.ChooseTwo

end

/- TallStage -/
section
open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u x : V} {n k : ℕ} {R S Y I H T F : Finset V}

/-- No contact of a strictly deficient component has value two.
    This uses both orientations of the original circuit. -/
theorem Configuration.no_two (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (t : Narrow G k S Y I T) (hx : x ∈ S) (hit : Hits G x T)
    (hv : capacity G x T = 2) : False := by
  classical
  have c := t.collar_of_two d.toSides hx hit hv
  have hb := d.four_or_more hp hn hs t
  obtain ⟨col,dz,hfew⟩ := t.petal_lift d.toSides hk hs hb c
  have : NeZero (I ∩ T).card := ⟨by omega⟩
  have g := d.gate hp hn t.part
  obtain ⟨r⟩ := g.many_runs hb (d.openers_card T)
  exact hfew.not_ge (r.singleton_petals dz hb (fun _ h => h.no_choice dz hb)
    (fun _ _ h => h.no_choice dz hb))

structure Tall (G : SimpleGraph V) (k : ℕ) (S Y I T : Finset V) : Prop
    extends Narrow G k S Y I T where
  four : 4 ≤ (I ∩ T).card
  high : ∀ x ∈ piecesAt G T S, 3 ≤ capacity G x T

theorem Configuration.tall (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (t : Narrow G k S Y I T) : Tall G k S Y I T := by
  refine ⟨t,d.four_or_more hp hn hs t,?_⟩
  intro x hx
  have := t.hit_ge_two d.toSides hx
  obtain ⟨h1,h2⟩ := mem_piecesAt.mp hx
  have hne : capacity G x T ≠ 2 := d.no_two hp hn hk hs t h1 h2
  omega

omit [Fintype V] in
/-- In the first remaining case every choice of k contacts contains
    at least three attaining the minimum value of three. -/
theorem Tall.three_among (t : Tall G k S Y I T) (hb : (I ∩ T).card = 4)
    (hF : F ⊆ piecesAt G T S) (hf : F.card = k) :
    3 ≤ (F.filter (fun z => capacity G z T = 3)).card := by
  have hFS : F ⊆ S := fun _ h => (mem_piecesAt.mp (hF h)).1
  have hpeak : (∑ z ∈ F, capacity G z T) ≤ peakLoad G k S T :=
    top_ge (fun z => capacity G z T) hFS hf
  have hsum : (∑ _z ∈ F, 4 : ℕ) ≤
      ∑ z ∈ F, (capacity G z T + if capacity G z T = 3 then 1 else 0) := by
    apply sum_le_sum
    intro z hz
    have := t.high z (hF hz)
    split <;> omega
  rw [sum_const,Nat.nsmul_eq_mul,hf,sum_add_distrib,← sum_filter,sum_const,
      Nat.nsmul_eq_mul,Nat.mul_one] at hsum
  have h := t.peak
  rw [hb] at h
  omega

omit [Fintype V] in
theorem Tall.four_heavy_limit (t : Tall G k S Y I T) (hk : 4 ≤ k)
    (hb : (I ∩ T).card = 4) (hF : F ⊆ piecesAt G T S)
    (hh : ∀ z ∈ F, capacity G z T ≠ 3) : F.card + 3 ≤ k := by
  by_contra hn
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (show k - 2 ≤ F.card by omega)
  obtain ⟨B,hAB,hB,hb'⟩ := exists_subsuperset_card_eq (hA.trans hF)
    (show A.card ≤ k by omega) t.boundary
  have ht := t.three_among hb hB hb'
  have hd : Disjoint A (B.filter (fun z => capacity G z T = 3)) :=
    Finset.disjoint_left.mpr (fun z hz h => hh z (hA hz) (mem_filter.mp h).2)
  have bound := card_le_card (union_subset hAB (filter_subset (fun z => capacity G z T = 3) B))
  rw [card_union_of_disjoint hd] at bound
  omega

def TallCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    2*k + 7 ≤ Fintype.card V → 7*k+14 ≤ 3*Fintype.card V →
    G.Connected → CutBound G k → TreeBound G k →
    ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2*k + 4 ≤ n+1 → ∀ R S Y I H, Configuration G p n k u R S Y I H →
    ∀ A B, Shadow G k A B → Frontier G k p n R S Y I →
    ∀ T, Tall G k S Y I T → False

theorem to_tall (h : Frozen) : TallCase := by
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f T t
  exact to_four h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f T
    t.toNarrow t.four

theorem of_tall (h : TallCase) : Frozen := by
  apply of_four
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f T t _
  exact h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f T
    (c.tall d.path (by omega) hk hs t)

theorem tall_iff : Frozen ↔ TallCase := ⟨to_tall,of_tall⟩

end Wow199

end
