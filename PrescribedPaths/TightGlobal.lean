import PrescribedPaths.RemoteFour

open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u x : V} {n k : ℕ} {R S Y I H T F : Finset V}

omit [Fintype V] in
/-- Independent sets chosen separately inside different components
    can be combined in place of the corresponding entry vertices. -/
theorem Piece.exchange (t : Piece G Y T) (hp : I ⊆ Y) (hi : Stable G I)
    {J : Finset V} (hj : J ⊆ T) (hs : Stable G J) :
    (I \ T) ∪ J ⊆ Y ∧ Stable G ((I \ T) ∪ J) ∧
      ((I \ T) ∪ J).card + (I ∩ T).card = I.card + J.card := by
  have sep : Apart G J (I \ T) := by
    refine ⟨Finset.disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp hw).2 (hj hv),?_⟩
    intro v hv w hw e
    exact (mem_sdiff.mp hw).2 (t.closed _ (hj hv) _ (hp (mem_sdiff.mp hw).1) e)
  refine ⟨union_subset (sdiff_subset.trans hp) (hj.trans t.sub),?_,?_⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hi _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1 e
    · exact sep.2 _ hy _ hx e.symm
    · exact sep.2 _ hx _ hy e
    exact hs _ hx _ hy e
  rw [card_union_of_disjoint sep.1.symm]
  have he : (I \ T).card + (I ∩ T).card = I.card := by
    rw [← card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2))]
    congr 1
    ext v
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  omega

omit [Fintype V] in
/-- Any two components with independent-set surplus force at least
    k+4 independent vertices globally. -/
theorem Sides.two_extra (d : Sides G R S Y I)
    (th : Piece G Y T) (hh : Piece G Y H) (ne : T ≠ H)
    (t : Surplus G I T) (h : Surplus G I H) :
    ∃ J, Stable G J ∧ S.card+4 ≤ J.card := by
  obtain ⟨A,hA,hAi,gt⟩ := t
  obtain ⟨B,hB,hBi,gh⟩ := h
  obtain ⟨sub,hx,card⟩ := th.exchange d.inner d.stable hA hAi
  have eq : (((I \ T) ∪ A) ∩ H) = I ∩ H := by
    ext v
    have en : v ∈ H → v ∉ T := fun hv => Finset.disjoint_right.mp (th.apart hh ne).1 hv
    have em : v ∈ H → v ∉ A := fun h ha => en h (hA ha)
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  obtain ⟨sub',hy,card'⟩ := hh.exchange sub hx hB hBi
  rw [eq] at card'
  obtain ⟨u,hu⟩ := d.exterior
  let K := ((((I \ T) ∪ A) \ H) ∪ B)
  have out : u ∉ K := fun h => Finset.disjoint_left.mp d.split.1 (sub' h) hu
  refine ⟨insert u K,?_,?_⟩
  · intro v hv w hw e
    rcases mem_insert.mp hv with hvu | hvK <;> rcases mem_insert.mp hw with hwu | hwK
    · exact e.ne (hvu.trans hwu.symm)
    · exact d.split.2 _ (sub' hwK) _ hu (hvu ▸ e.symm)
    · exact d.split.2 _ (sub' hvK) _ hu (hwu ▸ e)
    exact hy v hvK w hwK e
  rw [card_insert_of_notMem out]
  have := d.size
  unfold K
  omega

theorem single_load (d : Sides G R S Y I) (ht : TreeBound G k)
    (t : Piece G Y T)
    (h : ∀ K, Piece G Y K → T ≠ K → k*(I ∩ K).card ≤ loadAt G S K) :
    loadAt G S T + k ≤ k*(I ∩ T).card := by
  let P := pieces G Y
  have hm : T ∈ P := mem_pieces.mpr t
  have rest : (∑ K ∈ P.erase T, k*(I ∩ K).card) ≤ ∑ K ∈ P.erase T, loadAt G S K :=
    sum_le_sum fun K hK => h K (mem_pieces.mp (mem_of_mem_erase hK)) (mem_erase.mp hK).1.symm
  have charge := d.total ht
  have count : (∑ K ∈ P, k*(I ∩ K).card) = S.card*k+k := by
    rw [← mul_sum,count_pieces d.inner,d.size,Nat.mul_add,Nat.mul_one,Nat.mul_comm]
  rw [← add_sum_erase _ _ hm] at count charge
  omega

theorem Configuration.only_surplus (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hs : CutBound G k) (ht : TreeBound G k)
    (t : Joint G k S Y I T)
    (ha : ∀ J, Stable G J → J.card ≤ k+3) :
    T = H ∧ loadAt G S T + k ≤ k*(I ∩ T).card ∧
    ∀ K, Piece G Y K → T ≠ K → ∀ L ⊆ K, Stable G L → L.card ≤ (I ∩ K).card := by
  have uniq : ∀ K, Piece G Y K → T ≠ K → ¬Surplus G I K := by
    intro K hK ne s
    obtain ⟨J,hJ,hc⟩ := d.toSides.two_extra t.part hK ne t.surplus s
    have := ha J hJ
    have := d.wide
    omega
  have tight : ∀ K, Piece G Y K → T ≠ K → ∀ L ⊆ K, Stable G L → L.card ≤ (I ∩ K).card :=
    fun K hK ne L hl hi => le_of_not_gt fun e => uniq K hK ne ⟨L,hl,hi,e⟩
  refine ⟨?_,single_load d.toSides ht t.part (fun K hK ne =>
    d.tight_load hp hn hs hK (tight K hK ne)),tight⟩
  exact Classical.byContradiction fun ne => uniq H d.thin.part ne (d.surplus hp hn hs d.thin.part d.thin.deficit)


theorem Joint.load_at_four (t : Joint G 4 S Y I T) (d : Sides G R S Y I)
    (hs : CutBound G 4) (ht : TreeBound G 4) :
    loadAt G S T + 4 ≤ 4*(I ∩ T).card := by
  apply single_load d ht t.part
  intro K hK ne
  have h := t.cliques_at_four d hs ht hK ne
  have one : (I ∩ K).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra e
    exact d.stable _ (mem_inter.mp ha).1 _ (mem_inter.mp hb).1
      (h _ (mem_inter.mp ha).2 _ (mem_inter.mp hb).2 e)
  have hl := (hK.boundary d.exterior d.split d.left d.right d.cover hs).trans (contact_load G K S)
  omega

theorem Joint.four_uniform (t : Joint G 4 S Y I T) (d : Sides G R S Y I)
    (hs : CutBound G 4) (ht : TreeBound G 4) (hb : (I ∩ T).card = 4) :
    (piecesAt G T S).card = 4 ∧ ∀ x ∈ piecesAt G T S, capacity G x T = 3 := by
  let F := piecesAt G T S
  have sub : F ⊆ S := fun _ h => (mem_piecesAt.mp h).1
  have lo := sum_le_sum (s := F) t.high
  have up : (∑ x ∈ F, capacity G x T) ≤ loadAt G S T := sum_le_sum_of_subset sub
  have hl := t.load_at_four d hs ht
  have size : 4 ≤ F.card := t.boundary
  have he : (∑ _x ∈ F, 3 : ℕ) = F.card*3 := by rw [sum_const,Nat.nsmul_eq_mul]
  have eq : (∑ _x ∈ F, 3 : ℕ) = ∑ x ∈ F, capacity G x T := by omega
  exact ⟨show F.card = 4 by omega,fun x hx => ((sum_eq_sum_iff_of_le t.high).mp eq x hx).symm⟩

end Wow199
