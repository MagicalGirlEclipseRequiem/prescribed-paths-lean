import PrescribedPaths.BankTicket
import PrescribedPaths.BankSpread
import PrescribedPaths.BankTotal
import PrescribedPaths.BankScore
import PrescribedPaths.BankSound

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Bank
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H S R Y I B E : Finset V}
    {x y : V} {k b : ℕ}

variable {p : Finset V → Sheet V}

private theorem ext_all (ht : TreeBound G k) (F : Finset (Finset V))
    (f : Finset V → ℕ) (ext : ∀ H ∈ F, Extendible G H x y (f H))
    (hsep : ∀ H ∈ F, ∀ K ∈ F, H ≠ K → Apart G H K)
    (hB : Sprout G B) (hx : x ∈ B) (hy : y ∈ B)
    (hd : ∀ H ∈ F, Disjoint H B)
    (hc : ∀ H ∈ F, ∀ v ∈ H, ∀ z ∈ B, G.Adj v z → z = x ∨ z = y) :
    (∑ H ∈ F, f H) + B.card ≤ k + 2 := by
  induction F using Finset.induction_on generalizing B with
  | empty => simpa using ht B hB.tree
  | @insert H F hH ih =>
    have inc : ∀ K ∈ F, K ∈ insert H F := fun _ h => mem_insert_of_mem h
    have sep (K : Finset V) (hK : K ∈ F) : Apart G K H :=
      hsep K (inc _ hK) H (mem_insert_self _ _) (fun h => hH (h ▸ hK))
    have hdH := hd H (mem_insert_self _ _)
    obtain ⟨T,hsub,hT,hle⟩ := ext H (mem_insert_self _ _) B hB hx hy hdH (hc H (mem_insert_self _ _))
    have bound := ih (fun K hK => ext K (inc K hK))
      (fun K hK L hL => hsep K (inc _ hK) L (inc _ hL))
      hT (mem_union_left _ hx) (mem_union_left _ hy)
      (fun K hK => disjoint_union_right.mpr
        ⟨hd K (inc _ hK),(sep K hK).1.mono_right hsub⟩)
      (fun K hK v hv z hz e => hc K (inc _ hK) v hv z
        ((mem_union.mp hz).resolve_right (fun hzT => (sep K hK).2 v hv z (hsub hzT) e)) e)
    rw [card_union_of_disjoint (hdH.mono_left hsub).symm] at bound
    rw [sum_insert hH]
    omega

private theorem ext_bound [Fintype V] (d : Sides G R S Y I) (ht : TreeBound G k)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (f : Finset V → ℕ) (ext : ∀ T ∈ pieces G Y, Extendible G T x y (f T)) :
    (∑ T ∈ pieces G Y, f T) ≤ k := by
  have add {Z : Finset V} {v : V} (hz : (G.induce (Z : Set V)).Connected)
      (hv : Hits G v Z) : (G.induce (↑(insert v Z) : Set V)).Connected := by
    obtain ⟨u,hu,e⟩ := hv
    have h := connected_induce_union (Sprout.start (G := G) v).connected.preconnected
      hz.preconnected (show v ∈ (({v} : Finset V) : Set V) from mem_singleton_self _)
      (show u ∈ (Z : Set V) from hu) e
    rwa [← Finset.coe_union,singleton_union] at h
  have hj : (G.induce (↑(insert x (insert y R)) : Set V)).Connected := by
    obtain ⟨u,hu,e⟩ := d.hit x hx
    exact add (add d.connected (d.hit y hy)) ⟨u,mem_insert_of_mem hu,e⟩
  obtain ⟨B,hB,hsub,hxb,hyb⟩ := inside_sprout hj
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
  have hsize : 1 < B.card := one_lt_card.mpr ⟨_,hxb,_,hyb,ne⟩
  suffices (∑ T ∈ pieces G Y, f T) + B.card ≤ k + 2 by omega
  refine ext_all ht _ _ ext (fun _ h _ h' e => (mem_pieces.mp h).apart (mem_pieces.mp h') e)
    hB hxb hyb ?_ ?_
  · intro H hH
    apply Finset.disjoint_left.mpr
    intro v hv hvB
    have hvY := (mem_pieces.mp hH).sub hv
    have hvS := Finset.disjoint_left.mp d.left hvY
    rcases mem_insert.mp (hsub hvB) with rfl | h
    · exact hvS hx
    rcases mem_insert.mp h with rfl | h
    · exact hvS hy
    exact Finset.disjoint_left.mp d.split.1 hvY h
  intro H hH v hv z hz e
  rcases mem_insert.mp (hsub hz) with h | h
  · exact .inl h
  exact .inr ((mem_insert.mp h).resolve_right
    (fun hzR => d.split.2 v ((mem_pieces.mp hH).sub hv) z hzR e))

private theorem total_le (a : Sheet V) (he : E ⊆ S) :
    a.total S E ≤ ∑ x ∈ S, (a.wt (x,false) + a.wt (x,true)) := by
  have sub : rows S E ⊆ S ×ˢ (univ : Finset Bool) := by
    intro r hr
    apply mem_product.mpr
    refine ⟨?_,mem_univ _⟩
    rcases mem_union.mp hr with h | h
    · exact (mem_product.mp h).1
    exact he (mem_product.mp h).1
  unfold Sheet.total
  rw [sum_comm]
  apply le_trans (sum_le_sum_of_subset sub)
  rw [sum_product]
  apply sum_le_sum
  intro x _
  rw [Fintype.sum_bool,add_comm]
  exact le_rfl

theorem Sound.total_bound {a : Sheet V} (h : Sound G S H a) (he : E ⊆ S) :
    a.total S E ≤ loadAt G S H :=
  (total_le a he).trans (sum_le_sum h.charge)

theorem sound_spread [Fintype V] (d : Sides G R S Y I) (hk : 3 ≤ k) (hw : k ≤ S.card)
    (ht : TreeBound G k) (ha : ∀ T ∈ pieces G Y, Sound G S T (p T))
    (he : E ⊆ S) (extra : ∀ T ∈ pieces G Y, (p T).more ⊆ E) :
    (∑ T ∈ pieces G Y, (p T).spread S E) ≤ (S.card+E.card)*((S.card+E.card-1)*k) := by
  let F := pieces G Y
  have wt (x) (hx : x ∈ S) :
      (∑ T ∈ F, ((p T).wt (x,false) + (p T).wt (x,true))) ≤ k :=
    (sum_le_sum fun _ h => (ha _ h).charge x hx).trans (d.row ht hx)
  apply grouped_spread he (by omega)
    (fun T hT x hx => (ha T hT).zero x (fun him => hx (extra T hT him))) wt
  · exact fun x hx y hy ne => ext_bound d ht hx hy ne _
      (fun T hT => (ha T hT).single x hx y hy ne)
  intro x hx y hy ne
  let f := fun T => (p T).gap (x,false) (y,false) + (p T).gap (x,true) (y,false)
  have ext := ext_bound d ht hx hy ne (fun T => f T - capacity G y T)
    (fun T hT => (ha T hT).pair x hx y hy ne)
  have aux : (∑ T ∈ F, f T) ≤ ∑ T ∈ F, (f T - capacity G y T + capacity G y T) :=
    sum_le_sum fun _ _ => by omega
  apply aux.trans
  rw [sum_add_distrib]
  exact (Nat.add_le_add ext (d.row ht hy)).trans (by omega)

theorem no_family [Fintype V] (d : Sides G R S Y I) (hk : 3 ≤ k) (hw : k ≤ S.card)
    (ht : TreeBound G k)
    (ha : ∀ T ∈ pieces G Y, Sound G S T (p T))
    (hs : ∀ T ∈ pieces G Y, Scored S k (I ∩ T).card (p T))
    (hp : 0 < ∑ T ∈ pieces G Y, (p T).credit) : False := by
  let F := pieces G Y
  let E := F.biUnion (fun T => (p T).more)
  have he : E ⊆ S := by
    intro x hx
    obtain ⟨T,hT,hx⟩ := mem_biUnion.mp hx
    exact (ha _ hT).more hx
  have hE : E.card ≤ ∑ T ∈ F, (p T).credit :=
    card_biUnion_le.trans (sum_le_sum fun _ h => (hs _ h).limit)
  have extra : ∀ T ∈ F, (p T).more ⊆ E :=
    fun T hT v hv => mem_biUnion.mpr ⟨T,hT,hv⟩
  exact no_scores (r := fun T => (I ∩ T).card) hk hw
    ((count_pieces d.inner).trans d.size) hp he hE extra hs
    ((sum_le_sum (fun _ h => (ha _ h).total_bound he)).trans (d.total ht))
    (sound_spread d hk hw ht ha he extra)

end Wow199.Bank
