import PrescribedPaths.Length
import PrescribedPaths.K3.ForestBasics
import Mathlib.Data.Nat.Dist

/- Pieces -/
section
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} {G : SimpleGraph V} {A B H R S Y : Finset V} {s : V}

def Apart (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b

def Hits (G : SimpleGraph V) (s : V) (H : Finset V) : Prop :=
  ∃ v ∈ H, G.Adj s v

structure Piece (G : SimpleGraph V) (Y H : Finset V) : Prop where
  sub : H ⊆ Y
  connected : (G.induce (H : Set V)).Connected
  closed : ∀ x ∈ H, ∀ y ∈ Y, G.Adj x y → y ∈ H

noncomputable def pieces [DecidableEq V] (G : SimpleGraph V) (Y : Finset V) :
    Finset (Finset V) := by
  classical
  exact Y.powerset.filter (Piece G Y)

theorem mem_pieces [DecidableEq V] :
    H ∈ pieces G Y ↔ Piece G Y H := by
  classical
  rw [pieces, mem_filter, mem_powerset]
  exact ⟨And.right,fun h => ⟨h.sub,h⟩⟩

theorem Piece.nonempty (h : Piece G Y H) : H.Nonempty := by
  obtain ⟨v⟩ := h.connected.nonempty
  exact ⟨v.val,v.property⟩

noncomputable def piecesAt (G : SimpleGraph V) (H S : Finset V) : Finset V := by
  classical
  exact S.filter (fun s => Hits G s H)

theorem mem_piecesAt : s ∈ piecesAt G H S ↔ s ∈ S ∧ Hits G s H := by
  classical
  exact mem_filter

noncomputable def capacity [DecidableEq V] (G : SimpleGraph V) (s : V)
    (H : Finset V) : ℕ := by
  classical
  exact (H.powerset.filter (fun U => Sprout G (insert s U))).sup Finset.card

theorem capacity_witness [DecidableEq V] (G : SimpleGraph V) (s : V) (H : Finset V) :
    ∃ A ⊆ H, Sprout G (insert s A) ∧ A.card = capacity G s H := by
  classical
  let F := H.powerset.filter (fun U => Sprout G (insert s U))
  have h0 : F.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), Sprout.start s⟩⟩
  obtain ⟨A,ha,hb⟩ := F.exists_max_image Finset.card h0
  exact ⟨A,mem_powerset.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2,
    le_antisymm (Finset.le_sup (f := Finset.card) ha) (Finset.sup_le hb)⟩

theorem capacity_ge [DecidableEq V] (hsub : A ⊆ H) (ht : Sprout G (insert s A)) :
    A.card ≤ capacity G s H := by
  classical
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hsub,ht⟩)

end Wow199

end

/- Attach -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {k : ℕ} {Y X S A B T U H : Finset V} {s : V}

theorem glue (hT : Sprout G T) (hU : Sprout G U)
    (ht : s ∈ T) (hu : s ∈ U)
    (hd : ∀ x ∈ T, x ≠ s → x ∉ U)
    (ha : ∀ x ∈ T, x ≠ s → ∀ y ∈ U, y ≠ s → ¬G.Adj x y) :
    Sprout G (U ∪ T) := by
  induction hT with
  | start x =>
    obtain rfl := mem_singleton.mp ht
    rwa [union_singleton,insert_eq_of_mem hu]
  | @grow T _ x y hx hy e only ih =>
    rcases mem_insert.mp ht with rfl | ht
    · have hdis : Disjoint T U :=
        Finset.disjoint_left.mpr (fun v hv => hd v (mem_insert_of_mem hv) (by
          rintro rfl; exact hx hv))
      rw [union_insert, insert_eq_of_mem (mem_union_left T hu)]
      apply join_sprouts ‹Sprout G T› hU hdis hy hu e.symm
      intro v hv w hw ev
      have vs : v ≠ s := by rintro rfl; contradiction
      have ws : w = s := by
        by_contra hn
        exact ha _ (mem_insert_of_mem hv) vs _ hw hn ev
      subst w
      exact ⟨only v hv ev.symm,rfl⟩
    · have ne : x ≠ s := by rintro rfl; contradiction
      have notU := hd x (mem_insert_self _ _) ne
      have huT := ih ht (fun v hv => hd v (mem_insert_of_mem hv))
        (fun v hv => ha v (mem_insert_of_mem hv))
      rw [union_insert]
      refine Sprout.grow huT _ _ (notMem_union.mpr ⟨notU,hx⟩) (mem_union_right _ hy) e ?_
      intro z hz ez
      rcases mem_union.mp hz with hz | hz
      · have hzs : z = s := by
          by_contra hn
          exact ha _ (mem_insert_self _ _) ne _ hz hn ez
        exact only z (hzs.symm ▸ ht) ez
      exact only _ hz ez

theorem joint_sprout (hA : Sprout G (insert s A)) (hB : Sprout G (insert s B))
    (ha : Apart G A B) : Sprout G (insert s (A ∪ B)) := by
  have h := glue hA hB (s := s) (mem_insert_self _ _) (mem_insert_self _ _)
    (fun x hx hn hx' => Finset.disjoint_left.mp ha.1 ((mem_insert.mp hx).resolve_left hn)
      ((mem_insert.mp hx').resolve_left hn))
    (fun x hx hn y hy hn' => ha.2 _ ((mem_insert.mp hx).resolve_left hn)
      _ ((mem_insert.mp hy).resolve_left hn'))
  simpa only [insert_union, union_insert,insert_idem, union_comm B A] using h

/-- Sum the actual sizes, choosing a maximizing branch separately in
    each of the pairwise anticomplete sets in F. -/
theorem attach_all (F : Finset (Finset V))
    (hsep : ∀ H ∈ F, ∀ K ∈ F, H ≠ K → Apart G H K)
    (s : V) : ∃ T : Finset V, Sprout G (insert s T) ∧
      T.card = ∑ H ∈ F, capacity G s H ∧ ∀ x ∈ T, ∃ H ∈ F, x ∈ H := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, .start s, by simp, by simp⟩
  | @insert H F hH ih =>
    have mem : ∀ K ∈ F, K ∈ insert H F := fun _ h => mem_insert_of_mem h
    obtain ⟨U,hU,hcard,hsub⟩ := ih (fun A ha B hb => hsep _ (mem A ha) _ (mem B hb))
    obtain ⟨A,ha,hA,hs⟩ := capacity_witness G s H
    have hh : ∀ x ∈ U, ∃ K, x ∈ K ∧ Apart G H K := by
      intro x hx
      obtain ⟨K,hK,hxK⟩ := hsub x hx
      exact ⟨K,hxK,hsep H (mem_insert_self _ _) K (mem K hK)
        (fun e => hH (e.symm ▸ hK))⟩
    have apart : Apart G A U := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro x hx hx'
        obtain ⟨K,hK,h⟩ := hh x hx'
        exact Finset.disjoint_left.mp h.1 (ha hx) hK
      · intro x hx y hy
        obtain ⟨K,hK,h⟩ := hh y hy
        exact h.2 _ (ha hx) _ hK
    refine ⟨A ∪ U,joint_sprout hA hU apart,?_,?_⟩
    · rw [card_union_of_disjoint apart.1, sum_insert hH, hs, hcard]
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact ⟨H, mem_insert_self _ _, ha hx⟩
    obtain ⟨K,hK,xK⟩ := hsub x hx
    exact ⟨K, mem K hK, xK⟩

/-- A real attachment has one more leaf on the exterior side. -/
theorem row_capacity (ht : TreeBound G k) (F : Finset (Finset V))
    (hsep : ∀ H ∈ F, ∀ K ∈ F, H ≠ K → Apart G H K)
    (hsub : ∀ H ∈ F, H ⊆ Y)
    (ha : Apart G Y X) (hs : s ∉ Y) (hh : Hits G s X) :
    (∑ H ∈ F, capacity G s H) ≤ k := by
  obtain ⟨T,hT,he,hm⟩ := attach_all F hsep s
  obtain ⟨x,hx,e⟩ := hh
  have hty : T ⊆ Y := by
    intro z hz
    obtain ⟨H,hH,hz⟩ := hm z hz
    exact hsub H hH hz
  have st : s ∉ T := fun h => hs (hty h)
  have xout : x ∉ insert s T := fun h => (mem_insert.mp h).elim e.ne.symm
    (fun h' => Finset.disjoint_left.mp ha.1 (hty h') hx)
  have hZ := Sprout.grow hT x s xout (mem_insert_self _ _) e.symm
    (fun z hz ez => (mem_insert.mp hz).resolve_right (fun h => ha.2 _ (hty h) _ hx ez.symm))
  have bound := ht _ hZ.tree
  rw [card_insert_of_notMem xout, card_insert_of_notMem st, he] at bound
  omega

end Wow199

end

/- Partition -/
section
open Finset SimpleGraph WowRadius84

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {Y H K S R I : Finset V} {k : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem piece_subset_of_meet (hH : Piece G Y H) (hK : Piece G Y K)
    {x : V} (hx : x ∈ H) (hx' : x ∈ K) : H ⊆ K := by
  intro y hy
  exact spread hH.connected (fun a : (H : Set V) => a.val ∈ K)
    (fun a b e ha => hK.closed a.val ha b.val (hH.sub b.property) e)
    ⟨x, hx⟩ hx' ⟨y, hy⟩

omit [Fintype V] [DecidableEq V] in
theorem Piece.apart (hH : Piece G Y H) (hK : Piece G Y K) (hne : H ≠ K) :
    Apart G H K := by
  have hd : Disjoint H K := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hne (Subset.antisymm (piece_subset_of_meet hH hK hx hx')
      (piece_subset_of_meet hK hH hx' hx))
  exact ⟨hd, fun x hx y hy e =>
    Finset.disjoint_left.mp hd (hH.closed x hx y (hK.sub hy) e) hy⟩

/-- A largest connected subset of Y containing x is closed under adjacency in Y. -/
theorem piece_of_mem {x : V} (hx : x ∈ Y) : ∃ H ∈ pieces G Y, x ∈ H := by
  classical
  let F := Y.powerset.filter fun T : Finset V =>
    x ∈ T ∧ (G.induce (T : Set V)).Connected
  have hstart : {x} ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), mem_singleton_self _, Wow190.one_con G x⟩
  obtain ⟨H, hH, hmax⟩ := F.exists_max_image Finset.card ⟨{x}, hstart⟩
  obtain ⟨hsub, hxH, hc⟩ := mem_filter.mp hH
  have hHY := mem_powerset.mp hsub
  refine ⟨H, mem_pieces.mpr ⟨hHY, hc, ?_⟩, hxH⟩
  intro y hy z hz e
  by_contra ho
  have hnew : insert z H ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hz hHY), mem_insert_of_mem hxH,
      Wow190.add_point hc (Wow190.mem_fringe.mpr ⟨ho, y, hy, e⟩)⟩
  have hle := hmax _ hnew
  rw [card_insert_of_notMem ho] at hle
  exact Nat.not_succ_le_self _ hle

theorem count_pieces (hI : I ⊆ Y) : ∑ H ∈ pieces G Y, (I ∩ H).card = I.card := by
  refine (sum_card_inter (s := I) (B := pieces G Y) (n := 1) ?_).trans (Nat.mul_one _)
  intro x hx
  obtain ⟨H, hH, hxH⟩ := piece_of_mem (G := G) (hI hx)
  apply card_eq_one.mpr
  refine ⟨H, ?_⟩
  ext K
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hK, hxK⟩
    by_contra hne
    exact Finset.disjoint_left.mp
      ((mem_pieces.mp hK).apart (mem_pieces.mp hH) hne).1 hxK hxH
  · rintro rfl
    exact ⟨hH, hxH⟩

omit [DecidableEq V] in
/-- The vertices of S meeting H separate it from the nonempty region R. -/
theorem Piece.boundary (hH : Piece G Y H) (hr : R.Nonempty) (ha : Apart G Y R)
    (hs : Disjoint Y S) (hd : Disjoint R S)
    (hu : ∀ x : V, x ∈ Y ∨ x ∈ S ∨ x ∈ R) (hk : CutBound G k) :
    k ≤ (piecesAt G H S).card := by
  obtain ⟨x, hx⟩ := hH.nonempty
  obtain ⟨r, hrR⟩ := hr
  have hrH : r ∉ H := fun h => Finset.disjoint_left.mp ha.1 (hH.sub h) hrR
  have hxS : x ∉ piecesAt G H S := fun h =>
    Finset.disjoint_left.mp hs (hH.sub hx) (mem_piecesAt.mp h).1
  have hrS : r ∉ piecesAt G H S := fun h =>
    Finset.disjoint_left.mp hd hrR (mem_piecesAt.mp h).1
  apply hk
  refine closed_cut hx hrH hxS hrS ?_
  intro a haH b e
  rcases hu b with hb | hb | hb
  · exact .inl (hH.closed a haH b hb e)
  · exact .inr (mem_piecesAt.mpr ⟨hb, a, haH, e.symm⟩)
  · exact (ha.2 a (hH.sub haH) b hb e).elim

end Wow199

end

/- Deficit -/
section
/- Let R be an exterior component, S its neighbours and Y the rest.
   The first vertices of the runs of the path outside S are independent.
   The total branch capacity available in Y at each s is at most k. -/
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k n : ℕ} {p : ℕ → V} {w u : V}
  {R S Y H I : Finset V}

structure Sides (G : SimpleGraph V) (R S Y I : Finset V) : Prop where
  exterior : R.Nonempty
  connected : (G.induce (R : Set V)).Connected
  hit : ∀ s ∈ S, Hits G s R
  split : Apart G Y R
  left : Disjoint Y S
  right : Disjoint R S
  cover : ∀ x : V, x ∈ Y ∨ x ∈ S ∨ x ∈ R
  inner : I ⊆ Y
  size : I.card = S.card + 1
  stable : Stable G I

noncomputable def loadAt (G : SimpleGraph V) (S H : Finset V) : ℕ :=
  ∑ s ∈ S, capacity G s H

omit [Fintype V] in
theorem Sides.row (d : Sides G R S Y I) (ht : TreeBound G k)
    {s : V} (hs : s ∈ S) : (∑ H ∈ pieces G Y, capacity G s H) ≤ k :=
  row_capacity ht (pieces G Y)
    (fun _ h _ h' e => (mem_pieces.mp h).apart (mem_pieces.mp h') e)
    (fun _ h => (mem_pieces.mp h).sub) d.split
    (fun h => Finset.disjoint_left.mp d.left h hs) (d.hit s hs)

omit [Fintype V] in
theorem Sides.total (d : Sides G R S Y I) (ht : TreeBound G k) :
    ∑ H ∈ pieces G Y, loadAt G S H ≤ S.card * k := by
  unfold loadAt
  rw [sum_comm]
  calc
    _ ≤ ∑ _s ∈ S, k := sum_le_sum (fun _ hs => d.row ht hs)
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]

theorem Sides.deficit (d : Sides G R S Y I) (hk : 0 < k) (ht : TreeBound G k) :
    ∃ H ∈ pieces G Y, loadAt G S H < (I ∩ H).card * k := by
  by_contra! h
  have hsum := (sum_le_sum h).trans (d.total ht)
  rw [← sum_mul, count_pieces d.inner, d.size, Nat.add_mul, Nat.one_mul] at hsum
  omega

theorem Sides.small_row (d : Sides G R S Y I) (hs : CutBound G k)
    (hh : Piece G Y H) (hdef : loadAt G S H < (I ∩ H).card * k) :
    ∃ s ∈ S, Hits G s H ∧ capacity G s H < (I ∩ H).card := by
  by_contra! h
  have hlo := hh.boundary d.exterior d.split d.left d.right d.cover hs
  have hsub : piecesAt G H S ⊆ S := fun _ e => (mem_piecesAt.mp e).1
  have hlow : ∀ s ∈ piecesAt G H S, (I ∩ H).card ≤ capacity G s H := by
    intro s hs'
    exact h _ (mem_piecesAt.mp hs').1 (mem_piecesAt.mp hs').2
  apply hdef.not_ge
  calc
    _ = k * (I ∩ H).card := Nat.mul_comm _ _
    _ ≤ (piecesAt G H S).card * (I ∩ H).card := Nat.mul_le_mul_right _ hlo
    _ = ∑ _s ∈ piecesAt G H S, (I ∩ H).card := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ s ∈ piecesAt G H S, capacity G s H := sum_le_sum hlow
    _ ≤ loadAt G S H := sum_le_sum_of_subset hsub

end Wow199

end

/- Capacity -/
section
open SimpleGraph Finset WowRadius84

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {H T : Finset V} {s : V}

omit [Fintype V] in
/-- A connector from s can retain all its vertices and at least half
the vertices of any tree with unique contacts to the connector. -/
theorem connector_capacity {Z : Finset V}
    (hsub : T ⊆ H) (ht : Sprout G T) (hz : Z ⊆ H) (hZ : Sprout G (insert s Z))
    (hd : Disjoint T (insert s Z))
    (hu : ∀ a ∈ T, ∀ b ∈ insert s Z, ∀ c ∈ insert s Z, G.Adj a b → G.Adj a c → b = c)
    (hsee : ∃ a ∈ T, ∃ b ∈ insert s Z, G.Adj a b) :
    T.card + 2 * Z.card ≤ 2 * capacity G s H := by
  obtain ⟨R, hr, hhalf, hR⟩ := keep_half ht hZ hd hu hsee
  rw [insert_union] at hR
  have hcap := capacity_ge (union_subset hz (hr.trans hsub)) hR
  have hZR : Disjoint Z R := (disjoint_insert_right.mp hd).2.symm.mono_right hr
  rw [card_union_of_disjoint hZR] at hcap
  omega

/-- If s misses the tree, at least one internal bridge vertex also
contributes to the capacity. -/
theorem missed_capacity (hc : (G.induce (H : Set V)).Connected)
    (hs : s ∉ H) (hh : Hits G s H) (hsub : T ⊆ H) (ht : Sprout G T)
    (hm : ¬ Hits G s T) :
    T.card + 2 ≤ 2 * capacity G s H := by
  let C := (insert s H)ᶜ
  have hcon : (G.induce ((C : Set V)ᶜ)).Connected := by
    obtain ⟨u, hu, e⟩ := hh
    have hc' := connected_induce_union (Sprout.start (G := G) s).connected.preconnected
      hc.preconnected (show s ∈ (({s} : Finset V) : Set V) from mem_singleton_self _)
      (show u ∈ (H : Set V) from hu) e
    rw [← Finset.coe_union, singleton_union] at hc'
    have hcSet : (C : Set V)ᶜ = ((insert s H : Finset V) : Set V) := by
      ext v
      change v ∉ ((insert s H)ᶜ : Finset V) ↔ v ∈ insert s H
      rw [mem_compl, not_not]
    rw [hcSet]
    exact hc'
  have hsT : s ∉ T := fun h => hs (hsub h)
  have hd : Disjoint T {s} := disjoint_singleton_right.mpr hsT
  have ho : Disjoint (T ∪ {s}) C := by
    apply Finset.disjoint_left.mpr
    intro a ha h
    apply mem_compl.mp h
    rcases mem_union.mp ha with h' | h'
    · exact mem_insert_of_mem (hsub h')
    · exact mem_insert.mpr (.inl (mem_singleton.mp h'))
  have hanti : ∀ a ∈ T, ∀ b ∈ ({s} : Finset V), ¬ G.Adj a b :=
    fun a ha b hb e => hm ⟨a, ha, (mem_singleton.mp hb) ▸ e.symm⟩
  obtain ⟨Z, hZ, hdZ, hdis, hn, ⟨a, ha, b, hb, e⟩, ⟨v, hv, w, hw, e'⟩⟩ :=
    bridge_avoiding hcon ht.inhabited (singleton_nonempty s) hd ho hanti
  have hsu : s ∈ T ∪ ({s} : Finset V) := mem_union_right _ (mem_singleton_self _)
  have hsZ : s ∉ Z := disjoint_left.mp hdZ hsu
  have hz : Z ⊆ H := by
    intro u hu
    have hu' : u ∈ insert s H := by
      by_contra h
      exact disjoint_left.mp hdis hu (mem_compl.mpr h)
    exact (mem_insert.mp hu').resolve_left (fun h => hsZ (h ▸ hu))
  have es : G.Adj s w := (mem_singleton.mp hv) ▸ e'
  have hbase := Sprout.grow hZ s w hsZ hw es (fun u hu eu => hn s hsu u hu w hw eu es)
  have hdt : Disjoint T (insert s Z) :=
    disjoint_insert_right.mpr ⟨hsT, hdZ.mono_left subset_union_left⟩
  have only : ∀ t ∈ T, ∀ i ∈ insert s Z, G.Adj t i → i ∈ Z :=
    fun t h i h' e => (mem_insert.mp h').resolve_left (fun he => hm ⟨t, h, he ▸ e.symm⟩)
  have hcap := connector_capacity hsub ht hz hbase hdt
    (fun t h i hi j hj ei ej => hn t (mem_union_left _ h)
      i (only t h i hi ei) j (only t h j hj ej) ei ej)
    ⟨a, ha, b, mem_insert_of_mem hb, e⟩
  have hp := card_pos.mpr hZ.inhabited
  omega

theorem half_capacity (hc : (G.induce (H : Set V)).Connected)
    (hs : s ∉ H) (hh : Hits G s H) (hsub : T ⊆ H) (ht : Sprout G T) :
    T.card ≤ 2 * capacity G s H := by
  by_cases hm : Hits G s T
  · obtain ⟨a, ha, e⟩ := hm
    have hd : Disjoint T {s} := disjoint_singleton_right.mpr (fun h => hs (hsub h))
    have hcap := connector_capacity hsub ht (empty_subset H) (Sprout.start s) hd
      (fun _ _ _ h _ h' _ _ => (mem_singleton.mp h).trans (mem_singleton.mp h').symm)
      ⟨a, ha, s, mem_singleton_self _, e.symm⟩
    simpa using hcap
  · have := missed_capacity hc hs hh hsub ht hm
    omega

/-- The intrinsic distance between vertices of a piece is bounded by the
capacity available from any exterior vertex touching that piece. -/
theorem capacity_dist (hc : (G.induce (H : Set V)).Connected)
    (hs : s ∉ H) (hh : Hits G s H) (x y : (H : Set V)) :
    (G.induce (H : Set V)).dist x y + 1 ≤ 2 * capacity G s H := by
  obtain ⟨U, hU, hcard⟩ := WowRadius84.segment hc x y
  have hsub : U.image Subtype.val ⊆ H := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact u.property
  have h := half_capacity hc hs hh hsub hU.lift
  rwa [card_image_of_injective _ Subtype.val_injective, hcard] at h

theorem two_capacity {x y : V} (hc : (G.induce (H : Set V)).Connected)
    (hs : s ∉ H) (hh : Hits G s H) (hx : x ∈ H) (hy : y ∈ H)
    (hne : x ≠ y) (he : ¬ G.Adj x y) :
    2 ≤ capacity G s H := by
  let a : (H : Set V) := ⟨x, hx⟩
  let b : (H : Set V) := ⟨y, hy⟩
  have hn : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have hpos := hc.pos_dist_of_ne hn
  have hnot : (G.induce (H : Set V)).dist a b ≠ 1 :=
    fun h => he ((dist_eq_one_iff_adj (G := G.induce (H : Set V)) (u := a) (v := b)).mp h)
  have h := capacity_dist hc hs hh a b
  omega

/-- Capacity at most one forces the whole piece into the neighborhood
of its attachment vertex. -/
theorem capacity_one_adj (hc : (G.induce (H : Set V)).Connected)
    (hs : s ∉ H) (hh : Hits G s H) (hcap : capacity G s H ≤ 1) {x : V} (hx : x ∈ H) :
    G.Adj s x := by
  by_contra he
  have hm : ¬ Hits G s {x} := by
    rintro ⟨v, hv, e⟩
    exact he (mem_singleton.mp hv ▸ e)
  have h := missed_capacity hc hs hh (singleton_subset_iff.mpr hx) (.start x) hm
  rw [card_singleton] at h
  omega

end Wow199

end

/- Leaders -/
section
open SimpleGraph Finset Wow190

namespace Wow199

/-- Extend a connected subset to a whole component of the ambient set. -/
theorem piece_over_connected {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C D : Finset V} (hC : (G.induce (C : Set V)).Connected) (hsub : C ⊆ D) :
    ∃ R, C ⊆ R ∧ Piece G D R := by
  classical
  let F := D.powerset.filter (fun T => C ⊆ T ∧ (G.induce (T : Set V)).Connected)
  have hmem : C ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hsub, Subset.rfl, hC⟩
  obtain ⟨R, hR, hmax⟩ := F.exists_max_image Finset.card ⟨C, hmem⟩
  obtain ⟨hm, hCR, hc⟩ := mem_filter.mp hR
  have hRD := mem_powerset.mp hm
  refine ⟨R, hCR, hRD, hc, ?_⟩
  intro x hx y hy e
  by_contra h
  have hnew : insert y R ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hy hRD), hCR.trans (subset_insert _ _),
      Wow190.join hc hx e.symm⟩
  have hle := hmax _ hnew
  rw [card_insert_of_notMem h] at hle
  exact Nat.not_succ_le_self _ hle

/-- Completing the exterior connected set preserves all its path attachments.
Its entire boundary now lies on the path. -/
theorem exterior_fringe_max {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n k : ℕ} {w u : V} (hp : MaxLine G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) :
    ∃ R : Finset V, u ∈ R ∧ (G.induce (R : Set V)).Connected ∧
      (∀ z ∈ R, ¬On p n z) ∧ k ≤ (fringe G R).card ∧
      (∀ s ∈ fringe G R, On p n s) := by
  classical
  obtain ⟨C, T, hu, hc, hoff, hk, hon, hm⟩ := exterior_data_max hp ho hs
  let D := univ.filter (fun x => ¬On p n x)
  have hsub : C ⊆ D := fun x h => mem_filter.mpr ⟨mem_univ _, hoff x h⟩
  obtain ⟨R, hCR, hR⟩ := piece_over_connected hc hsub
  have hout : ∀ z ∈ R, ¬On p n z := fun _ h => (mem_filter.mp (hR.sub h)).2
  refine ⟨R, hCR hu, hR.connected, hout, hk.trans (card_le_card ?_), ?_⟩
  · intro y hy
    obtain ⟨x, hx, e, _⟩ := (hm y).mp hy
    exact mem_fringe.mpr ⟨fun h => hout _ h (hon y hy), x, hCR hx, e⟩
  intro y hy
  obtain ⟨h, x, hx, e⟩ := mem_fringe.mp hy
  by_contra hmiss
  exact h (hR.closed x hx y (mem_filter.mpr ⟨mem_univ _, hmiss⟩) e)

theorem exterior_fringe {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n k : ℕ} {w u : V} (hp : Long G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) :
    ∃ R : Finset V, u ∈ R ∧ (G.induce (R : Set V)).Connected ∧
      (∀ z ∈ R, ¬On p n z) ∧ k ≤ (fringe G R).card ∧
      (∀ s ∈ fringe G R, On p n s) :=
  exterior_fringe_max (MaxLine.ofLong hp) ho hs

/-- The first vertex and all attachment successors form a stable set of
size one more than the separator, on its side opposite the exterior component. -/
theorem leaders_max {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n k : ℕ} {w u : V} (hp : MaxLine G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) :
    ∃ R S Y I : Finset V, u ∈ R ∧ (G.induce (R : Set V)).Connected ∧
      (∀ z ∈ R, ¬On p n z) ∧ k ≤ S.card ∧ (∀ s ∈ S, On p n s) ∧
      (∀ s ∈ S, Hits G s R) ∧ Apart G Y R ∧ Disjoint Y S ∧ Disjoint R S ∧
      (∀ x : V, x ∈ Y ∨ x ∈ S ∨ x ∈ R) ∧ I ⊆ Y ∧ I.card = S.card + 1 ∧
      Stable G I ∧ I = Wow190.Plus p n S := by
  obtain ⟨R, hu, hR, hout, hk, hon⟩ := exterior_fringe_max hp ho hs
  let S := fringe G R
  let Y := univ \ (S ∪ R)
  let I := Plus p n S
  have hattach : ∀ y ∈ S, ∃ z ∈ R, G.Adj z y := fun _ h => (mem_fringe.mp h).2
  have h0 : p 0 ∉ S := by
    intro h
    obtain ⟨z, hz, e⟩ := hattach _ h
    exact hp.head (hout _ hz) e
  have hn : p n ∉ S := by
    intro h
    obtain ⟨z, hz, e⟩ := hattach _ h
    exact hp.tail (hout _ hz) e
  have hI : ∀ x ∈ I, On p n x ∧ x ∉ S ∧ ¬G.Adj (p 0) x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact ⟨hp.mem (Nat.zero_le n), h0, fun e => e.ne rfl⟩
    obtain ⟨i, hi, hiS, rfl⟩ := ahead.mp h
    obtain ⟨z, hz, e⟩ := hattach _ hiS
    refine ⟨hp.mem hi, ?_, hp.prev (hout z hz) hi e⟩
    intro hnext
    have := (exterior_pair_max hp hR hout (Nat.lt_succ_self i) hi
      (hattach _ hiS) (hattach _ hnext)).1
    omega
  have hY : ∀ x, x ∈ Y ↔ x ∉ S ∧ x ∉ R := by
    intro x
    simp [Y]
  refine ⟨R, S, Y, I, hu, hR, hout, hk, hon, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_,
    hp.plus_size hon hn, ?_, rfl⟩
  · intro s h
    obtain ⟨z, hz, e⟩ := hattach s h
    exact ⟨z, hz, e.symm⟩
  · exact Finset.disjoint_left.mpr fun _ h => ((hY _).mp h).2
  · intro a ha b hb e
    obtain ⟨hS, hR'⟩ := (hY a).mp ha
    exact hS (mem_fringe.mpr ⟨hR', b, hb, e.symm⟩)
  · exact Finset.disjoint_left.mpr fun _ h => ((hY _).mp h).1
  · exact Finset.disjoint_left.mpr fun _ h h' => (mem_fringe.mp h').1 h
  · intro x
    by_cases h : x ∈ S ∨ x ∈ R
    · exact .inr h
    exact .inl ((hY x).mpr (not_or.mp h))
  · intro x hx
    exact (hY x).mpr ⟨(hI x hx).2.1, fun h => hout x h (hI x hx).1⟩
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | hx'
  · exact (hI _ hy).2.2 e
  rcases mem_insert.mp hy with rfl | hy'
  · exact (hI _ hx).2.2 e.symm
  obtain ⟨i, hi, hiS, rfl⟩ := ahead.mp hx'
  obtain ⟨j, hj, hjS, rfl⟩ := ahead.mp hy'
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (exterior_pair_max hp hR hout hij hj.le (hattach _ hiS) (hattach _ hjS)).2.2 e
  · exact e.ne rfl
  exact (exterior_pair_max hp hR hout hji hi.le (hattach _ hjS) (hattach _ hiS)).2.2 e.symm

theorem leaders {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n k : ℕ} {w u : V} (hp : Long G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) :
    ∃ R S Y I : Finset V, u ∈ R ∧ (G.induce (R : Set V)).Connected ∧
      (∀ z ∈ R, ¬On p n z) ∧ k ≤ S.card ∧ (∀ s ∈ S, On p n s) ∧
      (∀ s ∈ S, Hits G s R) ∧ Apart G Y R ∧ Disjoint Y S ∧ Disjoint R S ∧
      (∀ x : V, x ∈ Y ∨ x ∈ S ∨ x ∈ R) ∧ I ⊆ Y ∧ I.card = S.card + 1 ∧
      Stable G I ∧ I = Wow190.Plus p n S :=
  leaders_max (MaxLine.ofLong hp) ho hs

end Wow199

end

/- SproutAll -/
section
open SimpleGraph Finset WowRadius84

namespace Wow199

/-- In a tree, an outside vertex cannot have two neighbours in a connected set. -/
private theorem unique_sprout_attachment {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset V} (ht : G.IsTree) (hT : Sprout G T)
    {x y : V} (hx : x ∉ T) (hy : y ∈ T) (hxy : G.Adj x y) :
    ∀ z ∈ T, G.Adj x z → z = y := by
  intro z hz hxz
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath ⟨y, hy⟩ ⟨z, hz⟩
  let j := (Embedding.induce (G := G) (T : Set V)).toHom
  let q : G.Walk y z := p.map j
  have hq : q.IsPath := hp.map Subtype.val_injective
  have fresh : x ∉ q.support := by
    intro hm
    have supp : q.support = p.support.map j := Walk.support_map j p
    rw [supp] at hm
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
    exact hx (hv ▸ (show j v ∈ T from v.property))
  have hpath : (Walk.cons hxy q).IsPath := hq.cons fresh
  exact (ht.isAcyclic.eq_snd_of_adj_start hpath hxz
    (Walk.cons hxy q).end_mem_support).trans (Walk.snd_cons q hxy)

/-- A maximal set built by pendant insertions in a finite tree covers every vertex. -/
private theorem sprout_univ_of_tree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (ht : G.IsTree) : Sprout G univ := by
  classical
  let F := univ.filter (Sprout G)
  obtain ⟨a⟩ := ht.connected.nonempty
  have hF : F.Nonempty := ⟨{a}, mem_filter.mpr ⟨mem_univ _, Sprout.start a⟩⟩
  obtain ⟨T, hm, hmax⟩ := F.exists_max_image Finset.card hF
  have hT : Sprout G T := (mem_filter.mp hm).2
  have closed : ∀ y ∈ T, ∀ x, G.Adj y x → x ∈ T := by
    intro y hy x h
    by_contra hx
    have hnew := Sprout.grow hT x y hx hy h.symm
      (unique_sprout_attachment ht hT hx hy h.symm)
    have hle := hmax (insert x T) (mem_filter.mpr ⟨mem_univ _, hnew⟩)
    rw [card_insert_of_notMem hx] at hle
    exact (Nat.not_succ_le_self _) hle
  have along : ∀ {u v : V}, G.Walk u v → u ∈ T → v ∈ T := by
    intro u v p
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun hu => ih (closed _ hu _ e)
  obtain ⟨u, hu⟩ := hT.inhabited
  have heq : T = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨p⟩ := ht.connected u v
    exact along p hu
  exact heq ▸ hT

/-- Every finite induced tree admits a certificate by pendant insertions. -/
theorem tree_sprout {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (h : (G.induce (S : Set V)).IsTree) : WowRadius84.Sprout G S := by
  have hs : (univ : Finset ↥(S : Set V)).image Subtype.val = S := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, _, rfl⟩ := mem_image.mp hv
      exact w.property
    · intro hv
      exact mem_image.mpr ⟨⟨v, hv⟩, mem_univ _, rfl⟩
  have hl := (sprout_univ_of_tree h).lift
  rwa [hs] at hl

end Wow199

end

/- Thin -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u : V} {n k : ℕ} {R S Y H I : Finset V}

structure Thin (G : SimpleGraph V) (k : ℕ) (S Y I H : Finset V) : Prop where
  part : Piece G Y H
  deficit : loadAt G S H < (I ∩ H).card * k
  multiple : 3 ≤ (I ∩ H).card
  upper : ∀ T ⊆ H, Sprout G T → T.card + 2 ≤ 2 * (I ∩ H).card
  distance : ∀ x y : (H : Set V),
    (G.induce (H : Set V)).dist x y + 3 ≤ 2 * (I ∩ H).card
  boundary : k ≤ (piecesAt G H S).card
  sparse : ∃ s ∈ S, Hits G s H ∧ capacity G s H < (I ∩ H).card

theorem Sides.find_thin (d : Sides G R S Y I) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ H, Thin G k S Y I H := by
  obtain ⟨H,hH,hdef⟩ := d.deficit hk ht
  have h := mem_pieces.mp hH
  obtain ⟨s,hs',hh,hsmall⟩ := d.small_row hs h hdef
  have hout : s ∉ H := fun hm => Finset.disjoint_left.mp d.left (h.sub hm) hs'
  have two : 2 ≤ (I ∩ H).card := by
    obtain ⟨v,hv⟩ := h.nonempty
    have hu := half_capacity h.connected hout hh (singleton_subset_iff.mpr hv) (.start _)
    rw [card_singleton] at hu
    omega
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp two
  obtain ⟨xi,xh⟩ := mem_inter.mp hx
  obtain ⟨yi,yh⟩ := mem_inter.mp hy
  have ht2 := two_capacity h.connected hout hh xh yh hn (d.stable _ xi _ yi)
  refine ⟨H,h,hdef,by omega,?_,?_,h.boundary d.exterior d.split d.left d.right d.cover hs,
    s,hs',hh,hsmall⟩
  · intro T hsub hT
    have := half_capacity h.connected hout hh hsub hT
    omega
  · intro a b
    have := capacity_dist h.connected hout hh a b
    omega

/-- R is a component missed by the path and S its attachment vertices.
    The set I consists of the first point and each immediate successor
    of an attachment, so its intersections count path runs. -/
structure Configuration (G : SimpleGraph V) (p : ℕ → V) (n k : ℕ) (u : V)
    (R S Y I H : Finset V) : Prop extends Sides G R S Y I where
  outside : u ∈ R
  missed : ∀ z ∈ R, ¬On p n z
  wide : k ≤ S.card
  onPath : ∀ s ∈ S, On p n s
  indices : I = Plus p n S
  thin : Thin G k S Y I H

theorem necessary_piece_max (hp : MaxLine G w p n) (ho : ¬On p n u)
    (hk : 0 < k) (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ R S Y I H, Configuration G p n k u R S Y I H := by
  obtain ⟨R,S,Y,I,hu,hR,hoff,hw,hsP,hh,ha,hd,he,hcov,hI,hcard,hi,eq⟩ := leaders_max hp ho hs
  have d : Sides G R S Y I := ⟨⟨_,hu⟩,hR,hh,ha,hd,he,hcov,hI,hcard,hi⟩
  obtain ⟨H,hH⟩ := d.find_thin hk hs ht
  exact ⟨R,S,Y,I,H,d,hu,hoff,hw,hsP,eq,hH⟩

theorem necessary_piece (hp : Long G w p n) (ho : ¬On p n u)
    (hk : 0 < k) (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ R S Y I H, Configuration G p n k u R S Y I H :=
  necessary_piece_max (MaxLine.ofLong hp) ho hk hs ht

end Wow199

end

/- ExtraTips -/
section
/- If the independent set of first vertices of runs is maximum on the path
   outside S, it dominates there. The same holds in every rotated ordering,
   in either direction. -/

open SimpleGraph Finset Wow190
namespace Wow199.Extra

variable {V : Type} {G : SimpleGraph V}
  {p q : ℕ → V} {n i j : ℕ} {w x : V} {R S : Finset V}

structure Frame (G : SimpleGraph V) (w : V) (p : ℕ → V) (n : ℕ)
    (R S : Finset V) : Prop where
  path : Long G w p n
  connected : (G.induce (R : Set V)).Connected
  missed : ∀ z ∈ R, ¬On p n z
  hit : ∀ s ∈ S, Hits G s R
  onPath : ∀ s ∈ S, On p n s
  bound : ∀ A : Finset V, (∀ x ∈ A, On p n x ∧ x ∉ S) → Stable G A → A.card ≤ S.card + 1

namespace Frame

theorem reorder (d : Frame G w p n R S) (h : Reach G p n q) : Frame G w q n R S :=
  ⟨h.long d.path, d.connected, fun z hz => mt h.same.mp (d.missed z hz), d.hit,
    fun s hs => h.same.mpr (d.onPath s hs),
    fun A ha => d.bound A (fun x hx => ⟨h.same.mp (ha x hx).1, (ha x hx).2⟩)⟩

theorem flip (d : Frame G w p n R S) : Frame G w (rev p n) n R S :=
  d.reorder (.flip .base)

theorem rotate (d : Frame G w p n R S) (hj : j ≤ n) (e : G.Adj (p 0) (p j)) :
    Frame G w (turn p j) n R S := d.reorder (.rotate .base hj e)

theorem attach (d : Frame G w p n R S) (hx : x ∈ S) : ∃ z ∈ R, G.Adj z x := by
  obtain ⟨z,hz,e⟩ := d.hit x hx
  exact ⟨z,hz,e.symm⟩

theorem first (d : Frame G w p n R S) : p 0 ∉ S := by
  intro h
  obtain ⟨z,hz,e⟩ := d.attach h
  exact d.path.head (d.missed _ hz) e

theorem last (d : Frame G w p n R S) : p n ∉ S := by
  simpa only [rev, Nat.sub_zero] using d.flip.first

theorem miss_next (d : Frame G w p n R S) (hi : i < n) (hs : p i ∈ S) :
    ¬G.Adj (p 0) (p (i+1)) := by
  obtain ⟨z,hz,e⟩ := d.attach hs
  exact d.path.prev (d.missed _ hz) hi e

variable [Fintype V] [DecidableEq V]

theorem pair (d : Frame G w p n R S) (hij : i < j) (hj : j ≤ n)
    (ha : p i ∈ S) (hb : p j ∈ S) :
    i + 2 ≤ j ∧ ¬G.Adj (p 0) (p (j-1)) ∧ ¬G.Adj (p (i+1)) (p (j+1)) :=
  exterior_pair d.path d.connected d.missed hij hj (d.attach ha) (d.attach hb)

theorem start_in (d : Frame G w p n R S) (h : x ∈ Plus p n S) : On p n x ∧ x ∉ S := by
  rcases mem_insert.mp h with rfl | h
  · exact ⟨d.path.mem (Nat.zero_le _), d.first⟩
  obtain ⟨i,hi,hs,rfl⟩ := ahead.mp h
  refine ⟨d.path.mem hi, fun ht => ?_⟩
  have := (d.pair (Nat.lt_succ_self i) hi hs ht).1
  omega

theorem starts (d : Frame G w p n R S) : Stable G (Plus p n S) := by
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | h
  · rcases mem_insert.mp hy with rfl | h
    · exact e.ne rfl
    obtain ⟨i,hi,hs,rfl⟩ := ahead.mp h
    exact d.miss_next hi hs e
  obtain ⟨i,hi,ha,rfl⟩ := ahead.mp h
  rcases mem_insert.mp hy with rfl | h
  · exact d.miss_next hi ha e.symm
  obtain ⟨j,hj,hb,rfl⟩ := ahead.mp h
  rcases lt_trichotomy i j with h | rfl | h
  · exact (d.pair h hj.le ha hb).2.2 e
  · exact e.ne rfl
  exact (d.pair h hi.le hb ha).2.2 e.symm

theorem dominate (d : Frame G w p n R S) (hx : On p n x) (hs : x ∉ S) :
    ∃ y ∈ Plus p n S, x = y ∨ G.Adj x y := by
  by_contra! h
  have hnot : x ∉ Plus p n S := fun hx => (h x hx).1 rfl
  have hbound := d.bound (insert x (Plus p n S))
    (fun z hz => (mem_insert.mp hz).elim (fun e => e.symm ▸ And.intro hx hs)
      (fun h' => d.start_in h')) (by
      intro z hz v hv e
      rcases mem_insert.mp hz with rfl | hz'
      · rcases mem_insert.mp hv with rfl | hv'
        · exact e.ne rfl
        exact (h _ hv').2 e
      rcases mem_insert.mp hv with rfl | hv'
      · exact (h _ hz').2 e.symm
      exact d.starts z hz' v hv' e)
  rw [card_insert_of_notMem hnot, d.path.plus_size d.onPath d.last] at hbound
  omega

/-- If the head sees a vertex outside S after an attachment, turn there.
    The new final vertices of runs are the old starts after earlier
    attachments, the old ends before later attachments, and the old tail.
    None can dominate the old head. -/
theorem before (d : Frame G w p n R S) (hj : j ≤ n)
    (hs : p j ∉ S) (e : G.Adj (p 0) (p j)) : ∀ i, i ≤ j → p i ∉ S := by
  intro i hij ha
  have hlt : i < j := lt_of_le_of_ne hij (fun h => hs (h ▸ ha))
  obtain ⟨y,hy,he⟩ := (d.rotate hj e).flip.dominate
    (rev_on.mpr ((turn_on hj).mpr (d.path.mem (Nat.zero_le _)))) d.first
  rcases minus.mp hy with rfl | ⟨k,hk,hb,rfl⟩
  · rw [turn, ite_eq_right (Nat.not_lt.mpr hj)] at he
    obtain ⟨z,hz,ez⟩ := d.attach ha
    exact he.elim (d.path.ne (Nat.zero_le _) le_rfl (by omega))
      (d.path.ends (d.missed z hz) ⟨i, hij.trans hj, ez⟩)
  have hne : k+1 ≠ j := by
    intro h
    rw [h, turn, ite_eq_right (lt_irrefl _)] at hb
    exact hs hb
  rcases lt_or_gt_of_ne hne with h | h
  · rw [turn, ite_eq_left h] at hb
    rw [turn, ite_eq_left (by omega), show j-1-k = j-1-(k+1)+1 by omega] at he
    exact he.elim (d.path.ne (Nat.zero_le _) (by omega) (by omega))
      (d.miss_next (by omega) hb)
  rw [turn, ite_eq_right (by omega)] at hb he
  exact he.elim (d.path.ne (Nat.zero_le _) hk.le (by omega))
    (d.pair (by omega) hk ha hb).2.1

end Frame
end Wow199.Extra

end

/- Extra -/
section
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n k i j : ℕ} {w u : V} {R S Y I H : Finset V}

namespace Extra.Frame

/-- Turning inside the initial run exposes the predecessor of a neighbour
    of the head. It misses all the other starts, so the head must see it. -/
theorem step (d : Frame G w p n R S) (hi : 0 < i) (hn : i+1 ≤ n)
    (hf : ∀ a, a ≤ i+1 → p a ∉ S) (e : G.Adj (p 0) (p (i+1))) :
    G.Adj (p 0) (p i) := by
  obtain ⟨x,hx,he⟩ := d.dominate (d.path.mem (Nat.le_of_succ_le hn)) (hf i (Nat.le_succ i))
  rcases mem_insert.mp hx with rfl | h
  · exact (he.resolve_left (d.path.ne (by omega) (Nat.zero_le _) hi.ne')).symm
  obtain ⟨a,ha,hs,rfl⟩ := ahead.mp h
  have ht : i+1 < a := lt_of_not_ge (fun h => hf a h hs)
  have hs' : turn p (i+1) a ∈ S := by rwa [turn, ite_eq_right (by omega)]
  have hno := (d.rotate hn e).miss_next ha hs'
  rw [turn, ite_eq_left (Nat.zero_lt_succ i), Nat.add_sub_cancel, Nat.sub_zero,
    turn, ite_eq_right (by omega)] at hno
  exact (he.elim (d.path.ne (by omega) ha (by omega)) hno).elim

/-- The final vertices of runs dominate the head. Its contact must be
    the end of the first run, and this forces all earlier contacts. -/
theorem head_adj (d : Frame G w p n R S) (hj : 0 < j) (hn : j ≤ n)
    (hf : ∀ a, a ≤ j → p a ∉ S) : G.Adj (p 0) (p j) := by
  obtain ⟨x,hx,he⟩ := d.flip.dominate (rev_on.mpr (d.path.mem (Nat.zero_le _))) d.first
  obtain ⟨t,hjt,ht,rfl⟩ : ∃ t, j ≤ t ∧ t ≤ n ∧ p t = x := by
    rcases minus.mp hx with h | ⟨a,ha,hs,he'⟩
    · exact ⟨n,hn,le_rfl,h.symm⟩
    exact ⟨a,le_of_not_gt (fun h => hf (a+1) h hs),ha.le,he'⟩
  have et := he.resolve_left (d.path.ne (Nat.zero_le _) ht (by omega))
  have free := d.before ht (d.flip.start_in hx).2 et
  clear he hx
  induction t, hjt using Nat.le_induction with
  | base => exact et
  | succ t h ih =>
    exact ih (by omega) (d.step (by omega) ht free et)
      (fun a ha => free a (by omega))

/-- Any pair in the first run can be read as a head and a later vertex
    of that same run by turning just after the first of the pair. -/
theorem first_clique (d : Frame G w p n R S) (hij : i < j) (hn : j ≤ n)
    (hf : ∀ a, a ≤ j → p a ∉ S) : G.Adj (p i) (p j) := by
  have e := d.head_adj (Nat.zero_lt_succ i) (Nat.le_trans hij hn)
    (fun a ha => hf a (ha.trans hij))
  have free : ∀ a, a ≤ j → turn p (i+1) a ∉ S := by
    intro a ha
    unfold turn
    split <;> exact hf _ (by omega)
  have e' := (d.rotate (Nat.le_trans hij hn) e).head_adj (by omega) hn free
  rwa [turn, ite_eq_left (Nat.zero_lt_succ i), Nat.succ_sub_one, Nat.sub_zero,
    turn, ite_eq_right (by omega)] at e'

theorem no_three (d : Frame G w p n R S) : ¬HasThree G (ends G p n) := by
  have off : ∀ x ∈ ends G p n, x ∉ S := by
    intro x hx hs
    obtain ⟨z,hz,e⟩ := d.attach hs
    exact end_avoids d.path (d.missed _ hz) hx e
  rintro ⟨x,hx,y,hy,z,hz,ex,ez,hne,hno⟩
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hy
  obtain ⟨i,hi,rfl⟩ := hq.same.mpr (end_on hx)
  obtain ⟨j,hj,rfl⟩ := hq.same.mpr (end_on hz)
  have dq := d.reorder hq
  rcases lt_or_gt_of_ne (show i ≠ j from fun h => hne (congrArg q h)) with h | h
  · exact hno (dq.first_clique h hj (dq.before hj (off _ hz) ez))
  exact hno (dq.first_clique h hi (dq.before hi (off _ hx) ex.symm)).symm

end Extra.Frame

/-- An induced three-vertex path among reachable endpoints supplies an extra
    independent vertex beyond the usual one per run. Only the connected
    exterior set and its specified attachments are needed. -/
theorem extra_independent (hp : Long G w p n) (hR : (G.induce (R : Set V)).Connected)
    (ho : ∀ z ∈ R, ¬On p n z) (hh : ∀ s ∈ S, Hits G s R) (hon : ∀ s ∈ S, On p n s)
    (h3 : HasThree G (ends G p n)) :
    ∃ A : Finset V, A ⊆ block p 0 n \ S ∧ Stable G A ∧ S.card + 2 ≤ A.card := by
  by_contra! h
  refine Extra.Frame.no_three (R := R) (S := S) (w := w) ⟨hp,hR,ho,hh,hon,?_⟩ h3
  intro A ha hi
  have hsub : A ⊆ block p 0 n \ S := by
    intro x hx
    obtain ⟨⟨a,hb,rfl⟩,hs⟩ := ha x hx
    exact mem_sdiff.mpr ⟨block_mem (Nat.zero_le _) hb,hs⟩
  have := h A hsub hi
  omega

theorem Configuration.extra_independent (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (h3 : HasThree G (ends G p n)) :
    ∃ A : Finset V, A ⊆ block p 0 n \ S ∧ Stable G A ∧ S.card + 2 ≤ A.card :=
  Wow199.extra_independent hp d.connected d.missed d.hit d.onPath h3

theorem Configuration.extra_with (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (h3 : HasThree G (ends G p n))
    {J : Finset V} (hj : J ⊆ R) (hi : Stable G J) :
    ∃ B : Finset V, J ⊆ B ∧ Stable G B ∧ S.card + 2 + J.card ≤ B.card := by
  obtain ⟨A,ha,hA,hs⟩ := d.extra_independent hp h3
  have sub : A ⊆ Y := by
    intro x hx
    obtain ⟨hon,hout⟩ := mem_sdiff.mp (ha hx)
    rcases d.cover x with h | h | h
    · exact h
    · exact (hout h).elim
    exact (d.missed x h (block_on le_rfl hon)).elim
  have hd := (d.split.1.mono_left sub).mono_right hj
  refine ⟨A ∪ J, subset_union_right, ?_, ?_⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with hx' | hx' <;> rcases mem_union.mp hy with hy' | hy'
    · exact hA x hx' y hy' e
    · exact d.split.2 x (sub hx') y (hj hy') e
    · exact d.split.2 y (sub hy') x (hj hx') e.symm
    exact hi x hx' y hy' e
  rw [card_union_of_disjoint hd]
  exact Nat.add_le_add_right hs _

theorem Configuration.extra_global (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (h3 : HasThree G (ends G p n)) :
    ∃ B : Finset V, Stable G B ∧ k + 3 ≤ B.card := by
  have h : Stable G {u} := by
    intro x hx y hy e
    exact e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  obtain ⟨B,_,hi,hb⟩ := d.extra_with hp h3 (singleton_subset_iff.mpr d.outside) h
  rw [card_singleton] at hb
  exact ⟨B,hi,by have := d.wide; omega⟩

end Wow199

end

/- RowDistance -/
section
/- Compare two attachment rows by extending a tree containing both centres.
   In a maximum tree rooted at x, a vertex adjacent to y changes colour
   from its parent. Other vertices inherit the colour of their parent.
   One colour attaches to y alone and the other extends the given tree. -/

open SimpleGraph Finset WowRadius84

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {x y : V} {A B H R S Y I : Finset V} {k : ℕ}

private def RowSplit (G : SimpleGraph V) (y : V) (B A : Finset V) : Prop :=
  ∃ U T : Finset V, Disjoint U T ∧ U ∪ T = A ∧
    Sprout G (insert y U) ∧ Sprout G (B ∪ T)

private theorem split_row_tree (hB : Sprout G B) (hx : x ∈ B) (hy : y ∈ B)
    (hd : Disjoint A B)
    (hc : ∀ v ∈ A, ∀ z ∈ B, G.Adj v z → z = x ∨ z = y)
    (hA : K3.TreeOn G (insert x A)) : RowSplit G y B A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hn : A.Nonempty
    · have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hd h hx
      have ht : 1 < (insert x A).card := by
        rw [card_insert_of_notMem hxA]
        exact Nat.succ_lt_succ (card_pos.mpr hn)
      obtain ⟨v,hv,hvx,a,ha,e,only⟩ := K3.tree_leaf_ne hA ht x
      have hvA := (mem_insert.mp hv).resolve_left hvx
      have hvB : v ∉ B := Finset.disjoint_left.mp hd hvA
      have hnew : K3.TreeOn G (insert x (A.erase v)) := by
        have h := K3.tree_erase_leaf hA hv ha e only
        rwa [erase_insert_of_ne hvx.symm] at h
      obtain ⟨U,T,hdUT,he,hU,hT⟩ := ih (A.erase v) (erase_ssubset hvA)
        (hd.mono_left (erase_subset _ _))
        (fun w hw => hc w (mem_of_mem_erase hw)) hnew
      have hsubU : U ⊆ A.erase v := he ▸ subset_union_left
      have hsubT : T ⊆ A.erase v := he ▸ subset_union_right
      have hvU : v ∉ U := fun h => notMem_erase v A (hsubU h)
      have hvT : v ∉ T := fun h => notMem_erase v A (hsubT h)
      have huB : Disjoint U B := hd.mono_left (hsubU.trans (erase_subset _ _))
      have huBT := disjoint_union_right.mpr ⟨huB,hdUT⟩
      have haSet : a ∈ U ∨ a ∈ B ∪ T := by
        rcases mem_insert.mp ha with rfl | ha
        · exact .inr (mem_union_left _ hx)
        have hm : a ∈ U ∪ T := by rw [he]; exact mem_erase.mpr ⟨e.ne.symm,ha⟩
        exact (mem_union.mp hm).imp_right (mem_union_right _)
      have left (z : V) (hz : z ∈ insert y U) (ez : G.Adj v z) :
          z = y ∨ (z = a ∧ a ∈ U) := by
        rcases mem_insert.mp hz with hyz | hz
        · exact .inl hyz
        have hza := only z (mem_insert_of_mem (mem_of_mem_erase (hsubU hz))) ez
        exact .inr ⟨hza,hza ▸ hz⟩
      have right (z : V) (hz : z ∈ B ∪ T) (ez : G.Adj v z) :
          z = y ∨ (z = a ∧ a ∉ U) := by
        have aux (hza : z = a) : z = y ∨ (z = a ∧ a ∉ U) :=
          .inr ⟨hza,fun h => Finset.disjoint_left.mp huBT h (hza ▸ hz)⟩
        rcases mem_union.mp hz with hz | hz
        · rcases hc v hvA z hz ez with rfl | h
          · exact aux (only _ (mem_insert_self _ _) ez)
          exact .inl h
        exact aux (only z (mem_insert_of_mem (mem_of_mem_erase (hsubT hz))) ez)
      have addU (z : V) (hz : z ∈ insert y U) (ez : G.Adj v z)
          (hu : ∀ w ∈ insert y U, G.Adj v w → w = z) : RowSplit G y B A := by
        refine ⟨insert v U,T,disjoint_insert_left.mpr ⟨hvT,hdUT⟩,?_,?_,hT⟩
        · rw [insert_union,he,insert_erase hvA]
        rw [insert_comm]
        exact .grow hU v z (fun h => (mem_insert.mp h).elim
          (fun h' => hvB (h'.symm ▸ hy)) hvU) hz ez hu
      have addT (z : V) (hz : z ∈ B ∪ T) (ez : G.Adj v z)
          (hu : ∀ w ∈ B ∪ T, G.Adj v w → w = z) : RowSplit G y B A := by
        refine ⟨U,insert v T,disjoint_insert_right.mpr ⟨hvU,hdUT⟩,?_,hU,?_⟩
        · rw [union_insert,he,insert_erase hvA]
        rw [union_insert]
        exact .grow hT v z (notMem_union.mpr ⟨hvB,hvT⟩) hz ez hu
      by_cases hmark : G.Adj v y
      · by_cases hau : a ∈ U
        · exact addT y (mem_union_left _ hy) hmark
            (fun z hz ez => (right z hz ez).resolve_right (fun h => h.2 hau))
        exact addU y (mem_insert_self _ _) hmark
          (fun z hz ez => (left z hz ez).resolve_right (fun h => hau h.2))
      rcases haSet with hau | hat
      · exact addU a (mem_insert_of_mem hau) e
          (fun z hz ez => ((left z hz ez).resolve_left (fun h => hmark (h ▸ ez))).1)
      exact addT a hat e
        (fun z hz ez => ((right z hz ez).resolve_left (fun h => hmark (h ▸ ez))).1)
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,∅,by simp,by simp,.start y,by simpa using hB⟩

/-- A tree that sees H only through x and y can absorb at least the
    difference between their capacities, measured in vertices of H. -/
theorem row_distance_extension (hB : Sprout G B) (hx : x ∈ B) (hy : y ∈ B)
    (hd : Disjoint H B)
    (hc : ∀ v ∈ H, ∀ z ∈ B, G.Adj v z → z = x ∨ z = y) :
    ∃ T ⊆ H, Sprout G (B ∪ T) ∧ Nat.dist (capacity G x H) (capacity G y H) ≤ T.card := by
  have one {a b : V} (ha : a ∈ B) (hb : b ∈ B)
      (h : ∀ v ∈ H, ∀ z ∈ B, G.Adj v z → z = a ∨ z = b) :
      ∃ T ⊆ H, Sprout G (B ∪ T) ∧ capacity G a H - capacity G b H ≤ T.card := by
    obtain ⟨A,hAH,hA,he⟩ := capacity_witness G a H
    obtain ⟨U,T,hUT,hu,hU,hT⟩ := split_row_tree hB ha hb (hd.mono_left hAH)
      (fun v hv => h v (hAH hv)) hA.tree
    have hh : U ∪ T ⊆ H := hu ▸ hAH
    have hle := capacity_ge (subset_union_left.trans hh) hU
    rw [← hu,card_union_of_disjoint hUT] at he
    exact ⟨T,subset_union_right.trans hh,hT,by omega⟩
  rcases le_total (capacity G y H) (capacity G x H) with h | h
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact one hx hy hc
  rw [Nat.dist_eq_sub_of_le h]
  exact one hy hx (fun v hv z hz e => (hc v hv z hz e).symm)

/-- Each extension only uses vertices of its own piece. The other pieces
    therefore still meet the enlarged tree only at the two centres. -/
theorem row_distance_sum (ht : TreeBound G k) (F : Finset (Finset V))
    (hsep : ∀ H ∈ F, ∀ K ∈ F, H ≠ K → Apart G H K)
    (hB : Sprout G B) (hx : x ∈ B) (hy : y ∈ B)
    (hd : ∀ H ∈ F, Disjoint H B)
    (hc : ∀ H ∈ F, ∀ v ∈ H, ∀ z ∈ B, G.Adj v z → z = x ∨ z = y) :
    (∑ H ∈ F, Nat.dist (capacity G x H) (capacity G y H)) + B.card ≤ k + 2 := by
  induction F using Finset.induction_on generalizing B with
  | empty => simpa using ht B hB.tree
  | @insert H F hH ih =>
    have inc : ∀ K ∈ F, K ∈ insert H F := fun _ h => mem_insert_of_mem h
    have sep (K : Finset V) (hK : K ∈ F) : Apart G K H :=
      hsep K (inc _ hK) H (mem_insert_self _ _) (fun h => hH (h ▸ hK))
    have hdH := hd H (mem_insert_self _ _)
    obtain ⟨T,hsub,hT,hle⟩ := row_distance_extension hB hx hy hdH (hc H (mem_insert_self _ _))
    have bound := ih (fun K hK L hL => hsep K (inc _ hK) L (inc _ hL))
      hT (mem_union_left _ hx) (mem_union_left _ hy)
      (fun K hK => disjoint_union_right.mpr
        ⟨hd K (inc _ hK),(sep K hK).1.mono_right hsub⟩)
      (fun K hK v hv z hz e => hc K (inc _ hK) v hv z
        ((mem_union.mp hz).resolve_right (fun hzT => (sep K hK).2 v hv z (hsub hzT) e)) e)
    rw [card_union_of_disjoint (hdH.mono_left hsub).symm] at bound
    rw [sum_insert hH]
    omega

/-- All vertices of any induced tree joining x and y through the exterior
    count against the same bound as the differences of the two rows. -/
theorem Sides.row_distance_tree (d : Sides G R S Y I) (ht : TreeBound G k)
    (hx : x ∈ S) (hy : y ∈ S) (hB : Sprout G B) (hxb : x ∈ B) (hyb : y ∈ B)
    (hsub : B ⊆ insert x (insert y R)) :
    (∑ H ∈ pieces G Y, Nat.dist (capacity G x H) (capacity G y H)) + B.card ≤ k + 2 := by
  refine row_distance_sum ht _ (fun _ h _ h' e => (mem_pieces.mp h).apart (mem_pieces.mp h') e)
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

private theorem Sides.row_link (d : Sides G R S Y I) (ht : TreeBound G k)
    (hx : x ∈ S) (hy : y ∈ S) :
    G.Reachable x y ∧
    (∑ H ∈ pieces G Y, Nat.dist (capacity G x H) (capacity G y H)) + G.dist x y ≤ k + 1 := by
  have add {Z : Finset V} {v : V} (hz : (G.induce (Z : Set V)).Connected)
      (hv : Hits G v Z) : (G.induce (↑(insert v Z) : Set V)).Connected := by
    obtain ⟨u,hu,e⟩ := hv
    have h := connected_induce_union (Sprout.start (G := G) v).connected.preconnected
      hz.preconnected (show v ∈ (({v} : Finset V) : Set V) from mem_singleton_self _)
      (show u ∈ (Z : Set V) from hu) e
    rwa [← Finset.coe_union,singleton_union] at h
  let J := insert x (insert y R)
  have hJ : (G.induce (J : Set V)).Connected := by
    obtain ⟨u,hu,e⟩ := d.hit x hx
    exact add (add d.connected (d.hit y hy)) ⟨u,mem_insert_of_mem hu,e⟩
  let a : (J : Set V) := ⟨x,mem_insert_self _ _⟩
  let b : (J : Set V) := ⟨y,mem_insert_of_mem (mem_insert_self _ _)⟩
  let f := (Embedding.induce (G := G) (J : Set V)).toHom
  obtain ⟨p,hp⟩ := hJ.exists_walk_length_eq_dist a b
  obtain ⟨T,hT,ha,hb,he,_⟩ := shortest hJ p hp
  have sub : T.image Subtype.val ⊆ J := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact z.property
  have bound := d.row_distance_tree ht hx hy hT.lift
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) sub
  rw [card_image_of_injective _ Subtype.val_injective, he, hp] at bound
  have hle : G.dist x y ≤ (G.induce (J : Set V)).dist a b := f.dist_le (hJ a b)
  exact ⟨⟨p.map f⟩,by omega⟩

theorem Sides.row_distance_add_dist (d : Sides G R S Y I) (ht : TreeBound G k)
    (hx : x ∈ S) (hy : y ∈ S) :
    (∑ H ∈ pieces G Y, Nat.dist (capacity G x H) (capacity G y H)) + G.dist x y ≤ k + 1 :=
  (d.row_link ht hx hy).2

/-- The sum of absolute differences between two attachment rows is at most k. -/
theorem Sides.row_distance (d : Sides G R S Y I) (ht : TreeBound G k)
    (hx : x ∈ S) (hy : y ∈ S) :
    (∑ H ∈ pieces G Y, Nat.dist (capacity G x H) (capacity G y H)) ≤ k := by
  by_cases h : x = y
  · subst y
    simp
  obtain ⟨hr,hb⟩ := d.row_link ht hx hy
  have := hr.pos_dist_of_ne h
  omega

/-- Nonadjacent distinct centres require at least one additional vertex. -/
theorem Sides.row_distance_of_nonadj (d : Sides G R S Y I) (ht : TreeBound G k)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hn : ¬ G.Adj x y) :
    (∑ H ∈ pieces G Y, Nat.dist (capacity G x H) (capacity G y H)) + 1 ≤ k := by
  obtain ⟨hr,hb⟩ := d.row_link ht hx hy
  have := hr.one_lt_dist_of_ne_of_not_adj hne hn
  omega

end Wow199

end
