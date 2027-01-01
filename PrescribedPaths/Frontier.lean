import PrescribedPaths.Reduction
import PrescribedPaths.Beyond
import PrescribedPaths.Thin
import PrescribedPaths.Narrow

/- CrossClosePath -/
section
/- A closure step across an independent set. Reversing a single interval
   handles both orders of the two cut edges and also a cut at the end. -/

open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {p : ℕ → V} {n i j : ℕ} {w x y : V} {I : Finset V}

namespace Cross

omit [Fintype V] in
theorem exchange (hp : Line H p n) (hall : ∀ v, On p n v)
    (hij : i < j) (hj : j ≤ n)
    (old : ∀ a, a < n → a ≠ i → a ≠ j → G.Adj (p a) (p (a+1)))
    (left : G.Adj (p i) (p j))
    (right : j < n → G.Adj (p (i+1)) (p (j+1))) : Trace G := by
  let f := fun a => if i < a ∧ a ≤ j then i+j+1-a else a
  have bound : ∀ a, a ≤ n → f a ≤ n := by
    intro a ha
    unfold f
    split <;> omega
  have inv : ∀ a, f (f a) = a := by
    intro a
    unfold f
    split_ifs <;> omega
  have hq : Line G (fun a => p (f a)) n := by
    constructor
    · intro a b ha hb h
      have he := hp.inj (bound a ha) (bound b hb) h
      exact (inv a).symm.trans ((congrArg f he).trans (inv b))
    intro a ha
    simp only [f]
    split_ifs
    · rw [show i+j+1-a = i+j+1-(a+1)+1 by omega]
      exact (old _ (by omega) (by omega) (by omega)).symm
    · rw [show a = j by omega, show i+j+1-j = i+1 by omega]
      exact right (by omega)
    · rw [show a = i by omega, show i+j+1-(i+1) = j by omega]
      exact left
    exact old a ha (by omega) (by omega)
  apply hq.ham
  intro v
  obtain ⟨a,ha,rfl⟩ := hall v
  exact ⟨f a, bound a ha, congrArg p (inv a)⟩

omit [Fintype V] [DecidableEq V] in
theorem original (hp : Line (G ⊔ SimpleGraph.edge x y) p n) (hi : i < n)
    (ex : p i = x) (ey : p (i+1) = y) (hj : j < n) (hne : j ≠ i) :
    G.Adj (p j) (p (j+1)) := by
  rcases (sup_adj ..).mp (hp.adj j hj) with h | h
  · exact h
  rcases ((edge_adj ..).mp h).1 with ⟨h1,_⟩ | ⟨h1,h2⟩
  · exact (hne (hp.inj hj.le hi.le (h1.trans ex.symm))).elim
  have := hp.inj hj.le hi (h1.trans ey.symm)
  have := hp.inj hj hi.le (h2.trans ex.symm)
  omega

variable [DecidableRel G.Adj]

/-- If the last vertex does not see x, the successors of the old
    neighbours of x in I meet the old neighbourhood of y outside I. -/
theorem repair (hp : Long H w p n) (hall : ∀ v, On p n v)
    (hi : i < n) (old : ∀ a, a < n → a ≠ i → G.Adj (p a) (p (a+1)))
    (hI : Stable G I) (hx : p i ∉ I) (hy : p (i+1) ∈ I)
    (hs : (Iᶜ).card < (I.filter (G.Adj (p i))).card + G.degree (p (i+1))) :
    Trace G := by
  by_cases hlast : G.Adj (p i) (p n)
  · exact exchange hp.toLine hall hi le_rfl (fun a ha h _ => old a ha h)
      hlast (fun h => (lt_irrefl _ h).elim)
  let A := I.filter (G.Adj (p i))
  let B := Ahead p n A
  let C := G.neighborFinset (p (i+1))
  have hB : B.card = A.card :=
    hp.ahead_size (fun v _ => hall v) (fun h => hlast (mem_filter.mp h).2)
  have subB : B ⊆ Iᶜ := by
    intro v hv
    obtain ⟨j,hj,hz,rfl⟩ := ahead.mp hv
    have hzI := (mem_filter.mp hz).1
    have hne : j ≠ i := fun e => hx (e ▸ hzI)
    exact mem_compl.mpr fun hvI => hI _ hzI _ hvI (old j hj hne)
  have subC : C ⊆ Iᶜ := by
    intro v hv
    exact mem_compl.mpr fun hvI => hI _ hy _ hvI (Wow190.edge hv)
  have overlap : ¬Disjoint B C := by
    intro h
    have hle := pair_count subB subC h
    rw [hB, show C.card = G.degree (p (i+1)) from card_neighborFinset_eq_degree ..] at hle
    exact hs.not_ge hle
  obtain ⟨v,hv,hyv⟩ := Finset.not_disjoint_iff.mp overlap
  obtain ⟨j,hj,hz,rfl⟩ := ahead.mp hv
  obtain ⟨hzI,exz⟩ := mem_filter.mp hz
  have eyv := Wow190.edge hyv
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => hx (e.symm ▸ hzI)) with h | h
  · exact exchange hp.toLine hall h hj.le (fun a ha h' _ => old a ha h') exz (fun _ => eyv)
  exact exchange hp.toLine hall h hi.le (fun a ha _ h' => old a ha h') exz.symm
    (fun _ => eyv.symm)

theorem oriented (hp : Long (G ⊔ SimpleGraph.edge x y) w p n) (hall : ∀ v, On p n v)
    (hi : i < n) (ex : p i = x) (ey : p (i+1) = y)
    (hI : Stable G I) (hx : x ∉ I) (hy : y ∈ I)
    (hs : (Iᶜ).card < (I.filter (G.Adj x)).card + G.degree y) : Trace G := by
  refine repair hp hall hi (fun _ hj h => original hp.toLine hi ex ey hj h) hI
    (ex.symm ▸ hx) (ey.symm ▸ hy) ?_
  rwa [ex, ey]

end Cross

/-- Adding a missing edge across an independent set above the degree
    threshold preserves traceability in the reverse direction. -/
theorem trace_of_cross_edge [DecidableRel G.Adj] (hi : Stable G I)
    (hx : x ∉ I) (hy : y ∈ I) (_hxy : ¬G.Adj x y)
    (hs : (Iᶜ).card < (I.filter (G.Adj x)).card + G.degree y)
    (ht : Trace (G ⊔ SimpleGraph.edge x y)) : Trace G := by
  obtain ⟨p,n,hp⟩ := Long.exists_path (G ⊔ SimpleGraph.edge x y) x
  have hall := long_spans ht hp
  by_cases h : ∀ i, i < n → G.Adj (p i) (p (i+1))
  · exact (show Line G p n from ⟨hp.inj,h⟩).ham hall
  push Not at h
  obtain ⟨i,hin,hno⟩ := h
  have he := ((sup_adj ..).mp (hp.adj i hin)).resolve_left hno
  rcases ((edge_adj ..).mp he).1 with ⟨ex,ey⟩ | ⟨ey,ex⟩
  · exact Cross.oriented hp hall hin ex ey hi hx hy hs
  refine Cross.oriented hp.flip (fun v => rev_on.mpr (hall v))
    (show n-(i+1) < n by omega) ?_ ?_ hi hx hy hs
  · rwa [rev, Nat.sub_sub_self hin]
  rwa [rev, show n-(n-(i+1)+1) = i by omega]

end Wow199

end

/- CrossClose -/
section
open SimpleGraph Finset
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  {I : Finset V} {x y : V}

/-- Every missing cross edge satisfies the final degree bound. -/
def CrossClosed (F : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ [DecidableRel F.Adj], ∀ x ∉ I, ∀ y ∈ I, ¬F.Adj x y →
    (I.filter (F.Adj x)).card + F.degree y ≤ (Iᶜ).card

theorem CrossClosed.bound [DecidableRel F.Adj] (h : CrossClosed F I)
    (hx : x ∉ I) (hy : y ∈ I) (hxy : ¬F.Adj x y) :
    (I.filter (F.Adj x)).card + F.degree y ≤ (Iᶜ).card :=
  h x hx y hy hxy

/-- A finite sequence of allowed additions, each tested in the current graph. -/
inductive CrossSteps (G : SimpleGraph V) (I : Finset V) : SimpleGraph V → Prop where
  | base : CrossSteps G I G
  | add {F : SimpleGraph V} [DecidableRel F.Adj] {x y : V}
      (h : CrossSteps G I F) (hx : x ∉ I) (hy : y ∈ I) (hxy : ¬F.Adj x y)
      (hs : (Iᶜ).card < (I.filter (F.Adj x)).card + F.degree y) :
      CrossSteps G I (F ⊔ SimpleGraph.edge x y)

omit [Fintype V] [DecidableEq V] in
theorem stable_cross_edge (hi : Stable G I) (hx : x ∉ I) (y : V) :
    Stable (G ⊔ SimpleGraph.edge x y) I := by
  intro a ha b hb e
  rcases (sup_adj ..).mp e with e | e
  · exact hi a ha b hb e
  rcases ((edge_adj ..).mp e).1 with ⟨h,_⟩ | ⟨_,h⟩
  · exact hx (h ▸ ha)
  exact hx (h ▸ hb)

theorem CrossSteps.preserves (h : CrossSteps G I F) (hi : Stable G I) :
    G ≤ F ∧ Stable F I ∧ (Trace F → Trace G) := by
  induction h with
  | base => exact ⟨le_rfl,hi,id⟩
  | add _ hx hy hxy hs ih =>
    obtain ⟨hle,hI,ht⟩ := ih
    exact ⟨hle.trans le_sup_left, stable_cross_edge hI hx _,
      fun t => ht (trace_of_cross_edge hI hx hy hxy hs t)⟩

/-- A maximal graph among those reachable by the allowed steps is closed. -/
theorem cross_closure_steps (G : SimpleGraph V) (I : Finset V) :
    ∃ F : SimpleGraph V, CrossSteps G I F ∧ CrossClosed F I := by
  classical
  let C := univ.filter (CrossSteps G I)
  have hc : C.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,.base⟩⟩
  obtain ⟨F,hF,hmax⟩ := C.exists_maximal hc
  have steps : CrossSteps G I F := (mem_filter.mp hF).2
  refine ⟨F,steps,?_⟩
  intro inst x hx y hy hxy
  by_contra! hs
  have hlt := F.lt_sup_edge x y (fun he => hx (he.symm ▸ hy)) hxy
  have hnew : F ⊔ SimpleGraph.edge x y ∈ C :=
    mem_filter.mpr ⟨mem_univ _, steps.add hx hy hxy hs⟩
  exact hlt.not_ge (hmax hnew hlt.le)

theorem cross_closure (hi : Stable G I) (hn : ¬Trace G) :
    ∃ F : SimpleGraph V, G ≤ F ∧ ¬Trace F ∧ Stable F I ∧ CrossClosed F I := by
  obtain ⟨F,h,hc⟩ := cross_closure_steps G I
  obtain ⟨hle,hI,ht⟩ := h.preserves hi
  exact ⟨F,hle,mt ht hn,hI,hc⟩

end Wow199

end

/- Frontier -/
section
open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k n : ℕ} {w u : V} {p : ℕ → V} {R S Y I H : Finset V}

theorem trace_of_stability (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ A : Finset V, Stable G A → A.card ≤ k+2) : Trace G := by
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G w
  apply hp.toLine.ham
  intro u
  by_contra ho
  obtain ⟨_,_,_,_,_,d⟩ := necessary_piece hp ho hk hs ht
  obtain ⟨A,hA,hl⟩ := d.extra_global hp (end_three hc hk hs ht hp ho)
  have := ha A hA
  omega

/-- Counting restrictions on two rows are valid for all components.
    The original deficit and the weighted one need not be on the same component. -/
structure Frontier (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (p : ℕ → V) (n : ℕ) (R S Y I : Finset V) : Prop where
  narrow : ∃ T, Narrow G k S Y I T
  stronger : ∃ J : Finset V, J ⊆ block p 0 n \ S ∧ Stable G J ∧ S.card + 2 ≤ J.card
  large : ∀ J ⊆ R, Stable G J → ∃ B, J ⊆ B ∧ Stable G B ∧ S.card + 2 + J.card ≤ B.card
  closed : ∃ A : Finset V, Stable G A ∧ k+3 ≤ A.card ∧
    (∀ B : Finset V, Stable G B → B.card ≤ A.card) ∧
    ∃ F, G ≤ F ∧ ¬Trace F ∧ Stable F A ∧ CrossClosed F A
  spread : ∀ x ∈ S, ∀ y ∈ S, (∑ T ∈ pieces G Y,
    Nat.dist (capacity G x T) (capacity G y T)) + G.dist x y ≤ k + 1

theorem Configuration.frontier (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (h3 : HasThree G (ends G p n))
    (hk : 3 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) :
    Frontier G k p n R S Y I := by
  classical
  refine ⟨d.toSides.narrow hk hs ht d.wide,d.extra_independent hp h3,
    fun _ hj hi => d.extra_with hp h3 hj hi,?_,
    fun _ hx _ hy => d.toSides.row_distance_add_dist ht hx hy⟩
  have hn : ¬Trace G := fun h => d.missed u d.outside (long_spans h hp u)
  obtain ⟨J,hJ,hl⟩ := d.extra_global hp h3
  let M := univ.filter (Stable G)
  obtain ⟨A,hA,hm⟩ := M.exists_max_image Finset.card
    ⟨J,mem_filter.mpr ⟨mem_univ _,hJ⟩⟩
  have ha : Stable G A := (mem_filter.mp hA).2
  have hmax : ∀ B, Stable G B → B.card ≤ A.card :=
    fun B hb => hm B (mem_filter.mpr ⟨mem_univ _,hb⟩)
  exact ⟨A,ha,hl.trans (hmax J hJ),hmax,cross_closure ha hn⟩

def FrontierCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    2*k + 6 ≤ Fintype.card V → G.Connected → CutBound G k →
    TreeBound G k → ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2*k + 4 ≤ n+1 → ∀ R S Y I H, Configuration G p n k u R S Y I H →
    ∀ A B, Shadow G k A B → Frontier G k p n R S Y I → False

theorem to_frontier (ht : Frozen) : FrontierCase := by
  intro V _ _ _ G _ k hk hn hc hs h w p n u d he ht' hl R S Y I H hconf A B hsh _
  exact to_beyond ht V G k hk hn hc hs h w p n u d he ht' hl R S Y I H hconf A B hsh

theorem of_frontier (hb : FrontierCase) : Frozen := by
  apply of_beyond
  intro V _ _ _ G _ k hk hn hc hs h w p n u d he ht hl R S Y I H hconf A B hsh
  exact hb V G k hk hn hc hs h w p n u d he ht hl R S Y I H hconf A B hsh
    (hconf.frontier d.path ht (by omega) hs h)

theorem frontier_iff : Frozen ↔ FrontierCase := ⟨to_frontier,of_frontier⟩

end Wow199

end
