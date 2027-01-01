import PrescribedPaths.TallStage

/- Ledger -/
section
/- In each interval the real separator is at position zero. Every
   position from one to m lies in the active component. -/
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Budget

variable {V : Type} [DecidableEq V] {b : ℕ}

noncomputable def tags (G : SimpleGraph V) (C : Fin b → Finset V) (x : V) :
    Finset (Fin b) := by
  classical
  exact univ.filter fun j => Hits G x (C j)

omit [DecidableEq V] in
theorem mem_tags {G : SimpleGraph V} {C : Fin b → Finset V} {x : V} {i : Fin b} :
    i ∈ tags G C x ↔ Hits G x (C i) := by
  classical
  simp [tags]

noncomputable def demand (G : SimpleGraph V) (C : Fin b → Finset V) (x : V) :=
  (tags G C x).card

def Quota (G : SimpleGraph V) (k : ℕ) (S H : Finset V) : Prop :=
  ∀ A ⊆ H, A.Nonempty → k ≤ (piecesAt G A (S ∪ (H \ A))).card

def Classes (G : SimpleGraph V) (H : Finset V) (C : Fin b → Finset V) : Prop :=
  (∀ i, C i ⊆ H) ∧ (∀ i, (C i).Nonempty) ∧
  (∀ i j, i ≠ j → Apart G (C i) (C j))

structure Strip (G : SimpleGraph V) (H : Finset V) (C : Fin b → Finset V)
    (f : ℕ → V) (m : ℕ) (D : Finset ℕ) : Prop where
  path : Line G f m
  outside : f 0 ∉ H
  within : ∀ a, 0 < a → a ≤ m → f a ∈ H
  avoids : ∀ a, a ≤ m → ∀ i, f a ∉ C i
  unique : ∀ a, a ≤ m → ∀ c, c ≤ m → a ≠ c → Disjoint (tags G C (f a)) (tags G C (f c))
  short : ∀ a c, a + 2 < c → c ≤ m → ¬G.Adj (f a) (f c)
  single : ∀ a, a+2 ≤ m → G.Adj (f a) (f (a+2)) → demand G C (f (a+1)) ≤ 1
  slots : D ⊆ range m
  cost : ∀ a, a+2 ≤ m → G.Adj (f a) (f (a+2)) → a ∉ D ∧ a+1 ∉ D

structure Ledger (G : SimpleGraph V) (H S : Finset V) (b : ℕ) where
  C : Fin b → Finset V
  f : Fin b → ℕ → V
  m : Fin b → ℕ
  D : Fin b → Finset ℕ
  discarded : Fin b → Finset V
  classes : Classes G H C
  strips : ∀ i, Strip G H C (f i) (m i) (D i)
  real : ∀ i, 0 < m i → f i 0 ∈ S
  inj : Function.Injective (fun i => f i 0)
  cover : ∀ v ∈ H, (∃ j, v ∈ C j ∪ discarded j) ∨ ∃ i, ∃ a ∈ Icc 1 (m i), f i a = v
  apart : ∀ i j, i ≠ j → Apart G (C i) (discarded j)
  account : (∑ j, (discarded j).card) ≤ ∑ i, (D i).card

end Wow199.Budget

end

/- Ribbon -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Budget

variable {V : Type} [DecidableEq V] {b : ℕ}
def Full (G : SimpleGraph V) (x : V) (B : Finset V) : Prop := ∀ y ∈ B, G.Adj x y

/-- The positions on each remaining interval are numbered backwards
    from the separator. The rank order starts with the next run. -/
structure Ribbon (G : SimpleGraph V) (H S : Finset V) (b : ℕ) where
  B : Fin b → Finset V
  f : Fin b → ℕ → V
  m : Fin b → ℕ
  rank : Fin b → Fin b → ℕ
  classes : Classes G H B
  path : ∀ i, Line G (f i) (m i)
  outside : ∀ i, f i 0 ∉ H
  within : ∀ i a, 0 < a → a ≤ m i → f i a ∈ H
  avoids : ∀ i a, a ≤ m i → ∀ j, f i a ∉ B j
  real : ∀ i, 0 < m i → f i 0 ∈ S
  inj : Function.Injective (fun i => f i 0)
  cover : ∀ v ∈ H, (∃ j, v ∈ B j) ∨ ∃ i, ∃ a ∈ Icc 1 (m i), f i a = v
  dom : ∀ i a, 0 < a → a ≤ m i → ∃ j, Full G (f i a) (B j)
  ranks : ∀ i, Function.Injective (rank i)
  mono : ∀ i a, a < m i → ∀ j h, Hits G (f i a) (B j) →
    Hits G (f i (a+1)) (B h) → rank i j ≤ rank i h
  shared : ∀ i a, a < m i → ∀ j, ∀ x ∈ B j, ∀ y ∈ B j,
    G.Adj (f i a) x → G.Adj (f i (a+1)) y → x = y
  survives : ∀ j, ∃ x ∈ B j, ∀ i a, a < m i →
    G.Adj (f i a) x → ¬G.Adj (f i (a+1)) x
  distant : ∀ i a c, a+2 < c → c ≤ m i → G.Adj (f i a) (f i c) →
    ∀ j h, Full G (f i (a+1)) (B j) → Full G (f i (c-1)) (B h) → j = h
  near : ∀ i a, a+2 ≤ m i → G.Adj (f i a) (f i (a+2)) →
    ∀ j h, Hits G (f i (a+1)) (B j) → Hits G (f i (a+1)) (B h) → j = h

end Wow199.Budget

end

/- PruneRibbon -/
section
/- Delete a vertex whenever it touches consecutive points of a strip.
   The rank order separates the surviving tags, even across a long interval.
   Each deleted vertex has a distinct witness edge. Neither of the edges
   incident to the middle of a two-step shortcut can be a witness. -/

open SimpleGraph Finset
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {b : ℕ} {G : SimpleGraph V} {H S : Finset V}

namespace Ribbon
variable {i j h : Fin b} {a c : ℕ} {x y : V}

private def Both (r : Ribbon G H S b) (i : Fin b) (a : ℕ) (x : V) : Prop :=
  G.Adj (r.f i a) x ∧ G.Adj (r.f i (a+1)) x

private noncomputable def removed (r : Ribbon G H S b) (j : Fin b) : Finset V := by
  classical
  exact (r.B j).filter fun x => ∃ i a, a < r.m i ∧ r.Both i a x

private noncomputable def rest (r : Ribbon G H S b) (j : Fin b) : Finset V :=
  r.B j \ r.removed j

private noncomputable def marked (r : Ribbon G H S b) (i : Fin b) : Finset ℕ := by
  classical
  exact (range (r.m i)).filter fun a => ∃ j, ∃ x ∈ r.B j, r.Both i a x

omit [DecidableEq V] in
private theorem rem_iff (r : Ribbon G H S b) :
    x ∈ r.removed j ↔ x ∈ r.B j ∧ ∃ i a, a < r.m i ∧ r.Both i a x := by
  classical
  rw [removed,mem_filter]

omit [DecidableEq V] in
private theorem mark_iff (r : Ribbon G H S b) :
    a ∈ r.marked i ↔ a < r.m i ∧ ∃ j, ∃ x ∈ r.B j, r.Both i a x := by
  classical
  rw [marked,mem_filter,mem_range]

private theorem rest_sub (r : Ribbon G H S b) (j : Fin b) : r.rest j ⊆ r.B j :=
  sdiff_subset

private theorem rest_nonempty (r : Ribbon G H S b) (j : Fin b) : (r.rest j).Nonempty := by
  obtain ⟨x,hx,free⟩ := r.survives j
  refine ⟨x,mem_sdiff.mpr ⟨hx,?_⟩⟩
  intro hr
  obtain ⟨i,a,ha,e,f⟩ := (r.rem_iff.mp hr).2
  exact free i a ha e f

private theorem hits_orig (r : Ribbon G H S b) (e : Hits G y (r.rest j)) :
    Hits G y (r.B j) := by
  obtain ⟨x,hx,ex⟩ := e
  exact ⟨x,r.rest_sub j hx,ex⟩

private theorem full_hits (r : Ribbon G H S b) (h : Full G y (r.B j)) :
    Hits G y (r.rest j) := by
  obtain ⟨x,hx⟩ := r.rest_nonempty j
  exact ⟨x,hx,h x (r.rest_sub j hx)⟩

private theorem rank_le (r : Ribbon G H S b) (hac : a < c) (hc : c ≤ r.m i)
    (e : Hits G (r.f i a) (r.B j)) (f : Hits G (r.f i c) (r.B h)) :
    r.rank i j ≤ r.rank i h := by
  change a+1 ≤ c at hac
  induction c, hac using Nat.le_induction generalizing h with
  | base => exact r.mono i a hc j h e f
  | succ k hk ih =>
    obtain ⟨l,hl⟩ := r.dom i k (by omega) (by omega)
    have mid := r.hits_orig (r.full_hits hl)
    exact (ih (by omega) mid).trans (r.mono i k hc l h mid f)

/-- A surviving point at the first position rules out its entire original
    class at any later position. -/
private theorem separate (r : Ribbon G H S b) (hac : a < c) (hc : c ≤ r.m i)
    (e : Hits G (r.f i a) (r.rest j)) (f : Hits G (r.f i c) (r.B j)) : False := by
  have next : Hits G (r.f i (a+1)) (r.B j) := by
    rcases eq_or_lt_of_le (show a+1 ≤ c from hac) with he | hlt
    · rwa [he]
    obtain ⟨l,hl⟩ := r.dom i (a+1) (by omega) (by omega)
    have hm := r.hits_orig (r.full_hits hl)
    have h₁ := r.mono i a (by omega) j l (r.hits_orig e) hm
    have h₂ := r.rank_le hlt hc hm f
    exact (r.ranks i (le_antisymm h₁ h₂)).symm ▸ hm
  obtain ⟨x,hx,ex⟩ := e
  obtain ⟨y,hy,ey⟩ := next
  have hxB := r.rest_sub j hx
  have eq := r.shared i a (by omega) j x hxB y hy ex ey
  exact (mem_sdiff.mp hx).2 (r.rem_iff.mpr ⟨hxB,i,a,by omega,ex,eq.symm ▸ ey⟩)

private theorem unique_tag (r : Ribbon G H S b) (ha : a ≤ r.m i) (hc : c ≤ r.m i)
    (hne : a ≠ c) : Disjoint (tags G r.rest (r.f i a)) (tags G r.rest (r.f i c)) := by
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  rcases lt_or_gt_of_ne hne with h | h
  · exact r.separate h hc (mem_tags.mp hj) (r.hits_orig (mem_tags.mp hj'))
  exact r.separate h ha (mem_tags.mp hj') (r.hits_orig (mem_tags.mp hj))

private theorem no_long_chord (r : Ribbon G H S b) (hac : a + 2 < c)
    (hc : c ≤ r.m i) : ¬ G.Adj (r.f i a) (r.f i c) := by
  intro edge
  obtain ⟨j,hj⟩ := r.dom i (a+1) (by omega) (by omega)
  obtain ⟨l,hl⟩ := r.dom i (c-1) (by omega) (by omega)
  obtain rfl := r.distant i a c hac hc edge j l hj hl
  exact r.separate (by omega : a+1 < c-1) (by omega) (r.full_hits hj)
    (r.hits_orig (r.full_hits hl))

private theorem clear_edges (r : Ribbon G H S b) (ha : a+2 ≤ r.m i)
    (edge : G.Adj (r.f i a) (r.f i (a+2))) : a ∉ r.marked i ∧ a+1 ∉ r.marked i := by
  have mid (j : Fin b) (hj : Hits G (r.f i (a+1)) (r.B j)) :
      Hits G (r.f i (a+1)) (r.rest j) := by
    obtain ⟨l,hl⟩ := r.dom i (a+1) (by omega) (by omega)
    have hm := r.full_hits hl
    have he := r.near i a ha edge j l hj (r.hits_orig hm)
    exact he.symm ▸ hm
  constructor
  · intro h
    obtain ⟨hlt,j,x,hx,ex,ex'⟩ := r.mark_iff.mp h
    obtain ⟨y,hy,ey⟩ := mid j ⟨x,hx,ex'⟩
    obtain rfl := r.shared i a hlt j x hx y (r.rest_sub j hy) ex ey
    exact (mem_sdiff.mp hy).2 (r.rem_iff.mpr ⟨hx,i,a,hlt,ex,ex'⟩)
  intro h
  obtain ⟨hlt,j,x,hx,ex,ex'⟩ := r.mark_iff.mp h
  exact r.separate (Nat.lt_succ_self (a+1)) ha (mid j ⟨x,hx,ex⟩) ⟨x,hx,ex'⟩

private theorem strip (r : Ribbon G H S b) (i : Fin b) :
    Strip G H r.rest (r.f i) (r.m i) (r.marked i) := by
  refine ⟨r.path i,r.outside i,r.within i,
    fun a ha j hx => r.avoids i a ha j (r.rest_sub j hx),
    fun _ ha _ hc hne => r.unique_tag ha hc hne,
    fun _ _ h hc => r.no_long_chord h hc,?_,
    fun _ h => mem_range.mpr (r.mark_iff.mp h).1,fun _ ha h => r.clear_edges ha h⟩
  intro a ha edge
  apply card_le_one.mpr
  intro j hj l hl
  exact r.near i a ha edge j l (r.hits_orig (mem_tags.mp hj)) (r.hits_orig (mem_tags.mp hl))

omit [DecidableEq V] in
/-- Two deletions witnessed by the same edge have equal class and vertex.
    The first assertion uses both orders of the contacts on that edge. -/
private theorem witness_unique (r : Ribbon G H S b) (ha : a < r.m i)
    (hx : x ∈ r.B j) (hy : y ∈ r.B h) (he : r.Both i a x) (hf : r.Both i a y) :
    j = h ∧ x = y := by
  have h₁ := r.mono i a ha j h ⟨x,hx,he.1⟩ ⟨y,hy,hf.2⟩
  have h₂ := r.mono i a ha h j ⟨y,hy,hf.1⟩ ⟨x,hx,he.2⟩
  obtain rfl := r.ranks i (le_antisymm h₁ h₂)
  exact ⟨rfl,r.shared i a ha j x hx y hy he.1 hf.2⟩

omit [DecidableEq V] in
private theorem account (r : Ribbon G H S b) :
    (∑ j, (r.removed j).card) ≤ ∑ i, (r.marked i).card := by
  classical
  let P : Finset (Σ _ : Fin b, V) := univ.sigma r.removed
  let E : Finset (Σ _ : Fin b, ℕ) := univ.sigma r.marked
  have pick (u : ↥P) : ∃ z : ↥E, u.val.2 ∈ r.B u.val.1 ∧ r.Both z.val.1 z.val.2 u.val.2 := by
    obtain ⟨hx,i,a,ha,he⟩ := r.rem_iff.mp (mem_sigma.mp u.property).2
    exact ⟨⟨⟨i,a⟩,mem_sigma.mpr ⟨mem_univ _,
      r.mark_iff.mpr ⟨ha,u.val.1,u.val.2,hx,he⟩⟩⟩,hx,he⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro u v e
    have hu := hf u
    have hv := hf v
    rw [← e] at hv
    have ha := (r.mark_iff.mp (mem_sigma.mp (f u).property).2).1
    obtain ⟨h₁,h₂⟩ := r.witness_unique ha hu.1 hv.1 hu.2 hv.2
    exact Subtype.ext (Sigma.ext h₁ (heq_of_eq h₂))
  have bound := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_coe,P,E,card_sigma] using bound

theorem ledger_labeled (r : Ribbon G H S b) : ∃ l : Ledger G H S b, l.f = r.f ∧ ∀ i, l.C i ⊆ r.B i := by
  have apart {i j : Fin b} (hne : i ≠ j) {A B : Finset V}
      (ha : A ⊆ r.B i) (hb : B ⊆ r.B j) : Apart G A B := by
    have h := r.classes.2.2 _ _ hne
    exact ⟨h.1.mono ha hb,fun _ hx _ hy => h.2 _ (ha hx) _ (hb hy)⟩
  have hc : Classes G H r.rest :=
    ⟨fun j => (r.rest_sub j).trans (r.classes.1 j),r.rest_nonempty,
      fun i j h => apart h (r.rest_sub i) (r.rest_sub j)⟩
  refine ⟨⟨r.rest,r.f,r.m,r.marked,r.removed,hc,r.strip,r.real,r.inj,?_,
    fun i j h => apart h (r.rest_sub i) (fun _ hv => (r.rem_iff.mp hv).1),r.account⟩,rfl,r.rest_sub⟩
  intro v hv
  rcases r.cover v hv with ⟨j,hj⟩ | h
  · left
    refine ⟨j,?_⟩
    by_cases hr : v ∈ r.removed j
    · exact mem_union_right _ hr
    exact mem_union_left _ (mem_sdiff.mpr ⟨hj,hr⟩)
  exact .inr h

theorem ledger_with (r : Ribbon G H S b) : ∃ l : Ledger G H S b, l.f = r.f := by
  obtain ⟨l,h,_⟩ := r.ledger_labeled
  exact ⟨l,h⟩

theorem ledger (r : Ribbon G H S b) : Nonempty (Ledger G H S b) := by
  obtain ⟨l,_⟩ := r.ledger_with
  exact ⟨l⟩

end Ribbon
end Wow199.Budget

end

/- PayStrip -/
section
/- Shorten a strip from its right endpoint. When a two-step chord is
   available, the skipped vertex costs at most one label and neither
   skipped edge is charged. The remaining vertices form an induced
   path to which all remaining labels can be attached simultaneously. -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Budget

variable {V : Type} [DecidableEq V] {b m : ℕ} {G : SimpleGraph V}
  {H : Finset V} {C : Fin b → Finset V} {f : ℕ → V} {D : Finset ℕ}

namespace Strip

omit [DecidableEq V] in
/-- Select a predecessor having the only contact with the terminal
    among the retained indices. The new cost is at most one. -/
private theorem previous (h : Strip G H C f m D) (n : ℕ) (hn : n + 1 ≤ m) :
    ∃ a ≤ n, G.Adj (f a) (f (n+1)) ∧
      (∀ i ≤ a, G.Adj (f i) (f (n+1)) → i = a) ∧
      (D ∩ range (n+1)).card + (∑ j ∈ range (n+1), demand G C (f j)) ≤
        (D ∩ range a).card + (∑ j ∈ range (a+1), demand G C (f j)) + 1 := by
  by_cases bypass : ∃ a, n = a+1 ∧ G.Adj (f a) (f (a+2))
  · obtain ⟨a,rfl,e⟩ := bypass
    refine ⟨a,by omega,e,?_,?_⟩
    · intro i hi ei
      by_contra hne
      exact h.short i (a+2) (by omega) hn ei
    obtain ⟨h₁,h₂⟩ := h.cost a hn e
    have he : D ∩ range (a+1+1) = D ∩ range a := by
      ext j
      simp only [mem_inter,mem_range]
      constructor
      · rintro ⟨hj,hj'⟩
        have hj₁ : j ≠ a := fun h => h₁ (h ▸ hj)
        have hj₂ : j ≠ a+1 := fun h => h₂ (h ▸ hj)
        exact ⟨hj,by omega⟩
      rintro ⟨hj,hj'⟩
      exact ⟨hj,by omega⟩
    rw [he,sum_range_succ]
    have := h.single a hn e
    omega
  refine ⟨n,le_rfl,h.path.adj n hn,?_,?_⟩
  · intro i hi ei
    by_contra hne
    have hle : n+1 ≤ i+2 := le_of_not_gt fun hlt => h.short i (n+1) hlt hn ei
    have he : n = i+1 := by omega
    exact bypass ⟨i,he,by rwa [he] at ei⟩
  have hs : D ∩ range (n+1) ⊆ insert n (D ∩ range n) := by
    intro i hi
    obtain ⟨hiD,hi'⟩ := mem_inter.mp hi
    have := mem_range.mp hi'
    by_cases he : i = n
    · exact mem_insert.mpr (.inl he)
    exact mem_insert_of_mem (mem_inter.mpr ⟨hiD,mem_range.mpr (by omega)⟩)
  have := (card_le_card hs).trans (card_insert_le ..)
  omega

/-- P is the set of retained indices, including both endpoints. Every
    index contributes its vertex and all the labels at that vertex. -/
theorem spine (h : Strip G H C f m D) (n : ℕ) (hn : n ≤ m) :
    ∃ P : Finset ℕ, 0 ∈ P ∧ n ∈ P ∧ (∀ a ∈ P, a ≤ n) ∧ Sprout G (P.image f) ∧
      (D ∩ range n).card + (∑ a ∈ range (n+1), demand G C (f a)) + 1 ≤
        P.card + ∑ a ∈ P, demand G C (f a) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨{0},by simp,by simp,by simp,?_,?_⟩
      · rw [image_singleton]
        exact .start _
      simp [Nat.add_comm]
    | succ n =>
      obtain ⟨a,ha,e,honly,hcost⟩ := h.previous n hn
      obtain ⟨P,h0,haP,hP,hT,hpay⟩ := ih a (by omega) (by omega)
      have hnP : n+1 ∉ P := fun hm => (by have := hP _ hm; omega)
      refine ⟨insert (n+1) P,mem_insert_of_mem h0,mem_insert_self ..,?_,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact le_rfl
        have := hP _ hi
        omega
      · rw [image_insert]
        refine .grow hT _ (f a) ?_ (mem_image_of_mem _ haP) e.symm ?_
        · intro hm
          obtain ⟨i,hi,he⟩ := mem_image.mp hm
          have hie := h.path.inj ((hP i hi).trans (by omega)) hn he
          exact hnP (hie ▸ hi)
        intro v hv ev
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        exact congrArg f (honly i (hP i hi) ev.symm)
      rw [sum_range_succ,card_insert_of_notMem hnP,sum_insert hnP]
      omega

/-- Distinct retained indices cannot claim the same label. A single
    representative per label therefore sees only its own path vertex. -/
private theorem attach (h : Strip G H C f m D) (hc : Classes G H C)
    {P : Finset ℕ} (h0 : 0 ∈ P) (hP : ∀ a ∈ P, a ≤ m) (ht : Sprout G (P.image f)) :
    P.card + (∑ a ∈ P, demand G C (f a)) ≤ capacity G (f 0) H + 1 := by
  let L := P.biUnion fun a => tags G C (f a)
  have hL : L.card = ∑ a ∈ P, demand G C (f a) := by
    apply card_biUnion
    intro a ha c hc' hne
    exact h.unique a (hP _ ha) c (hP _ hc') hne
  have pick : ∀ i : Fin b, ∃ x : V, i ∈ L → x ∈ C i ∧ ∃ a ∈ P, G.Adj (f a) x := by
    intro i
    by_cases hi : i ∈ L
    · obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hi
      obtain ⟨x,hx,e⟩ := mem_tags.mp hj
      exact ⟨x,fun _ => ⟨hx,a,ha,e⟩⟩
    exact ⟨f 0,fun h => (hi h).elim⟩
  choose r hr using pick
  have hinj : Set.InjOn r (L : Set (Fin b)) := by
    intro i hi j hj he
    by_contra hne
    exact Finset.disjoint_left.mp (hc.2.2 i j hne).1 (hr i hi).1 (he.symm ▸ (hr j hj).1)
  have hd : Disjoint (P.image f) (L.image r) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨i,hi,he⟩ := mem_image.mp hv'
    exact h.avoids a (hP a ha) i (he ▸ (hr i hi).1)
  have htree : Sprout G (P.image f ∪ L.image r) := by
    apply add_leaves ht _ hd
    · intro x hx y hy e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have hne : i ≠ j := fun eq => e.ne (congrArg r eq)
      exact (hc.2.2 i j hne).2 _ (hr i hi).1 _ (hr j hj).1 e
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hxC,a,ha,e⟩ := hr i hi
    refine ⟨f a,⟨mem_image_of_mem _ ha,e.symm⟩,?_⟩
    rintro v ⟨hv,ev⟩
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hv
    apply congrArg f
    by_contra hne
    exact Finset.disjoint_left.mp (h.unique c (hP _ hc') a (hP _ ha) hne)
      (mem_tags.mpr ⟨_,hxC,ev.symm⟩) (mem_tags.mpr ⟨_,hxC,e⟩)
  have hroot : f 0 ∈ P.image f ∪ L.image r := mem_union_left _ (mem_image_of_mem _ h0)
  have hsub : (P.image f ∪ L.image r).erase (f 0) ⊆ H := by
    intro v hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      exact h.within a (Nat.pos_of_ne_zero (fun e => hne (congrArg f e))) (hP _ ha)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hc.1 i (hr i hi).1
  have hcap := capacity_ge (s := f 0) hsub (by rwa [insert_erase hroot])
  have hf : Set.InjOn f (P : Set ℕ) := fun _ ha _ hc' =>
    h.path.inj (hP _ ha) (hP _ hc')
  have hcount := card_erase_add_one hroot
  rw [card_union_of_disjoint hd,card_image_of_injOn hf,card_image_of_injOn hinj,hL] at hcount
  omega

/-- The full label demand and all charged edges fit into the capacity
    of the real separator vertex at position zero. -/
theorem pay (h : Strip G H C f m D) (hc : Classes G H C) :
    demand G C (f 0) + D.card + (∑ a ∈ Icc 1 m, demand G C (f a)) ≤
      capacity G (f 0) H := by
  obtain ⟨P,h0,_,hP,ht,hpay⟩ := h.spine m le_rfl
  have hcap := h.attach hc h0 hP ht
  have he : range (m+1) = insert 0 (Icc 1 m) := by
    ext a
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [inter_eq_left.mpr h.slots,he,sum_insert (by simp)] at hpay
  omega

end Strip
end Wow199.Budget

end

/- PayLedger -/
section
/- Count each class boundary in two ways. The discarded vertices can
   contribute only to their own class. Every remaining interior contact
   is charged to an occurrence on a strip with a real initial point. -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Budget

variable {V : Type} [DecidableEq V] {k b : ℕ} {G : SimpleGraph V}
  {H S : Finset V} {C : Fin b → Finset V}

/-- At an exterior point, one representative from each class met gives
    independent leaves. -/
theorem Classes.leaves (h : Classes G H C) {s : V} (hs : s ∉ H) :
    demand G C s ≤ capacity G s H := by
  have pick (j : Fin b) : ∃ v ∈ C j, j ∈ tags G C s → G.Adj s v := by
    by_cases hj : j ∈ tags G C s
    · obtain ⟨v,hv,ha⟩ := mem_tags.mp hj
      exact ⟨v,hv,fun _ => ha⟩
    obtain ⟨v,hv⟩ := h.2.1 j
    exact ⟨v,hv,fun ht => (hj ht).elim⟩
  choose f hf ha using pick
  let L := (tags G C s).image f
  have inj : Function.Injective f := by
    intro i j e
    by_contra hne
    exact Finset.disjoint_left.mp (h.2.2 i j hne).1 (hf i) (e.symm ▸ hf j)
  have sub : L ⊆ H := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact h.1 i (hf i)
  have stab : Stable G L := by
    intro v hv w hw e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact (h.2.2 i j (fun h => e.ne (congrArg f h))).2 _ (hf i) _ (hf j) e
  have ht : Sprout G ({s} ∪ L) := by
    apply add_leaves (.start s) L (disjoint_singleton_left.mpr (fun h => hs (sub h))) stab
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact ⟨s,⟨mem_singleton_self _,(ha i hi).symm⟩,fun _ h => mem_singleton.mp h.1⟩
  rw [singleton_union] at ht
  rw [demand,← card_image_of_injective _ inj]
  exact capacity_ge sub ht

namespace Ledger

theorem boundary_count (l : Ledger G H S b) (j : Fin b) :
    (piecesAt G (l.C j) (S ∪ (H \ l.C j))).card ≤ (piecesAt G (l.C j) S).card + (l.discarded j).card +
      ∑ i, ((Icc 1 (l.m i)).filter (fun a => j ∈ tags G l.C (l.f i a))).card := by
  let P (i : Fin b) := (Icc 1 (l.m i)).filter (fun a => j ∈ tags G l.C (l.f i a))
  have hs : piecesAt G (l.C j) (S ∪ (H \ l.C j)) ⊆
      (piecesAt G (l.C j) S ∪ l.discarded j) ∪ univ.biUnion (fun i => (P i).image (l.f i)) := by
    intro v hv
    obtain ⟨hmem,hh⟩ := mem_piecesAt.mp hv
    rcases mem_union.mp hmem with hs | hH
    · exact mem_union_left _ (mem_union_left _ (mem_piecesAt.mpr ⟨hs,hh⟩))
    obtain ⟨hH,hout⟩ := mem_sdiff.mp hH
    rcases l.cover _ hH with ⟨i,hi⟩ | ⟨i,a,ha,rfl⟩
    · by_cases hji : j = i
      · subst i
        exact mem_union_left _ (mem_union_right _ ((mem_union.mp hi).resolve_left hout))
      obtain ⟨w,hw,e⟩ := hh
      rcases mem_union.mp hi with hc | hd
      · exact ((l.classes.2.2 j i hji).2 _ hw _ hc e.symm).elim
      exact ((l.apart j i hji).2 _ hw _ hd e.symm).elim
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,mem_tags.mpr hh⟩,rfl⟩⟩)
  refine (card_le_card hs).trans ?_
  exact (card_union_le ..).trans (Nat.add_le_add (card_union_le ..)
    (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))))

theorem boundary (l : Ledger G H S b) (hq : Quota G k S H) (j : Fin b) :
    k ≤ (piecesAt G (l.C j) S).card + (l.discarded j).card +
      ∑ i, ((Icc 1 (l.m i)).filter (fun a => j ∈ tags G l.C (l.f i a))).card :=
  (hq _ (l.classes.1 j) (l.classes.2.1 j)).trans (l.boundary_count j)

theorem column_sum (l : Ledger G H S b) (i : Fin b) :
    (∑ j, ((Icc 1 (l.m i)).filter (fun a => j ∈ tags G l.C (l.f i a))).card) =
      ∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a) := by
  refine Eq.trans (b := ∑ a ∈ Icc 1 (l.m i),
      (univ.filter (fun j => j ∈ tags G l.C (l.f i a))).card) ?_ ?_
  · exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun j a => j ∈ tags G l.C (l.f i a)) (s := univ) (t := Icc 1 (l.m i))
  apply sum_congr rfl
  intro a _
  rw [filter_mem_eq_of_subset (subset_univ _)]
  rfl

private theorem charged (l : Ledger G H S b) (hq : Quota G k S H) :
    k*b ≤ (∑ s ∈ S, demand G l.C s) +
      ∑ i, ((l.D i).card + ∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a)) := by
  classical
  have rows : (∑ j, (piecesAt G (l.C j) S).card) = ∑ s ∈ S, demand G l.C s :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun j s => Hits G s (l.C j)) (s := univ) (t := S)
  have total := sum_le_sum (s := univ) (fun j _ => l.boundary hq j)
  rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.mul_comm b,
    sum_add_distrib,sum_add_distrib,rows,sum_comm] at total
  simp_rw [l.column_sum] at total
  rw [sum_add_distrib]
  have := l.account
  omega

theorem surplus_on (l : Ledger G H S b) (A : Finset V)
    (keep : ∀ i, 0 < l.m i → l.f i 0 ∈ A)
    (hpay : ∀ i, demand G l.C (l.f i 0) + (l.D i).card +
      (∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a)) ≤ capacity G (l.f i 0) H) :
    (∑ i, ((l.D i).card + ∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a))) ≤
      ∑ s ∈ A, (capacity G s H - demand G l.C s) := by
  let I := univ.filter (fun i => 0 < l.m i)
  let f := fun i => l.f i 0
  let B := fun s => capacity G s H - demand G l.C s
  have sub : I.image f ⊆ A := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact keep _ (mem_filter.mp hi).2
  calc
    _ = ∑ i ∈ I, ((l.D i).card + ∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a)) := by
      symm
      apply sum_subset (filter_subset ..)
      intro i hi ho
      have hm : l.m i = 0 := Nat.eq_zero_of_not_pos (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
      have hd : l.D i = ∅ := by
        have := (l.strips i).slots
        rwa [hm,range_zero,subset_empty] at this
      simp [hd,hm]
    _ ≤ ∑ i ∈ I, B (f i) := by
      apply sum_le_sum
      intro i _
      have := hpay i
      dsimp only [B,f]
      omega
    _ = ∑ s ∈ I.image f, B s := (sum_image l.inj.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset sub

/-- The payments of the nonempty strips, combined with one leaf per
    class at every real separator, suffice for all class boundaries. -/
theorem paid (l : Ledger G H S b) (hq : Quota G k S H) (hs : Disjoint S H)
    (hpay : ∀ i, demand G l.C (l.f i 0) + (l.D i).card +
      (∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a)) ≤ capacity G (l.f i 0) H) :
    k*b ≤ loadAt G S H := by
  refine (l.charged hq).trans ((Nat.add_le_add_left (l.surplus_on S l.real hpay) _).trans ?_)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s h
  exact (Nat.add_sub_of_le (l.classes.leaves (Finset.disjoint_left.mp hs h))).le

end Ledger
end Wow199.Budget

end

/- PayLift -/
section
/- All vertices charged to the separator or its component are original
   vertices. The additional vertex used to close a path is absent from
   every tree, cut neighbourhood and independent set considered here. -/

open SimpleGraph Finset WowRadius84
namespace Wow199.Budget
variable {V : Type} [Fintype V] [DecidableEq V] {k b : ℕ} {G : SimpleGraph V}
  {H S Y R I : Finset V}

private theorem piece_quota (d : Sides G R S Y I) (h : Piece G Y H)
    (hs : CutBound G k) : Quota G k S H := by
  intro A ha hn
  obtain ⟨a,ha'⟩ := hn
  obtain ⟨r,hr⟩ := d.exterior
  have hrH : r ∉ H := fun hv => Finset.disjoint_left.mp d.split.1 (h.sub hv) hr
  have hra : r ∉ A := fun hv => hrH (ha hv)
  have har : a ∉ S ∪ (H \ A) := by
    intro hv
    rcases mem_union.mp hv with hv | hv
    · exact Finset.disjoint_left.mp d.left (h.sub (ha ha')) hv
    exact (mem_sdiff.mp hv).2 ha'
  have hrr : r ∉ S ∪ (H \ A) := by
    intro hv
    exact (mem_union.mp hv).elim (Finset.disjoint_left.mp d.right hr)
      (fun hv => hrH (mem_sdiff.mp hv).1)
  apply hs
  refine closed_cut ha' hra (fun hv => har (mem_piecesAt.mp hv).1)
    (fun hv => hrr (mem_piecesAt.mp hv).1) ?_
  intro x hx y e
  by_cases hy : y ∈ A
  · exact .inl hy
  refine .inr (mem_piecesAt.mpr ⟨?_,x,hx,e.symm⟩)
  rcases d.cover y with hY | hS | hR
  · exact mem_union_right _ (mem_sdiff.mpr ⟨h.closed _ (ha hx) _ hY e,hy⟩)
  · exact mem_union_left _ hS
  exact (d.split.2 _ (h.sub (ha hx)) _ hR e).elim

theorem lift_quota (d : Sides G R S Y I) (h : Piece G Y H) (hs : CutBound G k) :
    Quota (K3.plus G) k (S.image some) (H.image some) := by
  intro T hT hn
  obtain ⟨A,ha,rfl,_⟩ := take_some hT
  have hne : A.Nonempty := by
    obtain ⟨v,hv⟩ := hn
    obtain ⟨x,hx,_⟩ := mem_image.mp hv
    exact ⟨x,hx⟩
  apply (piece_quota d h hs A ha hne).trans
  rw [← image_sdiff _ _ (Option.some_injective V),← image_union]
  refine card_le_card_of_injOn some ?_ (Option.some_injective V).injOn
  intro x hx
  obtain ⟨hx',a,hA,e⟩ := mem_piecesAt.mp hx
  exact mem_piecesAt.mpr ⟨mem_image_of_mem _ hx',some a,mem_image_of_mem _ hA,e⟩

omit [Fintype V] in
theorem project_sprout {T : Finset (Option V)}
    (h : Sprout (K3.plus G) T) (hn : none ∉ T) :
    ∃ A : Finset V, T = A.image some ∧ Sprout G A := by
  induction h with
  | start x =>
    cases x with
    | none => exact (hn (mem_singleton_self _)).elim
    | some x => exact ⟨{x},by rw [image_singleton],.start x⟩
  | @grow T _ x y hx hy e uniq ih =>
    obtain ⟨A,rfl,hA⟩ := ih (fun h => hn (mem_insert_of_mem h))
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    cases x with
    | none => exact (hn (mem_insert_self ..)).elim
    | some x =>
      refine ⟨insert x A,by rw [image_insert],.grow hA x v
        (fun h => hx (mem_image_of_mem _ h)) hv e ?_⟩
      intro z hz ez
      exact Option.some.inj (uniq (some z) (mem_image_of_mem _ hz) ez)

omit [Fintype V] in
private theorem lift_capacity (G : SimpleGraph V) (x : V) (H : Finset V) :
    capacity (K3.plus G) (some x) (H.image some) ≤ capacity G x H := by
  obtain ⟨T,hT,ht,he⟩ := capacity_witness (K3.plus G) (some x) (H.image some)
  obtain ⟨A,ha,rfl,hcard⟩ := take_some hT
  rw [← he,hcard]
  obtain ⟨B,hB,hb⟩ := project_sprout ht (by simp)
  rw [← image_insert] at hB
  have eq : insert x A = B := image_injective (Option.some_injective V) hB
  exact capacity_ge ha (eq.symm ▸ hb)

omit [Fintype V] in
theorem lift_load (G : SimpleGraph V) (S H : Finset V) :
    loadAt (K3.plus G) (S.image some) (H.image some) ≤ loadAt G S H := by
  unfold loadAt
  rw [sum_image (Option.some_injective V).injOn]
  exact sum_le_sum (fun x _ => lift_capacity G x H)

omit [Fintype V] in
theorem lift_indep (h : ∀ J ⊆ H, Stable G J → J.card ≤ b) :
    ∀ J ⊆ H.image some, Stable (K3.plus G) J → J.card ≤ b := by
  intro J hJ hi
  obtain ⟨A,ha,rfl,hcard⟩ := take_some hJ
  exact hcard.trans_le (h A ha (some_stable.mp hi))

end Wow199.Budget

end
