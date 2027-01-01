import PrescribedPaths.OrderSixLinear
import PrescribedPaths.PairPath
import PrescribedPaths.ColorPair

/- Arm -/
section
/- Rooted path partitions for a class of independence number at most two,
   with or without a nonempty private clique. All routes use their exact
   vertex sets. The second vertex of each endpoint pair is its joining end. -/

open SimpleGraph Finset
namespace Wow199
open Six

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {A U P Q H T : Finset V} {x a y b z c : V}

/-- A collar A and a completely joined nonempty clique U. -/
structure Arm (G : SimpleGraph V) (A U : Finset V) : Prop where
  alpha : K3.independenceNumber G A ≤ 2
  size : 2 ≤ A.card
  petal : U.Nonempty
  clique : K3.Clique G U
  cross : K3.CompleteTo G A U

namespace Arm

/-- An exact partition into paths with ordered endpoint pairs (x,a) and (y,b). -/
def Pair (G : SimpleGraph V) (H : Finset V) (x a y b : V) : Prop :=
  ∃ P Q : Finset V, Route G P x a ∧ Route G Q y b ∧ Disjoint P Q ∧ P ∪ Q = H

/-- An ordered pair of rooted pieces together with a third, free piece. -/
def Triple (G : SimpleGraph V) (H : Finset V) (x a y b z c : V) : Prop :=
  ∃ P Q : Finset V, Pair G P x a y b ∧ Route G Q z c ∧ Disjoint P Q ∧ P ∪ Q = H

theorem Pair.mem (h : Pair G H x a y b) :
    x ∈ H ∧ a ∈ H ∧ y ∈ H ∧ b ∈ H := by
  obtain ⟨P,Q,hp,hq,_,rfl⟩ := h
  exact ⟨mem_union_left _ hp.first, mem_union_left _ hp.last,
    mem_union_right _ hq.first, mem_union_right _ hq.last⟩

theorem Pair.swap (h : Pair G H x a y b) : Pair G H y b x a := by
  obtain ⟨P,Q,hp,hq,hd,rfl⟩ := h
  exact ⟨Q,P,hq,hp,hd.symm,union_comm ..⟩

theorem Pair.prepend (h : Pair G H x a y b) (hr : Route G T z c)
    (hd : Disjoint H T) (e : G.Adj c x) : Pair G (H ∪ T) z a y b := by
  obtain ⟨P,Q,hp,hq,hPQ,rfl⟩ := h
  obtain ⟨hP,hQ⟩ := disjoint_union_left.mp hd
  exact ⟨T ∪ P,Q,hr.join hp hP.symm e,hq,
    disjoint_union_left.mpr ⟨hQ.symm,hPQ⟩,by ac_rfl⟩

omit [DecidableEq V] in
theorem alpha_subset (hi : K3.independenceNumber G A ≤ 2) (hs : P ⊆ A) :
    K3.independenceNumber G P ≤ 2 := by
  classical
  apply le_trans (b := K3.independenceNumber G A) _ hi
  apply Finset.sup_le
  intro J hJ
  obtain ⟨hm,hind⟩ := mem_filter.mp hJ
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr
    ⟨mem_powerset.mpr ((mem_powerset.mp hm).trans hs), hind⟩)

/-- A longest path starting at x has no edge from its other end to the rest. -/
theorem maximal_rooted (G : SimpleGraph V) (hx : x ∈ A) :
    ∃ P ⊆ A, ∃ a, Route G P x a ∧ ∀ y ∈ A \ P, ¬ G.Adj a y := by
  classical
  let S := A.powerset.filter (fun P => ∃ a, Route G P x a)
  have hS : S.Nonempty := ⟨{x},mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),x,Route.one G x⟩⟩
  obtain ⟨P,hP,hm⟩ := exists_max_image S Finset.card hS
  obtain ⟨hs,a,hr⟩ := mem_filter.mp hP
  have hPA := mem_powerset.mp hs
  refine ⟨P,hPA,a,hr,?_⟩
  intro y hy e
  obtain ⟨hyA,hyP⟩ := mem_sdiff.mp hy
  have hd := disjoint_singleton_right.mpr hyP
  have hl := hm (P ∪ {y}) (mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset hPA (singleton_subset_iff.mpr hyA)),
      y,hr.join (Route.one G y) hd e⟩)
  rw [card_union_of_disjoint hd,card_singleton] at hl
  exact Nat.not_succ_le_self _ hl

theorem clique_rooted (hc : K3.Clique G A) (hx : x ∈ A) :
    ∃ a, Route G A x a := by
  obtain ⟨P,hP,a,hr,hm⟩ := maximal_rooted G hx
  have hAP : A ⊆ P := by
    intro y hy
    by_contra hyP
    exact hm y (mem_sdiff.mpr ⟨hy,hyP⟩)
      (hc a (hP hr.last) y hy (fun h => hyP (h ▸ hr.last)))
  exact ⟨a, (Subset.antisymm hP hAP) ▸ hr⟩

/-- In a class of independence number at most two, the residual vertices
    outside a maximal rooted path form a clique. -/
theorem rooted_remainder (hi : K3.independenceNumber G A ≤ 2) (hx : x ∈ A) :
    ∃ P ⊆ A, ∃ a, Route G P x a ∧ K3.Clique G (A \ P) := by
  classical
  obtain ⟨P,hP,a,hr,hm⟩ := maximal_rooted G hx
  refine ⟨P,hP,a,hr,?_⟩
  intro y hy z hz hyz
  by_contra e
  have hay : a ≠ y := fun h => (mem_sdiff.mp hy).2 (h ▸ hr.last)
  have haz : a ≠ z := fun h => (mem_sdiff.mp hz).2 (h ▸ hr.last)
  have hnay := hm y hy
  have hnaz := hm z hz
  have h3 : K3.Independent G {a,y,z} := by
    intro u hu v hv huv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact huv.ne rfl
    · exact hnay huv
    · exact hnaz huv
    · exact hnay huv.symm
    · exact huv.ne rfl
    · exact e huv
    · exact hnaz huv.symm
    · exact e huv.symm
    exact huv.ne rfl
  have hs : ({a,y,z} : Finset V) ⊆ A := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hP hr.last,(mem_sdiff.mp hy).1,(mem_sdiff.mp hz).1⟩
  have hl : ({a,y,z} : Finset V).card ≤ K3.independenceNumber G A :=
    Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hs,h3⟩)
  have hcard : ({a,y,z} : Finset V).card = 3 := by simp [hay,haz,hyz]
  omega

theorem rooted_cover (hi : K3.independenceNumber G A ≤ 2) (hx : x ∈ A) :
    (∃ a, Route G A x a) ∨ ∃ a y b, Pair G A x a y b := by
  obtain ⟨P,hP,a,hr,hc⟩ := rooted_remainder hi hx
  rcases (A \ P).eq_empty_or_nonempty with h0 | ⟨y,hy⟩
  · have he := union_sdiff_of_subset hP
    rw [h0,union_empty] at he
    exact .inl ⟨a,he ▸ hr⟩
  obtain ⟨b,hb⟩ := clique_rooted hc hy
  exact .inr ⟨a,y,b,P,A \ P,hr,hb,disjoint_sdiff,union_sdiff_of_subset hP⟩

theorem free_cover (hi : K3.independenceNumber G A ≤ 2) :
    A = ∅ ∨ (∃ x a, Route G A x a) ∨ ∃ x a y b, Pair G A x a y b := by
  rcases A.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
  · exact .inl h0
  rcases rooted_cover hi hx with h | h
  · exact .inr (.inl ⟨x,h⟩)
  exact .inr (.inr ⟨x,h⟩)

theorem split_rooted (hi : K3.independenceNumber G A ≤ 2) (hs : 2 ≤ A.card)
    (hx : x ∈ A) : ∃ a y b, Pair G A x a y b := by
  rcases rooted_cover hi hx with ⟨a,h⟩ | h
  · obtain ⟨z,hz⟩ := h.peel hs
    exact ⟨x,z,a,{x},A.erase x,Route.one G x,hz,
      disjoint_singleton_left.mpr (notMem_erase _ _), by rw [singleton_union,insert_erase hx]⟩
  exact h

/-- Reserve y as a singleton and grow from x in the remainder. -/
theorem two_rooted_cover (hi : K3.independenceNumber G A ≤ 2)
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    (∃ a b, Pair G A x a y b) ∨ ∃ a b z c, Triple G A x a y b z c := by
  have hx' : x ∈ A.erase y := mem_erase.mpr ⟨hxy,hx⟩
  have hd : Disjoint (A.erase y) {y} := disjoint_singleton_right.mpr (notMem_erase _ _)
  have he : A.erase y ∪ {y} = A := by rw [union_comm,singleton_union,insert_erase hy]
  rcases rooted_cover (alpha_subset hi (erase_subset _ _)) hx' with ⟨a,h⟩ | ⟨a,z,c,h⟩
  · exact .inl ⟨a,y,A.erase y,{y},h,Route.one G y,hd,he⟩
  obtain ⟨P,Q,hp,hq,hPQ,hU⟩ := h
  rw [← hU] at hd he
  obtain ⟨hP,hQ⟩ := disjoint_union_left.mp hd
  exact .inr ⟨a,y,z,c,P ∪ {y},Q,⟨P,{y},hp,Route.one G y,hP,rfl⟩,hq,
    disjoint_union_left.mpr ⟨hPQ,hQ.symm⟩,by rw [← he]; ac_rfl⟩

omit [DecidableEq V] in
theorem disjoint (h : Arm G A U) : Disjoint A U :=
  Finset.disjoint_left.mpr fun x hx hu => (h.cross x hx x hu).ne rfl

/-- A specified collar vertex remains first. The petal joins the two
    nonempty pieces of the collar, so the final vertex is in the collar. -/
theorem collar (h : Arm G A U) (hx : x ∈ A) :
    ∃ a ∈ A, Route G (A ∪ U) x a := by
  obtain ⟨a,y,b,P,Q,hp,hq,hd,he⟩ := split_rooted h.alpha h.size hx
  have hP : P ⊆ A := by rw [← he]; exact subset_union_left
  have hQ : Q ⊆ A := by rw [← he]; exact subset_union_right
  obtain ⟨u,hu⟩ := h.petal
  obtain ⟨v,hv⟩ := clique_rooted h.clique hu
  have h₁ := hp.join hv (h.disjoint.mono_left hP) (h.cross a (hP hp.last) u hu)
  have h₂ := h₁.join hq (disjoint_union_left.mpr ⟨hd,(h.disjoint.mono_left hQ).symm⟩)
    (h.cross y (hQ hq.first) v hv.last).symm
  refine ⟨b,hQ hq.last,?_⟩
  rw [show A ∪ U = P ∪ U ∪ Q by rw [← he]; ac_rfl]
  exact h₂

theorem free (h : Arm G A U) :
    ∃ x ∈ A, ∃ a ∈ A, Route G (A ∪ U) x a := by
  obtain ⟨x,hx⟩ := card_pos.mp (by have := h.size; omega : 0 < A.card)
  exact ⟨x,hx,h.collar hx⟩

theorem fromPetal (h : Arm G A U) (hx : x ∈ U) :
    ∃ a ∈ A, ∃ y ∈ A, ∃ b ∈ A, Pair G (A ∪ U) x a y b := by
  obtain ⟨z,hz⟩ := card_pos.mp (by have := h.size; omega : 0 < A.card)
  obtain ⟨a,y,b,hp⟩ := split_rooted h.alpha h.size hz
  obtain ⟨u,hu⟩ := clique_rooted h.clique hx
  obtain ⟨_,ha,hy,hb⟩ := hp.mem
  exact ⟨a,ha,y,hy,b,hb,hp.prepend hu h.disjoint (h.cross z hz u hu.last).symm⟩

theorem mixed (h : Arm G A U) (hx : x ∈ A) (hy : y ∈ U) :
    ∃ a ∈ A, ∃ b ∈ A, Pair G (A ∪ U) x a y b := by
  obtain ⟨a,z,b,hp⟩ := split_rooted h.alpha h.size hx
  obtain ⟨u,hu⟩ := clique_rooted h.clique hy
  obtain ⟨_,ha,hz,hb⟩ := hp.mem
  exact ⟨a,ha,b,hb,(hp.swap.prepend hu h.disjoint (h.cross z hz u hu.last).symm).swap⟩

theorem two_petals (h : Arm G A U) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ a ∈ A, ∃ b ∈ A, Pair G (A ∪ U) x a y b := by
  have hy' : y ∈ U.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
  have h' : Arm G A (U.erase x) :=
    ⟨h.alpha,h.size,⟨y,hy'⟩,
      fun u hu v hv => h.clique u (mem_erase.mp hu).2 v (mem_erase.mp hv).2,
      fun u hu v hv => h.cross u hu v (mem_erase.mp hv).2⟩
  obtain ⟨b,hb,z,hz,a,ha,hp⟩ := h'.fromPetal hy'
  have hd : Disjoint (A ∪ U.erase x) {x} := by
    rw [disjoint_singleton_right,mem_union]
    exact not_or.mpr ⟨Finset.disjoint_left.mp h.disjoint.symm hx,notMem_erase _ _⟩
  have hnew := hp.swap.prepend (Route.one G x) hd (h.cross z hz x hx).symm
  rw [union_assoc,union_comm (U.erase x),singleton_union,insert_erase hx] at hnew
  exact ⟨a,ha,b,hb,hnew⟩

theorem two_collars (h : Arm G A U) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (hremain : ∃ v ∈ A, v ≠ x ∧ v ≠ y) :
    ∃ a ∈ A, ∃ b ∈ A, Pair G (A ∪ U) x a y b := by
  obtain ⟨v,hv,hvx,hvy⟩ := hremain
  have hx' : x ∈ A.erase y := mem_erase.mpr ⟨hxy,hx⟩
  have hs : 1 < (A.erase y).card :=
    one_lt_card.mpr ⟨x,hx',v,mem_erase.mpr ⟨hvy,hv⟩,hvx.symm⟩
  have h' : Arm G (A.erase y) U :=
    ⟨alpha_subset h.alpha (erase_subset _ _),hs,h.petal,h.clique,
      fun u hu => h.cross u (mem_erase.mp hu).2⟩
  obtain ⟨a,ha,hr⟩ := h'.collar hx'
  have hd : Disjoint (A.erase y ∪ U) {y} := by
    rw [disjoint_singleton_right,mem_union]
    exact not_or.mpr ⟨notMem_erase _ _,Finset.disjoint_left.mp h.disjoint hy⟩
  refine ⟨a,(mem_erase.mp ha).2,y,hy,_,_,hr,Route.one G y,hd,?_⟩
  rw [union_comm _ {y},singleton_union,← insert_union,insert_erase hy]

theorem two (h : Arm G A U) (hx : x ∈ A ∪ U) (hy : y ∈ A ∪ U) (hxy : x ≠ y)
    (hremain : ∃ v ∈ A, v ≠ x ∧ v ≠ y) :
    ∃ a ∈ A, ∃ b ∈ A, Pair G (A ∪ U) x a y b := by
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact h.two_collars hx hy hxy hremain
  · exact h.mixed hx hy
  · obtain ⟨b,hb,a,ha,hp⟩ := h.mixed hy hx
    exact ⟨a,ha,b,hb,hp.swap⟩
  exact h.two_petals hx hy hxy

end Arm
end Wow199

end

/- Strands -/
section
/- Path fragments indexed by their first vertices. All free ends are in
   the core, and core vertices from different classes can be joined. -/

open SimpleGraph Finset
namespace Wow199
open Six
variable {V C : Type} [DecidableEq V] {G : SimpleGraph V} {col : V → C}
  {W A B D M U H T J K : Finset V} {x y z a b c d : V} {f : V → Finset V}

def CompleteAcross (G : SimpleGraph V) (M : Finset V) (col : V → C) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, col x ≠ col y → G.Adj x y

structure Strands (G : SimpleGraph V) (M : Finset V) (col : V → C)
    (W D U : Finset V) (f : V → Finset V) : Prop where
  demanded : D ⊆ U
  parts : ∀ x ∈ U, ∃ y ∈ M, col y = col x ∧ Route G (f x) x y
  free : ∀ x ∈ U, x ∉ D → x ∈ M
  sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (f x) (f y)
  cover : U.biUnion f = W

def Bundle (G : SimpleGraph V) (M : Finset V) (col : V → C)
    (W D U : Finset V) : Prop := ∃ f, Strands G M col W D U f

namespace Strands

theorem own (h : Strands G M col W D U f) (hx : x ∈ U) : x ∈ f x := by
  obtain ⟨_,_,_,r⟩ := h.parts _ hx
  exact r.first

theorem within (h : Strands G M col W D U f) (hx : x ∈ U) : f x ⊆ W :=
  fun _ hz => h.cover ▸ mem_biUnion.mpr ⟨x,hx,hz⟩

theorem subset (h : Strands G M col W D U f) : U ⊆ W :=
  fun _ hx => h.within hx (h.own hx)

theorem apart (h : Strands G M col W D U f) (ha : A ⊆ U) (hb : B ⊆ U)
    (hd : Disjoint A B) : Disjoint (A.biUnion f) (B.biUnion f) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
  obtain ⟨y,hy,hv'⟩ := mem_biUnion.mp hv'
  have hn : x ≠ y := fun he => Finset.disjoint_left.mp hd hx (he.symm ▸ hy)
  exact Finset.disjoint_left.mp (h.sep _ (ha hx) _ (hb hy) hn) hv hv'

theorem split (h : Strands G M col W D U f) {l : List V}
    (hn : (x :: l).Nodup) (hs : (x :: l).toFinset ⊆ U) :
    Disjoint (f x) (l.toFinset.biUnion f) := by
  have hs' : insert x l.toFinset ⊆ U := by simpa only [List.toFinset_cons] using hs
  have ha := h.apart (singleton_subset_iff.mpr (hs' (mem_insert_self x _)))
    ((subset_insert x _).trans hs')
    (disjoint_singleton_left.mpr (mt List.mem_toFinset.mp (List.nodup_cons.mp hn).1))
  simpa using ha

theorem link (h : Strands G M col W D U f) (hc : CompleteAcross G M col)
    (l : List V) (hn : l.Nodup) (hs : l.toFinset ⊆ U)
    (ha : l.head? = some a) (hb : l.getLast? = some b) (hab : a ≠ b)
    (hfree : ∀ x ∈ l, x ≠ a → x ≠ b → x ∉ D)
    (hchain : l.IsChain (fun i j => col i ≠ col j)) :
    Route G (l.toFinset.biUnion f) a b := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x l ih =>
    have hxa : x = a := Option.some.inj ha
    subst a
    have hd := h.split hn hs
    have hx : x ∈ U := hs (List.mem_toFinset.mpr (by simp))
    obtain ⟨u,hu,he,hxu⟩ := h.parts x hx
    rw [List.toFinset_cons,biUnion_insert]
    rcases l with _ | ⟨y,l⟩
    · exact (hab (Option.some.inj hb)).elim
    have hsub : (y :: l).toFinset ⊆ U := fun _ hz =>
      hs (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hz)))
    have hy : y ∈ U := hsub (List.mem_toFinset.mpr (by simp))
    obtain ⟨hc1,hc2⟩ := List.isChain_cons_cons.mp hchain
    have hne : col u ≠ col y := he.symm ▸ hc1
    have hb' : (y :: l).getLast? = some b := by simpa using hb
    by_cases hyb : y = b
    · subst b
      have he' : l = [] := by
        by_contra hne'
        rw [List.getLast?_cons_of_ne_nil hne'] at hb'
        exact (List.nodup_cons.mp hn.tail).1 (List.mem_of_mem_getLast? hb')
      subst l
      obtain ⟨v,hv,hve,hvy⟩ := h.parts y hy
      have hd' : Disjoint (f x) (f y) := by simpa using hd
      have hev : G.Adj u v := hc u hu v hv (by rw [hve];exact hne)
      simpa using hxu.join hvy.back hd' hev
    have hyx : y ≠ x := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
    have hyM := h.free y hy (hfree _ (by simp) hyx hyb)
    refine hxu.join (ih hn.tail hsub rfl hb' hyb ?_ hc2) hd (hc _ hu _ hyM hne)
    intro v hv _ hvb
    exact hfree v (List.mem_cons_of_mem _ hv)
      (fun e => (List.nodup_cons.mp hn).1 (e ▸ hv)) hvb

theorem line [DecidableEq C] (h : Strands G M col W {a,b} U f)
    (hc : CompleteAcross G M col) (hab : a ≠ b)
    (hsize : ∀ t : C, 2 * (U.filter fun i => col i = t).card + 1 ≤ U.card +
      (if col a = t then 1 else 0) + (if col b = t then 1 else 0)) : Route G W a b := by
  obtain ⟨l,hn,he,ha,hb,hchain⟩ := color_order col
    (h.demanded (mem_insert_self _ _)) (h.demanded (mem_insert_of_mem (mem_singleton_self _)))
    hab hsize
  have hr := h.link hc l hn he.subset ha hb hab
    (fun x _ hx hx' => fun hm => (mem_insert.mp hm).elim hx (mt mem_singleton.mp hx')) hchain
  rwa [he,h.cover] at hr

end Strands
end Wow199

end

/- ArmBundle -/
section
/- Convert local path partitions to bundles with one color. The endpoints
   required for subsequent routing are the demanded starts of the bundle. -/

open SimpleGraph Finset
namespace Wow199.Arm
open Six

variable {V C : Type} [DecidableEq V] {G : SimpleGraph V} {col : V → C}
  {A U M D W H P Q : Finset V} {x a y b z c : V}

theorem bundle_nonempty (h : Bundle G M col H D W) (hh : H.Nonempty) : W.Nonempty := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨v,hv⟩ := hh
  rw [← hf.cover] at hv
  obtain ⟨x,hx,_⟩ := mem_biUnion.mp hv
  exact ⟨x,hx⟩

/-- In particular this handles demands exhausting a collar when its
    private clique need not be visited. -/
theorem bundle_singletons (ha : A ⊆ M) : Bundle G M col A A A := by
  refine ⟨fun x => {x},Subset.rfl,fun x hx => ⟨x,ha hx,rfl,Route.one G x⟩,
    fun _ hx hn => (hn hx).elim,?_,?_⟩
  · intro x _ y _ hxy
    simp [hxy]
  ext v
  simp

private theorem release (h : Bundle G M col H W W) (hd : D ⊆ W)
    (hf : ∀ v ∈ W, v ∉ D → v ∈ M) : Bundle G M col H D W := by
  obtain ⟨f,hf'⟩ := h
  exact ⟨f,hd,hf'.parts,hf,hf'.sep,hf'.cover⟩

private theorem release_core (h : Bundle G M col A W W) (ha : A ⊆ M)
    (hd : D ⊆ W) : Bundle G M col A D W := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,hd,hf.parts,fun _ hx _ => ha (hf.subset hx),hf.sep,hf.cover⟩

private theorem solo (hr : Route G H x a) (ha : a ∈ M)
    (he : col a = col x) : Bundle G M col H {x} {x} := by
  refine ⟨fun _ => H,Subset.rfl,?_,fun _ hx hn => (hn hx).elim,?_,by simp⟩
  · intro v hv
    rw [mem_singleton] at hv
    subst v
    exact ⟨a,ha,he,hr⟩
  intro u hu v hv huv
  exact (huv ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim

/-- Add a path whose vertex set misses every old path. -/
private theorem adjoin (hr : Route G P x a) (ha : a ∈ M)
    (he : col a = col x) (hd : Disjoint P Q) (h : Bundle G M col Q W W) :
    Bundle G M col (P ∪ Q) (insert x W) (insert x W) := by
  obtain ⟨f,hf⟩ := h
  have hx : x ∉ W := fun hx => Finset.disjoint_left.mp hd hr.first (hf.subset hx)
  let g : V → Finset V := fun v => if v = x then P else f v
  have gx : g x = P := by simp [g]
  have go (v : V) (hv : v ∈ W) : g v = f v := by
    have hn : v ≠ x := fun e => hx (e ▸ hv)
    simp [g,hn]
  refine ⟨g,Subset.rfl,?_,fun _ hu hn => (hn hu).elim,?_,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | h'
    · rw [gx]
      exact ⟨a,ha,he,hr⟩
    rw [go v h']
    exact hf.parts v h'
  · intro u hu v hv huv
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact (huv rfl).elim
    · rw [gx,go v hv']
      exact hd.mono_right (hf.within hv')
    · rw [go u hu',gx]
      exact (hd.mono_right (hf.within hu')).symm
    rw [go u hu',go v hv']
    exact hf.sep u hu' v hv' huv
  have hW : W.biUnion g = W.biUnion f := by
    ext v
    simp only [mem_biUnion]
    constructor
    · rintro ⟨u,hu,hv⟩
      exact ⟨u,hu,by rwa [← go u hu]⟩
    rintro ⟨u,hu,hv⟩
    exact ⟨u,hu,by rwa [go u hu]⟩
  rw [biUnion_insert,gx,hW,hf.cover]

theorem Pair.ne (h : Pair G H x a y b) : x ≠ y := by
  obtain ⟨P,Q,hp,hq,hd,_⟩ := h
  exact fun e => Finset.disjoint_left.mp hd hp.first (e.symm ▸ hq.first)

theorem Pair.bundle (h : Pair G H x a y b) (ha : a ∈ M) (hb : b ∈ M)
    (hcol : ∀ v ∈ H, ∀ w ∈ H, col v = col w) :
    Bundle G M col H {x,y} {x,y} := by
  obtain ⟨hx,ha',hy,hb'⟩ := h.mem
  have e₁ := hcol _ ha' _ hx
  have e₂ := hcol _ hb' _ hy
  obtain ⟨P,Q,hp,hq,hd,rfl⟩ := h
  exact adjoin hp ha e₁ hd (solo hq hb e₂)

private theorem bare_pair (h : Pair G A x a y b) (ha : A ⊆ M)
    (hcol : ∀ v ∈ A, ∀ w ∈ A, col v = col w) (hd : D ⊆ {x,y}) :
    Bundle G M col A D {x,y} :=
  release_core (h.bundle (ha h.mem.2.1) (ha h.mem.2.2.2) hcol) ha hd

private theorem pair_plus (hp : Pair G P x a y b) (hq : Route G Q z c)
    (hd : Disjoint P Q) (ha : a ∈ M) (hb : b ∈ M) (hz : z ∈ M) (hc : c ∈ M)
    (hcol : ∀ v ∈ P ∪ Q, ∀ w ∈ P ∪ Q, col v = col w) :
    ∃ W, Bundle G M col (P ∪ Q) {x,y} W ∧ W.card = 3 := by
  have h := hp.bundle ha hb (col := col) (fun v hv w hw =>
    hcol v (mem_union_left _ hv) w (mem_union_left _ hw))
  have e := hcol c (mem_union_right _ hq.last) z (mem_union_right _ hq.first)
  have h' := adjoin hq hc e hd.symm h
  rw [union_comm Q P] at h'
  have hn : z ∉ ({x,y} : Finset V) := by
    intro hm
    apply Finset.disjoint_left.mp hd.symm hq.first
    rcases mem_insert.mp hm with rfl | hm
    · exact hp.mem.1
    exact (mem_singleton.mp hm).symm ▸ hp.mem.2.2.1
  refine ⟨insert z {x,y},release h' (subset_insert ..) ?_,?_⟩
  · intro v hv hv'
    exact ((mem_insert.mp hv).resolve_right hv').symm ▸ hz
  rw [card_insert_of_notMem hn]
  simp [hp.ne]

private theorem bare_triple (h : Triple G A x a y b z c)
    (ha : A ⊆ M) (hcol : ∀ v ∈ A, ∀ w ∈ A, col v = col w) :
    ∃ W, Bundle G M col A {x,y} W ∧ W.card = 3 := by
  obtain ⟨P,Q,hp,hq,hd,rfl⟩ := h
  exact pair_plus hp hq hd (ha (mem_union_left _ hp.mem.2.1))
    (ha (mem_union_left _ hp.mem.2.2.2)) (ha (mem_union_right _ hq.first))
    (ha (mem_union_right _ hq.last)) hcol

/-- Root in the petal or in a collar, with one additional free piece. -/
private theorem rooted_plus (h : Pair G H x a y b) (ha : a ∈ M) (hy : y ∈ M)
    (hb : b ∈ M) (hcol : ∀ v ∈ H, ∀ w ∈ H, col v = col w) :
    ∃ W, Bundle G M col H {x} W ∧ W.card = 2 := by
  refine ⟨{x,y},release (h.bundle ha hb hcol) (by simp) ?_,by simp [h.ne]⟩
  intro v hv hn
  have he := (mem_insert.mp hv).resolve_left (mt mem_singleton.mpr hn)
  exact (mem_singleton.mp he).symm ▸ hy

/-- A positive class, with at most two specified initial vertices.
    A single petal demand needs an extra free piece. -/
theorem bundle (h : Arm G A U) (ha : A ⊆ M)
    (hcol : ∀ v ∈ A ∪ U, ∀ w ∈ A ∪ U, col v = col w)
    (hd : D ⊆ A ∪ U) (hc : D.card ≤ 2) (hr : D.card = 2 → (A \ D).Nonempty) :
    ∃ W, Bundle G M col (A ∪ U) D W ∧ W.card = if D.card ≤ 1 ∧ D ⊆ A then 1 else 2 := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · obtain ⟨x,hx,a,ha',r⟩ := h.free
    have hb := solo r (ha ha') (hcol _ r.last _ r.first)
    refine ⟨{x},release hb (empty_subset _) ?_,by simp⟩
    intro v hv _
    exact (mem_singleton.mp hv).symm ▸ ha hx
  have hpos := card_pos.mpr hD
  rcases lt_or_eq_of_le hc with hc' | hc'
  · obtain ⟨x,rfl⟩ := card_eq_one.mp (by omega : D.card = 1)
    have hx := singleton_subset_iff.mp hd
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨a,ha',r⟩ := h.collar hx
      exact ⟨{x},solo r (ha ha') (hcol _ r.last _ r.first),by simp [hx]⟩
    obtain ⟨a,ha',y,hy,b,hb,hp⟩ := h.fromPetal hx
    have hn : x ∉ A := Finset.disjoint_left.mp h.disjoint.symm hx
    simpa only [card_singleton,le_refl,true_and,singleton_subset_iff,ite_eq_right hn] using
      rooted_plus hp (ha ha') (ha hy) (ha hb) hcol
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc'
  obtain ⟨v,hv⟩ := hr hc'
  have hrem : ∃ v ∈ A, v ≠ x ∧ v ≠ y := by
    refine ⟨v,(mem_sdiff.mp hv).1,?_⟩
    simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp hv).2
  obtain ⟨a,ha',b,hb,hp⟩ := h.two (hd (mem_insert_self _ _))
    (hd (mem_insert_of_mem (mem_singleton_self _))) hxy hrem
  exact ⟨{x,y},hp.bundle (ha ha') (ha hb) hcol, by rw [hc']; simp⟩

/-- An arbitrary core class, possibly empty, has at most two free paths
    with no demands and at most one free path otherwise. -/
theorem bundle_core (hi : K3.independenceNumber G A ≤ 2) (ha : A ⊆ M)
    (hcol : ∀ v ∈ A, ∀ w ∈ A, col v = col w) (hd : D ⊆ A) (hc : D.card ≤ 2) :
    ∃ W, Bundle G M col A D W ∧ (A.Nonempty → W.Nonempty) ∧
      (D = ∅ → W.card ≤ 2) ∧ (D.Nonempty → W.card ≤ D.card + 1) := by
  suffices ∃ W, Bundle G M col A D W ∧ W.card ≤ if D = ∅ then 2 else D.card + 1 by
    obtain ⟨W,hb,hsize⟩ := this
    refine ⟨W,hb,bundle_nonempty hb,?_,?_⟩
    · intro h0
      rwa [ite_eq_left h0] at hsize
    intro hD
    rwa [ite_eq_right hD.ne_empty] at hsize
  rcases D.eq_empty_or_nonempty with rfl | hD
  · rcases free_cover hi with h0 | ⟨x,a,r⟩ | ⟨x,a,y,b,hp⟩
    · subst A
      exact ⟨∅,bundle_singletons ha,by simp⟩
    · exact ⟨{x},release_core (solo r (ha r.last) (hcol _ r.last _ r.first))
        ha (empty_subset _),by simp⟩
    exact ⟨{x,y},bare_pair hp ha hcol (empty_subset _),by simp [hp.ne]⟩
  have hpos := card_pos.mpr hD
  rcases lt_or_eq_of_le hc with hc' | hc'
  · obtain ⟨x,rfl⟩ := card_eq_one.mp (by omega : D.card = 1)
    rcases rooted_cover hi (singleton_subset_iff.mp hd) with ⟨a,r⟩ | ⟨a,y,b,hp⟩
    · exact ⟨{x},solo r (ha r.last) (hcol _ r.last _ r.first),by simp⟩
    exact ⟨{x,y},bare_pair hp ha hcol (by simp),by simp [hp.ne]⟩
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc'
  rcases two_rooted_cover hi (hd (mem_insert_self _ _))
      (hd (mem_insert_of_mem (mem_singleton_self _))) hxy with ⟨a,b,hp⟩ | ⟨a,b,z,c,hp⟩
  · exact ⟨{x,y},bare_pair hp ha hcol Subset.rfl,by simp [hxy]⟩
  obtain ⟨W,hb,hW⟩ := bare_triple hp ha hcol
  exact ⟨W,hb,by simp [hW,hxy]⟩

theorem erase_collar (h : Arm G A U) (hs : 2 ≤ (A.erase x).card) :
    Arm G (A.erase x) U :=
  ⟨alpha_subset h.alpha (erase_subset _ _),hs,h.petal,h.clique,
    fun u hu => h.cross u (mem_erase.mp hu).2⟩

theorem erase_petal (h : Arm G A U) (hs : (U.erase x).Nonempty) :
    Arm G A (U.erase x) :=
  ⟨h.alpha,h.size,hs,
    fun u hu v hv => h.clique u (mem_erase.mp hu).2 v (mem_erase.mp hv).2,
    fun u hu v hv => h.cross u hu v (mem_erase.mp hv).2⟩

/-- Reserve the specified vertex itself as the rooted piece. -/
theorem collar_spare (h : Arm G A U) (hx : x ∈ A) (hs : 3 ≤ A.card) :
    ∃ y ∈ A, ∃ b ∈ A, Pair G (A ∪ U) x x y b := by
  have h' := h.erase_collar (x := x) (by rw [card_erase_of_mem hx]; omega)
  obtain ⟨y,hy,b,hb,hr⟩ := h'.free
  have hd : Disjoint {x} (A.erase x ∪ U) := by
    rw [disjoint_singleton_left,mem_union]
    exact not_or.mpr ⟨notMem_erase _ _,Finset.disjoint_left.mp h.disjoint hx⟩
  exact ⟨y,(mem_erase.mp hy).2,b,(mem_erase.mp hb).2,_,_,Route.one G x,hr,hd,
    by rw [singleton_union,← insert_union,insert_erase hx]⟩

theorem bundle_spare (h : Arm G A U) (ha : A ⊆ M)
    (hcol : ∀ v ∈ A ∪ U, ∀ w ∈ A ∪ U, col v = col w)
    (hx : x ∈ A) (hs : 3 ≤ A.card) :
    ∃ W, Bundle G M col (A ∪ U) {x} W ∧ W.card = 2 := by
  obtain ⟨y,hy,b,hb,hp⟩ := h.collar_spare hx hs
  exact rooted_plus hp (ha hx) (ha hy) (ha hb) hcol

theorem bundle_core_spare (hi : K3.independenceNumber G A ≤ 2) (ha : A ⊆ M)
    (hcol : ∀ v ∈ A, ∀ w ∈ A, col v = col w) (hx : x ∈ A) (hs : 2 ≤ A.card) :
    ∃ W, Bundle G M col A {x} W ∧ W.card = 2 := by
  obtain ⟨a,y,b,hp⟩ := split_rooted hi hs hx
  exact ⟨{x,y},bare_pair hp ha hcol (by simp),by simp [hp.ne]⟩

/-- For a core class alone, reserve one demand as a singleton and split
    at the other. This works with just three core vertices. -/
theorem bundle_core_two_spare (hi : K3.independenceNumber G A ≤ 2) (ha : A ⊆ M)
    (hcol : ∀ v ∈ A, ∀ w ∈ A, col v = col w)
    (hd : D ⊆ A) (h2 : D.card = 2) (hs : 3 ≤ A.card) :
    ∃ W, Bundle G M col A D W ∧ W.card = 3 := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
  have hy := hd (mem_insert_of_mem (mem_singleton_self y))
  have hx : x ∈ A.erase y := mem_erase.mpr ⟨hxy,hd (mem_insert_self _ _)⟩
  have hsize : 2 ≤ (A.erase y).card := by rw [card_erase_of_mem hy]; omega
  obtain ⟨a,z,c,P,Q,hp,hq,hPQ,hU⟩ :=
    split_rooted (alpha_subset hi (erase_subset _ _)) hsize hx
  have dis : Disjoint (A.erase y) {y} := disjoint_singleton_right.mpr (notMem_erase _ _)
  have he : A.erase y ∪ {y} = A := by rw [union_comm,singleton_union,insert_erase hy]
  rw [← hU] at dis he
  obtain ⟨hP,hQ⟩ := disjoint_union_left.mp dis
  have ht : Triple G A x a y y z c :=
    ⟨P ∪ {y},Q,⟨P,{y},hp,Route.one G y,hP,rfl⟩,hq,
      disjoint_union_left.mpr ⟨hPQ,hQ.symm⟩,by rw [← he]; ac_rfl⟩
  exact bare_triple ht ha hcol

/-- Two demands and one extra free piece while still visiting the petal.
    One unused collar vertex is reserved as a singleton. Another remains
    available for the two-demand routing inside the reduced class. -/
theorem bundle_two_spare (h : Arm G A U) (ha : A ⊆ M)
    (hcol : ∀ v ∈ A ∪ U, ∀ w ∈ A ∪ U, col v = col w)
    (hd : D ⊆ A ∪ U) (h2 : D.card = 2) (hs : 3 ≤ A.card)
    (hr : 2 ≤ (A \ D).card) :
    ∃ W, Bundle G M col (A ∪ U) D W ∧ W.card = 3 := by
  obtain ⟨z,hz,v,hv,hzv⟩ := one_lt_card.mp hr
  obtain ⟨hzA,hzD⟩ := mem_sdiff.mp hz
  obtain ⟨hvA,hvD⟩ := mem_sdiff.mp hv
  have h' := h.erase_collar (x := z) (by rw [card_erase_of_mem hzA]; omega)
  have hd' : D ⊆ A.erase z ∪ U := by
    intro w hw
    rcases mem_union.mp (hd hw) with hA | hU
    · exact mem_union_left _ (mem_erase.mpr ⟨fun e => hzD (e ▸ hw),hA⟩)
    exact mem_union_right _ hU
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
  have hrem : ∃ w ∈ A.erase z, w ≠ x ∧ w ≠ y := by
    refine ⟨v,mem_erase.mpr ⟨hzv.symm,hvA⟩,?_⟩
    simpa only [mem_insert,mem_singleton,not_or] using hvD
  obtain ⟨a,ha',b,hb,hp⟩ := h'.two (hd' (mem_insert_self _ _))
    (hd' (mem_insert_of_mem (mem_singleton_self _))) hxy hrem
  have dis : Disjoint (A.erase z ∪ U) {z} := by
    rw [disjoint_singleton_right,mem_union]
    exact not_or.mpr ⟨notMem_erase _ _,Finset.disjoint_left.mp h.disjoint hzA⟩
  have he : A.erase z ∪ U ∪ {z} = A ∪ U := by
    rw [union_comm _ {z},singleton_union,← insert_union,insert_erase hzA]
  have hc : ∀ u ∈ A.erase z ∪ U ∪ {z}, ∀ w ∈ A.erase z ∪ U ∪ {z}, col u = col w := by
    rw [he]
    exact hcol
  have res := pair_plus hp (Route.one G z) dis (ha (mem_erase.mp ha').2)
    (ha (mem_erase.mp hb).2) (ha hzA) (ha hzA) hc
  rwa [he] at res

end Wow199.Arm

end
