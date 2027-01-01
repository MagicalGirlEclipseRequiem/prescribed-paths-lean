import PrescribedPaths.ThirdTarget
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.Hall.Finite

/- Disjoint routes to exits. Hall's theorem is used with k copies
   of the same source row and a separate row at each internal vertex.
   This is the successor matching idea used, for example, in
   OpenAI, A linear list-coloring bound in terms of the Hadwiger
   number, OAI/Combinatorics/ListHadwiger/PathPacking.lean.
   The source set below need not be disjoint from the exits. -/
open SimpleGraph Finset Wow190
namespace Wow199.Fan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {D U N A T : Finset V} {k : ℕ} {x y : V}

private abbrev Row (U : Finset V) (k : ℕ) := Fin k ⊕ (U : Set V)

private theorem select (N U : Finset V) (k : ℕ) (W : V → Finset V)
    (self : ∀ v ∈ U, v ∈ W v)
    (large : ∀ A ⊆ U, A.card + k ≤ (N ∪ A.biUnion W).card) :
    ∃ f : Row U k → V, Function.Injective f ∧
      (∀ i, f (.inl i) ∈ N) ∧ (∀ v : (U : Set V), f (.inr v) ∈ W v.val) := by
  let B : Row U k → Finset V := Sum.elim (fun _ => N) (fun x => W x.val)
  have hall : ∀ L : Finset (Row U k), L.card ≤ (L.biUnion B).card := by
    intro L
    let A := L.toRight.image Subtype.val
    have size : A.card = L.toRight.card := card_image_of_injective _ Subtype.val_injective
    have sub : A ⊆ U := by
      intro v hv
      obtain ⟨z,_,rfl⟩ := mem_image.mp hv
      exact z.property
    have sb : A.biUnion W ⊆ L.biUnion B := by
      intro v hv
      obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨.inr a,mem_toRight.mp ha,hw⟩
    have eq : L.toLeft.card + L.toRight.card = L.card := card_toLeft_add_card_toRight
    by_cases ne : L.toLeft.Nonempty
    · obtain ⟨i,hi⟩ := ne
      have ns : N ⊆ L.biUnion B := fun _ h => mem_biUnion.mpr ⟨.inl i,mem_toLeft.mp hi,h⟩
      have := (large A sub).trans (card_le_card (union_subset ns sb))
      have small : L.toLeft.card ≤ k := by simpa using card_le_univ L.toLeft
      omega
    have z := not_nonempty_iff_eq_empty.mp ne
    rw [z,card_empty] at eq
    have q : A ⊆ A.biUnion W := fun v hv => mem_biUnion.mpr ⟨v,hv,self v (sub hv)⟩
    have := card_le_card (q.trans sb)
    omega
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  exact ⟨f,inj,fun i => mem (.inl i),fun v => mem (.inr v)⟩

private inductive Own (f : Row U k → V) (i : Fin k) : V → Prop where
  | start : Own f i (f (.inl i))
  | step {v : (U : Set V)} : Own f i v.val → Own f i (f (.inr v))

omit [DecidableEq V] in
private theorem owner {f : Row U k → V} {i j : Fin k} (inj : Function.Injective f)
    (a : Own f i x) (b : Own f j x) : i = j := by
  induction a with
  | start =>
    generalize h : f (.inl i) = y at b
    cases b with
    | start => exact Sum.inl.inj (inj h)
    | step => cases inj h
  | @step v _ ih =>
    generalize h : f (.inr v) = y at b
    cases b with
    | start => cases inj h
    | @step z prev =>
      have : v = z := Sum.inr.inj (inj h)
      subst z
      exact ih prev

private structure Chain (G : SimpleGraph V) (f : Row U k → V)
    (i : Fin k) (A : Finset V) (x : V) : Prop where
  path : Six.Route G A (f (.inl i)) x
  internal : ∀ v ∈ A, v ≠ x → v ∈ U
  owner : ∀ v ∈ A, Own f i v
  prev : ∀ v ∈ A, v = f (.inl i) ∨
    ∃ z : (U : Set V), z.val ∈ A ∧ z.val ≠ x ∧ v = f (.inr z)

variable [Fintype V]

private theorem depart {f : Row U k → V} (inj : Function.Injective f)
    (leg : ∀ v : (U : Set V), f (.inr v) = v.val ∨ G.Adj v.val (f (.inr v)))
    (i : Fin k) : ∃ A x, Chain G f i A x ∧ x ∉ U := by
  classical
  let P := univ.powerset.filter fun A => ∃ x, Chain G f i A x
  have ne : P.Nonempty := by
    refine ⟨{f (.inl i)},mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),_,
      Six.Route.one G _,?_,?_,?_⟩⟩
    · exact fun _ h e => (e (mem_singleton.mp h)).elim
    · intro v h
      rw [mem_singleton.mp h]
      exact .start
    exact fun _ h => .inl (mem_singleton.mp h)
  obtain ⟨A,ha,maxi⟩ := P.exists_max_image Finset.card ne
  obtain ⟨x,c⟩ := (mem_filter.mp ha).2
  refine ⟨A,x,c,?_⟩
  intro hx
  let z : (U : Set V) := ⟨x,hx⟩
  let y := f (.inr z)
  have fresh : y ∉ A := by
    intro g
    rcases c.prev y g with e | ⟨w,_,wn,e⟩
    · cases inj e
    exact wn (congrArg Subtype.val (Sum.inr.inj (inj e)).symm)
  have edge := (leg z).resolve_left (fun e => fresh (show f (.inr z) ∈ A by rw [e]; exact c.path.last))
  have new : Chain G f i (insert y A) y := by
    refine ⟨c.path.after fresh edge,?_,?_,?_⟩
    · intro v hv e
      by_cases h : v = x
      · exact h.symm ▸ hx
      exact c.internal _ ((mem_insert.mp hv).resolve_left e) h
    · intro v hv
      rcases mem_insert.mp hv with rfl | h
      · exact .step (v := z) (c.owner _ c.path.last)
      exact c.owner _ h
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact .inr ⟨z,mem_insert_of_mem c.path.last,fun e => fresh (e ▸ c.path.last),rfl⟩
    rcases c.prev v h with p | ⟨w,hw,_,e⟩
    · exact .inl p
    exact .inr ⟨w,mem_insert_of_mem hw,fun g => fresh (g ▸ hw),e⟩
  have ng := maxi (insert y A) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),y,new⟩)
  rw [card_insert_of_notMem fresh] at ng
  omega


/-- A common source set N sends k disjoint paths through U to distinct
    exits of D. The first vertex outside U is the last vertex of a path. -/
theorem paths (G : SimpleGraph V) (sub : U ⊆ D) (seed : N ⊆ D)
    (cut : ∀ A ⊆ U, k ≤ ((N ∪ (closedSet G A ∩ D)) \ A).card) :
    ∃ (L : Fin k → Finset V) (s t : Fin k → V),
      (∀ i, Six.Route G (L i) (s i) (t i)) ∧
      (∀ i, s i ∈ N) ∧ (∀ i, t i ∈ D \ U) ∧
      (∀ i, ∀ v ∈ L i, v ≠ t i → v ∈ U) ∧
      (∀ i j, i ≠ j → Disjoint (L i) (L j)) := by
  let W := fun v => closedSet G {v} ∩ D
  have self : ∀ v ∈ U, v ∈ W v := fun v hv =>
    mem_inter.mpr ⟨mem_closedSet.mpr (.inl (mem_singleton_self _)),sub hv⟩
  have large : ∀ A ⊆ U, A.card + k ≤ (N ∪ A.biUnion W).card := by
    intro A ha
    have inc : N ∪ (closedSet G A ∩ D) ⊆ N ∪ A.biUnion W := by
      apply union_subset_union_right
      intro v hv
      obtain ⟨hc,hd⟩ := mem_inter.mp hv
      rcases mem_closedSet.mp hc with h | ⟨a,hh,e⟩
      · exact mem_biUnion.mpr ⟨v,h,self v (ha h)⟩
      exact mem_biUnion.mpr ⟨a,hh,mem_inter.mpr
        ⟨mem_closedSet.mpr (.inr ⟨_,mem_singleton_self _,e⟩),hd⟩⟩
    have aa : A ⊆ N ∪ (closedSet G A ∩ D) := fun v hv =>
      mem_union_right _ (mem_inter.mpr ⟨mem_closedSet.mpr (.inl hv),sub (ha hv)⟩)
    have := card_sdiff_add_card_eq_card aa
    have b := cut _ ha
    apply le_trans _ (card_le_card inc)
    omega
  obtain ⟨f,inj,first,step⟩ := select N U k W self large
  have leg : ∀ v : (U : Set V), f (.inr v) = v.val ∨ G.Adj v.val (f (.inr v)) := by
    intro v
    rcases mem_closedSet.mp (mem_inter.mp (step v)).1 with h | ⟨a,ha,e⟩
    · exact .inl (mem_singleton.mp h)
    rw [mem_singleton.mp ha] at e
    exact .inr e
  choose L t c out using depart inj leg
  refine ⟨L,fun i => f (.inl i),t,fun i => (c i).path,first,?_,fun i => (c i).internal,?_⟩
  · intro i
    refine mem_sdiff.mpr ⟨?_,out i⟩
    rcases (c i).prev _ (c i).path.last with e | ⟨w,_,_,e⟩
    · rw [e]
      exact seed (first i)
    rw [e]
    exact (mem_inter.mp (step w)).2
  exact fun i j ne => Finset.disjoint_left.mpr fun v hv hw =>
    ne (owner inj ((c i).owner _ hv) ((c j).owner _ hw))

end Wow199.Fan

namespace Wow199.Fan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {R T U S A B : Finset V} {x y u w : V} {k : ℕ}

theorem drop_first (h : Six.Route G T x y) (ne : x ≠ y) :
    ∃ v, G.Adj x v ∧ Six.Route G (T.erase x) v y := by
  obtain ⟨p,hp,rfl,hx,hy⟩ := h
  rcases p with _ | ⟨a,p⟩
  · exact (hp.1 rfl).elim
  have ha : a = x := Option.some.inj hx
  subst a
  have hmem : x ∉ p.toFinset := mt List.mem_toFinset.mp (List.nodup_cons.mp hp.2.1).1
  rw [show (x :: p).toFinset.erase x = p.toFinset by simp [hmem]]
  rcases p with _ | ⟨v,p⟩
  · exact (ne (Option.some.inj hy)).elim
  exact ⟨v,(List.isChain_cons_cons.mp hp.2.2).1,v :: p,
    ⟨by simp,hp.2.1.tail,hp.2.2.tail⟩,rfl,rfl,hy⟩

/-- Each leg below omits both its tip x and the common centre u. -/
def Leg (G : SimpleGraph V) (R : Finset V) (u x : V) (T : Finset V) : Prop :=
  T ⊆ R.erase u ∧ ((T = ∅ ∧ G.Adj x u) ∨
    ∃ v z, G.Adj x v ∧ Six.Route G T v z ∧ G.Adj z u)

theorem Leg.whole (a : Leg G R u x A) :
    ∃ v, G.Adj x v ∧ Six.Route G (insert u A) v u := by
  rcases a.2 with ⟨rfl,h⟩ | ⟨v,z,e,r,h⟩
  · exact ⟨_,h,.one G _⟩
  exact ⟨_,e,r.after (fun ha => notMem_erase u R (a.1 ha)) h⟩

theorem Leg.combine (a : Leg G R u x A) (b : Leg G R u y B)
    (dis : Disjoint A B) (hu : u ∈ R) :
    ∃ T ⊆ R, u ∈ T ∧ ∃ v z, G.Adj x v ∧ Six.Route G T v z ∧ G.Adj z y := by
  obtain ⟨v,e,r⟩ := a.whole
  have sub : insert u A ⊆ R := insert_subset hu (a.1.trans (erase_subset ..))
  rcases b.2 with ⟨_,h⟩ | ⟨w,z,p,s,h⟩
  · exact ⟨_,sub,mem_insert_self ..,v,u,e,r,h.symm⟩
  have nb : u ∉ B := fun hb => notMem_erase u R (b.1 hb)
  exact ⟨_,union_subset sub (b.1.trans (erase_subset ..)),mem_union_left _ (mem_insert_self ..),
    v,w,e,r.join s.back (disjoint_insert_left.mpr ⟨nb,dis⟩) h.symm,p.symm⟩

theorem Leg.of_path (h : Six.Route G T x y) (e : G.Adj u y)
    (sub : ∀ v ∈ T, v ≠ x → v ∈ R.erase u) :
    Leg G R u x (T.erase x) := by
  refine ⟨fun v hv => sub v (mem_erase.mp hv).2 (mem_erase.mp hv).1,?_⟩
  by_cases eq : x = y
  · subst y
    obtain ⟨p,hp,rfl,first,last⟩ := h
    rcases p with _ | ⟨v,p⟩
    · exact (hp.1 rfl).elim
    have ve : v = x := Option.some.inj first
    subst v
    have emp : p = [] := by
      by_contra ne
      rw [List.getLast?_cons_of_ne_nil ne] at last
      exact (List.nodup_cons.mp hp.2.1).1 (List.mem_of_mem_getLast? last)
    subst p
    exact .inl ⟨by simp,e.symm⟩
  obtain ⟨v,a,r⟩ := drop_first h eq
  exact .inr ⟨_,_,a,r,e.symm⟩

variable [Fintype V]

/-- Keep the tips on the far side of R, adding all direct neighbours
    of the centre there, even if this takes the number of tips above k. -/
theorem from_centre (hs : CutBound G k) (hu : u ∈ R) (outside : w ∉ closedSet G R) :
    ∃ S : Finset V, k ≤ S.card ∧ S ⊆ fringe G R ∧
      (∀ v ∉ R, G.Adj u v → v ∈ S) ∧
      (∀ x ∈ S, ∃ T ⊆ R, u ∈ T ∧ ∃ v, G.Adj x v ∧ Six.Route G T v u) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∃ T ⊆ R, u ∈ T ∧ ∃ v z, G.Adj x v ∧ Six.Route G T v z ∧ G.Adj z y := by
  let N := fringe G {u}
  let D := (univ : Finset V).erase u
  let U := R.erase u
  have src : N ⊆ D := by
    intro t ht
    exact mem_erase.mpr ⟨fun e => (mem_fringe.mp ht).1 (mem_singleton.mpr e),mem_univ _⟩
  have cut : ∀ A ⊆ U, k ≤ ((N ∪ (closedSet G A ∩ D)) \ A).card := by
    intro A ha
    have bnd : insert u A ⊆ R := insert_subset hu (ha.trans (erase_subset ..))
    have bound := fringe_lower hs (insert_nonempty u A)
      (fun h => outside (closedSet_mono G bnd h))
    refine bound.trans (card_le_card ?_)
    intro v hv
    obtain ⟨out,z,hz,e⟩ := mem_fringe.mp hv
    have ne : v ≠ u := fun h => out (mem_insert.mpr (.inl h))
    have na : v ∉ A := fun h => out (mem_insert_of_mem h)
    refine mem_sdiff.mpr ⟨?_,na⟩
    rcases mem_insert.mp hz with rfl | h
    · exact mem_union_left _ (mem_fringe.mpr
        ⟨fun hn => ne (mem_singleton.mp hn),_,mem_singleton_self _,e⟩)
    exact mem_union_right _ (mem_inter.mpr
      ⟨mem_closedSet.mpr (.inr ⟨_,h,e⟩),mem_erase.mpr ⟨ne,mem_univ _⟩⟩)
  obtain ⟨L,s,t,route,start,finish,mid,dis⟩ := paths G (erase_subset_erase _ (subset_univ _))
    src cut
  have e : ∀ i, G.Adj u (s i) := by
    intro i
    obtain ⟨_,v,hv,h⟩ := mem_fringe.mp (start i)
    rwa [mem_singleton.mp hv] at h
  have legs (i : Fin k) := Leg.of_path (route i).back (e i) (mid i)
  have inj : Function.Injective t := by
    intro i j h
    by_contra ne
    exact Finset.disjoint_left.mp (dis i j ne) (route i).last (h.symm ▸ (route j).last)
  let S := univ.image t ∪ (N \ R)
  have give : ∀ x ∈ S, ∃ A, Leg G R u x A ∧ (A = ∅ ∨ ∃ i, t i = x ∧ A ⊆ L i) := by
    intro x hx
    rcases mem_union.mp hx with g | g
    · obtain ⟨i,_,rfl⟩ := mem_image.mp g
      exact ⟨_,legs i,.inr ⟨i,rfl,erase_subset ..⟩⟩
    obtain ⟨_,z,hz,p⟩ := mem_fringe.mp (mem_sdiff.mp g).1
    rw [mem_singleton.mp hz] at p
    exact ⟨∅,⟨empty_subset _,.inl ⟨rfl,p.symm⟩⟩,.inl rfl⟩
  have outsideR (x : V) (hx : x ∈ S) : x ∉ R := by
    rcases mem_union.mp hx with g | g
    · obtain ⟨i,_,rfl⟩ := mem_image.mp g
      obtain ⟨hd,hn⟩ := mem_sdiff.mp (finish i)
      exact fun h => hn (mem_erase.mpr ⟨(mem_erase.mp hd).1,h⟩)
    exact (mem_sdiff.mp g).2
  have half : ∀ x ∈ S, ∃ T ⊆ R, u ∈ T ∧ ∃ v, G.Adj x v ∧ Six.Route G T v u := by
    intro x hx
    obtain ⟨A,a,_⟩ := give _ hx
    exact ⟨_,insert_subset hu (a.1.trans (erase_subset ..)),mem_insert_self ..,a.whole⟩
  refine ⟨S,?_,?_,?_,half,?_⟩
  · have le := card_le_card (show univ.image t ⊆ S from subset_union_left)
    simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using le
  · intro x hx
    obtain ⟨T,sub,_,v,h,r⟩ := half _ hx
    exact mem_fringe.mpr ⟨outsideR _ hx,_,sub r.first,h.symm⟩
  · intro v hv e
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_fringe.mpr
      ⟨fun g => e.ne (mem_singleton.mp g).symm,_,mem_singleton_self _,e⟩,hv⟩)
  intro x hx y hy ne
  obtain ⟨A,a,oa⟩ := give _ hx
  obtain ⟨B,b,ob⟩ := give _ hy
  refine a.combine b ?_ hu
  rcases oa with rfl | ⟨i,rfl,ai⟩
  · exact disjoint_empty_left _
  rcases ob with rfl | ⟨j,rfl,bj⟩
  · exact disjoint_empty_right _
  exact (dis _ _ (fun h => ne (congrArg t h))).mono ai bj

end Wow199.Fan
