import PrescribedPaths.ShortHead

/- DoubleContact -/
section
/- Compare two adjacent centres s and c, and a private neighbour
   w of c. Every class with two contacts at distinct vertices and
   no common contact can also supply a path of order two at s. -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {H Y : Finset V} {k b : ℕ} {s c w : V} {C : Fin b → Finset V}

namespace Budget.Classes

theorem cap_sum (d : Classes G H C) (A : Finset (Fin b)) (s : V) :
    (∑ i ∈ A, capacity G s (C i)) ≤ capacity G s H := by
  have inj : Function.Injective C := by
    intro i j eq
    by_contra ne
    obtain ⟨z,hz⟩ := d.2.1 i
    exact Finset.disjoint_left.mp (d.2.2 i j ne).1 hz (eq ▸ hz)
  have sep : ∀ U ∈ A.image C, ∀ W ∈ A.image C, U ≠ W → Apart G U W := by
    intro U hu W hw ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact d.2.2 i j (fun e => ne (congrArg C e))
  obtain ⟨T,ht,hc,hs⟩ := attach_all _ sep s
  rw [sum_image inj.injOn] at hc
  rw [← hc]
  apply capacity_ge _ ht
  intro z hz
  obtain ⟨U,hU,hz⟩ := hs z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hU
  exact d.1 _ hz

theorem attach (d : Classes G H C) {A : Finset (Fin b)} {P : Finset V}
    (hp : Sprout G P) (sep : Disjoint P H)
    (h : ∀ i ∈ A, ∃ v ∈ C i, ∃! z, z ∈ P ∧ G.Adj v z) :
    ∃ L ⊆ H, L.card = A.card ∧ Sprout G (P ∪ L) := by
  choose f hf he using (fun i : ↥A => h i.val i.property)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact Finset.disjoint_left.mp (d.2.2 _ _ (fun e => ne (Subtype.ext e))).1
      (hf i) (eq.symm ▸ hf j)
  let L := univ.image f
  have sub : L ⊆ H := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact d.1 _ (hf i)
  refine ⟨L,sub,?_,add_leaves hp _ (sep.mono_right sub) ?_ ?_⟩
  · rw [show L = univ.image f from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  · intro v hv u hu e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact (d.2.2 i.val j.val (fun h => e.ne (congrArg f (Subtype.ext h)))).2
      _ (hf i) _ (hf j) e
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact he i

end Budget.Classes

private theorem pair_in_class {A : Finset V} (cl : K3.Clique G A)
    (hs : s ∉ A) (hx : Hits G s A) (hy : Hits G c A)
    (no : ∀ v ∈ A, G.Adj s v → ¬G.Adj c v) :
    2 ≤ capacity G s A := by
  obtain ⟨x,hx,e⟩ := hx
  obtain ⟨y,hy,f⟩ := hy
  have not : ¬G.Adj s y := fun h => no y hy h f
  have ne : y ≠ x := fun h => not (h.symm ▸ e)
  have e' := cl y hy x hx ne
  have ht : Sprout G (insert s {x}) :=
    .grow (.start x) s x (fun h => e.ne (mem_singleton.mp h)) (mem_singleton_self _)
      e (fun _ h _ => mem_singleton.mp h)
  have hu : Sprout G (insert y (insert s {x})) :=
    .grow ht y x (by
      intro h
      rcases mem_insert.mp h with e₁ | h'
      · exact hs (e₁ ▸ hy)
      exact ne (mem_singleton.mp h')) (mem_insert_of_mem (mem_singleton_self _)) e'
      (fun _ h a => mem_singleton.mp ((mem_insert.mp h).resolve_left
        (fun eq => not (eq ▸ a.symm))))
  rw [insert_comm] at hu
  have h := capacity_ge (insert_subset hy (singleton_subset_iff.mpr hx)) hu
  rwa [card_pair ne] at h

open Budget

theorem double_contact (d : Budget.Classes G H C) (cl : ∀ i, K3.Clique G (C i))
    (hY : H ⊆ Y) (hc : c ∈ Y) (hw : w ∈ Y) (hs : s ∉ Y)
    (out : c ∉ H) (out' : w ∉ H) (privateW : ∀ v ∈ H, ¬G.Adj w v)
    (e : G.Adj s c) (f : G.Adj c w) (g : ¬G.Adj s w) (hk : 4 ≤ k)
    (cap : capacity G s Y ≤ k)
    (common : ∀ i j, (∃ v ∈ C i, G.Adj s v ∧ G.Adj c v) →
      (∃ v ∈ C j, G.Adj s v ∧ G.Adj c v) → i = j) :
    (tags G C s).card + (tags G C c).card + 2 < 2*k := by
  classical
  let A := tags G C s
  let B := tags G C c
  let J := univ.filter fun i => ∃ v ∈ C i, G.Adj s v ∧ G.Adj c v
  have one : J.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    common i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have off (i) (hi : i ∉ J) : ∀ v ∈ C i, G.Adj s v → ¬ G.Adj c v :=
    fun v hv h h' => hi (mem_filter.mpr ⟨mem_univ _,v,hv,h,h'⟩)
  have cover : (A ∪ B).card ≤ ((A ∪ B) \ J).card + 1 :=
    (card_le_card (show A ∪ B ⊆ ((A ∪ B) \ J) ∪ J by
      intro i hi
      by_cases h : i ∈ J
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))).trans
      ((card_union_le ..).trans (Nat.add_le_add_left one _))
  have sp : Sprout G (insert s {c,w}) := by
    have t : Sprout G (insert s {c}) :=
      .grow (.start c) s c (fun h => e.ne (mem_singleton.mp h)) (mem_singleton_self _)
        e (fun _ h _ => mem_singleton.mp h)
    rw [pair_comm c w,insert_comm]
    exact .grow t w c (by
      intro h
      rcases mem_insert.mp h with e' | h'
      · exact hs (e' ▸ hw)
      exact f.ne (mem_singleton.mp h').symm)
      (mem_insert_of_mem (mem_singleton_self _)) f.symm
      (fun _ h a => mem_singleton.mp ((mem_insert.mp h).resolve_left
        (fun eq => g (eq ▸ a.symm))))
  have hd : Disjoint (insert s {c,w}) H :=
    disjoint_insert_left.mpr ⟨fun h => hs (hY h),disjoint_insert_left.mpr
      ⟨out,disjoint_singleton_left.mpr out'⟩⟩
  have pick : ∀ i ∈ (A ∪ B) \ J, ∃ v ∈ C i, ∃! z, z ∈ (insert s {c,w} : Finset V) ∧ G.Adj v z := by
    intro i hi
    obtain ⟨h,ho⟩ := mem_sdiff.mp hi
    rcases mem_union.mp h with ha | hb
    · obtain ⟨v,hv,ev⟩ := mem_tags.mp ha
      refine ⟨v,hv,s,⟨mem_insert_self ..,ev.symm⟩,?_⟩
      rintro z ⟨hz,ez⟩
      rcases mem_insert.mp hz with rfl | h
      · rfl
      rcases mem_insert.mp h with he | h
      · exact (off i ho v hv ev (he ▸ ez.symm)).elim
      exact (privateW v (d.1 _ hv) (mem_singleton.mp h ▸ ez.symm)).elim
    obtain ⟨v,hv,ev⟩ := mem_tags.mp hb
    refine ⟨v,hv,c,⟨mem_insert_of_mem (mem_insert_self ..),ev.symm⟩,?_⟩
    rintro z ⟨hz,ez⟩
    rcases mem_insert.mp hz with h | h
    · exact (off i ho v hv (h ▸ ez.symm) ev).elim
    exact (mem_insert.mp h).resolve_right
      (fun hw => privateW v (d.1 _ hv) (mem_singleton.mp hw ▸ ez.symm))
  obtain ⟨L,hL,card,tree⟩ := d.attach sp hd pick
  rw [insert_union] at tree
  have lead := (capacity_ge (union_subset (insert_subset hc (singleton_subset_iff.mpr hw))
    (hL.trans hY)) tree).trans cap
  rw [card_union_of_disjoint ((disjoint_insert_left.mp hd).2.mono_right hL),card_pair f.ne,card] at lead
  let K := (A ∩ B) \ J
  have base : (∑ i ∈ A, (1 + if i ∈ K then 1 else 0)) ≤
      ∑ i ∈ A, capacity G s (C i) := by
    apply sum_le_sum
    intro i hi
    have hit := mem_tags.mp hi
    split
    · rename_i h
      obtain ⟨h',hJ⟩ := mem_sdiff.mp h
      exact pair_in_class (cl i) (fun h => hs (hY (d.1 _ h))) hit (mem_tags.mp (mem_inter.mp h').2) (off i hJ)
    exact capacity_positive hit
  have hkA : K ⊆ A := sdiff_subset.trans inter_subset_left
  have cost := base.trans ((d.cap_sum _ _).trans ((capacity_mono hY).trans cap))
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_of_subset hkA,sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.mul_one,Nat.nsmul_eq_mul,Nat.mul_one] at cost
  have left : (A ∩ B).card ≤ K.card + 1 := by
    have h : A ∩ B ⊆ K ∪ J := by
      intro i hi
      by_cases z : i ∈ J
      · exact mem_union_right _ z
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,z⟩)
    exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left one _))
  have u := card_union_add_card_inter A B
  have := card_le_card (show B ⊆ A ∪ B from subset_union_right)
  change A.card + B.card + 2 < 2*k
  omega

end Wow199

end

/- WideCross -/
section
/- The size of the exterior separator can exceed the lower bound on
   connectivity. A pair of common contacts permits a two-cut exchange,
   while split contacts in the same class buy a branch of order two. -/

open SimpleGraph Finset Wow190
namespace Wow199.Alpha
open Budget

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w c s y : V}
    {p : ℕ → V} {n k r j m : ℕ} {R S Y Q W : Finset V}

theorem Pin.wide_impossible (a : Pin G p n S Y Q W c s y r j)
    (d : Board G w p n m R S Y) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) :
    False := by
  obtain ⟨l,eq,skip,f,inj,labels⟩ := a.active d
  have tight : l.tight := by
    intro J hJ hi
    apply Budget.lift_indep (a.independent_region d) J hJ
    intro v hv z hz e
    exact hi v hv z hz (mask_out (class_out hJ hv) (class_out hJ hz) e)
  obtain ⟨len,ready,minimal⟩ := l.best tight
  obtain ⟨rib,rf,rB⟩ := ready.ribbon_labeled minimal
  obtain ⟨book,bf,sub⟩ := rib.ledger_labeled
  rw [rB] at sub
  have low := a.working_bound d hs ht book (by rw [bf,rf]; exact skip)
  have direct : (tags (mask G Q s) book.C (some s)).card ≤ k := by
    have out : some s ∉ (region Y Q y).image some :=
      Finset.disjoint_right.mp (a.region_out d) (mem_roots.mpr (.inr a.root))
    have sep : Disjoint (region Y Q y) Q :=
      Finset.disjoint_left.mpr (fun _ hz => (mem_region.mp hz).2.2)
    exact (book.classes.leaves out).trans ((mask_capacity (a.sout d) sep).trans
      ((Nat.le_add_left _ _).trans (a.limit d ht a.root)))
  have miss : ∀ i ∈ concealed G book.C c, f i ∈ S ∧ ¬Hits G (f i) W ∧ ¬Hits G s W := by
    intro i hi
    obtain ⟨z,hz,e⟩ := mem_tags.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (book.classes.1 i hz)
    have ec : G.Adj c v := e
    have nos : ¬Hits G s W := by
      intro h
      obtain ⟨hY,ne,hQ⟩ := mem_region.mp hv
      exact a.end_miss h v hY hQ ne ec
    obtain ⟨shift,_⟩ := ready.expose (sub i hz)
    obtain ⟨layout,stop,tip⟩ := shift.solo_with ready.valid ready.apart
    obtain ⟨A,cover,allow,route⟩ := layout.one_route
    rw [tip,stop,(labels i).2] at route
    rw [eq] at cover allow
    have no : ¬Hits G (f i) W := fun h =>
      a.single d cover allow hv (labels i).1 ec h route
    exact ⟨(mem_insert.mp (labels i).1).resolve_left (fun h => no (h.symm ▸ a.hit)),no,nos⟩
  let M := concealed G book.C c
  have enough := a.many d hs
  have one : (piecesAt G W S).card ≤ (piecesAt G W (S.erase s)).card + 1 := by
    have h : piecesAt G W S ⊆ insert s (piecesAt G W (S.erase s)) := by
      intro z hz
      obtain ⟨hS,hh⟩ := mem_piecesAt.mp hz
      by_cases e : z = s
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_piecesAt.mpr ⟨mem_erase.mpr ⟨e,hS⟩,hh⟩)
    exact (card_le_card h).trans (card_insert_le ..)
  have ne : M.Nonempty := card_pos.mp (by change 0 < (concealed G book.C c).card; omega)
  obtain ⟨i,hi⟩ := ne
  have nots := (miss i hi).2.2
  have all : (piecesAt G W S).card ≤ (piecesAt G W (S.erase s)).card := by
    apply card_le_card
    intro z hz
    obtain ⟨hS,hh⟩ := mem_piecesAt.mp hz
    exact mem_piecesAt.mpr ⟨mem_erase.mpr ⟨fun e => nots (e ▸ hh),hS⟩,hh⟩
  choose C data using fun i => take_some (book.classes.1 i)
  have mem (i : Fin (m+1)) (v : V) : some v ∈ book.C i ↔ v ∈ C i := by
    rw [(data i).2.1]
    simp
  have lift {i : Fin (m+1)} {v : V} (h : v ∈ C i) := (mem i v).mpr h
  have cls : Budget.Classes G (region Y Q y) C := by
    refine ⟨fun i => (data i).1,?_,?_⟩
    · intro i
      obtain ⟨z,hz⟩ := book.classes.2.1 i
      obtain ⟨v,_,rfl⟩ := mem_image.mp (book.classes.1 i hz)
      exact ⟨v,(mem _ _).mp hz⟩
    intro i j ne
    have sep := book.classes.2.2 _ _ ne
    refine ⟨Finset.disjoint_left.mpr (fun _ hv hw =>
      Finset.disjoint_left.mp sep.1 (lift hv) (lift hw)),?_⟩
    intro v hv u hu e
    exact sep.2 _ (lift hv) _ (lift hu)
      (mask_out (Pin.class_out (book.classes.1 _) (lift hv))
        (Pin.class_out (book.classes.1 _) (lift hu)) e)
  have cl : ∀ i, K3.Clique G (C i) := by
    intro i v hv u hu ne
    have e := ready.clique i _ (sub i (lift hv)) _ (sub i (lift hu))
      (fun h => ne (Option.some.inj h))
    exact e.1
  have common : ∀ i j, (∃ v ∈ C i, G.Adj s v ∧ G.Adj c v) →
      (∃ v ∈ C j, G.Adj s v ∧ G.Adj c v) → i = j := by
    rintro i j ⟨v,hv,sv,ev⟩ ⟨u,hu,su,eu⟩
    by_contra diff
    have ht := (miss j (mem_tags.mpr ⟨_,lift hu,eu⟩)).1
    have hh := (miss i (mem_tags.mpr ⟨_,lift hv,ev⟩)).1
    obtain ⟨left,_⟩ := ready.expose (sub i (lift hv))
    obtain ⟨right,clear⟩ := ready.expose (sub j (lift hu))
    obtain ⟨layout,stop,_,ti,th,_⟩ :=
      left.dual_with right ready.valid ready.apart diff (ready.compatible left clear diff)
    obtain ⟨A,B,cover,allow,dis,hA,hB⟩ := layout.two_routes diff
    rw [ti,stop,(labels j).2] at hA
    rw [th,stop,(labels i).2] at hB
    rw [eq] at cover allow
    exact a.paired_contacts d cover allow dis (cls.1 i hv) (cls.1 j hu) ht hh ev eu sv su hA hB
  have cast {F : SimpleGraph (Option V)} (hf : F ≤ K3.plus G) (z : V) :
      tags F book.C (some z) ⊆ tags G C z := by
    intro i hi
    obtain ⟨v,hv,ev⟩ := mem_tags.mp hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp (book.classes.1 i hv)
    exact mem_tags.mpr ⟨x,(mem _ _).mp hv,hf ev⟩
  have hD := card_le_card (cast (mask_sub G Q s) s)
  have hM : (concealed G book.C c).card ≤ (tags G C c).card :=
    card_le_card (cast le_rfl c)
  have se : G.Adj s c := by
    have h := d.path.adj (r-1) (by have := a.later; have := a.inside; omega)
    rw [a.last,Nat.sub_add_cancel a.pos,a.sep] at h
    exact h.symm
  obtain ⟨b,hb,_⟩ := a.hit
  have he : c ≠ b := fun eq => nots ⟨b,hb,eq ▸ se⟩
  have out := Finset.disjoint_right.mp d.sides.left a.root
  have cap := row_capacity ht {Y} (by simp) (by simp) d.sides.split out (d.sides.hit s a.root)
  rw [sum_singleton] at cap
  have both := double_contact cls cl (fun _ h => (mem_region.mp h).1)
    (a.sub a.terminal) (a.sub (a.wsub hb)) out
    (fun h => (mem_region.mp h).2.2 a.terminal)
    (Finset.disjoint_left.mp a.apart_region.1 hb) (a.apart_region.2 b hb)
    se (a.clique c a.terminal b (a.wsub hb) he) (fun h => nots ⟨_,hb,h⟩)
    hk cap common
  omega

theorem Board.no_cross [DecidableRel G.Adj] (d : Board G w p n m R S Y)
    (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) : ¬Crossing G p n S := by
  intro h
  obtain ⟨q,Q,W,c,s,y,r,j,dq,a⟩ := d.to_pin h
  exact a.wide_impossible dq hk hs ht

end Wow199.Alpha

end
