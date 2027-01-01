import PrescribedPaths.StrikeCount

/- TwinGate -/
section
/- Freeze both runs but use the same single universal vertex. A path
   with two root ends can be opened at the second run and would
   contradict the first gate, even when its new root is an old contact. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross Wow199.Budget
namespace Wow199.Alpha.Road

variable {V : Type} [DecidableEq V]

abbrev middle (p q : ℕ → V) (r t j : ℕ) (Y U : Finset V) :=
  region (Y \ (run p r ∪ U)) (run q t) (q j)

abbrev shield (G : SimpleGraph V) (p q : ℕ → V) (r t : ℕ) :=
  mask (shelter G p r) (run q t) (q t)

namespace Strike
variable [Fintype V] {G : SimpleGraph V} {p q : ℕ → V}
  {w x y v z : V} {n r t j i b : ℕ} {R S Y U : Finset V}
  {L H P : Finset (Option V)} {e h : Option V}

theorem live_out (a : Strike G w p q n r t j R S Y U)
    (hx : x ∈ Y \ (run p r ∪ U)) : x ∉ S ∪ U := by
  obtain ⟨hy,h⟩ := mem_sdiff.mp hx
  exact fun hit => (mem_union.mp hit).elim (Finset.disjoint_left.mp a.guard.road.sides.left hy)
    (fun z => h (mem_union_right _ z))

theorem second_index (a : Strike G w p q n r t j R S Y U) (hi : i ≤ n) :
    q i ∈ run q t ↔ i < t := by
  refine ⟨?_,fun h => a.first.mem h⟩
  intro hx
  obtain ⟨l,hl,eq⟩ := a.first.index hx
  exact a.pathG.path.inj (hl.le.trans a.first.le) hi eq ▸ hl

theorem yout (a : Strike G w p q n r t j R S Y U) : q j ∉ run q t :=
  fun h => a.later.not_ge ((a.second_index a.le).mp h).le

theorem roots_free (a : Strike G w p q n r t j R S Y U)
    (hx : x ∈ insert (q j) (S ∪ U)) : x ∉ run p r ∧ x ∉ run q t := by
  rcases mem_insert.mp hx with rfl | h
  · exact ⟨fun m => (mem_sdiff.mp a.inner).2 (mem_union_left _ m),a.yout⟩
  exact ⟨fun m => a.guard.run_not_root m h,fun m => a.live_out (a.run_sub m) h⟩

theorem second_out (a : Strike G w p q n r t j R S Y U) :
    Disjoint (roots (S ∪ U) (q j)) ((run q t).image some) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hz h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (a.roots_free (mem_insert.mpr (mem_roots.mp hz))).2 hx

theorem mid_dis (a : Strike G w p q n r t j R S Y U) :
    Disjoint (middle p q r t j Y U) (insert (q j) (S ∪ U)) := by
  apply Finset.disjoint_left.mpr
  intro x hx h
  obtain ⟨hy,ne,_⟩ := mem_region.mp hx
  exact a.live_out hy ((mem_insert.mp h).resolve_left ne)

theorem old_blocked (a : Strike G w p q n r t j R S Y U)
    (cover : base q n ⊆ P) (allow : P ⊆ base q n ∪ (middle p q r t j Y U).image some)
    (he : e ∈ insert none ((S ∪ U).image some)) (hh : h ∈ insert none ((S ∪ U).image some))
    (path : Six.Route (K3.plus (shelter G p r)) P e h) : False := by
  apply (a.guard.turn_gate a.reach).no_route he hh path
    (fun _ h => cover (mem_base.mpr h))
  intro v hv
  exact (mem_union.mp (allow hv)).imp mem_base.mp (fun hh => image_subset_image (show middle p q r t j Y U ⊆ Y \ (run p r ∪ U) from sdiff_subset) hh)

theorem second_line (a : Strike G w p q n r t j R S Y U) :
    Six.Route (K3.plus (shelter G p r)) ((run q t).image some)
      (some (q 0)) (some (q (t-1))) :=
  through (block_route (a.reach.line a.guard.path.toLine) (Nat.zero_le _)
    (by have := a.first.le; omega))

theorem second_link (a : Strike G w p q n r t j R S Y U) :
    (shelter G p r).Adj (q (t-1)) (q t) := by
  have hp := a.first.pos
  have ht := a.first.le
  simpa only [Nat.sub_add_cancel hp] using
    (a.reach.line a.guard.path.toLine).adj (t-1) (by omega)

omit [Fintype V] in
private theorem old_root (hx : e ∈ roots S x) (ne : e ≠ some x) :
    e ∈ insert none (S.image some) := by
  cases e with
  | none => exact mem_insert_self ..
  | some v =>
    exact mem_insert_of_mem (mem_image_of_mem some
      ((mem_roots.mp hx).resolve_left (fun eq => ne (congrArg some eq))))

theorem open_new (a : Strike G w p q n r t j R S Y U)
    (cover : base q n ⊆ P) (allow : P ⊆ base q n ∪ (middle p q r t j Y U).image some)
    (hh : h ∈ roots (S ∪ U) (q j))
    (path : Six.Route (shield G p q r t) P (some (q j)) h) : False := by
  have sub := (core_sub a.first).trans cover
  have hm := mem_image_of_mem some a.first.last
  obtain ⟨_,B,C,x,y,pair,left,right,bl,cr,dis,eq⟩ :=
    split_mask (by simpa using a.yout) (Finset.disjoint_left.mp a.second_out hh)
      ⟨_,hm,sub hm⟩ path
  have ne : h ≠ some (q j) := by
    intro he
    exact Finset.disjoint_left.mp dis left.first (he ▸ right.last)
  have exit : (K3.plus (shelter G p r)).Adj (some (q (t-1))) y := by
    rcases pair with ⟨_,ey⟩ | ⟨_,ey⟩
    · rw [ey]
      exact a.second_link
    rw [ey]
    trivial
  have result := (left.back.join a.second_line bl a.edge.symm).join right
    (disjoint_union_left.mpr ⟨dis,cr.symm⟩) exit
  rw [eq sub] at result
  exact a.old_blocked cover allow (old_door a.first (pair.imp And.left And.left))
    (old_root hh ne) result

theorem two_blocked (a : Strike G w p q n r t j R S Y U)
    (cover : base q n ⊆ P) (allow : P ⊆ base q n ∪ (middle p q r t j Y U).image some)
    (he : e ∈ roots (S ∪ U) (q j)) (hh : h ∈ roots (S ∪ U) (q j))
    (path : Six.Route (shield G p q r t) P e h) : False := by
  by_cases eh : e = some (q j)
  · subst e
    exact a.open_new cover allow hh path
  by_cases hh' : h = some (q j)
  · subst h
    exact a.open_new cover allow he path.back
  exact a.old_blocked cover allow (old_root he eh) (old_root hh hh') (unmask_route path)

theorem shield_circuit (a : Strike G w p q n r t j R S Y U) :
    Circuit (shield G p q r t) (rise q) (n+1) := by
  have l := rise_circuit (a.reach.line a.guard.path.toLine)
  refine ⟨⟨l.inj,?_⟩,l.close,fun _ => mem_insert_self ..,by simp [rise]⟩
  intro i hi
  refine ⟨l.adj i hi,?_,?_⟩
  · cases i with
    | zero => simp [rise]
    | succ i =>
      have step : q i ∈ run q t → q (i+1) = q t ∨ q (i+1) ∈ run q t := by
        rw [a.second_index (by omega),a.second_index (by omega)]
        intro h
        rcases lt_or_eq_of_le (show i+1 ≤ t from h) with lt | eq
        · exact .inr lt
        exact .inl (congrArg q eq)
      simpa [rise,doors] using step
  cases i with
  | zero => exact fun _ => mem_insert_self ..
  | succ i =>
    have step : q (i+1) ∈ run q t → q i = q t ∨ q i ∈ run q t := by
      rw [a.second_index (by omega),a.second_index (by omega)]
      omega
    simpa [rise,doors] using step

theorem twin_gate (a : Strike G w p q n r t j R S Y U) :
    Gate (shield G p q r t) (rise q) (n+1)
      (roots (S ∪ U) (q j)) ((middle p q r t j Y U).image some) := by
  refine ⟨a.shield_circuit,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hz hr
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact Finset.disjoint_left.mp a.mid_dis hv (mem_insert.mpr (mem_roots.mp hr))
  · intro x hx z hz e
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,_,hout⟩ := mem_region.mp hv
    rcases (a.guard.turn_gate a.reach).border _ (mem_image_of_mem some hw) _ hz e.1 with h | h
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      by_cases eq : b = q j
      · exact .inr (mem_roots.mpr (.inl eq))
      refine .inl (mem_image_of_mem _ (mem_region.mpr ⟨hb,eq,?_⟩))
      intro hin
      have h := e.2.2 (mem_image_of_mem _ hin)
      have hv' : v = q t ∨ v ∈ run q t := by simpa [doors] using h
      exact a.live_out hw ((hv'.resolve_right hout).symm ▸ a.first.sep)
    exact .inr (insert_subset_insert none (image_subset_image (subset_insert _ _)) h)
  intro p' m line cover allow hx hy
  apply a.two_blocked (P := (lineList p' m).toFinset) _ _ hx hy
    ⟨_,lineList_path line,rfl,lineList_ends ..⟩
  · exact fun _ hz => List.mem_toFinset.mpr (mem_lineList.mpr (cover _ (mem_base.mp hz)))
  intro z hz
  exact mem_union.mpr ((allow _ (mem_lineList.mp (List.mem_toFinset.mp hz))).imp_left mem_base.mpr)

theorem two_count (a : Strike G w p q n r t j R S Y U) :
    (openers (rise q) (n+1) (roots (S ∪ U) (q j))
      ((middle p q r t j Y U).image some)).card = (S ∪ U).card := by
  let T := S ∪ U
  let W := Y \ (run p r ∪ U)
  let M := Plus q n T ∩ W
  have hi : j < n := a.before.trans_le (Nat.sub_le _ _)
  have ini : q 0 ∈ M := mem_inter.mpr ⟨mem_insert_self ..,a.start⟩
  have pos := a.first.pos
  have lt := a.later
  have fresh : q (j+1) ∉ M := by
    intro mem
    rcases mem_insert.mp (mem_inter.mp mem).1 with e | h
    · exact a.pathG.path.ne hi (Nat.zero_le _) (by omega) e
    obtain ⟨b,hb,hs,hq⟩ := ahead.mp h
    have eq := a.pathG.path.inj hb hi hq
    exact a.outside (by rwa [show b = j by omega] at hs)
  have heq : Plus q n (insert (q j) T) ∩ middle p q r t j Y U =
      insert (q (j+1)) (M.erase (q 0)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨plus,sub⟩ := mem_inter.mp hx
      obtain ⟨mw,_,nq⟩ := mem_region.mp sub
      have ne : x ≠ q 0 := fun h => nq (h.symm ▸ a.first.mem a.first.pos)
      obtain ⟨i,hi',hr,rfl⟩ := ahead.mp ((mem_insert.mp plus).resolve_left ne)
      rcases mem_insert.mp hr with e | h
      · have eq := a.pathG.path.inj hi'.le a.le e
        exact mem_insert.mpr (.inl (by rw [eq]))
      exact mem_insert_of_mem (mem_erase.mpr ⟨ne,mem_inter.mpr
        ⟨mem_insert_of_mem (ahead.mpr ⟨i,hi',h,rfl⟩),mw⟩⟩)
    intro hx
    rcases mem_insert.mp hx with rfl | h
    · exact mem_inter.mpr ⟨mem_insert_of_mem (ahead.mpr ⟨j,hi,mem_insert_self ..,rfl⟩),
        mem_region.mpr ⟨a.after,a.pathG.path.ne hi hi.le (by omega),
          fun h => by have := (a.second_index hi).mp h; omega⟩⟩
    obtain ⟨ne,hm⟩ := mem_erase.mp h
    obtain ⟨plus,mw⟩ := mem_inter.mp hm
    obtain ⟨i,hin,hr,rfl⟩ := ahead.mp ((mem_insert.mp plus).resolve_left ne)
    refine mem_inter.mpr ⟨mem_insert_of_mem (ahead.mpr
      ⟨i,hin,mem_insert_of_mem hr,rfl⟩),mem_region.mpr ⟨mw,?_,?_⟩⟩
    · intro e
      have eq := a.pathG.path.inj hin a.le e
      apply a.live_out a.pred_in
      rw [← eq,Nat.succ_sub_one]
      exact hr
    intro h
    have := (a.second_index hin).mp h
    have := a.first.ge hr
    omega
  have sz : M.card = (S ∪ U).card := a.plus_count
  have no : q (j+1) ∉ M.erase (q 0) := fun h => fresh (mem_erase.mp h).2
  unfold roots
  rw [openers_rise,card_image_of_injective _ (Option.some_injective V),heq,
    card_insert_of_notMem no,card_erase_add_one ini,sz]

theorem twin_loom (a : Strike G w p q n r t j R S Y U) [NeZero b] (hb : 2 ≤ b)
    (sz : (S ∪ U).card = b) :
    ∃ l : Loom (shield G p q r t) ((middle p q r t j Y U).image some)
        ((insert (q j) (S ∪ U)).image some) b,
    l.P = base q n ∧ (∀ i, l.f i 0 ≠ some (q t)) ∧
    ∃ f : Fin b → V, Function.Injective f ∧
      (∀ i, f i ∈ insert (q j) (S ∪ U) ∧ f i ≠ p r ∧ l.exit (i-1) = some (f i)) ∧
      ∃ h, f h = q t := by
  have gate := a.twin_gate
  have free : ∀ v ∈ (middle p q r t j Y U).image some, (shield G p q r t).Adj none v := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mask_out (by simp) (by simpa using (mem_region.mp hx).2.2) (by trivial)
  have pos := a.first.pos
  have ht := a.first.le
  obtain ⟨l,ends,eq,raw⟩ := loom_marked_max (mask_sub _ _ _) free (a.reach.maxLine a.guard.path)
    (by omega) gate hb (a.two_count.trans sz)
  refine ⟨l,eq,?_,?_⟩
  · intro i he
    obtain ⟨z,hz,e⟩ := ends i
    rw [he] at e
    have incoming : Arc (rise q) (n+1) (some (q (t-1))) (some (q t)) := by
      refine .inl ⟨t-1+1,by omega,rfl,?_⟩
      exact congrArg some (by rw [Nat.sub_add_cancel pos])
    rw [gate.toCircuit.in_eq e incoming] at hz
    have h : q (t-1) ∈ middle p q r t j Y U := by simpa using hz
    exact (mem_region.mp h).2.2 a.first.last
  have point : ∀ i : Fin b, ∃ z ∈ insert (q j) (S ∪ U), z ≠ p r ∧
      l.exit (i-1) = some z := by
    intro i
    obtain ⟨hm,z,hz,e⟩ := raw (i-1)
    have hn : l.exit (i-1) ≠ none := by
      intro he
      rw [he] at e
      have initial : Arc (rise q) (n+1) none (some (q 0)) :=
        .inl ⟨0,Nat.zero_lt_succ _,rfl,rfl⟩
      rw [gate.toCircuit.out_eq e initial] at hz
      have h : q 0 ∈ middle p q r t j Y U := by simpa using hz
      exact (mem_region.mp h).2.2 (a.first.mem pos)
    obtain ⟨v,hv,he⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left hn)
    refine ⟨v,hv,?_,he.symm⟩
    intro ev
    obtain ⟨door,whereX⟩ := a.guard.end_block a.reach a.start
    have rp := a.guard.first.pos
    have rl := a.guard.first.le
    have arc : Arc (rise q) (n+1) (some (p r)) (some (q (n-r+1))) :=
      .inl ⟨n-r+1,by omega,congrArg some door,rfl⟩
    rw [← he,ev] at e
    rw [gate.toCircuit.out_eq e arc] at hz
    have h : q (n-r+1) ∈ middle p q r t j Y U := by simpa using hz
    exact (mem_sdiff.mp (mem_region.mp h).1).2
      (mem_union_left _ ((whereX _ (by omega)).mpr (by omega)))
  choose f mem ne ef using point
  have inj : Function.Injective f := by
    intro i h e
    have ee := l.exit_inj ((ef i).trans ((congrArg some e).trans (ef h).symm))
    simpa only [sub_add_cancel] using congrArg (· + (1 : Fin b)) ee
  refine ⟨f,inj,fun i => ⟨mem i,ne i,ef i⟩,?_⟩
  have hf : p r ∈ insert (q j) (S ∪ U) := mem_insert_of_mem (mem_union_left _ a.guard.first.sep)
  have im : univ.image f = (insert (q j) (S ∪ U)).erase (p r) := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr
      (fun i _ => mem_erase.mpr ⟨ne i,mem i⟩)) ?_
    rw [card_erase_of_mem hf,card_insert_of_notMem a.outside,Nat.add_sub_cancel,
      card_image_of_injective _ inj,card_univ,Fintype.card_fin,sz]
  have ut : q t ≠ p r := by
    have door := (a.guard.end_block a.reach a.start).1
    exact fun eq => a.pathG.path.ne ht (Nat.sub_le n r)
      (a.later.trans a.before).ne (eq.trans door.symm)
  have hit : q t ∈ univ.image f := by
    rw [im]
    exact mem_erase.mpr ⟨ut,mem_insert_of_mem a.first.sep⟩
  obtain ⟨i,_,he⟩ := mem_image.mp hit
  exact ⟨i,he⟩

end Strike
end Wow199.Alpha.Road

end

/- TwinLedger -/
section
/- The two restrictions do not change adjacencies between real
   vertices outside the frozen runs. Transfer the classes, the cut
   estimates and the rooted trees back to the original graph. -/
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Alpha.Road

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X Q S Y R U Z I : Finset V} {c f u y : V} {k b : ℕ}

omit [Fintype V] in
theorem twin_edge {v w : V} (hv : v ∉ X ∪ Q) (hw : w ∉ X ∪ Q) (e : G.Adj v w) :
    (mask (armGraph G X f) Q u).Adj (some v) (some w) := by
  obtain ⟨vx,vq⟩ := notMem_union.mp hv
  obtain ⟨wx,wq⟩ := notMem_union.mp hw
  apply mask_out (by simpa using vq) (by simpa using wq)
  exact (show (armGraph G X f).Adj v w from
    ⟨e,fun h => (vx h).elim,fun h => (wx h).elim⟩)

omit [Fintype V] in
theorem twin_capacity {v : V} (hv : v ∉ X ∪ Q) (zxq : Disjoint Z (X ∪ Q)) :
    capacity (mask (armGraph G X f) Q u) (some v) (Z.image some) ≤ capacity G v Z := by
  obtain ⟨vx,vq⟩ := notMem_union.mp hv
  obtain ⟨zx,zq⟩ := disjoint_union_right.mp zxq
  refine (mask_capacity vq zq).trans ?_
  obtain ⟨A,ha,tree,eq⟩ := capacity_witness (armGraph G X f) v Z
  have keep {B : Finset V} (t : Sprout (armGraph G X f) B)
      (out : ∀ x ∈ B, x ∉ X) : Sprout G B := by
    induction t with
    | start x => exact .start x
    | @grow B _ x w hx hw e only ih =>
      have sub : ∀ z ∈ B, z ∉ X := fun z hz => out z (mem_insert_of_mem hz)
      refine .grow (ih sub) x w hx hw e.1 ?_
      intro z hz ez
      exact only z hz ⟨ez,fun h => (out _ (mem_insert_self ..) h).elim,
        fun h => (sub z hz h).elim⟩
  rw [← eq]
  apply capacity_ge ha (keep tree ?_)
  intro z hz
  rcases mem_insert.mp hz with rfl | h
  · exact vx
  exact Finset.disjoint_left.mp zx (ha h)

omit [Fintype V] in
theorem twin_classes {L : Fin b → Finset (Option V)}
    (hl : Budget.Classes (mask (armGraph G X f) Q u) (Z.image some) L)
    (zxq : Disjoint Z (X ∪ Q)) (C : Fin b → Finset V)
    (eq : ∀ i, (C i).image some = L i) : Budget.Classes G Z C := by
  have lift (i : Fin b) {v : V} (hv : v ∈ C i) : some v ∈ L i := by
    rw [← eq i]
    exact mem_image_of_mem _ hv
  have sub : ∀ i, C i ⊆ Z := fun i _ hv => by simpa using hl.1 i (lift i hv)
  refine ⟨sub,?_,?_⟩
  · intro i
    obtain ⟨v,hv⟩ := hl.2.1 i
    rw [← eq i] at hv
    obtain ⟨x,hx,_⟩ := mem_image.mp hv
    exact ⟨x,hx⟩
  intro i j ne
  have h := hl.2.2 i j ne
  refine ⟨(disjoint_image (Option.some_injective V)).mp (by rw [eq i,eq j]; exact h.1),?_⟩
  intro v hv w hw e
  exact h.2 _ (lift i hv) _ (lift j hw)
    (twin_edge (Finset.disjoint_left.mp zxq (sub i hv))
      (Finset.disjoint_left.mp zxq (sub j hw)) e)

/-- Each class keeps all its boundary vertices except possibly the
    distinguished vertex of the second run. Charge it only on a hit. -/
theorem twin_boundary {J B : Finset V} (d : Sides G R S Y I) (hs : CutBound G k)
    (sj : S ⊆ J) (zy : Z ⊆ Y) (zxq : Disjoint Z (X ∪ Q))
    (cover : ∀ v ∈ Y, v ∈ J ∨ v ∈ X ∨ v ∈ Q ∨ v ∈ Z)
    (sub : B ⊆ Z) (ne : B.Nonempty) (miss : ∀ x ∈ X, ¬Hits G x B)
    (sole : ∀ x ∈ Q, Hits G x B → x = c) (delta : ℕ) (pay : Hits G c B → 1 ≤ delta) :
    k ≤ (piecesAt (mask (armGraph G X f) Q u) (B.image some)
      (J.image some ∪ (Z.image some \ B.image some))).card + delta := by
  let K := piecesAt G B Bᶜ
  let P := piecesAt (mask (armGraph G X f) Q u) (B.image some)
    (J.image some ∪ (Z.image some \ B.image some))
  have mem (x : V) : x ∈ K ↔ x ∉ B ∧ Hits G x B := by
    rw [mem_piecesAt,mem_compl]
  obtain ⟨v,hv⟩ := ne
  obtain ⟨o,ho⟩ := d.exterior
  have byY := sub.trans zy
  have outside : o ∉ B := fun h => Finset.disjoint_left.mp d.split.1 (byY h) ho
  have bound : k ≤ K.card := by
    apply hs
    apply closed_cut hv outside (fun h => ((mem v).mp h).1 hv)
    · intro h
      obtain ⟨w,hw,e⟩ := ((mem o).mp h).2
      exact d.split.2 w (byY hw) o ho e.symm
    intro w hw x e
    by_cases hx : x ∈ B
    · exact .inl hx
    exact .inr ((mem x).mpr ⟨hx,w,hw,e.symm⟩)
  have rest : (K.erase c).card ≤ P.card := by
    refine card_le_card_of_injOn some ?_ (Option.some_injective V).injOn
    intro x hx
    obtain ⟨nc,hx⟩ := mem_erase.mp hx
    obtain ⟨off,hit⟩ := (mem x).mp hx
    have out : x ∉ X ∪ Q := notMem_union.mpr
      ⟨fun h => miss _ h hit,fun h => nc (sole _ h hit)⟩
    obtain ⟨w,hw,e⟩ := hit
    refine mem_piecesAt.mpr ⟨?_,some w,mem_image_of_mem _ hw,
      twin_edge out (Finset.disjoint_left.mp zxq (sub hw)) e⟩
    by_cases root : x ∈ J
    · exact mem_union_left _ (mem_image_of_mem _ root)
    have inY := (d.cover x).resolve_right (fun h =>
      d.split.2 w (byY hw) x (h.resolve_left (fun hS => root (sj hS))) e.symm)
    have live := (((cover x inY).resolve_left root).resolve_left
      (notMem_union.mp out).1).resolve_left (notMem_union.mp out).2
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ live,by simpa using off⟩)
  change k ≤ P.card + delta
  by_cases hc : c ∈ K
  · have := pay ((mem c).mp hc).2
    have := card_erase_add_one hc
    omega
  rw [erase_eq_of_notMem hc] at rest
  exact (bound.trans rest).trans (Nat.le_add_right _ _)

/-- The missing strip row at u costs only direct contacts. The only
    other correction counts classes meeting c in the original graph. -/
theorem twin_ledger (d : Sides G R S Y I) (hs : CutBound G k)
    (zy : Z ⊆ Y) (jz : Disjoint (insert y (S ∪ U)) Z)
    (jxq : Disjoint (insert y (S ∪ U)) (X ∪ Q)) (zxq : Disjoint Z (X ∪ Q))
    (cover : ∀ v ∈ Y, v ∈ insert y (S ∪ U) ∨ v ∈ X ∨ v ∈ Q ∨ v ∈ Z)
    (hu : u ∈ insert y (S ∪ U))
    (l : Budget.Ledger (mask (armGraph G X f) Q u) (Z.image some)
      ((insert y (S ∪ U)).image some) b)
    (hb : (S ∪ U).card = b) (skip : ∀ i, l.f i 0 ≠ some u)
    (C : Fin b → Finset V) (eq : ∀ i, (C i).image some = l.C i)
    (miss : ∀ i, ∀ x ∈ X, ¬Hits G x (C i))
    (sole : ∀ i, ∀ x ∈ Q, Hits G x (C i) → x = c) :
    Budget.Classes G Z C ∧
      k * (S ∪ U).card ≤ (∑ z ∈ (insert y (S ∪ U)).erase u, capacity G z Z) +
        (Budget.tags G C u).card + (Budget.tags G C c).card := by
  let J := insert y (S ∪ U)
  let D := mask (armGraph G X f) Q u
  have cl := twin_classes l.classes zxq C eq
  refine ⟨cl,?_⟩
  have sj : S ⊆ J := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have hm (i : Fin b) : k ≤ (piecesAt D (l.C i)
      (J.image some ∪ (Z.image some \ l.C i))).card +
      if i ∈ Budget.tags G C c then 1 else 0 := by
    rw [← eq i]
    exact twin_boundary d hs sj zy zxq cover (cl.1 i) (cl.2.1 i) (miss i) (sole i) _
      (fun h => by rw [ite_eq_left (show i ∈ Budget.tags G C c from Budget.mem_tags.mpr h)])
  have lower := l.marked_row (Budget.tags G C c) hm
    ((disjoint_image (Option.some_injective V)).mpr jz) (mem_image_of_mem _ hu) skip
  have erase : (J.image some).erase (some u) = (J.erase u).image some := by
    ext x
    cases x <;> simp [and_comm]
  rw [erase,sum_image (Option.some_injective V).injOn] at lower
  have rows : (∑ z ∈ J.erase u, capacity D (some z) (Z.image some)) ≤
      ∑ z ∈ J.erase u, capacity G z Z :=
    sum_le_sum fun _ hz => twin_capacity
      (Finset.disjoint_left.mp jxq (mem_of_mem_erase hz)) zxq
  have direct : Budget.demand D l.C (some u) ≤ (Budget.tags G C u).card := by
    apply card_le_card
    intro i hi
    obtain ⟨x,hx,e⟩ := Budget.mem_tags.mp hi
    rw [← eq i] at hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have edge : (armGraph G X f).Adj u v := e.1
    exact Budget.mem_tags.mpr ⟨v,hv,edge.1⟩
  rw [hb]
  exact lower.trans (Nat.add_le_add_right (Nat.add_le_add rows direct) _)

end Wow199.Alpha.Road

end

/- TwinColumns -/
section
/- Two columns of real neighbours. Rotations on the second run take
   place in the shelter, but both separating sets are taken in G. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w x : V} {p q : ℕ → V} {n r t j k : ℕ} {R S Y U : Finset V}

theorem left_sub (a : Strike G w p q n r t j R S Y U) :
    moving G p r ⊆ run p r :=
  a.guard.road.move_inside a.guard.first

theorem right_sub (a : Strike G w p q n r t j R S Y U) :
    moving (shelter G p r) q t ⊆ run q t := by
  have sub := ShortHead.moving_front
    (ShortHead.line_part (a.reach.line a.guard.path.toLine) a.first.le) a.first.pos
  rwa [ShortHead.front_block a.first.pos] at sub

theorem right_end (a : Strike G w p q n r t j R S Y U)
    (hx : x ∈ moving (shelter G p r) q t) :
    x ∈ ends (shelter G p r) p n := by
  obtain ⟨v,hv,rfl⟩ := mem_moving.mp hx
  exact ((hv.extend a.first.le .base).reach a.reach).first

theorem right_apart_left (a : Strike G w p q n r t j R S Y U) :
    Apart G (moving (shelter G p r) q t) (run p r) := by
  have away : ∀ x ∈ moving (shelter G p r) q t, x ∉ run p r :=
    fun _ hx h => (mem_sdiff.mp (a.run_sub (a.right_sub hx))).2 (mem_union_left _ h)
  refine ⟨Finset.disjoint_left.mpr (fun _ hx => away _ hx),?_⟩
  intro x hx y hy e
  exact a.guard.off_initial (a.right_end hx) (away _ hx) ⟨_,hy,e⟩

theorem left_apart_rest (a : Strike G w p q n r t j R S Y U)
    (orig : advance G p n Y r = U) :
    Apart G (moving G p r) (Y \ (run p r ∪ U)) := by
  rw [← orig]
  exact a.guard.road.advance_apart a.guard.first

theorem right_apart_rest (a : Strike G w p q n r t j R S Y U)
    (uni : advance (shelter G p r) q n (Y \ (run p r ∪ U)) t = {q j}) :
    Apart G (moving (shelter G p r) q t) ((Y \ (run p r ∪ U)) \ (run q t ∪ {q j})) := by
  rw [← uni]
  exact a.advance_apart

/-- One turn at the successor exposes a prescribed nonfinal point. -/
private theorem expose_nonfinal (l : Line G p n) (f : First p n S r)
    (cl : K3.Clique G (run p r)) (hx : x ∈ run p r) (hne : x ≠ p (r-1)) :
    x ∈ moving G p r := by
  obtain ⟨i,hi,rfl⟩ := f.index hx
  have ne : i ≠ r-1 := fun e => hne (congrArg p e)
  have step : i+1 < r := by omega
  have e := cl _ (f.mem f.pos) _ (f.mem step)
    (line_ne l (Nat.zero_le _) (step.le.trans f.le) (Nat.zero_lt_succ i).ne)
  have h : LeftReach G p r (turn p (i+1)) := .rotate .base step.le e
  simpa [turn] using h.first

theorem left_nonfinal (a : Strike G w p q n r t j R S Y U)
    (cx : K3.Clique G (run p r)) (hx : x ∈ run p r) (hne : x ≠ p (r-1)) :
    x ∈ moving G p r :=
  expose_nonfinal a.guard.road.path.toLine a.guard.first cx hx hne

theorem right_nonfinal (a : Strike G w p q n r t j R S Y U)
    (cq : K3.Clique G (run q t)) (hx : x ∈ run q t) (hne : x ≠ q (t-1)) :
    x ∈ moving (shelter G p r) q t := by
  refine expose_nonfinal (a.reach.line a.guard.path.toLine) a.first ?_ hx hne
  intro v hv z hz ne
  exact ⟨cq _ hv _ hz ne,
    fun h => ((mem_sdiff.mp (a.run_sub hv)).2 (mem_union_left _ h)).elim,
    fun h => ((mem_sdiff.mp (a.run_sub hz)).2 (mem_union_left _ h)).elim⟩

omit [DecidableEq V] in
/-- Before the first turn at the root, the original point just before it
    stays fixed. That first turn would therefore expose this point. -/
private theorem root_miss (pos : 0 < r) (out : p (r-1) ∉ moving G p r) :
    ¬ Hits G (p r) (moving G p r) := by
  have fix {v : ℕ → V} (hv : LeftReach G p r v) : v (r-1) = p (r-1) := by
    induction hv with
    | base => rfl
    | @rotate v hv i hi e ih =>
      rcases hi.eq_or_lt with rfl | hi
      · exfalso
        apply out
        simpa only [turn,ite_eq_left pos,Nat.sub_zero,ih] using (hv.rotate le_rfl e).first
      rwa [turn,ite_eq_right (by omega)]
  rintro ⟨x,hx,e⟩
  obtain ⟨v,hv,rfl⟩ := mem_moving.mp hx
  have edge : G.Adj (v 0) (v r) := by rw [hv.last]; exact e.symm
  apply out
  simpa only [turn,ite_eq_left pos,Nat.sub_zero,fix hv] using (hv.rotate le_rfl edge).first

theorem left_root_miss (a : Strike G w p q n r t j R S Y U)
    (h : p (r-1) ∉ moving G p r) :
    ¬ Hits G (p r) (moving G p r) :=
  root_miss a.guard.first.pos h

theorem right_root_miss (a : Strike G w p q n r t j R S Y U)
    (h : q (t-1) ∉ moving (shelter G p r) q t) :
    ¬ Hits G (q t) (moving (shelter G p r) q t) := by
  rintro ⟨v,hv,e⟩
  have away := Finset.disjoint_left.mp a.right_apart_left.1 hv
  exact root_miss a.first.pos h ⟨_,hv,(a.guard.keep (a.right_end hv) away e.symm).symm⟩

theorem right_root_miss_of_hit (a : Strike G w p q n r t j R S Y U)
    (uni : advance (shelter G p r) q n (Y \ (run p r ∪ U)) t = {q j})
    (hit : Hits G (q (t-1)) ((Y \ (run p r ∪ U)) \ (run q t ∪ {q j}))) :
    ¬ Hits G (q t) (moving (shelter G p r) q t) := by
  obtain ⟨z,hz,e⟩ := hit
  exact a.right_root_miss (fun h => (a.right_apart_rest uni).2 _ h _ hz e)

/-- Outside the roots, only the original last vertex can be on the
    boundary of the movable set. If it is outside this set, the root is
    absent from the boundary. Thus deleting the root always costs at
    most one vertex, including the possible loss inside the run. -/
private theorem column_bound {A T I : Finset V} {f c : V} (d : Sides G R S Y I)
    (hs : CutBound G k) (sub : A ⊆ Y) (ne : A.Nonempty) (roots : S ⊆ T)
    (miss : c ∉ A → ¬ Hits G f A)
    (unpaid : ∀ y ∈ Y, y ∉ T → y ∉ A → Hits G y A → y = c) :
    k ≤ (piecesAt G A (T.erase f)).card + 1 := by
  obtain ⟨o,ho⟩ := d.exterior
  obtain ⟨v,hv⟩ := ne
  have outside : o ∉ A := fun h => Finset.disjoint_left.mp d.split.1 (sub h) ho
  have cut : k ≤ (fringe G A).card := by
    apply hs
    refine closed_cut hv outside (fun h => (mem_fringe.mp h).1 hv) ?_ ?_
    · intro h
      obtain ⟨_,x,hx,e⟩ := mem_fringe.mp h
      exact d.split.2 _ (sub hx) _ ho e
    intro x hx y e
    by_cases hy : y ∈ A
    · exact .inl hy
    exact .inr (mem_fringe.mpr ⟨hy,x,hx,e⟩)
  have inc : fringe G A ⊆ insert (if c ∈ A then f else c) (piecesAt G A (T.erase f)) := by
    intro y hy
    obtain ⟨out,x,hx,e⟩ := mem_fringe.mp hy
    have hit : Hits G y A := ⟨x,hx,e.symm⟩
    by_cases ht : y ∈ T
    · by_cases eq : y = f
      · subst y
        have hc : c ∈ A := by
          by_contra h
          exact miss h hit
        rw [ite_eq_left hc]
        exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_piecesAt.mpr ⟨mem_erase.mpr ⟨eq,ht⟩,hit⟩)
    have inside := (d.cover y).resolve_right (fun h =>
      d.split.2 _ (sub hx) _ (h.resolve_left (fun hS => ht (roots hS))) e)
    have eq := unpaid _ inside ht out hit
    subst y
    rw [ite_eq_right out]
    exact mem_insert_self _ _
  exact cut.trans ((card_le_card inc).trans (card_insert_le ..))

theorem left_column (a : Strike G w p q n r t j R S Y U)
    (hs : CutBound G k) (cx : K3.Clique G (run p r)) (orig : advance G p n Y r = U) :
    k ≤ (piecesAt G (moving G p r) ((S ∪ U).erase (p r))).card + 1 := by
  refine column_bound a.guard.road.sides hs
    (a.left_sub.trans (a.guard.road.part_sub a.guard.first)) ⟨_,LeftReach.first .base⟩
    subset_union_left a.left_root_miss ?_
  intro y hy nt out hit
  by_contra ne
  have off : y ∉ run p r := fun h => out (a.left_nonfinal cx h ne)
  have rest : y ∈ Y \ (run p r ∪ U) :=
    mem_sdiff.mpr ⟨hy,fun h => (mem_union.mp h).elim off (fun hu => nt (mem_union_right _ hu))⟩
  obtain ⟨v,hv,e⟩ := hit
  exact (a.left_apart_rest orig).2 _ hv _ rest e.symm

theorem right_column (a : Strike G w p q n r t j R S Y U)
    (hs : CutBound G k) (cq : K3.Clique G (run q t))
    (uni : advance (shelter G p r) q n (Y \ (run p r ∪ U)) t = {q j}) :
    k ≤ (piecesAt G (moving (shelter G p r) q t)
      ((insert (q j) (S ∪ U)).erase (q t))).card + 1 := by
  refine column_bound a.guard.road.sides hs
    ((a.right_sub.trans a.run_sub).trans sdiff_subset) ⟨_,LeftReach.first .base⟩
    (fun _ h => mem_insert_of_mem (mem_union_left _ h)) a.right_root_miss ?_
  intro y hy nt out hit
  by_contra ne
  obtain ⟨v,hv,e⟩ := hit
  have off : y ∉ run p r := fun h => a.right_apart_left.2 _ hv _ h e.symm
  have active : y ∈ Y \ (run p r ∪ U) := mem_sdiff.mpr ⟨hy,fun h =>
    (mem_union.mp h).elim off (fun hu => nt (mem_insert_of_mem (mem_union_right _ hu)))⟩
  have nq : y ∉ run q t := fun h => out (a.right_nonfinal cq h ne)
  have rest : y ∈ (Y \ (run p r ∪ U)) \ (run q t ∪ {q j}) :=
    mem_sdiff.mpr ⟨active,fun h => (mem_union.mp h).elim nq
      (fun he => nt (mem_insert.mpr (.inl (mem_singleton.mp he))))⟩
  exact (a.right_apart_rest uni).2 _ hv _ rest e.symm

end Wow199.Alpha.Road.Strike

end

/- TwinRows -/
section
/- The two frozen columns and the active classes compete for the same
   rooted trees in G. The row at u has no strip, so a spare leaf there
   suffices even in the tight case k = 4. -/
open SimpleGraph Finset
namespace Wow199.Alpha.Road

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {R S Y I U A B Z : Finset V} {u y f c : V} {k b : ℕ} {C : Fin b → Finset V}

/-- The three branch selections may be joined at x. When x is an old
    separator, a fourth branch consisting of one vertex of R is available. -/
private theorem three_columns (d : Sides G R S Y I) (ht : TreeBound G k)
    {x : V} (xa : x ∉ A) (xb : x ∉ B) (xz : x ∉ Z)
    (aY : A ⊆ Y) (bY : B ⊆ Y) (zY : Z ⊆ Y)
    (ab : Apart G A B) (az : Apart G A Z) (bz : Apart G B Z) :
    capacity G x A + capacity G x B + capacity G x Z ≤
      k + (if x ∈ S then 0 else 1) := by
  have sep : Apart G (A ∪ B) Z := by
    refine ⟨disjoint_union_left.mpr ⟨az.1,bz.1⟩,?_⟩
    intro v hv w hw
    exact (mem_union.mp hv).elim (fun h => az.2 v h w hw) (fun h => bz.2 v h w hw)
  apply (Nat.add_le_add_right (ExtraRoots.apart_capacity ab x) _).trans
  apply (ExtraRoots.apart_capacity sep x).trans
  by_cases h : x ∈ S
  · rw [ite_eq_left h,Nat.add_zero]
    have bound := row_capacity ht {Y} (by simp) (by simp) d.split
      (Finset.disjoint_right.mp d.left h) (d.hit _ h)
    rw [sum_singleton] at bound
    exact (capacity_mono (union_subset (union_subset aY bY) zY)).trans bound
  rw [ite_eq_right h]
  have out : x ∉ A ∪ B ∪ Z := notMem_union.mpr ⟨notMem_union.mpr ⟨xa,xb⟩,xz⟩
  obtain ⟨T,sub,tree,eq⟩ := capacity_witness G x (A ∪ B ∪ Z)
  have bound := ht _ tree.tree
  rw [card_insert_of_notMem (fun h => out (sub h)),eq] at bound
  omega

/-- If c misses the retained classes, delete all its neighbours from
    Z before applying the class-leaf bound. This leaves every class
    intact and permits adding the leaf c to the tree rooted at u. -/
private theorem terminal_leaf (d : Sides G R S Y I) (ht : TreeBound G k)
    (ua : u ∉ A) (uz : u ∉ Z) (aY : A ⊆ Y) (zY : Z ⊆ Y) (az : Apart G A Z)
    (cY : c ∈ Y) (cz : c ∉ Z) (co : c ∉ A) (ca : ¬ Hits G c A)
    (uc : G.Adj u c) (classes : Budget.Classes G Z C)
    (miss : ¬ (Budget.tags G C c).Nonempty) :
    capacity G u A + 1 + (Budget.tags G C u).card ≤ k + (if u ∈ S then 0 else 1) := by
  classical
  let P := Z.filter fun z => ¬G.Adj c z
  have sub : P ⊆ Z := filter_subset _ _
  have keep : Budget.Classes G P C := by
    refine ⟨?_,classes.2⟩
    intro i v hv
    exact mem_filter.mpr ⟨classes.1 i hv,fun e => miss ⟨i,Budget.mem_tags.mpr ⟨v,hv,e⟩⟩⟩
  have ac : Apart G A {c} := by
    refine ⟨disjoint_singleton_right.mpr co,?_⟩
    intro v hv w hw e
    rw [mem_singleton.mp hw] at e
    exact ca ⟨v,hv,e.symm⟩
  have ap : Apart G A P := ⟨az.1.mono_right sub,fun _ hv _ hw => az.2 _ hv _ (sub hw)⟩
  have cp : Apart G {c} P := by
    refine ⟨disjoint_singleton_left.mpr (fun h => cz (sub h)),?_⟩
    intro v hv w hw
    rw [mem_singleton.mp hv]
    exact (mem_filter.mp hw).2
  have out : u ∉ P := fun h => uz (sub h)
  have unit : 1 ≤ capacity G u {c} := capacity_positive ⟨c,mem_singleton_self _,uc⟩
  have leaves : (Budget.tags G C u).card ≤ capacity G u P := keep.leaves out
  exact (Nat.add_le_add (Nat.add_le_add_left unit _) leaves).trans
    (three_columns d ht ua (fun h => uc.ne (mem_singleton.mp h)) out aY
      (singleton_subset_iff.mpr cY) (sub.trans zY) ac ap cp)

/-- The active lower bound, even allowing the contacts at c as
    additional payments, is incompatible with the two frozen columns. -/
theorem twin_rows (d : Sides G R S Y I) (ht : TreeBound G k) (four : 4 ≤ k)
    (one : U.card = 1) (su : Disjoint S U) (hu : u ∈ S ∪ U) (hy : y ∉ S ∪ U) (_hf : f ∈ S)
    (aY : A ⊆ Y) (bY : B ⊆ Y) (zY : Z ⊆ Y)
    (ab : Apart G A B) (az : Apart G A Z) (bz : Apart G B Z)
    (aj : Disjoint A (insert y (S ∪ U))) (bj : Disjoint B (insert y (S ∪ U)))
    (zj : Disjoint Z (insert y (S ∪ U)))
    (aLow : k ≤ (piecesAt G A ((S ∪ U).erase f)).card + 1)
    (bLow : k ≤ (piecesAt G B ((insert y (S ∪ U)).erase u)).card + 1)
    (cY : c ∈ Y) (_cj : c ∉ insert y (S ∪ U)) (cz : c ∉ Z) (co : c ∉ A) (ca : ¬ Hits G c A)
    (uc : G.Adj u c) (classes : Budget.Classes G Z C)
    (low : k*(S ∪ U).card ≤ (∑ z ∈ (insert y (S ∪ U)).erase u, capacity G z Z) +
      (Budget.tags G C u).card + (Budget.tags G C c).card)
    (few : (Budget.tags G C c).Nonempty → (Budget.tags G C c).card ≤ 1 ∧
      (Budget.tags G C u).card ≤ 2 ∧ (Hits G u A → u ∈ U)) : False := by
  classical
  -- The count also holds for an arbitrary deleted f, and adjacency already gives c ≠ u.
  let J := insert y (S ∪ U)
  let H := J.erase u
  let extra (z : V) : ℕ := if z ∈ S then 0 else 1
  have uj : u ∈ J := mem_insert_of_mem hu
  have size : H.card = (S ∪ U).card := by
    have h := card_erase_add_one uj
    rw [show J.card = (S ∪ U).card + 1 from card_insert_of_notMem hy] at h
    exact Nat.add_right_cancel h
  -- Removing u leaves its own extra unit available for the terminal estimate.
  have bonus : extra u + (∑ z ∈ H, extra z) = 2 := by
    rw [show H = J.erase u from rfl,add_sum_erase _ _ uj]
    have ys : y ∉ S := fun h => hy (mem_union_left _ h)
    have old : (∑ z ∈ S, extra z) = 0 := sum_eq_zero fun _ hz => ite_eq_left hz
    have new : (∑ z ∈ U, extra z) = 1 := by
      calc
        _ = ∑ _z ∈ U, 1 := sum_congr rfl fun _ hz => ite_eq_right (Finset.disjoint_right.mp su hz)
        _ = 1 := by simp [one]
    unfold J
    rw [sum_insert hy,sum_union su,old,new,show extra y = 1 from ite_eq_right ys]
    rfl
  have rows := sum_le_sum (s := H) fun z hz =>
    three_columns d ht (Finset.disjoint_right.mp aj (mem_of_mem_erase hz))
      (Finset.disjoint_right.mp bj (mem_of_mem_erase hz))
      (Finset.disjoint_right.mp zj (mem_of_mem_erase hz)) aY bY zY ab az bz
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    size,Nat.mul_comm _ k] at rows
  change _ ≤ _ + (∑ z ∈ H, extra z) at rows
  let hit : ℕ := if Hits G u A then 1 else 0
  have acount : (piecesAt G A ((S ∪ U).erase f)).card ≤ (piecesAt G A H).card + hit := by
    have sub : piecesAt G A ((S ∪ U).erase f) ⊆ insert u (piecesAt G A H) := by
      intro z hz
      obtain ⟨h,e⟩ := mem_piecesAt.mp hz
      by_cases ne : z = u
      · exact mem_insert.mpr (.inl ne)
      exact mem_insert_of_mem (mem_piecesAt.mpr
        ⟨mem_erase.mpr ⟨ne,mem_insert_of_mem (mem_of_mem_erase h)⟩,e⟩)
    by_cases e : Hits G u A
    · rw [show hit = 1 from ite_eq_left e]
      exact (card_le_card sub).trans (card_insert_le ..)
    rw [show hit = 0 from ite_eq_right e,Nat.add_zero]
    apply card_le_card
    intro z hz
    exact (mem_insert.mp (sub hz)).resolve_left (fun eq => e (eq ▸ (mem_piecesAt.mp hz).2))
  -- Both cases leave one unit unused after charging A and both sets of tags.
  have terminal : hit + 1 + (Budget.tags G C u).card + (Budget.tags G C c).card ≤ k + extra u := by
    by_cases marked : (Budget.tags G C c).Nonempty
    · obtain ⟨L,D,paid⟩ := few marked
      have hx : hit ≤ extra u := by
        by_cases e : Hits G u A
        · rw [show hit = 1 from ite_eq_left e,
            show extra u = 1 from ite_eq_right (Finset.disjoint_right.mp su (paid e))]
        rw [show hit = 0 from ite_eq_right e]
        exact Nat.zero_le _
      omega
    rw [not_nonempty_iff_eq_empty.mp marked,card_empty,Nat.add_zero]
    have hA : hit ≤ capacity G u A := by
      by_cases e : Hits G u A
      · rw [show hit = 1 from ite_eq_left e]
        exact capacity_positive e
      rw [show hit = 0 from ite_eq_right e]
      exact Nat.zero_le _
    exact (Nat.add_le_add_right (Nat.add_le_add_right hA _) _).trans
      (terminal_leaf d ht (Finset.disjoint_right.mp aj uj) (Finset.disjoint_right.mp zj uj)
        aY zY az cY cz co ca uc classes marked)
  have a := contact_load G A H
  have b' := contact_load G B H
  unfold loadAt at a b'
  change k ≤ (piecesAt G B H).card + 1 at bLow
  change k*(S ∪ U).card ≤ (∑ z ∈ H, capacity G z Z) + _ + _ at low
  omega

end Wow199.Alpha.Road

end

/- TwinFinish -/
section
/- Keep the direction in which both frozen runs are crossed. The
   exceptional contact of the last vertex of the second run is counted
   only after the simultaneous two-opening obstruction is proved. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross Wow199.Budget
namespace Wow199.Alpha.Road

/-- An exposed representative v lies on the side ending at the universal
    vertex. The other side starts at u and finishes at its entry label z. -/
structure Opening {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (p q : ℕ → V) (n r t j : ℕ) (Y U : Finset V) (v z : V)
    (L H : Finset (Option V)) : Prop where
  left : Six.Route (K3.plus (shelter G p r)) L (some v) none
  right : Six.Route (K3.plus (shelter G p r)) H (some (q t)) (some z)
  ld : Disjoint L ((run q t).image some)
  hd : Disjoint H ((run q t).image some)
  dis : Disjoint L H
  cover : base q n ⊆ L ∪ (run q t).image some ∪ H
  allow : L ∪ (run q t).image some ∪ H ⊆ base q n ∪ (middle p q r t j Y U).image some

namespace Strike
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p q : ℕ → V}
  {w x y v z : V} {n r t j i b k : ℕ} {R S Y U : Finset V}
  {L H A B : Finset (Option V)} {e h : Option V}

omit [Fintype V] in
private theorem keep_first (path : Six.Route (K3.plus (shelter G p r)) A e h) :
    Six.Route (mask G (run p r) (p r)) A e h := by
  have sub : K3.plus (shelter G p r) ≤ mask G (run p r) (p r) := by
    intro a b edge
    cases a with
    | none =>
      cases b with
      | none => exact (show False from edge).elim
      | some y => exact ⟨trivial,by simp,fun _ => mem_insert_self ..⟩
    | some x =>
      cases b with
      | none => exact ⟨trivial,fun _ => mem_insert_self ..,by simp⟩
      | some y =>
        have adj : (shelter G p r).Adj x y := edge
        refine ⟨adj.1,?_,?_⟩
        · intro hx
          have := adj.2.1 (by simpa using hx)
          simpa [doors] using this.symm
        intro hy
        have := adj.2.2 (by simpa using hy)
        simpa [doors] using this.symm
  obtain ⟨l,hl,rfl,he⟩ := path
  exact ⟨l,⟨hl.1,hl.2.1,hl.2.2.imp (fun _ _ e => sub e)⟩,rfl,he⟩

theorem mid_out (_a : Strike G w p q n r t j R S Y U)
    (hv : v ∈ middle p q r t j Y U) : v ∉ run p r ∪ run q t :=
  fun h => (mem_union.mp h).elim (fun m =>
    (mem_sdiff.mp (mem_region.mp hv).1).2 (mem_union_left _ m)) (mem_region.mp hv).2.2

theorem at_door (a : Strike G w p q n r t j R S Y U)
    (hv : v ∈ middle p q r t j Y U)
    (sub : (run q t).image some ⊆ A)
    (path : Six.Route (shield G p q r t) A (some v) (some (q t))) :
    ∃ L H, Six.Route (K3.plus (shelter G p r)) L (some v) none ∧
      Six.Route (K3.plus (shelter G p r)) H (some (q t)) (some (q t)) ∧
      Disjoint L ((run q t).image some) ∧ Disjoint H ((run q t).image some) ∧
      Disjoint L H ∧ L ∪ (run q t).image some ∪ H = A := by
  have hm := mem_image_of_mem some a.first.last
  have out := (a.roots_free (mem_insert_of_mem a.first.sep)).2
  obtain ⟨_,L,H,e,f,pair,left,right,ld,hd,dis,eq⟩ :=
    split_mask (by simpa using (mem_region.mp hv).2.2) (by simpa using out)
      ⟨_,hm,sub hm⟩ path
  obtain ⟨he,hf⟩ := pair.resolve_right (by
    rintro ⟨h,_⟩
    exact Finset.disjoint_left.mp dis (h ▸ left.last) right.last)
  subst e
  subst f
  exact ⟨L,H,left,right,ld,hd,dis,eq sub⟩

theorem all_in_first (a : Strike G w p q n r t j R S Y U)
    (cover : base q n ⊆ A ∪ B) (dis : Disjoint A B)
    (hx : x ∈ middle p q r t j Y U) (hz : z ∈ insert (q j) (S ∪ U))
    (door : some (q t) ∈ A)
    (tail : Six.Route (shield G p q r t) B (some x) (some z)) :
    (run q t).image some ⊆ A := by
  intro u hu
  refine (mem_union.mp (cover (core_sub a.first hu))).resolve_right ?_
  intro h
  have ht := (split_mask (by simpa using (mem_region.mp hx).2.2)
    (by simpa using (a.roots_free hz).2) ⟨_,hu,h⟩ tail).1
  exact Finset.disjoint_left.mp dis door ht

theorem directed (a : Strike G w p q n r t j R S Y U) [NeZero b]
    (l : Loom (shield G p q r t) ((middle p q r t j Y U).image some)
      ((insert (q j) (S ∪ U)).image some) b)
    (eq : l.P = base q n) {d h : Fin b} (door : l.exit (h-1) = some (q t))
    (hz : z ∈ insert (q j) (S ∪ U)) (label : l.exit (d-1) = some z)
    (hv : v ∈ middle p q r t j Y U)
    (layout : Layout (shield G p q r t) l.P (l.P ∪ (middle p q r t j Y U).image some)
      l.seps {d})
    (stop : ∀ i, layout.stop i 0 = l.exit i) (tip : layout.tip d = some v)
    (others : ∀ i, i ≠ d → layout.tip i = l.first i) :
    ∃ L H, Opening G p q n r t j Y U v z L H := by
  by_cases same : d = h
  · subst h
    obtain ⟨P,cover,allow,path⟩ := layout.one_route
    rw [eq] at cover allow
    rw [tip,stop,door] at path
    obtain ⟨L,H,left,right,ld,hd,dis,full⟩ :=
      a.at_door hv ((core_sub a.first).trans cover) path
    have ez := Option.some.inj (label.symm.trans door)
    subst z
    exact ⟨L,H,left,right,ld,hd,dis,by rwa [full],by rwa [full]⟩
  obtain ⟨A,B,cover,allow,dis,head,tail⟩ := layout.next_cut same
  rw [eq] at cover allow
  rw [tip,stop,door] at head
  rw [others h (Ne.symm same),stop,label] at tail
  have fst := l.fst_sub h
  obtain ⟨x,hx,he⟩ := mem_image.mp fst
  have step := l.enter (h-1)
  rw [sub_add_cancel,door] at step
  rw [← he] at tail
  have sub := a.all_in_first cover dis hx hz head.last tail
  obtain ⟨L,H,left,right,ld,hd,lh,full⟩ := a.at_door hv sub head
  have dx : Disjoint (L ∪ (run q t).image some ∪ H) B := full.symm ▸ dis
  obtain ⟨ll,hb⟩ := disjoint_union_left.mp dx
  obtain ⟨lb,qb⟩ := disjoint_union_left.mp ll
  have ed : (K3.plus (shelter G p r)).Adj (some (q t)) (some x) := by
    rw [he]
    exact step.1
  refine ⟨L,H ∪ B,left,right.join (unmask_route tail) hb ed,ld,
    disjoint_union_left.mpr ⟨hd,qb.symm⟩,disjoint_union_right.mpr ⟨lh,lb⟩,?_,?_⟩
  · rwa [← union_assoc,full]
  rwa [← union_assoc,full]

theorem base_eq (a : Strike G w p q n r t j R S Y U) : base q n = base p n := by
  ext z
  rw [mem_base,mem_base]
  cases z with
  | none => exact ⟨fun _ => ⟨0,Nat.zero_le _,rfl⟩,fun _ => ⟨0,Nat.zero_le _,rfl⟩⟩
  | some z => rw [on_rise_some,on_rise_some,a.reach.same]

theorem outside_parts (a : Strike G w p q n r t j R S Y U)
    (hv : v ∈ middle p q r t j Y U) (hz : z ∈ insert (q j) (S ∪ U))
    (o : Opening G p q n r t j Y U v z L H) :
    Disjoint H ((run p r).image some) ∧
    Disjoint ((run q t).image some) ((run p r).image some) ∧
    ∃ D E, Disjoint D ((run p r).image some) ∧ Disjoint E ((run p r).image some) ∧
      Disjoint D E ∧ Six.Route (K3.plus G) D (some v) (some (p r)) ∧
      Six.Route (K3.plus G) E none none ∧ D ∪ (run p r).image some ∪ E = L := by
  have hd : Disjoint H ((run p r).image some) :=
    out_of_none o.dis o.left.last
      (by simpa using (a.roots_free (mem_insert_of_mem a.first.sep)).1)
      (by simpa using (a.roots_free hz).1) (keep_first o.right)
  have qd : Disjoint ((run q t).image some) ((run p r).image some) :=
    (disjoint_image (Option.some_injective V)).mpr (Finset.disjoint_left.mpr
      (fun _ hq hx => (mem_sdiff.mp (a.run_sub hq)).2 (mem_union_left _ hx)))
  have sub : (run p r).image some ⊆ L := by
    have sub := core_sub a.guard.first
    rw [← a.base_eq] at sub
    intro x hx
    exact (mem_union.mp ((mem_union.mp (o.cover (sub hx))).resolve_right
      (Finset.disjoint_right.mp hd hx))).resolve_right (Finset.disjoint_right.mp qd hx)
  exact ⟨hd,qd,into_none sub ⟨_,a.guard.first.last⟩ (notMem_union.mp (a.mid_out hv)).1
    (keep_first o.left)⟩

/-- Opening at the new root y reverses the entire second run.
    This use of the universal vertex consumes it exactly once. -/
theorem clear_left (a : Strike G w p q n r t j R S Y U)
    (hv : v ∈ middle p q r t j Y U) (hz : z ∈ insert (q j) (S ∪ U))
    (o : Opening G p q n r t j Y U v z L H) :
    ¬Hits G v (loose G p r) := by
  obtain ⟨hx,qx,D,E,dx,ex,de,left,last,full⟩ := a.outside_parts hv hz o
  have ld := o.ld
  have lh := o.dis
  rw [← full] at ld lh
  obtain ⟨hdq,eq⟩ := disjoint_union_left.mp ld
  obtain ⟨hdh,eh⟩ := disjoint_union_left.mp lh
  have dq := (disjoint_union_left.mp hdq).1
  have dh := (disjoint_union_left.mp hdh).1
  have dis : Disjoint (E ∪ (run q t).image some) H :=
    disjoint_union_left.mpr ⟨eh,o.hd.symm⟩
  have throughQ := unmask_route (keep_first a.second_line)
  have tail := unmask_route (keep_first o.right)
  have valid : ∃ u ∈ S ∪ U, Six.Route (K3.plus G) (E ∪ (run q t).image some ∪ H)
      none (some u) := by
    rcases mem_insert.mp hz with rfl | hz'
    · exact ⟨_,a.first.sep,(last.join throughQ.back eq (by trivial)).join
        tail.back dis a.edge.1⟩
    exact ⟨_,hz',(last.join throughQ eq (by trivial)).join tail dis a.second_link.1⟩
  obtain ⟨s,hs,right⟩ := valid
  refine a.guard.min.no_route_hit a.guard.road a.guard.first a.guard.hit
    (mem_insert_of_mem (mem_image_of_mem _ hs)) dx
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨ex,qx⟩,hx⟩)
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨de,dq⟩,dh⟩) left right ?_ ?_
  · rw [← union_assoc,← union_assoc,full,← a.base_eq]
    exact o.cover
  rw [← union_assoc,← union_assoc,full,← a.base_eq]
  exact o.allow.trans (union_subset_union (Subset.refl _) (image_subset_image sdiff_subset))

theorem conceal_old (a : Strike G w p q n r t j R S Y U)
    (hv : v ∈ middle p q r t j Y U) (hz : z ∈ insert (q j) (S ∪ U))
    (o : Opening G p q n r t j Y U v z L H)
    (ec : G.Adj (q (t-1)) v) : z ∈ S ∪ U := by
  apply (mem_insert.mp hz).resolve_left
  intro he
  subst z
  have e : (shelter G p r).Adj v (q (t-1)) :=
    ⟨ec.symm,fun h => ((notMem_union.mp (a.mid_out hv)).1 h).elim,
      fun h => ((mem_sdiff.mp (a.run_sub a.first.last)).2 (mem_union_left _ h)).elim⟩
  have path := (o.left.back.join a.second_line.back o.ld e).join o.right.back
    (disjoint_union_left.mpr ⟨o.dis,o.hd.symm⟩) a.edge
  exact a.old_blocked o.cover o.allow (mem_insert_self ..)
    (mem_insert_of_mem (mem_image_of_mem _ a.first.sep)) path

/-- Once the last point of Q is joined to v, either end of the other
    piece can traverse X. The opposite end must then not be in S. -/
theorem conceal_test (a : Strike G w p q n r t j R S Y U)
    (hv : v ∈ middle p q r t j Y U) (hz : z ∈ insert (q j) (S ∪ U))
    (o : Opening G p q n r t j Y U v z L H)
    (ec : G.Adj (q (t-1)) v)
    (tail : Six.Route (K3.plus G) H (some x) (some y)) (hy : y ∈ S) :
    ¬Hits G x (moving G p r) := by
  intro hit
  obtain ⟨hx,qx,D,E,dx,ex,de,left,last,full⟩ := a.outside_parts hv hz o
  obtain ⟨a₁,a₂,ex₁,core,ex₂⟩ := a.guard.road.from_hit a.guard.first hit
  have ld := o.ld
  rw [← full] at ld
  obtain ⟨hdq,eq⟩ := disjoint_union_left.mp ld
  have dq := (disjoint_union_left.mp hdq).1
  have throughQ := unmask_route (keep_first a.second_line)
  have path := (last.join throughQ eq (by trivial)).join left
    (disjoint_union_left.mpr ⟨de.symm,dq.symm⟩) ec
  have all := path.join core.back
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨ex,qx⟩,dx⟩) ex₂.symm
  have eq' : E ∪ (run q t).image some ∪ D ∪ (run p r).image some =
      L ∪ (run q t).image some := by rw [← full]; ac_rfl
  rw [eq'] at all
  have merged := all.join tail (disjoint_union_left.mpr ⟨o.dis,o.hd.symm⟩) ex₁.symm
  have cover := o.cover
  have allow := o.allow
  rw [a.base_eq] at cover allow
  exact a.guard.road.old_path a.guard.first (U := U) cover
    (allow.trans (union_subset_union (Subset.refl _) (image_subset_image sdiff_subset)))
    (mem_insert_self ..) (mem_insert_of_mem (mem_image_of_mem _ hy)) merged

theorem conceal_eq (a : Strike G w p q n r t j R S Y U)
    (hs : CutBound G k) (cx : K3.Clique G (run p r)) (orig : advance G p n Y r = U)
    (size : (S ∪ U).card = k+1) (one : U.card = 1)
    (hv : v ∈ middle p q r t j Y U) (hz : z ∈ insert (q j) (S ∪ U)) (zf : z ≠ p r)
    (o : Opening G p q n r t j Y U v z L H)
    (ec : G.Adj (q (t-1)) v) :
    z = q t ∧ (Hits G (q t) (moving G p r) → q t ∈ U) := by
  have old := a.conceal_old hv hz o ec
  have tail := unmask_route (keep_first o.right)
  have zreal := a.conceal_test hv hz o ec tail
  have ureal := a.conceal_test hv hz o ec tail.back
  have throughU := a.guard.hit
  rcases mem_union.mp a.first.sep with su | uu
  · have nz := ureal su
    have sz := (mem_union.mp old).resolve_right (fun h => nz (throughU _ h))
    have nu := zreal sz
    refine ⟨?_,fun h => (nu h).elim⟩
    have uf : q t ≠ p r := by
      have door := (a.guard.end_block a.reach a.start).1
      exact fun eq => a.pathG.path.ne a.first.le (Nat.sub_le n r)
        (a.later.trans a.before).ne (eq.trans door.symm)
    let T := (S ∪ U).erase (p r)
    let M := piecesAt G (moving G p r) T
    have small : (T \ M).card ≤ 1 := by
      have upper : M ⊆ T := fun _ h => (mem_piecesAt.mp h).1
      have eq : T.card = k := by
        unfold T
        rw [card_erase_of_mem (mem_union_left _ a.guard.first.sep),size,
          Nat.add_sub_cancel]
      have lower : k ≤ M.card + 1 := a.left_column hs cx orig
      rw [card_sdiff_of_subset upper,eq]
      omega
    exact card_le_one.mp small _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨zf,old⟩,fun h =>
      nz (mem_piecesAt.mp h).2⟩) _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨uf,a.first.sep⟩,fun h =>
        nu (mem_piecesAt.mp h).2⟩)
  have uz := (mem_union.mp old).resolve_left (fun h => zreal h (throughU _ uu))
  exact ⟨card_le_one.mp one.le _ uz _ uu,fun _ => uu⟩

/-- Both required openings must be realized in one layout. The side
    ending at u contains Q, so its complementary side is untouched. -/
theorem cross_two (a : Strike G w p q n r t j R S Y U)
    (cover : base q n ⊆ A ∪ B)
    (allow : A ∪ B ⊆ base q n ∪ (middle p q r t j Y U).image some)
    (dis : Disjoint A B) (hv : v ∈ middle p q r t j Y U)
    (hx : x ∈ middle p q r t j Y U) (hz : z ∈ S ∪ U)
    (ec : G.Adj (q (t-1)) v) (eu : G.Adj (q t) x)
    (tail : Six.Route (shield G p q r t) A (some v) (some z))
    (head : Six.Route (shield G p q r t) B (some x) (some (q t))) : False := by
  have sub := a.all_in_first (A := B) (B := A) (by rwa [union_comm])
    dis.symm hv (mem_insert_of_mem hz) head.last tail
  obtain ⟨L,H,left,right,ld,hd,lh,full⟩ := a.at_door hx sub head
  have es : (shelter G p r).Adj (q t) x :=
    ⟨eu,fun h => (a.guard.run_not_root h a.first.sep).elim,
      fun h => ((notMem_union.mp (a.mid_out hx)).1 h).elim⟩
  have ev : (shelter G p r).Adj (q (t-1)) v :=
    ⟨ec,fun h => ((mem_sdiff.mp (a.run_sub a.first.last)).2 (mem_union_left _ h)).elim,
      fun h => ((notMem_union.mp (a.mid_out hv)).1 h).elim⟩
  have mid := (right.join left lh.symm es).join a.second_line
    (disjoint_union_left.mpr ⟨hd,ld⟩) (by trivial)
  have heq : H ∪ L ∪ (run q t).image some = B := by rw [← full]; ac_rfl
  rw [heq] at mid
  have path := mid.join (unmask_route tail) dis.symm ev
  rw [union_comm] at path
  exact a.old_blocked cover allow (mem_insert_of_mem (mem_image_of_mem _ a.first.sep))
    (mem_insert_of_mem (mem_image_of_mem _ hz)) path

variable [NeZero b]
  {l : Loom (shield G p q r t) ((middle p q r t j Y U).image some)
    ((insert (q j) (S ∪ U)).image some) b}
  {m : Fin b → ℕ} {f : Fin b → V} {C : Fin b → Finset V}

theorem rep_open (a : Strike G w p q n r t j R S Y U)
    (eq : l.P = base q n) (ready : Ready l m)
    (labels : ∀ i, f i ∈ insert (q j) (S ∪ U) ∧ f i ≠ p r ∧ l.exit (i-1) = some (f i))
    (door : ∃ h, f h = q t)
    {d : Fin b} (hv : v ∈ middle p q r t j Y U) (top : some v ∈ l.top m d) :
    ∃ L H, Opening G p q n r t j Y U v (f d) L H := by
  obtain ⟨h,hh⟩ := door
  obtain ⟨shift,_⟩ := ready.expose top
  obtain ⟨layout,stop,tip,others⟩ := shift.solo_tips ready.valid ready.apart
  exact a.directed l eq ((labels h).2.2.trans (congrArg some hh))
    (labels d).1 (labels d).2.2 hv layout stop tip others

theorem few (a : Strike G w p q n r t j R S Y U)
    (hs : CutBound G k) (cx : K3.Clique G (run p r)) (orig : advance G p n Y r = U)
    (size : (S ∪ U).card = k+1) (one : U.card = 1)
    (eq : l.P = base q n) (ready : Ready l m) (inj : Function.Injective f)
    (labels : ∀ i, f i ∈ insert (q j) (S ∪ U) ∧ f i ≠ p r ∧ l.exit (i-1) = some (f i))
    (door : ∃ h, f h = q t)
    (sub : ∀ d, C d ⊆ middle p q r t j Y U)
    (top : ∀ d, ∀ v ∈ C d, some v ∈ l.top m d)
    (hit : (tags G C (q (t-1))).Nonempty) :
    (tags G C (q (t-1))).card ≤ 1 ∧ (tags G C (q t)).card ≤ 2 ∧
      (Hits G (q t) (moving G p r) → q t ∈ U) := by
  have unique : ∀ d ∈ tags G C (q (t-1)), f d = q t ∧
      (Hits G (q t) (moving G p r) → q t ∈ U) := by
    intro d hd
    obtain ⟨v,hv,ec⟩ := mem_tags.mp hd
    obtain ⟨L,H,o⟩ := a.rep_open eq ready labels door (sub d hv) (top d v hv)
    exact a.conceal_eq hs cx orig size one (sub d hv) (labels d).1 (labels d).2.1 o ec
  obtain ⟨d,hd⟩ := hit
  obtain ⟨fd,paid⟩ := unique d hd
  refine ⟨card_le_one.mpr (fun i hi j hj =>
    inj ((unique i hi).1.trans (unique j hj).1.symm)),?_,paid⟩
  have two : (tags G C (q t)).image f ⊆ ({q t,q j} : Finset V) := by
    intro z hz
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    by_cases eh : f h = q t
    · exact mem_insert.mpr (.inl eh)
    by_cases ej : f h = q j
    · exact mem_insert_of_mem (mem_singleton.mpr ej)
    have ne : d ≠ h := fun e => eh (e ▸ fd)
    have old := (mem_insert.mp (labels h).1).resolve_left ej
    obtain ⟨v,hv,ec⟩ := mem_tags.mp hd
    obtain ⟨x,hx,eu⟩ := mem_tags.mp hh
    obtain ⟨left,_⟩ := ready.expose (top d v hv)
    obtain ⟨right,clear⟩ := ready.expose (top h x hx)
    obtain ⟨layout,stop,_,ti,th,_⟩ :=
      left.dual_with right ready.valid ready.apart ne (ready.compatible left clear ne)
    obtain ⟨A,B,cover,allow,dis,hA,hB⟩ := layout.two_routes ne
    rw [ti,stop,(labels h).2.2] at hA
    rw [th,stop,(labels d).2.2,fd] at hB
    rw [eq] at cover allow
    exact (a.cross_two cover allow dis (sub d hv) (sub h hx) old ec eu hA hB).elim
  have bound := (card_le_card two).trans (card_insert_le ..)
  rw [card_image_of_injective _ inj,card_singleton] at bound
  exact bound

theorem root_disjoint (a : Strike G w p q n r t j R S Y U) :
    Disjoint (insert (q j) (S ∪ U)) (run p r ∪ run q t) :=
  Finset.disjoint_left.mpr fun _ hz => notMem_union.mpr (a.roots_free hz)

theorem covers (_a : Strike G w p q n r t j R S Y U) (v : V) (hv : v ∈ Y) :
    v ∈ insert (q j) (S ∪ U) ∨ v ∈ run p r ∨ v ∈ run q t ∨ v ∈ middle p q r t j Y U := by
  by_cases h : v ∈ insert (q j) (S ∪ U)
  · exact .inl h
  by_cases x : v ∈ run p r
  · exact .inr (.inl x)
  by_cases y : v ∈ run q t
  · exact .inr (.inr (.inl y))
  exact .inr (.inr (.inr (mem_region.mpr ⟨mem_sdiff.mpr ⟨hv,fun e =>
    (mem_union.mp e).elim x (fun hu => h (mem_insert_of_mem (mem_union_right _ hu)))⟩,
    fun e => h (mem_insert.mpr (.inl e)),y⟩)))

theorem finish_rows (a : Strike G w p q n r t j R S Y U)
    (hs : CutBound G k) (ht : TreeBound G k) (four : 4 ≤ k)
    (cx : K3.Clique G (run p r)) (cq : K3.Clique G (run q t))
    (orig : advance G p n Y r = U)
    (uni : advance (shelter G p r) q n (Y \ (run p r ∪ U)) t = {q j})
    (size : (S ∪ U).card = k+1) (one : U.card = 1)
    (eq : l.P = base q n) (ready : Ready l m) (inj : Function.Injective f)
    (labels : ∀ i, f i ∈ insert (q j) (S ∪ U) ∧ f i ≠ p r ∧ l.exit (i-1) = some (f i))
    (door : ∃ h, f h = q t)
    (book : Ledger (shield G p q r t) ((middle p q r t j Y U).image some)
      ((insert (q j) (S ∪ U)).image some) b)
    (hb : (S ∪ U).card = b) (skip : ∀ i, book.f i 0 ≠ some (q t))
    (sub : ∀ d, book.C d ⊆ l.top m d) : False := by
  let X := run p r
  let Q := run q t
  let J := insert (q j) (S ∪ U)
  let Z := middle p q r t j Y U
  let A := moving G p r
  let B := moving (shelter G p r) q t
  have zxq : Disjoint Z (X ∪ Q) := Finset.disjoint_left.mpr fun _ hv => a.mid_out hv
  have jxq : Disjoint J (X ∪ Q) := a.root_disjoint
  have zy : Z ⊆ Y := sdiff_subset.trans sdiff_subset
  have qs : Q ⊆ Y \ (X ∪ U) := a.run_sub
  have az' : Apart G A (Y \ (X ∪ U)) := a.left_apart_rest orig
  have bz : Apart G B Z := by
    unfold Z middle region
    rw [← singleton_union,union_comm {q j}]
    exact a.right_apart_rest uni
  have az : Apart G A Z := ⟨az'.1.mono_right sdiff_subset,fun _ h _ g =>
    az'.2 _ h _ (mem_region.mp g).1⟩
  have bsub : B ⊆ Y \ (X ∪ U) := a.right_sub.trans qs
  have ab : Apart G A B := ⟨az'.1.mono_right bsub,fun _ h _ g => az'.2 _ h _ (bsub g)⟩
  have aj : Disjoint A J := jxq.symm.mono_left (a.left_sub.trans subset_union_left)
  have bj : Disjoint B J := jxq.symm.mono_left (a.right_sub.trans subset_union_right)
  choose C hC ce _ using fun i => take_some (book.classes.1 i)
  have top : ∀ i, ∀ v ∈ C i, some v ∈ l.top m i := by
    intro i v hv
    apply sub i
    rw [ce i]
    exact mem_image_of_mem _ hv
  have miss : ∀ i, ∀ x ∈ X, ¬Hits G x (C i) := by
    rintro i x hx ⟨v,hv,e⟩
    obtain ⟨L,H,o⟩ := a.rep_open eq ready labels door (hC i hv) (top i v hv)
    have m := a.clear_left (hC i hv) (labels i).1 o
    rw [a.guard.road.loose_all a.guard.first cx] at m
    exact m ⟨x,hx,e.symm⟩
  have sole : ∀ i, ∀ x ∈ Q, Hits G x (C i) → x = q (t-1) := by
    rintro i x hx ⟨v,hv,e⟩
    by_contra ne
    exact bz.2 _ (a.right_nonfinal cq hx ne) _ (hC i hv) e
  obtain ⟨classes,low⟩ := twin_ledger a.guard.road.sides hs zy a.mid_dis.symm jxq zxq
    a.covers (mem_insert_of_mem a.first.sep) book hb skip C (fun i => (ce i).symm) miss sole
  have c := a.first.last
  have cw := qs c
  refine twin_rows a.guard.road.sides ht four one (a.guard.extra.disjoint a.guard.road)
    a.first.sep a.outside a.guard.first.sep
    (a.left_sub.trans (a.guard.road.part_sub a.guard.first)) (bsub.trans sdiff_subset) zy
    ab az bz aj bj a.mid_dis (a.left_column hs cx orig) (a.right_column hs cq uni)
    (mem_sdiff.mp cw).1 (Finset.disjoint_right.mp jxq (mem_union_right _ c))
    (Finset.disjoint_right.mp zxq (mem_union_right _ c)) (Finset.disjoint_right.mp az'.1 cw)
    ?_ a.second_link.1.symm classes low ?_
  · rintro ⟨v,hv,ev⟩
    exact az'.2 _ hv _ cw ev.symm
  exact a.few hs cx orig size one eq ready inj labels door hC top

/-- The double configuration is impossible with one original promotion
    at a minimum separator and no unused independence in the middle. -/
theorem impossible (a : Strike G w p q n r t j R S Y U)
    (hs : CutBound G k) (ht : TreeBound G k) (four : 4 ≤ k)
    (cx : K3.Clique G (run p r)) (cq : K3.Clique G (run q t))
    (orig : advance G p n Y r = U)
    (uni : advance (shelter G p r) q n (Y \ (run p r ∪ U)) t = {q j})
    (size : (S ∪ U).card = k+1) (one : U.card = 1)
    (bound : K3.independenceNumber G ((Y \ (run p r ∪ U)) \ (run q t ∪ {q j})) ≤ k+1) :
    False := by
  obtain ⟨l,eq,skip,f,inj,labels,door⟩ := a.twin_loom (by omega : 2 ≤ k+1) size
  have tight : l.tight := by
    have lim : ∀ A ⊆ middle p q r t j Y U, Stable G A → A.card ≤ k+1 := by
      intro T hT st
      unfold middle region at hT
      rw [← singleton_union,union_comm {q j}] at hT
      exact (stable_le_independence hT st).trans bound
    intro J hJ st
    apply lift_indep lim J hJ
    intro x hx y hy e
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hJ hx)
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (hJ hy)
    exact st _ hx _ hy (twin_edge (a.mid_out hv) (a.mid_out hs) e)
  obtain ⟨m,ready,minimal⟩ := l.best tight
  obtain ⟨rib,rf,rB⟩ := ready.ribbon_labeled minimal
  obtain ⟨book,bf,sub⟩ := rib.ledger_labeled
  rw [rB] at sub
  exact a.finish_rows hs ht four cx cq orig uni size one eq ready inj labels door
    book size (by rw [bf,rf]; exact skip) sub

end Strike
end Wow199.Alpha.Road

namespace Wow199.Alpha.OneContact
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V} {p : ℕ → V} {n r j k : ℕ} {R S Y : Finset V}

theorem impossible (d : OneContact G w p n k R S Y r j)
    (hc : G.Connected) (hs : CutBound G k) (ht : TreeBound G k) : False := by
  obtain ⟨q,t,i,a⟩ := d.strike hc hs ht
  obtain ⟨cx,cq,uni,bd⟩ := d.double hc hs ht a
  exact a.impossible hs ht d.four cx cq d.unique uni d.count (card_singleton _) bd.le

end Wow199.Alpha.OneContact

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k n : ℕ} {w u : V} {p : ℕ → V} {R S Y I H : Finset V}

theorem Configuration.five_above (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) : ∃ A, Stable G A ∧ k+5 ≤ A.card := by
  by_contra! h
  obtain ⟨q,r,j,one⟩ := d.one_at_four hp hc hk hs ht
    (fun A hi => Nat.le_of_lt_succ (h A hi))
  exact one.impossible hc hs ht

/-- If the independence number is at most four above the lower bound
    on connectivity, the graph has a Hamiltonian path. -/
theorem trace_of_stability_four (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ A : Finset V, Stable G A → A.card ≤ k+4) : Trace G := by
  by_contra no
  have four : 4 ≤ k := by
    by_contra! small
    exact no (small_connectivity hc hk hs ht (by omega))
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,u,b⟩ := barrier_at hc hk hs ht no w
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece b.path b.outside hk hs ht
  obtain ⟨A,hA,h⟩ := d.five_above b.path hc four hs ht
  have := ha A hA
  omega

end Wow199

end

/- TwinTail -/
section
/- Close the first run from its last point. At the new second label
   the return across Q has to be reversed before choosing the exit of X. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross Wow199.Budget
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p q : ℕ → V}
  {w v z : V} {n r t j : ℕ} {R S Y U : Finset V}
  {D N H : Finset (Option V)}

/-- The free end of the return path is either an original root or a
    contact of the first run. In the latter case traverse X towards
    this contact and reverse the return path. -/
theorem forbid_tail (a : Strike G w p q n r t j R S Y U)
    (cx : K3.Clique G (run p r)) (miss : ¬Hits G (p r) (moving G p r))
    (hz : z ∈ insert (q j) (S ∪ U))
    (head : Six.Route (K3.plus G) D (some (p r)) (some v))
    (ec : G.Adj v (p (r-1)))
    (last : Six.Route (K3.plus G) N none none)
    (tail : Six.Route (K3.plus G) H (some (q t)) (some z))
    (dx : Disjoint D ((run p r).image some))
    (nx : Disjoint N ((run p r).image some)) (dn : Disjoint D N)
    (ld : Disjoint (D ∪ (run p r).image some ∪ N) ((run q t).image some))
    (hd : Disjoint H ((run q t).image some))
    (lh : Disjoint (D ∪ (run p r).image some ∪ N) H)
    (cover : base q n ⊆ D ∪ (run p r).image some ∪ N ∪ (run q t).image some ∪ H)
    (allow : D ∪ (run p r).image some ∪ N ∪ (run q t).image some ∪ H ⊆
      base q n ∪ (middle p q r t j Y U).image some) : False := by
  obtain ⟨dq,nq⟩ := disjoint_union_left.mp ld
  obtain ⟨dh,nh⟩ := disjoint_union_left.mp lh
  have qpath : Six.Route (K3.plus G) ((run q t).image some)
      (some (q 0)) (some (q (t-1))) :=
    through (block_route a.pathG.path.toLine (Nat.zero_le _) (by have := a.first.le; omega))
  have qh := disjoint_union_left.mpr ⟨nh,hd.symm⟩
  have ret : ∃ s ∈ S ∪ U, Six.Route (K3.plus G) (N ∪ (run q t).image some ∪ H)
      none (some s) := by
    rcases mem_insert.mp hz with rfl | hz'
    · exact ⟨_,a.first.sep,(last.join qpath.back nq (by trivial)).join tail.back qh a.edge.1⟩
    exact ⟨_,hz',(last.join qpath nq (by trivial)).join tail qh a.second_link.1⟩
  obtain ⟨s,hs,right⟩ := ret
  have dis : Disjoint (D ∪ (run p r).image some) (N ∪ (run q t).image some ∪ H) :=
    disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨disjoint_union_left.mpr ⟨dn,nx.symm⟩,dq⟩,dh⟩
  rw [a.base_eq,union_assoc (D ∪ (run p r).image some) N,
    union_assoc (D ∪ (run p r).image some)] at cover allow
  have stop : ∀ {b}, b ∈ insert none (S.image some) →
      Six.Route (K3.plus G) (D ∪ (run p r).image some ∪ (N ∪ (run q t).image some ∪ H))
        (some (p r)) b → False := fun {_} hb h =>
    a.guard.road.old_path a.guard.first (U := U) cover
      (allow.trans (union_subset_union (Subset.refl _) (image_subset_image sdiff_subset)))
      (mem_insert_of_mem (mem_image_of_mem some a.guard.first.sep)) hb h
  rcases mem_union.mp hs with old | extra
  · obtain ⟨x,xpath⟩ := Arm.clique_rooted cx a.guard.first.last
    exact stop (mem_insert_of_mem (mem_image_of_mem some old))
      ((head.join (through xpath) dx ec).join right dis (by trivial))
  obtain ⟨x,hx,ex⟩ := a.guard.hit s extra
  have ne : p (r-1) ≠ x := by
    intro eq
    have pos := a.guard.first.pos
    have le := a.guard.first.le
    have link : G.Adj (p (r-1)) (p r) := by
      simpa only [Nat.sub_add_cancel pos] using a.guard.road.path.adj (r-1) (by omega)
    exact miss ⟨_,hx,eq ▸ link.symm⟩
  have xpath := clique_ends cx a.guard.first.last (a.left_sub hx) ne
  exact stop (mem_insert_self ..) ((head.join (through xpath) dx ec).join right.back dis ex.symm)

end Wow199.Alpha.Road.Strike

end
