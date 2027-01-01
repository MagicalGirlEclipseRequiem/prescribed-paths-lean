import PrescribedPaths.Zones
import PrescribedPaths.ArmBundle
import PrescribedPaths.ColorPair

/- Layer -/
section
open SimpleGraph Finset
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V} {W U T H D M : Finset V}
  {col : V → C} {x : V} {i j : C}

omit [DecidableEq C] in
theorem Bundle.support (h : Bundle G M col W D U) : D ⊆ U ∧ U ⊆ W := by
  obtain ⟨f,hf⟩ := h
  exact ⟨hf.demanded,hf.subset⟩

omit [DecidableEq C] in
theorem Bundle.nonempty (h : Bundle G M col W D U) (hw : W.Nonempty) : U.Nonempty := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨x,hx⟩ := hw
  rw [← hf.cover] at hx
  obtain ⟨u,hu,_⟩ := mem_biUnion.mp hx
  exact ⟨u,hu⟩

omit [DecidableEq V] in
theorem in_own (col : V → C) (hx : x ∈ U) : x ∈ sliceOf col U (col x) :=
  mem_sliceOf.mpr ⟨hx,rfl⟩

omit [DecidableEq V] in
theorem sliceOf_disjoint (col : V → C) (W : Finset V) (h : i ≠ j) :
    Disjoint (sliceOf col W i) (sliceOf col W j) :=
  Finset.disjoint_left.mpr fun _ ha hb =>
    h ((mem_sliceOf.mp ha).2.symm.trans (mem_sliceOf.mp hb).2)

variable [Fintype C]

theorem sliceOf_biUnion (col : V → C) (W : Finset V) (f : C → Finset V)
    (h : ∀ c, f c ⊆ sliceOf col W c) (i : C) :
    sliceOf col (univ.biUnion f) i = f i := by
  ext x
  constructor
  · intro hx
    obtain ⟨h1,h2⟩ := mem_sliceOf.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h1
    have he : j = i := (mem_sliceOf.mp (h _ hj)).2.symm.trans h2
    exact he ▸ hj
  intro hx
  exact mem_sliceOf.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,(mem_sliceOf.mp (h _ hx)).2⟩

omit [Fintype C] in
theorem Bundle.of_slices
    (h : ∀ c, Bundle G M col (sliceOf col W c) (sliceOf col D c) (sliceOf col U c)) :
    Bundle G M col W D U := by
  choose f hf using h
  let z := fun v => f (col v) v
  have inside : ∀ x ∈ U, z x ⊆ sliceOf col W (col x) :=
    fun _ hx => (hf _).within (in_own col hx)
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · exact fun _ hx => (mem_sliceOf.mp ((hf _).demanded (in_own col hx))).1
  · exact fun _ hx => (hf _).parts _ (in_own col hx)
  · exact fun x hx ho => (hf _).free x (in_own col hx) (fun h => ho (mem_sliceOf.mp h).1)
  · intro x hx y hy hne
    by_cases e : col x = col y
    · change Disjoint (f (col x) x) (f (col y) y)
      rw [e]
      exact (hf _).sep x (mem_sliceOf.mpr ⟨hx,e⟩) y (in_own col hy) hne
    exact (sliceOf_disjoint col W e).mono (inside _ hx) (inside _ hy)
  ext v
  constructor
  · intro h
    obtain ⟨x,hx,hh⟩ := mem_biUnion.mp h
    exact (mem_sliceOf.mp (inside x hx hh)).1
  intro hv
  have h' := in_own col hv
  rw [← (hf (col v)).cover] at h'
  obtain ⟨x,hx,hh⟩ := mem_biUnion.mp h'
  obtain ⟨hx,e⟩ := mem_sliceOf.mp hx
  exact mem_biUnion.mpr ⟨x,hx,by unfold z; rwa [e]⟩

/-- Assemble independently constructed covers of the color classes.
    The conclusion preserves their individual numbers of fragments. -/
theorem Bundle.assemble (property : C → ℕ → Prop)
    (h : ∀ i : C, ∃ A B, sliceOf col T i ⊆ A ∧ A ⊆ sliceOf col H i ∧
      Bundle G M col A (sliceOf col D i) B ∧ property i B.card) :
    ∃ W U, T ⊆ W ∧ W ⊆ H ∧ Bundle G M col W D U ∧
      ∀ i, property i (sliceOf col U i).card := by
  choose a b hsub ha hp hprop using h
  have hb : ∀ i, b i ⊆ sliceOf col H i :=
    fun i => (hp i).support.2.trans (ha i)
  refine ⟨univ.biUnion a,univ.biUnion b,?_,?_,?_,?_⟩
  · exact fun x hx => mem_biUnion.mpr ⟨col x,mem_univ _,hsub _ (in_own col hx)⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_sliceOf.mp (ha i hi)).1
  · apply Bundle.of_slices
    intro i
    rw [sliceOf_biUnion col H a ha,sliceOf_biUnion col H b hb]
    exact hp i
  intro i
  rw [sliceOf_biUnion col H b hb]
  exact hprop i

omit [Fintype C] in
theorem slice_gain (h : D ⊆ U) (hi : i ≠ j) :
    (sliceOf col U i).card + (sliceOf col U j).card + D.card ≤
      U.card + (sliceOf col D i).card + (sliceOf col D j).card := by
  have h1 : sliceOf col (U \ D) i ∪ sliceOf col (U \ D) j ⊆ U \ D :=
    union_subset (sliceOf_sub ..) (sliceOf_sub ..)
  have h2 := card_le_card h1
  rw [card_union_of_disjoint (sliceOf_disjoint _ _ hi),sliceOf_diff,sliceOf_diff] at h2
  have h3 := card_sdiff_add_card_eq_card h
  have h4 := card_sdiff_add_card_eq_card (sliceOf_mono (col := col) (c := i) h)
  have h5 := card_sdiff_add_card_eq_card (sliceOf_mono (col := col) (c := j) h)
  omega

end Wow199

end

/- Prices -/
section
/- Numbers of fragments for a fixed collection of terminals D. Z holds
   the reserved singleton, when present. -/
open SimpleGraph Finset
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
    {H M Z D T U W : Finset V} {col : V → Option C} {i : Option C} {m : ℕ}

structure Price (col : V → Option C) (H M Z D : Finset V) (i : Option C) (m : ℕ) : Prop where
  roots : (sliceOf col D i).card ≤ m
  nonzero : i ≠ none → 1 ≤ m
  core : (sliceOf col (M \ Z) i).Nonempty → 1 ≤ m
  positive : i ≠ none → m ≤ 2
  unused : i ≠ none → (sliceOf col D i).card ≤ 1 → sliceOf col D i ⊆ M →
    m = 1 ∨ ∃ v ∈ Z, v ∈ H \ M ∧ col v = i
  petal : (∃ v ∈ sliceOf col D i, v ∉ M) → 2 ≤ m
  plain : i = none → m ≤ 2 ∨ ((sliceOf col D i).card = 2 ∧ m ≤ 3)

def Prices (col : V → Option C) (H M Z D U : Finset V) : Prop :=
  ∀ i, Price col H M Z D i (sliceOf col U i).card

def Balanced (col : V → Option C) (D U : Finset V) : Prop :=
  ∀ i, 2 * (sliceOf col U i).card + D.card / 2 ≤ U.card + (sliceOf col D i).card

/-- A cover with vertices in H outside the reservation, using all
    mandatory vertices outside the reservation. -/
def Supply (G : SimpleGraph V) (col : V → Option C) (H M T Z D U : Finset V) : Prop :=
  ∃ W, T \ Z ⊆ W ∧ W ⊆ H \ Z ∧ Bundle G M col W D U

omit [DecidableEq C] in
theorem Supply.roots (h : Supply G col H M T Z D U) : D ⊆ U := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.support.1

omit [DecidableEq V] in
theorem same_slice (col : V → Option C) (W : Finset V) (i : Option C) :
    ∀ v ∈ sliceOf col W i, ∀ w ∈ sliceOf col W i, col v = col w :=
  fun _ hv _ hw => (mem_sliceOf.mp hv).2.trans (mem_sliceOf.mp hw).2.symm

theorem slice_plus (hD : D ⊆ U) (i : Option C) :
    (sliceOf col U i).card + D.card ≤ U.card + (sliceOf col D i).card := by
  have hs := card_le_card (sliceOf_sub col (U \ D) i)
  rw [sliceOf_diff] at hs
  have hh := card_sdiff_add_card_eq_card (sliceOf_mono (col := col) (c := i) hD)
  have := card_sdiff_add_card_eq_card hD
  omega

theorem slice_gap (hD : D ⊆ U) {j : Option C} (hne : j ≠ i)
    (h : (sliceOf col D j).card < (sliceOf col U j).card) :
    (sliceOf col U i).card + D.card + 1 ≤ U.card + (sliceOf col D i).card := by
  have := slice_gain (col := col) hD (Ne.symm hne)
  omega

end Wow199

end

/- PricedArms -/
section
/- Local fragment counts after reserving at most one vertex. A positive
   class may omit its private clique when the remaining collar is too
   small or exhausted. The assumption Available then protects coverage. -/

open SimpleGraph Finset
namespace Wow199.Zones

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {col : V → Option C} {H M T Z D U : Finset V} {i : C} {m : ℕ}

theorem whole_outside (d : Zones G H M col) (Z : Finset V) (i : Option C) :
    sliceOf col (H \ Z) i =
      sliceOf col (M \ Z) i ∪ sliceOf col ((H \ M) \ Z) i := by
  have he : H \ Z = M \ Z ∪ ((H \ M) \ Z) := by
    ext v
    simp only [mem_sdiff,mem_union]
    have hi : v ∈ M → v ∈ H := fun h => d.inside h
    tauto
  rw [he,sliceOf_union]

theorem collar_nonempty (d : Zones G H M col) (hz : Z.card ≤ 1) (i : C) :
    (sliceOf col (M \ Z) (some i)).Nonempty := by
  by_contra hn
  have hs : sliceOf col M (some i) ⊆ Z := by
    intro v hv
    obtain ⟨hm,he⟩ := mem_sliceOf.mp hv
    by_contra h
    exact hn ⟨v,mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨hm,h⟩,he⟩⟩
  have hle := (card_le_card hs).trans hz
  exact (by have := (d.arms i).size; omega)

theorem arm_outside (d : Zones G H M col) (i : C)
    (hs : 2 ≤ (sliceOf col (M \ Z) (some i)).card)
    (hu : (sliceOf col ((H \ M) \ Z) (some i)).Nonempty) :
    Arm G (sliceOf col (M \ Z) (some i)) (sliceOf col ((H \ M) \ Z) (some i)) := by
  have hA : sliceOf col (M \ Z) (some i) ⊆ sliceOf col M (some i) :=
    sliceOf_mono sdiff_subset
  have hU : sliceOf col ((H \ M) \ Z) (some i) ⊆ sliceOf col (H \ M) (some i) :=
    sliceOf_mono sdiff_subset
  have h := d.arms i
  exact ⟨Arm.alpha_subset h.alpha hA,hs,hu,
    fun v hv w hw => h.clique v (hU hv) w (hU hw),
    fun v hv w hw => h.cross v (hA hv) w (hU hw)⟩

private theorem positive_price
    (hroot : (sliceOf col D (some i)).card ≤ m) (hpos : 1 ≤ m) (hlim : m ≤ 2)
    (hfree : (sliceOf col D (some i)).card ≤ 1 → sliceOf col D (some i) ⊆ M →
      m = 1 ∨ ∃ v ∈ Z, v ∈ H \ M ∧ col v = some i)
    (hpet : (∃ v ∈ sliceOf col D (some i), v ∉ M) → 2 ≤ m) :
    Price col H M Z D (some i) m :=
  ⟨hroot,fun _ => hpos,fun _ => hpos,fun _ => hlim,fun _ => hfree,hpet,by simp⟩

/-- No petal belongs to the unlabelled class. -/
private theorem plain_supply (d : Zones G H M col)
    (hd : sliceOf col D none ⊆ sliceOf col (M \ Z) none)
    (hc : (sliceOf col D none).card ≤ 2) :
    ∃ B, Bundle G M col (sliceOf col (M \ Z) none) (sliceOf col D none) B ∧
      Price col H M Z D none B.card := by
  have ha : sliceOf col (M \ Z) none ⊆ M := (sliceOf_sub ..).trans sdiff_subset
  obtain ⟨B,hb,hn,h0,h1⟩ := Arm.bundle_core
    (Arm.alpha_subset d.small ha) ha (same_slice col _ _) hd hc
  refine ⟨B,hb,card_le_card hb.support.1,fun h => (h rfl).elim,
    fun h => card_pos.mpr (hn h),fun h => (h rfl).elim,fun h => (h rfl).elim,?_,?_⟩
  · rintro ⟨v,hv,hv'⟩
    exact (hv' (ha (hd hv))).elim
  intro _
  rcases (sliceOf col D none).eq_empty_or_nonempty with he | he
  · exact .inl (h0 he)
  have hn' := h1 he
  by_cases hl : B.card ≤ 2
  · exact .inl hl
  exact .inr ⟨by omega,by omega⟩

/-- At most one collar vertex remains, or every remaining vertex is
    demanded. In either case individual singleton paths suffice. -/
private theorem exhausted_supply (d : Zones G H M col) (hz : Z.card ≤ 1) (i : C)
    (hd : sliceOf col D (some i) ⊆ sliceOf col (M \ Z) (some i))
    (hc : (sliceOf col D (some i)).card ≤ 2)
    (hs : (sliceOf col (M \ Z) (some i)).card < 2 ∨ sliceOf col (M \ Z) (some i) ⊆ D) :
    ∃ B, Bundle G M col (sliceOf col (M \ Z) (some i)) (sliceOf col D (some i)) B ∧
      Price col H M Z D (some i) B.card := by
  let A := sliceOf col (M \ Z) (some i)
  have ha : A ⊆ M := (sliceOf_sub ..).trans sdiff_subset
  have hpos : 1 ≤ A.card := card_pos.mpr (d.collar_nonempty hz i)
  have hle : A.card < 2 ∨ A.card ≤ (sliceOf col D (some i)).card := by
    rcases hs with hs | hs
    · exact .inl hs
    apply Or.inr
    apply card_le_card
    exact fun v hv => mem_sliceOf.mpr ⟨hs hv,(mem_sliceOf.mp hv).2⟩
  obtain ⟨f,hf⟩ := Arm.bundle_singletons (G := G) (col := col) ha
  refine ⟨A,⟨f,hd,hf.parts,fun _ hv _ => ha hv,hf.sep,hf.cover⟩,
    positive_price (card_le_card hd) hpos (by omega) ?_ ?_⟩
  · intro hn _
    exact .inl (by omega)
  rintro ⟨v,hv,hv'⟩
  exact (hv' (ha (hd hv))).elim

/-- If the reservation removed the entire petal, the reserved petal
    vertex certifies the price exception and excludes all local demands. -/
private theorem removed_petal_supply (d : Zones G H M col) (hz : Z.card ≤ 1) (i : C)
    (hu : ¬ (sliceOf col ((H \ M) \ Z) (some i)).Nonempty)
    (havoid : ∀ z ∈ Z, z ∉ M → ∀ x ∈ D, col z ≠ col x) :
    ∃ B, Bundle G M col (sliceOf col (M \ Z) (some i)) (sliceOf col D (some i)) B ∧
      Price col H M Z D (some i) B.card := by
  obtain ⟨v,hv⟩ := (d.arms i).petal
  obtain ⟨hvH,he⟩ := mem_sliceOf.mp hv
  have hvZ : v ∈ Z := by
    by_contra hn
    exact hu ⟨v,mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨hvH,hn⟩,he⟩⟩
  have h0 : sliceOf col D (some i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hxD,he'⟩ := mem_sliceOf.mp hx
    exact havoid v hvZ (mem_sdiff.mp hvH).2 x hxD (he.trans he'.symm)
  have ha : sliceOf col (M \ Z) (some i) ⊆ M := (sliceOf_sub ..).trans sdiff_subset
  have hd : sliceOf col D (some i) ⊆ sliceOf col (M \ Z) (some i) := by
    rw [h0]
    exact empty_subset _
  obtain ⟨B,hb,hn,hlim,_⟩ := Arm.bundle_core (Arm.alpha_subset d.small ha)
    ha (same_slice col _ _) hd (by rw [h0,card_empty]; omega)
  refine ⟨B,hb,positive_price (card_le_card hb.support.1)
    (card_pos.mpr (hn (d.collar_nonempty hz i))) (hlim h0)
    (fun _ _ => .inr ⟨v,hvZ,hvH,he⟩) ?_⟩
  rintro ⟨x,hx,hx'⟩
  exact (hx' (ha (hd hx))).elim

/-- In an unexhausted positive class every remaining vertex is covered.
    Two pieces are used exactly for two demands or a petal demand. -/
private theorem intact_supply (d : Zones G H M col) (i : C)
    (hd : sliceOf col D (some i) ⊆ sliceOf col (H \ Z) (some i))
    (hc : (sliceOf col D (some i)).card ≤ 2)
    (hs : 2 ≤ (sliceOf col (M \ Z) (some i)).card)
    (hr : ¬ sliceOf col (M \ Z) (some i) ⊆ D)
    (hu : (sliceOf col ((H \ M) \ Z) (some i)).Nonempty) :
    ∃ B, Bundle G M col (sliceOf col (H \ Z) (some i)) (sliceOf col D (some i)) B ∧
      Price col H M Z D (some i) B.card := by
  let A := sliceOf col (M \ Z) (some i)
  let E := sliceOf col D (some i)
  have ha : A ⊆ M := (sliceOf_sub ..).trans sdiff_subset
  have he : E ⊆ M → E ⊆ A := by
    intro he v hv
    have hv' := (mem_sliceOf.mp (hd hv)).1
    exact mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨he hv,(mem_sdiff.mp hv').2⟩,(mem_sliceOf.mp hv).2⟩
  have hrem : (A \ E).Nonempty := by
    obtain ⟨v,hv,hn⟩ := not_subset.mp hr
    exact ⟨v,mem_sdiff.mpr ⟨hv,fun h => hn (mem_sliceOf.mp h).1⟩⟩
  have hcol := same_slice col (H \ Z) (some i)
  rw [d.whole_outside] at hd hcol
  obtain ⟨B,hb,hsize⟩ := (d.arm_outside i hs hu).bundle ha hcol hd hc (fun _ => hrem)
  rw [← d.whole_outside] at hb
  have hpos : 1 ≤ B.card := by rw [hsize]; split <;> omega
  have hlim : B.card ≤ 2 := by rw [hsize]; split <;> omega
  refine ⟨B,hb,positive_price (card_le_card hb.support.1) hpos hlim ?_ ?_⟩
  · intro hn hm
    left
    rw [hsize,ite_eq_left ⟨hn,he hm⟩]
  rintro ⟨v,hv,hn⟩
  have hbad : ¬(E.card ≤ 1 ∧ E ⊆ A) := fun e => hn (ha (e.2 hv))
  rw [hsize,ite_eq_right hbad]

/-- Supply a single color independently. This form also allows later
    reassembly with one chosen color routed by a different construction. -/
theorem supply_at (d : Zones G H M col) (ht : T ⊆ H) (hz : Z.card ≤ 1)
    (hd : D ⊆ T \ Z) (hmax : ∀ c, (sliceOf col D c).card ≤ 2)
    (hav : Available col H M T Z D)
    (havoid : ∀ z ∈ Z, z ∉ M → ∀ x ∈ D, col z ≠ col x) (i : Option C) :
    ∃ A B, sliceOf col (T \ Z) i ⊆ A ∧ A ⊆ sliceOf col (H \ Z) i ∧
      Bundle G M col A (sliceOf col D i) B ∧ Price col H M Z D i B.card := by
  have hdt : sliceOf col D i ⊆ sliceOf col (T \ Z) i := sliceOf_mono hd
  have hth : sliceOf col (T \ Z) i ⊆ sliceOf col (H \ Z) i :=
    sliceOf_mono (sdiff_subset_sdiff ht Subset.rfl)
  have hmh : sliceOf col (M \ Z) i ⊆ sliceOf col (H \ Z) i :=
    sliceOf_mono (sdiff_subset_sdiff d.inside Subset.rfl)
  cases i with
  | none =>
    have he : sliceOf col (H \ Z) none = sliceOf col (M \ Z) none := by
      rw [sliceOf_diff,sliceOf_diff,d.core_at_none]
    rw [he] at hth
    obtain ⟨B,hb,hp⟩ := d.plain_supply (hdt.trans hth) (hmax none)
    exact ⟨_,B,hth,hmh,hb,hp⟩
  | some i =>
    by_cases hs : (sliceOf col (M \ Z) (some i)).card < 2 ∨ sliceOf col (M \ Z) (some i) ⊆ D
    · have hsep := hav i hs
      have htm : sliceOf col (T \ Z) (some i) ⊆ sliceOf col (M \ Z) (some i) := by
        intro v hv
        obtain ⟨hvT,he⟩ := mem_sliceOf.mp hv
        have hvM : v ∈ M := by
          by_contra hn
          exact Finset.disjoint_left.mp hsep
            (mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨ht (mem_sdiff.mp hvT).1,hn⟩,he⟩) hvT
        exact mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨hvM,(mem_sdiff.mp hvT).2⟩,he⟩
      obtain ⟨B,hb,hp⟩ := d.exhausted_supply hz i (hdt.trans htm) (hmax _) hs
      exact ⟨_,B,htm,hmh,hb,hp⟩
    by_cases hu : (sliceOf col ((H \ M) \ Z) (some i)).Nonempty
    · obtain ⟨hsize,hrem⟩ := not_or.mp hs
      obtain ⟨B,hb,hp⟩ := d.intact_supply i (hdt.trans hth) (hmax _) (le_of_not_gt hsize) hrem hu
      exact ⟨_,B,hth,Subset.rfl,hb,hp⟩
    have h0 := not_nonempty_iff_eq_empty.mp hu
    rw [d.whole_outside,h0,union_empty] at hth
    obtain ⟨B,hb,hp⟩ := d.removed_petal_supply hz i hu havoid
    exact ⟨_,B,hth,hmh,hb,hp⟩

theorem supply [Fintype C] (d : Zones G H M col) (ht : T ⊆ H) (hz : Z.card ≤ 1)
    (hd : D ⊆ T \ Z) (hmax : ∀ c, (sliceOf col D c).card ≤ 2)
    (hav : Available col H M T Z D)
    (havoid : ∀ z ∈ Z, z ∉ M → ∀ x ∈ D, col z ≠ col x) :
    ∃ U, Supply G col H M T Z D U ∧ Prices col H M Z D U := by
  obtain ⟨W,U,hTW,hWH,hb,hp⟩ := Bundle.assemble (Price col H M Z D)
    (d.supply_at ht hz hd hmax hav havoid)
  exact ⟨U,⟨W,hTW,hWH,hb⟩,hp⟩

end Wow199.Zones

end

/- LinkColors -/
section
/- Lift the color orderings of fragment indices to actual graph paths.
   The two index sets partition the bundle, so their vertex unions stay
   disjoint and cover all compulsory vertices. -/

open SimpleGraph Finset
namespace Wow199

variable {V C : Type} [DecidableEq V] {G : SimpleGraph V} {col : V → C}
  {W U M D A H T S : Finset V} {a b c d : V} {f : V → Finset V}

theorem ColorLink.ends (h : ColorLink col A a b) : a ∈ A ∧ b ∈ A := by
  obtain ⟨l,_,rfl,ha,hb,_⟩ := h
  exact ⟨List.mem_toFinset.mpr (List.mem_of_mem_head? ha),
    List.mem_toFinset.mpr (List.mem_of_mem_getLast? hb)⟩

private theorem Strands.follow (h : Strands G M col W D U f) (hc : CompleteAcross G M col)
    (hs : A ⊆ U) (hab : a ≠ b) (hl : ColorLink col A a b)
    (hf : ∀ v ∈ A, v ∈ D → v = a ∨ v = b) : Six.Route G (A.biUnion f) a b := by
  obtain ⟨l,hn,rfl,ha,hb,hchain⟩ := hl
  refine h.link hc l hn hs ha hb hab ?_ hchain
  intro v hv hva hvb hm
  exact (hf v (List.mem_toFinset.mpr hv) hm).elim hva hvb

theorem Strands.pair_of_colors (h : Strands G M col W {a,b,c,d} U f)
    (hc : CompleteAcross G M col) (hu : W ⊆ H) (ht : T ⊆ W)
    (hab : a ≠ b) (hcd : c ≠ d) (hp : ColorPair col U a b c d) :
    PairPath G H T a b c d := by
  obtain ⟨A,B,hd,hU,hA,hB⟩ := hp
  have ha : A ⊆ U := hU ▸ subset_union_left
  have hb : B ⊆ U := hU ▸ subset_union_right
  have hrA := h.follow hc ha hab hA (by
    intro v hv hm
    have hn := Finset.disjoint_left.mp hd hv
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with he | he | he | he
    · exact .inl he
    · exact .inr he
    · exact (hn (he.symm ▸ hB.ends.1)).elim
    exact (hn (he.symm ▸ hB.ends.2)).elim)
  have hrB := h.follow hc hb hcd hB (by
    intro v hv hm
    have hn := Finset.disjoint_left.mp hd.symm hv
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with he | he | he | he
    · exact (hn (he.symm ▸ hA.ends.1)).elim
    · exact (hn (he.symm ▸ hA.ends.2)).elim
    · exact .inl he
    exact .inr he)
  have heq : A.biUnion f ∪ B.biUnion f = W := by rw [← union_biUnion,hU,h.cover]
  rw [← heq] at hu ht
  exact ⟨_,_,hrA,hrB,subset_union_left.trans hu,subset_union_right.trans hu,h.apart ha hb hd,ht⟩

variable [DecidableEq C]

theorem Bundle.pair (h : Bundle G M col W {a,b,c,d} U)
    (hc : CompleteAcross G M col) (hu : W ⊆ H) (ht : T ⊆ W)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcount : ∀ t : C, 2 * (sliceOf col U t).card ≤ U.card - 2 +
      (sliceOf col {a,b,c,d} t).card) :
    PairPath G H T a b c d ∨ PairPath G H T a c b d := by
  obtain ⟨f,hf⟩ := h
  have ha : a ∈ U := hf.demanded (by simp)
  have hb : b ∈ U := hf.demanded (by simp)
  have hc' : c ∈ U := hf.demanded (by simp)
  have hd : d ∈ U := hf.demanded (by simp)
  rcases color_pair_order col ha hb hc' hd hab hac had hbc hbd hcd hcount with hp | hp
  · exact .inl (hf.pair_of_colors hc hu ht hab hcd hp)
  rw [insert_comm b c] at hf
  exact .inr (hf.pair_of_colors hc hu ht hac hbd hp)

theorem Bundle.line (h : Bundle G M col W {a,b} U)
    (hc : CompleteAcross G M col) (hab : a ≠ b)
    (hcount : ∀ t : C, 2 * (sliceOf col U t).card + 1 ≤ U.card +
      (sliceOf col {a,b} t).card) : Six.Route G W a b := by
  obtain ⟨f,hf⟩ := h
  apply hf.line hc hab
  intro t
  have hn : a ∉ ({b} : Finset V) := by simp [hab]
  have hb : ColorStep.freq col {b} t = (if col b = t then 1 else 0) := by
    simpa only [ColorStep.freq,insert_empty_eq,filter_empty,card_empty,Nat.zero_add] using
      ColorStep.freq_insert col t (notMem_empty b)
  have ht := hcount t
  change 2 * (U.filter fun i => col i = t).card + 1 ≤ U.card +
    ColorStep.freq col {a,b} t at ht
  rw [ColorStep.freq_insert col t hn,hb] at ht
  omega

variable {p : ℕ → V} {n : ℕ} {r : ThreeRuns G p n S H}
  {i j : Fin 3} {label : V → Option C}

theorem FourChoice.impossible (q : FourChoice r M label i j)
    (h : Bundle G M label W {r.L i,r.R i,r.L j,r.R j} U)
    (hc : CompleteAcross G M label) (hu : W ⊆ H) (ht : r.used ⊆ W)
    (hcount : ∀ t : Option C, 2 * (sliceOf label U t).card ≤ U.card - 2 +
      (sliceOf label {r.L i,r.R i,r.L j,r.R j} t).card) : False := by
  obtain ⟨hij,hi,hj,_⟩ := q
  obtain ⟨hLL,hLR,hRL,hRR⟩ := r.tips_ne hij
  exact r.no_pair i j hij (h.pair hc hu ht hi hLL hLR hRL hRR hj hcount)

theorem TwoChoice.impossible (q : TwoChoice r M label i j)
    (h : Bundle G M label W {r.L i,r.R i} U)
    (hc : CompleteAcross G M label) (hu : W ⊆ H \ {r.L j}) (ht : r.used \ {r.L j} ⊆ W)
    (hcount : ∀ t : Option C, 2 * (sliceOf label U t).card + 1 ≤ U.card +
      (sliceOf label {r.L i,r.R i} t).card) : False := by
  obtain ⟨hij,hi,hj,_⟩ := q
  have hsingle : Six.Route G {r.L j} (r.L j) (r.R j) := by
    rw [← hj]
    exact Six.Route.one G _
  have hsub : {r.L j} ⊆ H := singleton_subset_iff.mpr (r.inside j (r.run j).first)
  have hs : Disjoint W {r.L j} := sdiff_disjoint.mono_left hu
  apply r.no_pair i j hij
  left
  refine ⟨_,_,h.line hc hi hcount,hsingle,hu.trans sdiff_subset,hsub,hs,?_⟩
  intro v hv
  by_cases he : v ∈ ({r.L j} : Finset V)
  · exact mem_union_right _ he
  exact mem_union_left _ (ht (mem_sdiff.mpr ⟨hv,he⟩))

end Wow199

end
