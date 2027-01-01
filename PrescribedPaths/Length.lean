import PrescribedPaths.Residual
import PrescribedPaths.MaxLine

/- Attain -/
section
open Wow190 Finset SimpleGraph

namespace Wow199

/-- The component of u outside the longest path has at least k distinct
attachment vertices on the path. -/
theorem exterior_data_max {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n k : ℕ} {w u : V} (hp : MaxLine G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) :
    ∃ R S : Finset V, u ∈ R ∧ (G.induce (R : Set V)).Connected ∧
      (∀ z ∈ R, ¬On p n z) ∧ k ≤ S.card ∧ (∀ y ∈ S, On p n y) ∧
      (∀ y, y ∈ S ↔ ∃ z ∈ R, G.Adj z y ∧ On p n y) := by
  classical
  let F := univ.filter fun T : Finset V =>
    u ∈ T ∧ (G.induce (T : Set V)).Connected ∧ ∀ z ∈ T, ¬On p n z
  have hstart : {u} ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, mem_singleton_self _, one_con G u, ?_⟩
    intro z hz
    rwa [mem_singleton.mp hz]
  obtain ⟨R, hR, hmax⟩ := F.exists_max_image Finset.card ⟨{u}, hstart⟩
  obtain ⟨_, hu, hc, hoff⟩ := mem_filter.mp hR
  -- Every exterior neighbour could be added to R, contradicting maximality.
  have hon (y : V) (hy : y ∈ fringe G R) : On p n y := by
    by_contra h
    have hnew : insert y R ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem hu, add_point hc hy, ?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hR'
      · exact h
      · exact hoff z hR'
    have hle := hmax _ hnew
    rw [card_insert_of_notMem (mem_fringe.mp hy).1] at hle
    exact Nat.not_succ_le_self _ hle
  -- The initial endpoint has no exterior neighbour, so it survives deletion.
  have h0 : p 0 ∉ R := fun h => hoff _ h ⟨0, Nat.zero_le _, rfl⟩
  have h0' : p 0 ∉ fringe G R := by
    intro h
    obtain ⟨_, z, hz, e⟩ := mem_fringe.mp h
    exact hp.head (hoff z hz) e
  have hcut : IsSeparator G (fringe G R) := by
    refine closed_cut hu h0 (fun h => (mem_fringe.mp h).1 hu) h0' ?_
    intro z hz y e
    by_cases hy : y ∈ R
    · exact .inl hy
    · exact .inr (mem_fringe.mpr ⟨hy, z, hz, e⟩)
  refine ⟨R, fringe G R, hu, hc, hoff, hs _ hcut, hon, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨_, z, hz, e⟩ := mem_fringe.mp hy
    exact ⟨z, hz, e, hon y hy⟩
  · rintro ⟨z, hz, e, hy⟩
    exact mem_fringe.mpr ⟨fun h => hoff _ h hy, z, hz, e⟩

theorem exterior_data {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n k : ℕ} {w u : V} (hp : Long G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) :
    ∃ R S : Finset V, u ∈ R ∧ (G.induce (R : Set V)).Connected ∧
      (∀ z ∈ R, ¬On p n z) ∧ k ≤ S.card ∧ (∀ y ∈ S, On p n y) ∧
      (∀ y, y ∈ S ↔ ∃ z ∈ R, G.Adj z y ∧ On p n y) :=
  exterior_data_max (MaxLine.ofLong hp) ho hs

end Wow199

end

/- Separation -/
section
/- A connected deletion must leave a short bridge between sufficiently
   large anticomplete trees. In the sharp case a common neighbour
   remains after each small deletion. -/
open SimpleGraph Finset WowRadius84

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k : ℕ} {A B C T : Finset V} {u v : V}

theorem bridge_avoiding (hc : (G.induce ((C : Set V)ᶜ)).Connected)
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (ho : Disjoint (A ∪ B) C) (hm : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    ∃ Z : Finset V, Sprout G Z ∧ Disjoint (A ∪ B) Z ∧ Disjoint Z C ∧
      (∀ a ∈ A ∪ B, ∀ b ∈ Z, ∀ c ∈ Z, G.Adj a b → G.Adj a c → b = c) ∧
      (∃ a ∈ A, ∃ b ∈ Z, G.Adj a b) ∧ (∃ a ∈ B, ∃ b ∈ Z, G.Adj a b) := by
  classical
  let U := ((C : Set V)ᶜ)
  let S := (univ : Finset U).filter (fun x => x.val ∈ A)
  let R := (univ : Finset U).filter (fun x => x.val ∈ B)
  have hS (x : U) : x ∈ S ↔ x.val ∈ A := by simp [S]
  have hR (x : U) : x ∈ R ↔ x.val ∈ B := by simp [R]
  have both (x : U) : x ∈ S ∪ R ↔ x.val ∈ A ∪ B := by
    rw [mem_union,mem_union,hS,hR]
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let a' : U := ⟨a, Finset.disjoint_left.mp ho (mem_union_left _ ha)⟩
  let b' : U := ⟨b, Finset.disjoint_left.mp ho (mem_union_right _ hb)⟩
  have ha' : a' ∈ S := (hS _).mpr ha
  have hb' : b' ∈ R := (hR _).mpr hb
  obtain ⟨p⟩ := hc.preconnected a' b'
  have hsep : Disjoint S R := Finset.disjoint_left.mpr
    (fun _ h t => Finset.disjoint_left.mp hd ((hS _).mp h) ((hR _).mp t))
  obtain ⟨Z,hZ,hdis,huniq,⟨x,hx,y,hy,e⟩,⟨z,hz,d,hd',e'⟩⟩ :=
    star_bridge p S R ha' hb' hsep (fun a h b g => hm a.val ((hS _).mp h) b.val ((hR _).mp g))
  refine ⟨_,hZ.lift, ?_, ?_, ?_,
    ⟨x.val,(hS _).mp hx,y.val,mem_image_of_mem _ hy,e⟩,
    ⟨z.val,(hR _).mp hz,d.val,mem_image_of_mem _ hd',e'⟩⟩
  · apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw'
    exact Finset.disjoint_left.mp hdis ((both t).mpr hw) ht
  · apply Finset.disjoint_left.mpr
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    exact t.property
  · intro w hw i hi j hj ei ej
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
    let w' : U := ⟨w,Finset.disjoint_left.mp ho hw⟩
    exact congrArg Subtype.val (huniq w' ((both w').mpr hw) r hr s hs ei ej)

omit [Fintype V] in
theorem bridge_size (ht : TreeBound G k)
    (hA : Sprout G A) (hB : Sprout G B) (hd : Disjoint A B)
    (hm : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {Z : Finset V} (hZ : Sprout G Z) (hdZ : Disjoint (A ∪ B) Z)
    (hnZ : ∀ a ∈ A ∪ B, ∀ b ∈ Z, ∀ c ∈ Z, G.Adj a b → G.Adj a c → b = c)
    (hvA : ∃ a ∈ A, ∃ b ∈ Z, G.Adj a b) (hvB : ∃ a ∈ B, ∃ b ∈ Z, G.Adj a b) :
    (A.card+1)/2 + (B.card+1)/2 + Z.card ≤ k+2 := by
  have hAZ : Disjoint A Z := hdZ.mono_left subset_union_left
  have hBZ : Disjoint B Z := hdZ.mono_left subset_union_right
  obtain ⟨R,hr,hR,htR⟩ := keep_half hA hZ hAZ (fun a h => hnZ a (mem_union_left _ h)) hvA
  have hBR : Disjoint B (Z ∪ R) := disjoint_union_right.mpr ⟨hBZ,hd.symm.mono_right hr⟩
  have hz : ∀ a ∈ B, ∀ b ∈ Z ∪ R, G.Adj a b → b ∈ Z :=
    fun a ha b hb e => (mem_union.mp hb).resolve_right (fun h => hm b (hr h) a ha e.symm)
  obtain ⟨a,ha,b,hb,e⟩ := hvB
  obtain ⟨S,hs,hS,htS⟩ := keep_half hB htR hBR
    (fun v hv i hi j hj ei ej => hnZ v (mem_union_right _ hv)
      i (hz v hv i hi ei) j (hz v hv j hj ej) ei ej)
    ⟨a,ha,b,mem_union_left _ hb,e⟩
  have hsize := ht _ htS.tree
  rw [card_union_of_disjoint (hBR.symm.mono_right hs),
    card_union_of_disjoint (hAZ.symm.mono_right hr)] at hsize
  omega

/-- For a tight pair of trees, the common neighbours form a vertex cut. -/
theorem tight_separator (hs : CutBound G k) (ht : TreeBound G k)
    (hA : Sprout G A) (hB : Sprout G B) (hd : Disjoint A B)
    (hm : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (hsize : k+1 ≤ (A.card+1)/2 + (B.card+1)/2)
    (ho : Disjoint (A ∪ B) C)
    (hC : ∀ x, (∃ a ∈ A, G.Adj a x) → (∃ b ∈ B, G.Adj b x) → x ∈ C) :
    k ≤ C.card := by
  by_contra! hlt
  have hc : (G.induce ((C : Set V)ᶜ)).Connected := by
    by_contra h
    exact hlt.not_ge (hs C (.inl h))
  obtain ⟨Z,hZ,hdZ,hdis,hnZ,hvA,hvB⟩ :=
    bridge_avoiding hc hA.inhabited hB.inhabited hd ho hm
  have bound := bridge_size ht hA hB hd hm hZ hdZ hnZ hvA hvB
  have pos := card_pos.mpr hZ.inhabited
  obtain ⟨x,hx⟩ := hZ.inhabited
  have allZ : Z = {x} := eq_of_subset_of_card_le
    (singleton_subset_iff.mpr hx) (by rw [card_singleton]; omega) |>.symm
  obtain ⟨a,ha,y,hy,e⟩ := hvA
  obtain ⟨b,hb,z,hz,e'⟩ := hvB
  rw [allZ,mem_singleton] at hy hz
  exact Finset.disjoint_left.mp hdis hx
    (hC x ⟨a,ha,hy ▸ e⟩ ⟨b,hb,hz ▸ e'⟩)

end Wow199

end

/- Springs -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199

variable {V : Type} {G : SimpleGraph V} {n m i j : ℕ} {p q : ℕ → V} {w u : V}

/-- Closing the initial segment through j-1 into a cycle lets us break it just after i,
insert the exterior path between i and j, and keep every original vertex. -/
theorem bridge_forbids_predecessor_max (hp : MaxLine G w p n) (hq : Line G q m)
    (ho : ∀ k, k ≤ m → ¬On p n (q k)) (hij : i + 2 ≤ j) (hj : j < n)
    (ei : G.Adj (q 0) (p i)) (ej : G.Adj (q m) (p j)) :
    ¬G.Adj (p 0) (p (j - 1)) := by
  intro e
  let d := j - (i + 1)
  have hd : 0 < d := by unfold d; omega
  have hdi : d + i + 1 = j := by unfold d; omega
  let r := fun k => if k < d then p (i + 1 + k) else if k < j then p (k - d)
    else if k ≤ j + m then q (k - j) else p (k - m - 1)
  have hl : Line G r (n + m + 1) := by
    constructor
    · intro a b ha hb eq
      simp only [r] at eq
      split_ifs at eq <;> first
        | (have := hp.inj (by omega) (by omega) eq; omega)
        | (have := hq.inj (by omega) (by omega) eq; omega)
        | exact (ho _ (by omega) ⟨_, by omega, eq⟩).elim
        | exact (ho _ (by omega) ⟨_, by omega, eq.symm⟩).elim
    intro a ha
    simp only [r]
    split_ifs <;> try omega
    · rw [← Nat.add_assoc]
      exact hp.adj _ (by omega)
    · rw [show i + 1 + a = j - 1 by omega, show a + 1 - d = 0 by omega]
      exact e.symm
    · rw [show a + 1 - d = a - d + 1 by omega]
      exact hp.adj _ (by omega)
    · rw [show a - d = i by omega, show a + 1 - j = 0 by omega]
      exact ei.symm
    · rw [show a + 1 - j = a - j + 1 by omega]
      exact hq.adj _ (by omega)
    · rw [show a - j = m by omega, show a + 1 - m - 1 = j by omega]
      exact ej
    rw [show a + 1 - m - 1 = a - m - 1 + 1 by omega]
    exact hp.adj _ (by omega)
  have hw : ∀ v, On p n v → On r (n + m + 1) v := by
    rintro v ⟨a, ha, he⟩
    by_cases hai : a ≤ i
    · refine ⟨d + a, by omega, ?_⟩
      rw [show r (d + a) = p a by
        simp only [r, ite_eq_right (show ¬d + a < d by omega),
          ite_eq_left (show d + a < j by omega), Nat.add_sub_cancel_left], he]
    by_cases haj : a < j
    · refine ⟨a - (i + 1), by omega, ?_⟩
      simp only [r, ite_eq_left (show a - (i + 1) < d by omega)]
      rw [show i + 1 + (a - (i + 1)) = a by omega, he]
    refine ⟨a + m + 1, by omega, ?_⟩
    simp only [r, ite_eq_right (show ¬a + m + 1 < d by omega),
      ite_eq_right (show ¬a + m + 1 < j by omega),
      ite_eq_right (show ¬a + m + 1 ≤ j + m by omega)]
    rw [show a + m + 1 - m - 1 = a by omega, he]
  have := hp.limit hl hw
  omega

theorem bridge_forbids_predecessor (hp : Long G w p n) (hq : Line G q m)
    (ho : ∀ k, k ≤ m → ¬On p n (q k)) (hij : i + 2 ≤ j) (hj : j < n)
    (ei : G.Adj (q 0) (p i)) (ej : G.Adj (q m) (p j)) :
    ¬G.Adj (p 0) (p (j - 1)) :=
  bridge_forbids_predecessor_max (MaxLine.ofLong hp) hq ho hij hj ei ej

/-- For two ordered ports of a common exterior hub, the head misses
the predecessor of the later port, without any degree or tree hypothesis. -/
theorem ports_forbid_predecessor (h : Scene G w p n u) (hi : Port G p n u i)
    (hj : Port G p n u j) (hij : i < j) : ¬G.Adj (p 0) (p (j - 1)) := by
  obtain ⟨x, hx, ex⟩ := hi.2
  obtain ⟨y, hy, ey⟩ := hj.2
  obtain ⟨q, m, hq, ho, h0, hm⟩ := h.bridge hx hy
  exact bridge_forbids_predecessor h.toLong hq ho (h.space hi hj hij) (hj.lt h.toLong)
    (h0.symm ▸ ex) (hm.symm ▸ ey)

/-- With a four-vertex bound on induced trees, a common neighbour of the
head and the exterior vertex must be the first attachment of the latter. -/
theorem shared_is_first [DecidableEq V] (hp : Long G w p n) (ho : ¬On p n u)
    (ht : TreeBound G 2) (hij : i < j) (hj : j ≤ n) (ui : G.Adj u (p i))
    (uj : G.Adj u (p j)) : ¬G.Adj (p 0) (p j) := by
  intro ej
  have h : Scene G w p n u := ⟨hp, ho, j, hj, uj⟩
  have hi := hij.le.trans hj
  have hjp := h.port hj uj
  have hlt := hjp.lt hp
  have hsep := h.space (h.port hi ui) hjp hij
  have hprev := ports_forbid_predecessor h (h.port hi ui) hjp hij
  have hm : j - 1 ≤ n := by omega
  have hum : ¬G.Adj u (p (j - 1)) := by
    intro e
    have := h.space (h.port hm e) hjp (by omega)
    omega
  have hup : ¬G.Adj u (p (j + 1)) := by
    intro e
    have := h.space hjp (h.port hlt e) (by omega)
    omega
  have hmp : ¬G.Adj (p (j - 1)) (p (j + 1)) := by
    have h' := (hp.rotate hj ej).prev (mt (turn_on hj).mp ho) hlt
      (show G.Adj u (turn p j j) by simpa [turn] using uj)
    simpa [turn, show 0 < j by omega] using h'
  have h0p := hp.prev ho hlt uj
  have h0 := hp.head ho
  let S : Finset V := {u, p 0, p (j - 1)}
  have stable : Stable G S := by
    intro x hx y hy e
    simp only [S, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact e.ne rfl | exact h0 e | exact h0 e.symm | exact hum e |
        exact hum e.symm | exact hprev e | exact hprev e.symm
  have adj : ∀ v ∈ S, G.Adj v (p j) := by
    intro v hv
    simp only [S, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact uj
    · exact ej
    simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using hp.adj (j - 1) (by omega)
  have hcenter : p j ∉ S := fun hmem => (adj _ hmem).ne rfl
  have hsize : S.card = 2 + 1 := by
    unfold S
    rw [card_insert_of_notMem (by simp [(h.diff (Nat.zero_le n)).symm, (h.diff hm).symm]),
      card_insert_of_notMem (by simp [hp.ne (Nat.zero_le n) hm (by omega)]), card_singleton]
  have hnext : p (j + 1) ∉ S := by
    simp [S, h.diff hlt, hp.ne hlt (Nat.zero_le n) (by omega), hp.ne hlt hm (by omega)]
  obtain ⟨v, hv, ev⟩ := saturated_neighbour ht hcenter stable adj hsize (hp.adj j hlt) hnext
  simp only [S, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact hup ev
  · exact h0p ev
  exact hmp ev

theorem single_shared {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} {p : ℕ → V} {w u x a b : V} (hp : Long G w p n)
    (ho : ¬On p n u) (ht : TreeBound G 2) (hx : x ∈ ends G p n) (ha : G.Adj u a)
    (hb : G.Adj u b) (ea : G.Adj x a) (eb : G.Adj x b) : a = b := by
  obtain ⟨q, hq, rfl⟩ := mem_ends.mp hx
  have hl := hq.long hp
  have hu : ¬On q n u := mt hq.same.mp ho
  obtain ⟨i, hi, rfl⟩ := hl.head_on ea
  obtain ⟨j, hj, rfl⟩ := hl.head_on eb
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (shared_is_first hl hu ht hij hj ha hb eb).elim
  · rfl
  exact (shared_is_first hl hu ht hji hi hb ha ea).elim

end Wow199

end

/- Two -/
section
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k n : ℕ} {w u v x : V} {T X : Finset V} {p : ℕ → V}

omit [Fintype V] in
theorem double_hit (ht : TreeBound G k) (hT : Sprout G T)
    (hsize : k+1 ≤ T.card) (hu : u ∉ T) (hm : ∀ t ∈ T, ¬G.Adj u t)
    (e : G.Adj u v) (hit : ∃ a ∈ T, G.Adj a v) :
    2 ≤ (T.filter (G.Adj v)).card := by
  have hv : v ∉ T := fun h => hm _ h e
  have huv : Sprout G {v,u} := .grow (.start u) v u
    (fun h => e.ne.symm (mem_singleton.mp h)) (mem_singleton_self _) e.symm
    (fun _ h _ => mem_singleton.mp h)
  have d : Disjoint T {v,u} :=
    disjoint_insert_right.mpr ⟨hv,disjoint_singleton_right.mpr hu⟩
  obtain ⟨a,ha,ea⟩ := hit
  by_contra! hsmall
  have unique : ∀ t ∈ T, ∀ z ∈ ({v,u} : Finset V), G.Adj t z → t=a ∧ z=v := by
    intro t h z hz et
    have he : z=v := (mem_insert.mp hz).resolve_right (fun hz' =>
      hm t h ((mem_singleton.mp hz') ▸ et.symm))
    subst z
    refine ⟨?_,rfl⟩
    by_contra hne
    have sub : ({t,a} : Finset V) ⊆ T.filter (G.Adj v) :=
      insert_subset (mem_filter.mpr ⟨h,et.symm⟩) (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨ha,ea.symm⟩))
    have b := card_le_card sub
    rw [card_pair hne] at b
    omega
  have hb := ht _ (join_sprouts hT huv d ha (mem_insert_self _ _) ea unique).tree
  rw [card_union_of_disjoint d.symm, card_pair e.ne.symm] at hb
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem three_tree (h : HasThree G X) :
    ∃ U ⊆ X, Sprout G U ∧ U.card = 3 := by
  obtain ⟨a,ha,b,hb,c,hc,e,e',ne,hn⟩ := h
  have hbc : Sprout G {b,c} := .grow (.start c) b c
    (fun h => e'.ne (mem_singleton.mp h)) (mem_singleton_self _) e'
    (fun _ h _ => mem_singleton.mp h)
  have hne : a ∉ ({b,c} : Finset V) := by simp [e.ne,ne]
  have hT := Sprout.grow hbc a b hne (mem_insert_self _ _) e
    (fun z hz ez => (mem_insert.mp hz).resolve_right
      (fun h => hn ((mem_singleton.mp h) ▸ ez)))
  exact ⟨_,insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)), hT,
    by rw [card_insert_of_notMem hne,card_pair e'.ne]⟩

/-- A vertex missing an induced three-vertex path in a graph with the
    two bounds for k = 2 has two common neighbours with some point on that path. -/
theorem two_bridges (hs : CutBound G 2) (ht : TreeBound G 2) (hT : Sprout G T)
    (hsize : T.card = 3) (hu : u ∉ T) (hm : ∀ t ∈ T, ¬G.Adj u t) :
    ∃ x ∈ T, ∃ a b, a ≠ b ∧ G.Adj u a ∧ G.Adj u b ∧ G.Adj x a ∧ G.Adj x b := by
  classical
  let C := (G.neighborFinset u).filter (fun v => ∃ t ∈ T, G.Adj t v)
  have mem (v : V) : v ∈ C ↔ G.Adj u v ∧ ∃ t ∈ T, G.Adj t v := by
    rw [mem_filter,mem_neighborFinset]
  have hsep : Disjoint ({u} ∪ T) C := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hvC
    have e := ((mem v).mp hvC).1
    rcases mem_union.mp hv with h | h
    · exact e.ne (mem_singleton.mp h).symm
    · exact hm v h e
  have bound : 2 ≤ C.card := by
    refine tight_separator hs ht (.start u) hT (disjoint_singleton_left.mpr hu) ?_
      (by rw [card_singleton, hsize]) hsep ?_
    · intro a ha
      exact (mem_singleton.mp ha).symm ▸ hm
    rintro v ⟨a,ha,e⟩ h
    exact (mem v).mpr ⟨(mem_singleton.mp ha) ▸ e,h⟩
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp bound
  obtain ⟨ea,ha'⟩ := (mem a).mp ha
  obtain ⟨eb,hb'⟩ := (mem b).mp hb
  have hA := double_hit ht hT hsize.ge hu hm ea ha'
  have hB := double_hit ht hT hsize.ge hu hm eb hb'
  have count := card_union_add_card_inter (T.filter (G.Adj a)) (T.filter (G.Adj b))
  have lim := card_le_card (show T.filter (G.Adj a) ∪ T.filter (G.Adj b) ⊆ T from
    union_subset (filter_subset _ _) (filter_subset _ _))
  have hpos : 0 < (T.filter (G.Adj a) ∩ T.filter (G.Adj b)).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  exact ⟨x,(mem_filter.mp xa).1,a,b,hab,ea,eb,
    (mem_filter.mp xa).2.symm,(mem_filter.mp xb).2.symm⟩

/-- At k = 2 two bridges are necessary by separation but are
    forbidden at every reachable endpoint by longest-path exchange. -/
theorem trace_at_two (hc : G.Connected) (hs : CutBound G 2)
    (ht : TreeBound G 2) : Trace G := by
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G v
  apply hp.toLine.ham
  intro u
  by_contra ho
  obtain ⟨T,hsub,hT,hsize⟩ := three_tree (end_three hc (by decide) hs ht hp ho)
  have hu : u ∉ T := fun h => ho (end_on (hsub h))
  obtain ⟨x,hx,a,b,ne,ha,hb,ea,eb⟩ :=
    two_bridges hs ht hT hsize hu (fun t h => end_avoids hp ho (hsub h))
  exact ne (single_shared hp ho ht (hsub hx) ha hb ea eb)

end Wow199

end

/- Packing -/
section
open SimpleGraph Finset Wow190

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n k : ℕ} {w u v : V} {S A R : Finset V}

omit [Fintype V] in
theorem overlap_one (hp : Long G w p n) (hs : p 0 ∉ S) (ha : ∀ x ∈ A, G.Adj (p 0) x)
    (hi : Stable G A) (hspa : ∀ i j, i < j → j ≤ n → p i ∈ S → p j ∈ S →
      i+2 ≤ j ∧ ¬G.Adj (p 0) (p (j-1)))
    (hf : ∀ i, i < n → p i ∈ S → ¬G.Adj (p 0) (p (i+1))) :
    ((S ∪ A) ∩ Plus p n (S ∪ A)).card ≤ 1 := by
  have key : ∀ y ∈ (S ∪ A) ∩ Plus p n (S ∪ A), ∃ i, i < n ∧ p i ∈ A ∧
      p (i+1) ∈ S ∧ p (i+1) = y := by
    intro y hy
    obtain ⟨hy,hplus⟩ := mem_inter.mp hy
    rcases mem_insert.mp hplus with rfl | h
    · exact False.elim ((mem_union.mp hy).elim hs (fun h => (ha _ h).ne rfl))
    obtain ⟨i,hin,hb,rfl⟩ := ahead.mp h
    rcases mem_union.mp hb with hS | hA
    · rcases mem_union.mp hy with hS' | hA'
      · have := (hspa _ _ (Nat.lt_succ_self i) hin hS hS').1
        omega
      · exact (hf _ hin hS (ha _ hA')).elim
    exact ⟨i,hin,hA,(mem_union.mp hy).resolve_right
      (fun hA' => hi _ hA _ hA' (hp.adj _ hin)),rfl⟩
  have no : ∀ i j, i < j → j < n → p (i+1) ∈ S → p (j+1) ∈ S → p j ∈ A → False := by
    intro i j h hj he he' he''
    exact (hspa (i+1) (j+1) (by omega) hj he he').2 (ha _ he'')
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨i,hin,hi,he,rfl⟩ := key a ha
  obtain ⟨j,hjn,hj,he',rfl⟩ := key b hb
  rcases lt_trichotomy i j with h | rfl | h
  · exact (no i j h hjn he he' hj).elim
  · rfl
  · exact (no j i h hin he' he hi).elim

omit [Fintype V] in
/-- Landings from the exterior and independent neighbours of the first
    vertex together occupy at most half the path. -/
theorem packing (hp : Long G w p n) (hs : p 0 ∉ S) (he : p n ∉ S)
    (hon : ∀ x ∈ S, On p n x) (hne : ¬G.Adj (p 0) (p n))
    (ha : ∀ x ∈ A, G.Adj (p 0) x) (hi : Stable G A) (hd : Disjoint S A)
    (hspa : ∀ i j, i < j → j ≤ n → p i ∈ S → p j ∈ S →
      i+2 ≤ j ∧ ¬G.Adj (p 0) (p (j-1)))
    (hf : ∀ i, i < n → p i ∈ S → ¬G.Adj (p 0) (p (i+1))) :
    2 * (S.card + A.card) ≤ n+1 := by
  let B := S ∪ A
  have hbon : ∀ x ∈ B, On p n x :=
    fun x h => (mem_union.mp h).elim (hon x) (fun t => hp.head_on (ha x t))
  have hout : p n ∉ B := fun h => (mem_union.mp h).elim he (fun hm => hne (ha _ hm))
  have htotal : B ∪ Plus p n B ⊆ (range (n+1)).image p := by
    intro z hz
    have hz' : On p n z := by
      rcases mem_union.mp hz with h | h
      · exact hbon _ h
      rcases mem_insert.mp h with rfl | h
      · exact hp.mem (Nat.zero_le n)
      obtain ⟨i,hil,_,rfl⟩ := ahead.mp h
      exact hp.mem hil
    obtain ⟨j,hj,rfl⟩ := hz'
    exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))
  have count := (card_le_card htotal).trans card_image_le
  rw [card_range] at count
  have inter : (B ∩ Plus p n B).card ≤ 1 := overlap_one hp hs ha hi hspa hf
  have add := card_union_add_card_inter B (Plus p n B)
  have siz : B.card = S.card + A.card := card_union_of_disjoint hd
  rw [hp.plus_size hbon hout] at add
  omega

end Wow199

end

/- Exterior -/
section
open Wow190 SimpleGraph Finset

namespace Wow199

/-- Lift a simple path between two vertices of a connected induced subgraph
to an indexed line in the ambient graph, with every vertex still in R. -/
theorem exterior_line {V : Type} {G : SimpleGraph V} {R : Finset V} {a b : V}
    (hR : (G.induce (R : Set V)).Connected) (ha : a ∈ R) (hb : b ∈ R) :
    ∃ q m, Line G q m ∧ (∀ k, k ≤ m → q k ∈ R) ∧ q 0 = a ∧ q m = b := by
  let x : (R : Set V) := ⟨a, ha⟩
  let y : (R : Set V) := ⟨b, hb⟩
  obtain ⟨r, hr⟩ := hR.exists_isPath x y
  refine ⟨fun k => (r.getVert k).val, r.length, ⟨?_, ?_⟩,
    fun k _ => (r.getVert k).property, ?_, ?_⟩
  · intro i j hi hj e
    exact hr.getVert_injOn hi hj (Subtype.ext e)
  · intro i hi
    exact r.adj_getVert_succ hi
  · exact congrArg Subtype.val r.getVert_zero
  exact congrArg Subtype.val r.getVert_length

/-- Two attachments of a connected exterior set cannot be consecutive.
The first endpoint misses the later predecessor, and their successors
are nonadjacent. -/
theorem exterior_pair_max {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n i j : ℕ} {w : V} {R : Finset V}
    (hp : MaxLine G w p n) (hR : (G.induce (R : Set V)).Connected)
    (hout : ∀ u ∈ R, ¬ On p n u) (hij : i < j) (hj : j ≤ n)
    (hiS : ∃ u ∈ R, G.Adj u (p i)) (hjS : ∃ u ∈ R, G.Adj u (p j)) :
    i + 2 ≤ j ∧ ¬ G.Adj (p 0) (p (j - 1)) ∧ ¬ G.Adj (p (i + 1)) (p (j + 1)) := by
  obtain ⟨a, ha, ea⟩ := hiS
  obtain ⟨b, hb, eb⟩ := hjS
  obtain ⟨q, m, hq, hmem, h0, hm⟩ := exterior_line hR ha hb
  have ho : ∀ k, k ≤ m → ¬ On p n (q k) := fun k hk => hout _ (hmem k hk)
  have ej : G.Adj (q m) (p j) := hm.symm ▸ eb
  have ei : G.Adj (q 0) (p i) := h0.symm ▸ ea
  have hlt : j < n := lt_of_le_of_ne hj (by rintro rfl; exact hp.tail (hout b hb) eb)
  have hnext : ¬ G.Adj (p (i + 1)) (p (j + 1)) := by
    intro link
    exact hp.splice hq ho hij hlt ei ej link
  have hsep : i + 2 ≤ j := by
    by_contra! h
    exact hnext (by rw [show i + 1 = j by omega]; exact hp.adj j hlt)
  exact ⟨hsep, bridge_forbids_predecessor_max hp hq ho hsep hlt ei ej, hnext⟩

theorem exterior_pair {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n i j : ℕ} {w : V} {R : Finset V}
    (hp : Long G w p n) (hR : (G.induce (R : Set V)).Connected)
    (hout : ∀ u ∈ R, ¬ On p n u) (hij : i < j) (hj : j ≤ n)
    (hiS : ∃ u ∈ R, G.Adj u (p i)) (hjS : ∃ u ∈ R, G.Adj u (p j)) :
    i + 2 ≤ j ∧ ¬ G.Adj (p 0) (p (j - 1)) ∧ ¬ G.Adj (p (i + 1)) (p (j + 1)) :=
  exterior_pair_max (MaxLine.ofLong hp) hR hout hij hj hiS hjS

end Wow199

end

/- Length -/
section
open SimpleGraph Finset Wow190

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : ℕ → V} {w u x : V} {n k : ℕ} {A : Finset V}

omit [DecidableRel G.Adj] in
/-- A large independent neighbourhood among attainable endpoints uses
    additional positions even beyond the usual attachment spacing. -/
theorem endpoint_packing (hc : G.Connected) (hp : Long G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) (hx : x ∈ ends G p n)
    (ha : A ⊆ ends G p n) (hi : Stable G A) (he : ∀ y ∈ A, G.Adj x y) :
    2 * (k + A.card) ≤ n + 1 := by
  obtain ⟨R,S,hu,hR,hout,hk,hon,hm⟩ := exterior_data hp ho hs
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
  have hl := hq.long hp
  have hmiss : ∀ z ∈ R, ¬On q n z := fun z hz => mt hq.same.mp (hout z hz)
  have hdis : Disjoint S (ends G p n) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨z,hz,e,_⟩ := (hm y).mp hy
    exact end_avoids hp (hout z hz) hy' e
  have hS : ∀ i, q i ∈ S → ∃ z ∈ R, G.Adj z (q i) := by
    intro i h
    obtain ⟨z,hz,e,_⟩ := (hm _).mp h
    exact ⟨z,hz,e⟩
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hk A.card))
  refine packing hl (fun h => Finset.disjoint_left.mp hdis h hq.first)
    (fun h => Finset.disjoint_left.mp hdis h hq.last)
    (fun y h => hq.same.mpr (hon y h)) (hq.not_joint hc hp ho)
    he hi (hdis.mono_right ha) ?_ ?_
  · intro i j hij hj h1 h2
    have h := exterior_pair hl hR hmiss hij hj (hS _ h1) (hS _ h2)
    exact ⟨h.1, h.2.1⟩
  intro i hin hiS
  obtain ⟨z,hz,e⟩ := hS _ hiS
  exact hl.prev (hmiss z hz) hin e

theorem length_lower (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (hp : Long G w p n) (ho : ¬On p n u) : 2*k + 4 ≤ n+1 := by
  obtain ⟨a,ha,b,hb,c,hc',e,e',ne,hno⟩ := end_three hc hk hs ht hp ho
  have hsub : ({a,c} : Finset V) ⊆ ends G p n :=
    insert_subset ha (singleton_subset_iff.mpr hc')
  have hind : Stable G {a,c} := by
    intro y hy z hz h
    simp only [mem_insert,mem_singleton] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      first | exact h.ne rfl | exact hno h | exact hno h.symm
  have he : ∀ y ∈ ({a,c} : Finset V), G.Adj b y := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact e.symm
    · rwa [mem_singleton.mp h]
  have h := endpoint_packing hc hp ho hs hb hsub hind he
  rw [card_pair ne] at h
  omega

omit [DecidableRel G.Adj] [DecidableEq V] in
theorem path_short (hp : Long G w p n) (ho : ¬On p n u) :
    n + 1 < Fintype.card V := by
  have nin : u ∉ Set.range (fun z : Fin (n+1) => p z.val) := by
    rintro ⟨z,e⟩
    exact ho ⟨z.val, Nat.le_of_lt_succ z.isLt, e⟩
  have hlt := Fintype.card_lt_of_injective_of_notMem (fun z : Fin (n+1) => p z.val)
    (fun a b h => Fin.ext (hp.inj (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) h)) nin
  rwa [Fintype.card_fin] at hlt

theorem trace_at_order (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hn : Fintype.card V ≤ 2*k+4) : Trace G := by
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G w
  apply hp.toLine.ham
  intro u
  by_contra ho
  exact (path_short hp ho).not_ge (hn.trans (length_lower hc hk hs ht hp ho))

def LongCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 3 ≤ k →
    2 * k + 5 ≤ Fintype.card V → G.Connected → CutBound G k →
    TreeBound G k → ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2 * k + 4 ≤ n+1 → False

theorem to_long_case : Frozen → LongCase := by
  intro h V _ _ _ G _ k hk hn hc hs ht w p n u hB hsize hthree _
  exact forward h V G k (by omega) (by omega) hc hs ht w p n u hB hsize hthree

theorem of_long_case : LongCase → Frozen := by
  intro h
  apply backward
  intro V _ _ _ G _ k hk _ hc hs ht w p n u hB hsize hthree
  rcases eq_or_lt_of_le hk with rfl | hk'
  · exact hB.outside (long_spans (trace_at_two hc hs ht) hB.path u)
  have hlow := length_lower hc (by omega) hs ht hB.path hB.outside
  have hlt := path_short hB.path hB.outside
  exact h V G k hk' (by omega) hc hs ht w p n u hB hsize hthree hlow

theorem long_case_iff : Frozen ↔ LongCase := ⟨to_long_case, of_long_case⟩
end Wow199

end
