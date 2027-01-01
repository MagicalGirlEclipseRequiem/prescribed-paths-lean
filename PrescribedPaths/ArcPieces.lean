import PrescribedPaths.PairPath
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Fin.Basic

/- ArcPieces -/
section
/- The circuit is covered by alternating nonempty runs in H and outside
   paths with both ends in S. The outside path Z i joins run i to the
   next run, with indices taken modulo b. -/

open Wow190 SimpleGraph Finset
namespace Wow199
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V}
  {n b : ℕ} {S H : Finset V}

structure ManyRuns (G : SimpleGraph V) (p : ℕ → V) (n : ℕ)
    (S H : Finset V) (b : ℕ) [NeZero b] where
  gate : Gate G p n S H
  L : Fin b → V
  R : Fin b → V
  A : Fin b → V
  B : Fin b → V
  Q : Fin b → Finset V
  Z : Fin b → Finset V
  run : ∀ i, Six.Route G (Q i) (L i) (R i)
  leg : ∀ i, Six.Route G (Z i) (A i) (B i)
  inside : ∀ i, Q i ⊆ H
  outside : ∀ i, Disjoint (Z i) H
  disjoint : ∀ {i j}, i ≠ j → Disjoint (Q i) (Q j)
  leg_disjoint : ∀ {i j}, i ≠ j → Disjoint (Z i) (Z j)
  starts : ∀ i, L i ∈ openers p n S H
  finishes : ∀ i, R i ∈ openers (rev p n) n S H
  leftS : ∀ i, A i ∈ S
  rightS : ∀ i, B i ∈ S
  route_arc : ∀ i, Arc p n (R i) (A i)
  enter_arc : ∀ i, Arc p n (B i) (L (i+1))
  leave : ∀ i, G.Adj (R i) (A i)
  enter : ∀ i, G.Adj (B i) (L (i+1))
  cover : ∀ v, On p n v ↔ ∃ i, v ∈ Q i ∨ v ∈ Z i
  left_inj : Function.Injective L
  right_inj : Function.Injective R
  starts_eq : univ.image L = openers p n S H
  finishes_eq : univ.image R = openers (rev p n) n S H

namespace ManyRuns
variable [NeZero b]

def used (r : ManyRuns G p n S H b) : Finset V := univ.biUnion r.Q

theorem mem_used (r : ManyRuns G p n S H b) {v : V} :
    v ∈ r.used ↔ On p n v ∧ v ∈ H := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact ⟨(r.cover _).mpr ⟨i,.inl hi⟩,r.inside i hi⟩
  rintro ⟨ho,hh⟩
  obtain ⟨i,hi⟩ := (r.cover _).mp ho
  exact mem_biUnion.mpr ⟨i,mem_univ _,hi.resolve_right
    (fun hz => Finset.disjoint_left.mp (r.outside i) hz hh)⟩

theorem used_sub (r : ManyRuns G p n S H b) : r.used ⊆ H :=
  fun _ hv => (r.mem_used.mp hv).2

theorem tips_ne (r : ManyRuns G p n S H b) {i j : Fin b} (h : i ≠ j) :
    r.L i ≠ r.L j ∧ r.L i ≠ r.R j ∧ r.R i ≠ r.L j ∧ r.R i ≠ r.R j := by
  have ne {x y : V} (hx : x ∈ r.Q i) (hy : y ∈ r.Q j) : x ≠ y :=
    fun e => Finset.disjoint_left.mp (r.disjoint h) hx (e.symm ▸ hy)
  exact ⟨ne (r.run i).first (r.run j).first,ne (r.run i).first (r.run j).last,
    ne (r.run i).last (r.run j).first,ne (r.run i).last (r.run j).last⟩

end ManyRuns
end Wow199

end

/- ArcPiecesBuild -/
section
/- Rotate before a chosen opener and enumerate the opener positions in
   increasing order. Each opener begins an interval ending at the predecessor
   of the next one. Every such interval consists of a run in H and one
   nonempty path outside H. -/

open Wow190 SimpleGraph Finset
namespace Wow199
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {n b : ℕ}
  {S H : Finset V} [NeZero b]

namespace Gate

private theorem arc_succ_val (i : Fin b) : (i+1).val = (i.val+1) % b := by
  rw [Fin.val_add,show (1 : Fin b).val = 1 % b from rfl,Nat.add_mod_mod]

private theorem arc_succ_lt (i : Fin b) (h : i.val + 1 < b) : i < i+1 := by
  rw [Fin.lt_def,arc_succ_val,Nat.mod_eq_of_lt h]
  exact Nat.lt_succ_self _

private theorem arc_succ_zero (i : Fin b) (h : ¬ i.val + 1 < b) : i+1 = 0 := by
  apply Fin.ext
  rw [arc_succ_val,show i.val+1 = b by omega,Nat.mod_self,Fin.val_zero]

private structure ArcIntervals (G : SimpleGraph V) (p : ℕ → V) (n : ℕ)
    (S H : Finset V) (a t c : Fin b → ℕ) : Prop where
  first : ∀ i, a i ≤ t i
  second : ∀ i, t i < c i
  bound : ∀ i, c i ≤ n
  ordered : ∀ {i j}, i < j → c i < a j
  covered : ∀ j, j ≤ n → ∃ i, a i ≤ j ∧ j ≤ c i
  start : ∀ i, p (a i) ∈ openers p n S H
  inside : ∀ i j, a i ≤ j → j ≤ t i → p j ∈ H
  outside : ∀ i j, t i < j → j ≤ c i → p j ∉ H
  leftS : ∀ i, p (t i+1) ∈ S
  rightS : ∀ i, p (c i) ∈ S
  enter : ∀ i, Arc p n (p (c i)) (p (a (i+1)))

private theorem arc_starts (g : Gate G p n S H) (h0 : p 0 ∈ openers p n S H)
    (hb : (openers p n S H).card = b) :
    ∃ a : Fin b → ℕ, StrictMono a ∧ a 0 = 0 ∧ (∀ i, a i ≤ n) ∧
      (∀ i, p (a i) ∈ openers p n S H) ∧
      ∀ j, j ≤ n → p j ∈ openers p n S H → ∃ i, a i = j := by
  classical
  let F := (range (n+1)).filter fun i => p i ∈ openers p n S H
  have mem (i : ℕ) : i ∈ F ↔ i ≤ n ∧ p i ∈ openers p n S H := by
    simp [F]
  have image : F.image p = openers p n S H := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ((mem _).mp hi).2
    intro hx
    obtain ⟨i,hi,rfl⟩ := opener_on hx
    exact mem_image_of_mem p ((mem _).mpr ⟨hi,hx⟩)
  have inj : Set.InjOn p (F : Set ℕ) :=
    fun _ h _ h' => g.inj ((mem _).mp h).1 ((mem _).mp h').1
  have hf : F.card = b := by rw [← card_image_of_injOn inj,image,hb]
  let a := F.orderEmbOfFin hf
  have pos (i : Fin b) := (mem _).mp (F.orderEmbOfFin_mem hf i)
  have onto (j : ℕ) (hj : j ≤ n) (ho : p j ∈ openers p n S H) :
      ∃ i, a i = j := by
    change j ∈ Set.range (F.orderEmbOfFin hf)
    rw [range_orderEmbOfFin]
    exact (mem _).mpr ⟨hj,ho⟩
  obtain ⟨i,hi⟩ := onto 0 (Nat.zero_le _) h0
  have zero : a 0 = 0 := Nat.eq_zero_of_le_zero ((a.monotone (Fin.zero_le i)).trans hi.le)
  exact ⟨a,a.strictMono,zero,fun i => (pos i).1,fun i => (pos i).2,onto⟩

private theorem arc_intervals (g : Gate G p n S H) (h0 : p 0 ∈ openers p n S H)
    (hn : p n ∈ S) (hb : (openers p n S H).card = b) :
    ∃ a t c : Fin b → ℕ, ArcIntervals G p n S H a t c := by
  obtain ⟨a,mono,zero,bound,start,onto⟩ := g.arc_starts h0 hb
  let c := fun i : Fin b => if i.val + 1 < b then a (i+1) - 1 else n
  have ac (i : Fin b) : a i ≤ c i := by
    unfold c
    split
    · rename_i h
      have := mono (arc_succ_lt i h)
      omega
    exact bound i
  have cn (i : Fin b) : c i ≤ n := by
    unfold c
    split
    · exact (Nat.sub_le _ _).trans (bound _)
    exact le_rfl
  have ord {i j : Fin b} (hij : i < j) : c i < a j := by
    have h : i.val + 1 < b := by omega
    have le : i+1 ≤ j := by
      rw [Fin.le_def,arc_succ_val,Nat.mod_eq_of_lt h]
      exact hij
    have h₁ := mono (arc_succ_lt i h)
    have h₂ := mono.monotone le
    simp only [c,ite_eq_left h]
    omega
  have cover (j : ℕ) (hj : j ≤ n) : ∃ i, a i ≤ j ∧ j ≤ c i := by
    let F := univ.filter fun i => a i ≤ j
    have hF : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,by rw [zero]; omega⟩⟩
    let i := F.max' hF
    refine ⟨i,(mem_filter.mp (F.max'_mem hF)).2,?_⟩
    unfold c
    split
    · rename_i h
      have hlt : j < a (i+1) := by
        by_contra! hle
        exact (arc_succ_lt i h).not_ge (F.le_max' (i+1) (mem_filter.mpr ⟨mem_univ _,hle⟩))
      omega
    exact hj
  have rightS (i : Fin b) : p (c i) ∈ S := by
    unfold c
    split
    · rename_i h
      have := mono (arc_succ_lt i h)
      exact g.opener_at (start (i+1)) rfl (bound _) (by omega)
    exact hn
  have enter (i : Fin b) : Arc p n (p (c i)) (p (a (i+1))) := by
    unfold c
    split
    · rename_i h
      have := mono (arc_succ_lt i h)
      have hle := bound (i+1)
      exact .inl ⟨a (i+1)-1,by omega,rfl,congrArg p (by omega)⟩
    rename_i h
    rw [arc_succ_zero i h,zero]
    exact .inr ⟨rfl,rfl⟩
  choose t hfirst hsecond inside leftS using
    fun i => g.tail_before (opener_sub (start i)) (ac i) (cn i) (rightS i)
  refine ⟨a,t,c,hfirst,hsecond,cn,@ord,cover,start,inside,?_,leftS,rightS,enter⟩
  intro i j hj hle
  change t i + 1 ≤ j at hj
  induction j, hj using Nat.le_induction with
  | base => exact fun h => Finset.disjoint_left.mp g.split h (leftS i)
  | succ j hj ih =>
    intro h
    have hjn := hle.trans (cn i)
    have hs := (g.border _ h _ ⟨j,by omega,rfl⟩ (g.adj j hjn).symm).resolve_left (ih (by omega))
    have ho : p (j+1) ∈ openers p n S H :=
      mem_openers.mpr ⟨h,_,hs,.inl ⟨j,hjn,rfl,rfl⟩⟩
    obtain ⟨l,hl⟩ := onto (j+1) hjn ho
    have hit := hfirst i
    have hil : i < l := mono.lt_iff_lt.mp (by omega)
    have := ord hil
    omega

variable [DecidableEq V]

private theorem realise_intervals (g : Gate G p n S H) (gq : Gate G q n S H)
    (arcs : ∀ u v, Arc q n u v ↔ Arc p n u v)
    (ho : ∀ v, On q n v ↔ On p n v) (hl : openers q n S H = openers p n S H)
    (hr : openers (rev q n) n S H = openers (rev p n) n S H)
    (hb : (openers p n S H).card = b)
    {a t c : Fin b → ℕ} (w : ArcIntervals G q n S H a t c) :
    Nonempty (ManyRuns G p n S H b) := by
  let Q := fun i => block q (a i) (t i)
  let Z := fun i => block q (t i + 1) (c i)
  let L := fun i => q (a i)
  let R := fun i => q (t i)
  have end_le (i : Fin b) : t i < n := (w.second i).trans_le (w.bound i)
  have sep {i j : Fin b} (hne : i ≠ j) :
      Disjoint (block q (a i) (c i)) (block q (a j) (c j)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨l,hh,he⟩ := mem_image.mp hy
    obtain ⟨hki,hkc⟩ := mem_Icc.mp hk
    obtain ⟨hlj,hlc⟩ := mem_Icc.mp hh
    have eq := gq.inj (hlc.trans (w.bound j)) (hkc.trans (w.bound i)) he
    rcases lt_or_gt_of_ne hne with h | h
    · have := w.ordered h
      omega
    have := w.ordered h
    omega
  have qs (i : Fin b) : Q i ⊆ block q (a i) (c i) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨h,h'⟩ := mem_Icc.mp hk
    exact block_mem h (h'.trans (w.second i).le)
  have zs (i : Fin b) : Z i ⊆ block q (a i) (c i) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨h,h'⟩ := mem_Icc.mp hk
    exact block_mem ((w.first i).trans (Nat.le_of_succ_le h)) h'
  have run (i : Fin b) : Six.Route G (Q i) (L i) (R i) :=
    block_route gq.toLine (w.first i) (end_le i).le
  have disj {i j : Fin b} (h : i ≠ j) : Disjoint (Q i) (Q j) :=
    (sep h).mono (qs i) (qs j)
  have left : Function.Injective L := by
    intro i j e
    by_contra hn
    exact Finset.disjoint_left.mp (disj hn) (run i).first (e.symm ▸ (run j).first)
  have right : Function.Injective R := by
    intro i j e
    by_contra hn
    exact Finset.disjoint_left.mp (disj hn) (run i).last (e.symm ▸ (run j).last)
  have starts (i : Fin b) : L i ∈ openers p n S H := by
    rw [← hl]
    exact w.start i
  have finishes (i : Fin b) : R i ∈ openers (rev p n) n S H := by
    rw [← hr]
    exact mem_closers.mpr ⟨w.inside i _ (w.first i) le_rfl,_,w.leftS i,
      .inl ⟨_,end_le i,rfl,rfl⟩⟩
  have exact_image {F : Fin b → V} {T : Finset V} (inj : Function.Injective F)
      (sub : ∀ i, F i ∈ T) (card : T.card = b) : univ.image F = T := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact sub i
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,card]
  refine ⟨⟨g,L,R,fun i => q (t i + 1),fun i => q (c i),Q,Z,run,
    fun i => block_route gq.toLine (w.second i) (w.bound i),?_,?_,@disj,
    fun {i j} h => (sep h).mono (zs i) (zs j),starts,finishes,
    w.leftS,w.rightS,fun i => (arcs _ _).mp (.inl ⟨_,end_le i,rfl,rfl⟩),
    fun i => (arcs _ _).mp (w.enter i),
    fun i => gq.adj _ (end_le i),fun i => gq.toCircuit.arc_adj (w.enter i),?_,left,right,
    exact_image left starts hb,exact_image right finishes (g.equal_tips.trans hb)⟩⟩
  · intro i x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact w.inside i j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  · intro i
    apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact w.outside i j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  intro v
  rw [← ho]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,hi'⟩ := w.covered _ hj
    rcases le_or_gt j (t i) with h | h
    · exact ⟨i,.inl (block_mem hi h)⟩
    exact ⟨i,.inr (block_mem h hi')⟩
  rintro ⟨i,hm⟩
  exact block_on (w.bound i) (hm.elim (fun h => qs i h) (fun h => zs i h))

/-- The construction applies even when the last outside path or a run
    is a singleton. The only requirement on the run count is positivity. -/
theorem many_runs_of_pos (g : Gate G p n S H) (hp : 0 < b)
    (hb : (openers p n S H).card = b) : Nonempty (ManyRuns G p n S H b) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (openers p n S H).card by rwa [hb])
  obtain ⟨_,s,hs,he⟩ := mem_openers.mp hx
  obtain ⟨q,gq,last,ho,arcs,hl,hr⟩ := g.cut he.on.1
  have hnext : Arc p n s (q 0) := (arcs _ _).mp (.inr ⟨last,rfl⟩)
  have hq := g.toCircuit.out_eq hnext he
  have hn : q n ∈ S := last.symm ▸ hs
  have hstart : q 0 ∈ openers q n S H := by rwa [hq,hl]
  obtain ⟨a,t,c,w⟩ := gq.arc_intervals hstart hn ((congrArg Finset.card hl).trans hb)
  exact g.realise_intervals gq arcs ho hl hr hb w

theorem many_runs (g : Gate G p n S H) (h4 : 4 ≤ b)
    (hb : (openers p n S H).card = b) : Nonempty (ManyRuns G p n S H b) :=
  g.many_runs_of_pos (by omega) hb

end Gate
end Wow199

end

/- ArcGlue -/
section
/- An open run contributes its following outside path. Every closed run
   and its following outside path extend the previous open leg. -/

open SimpleGraph Finset
namespace Wow199
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V}
  {n b : ℕ} [NeZero b] {S H : Finset V}

structure OpenLegs (r : ManyRuns G p n S H b) (K : Finset (Fin b))
    (A : Fin b → Finset V) where
  π : ↥(univ \ K : Finset (Fin b)) ≃ ↥(univ \ K : Finset (Fin b))
  W : ↥(univ \ K : Finset (Fin b)) → Finset V
  a : ↥(univ \ K : Finset (Fin b)) → V
  b' : ↥(univ \ K : Finset (Fin b)) → V
  route : ∀ i, Six.Route G (W i) (a i) (b' i)
  disjoint : ∀ {i j}, i ≠ j → Disjoint (W i) (W j)
  cover : univ.biUnion W = univ.biUnion r.Z ∪ K.biUnion A
  leftS : ∀ i, a i ∈ S
  rightS : ∀ i, b' i ∈ S
  leave : ∀ i, G.Adj (r.R i.val) (a i)
  enter : ∀ i, G.Adj (b' i) (r.L (π i).val)

namespace OpenLegs

variable {K : Finset (Fin b)} {A : Fin b → Finset V}

private def advance (i : Fin b) (t : ℕ) : Fin b := i + Fin.ofNat b t

private theorem zero_step (i : Fin b) : advance i 0 = i := by simp [advance]

private theorem sum_step (i : Fin b) (t u : ℕ) :
    advance i (t+u) = advance (advance i t) u := by
  have h : Fin.ofNat b (t+u) = Fin.ofNat b t + Fin.ofNat b u := by
    apply Fin.ext
    exact Nat.add_mod t u b
  simp only [advance,h,add_assoc]

private theorem next_step (i : Fin b) (t : ℕ) :
    advance i (t+1) = advance i t + 1 := by rw [sum_step]; rfl

private theorem step_inj {i : Fin b} {t u : ℕ} (ht : t < b) (hu : u < b)
    (e : advance i t = advance i u) : t = u := by
  have eq := congrArg Fin.val (add_left_cancel e)
  simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hu] using eq

/-- The d closed indices strictly between i and its first open successor. -/
private structure Stretch (K : Finset (Fin b)) (i : Fin b) (d : ℕ) : Prop where
  start : i ∈ univ \ K
  short : d < b
  stop : advance i (d+1) ∈ univ \ K
  inner : ∀ t, 0 < t → t ≤ d → advance i t ∈ K

private theorem find_stretch {i : Fin b} (hi : i ∈ univ \ K) :
    ∃ d, Stretch K i d := by
  have full : advance i (b-1+1) ∈ univ \ K := by
    rw [Nat.sub_add_cancel (NeZero.one_le : 1 ≤ b)]
    simpa [advance] using hi
  have hex : ∃ t : ℕ, advance i (t+1) ∈ univ \ K := ⟨b-1,full⟩
  have hbound := Nat.find_min' hex full
  have hb := NeZero.pos b
  refine ⟨Nat.find hex,hi,by omega,Nat.find_spec hex,?_⟩
  intro t ht hle
  by_contra hn
  exact Nat.find_min hex (show t-1 < Nat.find hex by omega)
    (by rw [Nat.sub_add_cancel ht]; exact mem_sdiff.mpr ⟨mem_univ _,hn⟩)

/-- Coinciding positions have the same initial open index when the offset
    difference cannot reach either next open index. This includes the
    two terminal positions, which proves injectivity of the matching. -/
private theorem same_start {i j : Fin b} {d e t u : ℕ}
    (hi : Stretch K i d) (hj : Stretch K j e) (ht : t ≤ d + u) (hu : u ≤ e + t)
    (eq : advance i t = advance j u) : i = j := by
  rcases lt_trichotomy t u with h | h | h
  · have heq : i = advance j (u-t) := by
      have h' : advance i t = advance (advance j (u-t)) t := by
        rw [← sum_step,Nat.sub_add_cancel h.le,eq]
      exact add_right_cancel h'
    exact ((mem_sdiff.mp hi.start).2 (heq.symm ▸ hj.inner (u-t) (by omega) (by omega))).elim
  · subst u
    exact add_right_cancel eq
  have heq : j = advance i (t-u) := by
    have h' : advance j u = advance (advance i (t-u)) u := by
      rw [← sum_step,Nat.sub_add_cancel h.le,eq]
    exact add_right_cancel h'
  exact ((mem_sdiff.mp hj.start).2 (heq.symm ▸ hi.inner (t-u) (by omega) (by omega))).elim

private theorem stretch_cover (hopen : (univ \ K).Nonempty)
    {len : ↥(univ \ K : Finset (Fin b)) → ℕ}
    (h : ∀ i, Stretch K i.val (len i)) (v : Fin b) :
    ∃ i, ∃ t ≤ len i, advance i.val t = v := by
  obtain ⟨start,hs⟩ := hopen
  have aux (k : ℕ) : ∃ i, ∃ t ≤ len i, advance i.val t = advance start k := by
    induction k with
    | zero => exact ⟨⟨start,hs⟩,0,Nat.zero_le _,rfl⟩
    | succ k ih =>
      obtain ⟨i,t,ht,eq⟩ := ih
      have he : advance i.val (t+1) = advance start (k+1) := by
        rw [next_step,next_step,eq]
      rcases lt_or_eq_of_le ht with hl | hlast
      · exact ⟨i,t+1,hl,he⟩
      subst t
      exact ⟨⟨_,(h i).stop⟩,0,Nat.zero_le _,(zero_step _).trans he⟩
  have hv : advance start (v-start).val = v := by
    rw [advance,Fin.ofNat_val_eq_self,add_comm,sub_add_cancel]
  exact hv ▸ aux (v-start).val

private def part (r : ManyRuns G p n S H b) (K : Finset (Fin b))
    (A : Fin b → Finset V) (i : Fin b) :=
  if i ∈ K then A i ∪ r.Z i else r.Z i

private def chain (r : ManyRuns G p n S H b) (K : Finset (Fin b))
    (A : Fin b → Finset V) (i : Fin b) (t : ℕ) :=
  (range (t+1)).biUnion (fun u => part r K A (advance i u))

private theorem part_disjoint (r : ManyRuns G p n S H b)
    (hsub : ∀ i ∈ K, A i ⊆ H)
    (hdis : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (A i) (A j))
    {i j : Fin b} (hne : i ≠ j) : Disjoint (part r K A i) (part r K A j) := by
  have hz := r.leg_disjoint hne
  have cross {u : Fin b} (hu : u ∈ K) (v : Fin b) : Disjoint (A u) (r.Z v) :=
    ((r.outside v).mono_right (hsub u hu)).symm
  unfold part
  split_ifs with hi hj hj
  · exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hdis _ hi _ hj hne,cross hi j⟩,
       disjoint_union_right.mpr ⟨(cross hj i).symm,hz⟩⟩
  · exact disjoint_union_left.mpr ⟨cross hi j,hz⟩
  · exact disjoint_union_right.mpr ⟨(cross hj i).symm,hz⟩
  exact hz

private theorem chain_route (r : ManyRuns G p n S H b)
    (hroute : ∀ i ∈ K, Six.Route G (A i) (r.L i) (r.R i))
    (hsub : ∀ i ∈ K, A i ⊆ H)
    (hdis : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (A i) (A j))
    {i : Fin b} {d : ℕ} (hi : Stretch K i d) (t : ℕ) (ht : t ≤ d) :
    Six.Route G (chain r K A i t) (r.A i) (r.B (advance i t)) := by
  induction t with
  | zero =>
    have hn := (mem_sdiff.mp hi.start).2
    simpa [chain,part,zero_step,hn] using r.leg i
  | succ t ih =>
    have hmem := hi.inner (t+1) (Nat.succ_pos _) ht
    let j := advance i (t+1)
    have hj : j ∈ K := hmem
    have tail : Six.Route G (part r K A j) (r.L j) (r.B j) := by
      rw [part,ite_eq_left hj]
      exact (hroute _ hj).join (r.leg j) ((r.outside j).mono_right (hsub _ hj)).symm (r.leave j)
    have sep : Disjoint (chain r K A i t) (part r K A j) := by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hv
      have hlu := mem_range.mp hu
      have hlt := hi.short
      have hne : advance i u ≠ j := by
        intro eq
        have := step_inj (show u < b by omega) (show t+1 < b by omega) eq
        omega
      exact Finset.disjoint_left.mp (part_disjoint r hsub hdis hne) hv hv'
    have entry : G.Adj (r.B (advance i t)) (r.L j) := by
      unfold j
      rw [next_step]
      exact r.enter _
    have merged := (ih (by omega)).join tail sep entry
    rw [chain,range_add_one,biUnion_insert,union_comm]
    exact merged

end OpenLegs

open OpenLegs in
theorem ManyRuns.open_legs (r : ManyRuns G p n S H b)
    {K : Finset (Fin b)} {A : Fin b → Finset V}
    (hopen : (univ \ K).Nonempty)
    (hroute : ∀ i ∈ K, Six.Route G (A i) (r.L i) (r.R i))
    (hsub : ∀ i ∈ K, A i ⊆ H)
    (hdis : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (A i) (A j)) :
    Nonempty (OpenLegs r K A) := by
  let O := ↥(univ \ K : Finset (Fin b))
  choose len stops using fun i : O => find_stretch (K := K) i.property
  let next : O → O := fun i => ⟨advance i.val (len i + 1),(stops i).stop⟩
  have inj : Function.Injective next := by
    intro i j h
    have eq : advance i.val (len i+1) = advance j.val (len j+1) := congrArg Subtype.val h
    exact Subtype.ext (same_start (stops i) (stops j) (by omega) (by omega) eq)
  let perm : O ≃ O := Equiv.ofBijective next (Finite.injective_iff_bijective.mp inj)
  let W : O → Finset V := fun i => chain r K A i.val (len i)
  have disjoint {i j : O} (hne : i ≠ j) : Disjoint (W i) (W j) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hv
    obtain ⟨u,hu,hn⟩ := mem_biUnion.mp hv'
    have ht' := mem_range.mp ht
    have hu' := mem_range.mp hu
    have hne' : advance i.val t ≠ advance j.val u := fun h =>
      hne (Subtype.ext (same_start (stops i) (stops j) (by omega) (by omega) h))
    exact Finset.disjoint_left.mp (part_disjoint r hsub hdis hne') hm hn
  have cover : univ.biUnion W = univ.biUnion r.Z ∪ K.biUnion A := by
    have full (i : Fin b) : part r K A i ⊆ univ.biUnion W := by
      obtain ⟨j,t,ht,he⟩ := stretch_cover hopen stops i
      intro v hv
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨t,mem_range.mpr
        (Nat.lt_succ_of_le ht),he.symm ▸ hv⟩⟩
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      obtain ⟨t,_,hm⟩ := mem_biUnion.mp hi
      change v ∈ part r K A (advance i.val t) at hm
      unfold part at hm
      split at hm
      · rename_i hK
        rcases mem_union.mp hm with h | h
        · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hK,h⟩)
        exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_univ _,h⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_univ _,hm⟩)
    intro hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      apply full i
      unfold part
      split
      · exact mem_union_right _ hi
      exact hi
    obtain ⟨i,hK,hi⟩ := mem_biUnion.mp h
    apply full i
    rw [part,ite_eq_left hK]
    exact mem_union_left _ hi
  refine ⟨⟨perm,W,fun i => r.A i.val,fun i => r.B (advance i.val (len i)),
    fun i => chain_route r hroute hsub hdis (stops i) _ le_rfl,@disjoint,cover,
    fun i => r.leftS _,fun i => r.rightS _,fun i => r.leave _,?_⟩⟩
  intro i
  change G.Adj (r.B (advance i.val (len i))) (r.L (advance i.val (len i+1)))
  rw [next_step]
  exact r.enter _

end Wow199

end
