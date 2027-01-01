import PrescribedPaths.RaisedCase

/- Keep all edges incident with T, and only circuit edges elsewhere.
   In a covering path from x to an old separator, each outside move
   consumes a different old outside edge. Each move back into T
   instead consumes a distinct nonneighbor of x by rotation. -/

open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {n m : ℕ}
  {x y z v w : V} {S T : Finset V}

def rim (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (T : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ T ∨ b ∈ T ∨ Arc p n a b ∨ Arc p n b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm,by rcases h.2 with h | h | h | h <;> tauto⟩⟩
  loopless := ⟨fun a h => h.1.ne rfl⟩

theorem rim_frame (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (T : Finset V) :
    Frame G (rim G p n T) T := ⟨fun _ _ h => h.1,fun _ h _ e => ⟨e,.inl h⟩⟩

theorem Circuit.rim (c : Circuit G p n) (T : Finset V) :
    Circuit (Wow199.rim G p n T) p n :=
  ⟨⟨c.inj,fun i hi => ⟨c.adj i hi,.inr (.inr (.inl (.inl ⟨i,hi,rfl,rfl⟩)))⟩⟩,
    ⟨c.close,.inr (.inr (.inl (.inr ⟨rfl,rfl⟩)))⟩⟩

noncomputable def missedBy (G : SimpleGraph V) (x : V) (T : Finset V) : Finset V := by
  classical
  exact T.filter fun v => v ≠ x ∧ ¬G.Adj x v

theorem mem_missedBy : v ∈ missedBy G x T ↔ v ∈ T ∧ v ≠ x ∧ ¬G.Adj x v := by
  classical
  exact mem_filter

namespace Outside

private def Step (q : ℕ → V) (m : ℕ) (z v : V) :=
  ∃ i, i < m ∧ q i = z ∧ q (i+1) = v

private theorem step_ne (l : Line G q m) (f : Step q m z v) (r : Step q m v z) : False := by
  obtain ⟨i,hi,hi₁,hi₂⟩ := f
  obtain ⟨j,hj,hj₁,hj₂⟩ := r
  have := l.inj hi.le hj (hi₁.trans hj₂.symm)
  have := l.inj hi hj.le (hi₂.trans hj₁.symm)
  omega

private theorem step_inj (l : Line G q m) (f : Step q m z v) (r : Step q m w v) : z = w := by
  obtain ⟨i,hi,rfl,hi₂⟩ := f
  obtain ⟨j,hj,rfl,hj₂⟩ := r
  exact congrArg q (Nat.succ.inj (l.inj hi hj (hi₂.trans hj₂.symm)))

private def Key (p q : ℕ → V) (n m : ℕ) (T : Finset V) (z : V) : Option V → Prop
  | none => z = q m
  | some a => (a ∈ T ∧ Step q m z a) ∨ (a ∉ T ∧ ∃ b, Arc p n a b ∧
      ((z = a ∧ Step q m a b) ∨ (z = b ∧ Step q m b a)))

private theorem key_inj (c : Circuit G p n) {F : SimpleGraph V} (l : Line F q m)
    {u : Option V} (h : Key p q n m T v u) (h' : Key p q n m T w u) : v = w := by
  cases u with
  | none => exact Eq.trans h (Eq.symm h')
  | some a =>
    rcases h with ⟨ha,f⟩ | ⟨ha,b,e,f⟩ <;> rcases h' with ⟨ha',r⟩ | ⟨ha',d,e',r⟩
    · exact step_inj l f r
    · exact (ha' ha).elim
    · exact (ha ha').elim
    obtain rfl := c.out_eq e e'
    rcases f with ⟨h₁,f⟩ | ⟨h₁,f⟩ <;> rcases r with ⟨h₂,r⟩ | ⟨h₂,r⟩
    · exact h₁.trans h₂.symm
    · exact (step_ne l f r).elim
    · exact (step_ne l f r).elim
    exact h₁.trans h₂.symm

private theorem nonneighbor (g : Gate G p n S T) (l : Line G q m)
    (cover : ∀ u, On p n u → On q m u)
    (allowed : ∀ u, On q m u → On p n u ∨ u ∈ T) (last : q m ∈ S)
    (hz : z ∉ T) (f : Step q m z w) (hw : w ∈ T) :
    w ∈ missedBy G (q 0) T := by
  obtain ⟨i,hi,rfl,rfl⟩ := f
  have ho := (allowed (q i) ⟨i,hi.le,rfl⟩).resolve_right hz
  have hs := (g.border _ hw _ ho (l.adj _ hi).symm).resolve_left hz
  refine mem_missedBy.mpr ⟨hw,line_ne l hi (Nat.zero_le _) (by omega),?_⟩
  intro e
  have h : Reach G q m (turn q (i+1)) := .rotate .base hi e
  apply g.blocked _ _ (h.line l) (fun v hv => h.same.mpr (cover v hv))
    (fun v hv => allowed v (h.same.mp hv))
  · simpa [turn] using hs
  simpa [turn,Nat.not_lt.mpr hi] using last

variable [DecidableEq V]

theorem edge_count (g : Gate G p n S T) (hx : x ∈ T) (h : Exposed (rim G p n T) p n S T x) :
    (openers p n S T).card ≤ (missedBy G x T).card + 1 := by
  classical
  obtain ⟨y,hy,q,m,l,cover,allowed,rfl,rfl⟩ := h
  have l' : Line G q m := ⟨l.inj,fun _ hi => (l.adj _ hi).1⟩
  let A := block p 0 n \ T
  let C := A.filter fun a => ∃ b, b ∉ T ∧ Arc p n a b
  let D := missedBy G (q 0) T
  have src {z : V} (h : On p n z) (ho : z ∉ T) : z ∈ A := by
    obtain ⟨i,hi,rfl⟩ := h
    exact mem_sdiff.mpr ⟨block_mem (Nat.zero_le _) hi,ho⟩
  have dis : Disjoint C D := Finset.disjoint_left.mpr (fun _ hC hD =>
    (mem_sdiff.mp (mem_filter.mp hC).1).2 (mem_missedBy.mp hD).1)
  have old : (openers p n S T).card ≤ (A \ C).card := by
    choose! f hf he using fun z hz => (mem_openers.mp (show z ∈ openers p n S T from hz)).2
    apply card_le_card_of_injOn f
    · intro z hz
      have ho := Finset.disjoint_right.mp g.split (hf z hz)
      refine mem_sdiff.mpr ⟨src (he z hz).on.1 ho,?_⟩
      intro hC
      obtain ⟨b,hb,e⟩ := (mem_filter.mp hC).2
      exact hb (g.toCircuit.out_eq (he z hz) e ▸ opener_sub hz)
    intro v hv w hw eq
    exact g.toCircuit.out_eq (he v hv) (eq.symm ▸ he w hw)
  have key : ∀ z ∈ A, ∃ a ∈ insert none ((C ∪ D).image some), Key p q n m T z a := by
    intro z hz
    obtain ⟨hon,ho⟩ := mem_sdiff.mp hz
    obtain ⟨i,hi,rfl⟩ := cover _ (block_on le_rfl hon)
    rcases lt_or_eq_of_le hi with hi | rfl
    · have f : Step q m (q i) (q (i+1)) := ⟨i,hi,rfl,rfl⟩
      by_cases hw : q (i+1) ∈ T
      · have hD := nonneighbor g l' cover allowed hy ho f hw
        exact ⟨_,mem_insert_of_mem (mem_image_of_mem some (mem_union_right C hD)),.inl ⟨hw,f⟩⟩
      rcases ((l.adj _ hi).2.resolve_left ho).resolve_left hw with e | e
      · have hC : q i ∈ C := mem_filter.mpr ⟨hz,_,hw,e⟩
        exact ⟨_,mem_insert_of_mem (mem_image_of_mem some (mem_union_left D hC)),
          .inr ⟨ho,_,e,.inl ⟨rfl,f⟩⟩⟩
      have hC : q (i+1) ∈ C := mem_filter.mpr ⟨src e.on.1 hw,_,ho,e⟩
      exact ⟨_,mem_insert_of_mem (mem_image_of_mem some (mem_union_left D hC)),
        .inr ⟨hw,_,e,.inr ⟨rfl,f⟩⟩⟩
    exact ⟨none,mem_insert_self ..,rfl⟩
  choose! f hf he using key
  have card : A.card ≤ (insert none ((C ∪ D).image some)).card := by
    apply card_le_card_of_injOn f hf
    intro a ha b hb h'
    exact key_inj g.toCircuit l (he a ha) (h'.symm ▸ he b hb)
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective V),
    card_union_of_disjoint dis] at card
  have sub : C ⊆ A := filter_subset ..
  have := card_sdiff_add_card_eq_card sub
  change _ ≤ D.card + 1
  omega

end Outside
end Wow199
