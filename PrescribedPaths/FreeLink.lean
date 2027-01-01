import PrescribedPaths.OrderSixLinear
import PrescribedPaths.ArmBundle
import PrescribedPaths.ArcPieces
import PrescribedPaths.PricedArms

/- FreeJoinDefs -/
section
open SimpleGraph Finset
namespace Wow199

variable {V C : Type} [DecidableEq V] {G : SimpleGraph V}
  {M A B : Finset V} {E F : Multiset V}

/-- Pairwise disjoint paths whose two ends can both be used for joining.
    A singleton contributes two incidences of its only vertex. -/
inductive Threads (G : SimpleGraph V) (M : Finset V) : Finset V → Multiset V → Prop where
  | nil : Threads G M ∅ 0
  | cons {W U : Finset V} {E : Multiset V} {x y : V}
      (path : Six.Route G W x y) (hx : x ∈ M) (hy : y ∈ M)
      (rest : Threads G M U E) (hd : Disjoint W U) :
      Threads G M (W ∪ U) (x ::ₘ y ::ₘ E)

/-- A majority color is allowed when it has at least three other ends. -/
def FreeBalance [DecidableEq C] (col : V → C) (E : Multiset V) : Prop :=
  ∀ t : C, 3 ≤ E.countP (fun v => col v ≠ t) ∨
    E.countP (fun v => col v = t) ≤ E.countP (fun v => col v ≠ t)

theorem Threads.append (h : Threads G M A E) (h' : Threads G M B F)
    (hd : Disjoint A B) : Threads G M (A ∪ B) (E + F) := by
  induction h with
  | nil => simpa using h'
  | cons path hx hy _ hw ih =>
    obtain ⟨hl,hr⟩ := disjoint_union_left.mp hd
    rw [union_assoc, Multiset.cons_add, Multiset.cons_add]
    exact .cons path hx hy (ih hr) (disjoint_union_right.mpr ⟨hw,hl⟩)

end Wow199

end

/- FreeJoinPick -/
section
open SimpleGraph Finset
namespace Wow199

variable {V C : Type} {G : SimpleGraph V}
  {M U : Finset V} {E : Multiset V} {x y z : V}

namespace Threads

variable [DecidableEq V]

theorem even (h : Threads G M U E) : ∃ n : ℕ, E.card = 2*n := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | cons _ _ _ _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,by simp only [Multiset.card_cons]; omega⟩

theorem zero (h : Threads G M U E) (he : E.card = 0) : U = ∅ := by
  cases h with
  | nil => rfl
  | cons => simp at he

/-- Remove the piece carrying a specified incidence and orient it from
    that end. This works even if both incidences are at one vertex. -/
theorem take (h : Threads G M U E) (hz : z ∈ E) :
    ∃ P R : Finset V, ∃ F : Multiset V, ∃ w : V,
      Six.Route G P z w ∧ z ∈ M ∧ w ∈ M ∧ Threads G M R F ∧
      Disjoint P R ∧ U = P ∪ R ∧ E = z ::ₘ w ::ₘ F := by
  induction h with
  | nil => simp at hz
  | @cons P R F x y hp hx hy hr hd ih =>
    rw [Multiset.mem_cons,Multiset.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact ⟨P,R,F,y,hp,hx,hy,hr,hd,rfl,rfl⟩
    · exact ⟨P,R,F,x,hp.back,hy,hx,hr,hd,rfl,Multiset.cons_swap ..⟩
    obtain ⟨Q,S,J,w,hq,hz',hw,hs,hqs,rfl,rfl⟩ := ih hz
    obtain ⟨hpq,hps⟩ := disjoint_union_right.mp hd
    refine ⟨Q,P ∪ S,x ::ₘ y ::ₘ J,w,hq,hz',hw,.cons hp hx hy hs hps,
      disjoint_union_right.mpr ⟨hpq.symm,hqs⟩,by ac_rfl,?_⟩
    rw [Multiset.cons_swap y z,Multiset.cons_swap x z,
      Multiset.cons_swap y w,Multiset.cons_swap x w]

end Threads

namespace FreeEnds

variable [DecidableEq C] {col : V → C} {t : C}

def num (col : V → C) (E : Multiset V) (t : C) : ℕ :=
  E.countP (fun v => col v = t)

theorem num_cons (col : V → C) (x : V) (E : Multiset V) (t : C) :
    num col (x ::ₘ E) t = num col E t + (if col x = t then 1 else 0) :=
  Multiset.countP_cons _ _ _

private theorem num_pair (col : V → C) (E : Multiset V) {s t : C} (hne : s ≠ t) :
    num col E s + num col E t ≤ E.card := by
  induction E using Multiset.induction_on with
  | empty => simp [num]
  | @cons v E ih =>
    rw [num_cons,num_cons,Multiset.card_cons]
    by_cases h : col v = s
    · rw [ite_eq_left h,ite_eq_right (show col v ≠ t from fun e => hne (h.symm.trans e))]
      omega
    rw [ite_eq_right h]
    split <;> omega

theorem balance_iff : FreeBalance col E ↔
    ∀ t : C, num col E t + 3 ≤ E.card ∨ 2 * num col E t ≤ E.card := by
  unfold FreeBalance num
  constructor <;> intro h t <;> specialize h t <;>
    have hp := Multiset.card_eq_countP_add_countP (fun v => col v = t) E <;>
    change E.card = E.countP (fun v => col v = t) + E.countP (fun v => col v ≠ t) at hp <;>
    omega

/-- Removing the two indicated ends leaves an admissible family. -/
def Drop (col : V → C) (E : Multiset V) (x z : V) : Prop :=
  ∀ F : Multiset V, E = x ::ₘ z ::ₘ F → FreeBalance col F

/-- In the balanced case an anchor can always be extended to a filler.
    Any other tight color has priority. -/
theorem pick (col : V → C) (x y : V) (E : Multiset V) (he : ∃ n, E.card = 2*n)
    (hn : 0 < E.card) (h : ∀ c : C, 2 * num col (x ::ₘ y ::ₘ E) c ≤ (x ::ₘ y ::ₘ E).card) :
    ∃ z ∈ E, col x ≠ col z ∧ Drop col (x ::ₘ y ::ₘ E) x z := by
  obtain ⟨m,hm⟩ := he
  obtain ⟨z,hz,hxz,hs⟩ : ∃ z ∈ E, col x ≠ col z ∧
      ∀ t, col x ≠ t → col z ≠ t → 2 * num col (x ::ₘ y ::ₘ E) t < E.card + 2 := by
    by_cases ht : ∃ c, col x ≠ c ∧ 2 * num col (x ::ₘ y ::ₘ E) c = E.card + 2
    · obtain ⟨c,hxc,hc⟩ := ht
      have hp : 0 < num col E c := by
        rw [num_cons,num_cons,ite_eq_right hxc] at hc
        split at hc <;> omega
      obtain ⟨z,hz,hzc⟩ := Multiset.countP_pos.mp hp
      refine ⟨z,hz,fun e => hxc (e.trans hzc),?_⟩
      intro t hxt hzt
      have hct : c ≠ t := fun e => hzt (hzc.trans e)
      have ht' := num_pair col (y ::ₘ E) hct
      rw [Multiset.card_cons] at ht'
      rw [num_cons,ite_eq_right hxc] at hc
      rw [num_cons,ite_eq_right hxt]
      omega
    have hp : 0 < E.countP (fun v => col v ≠ col x) := by
      have hsum : E.card = num col E (col x) + E.countP (fun v => col v ≠ col x) :=
        Multiset.card_eq_countP_add_countP _ _
      have hx := h (col x)
      rw [num_cons,num_cons,ite_eq_left rfl,Multiset.card_cons,Multiset.card_cons] at hx
      omega
    obtain ⟨z,hz,hzx⟩ := Multiset.countP_pos.mp hp
    refine ⟨z,hz,hzx.symm,?_⟩
    intro t hxt _
    have hb := h t
    rw [Multiset.card_cons, Multiset.card_cons] at hb
    exact lt_of_le_of_ne hb (fun eq => ht ⟨t,hxt,eq⟩)
  refine ⟨z,hz,hxz,?_⟩
  intro F heq
  apply balance_iff.mpr
  intro t
  right
  have ht := h t
  rw [heq,num_cons,num_cons,Multiset.card_cons,Multiset.card_cons] at ht
  by_cases hxt : col x = t
  · rw [ite_eq_left hxt] at ht
    omega
  by_cases hzt : col z = t
  · rw [ite_eq_left hzt] at ht
    omega
  have hlt := hs t hxt hzt
  have he' := congrArg Multiset.card heq
  simp only [Multiset.card_cons] at he'
  rw [heq,num_cons,num_cons,ite_eq_right hxt,ite_eq_right hzt] at hlt
  omega

/-- A strict majority has at least five occurrences. Joining any two
    of them leaves the required numerical alternative valid. -/
theorem major (hb : FreeBalance col E) (he : ∃ n, E.card = 2*n)
    (ht : E.card < 2 * num col E t) :
    5 ≤ num col E t ∧ ∀ x z, col x = t → col z = t → Drop col E x z := by
  obtain ⟨m,hm⟩ := he
  have h := balance_iff.mp hb t
  have h5 : 5 ≤ num col E t := by omega
  refine ⟨h5,?_⟩
  intro x z hx hz F heq
  subst E
  simp only [num_cons,Multiset.card_cons,ite_eq_left hx,ite_eq_left hz] at h5 h ht
  apply balance_iff.mpr
  intro s
  left
  by_cases e : s = t
  · subst s
    omega
  have := num_pair col F e
  omega

end FreeEnds
end Wow199

end

/- FreeJoinFuse -/
section
open SimpleGraph Finset
namespace Wow199
namespace FreeEnds

variable {V C : Type} [DecidableEq V] {G : SimpleGraph V} {M A U : Finset V}
  {E : Multiset V} {x y z : V} {col : V → C} {t : C}

/-- Two separate pieces have been joined at ends of the indicated color. -/
def Fused (G : SimpleGraph V) (M U : Finset V) (E : Multiset V) (col : V → C) (t : C) :=
  ∃ F : Multiset V, Threads G M U F ∧
    ∃ u v : V, col u = t ∧ col v = t ∧ E = u ::ₘ v ::ₘ F

private theorem third_edge (hs : K3.independenceNumber G M ≤ 2)
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : ¬G.Adj x y) (h2 : ¬G.Adj x z) : G.Adj y z := by
  classical
  by_contra h3
  have hi : K3.Independent G {x,y,z} := by
    intro a ha b hb e
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact e.ne rfl
    · exact h1 e
    · exact h2 e
    · exact h1 e.symm
    · exact e.ne rfl
    · exact h3 e
    · exact h2 e.symm
    · exact h3 e.symm
    exact e.ne rfl
  have sub : ({x,y,z} : Finset V) ⊆ M := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,hy,hz⟩
  have hl : ({x,y,z} : Finset V).card ≤ K3.independenceNumber G M :=
    Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sub,hi⟩)
  have hcard : ({x,y,z} : Finset V).card = 3 := by simp [hxy,hxz,hyz]
  omega

private theorem fuse_at (ha : Six.Route G A x y) (hy : y ∈ M)
    (h : Threads G M U E) (hd : Disjoint A U) (hx : col x = t)
    (hh : ∃ z ∈ E, col z = t ∧ G.Adj x z) :
    Fused G M (A ∪ U) (x ::ₘ y ::ₘ E) col t := by
  obtain ⟨z,hz,hzt,he⟩ := hh
  obtain ⟨P,R,F,w,hp,_,hw,hr,hpr,rfl,rfl⟩ := h.take hz
  obtain ⟨hap,har⟩ := disjoint_union_right.mp hd
  have hj := ha.back.join hp hap he
  rw [← union_assoc]
  exact ⟨_,.cons hj hy hw hr (disjoint_union_left.mpr ⟨har,hpr⟩),
    x,z,hx,hzt,by rw [Multiset.cons_swap y z]⟩

private theorem Fused.keep (h : Fused G M U E col t) (ha : Six.Route G A x y)
    (hx : x ∈ M) (hy : y ∈ M) (hd : Disjoint A U) :
    Fused G M (A ∪ U) (x ::ₘ y ::ₘ E) col t := by
  obtain ⟨F,hf,u,v,hu,hv,rfl⟩ := h
  refine ⟨_,.cons ha hx hy hf hd,u,v,hu,hv,?_⟩
  rw [Multiset.cons_swap y u,Multiset.cons_swap x u,
    Multiset.cons_swap y v,Multiset.cons_swap x v]

variable [DecidableEq C]

omit [DecidableEq V] in
private theorem drop_count (col : V → C) (t : C) (E : Multiset V) (x y : V) :
    num col (x ::ₘ y ::ₘ E) t ≤ num col E t + 2 := by
  rw [num_cons,num_cons]
  split <;> split <;> omega

/-- With three occurrences on filler paths, two different paths supply
    a vertex each. Together with an outside vertex they force an edge. -/
theorem hit_or_fuse (h : Threads G M U E) (hs : K3.independenceNumber G M ≤ 2)
    (hx : x ∈ M) (hxU : x ∉ U) (ht : 3 ≤ num col E t) :
    (∃ z ∈ E, col z = t ∧ G.Adj x z) ∨ Fused G M U E col t := by
  by_cases he : ∃ z ∈ E, col z = t ∧ G.Adj x z
  · exact .inl he
  right
  obtain ⟨u,hu,hut⟩ := Multiset.countP_pos.mp (show 0 < num col E t by omega)
  obtain ⟨P,R,F,w,hp,hum,hw,hr,hpr,rfl,rfl⟩ := h.take hu
  have := drop_count col t F u w
  obtain ⟨v,hv,hvt⟩ := Multiset.countP_pos.mp (show 0 < num col F t by omega)
  obtain ⟨Q,S,J,b,hq,hvm,_,_,_,heq,_⟩ := hr.take hv
  have hvR : v ∈ R := heq.symm ▸ mem_union_left _ hq.first
  have hxu : x ≠ u := fun e => hxU (e.symm ▸ mem_union_left _ hp.first)
  have hxv : x ≠ v := fun e => hxU (e.symm ▸ mem_union_right _ hvR)
  have huv : u ≠ v := fun e => Finset.disjoint_left.mp hpr hp.first (e.symm ▸ hvR)
  have hadj := third_edge hs hx hum hvm hxu hxv huv
    (fun e => he ⟨u,by simp,hut,e⟩) (fun e => he ⟨v,by simp [hv],hvt,e⟩)
  exact fuse_at hp hw hr hpr hut ⟨v,hv,hvt,hadj⟩

/-- Five incidences guarantee a pair on two distinct filler paths. -/
theorem fuse_five (h : Threads G M U E) (hs : K3.independenceNumber G M ≤ 2)
    (ht : 5 ≤ num col E t) : Fused G M U E col t := by
  obtain ⟨u,hu,hut⟩ := Multiset.countP_pos.mp (show 0 < num col E t by omega)
  obtain ⟨P,R,F,w,hp,hum,hw,hr,hpr,rfl,rfl⟩ := h.take hu
  have := drop_count col t F u w
  have huR := Finset.disjoint_left.mp hpr hp.first
  rcases hit_or_fuse hr hs hum huR (show 3 ≤ num col F t by omega) with hh | hf
  · exact fuse_at hp hw hr hpr hut hh
  exact hf.keep hp hum hw hpr

/-- Either extend one anchor or join two fillers, never closing the
    two anchors prematurely. -/
theorem move (h : Threads G M U E) (hc : CompleteAcross G M col)
    (hs : K3.independenceNumber G M ≤ 2)
    (hx : x ∈ M) (hy : y ∈ M) (hxu : x ∉ U) (hyu : y ∉ U)
    (hn : 0 < E.card) (hb : FreeBalance col (x ::ₘ y ::ₘ E)) :
    (∃ z ∈ E, G.Adj x z ∧ Drop col (x ::ₘ y ::ₘ E) x z) ∨
    (∃ z ∈ E, G.Adj y z ∧ Drop col (y ::ₘ x ::ₘ E) y z) ∨
    (∃ F, Threads G M U F ∧ F.card < E.card ∧ FreeBalance col (x ::ₘ y ::ₘ F)) := by
  by_cases hsmall : ∀ t : C, 2 * num col (x ::ₘ y ::ₘ E) t ≤ (x ::ₘ y ::ₘ E).card
  · obtain ⟨z,hz,hxz,hgood⟩ := pick col x y E h.even hn hsmall
    obtain ⟨_,_,_,_,_,hzm,_⟩ := h.take hz
    exact .inl ⟨z,hz,hc _ hx _ hzm hxz,hgood⟩
  obtain ⟨t,ht⟩ := not_forall.mp hsmall
  obtain ⟨n,hE⟩ := h.even
  have he : ∃ m, (x ::ₘ y ::ₘ E).card = 2*m :=
    ⟨n+1,by simp only [Multiset.card_cons]; omega⟩
  obtain ⟨h5,hd⟩ := major hb he (lt_of_not_ge ht)
  have finish (hf : Fused G M U E col t) :
      ∃ F, Threads G M U F ∧ F.card < E.card ∧ FreeBalance col (x ::ₘ y ::ₘ F) := by
    obtain ⟨F,hf,u,v,hu,hv,rfl⟩ := hf
    refine ⟨F,hf,by simp,hd u v hu hv _ ?_⟩
    rw [Multiset.cons_swap y u,Multiset.cons_swap x u,
      Multiset.cons_swap y v,Multiset.cons_swap x v]
  have := drop_count col t E x y
  by_cases hxt : col x = t
  · rcases hit_or_fuse h hs hx hxu (show 3 ≤ num col E t by omega) with ⟨z,hz,hzt,e⟩ | hf
    · exact .inl ⟨z,hz,e,hd x z hxt hzt⟩
    exact .inr (.inr (finish hf))
  by_cases hyt : col y = t
  · rcases hit_or_fuse h hs hy hyu (show 3 ≤ num col E t by omega) with ⟨z,hz,hzt,e⟩ | hf
    · have hgood := hd y z hyt hzt
      rw [Multiset.cons_swap x y] at hgood
      exact .inr (.inl ⟨z,hz,e,hgood⟩)
    exact .inr (.inr (finish hf))
  rw [num_cons,num_cons,ite_eq_right hxt,ite_eq_right hyt] at h5
  exact .inr (.inr (finish (fuse_five h hs (show 5 ≤ num col E t by omega))))

end FreeEnds
end Wow199

end

/- FreeJoin -/
section
open SimpleGraph Finset
namespace Wow199
namespace Threads

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {M U A B : Finset V} {a b x y : V} {E : Multiset V} {col : V → C}

/-- Join two anchored paths and any number of disjoint filler paths.
    Both fixed ends are preserved. Every recursive step consumes exactly
    two free incidences, including the case of a singleton filler. -/
theorem join (h : Threads G M U E) (hc : CompleteAcross G M col)
    (hs : K3.independenceNumber G M ≤ 2)
    (ha : Six.Route G A a x) (hb : Six.Route G B b y)
    (hx : x ∈ M) (hy : y ∈ M) (hab : Disjoint A B) (hu : Disjoint (A ∪ B) U)
    (hbal : FreeBalance col (x ::ₘ y ::ₘ E)) : Six.Route G (A ∪ B ∪ U) a b := by
  generalize hn : E.card = n
  induction n using Nat.strong_induction_on generalizing U E A B x y with
  | ind n ih =>
    by_cases hpos : 0 < E.card
    · obtain ⟨hau,hbu⟩ := disjoint_union_left.mp hu
      have hxu := Finset.disjoint_left.mp hau ha.last
      have hyu := Finset.disjoint_left.mp hbu hb.last
      rcases FreeEnds.move h hc hs hx hy hxu hyu hpos hbal with
        ⟨z,hz,e,hd⟩ | ⟨z,hz,e,hd⟩ | ⟨F,hf,hlt,hd⟩
      · obtain ⟨P,R,F,w,hp,_,hw,hr,hpr,rfl,rfl⟩ := h.take hz
        obtain ⟨hap,har⟩ := disjoint_union_right.mp hau
        obtain ⟨hbp,hbr⟩ := disjoint_union_right.mp hbu
        have hab' : Disjoint (A ∪ P) B := disjoint_union_left.mpr ⟨hab,hbp.symm⟩
        have hu' : Disjoint (A ∪ P ∪ B) R :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨har,hpr⟩,hbr⟩
        have he := hd (w ::ₘ y ::ₘ F) (by rw [Multiset.cons_swap y z,Multiset.cons_swap y w])
        have hlt : F.card < n := by simp only [Multiset.card_cons] at hn; omega
        have res := ih F.card hlt hr (ha.join hp hap e) hb hw hy hab' hu' he rfl
        rwa [show A ∪ P ∪ B ∪ R = A ∪ B ∪ (P ∪ R) by ac_rfl] at res
      · obtain ⟨P,R,F,w,hp,_,hw,hr,hpr,rfl,rfl⟩ := h.take hz
        obtain ⟨hap,har⟩ := disjoint_union_right.mp hau
        obtain ⟨hbp,hbr⟩ := disjoint_union_right.mp hbu
        have hab' : Disjoint A (B ∪ P) := disjoint_union_right.mpr ⟨hab,hap⟩
        have hu' : Disjoint (A ∪ (B ∪ P)) R :=
          disjoint_union_left.mpr ⟨har,disjoint_union_left.mpr ⟨hbr,hpr⟩⟩
        have he := hd (x ::ₘ w ::ₘ F) (by rw [Multiset.cons_swap x z])
        have hlt : F.card < n := by simp only [Multiset.card_cons] at hn; omega
        have res := ih F.card hlt hr ha (hb.join hp hbp e) hx hw hab' hu' he rfl
        rwa [show A ∪ (B ∪ P) ∪ R = A ∪ B ∪ (P ∪ R) by ac_rfl] at res
      exact ih F.card (by omega) hf ha hb hx hy hab hu hd rfl
    have hz : E.card = 0 := Nat.eq_zero_of_not_pos hpos
    rw [h.zero hz,union_empty]
    have he : col x ≠ col y := by
      intro eq
      have ht := FreeEnds.balance_iff.mp hbal (col y)
      rw [Multiset.card_eq_zero.mp hz] at ht
      simp only [FreeEnds.num_cons,Multiset.card_cons,Multiset.card_zero,
        eq,ite_true] at ht
      omega
    exact ha.join hb.back hab (hc x hx y hy he)

end Threads
end Wow199

end

/- Release -/
section
/- Two entrances are released. Runs in K still link their own outside
   edges. Every remaining terminal belongs to its own rooted path.
   Endpoint counts record both occurrences at a singleton. -/
open SimpleGraph Finset
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {M H S T U D : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
  {r : ManyRuns G p n S H b} {X K : Finset (Fin b)} {col : V → C}

def ManyRuns.demand (r : ManyRuns G p n S H b) (X K : Finset (Fin b)) : Finset V :=
  ((univ \ K).image r.R) ∪ (((univ \ K) \ X).image r.L)

def FairEnds (col : V → C) (D U : Finset V) : Prop :=
  ∀ t : C, 3 + 2*(sliceOf col U t).card + D.card ≤ 2*U.card + (sliceOf col D t).card ∨
    4*(sliceOf col U t).card + D.card ≤ 2*U.card + 2*(sliceOf col D t).card

structure Release (r : ManyRuns G p n S H b) (M : Finset V) (col : V → C)
    (X K : Finset (Fin b)) (A : Fin b → Finset V) (T U : Finset V) : Prop where
  two : X.card = 2
  open_slots : Disjoint K X
  distinct : ∀ i, i ∉ K → i ∉ X → r.L i ≠ r.R i
  closed : ∀ i ∈ K, Six.Route G (A i) (r.L i) (r.R i)
  inside : ∀ i ∈ K, A i ⊆ H
  sep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (A i) (A j)
  rest : T ⊆ H
  disjoint : Disjoint (K.biUnion A) T
  cover : r.used ⊆ K.biUnion A ∪ T
  pieces : Bundle G M col T (r.demand X K) U

def insideCount (col : V → C) (D U : Finset V) (t : C) : ℕ :=
  2 * (sliceOf col U t).card - (sliceOf col D t).card

def outsideCount (col : V → C) (D U : Finset V) (t : C) : ℕ :=
  2 * U.card - D.card - insideCount col D U t

theorem fair_iff (hd : D ⊆ U) : FairEnds col D U ↔
    ∀ t, 3 ≤ outsideCount col D U t ∨ insideCount col D U t ≤ outsideCount col D U t := by
  simp only [FairEnds,outsideCount,insideCount]
  apply forall_congr'
  intro t
  have hh := card_le_card (sliceOf_mono (col := col) (c := t) hd)
  have hu := card_le_card (sliceOf_sub col U t)
  have h := card_le_card hd
  have h1 := card_le_card (sliceOf_sub col (U \ D) t)
  rw [sliceOf_diff] at h1
  have := card_sdiff_add_card_eq_card (sliceOf_mono (col := col) (c := t) hd)
  have := card_sdiff_add_card_eq_card hd
  omega

end Wow199

end

/- FreeLinkCount -/
section
/- Each demanded root leaves one free end of its color, and every
   undemanded root leaves two. Counts are with multiplicity. -/

open SimpleGraph Finset
namespace Wow199.FreeLink
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {M T U D A B : Finset V} {col : V → C} {f : V → Finset V}
  {E F : Multiset V} {n : ℕ} {x y a b : V}

def Load (col : V → C) (n : ℕ) (E : Multiset V) (D : Finset V) : Prop :=
  E.card = n * D.card ∧ ∀ t : C, FreeEnds.num col E t = n * (sliceOf col D t).card

namespace Load

omit [DecidableEq V] in
theorem empty (col : V → C) (n : ℕ) : Load col n 0 ∅ := by
  simp [Load, FreeEnds.num, sliceOf]

theorem add (he : Load col n E A) (hf : Load col n F B) (hd : Disjoint A B) :
    Load col n (E + F) (A ∪ B) := by
  constructor
  · rw [Multiset.card_add,he.1,hf.1,card_union_of_disjoint hd,Nat.mul_add]
  intro t
  have hd' := hd.mono (sliceOf_sub col A t) (sliceOf_sub col B t)
  rw [sliceOf_union,card_union_of_disjoint hd',Nat.mul_add,← he.2 t,← hf.2 t]
  exact Multiset.countP_add _ _ _

omit [DecidableEq V] in
private theorem slice_single (col : V → C) (a : V) (t : C) :
    (sliceOf col {a} t).card = (if col a = t then 1 else 0) := by
  by_cases h : col a = t
  · have he : sliceOf col {a} t = {a} := by ext v; simp [mem_sliceOf]; rintro rfl; exact h
    rw [he,card_singleton,ite_eq_left h]
  have he : sliceOf col {a} t = ∅ := by ext v; simp [mem_sliceOf]; rintro rfl; exact h
  rw [he,card_empty,ite_eq_right h]

omit [DecidableEq V] in
theorem single (h : col x = col a) : Load col 1 (x ::ₘ 0) {a} := by
  refine ⟨by simp,?_⟩
  intro t
  rw [FreeEnds.num_cons,slice_single,h]
  simp [FreeEnds.num]

theorem pair (ha : col x = col a) (hb : col y = col b) (hne : a ≠ b) :
    Load col 1 (x ::ₘ y ::ₘ 0) {a,b} := by
  have h := (single ha).add (single hb) (disjoint_singleton_left.mpr (by simpa using hne))
  rw [Multiset.cons_add,zero_add,singleton_union] at h
  exact h

omit [DecidableEq V] in
theorem double (h : col y = col x) : Load col 2 (x ::ₘ y ::ₘ 0) {x} := by
  refine ⟨by simp,?_⟩
  intro t
  rw [FreeEnds.num_cons,FreeEnds.num_cons,h,slice_single]
  simp only [FreeEnds.num,Multiset.countP_zero]
  omega

theorem balance (he : Load col 1 E D) (hf : Load col 2 F (U \ D)) (hd : D ⊆ U)
    (h : FairEnds col D U) : FreeBalance col (E + F) := by
  apply FreeEnds.balance_iff.mpr
  intro t
  have ht := h t
  have hdiff := card_sdiff_add_card_eq_card hd
  have hsub : sliceOf col D t ⊆ sliceOf col U t := sliceOf_mono hd
  have hcol := card_sdiff_add_card_eq_card hsub
  have hs : FreeEnds.num col (E + F) t = FreeEnds.num col E t + FreeEnds.num col F t :=
    Multiset.countP_add _ _ _
  rw [hs,he.2,hf.2,sliceOf_diff,Multiset.card_add,he.1,hf.1]
  omega

end Load

/-- Undemanded bundle paths become the remaining free pieces. -/
theorem extras (h : Strands G M col T D U f) (A : Finset V) (hs : A ⊆ U \ D) :
    ∃ E : Multiset V, Threads G M (A.biUnion f) E ∧ Load col 2 E A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simpa using (Threads.nil (G := G) (M := M)),Load.empty ..⟩
  | @insert x A hx ih =>
    obtain ⟨hx',hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨hxu,hxd⟩ := mem_sdiff.mp hx'
    obtain ⟨y,hy,e,hr⟩ := h.parts x hxu
    obtain ⟨F,hF,hc⟩ := ih hs'
    have hd : Disjoint (f x) (A.biUnion f) := by
      rw [disjoint_biUnion_right]
      intro a ha
      exact h.sep x hxu a (mem_sdiff.mp (hs' ha)).1 (fun he => hx (he.symm ▸ ha))
    have hl := (Load.double e).add hc (disjoint_singleton_left.mpr hx)
    rw [Multiset.cons_add,Multiset.cons_add,zero_add,singleton_union] at hl
    rw [biUnion_insert]
    exact ⟨_,.cons hr (h.free x hxu hxd) hy hF hd,hl⟩

end Wow199.FreeLink

end

/- FreeLinkGather -/
section
open SimpleGraph Finset
namespace Wow199.FreeLink

variable {V C I : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]
  {G : SimpleGraph V} {col : V → C} {S M R U : Finset V}
  {P D : I → Finset V} {i j : I} {J : Finset I}

def Anchor (G : SimpleGraph V) (M S : Finset V) (col : V → C)
    (P D : Finset V) : Prop :=
  ∃ a ∈ S, ∃ x ∈ M, Six.Route G P a x ∧ Load col 1 (x ::ₘ 0) D

def Loose (G : SimpleGraph V) (M : Finset V) (col : V → C)
    (P D : Finset V) : Prop :=
  ∃ E, Threads G M P E ∧ Load col 1 E D

omit [DecidableEq I] [DecidableEq C] in
theorem away (hp : ∀ {i j}, i ≠ j → Disjoint (P i) (P j)) (hi : i ∉ J) :
    Disjoint (P i) (J.biUnion P) := by
  rw [disjoint_biUnion_right]
  exact fun j hj => hp (fun e => hi (e.symm ▸ hj))

private theorem all_loose (hp : ∀ {i j}, i ≠ j → Disjoint (P i) (P j))
    (hd : ∀ {i j}, i ≠ j → Disjoint (D i) (D j))
    (h : ∀ k ∈ J, Loose G M col (P k) (D k)) :
    Loose G M col (J.biUnion P) (J.biUnion D) := by
  induction J using Finset.induction_on with
  | empty =>
    simpa [Loose] using (show Loose G M col ∅ ∅ from ⟨0,.nil,Load.empty ..⟩)
  | @insert k J hk ih =>
    obtain ⟨E,he,hce⟩ := h k (mem_insert_self ..)
    obtain ⟨F,hf,hcf⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [biUnion_insert,biUnion_insert]
    exact ⟨_,he.append hf (away hp hk), hce.add hcf (away hd hk)⟩

/-- Exactly two legs have one fixed end in S. All other legs and the
    undemanded pieces have two free ends in M. -/
theorem gather [Fintype I] (hc : CompleteAcross G M col)
    (hs : K3.independenceNumber G M ≤ 2)
    (hp : ∀ {i j}, i ≠ j → Disjoint (P i) (P j))
    (hd : ∀ {i j}, i ≠ j → Disjoint (D i) (D j))
    (hij : i ≠ j)
    (hi : Anchor G M S col (P i) (D i)) (hj : Anchor G M S col (P j) (D j))
    (hl : ∀ k, k ≠ i → k ≠ j → Loose G M col (P k) (D k))
    (hR : Disjoint (univ.biUnion P) R)
    (he : ∃ E, Threads G M R E ∧ Load col 2 E (U \ univ.biUnion D))
    (hu : univ.biUnion D ⊆ U) (hf : FairEnds col (univ.biUnion D) U) :
    ∃ a ∈ S, ∃ b ∈ S, Six.Route G (univ.biUnion P ∪ R) a b := by
  let J := (univ.erase i).erase j
  have hiJ : i ∉ J := by simp [J]
  have hjJ : j ∉ J := by simp [J]
  have cover (Q : I → Finset V) : univ.biUnion Q = Q i ∪ (Q j ∪ J.biUnion Q) := by
    rw [← biUnion_insert,← biUnion_insert]
    have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
    unfold J
    rw [insert_erase hj',insert_erase (mem_univ i)]
  obtain ⟨a,ha,x,hx,pa,ea⟩ := hi
  obtain ⟨b,hb,y,hy,pb,eb⟩ := hj
  obtain ⟨E,hE,eE⟩ := all_loose hp hd (J := J) (by
    intro k hk
    exact hl k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1)
  obtain ⟨F,hF,eF⟩ := he
  have hload := ea.add (eb.add eE (away hd hjJ))
    (disjoint_union_right.mpr ⟨hd hij,away hd hiJ⟩)
  rw [Multiset.cons_add,Multiset.cons_add,zero_add,zero_add,← cover D] at hload
  have hb' := hload.balance eF hu hf
  rw [Multiset.cons_add,Multiset.cons_add] at hb'
  rw [cover P] at hR
  obtain ⟨hiR,hjR'⟩ := disjoint_union_left.mp hR
  obtain ⟨hjR,hJR⟩ := disjoint_union_left.mp hjR'
  have hrest := hE.append hF hJR
  have hsep : Disjoint (P i ∪ P j) (J.biUnion P ∪ R) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨away hp hiJ,hiR⟩,disjoint_union_right.mpr ⟨away hp hjJ,hjR⟩⟩
  refine ⟨a,ha,b,hb,?_⟩
  have res := hrest.join hc hs pa pb hx hy (hp hij) hsep hb'
  rw [cover P,← union_assoc,union_assoc (P i ∪ P j)]
  exact res

end Wow199.FreeLink

end

/- FreeLinkLegs -/
section
/- A leg takes the right tip at its origin and, unless the incoming edge
   there is released, the left tip at its destination. -/
open SimpleGraph Finset
namespace Wow199.OpenLegs
open FreeLink
variable {V C : Type} [DecidableEq V] {G : SimpleGraph V}
  {M S H T U : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
  {r : ManyRuns G p n S H b} {X K : Finset (Fin b)} {A : Fin b → Finset V}
  {col : V → C} {f : V → Finset V}

abbrev Slot {b : ℕ} (K : Finset (Fin b)) := ↥(univ \ K : Finset (Fin b))

def labels (o : OpenLegs r K A) (X : Finset (Fin b)) (i : Slot K) : Finset V :=
  if (o.π i).val ∈ X then {r.R i.val} else {r.R i.val, r.L (o.π i).val}

def body (o : OpenLegs r K A) (X : Finset (Fin b)) (f : V → Finset V) (i : Slot K) :
    Finset V := o.W i ∪ (o.labels X i).biUnion f

theorem mem_labels (o : OpenLegs r K A) (i : Slot K) (v : V) :
    v ∈ o.labels X i ↔ v = r.R i.val ∨ ((o.π i).val ∉ X ∧ v = r.L (o.π i).val) := by
  unfold labels
  split <;> rename_i h <;> simp [h]

theorem labels_cover (o : OpenLegs r K A) (X : Finset (Fin b)) :
    univ.biUnion (o.labels X) = r.demand X K := by
  ext v
  rw [ManyRuns.demand,mem_biUnion,mem_union,mem_image,mem_image]
  constructor
  · rintro ⟨i,_,hv⟩
    rcases (o.mem_labels i v).mp hv with he | ⟨hn,he⟩
    · exact .inl ⟨i.val,i.property,he.symm⟩
    exact .inr ⟨_,mem_sdiff.mpr ⟨(o.π i).property,hn⟩,he.symm⟩
  rintro (⟨i,hi,he⟩ | ⟨i,hi,he⟩)
  · exact ⟨⟨i,hi⟩,mem_univ _,(o.mem_labels _ _).mpr (.inl he.symm)⟩
  obtain ⟨hiK,hiX⟩ := mem_sdiff.mp hi
  let j : Slot K := ⟨i,hiK⟩
  refine ⟨o.π.symm j,mem_univ _,(o.mem_labels _ _).mpr (.inr ?_)⟩
  rw [o.π.apply_symm_apply]
  exact ⟨hiX,he.symm⟩

theorem labels_sub (o : OpenLegs r K A) (X : Finset (Fin b)) (i : Slot K) :
    o.labels X i ⊆ r.demand X K := by
  rw [← o.labels_cover X]
  exact fun _ hv => mem_biUnion.mpr ⟨i,mem_univ _,hv⟩

theorem body_cover (o : OpenLegs r K A) (X : Finset (Fin b)) (f : V → Finset V) :
    univ.biUnion (o.body X f) = univ.biUnion o.W ∪ (r.demand X K).biUnion f := by
  unfold body
  rw [biUnion_union,← biUnion_biUnion,o.labels_cover]

variable {i j : Slot K}

theorem cross_tip (o : OpenLegs r K A) (q : Release r M col X K A T U)
    (i j : Slot K) (hj : (o.π j).val ∉ X) : r.R i.val ≠ r.L (o.π j).val := by
  by_cases he : i.val = (o.π j).val
  · rw [he]
    exact (q.distinct _ (mem_sdiff.mp (o.π j).property).2 hj).symm
  exact (r.tips_ne he).2.2.1

theorem labels_disjoint (o : OpenLegs r K A) (q : Release r M col X K A T U)
    (hne : i ≠ j) : Disjoint (o.labels X i) (o.labels X j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rw [o.mem_labels] at hv hw
  rcases hv with rfl | ⟨hi,rfl⟩ <;> rcases hw with e | ⟨hj,e⟩
  · exact hne (Subtype.ext (r.right_inj e))
  · exact o.cross_tip q i j hj e
  · exact o.cross_tip q j i hi e.symm
  exact hne (o.π.injective (Subtype.ext (r.left_inj e)))

theorem away (o : OpenLegs r K A) (q : Release r M col X K A T U) :
    Disjoint (univ.biUnion o.W) T := by
  rw [o.cover,disjoint_union_left,disjoint_biUnion_left]
  exact ⟨fun i _ => (r.outside i).mono_right q.rest,q.disjoint⟩

theorem off (o : OpenLegs r K A) (q : Release r M col X K A T U) (i : Slot K) :
    Disjoint (o.W i) T :=
  (disjoint_biUnion_left ..).mp (o.away q) _ (mem_univ i)

theorem body_disjoint (o : OpenLegs r K A) (q : Release r M col X K A T U)
    (h : Strands G M col T (r.demand X K) U f) (hne : i ≠ j) :
    Disjoint (o.body X f i) (o.body X f j) := by
  have sub (k : Slot K) : o.labels X k ⊆ U := (o.labels_sub X k).trans h.demanded
  have sin (k : Slot K) : (o.labels X k).biUnion f ⊆ T :=
    biUnion_subset.mpr fun _ hv => h.within (sub k hv)
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨o.disjoint hne,(o.off q i).mono_right (sin j)⟩,
      disjoint_union_right.mpr ⟨((o.off q j).mono_right (sin i)).symm,
        h.apart (sub i) (sub j) (o.labels_disjoint q hne)⟩⟩

private theorem first_arm (o : OpenLegs r K A) (q : Release r M col X K A T U)
    (h : Strands G M col T (r.demand X K) U f) (i : Slot K) :
    ∃ x ∈ M, col x = col (r.R i.val) ∧
      Six.Route G (o.W i ∪ f (r.R i.val)) x (o.b' i) := by
  have hr : r.R i.val ∈ U :=
    h.demanded (o.labels_sub X i ((o.mem_labels i _).mpr (.inl rfl)))
  obtain ⟨x,hx,he,hp⟩ := h.parts _ hr
  have hd := (o.off q i).mono_right (h.within hr)
  exact ⟨x,hx,he,by rw [union_comm]; exact hp.back.join (o.route i) hd.symm (o.leave i)⟩

variable [DecidableEq C]

theorem anchor (o : OpenLegs r K A) (q : Release r M col X K A T U)
    (h : Strands G M col T (r.demand X K) U f) (hi : (o.π i).val ∈ X) :
    Anchor G M S col (o.body X f i) (o.labels X i) := by
  obtain ⟨x,hx,e,hp⟩ := o.first_arm q h i
  rw [body,labels,ite_eq_left hi,singleton_biUnion]
  exact ⟨_,o.rightS i,_,hx,hp.back,Load.single e⟩

theorem loose (o : OpenLegs r K A) (q : Release r M col X K A T U)
    (h : Strands G M col T (r.demand X K) U f) (hi : (o.π i).val ∉ X) :
    Loose G M col (o.body X f i) (o.labels X i) := by
  obtain ⟨x,hx,e,hp⟩ := o.first_arm q h i
  have hr : r.R i.val ∈ U :=
    h.demanded (o.labels_sub X i ((o.mem_labels i _).mpr (.inl rfl)))
  have hl : r.L (o.π i).val ∈ U :=
    h.demanded (o.labels_sub X i ((o.mem_labels i _).mpr (.inr ⟨hi,rfl⟩)))
  obtain ⟨y,hy,ey,hy'⟩ := h.parts _ hl
  have hne := o.cross_tip q i i hi
  have hd := disjoint_union_left.mpr
    ⟨(o.off q i).mono_right (h.within hl),h.sep _ hr _ hl hne⟩
  have hroute := hp.join hy' hd (o.enter i)
  rw [body,labels,ite_eq_right hi,biUnion_insert,singleton_biUnion,← union_assoc]
  refine ⟨x ::ₘ y ::ₘ 0,?_,Load.pair e ey hne⟩
  simpa only [union_empty] using Threads.cons hroute hx hy (.nil (G := G) (M := M))
    (disjoint_empty_right _)

end Wow199.OpenLegs

end

/- FreeLink -/
section
open Wow190 SimpleGraph Finset
namespace Wow199
namespace Release

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {M S H T U : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
  {r : ManyRuns G p n S H b} {X K : Finset (Fin b)} {A : Fin b → Finset V}
  {col : V → C}

/-- Releasing two incoming edges and balancing the resulting free ends
    would yield a single spanning route between separator vertices. -/
theorem impossible (q : Release r M col X K A T U) (hc : CompleteAcross G M col)
    (hs : K3.independenceNumber G M ≤ 2) (hf : FairEnds col (r.demand X K) U) : False := by
  obtain ⟨x,y,hxy,hX⟩ := card_eq_two.mp q.two
  have hx : x ∈ X := hX.symm ▸ mem_insert_self _ _
  have hy : y ∈ X := hX.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hsub : X ⊆ univ \ K :=
    fun _ hz => mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp q.open_slots.symm hz⟩
  obtain ⟨o⟩ := r.open_legs (K := K) (A := A) ⟨x,hsub hx⟩ q.closed q.inside q.sep
  let i := o.π.symm ⟨x,hsub hx⟩
  let j := o.π.symm ⟨y,hsub hy⟩
  have hi : (o.π i).val = x := by simp [i]
  have hj : (o.π j).val = y := by simp [j]
  have hij : i ≠ j := by
    intro e
    rw [e,hj] at hi
    exact hxy hi.symm
  have other (k : OpenLegs.Slot K) (hki : k ≠ i) (hkj : k ≠ j) : (o.π k).val ∉ X := by
    rw [hX,mem_insert,mem_singleton]
    rintro (e | e)
    · exact hki (o.π.injective (Subtype.ext (e.trans hi.symm)))
    exact hkj (o.π.injective (Subtype.ext (e.trans hj.symm)))
  obtain ⟨f,h⟩ := q.pieces
  let R := (U \ r.demand X K).biUnion f
  have hR : Disjoint (univ.biUnion (o.body X f)) R := by
    rw [o.body_cover,disjoint_union_left]
    have hRT : R ⊆ T :=
      biUnion_subset.mpr fun _ hv => h.within (mem_sdiff.mp hv).1
    exact ⟨(o.away q).mono_right hRT,h.apart h.demanded sdiff_subset sdiff_disjoint.symm⟩
  have he : ∃ E, Threads G M R E ∧ FreeLink.Load col 2 E (U \ univ.biUnion (o.labels X)) := by
    rw [o.labels_cover]
    exact FreeLink.extras h _ Subset.rfl
  have hd : univ.biUnion (o.labels X) ⊆ U := by rw [o.labels_cover]; exact h.demanded
  have hf' : FairEnds col (univ.biUnion (o.labels X)) U := by rw [o.labels_cover]; exact hf
  obtain ⟨a,ha,c,hc',hr⟩ := FreeLink.gather
    (P := o.body X f) (D := o.labels X) (S := S) hc hs
    (fun {_ _} hne => o.body_disjoint q h hne) (fun {_ _} hne => o.labels_disjoint q hne)
    hij (o.anchor q h (by rw [hi]; exact hx)) (o.anchor q h (by rw [hj]; exact hy))
    (fun k hki hkj => o.loose q h (other k hki hkj)) hR he hd hf'
  have hcover : univ.biUnion (o.body X f) ∪ R = univ.biUnion r.Z ∪ K.biUnion A ∪ T := by
    unfold R
    rw [o.body_cover,o.cover,union_assoc (univ.biUnion r.Z ∪ K.biUnion A),
      ← union_biUnion,union_sdiff_of_subset h.demanded,h.cover]
  rw [hcover] at hr
  apply r.gate.no_route ha hc' hr
  · intro v hv
    obtain ⟨l,hl⟩ := (r.cover v).mp hv
    rcases hl with hQ | hZ
    · have hm := q.cover (r.mem_used.mpr ⟨hv,r.inside l hQ⟩)
      rw [union_assoc]
      exact mem_union_right _ hm
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨l,mem_univ _,hZ⟩))
  intro v hv
  rcases mem_union.mp hv with h' | ht
  · rcases mem_union.mp h' with hz | hK
    · obtain ⟨l,_,hl⟩ := mem_biUnion.mp hz
      exact .inl ((r.cover v).mpr ⟨l,.inr hl⟩)
    obtain ⟨l,hl,hm⟩ := mem_biUnion.mp hK
    exact .inr (q.inside l hl hm)
  exact .inr (q.rest ht)

end Release
end Wow199

end
