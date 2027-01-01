import PrescribedPaths.GateGain
import PrescribedPaths.SplitCollar
import PrescribedPaths.OrderSixLinear

/- PairPathDefs -/
section
/- U is the set of compulsory vertices inside H. A replacement may use
   additional vertices in H. A route with equal ends can be a singleton. -/

open Wow190 SimpleGraph Finset

namespace Wow199
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n : ℕ} {S H U : Finset V}

def PairPath (G : SimpleGraph V) (H U : Finset V) (a b c d : V) : Prop :=
  ∃ A B : Finset V, Six.Route G A a b ∧ Six.Route G B c d ∧
    A ⊆ H ∧ B ⊆ H ∧ Disjoint A B ∧ U ⊆ A ∪ B

def NoPair (G : SimpleGraph V) (H U : Finset V) (L R : Fin 3 → V) : Prop :=
  ∀ i j : Fin 3, i ≠ j →
    ¬ (PairPath G H U (L i) (R i) (L j) (R j) ∨
       PairPath G H U (L i) (L j) (R i) (R j))

/-- In a suitable rotation q the six consecutive intervals have the form
    Q₀ Z₀ Q₁ Z₁ Q₂ Z₂. Intervals include both endpoints. -/
def ThreeOrder (p : ℕ → V) (n : ℕ) (L R A B : Fin 3 → V)
    (Q Z : Fin 3 → Finset V) : Prop :=
  ∃ q : ℕ → V, (∀ v, On q n v ↔ On p n v) ∧
    (∀ x y, Arc q n x y ↔ Arc p n x y) ∧
    ∃ a b c : Fin 3 → ℕ, a 0 = 0 ∧ a 1 = c 0 + 1 ∧ a 2 = c 1 + 1 ∧ c 2 = n ∧
      ∀ i, a i ≤ b i ∧ b i < c i ∧ c i ≤ n ∧
        L i = q (a i) ∧ R i = q (b i) ∧ A i = q (b i + 1) ∧ B i = q (c i) ∧
        Q i = block q (a i) (b i) ∧ Z i = block q (b i + 1) (c i)

structure ThreeRuns (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (S H : Finset V) where
  gate : Gate G p n S H
  L : Fin 3 → V
  R : Fin 3 → V
  A : Fin 3 → V
  B : Fin 3 → V
  Q : Fin 3 → Finset V
  Z : Fin 3 → Finset V
  order : ThreeOrder p n L R A B Q Z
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
  leave : ∀ i, G.Adj (R i) (A i)
  enter : ∀ i, G.Adj (B i) (L (i+1))
  cover : ∀ v, On p n v ↔ ∃ i, v ∈ Q i ∨ v ∈ Z i

namespace ThreeRuns

def used (r : ThreeRuns G p n S H) : Finset V := univ.biUnion r.Q

theorem mem_used (r : ThreeRuns G p n S H) {v : V} :
    v ∈ r.used ↔ On p n v ∧ v ∈ H := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact ⟨(r.cover _).mpr ⟨i,.inl hi⟩,r.inside i hi⟩
  rintro ⟨ho,hh⟩
  obtain ⟨i,hi⟩ := (r.cover _).mp ho
  exact mem_biUnion.mpr ⟨i,mem_univ _,hi.resolve_right
    (fun hz => Finset.disjoint_left.mp (r.outside i) hz hh)⟩

theorem used_sub (r : ThreeRuns G p n S H) : r.used ⊆ H :=
  fun _ hv => (r.mem_used.mp hv).2

theorem tips_ne (r : ThreeRuns G p n S H) {i j : Fin 3} (h : i ≠ j) :
    r.L i ≠ r.L j ∧ r.L i ≠ r.R j ∧ r.R i ≠ r.L j ∧ r.R i ≠ r.R j := by
  have ne {x y : V} (hx : x ∈ r.Q i) (hy : y ∈ r.Q j) : x ≠ y :=
    fun e => Finset.disjoint_left.mp (r.disjoint h) hx (e.symm ▸ hy)
  exact ⟨ne (r.run i).first (r.run j).first,ne (r.run i).first (r.run j).last,
    ne (r.run i).last (r.run j).first,ne (r.run i).last (r.run j).last⟩

theorem left_inj (r : ThreeRuns G p n S H) : Function.Injective r.L :=
  fun i j e => by by_contra h; exact (r.tips_ne h).1 e

theorem right_inj (r : ThreeRuns G p n S H) : Function.Injective r.R :=
  fun i j e => by by_contra h; exact (r.tips_ne h).2.2.2 e

end ThreeRuns
end Wow199

end

/- PairPathBlock -/
section
/- After dropping one of three runs, the three outside paths must be
   joined in a chain. Joining the two left tips and the two right tips
   reverses the middle outside path. -/

open Wow190 SimpleGraph Finset
namespace Wow199
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V} {n : ℕ}
  {S H U W : Finset V} {a b c d : V}

namespace PairPath

theorem of_lists {P Q : List V} (hp : K3.PathList G P) (hq : K3.PathList G Q)
    (ep : K3.Ends P a b) (eq : K3.Ends Q c d)
    (hP : P.toFinset ⊆ H) (hQ : Q.toFinset ⊆ H)
    (hd : Disjoint P.toFinset Q.toFinset) (hu : U ⊆ P.toFinset ∪ Q.toFinset) :
    PairPath G H U a b c d :=
  ⟨_,_,⟨P,hp,rfl,ep⟩,⟨Q,hq,rfl,eq⟩,hP,hQ,hd,hu⟩

theorem swap (h : PairPath G H U a b c d) : PairPath G H U c d a b := by
  obtain ⟨P,Q,hp,hq,hP,hQ,hd,hu⟩ := h
  exact ⟨Q,P,hq,hp,hQ,hP,hd.symm,by rwa [union_comm]⟩

theorem back (h : PairPath G H U a b c d) : PairPath G H U b a d c := by
  obtain ⟨P,Q,hp,hq,hP,hQ,hd,hu⟩ := h
  exact ⟨P,Q,hp.back,hq.back,hP,hQ,hd,hu⟩

theorem mono (h : PairPath G H U a b c d) (hs : W ⊆ U) : PairPath G H W a b c d := by
  obtain ⟨P,Q,hp,hq,hP,hQ,hd,hu⟩ := h
  exact ⟨P,Q,hp,hq,hP,hQ,hd,hs.trans hu⟩

end PairPath

theorem Gate.no_route (g : Gate G p n S H) (ha : a ∈ S) (hb : b ∈ S)
    (h : Six.Route G W a b) (cover : ∀ v, On p n v → v ∈ W)
    (allow : ∀ v ∈ W, On p n v ∨ v ∈ H) : False := by
  obtain ⟨l,hl,rfl,hx,hy⟩ := h
  obtain ⟨x,y,r,hr,hpath⟩ := K3.pathList_to_walk hl
  have hx' : x = a := by simpa [← hr,List.head?_eq_some_head] using hx
  have hy' : y = b := by simpa [← hr,List.getLast?_eq_some_getLast] using hy
  have hline : Line G r.getVert r.length :=
    ⟨fun _ _ i j => hpath.getVert_injOn i j,fun _ hi => r.adj_getVert_succ hi⟩
  have hm (v : V) : On r.getVert r.length v ↔ v ∈ l.toFinset := by
    rw [List.mem_toFinset,← hr,Walk.mem_support_iff_exists_getVert]
    simp only [On,and_comm]
  exact g.blocked _ _ hline (fun v h => (hm v).mpr (cover v h))
    (fun v h => allow v ((hm v).mp h)) (by rwa [r.getVert_zero,hx'])
    (by rwa [r.getVert_length,hy'])

namespace ThreeRuns

private theorem cyclic_three (i : Fin 3) :
    i ≠ i+1 ∧ i+1 ≠ i+1+1 ∧ i ≠ i+1+1 ∧ i+1+1+1 = i ∧
    ∀ j : Fin 3, j = i ∨ j = i+1 ∨ j = i+1+1 := by
  revert i
  decide

private theorem no_next (r : ThreeRuns G p n S H) (i : Fin 3) :
    ¬ (PairPath G H r.used (r.L i) (r.R i) (r.L (i+1)) (r.R (i+1)) ∨
       PairPath G H r.used (r.L i) (r.L (i+1)) (r.R i) (r.R (i+1))) := by
  let j := i+1
  let k := j+1
  obtain ⟨hij,hjk,hik,hki,three⟩ := cyclic_three i
  intro h
  have paths : ∃ P Q : Finset V, ∃ a b u v : V,
      Six.Route G P (r.L i) a ∧ Six.Route G (r.Z i) u v ∧ Six.Route G Q b (r.R j) ∧
      G.Adj a u ∧ G.Adj v b ∧ P ⊆ H ∧ Q ⊆ H ∧ Disjoint P Q ∧ r.used ⊆ P ∪ Q := by
    rcases h with ⟨P,Q,hp,hq,hP,hQ,hd,hu⟩ | ⟨P,Q,hp,hq,hP,hQ,hd,hu⟩
    · exact ⟨P,Q,_,_,_,_,hp,r.leg i,hq,r.leave i,r.enter i,hP,hQ,hd,hu⟩
    exact ⟨P,Q,_,_,_,_,hp,(r.leg i).back,hq,(r.enter i).symm,(r.leave i).symm,hP,hQ,hd,hu⟩
  obtain ⟨P,Q,a,b,u,v,hp,mid,hq,ea,eb,hP,hQ,hd,hu⟩ := paths
  have entry : G.Adj (r.B k) (r.L i) := by
    have h := r.enter (i+1+1)
    rwa [hki] at h
  have first := (r.leg k).join hp ((r.outside k).mono_right hP) entry
  have second := first.join mid (disjoint_union_left.mpr
    ⟨r.leg_disjoint hik.symm,((r.outside i).mono_right hP).symm⟩) ea
  have third := second.join hq (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨(r.outside k).mono_right hQ,hd⟩,(r.outside i).mono_right hQ⟩) eb
  have final := third.join (r.leg j) (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨r.leg_disjoint hjk.symm,((r.outside j).mono_right hP).symm⟩,
       r.leg_disjoint hij⟩,((r.outside j).mono_right hQ).symm⟩) (r.leave j)
  apply r.gate.no_route (r.leftS k) (r.rightS j) final
  · intro z hz
    simp only [mem_union]
    obtain ⟨t,ht⟩ := (r.cover z).mp hz
    rcases ht with h | h
    · have := mem_union.mp (hu (r.mem_used.mpr ⟨hz,r.inside t h⟩))
      tauto
    rcases three t with he | he | he
    · subst t
      tauto
    · have h' : z ∈ r.Z j := by rw [he] at h; exact h
      tauto
    have h' : z ∈ r.Z k := by rw [he] at h; exact h
    tauto
  intro z hz
  simp only [mem_union] at hz
  have outside (t : Fin 3) (h : z ∈ r.Z t) : On p n z := (r.cover z).mpr ⟨t,.inr h⟩
  rcases hz with (((hk | hp') | hi) | hq') | hj
  · exact .inl (outside _ hk)
  · exact .inr (hP hp')
  · exact .inl (outside _ hi)
  · exact .inr (hQ hq')
  exact .inl (outside _ hj)

theorem no_pair (r : ThreeRuns G p n S H) : NoPair G H r.used r.L r.R := by
  intro i j hne h
  have horder : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
  rcases horder i j hne with rfl | rfl
  · exact r.no_next i h
  exact r.no_next j (h.imp PairPath.swap PairPath.back)

theorem no_lists (r : ThreeRuns G p n S H) {i j : Fin 3} (hne : i ≠ j)
    {P Q : List V} (hp : K3.PathList G P) (hq : K3.PathList G Q)
    (hP : P.toFinset ⊆ H) (hQ : Q.toFinset ⊆ H)
    (hd : Disjoint P.toFinset Q.toFinset) (hu : r.used ⊆ P.toFinset ∪ Q.toFinset)
    (he : (K3.Ends P (r.L i) (r.R i) ∧ K3.Ends Q (r.L j) (r.R j)) ∨
      (K3.Ends P (r.L i) (r.L j) ∧ K3.Ends Q (r.R i) (r.R j))) : False := by
  apply r.no_pair i j hne
  exact he.imp (fun h => PairPath.of_lists hp hq h.1 h.2 hP hQ hd hu)
    (fun h => PairPath.of_lists hp hq h.1 h.2 hP hQ hd hu)

end ThreeRuns
end Wow199

end

/- PairPath -/
section
/- Cut the circuit before one opener. The other two openers have strictly
   ordered positions. In each interval between successive cuts the vertices
   in H come first and the outside vertices come last. -/
open Wow190 SimpleGraph Finset
namespace Wow199
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V}
  {n i j a b c : ℕ} {S H : Finset V}

namespace Gate

private theorem first_after (g : Gate G p n S H) (hs : p i ∈ S)
    (hij : i ≤ j) (hj : j ≤ n) (hin : p j ∈ H) :
    ∃ t, i < t ∧ t ≤ j ∧ p t ∈ openers p n S H := by
  induction j, hij using Nat.le_induction with
  | base => exact (Finset.disjoint_left.mp g.split hin hs).elim
  | succ k hk ih =>
    have he := g.adj k hj
    rcases g.border _ hin _ ⟨k,by omega,rfl⟩ he.symm with h | h
    · obtain ⟨t,ht,ht',ho⟩ := ih (by omega) h
      exact ⟨t,ht,by omega,ho⟩
    exact ⟨k+1,by omega,le_rfl,mem_openers.mpr
      ⟨hin,p k,h,.inl ⟨k,hj,rfl,rfl⟩⟩⟩

private structure Window (p : ℕ → V) (n : ℕ) (S H : Finset V) (a b c : ℕ) : Prop where
  ab : a ≤ b
  bc : b < c
  bound : c ≤ n
  start : p a ∈ openers p n S H
  inside : ∀ t, a ≤ t → t ≤ b → p t ∈ H
  outside : ∀ t, b < t → t ≤ c → p t ∉ H
  leftS : p (b+1) ∈ S
  rightS : p c ∈ S

private theorem window (g : Gate G p n S H) (ha : p a ∈ openers p n S H)
    (hac : a ≤ c) (hc : c ≤ n) (hs : p c ∈ S)
    (hn : ∀ t, a < t → t ≤ c → p t ∉ openers p n S H) :
    ∃ b, Window p n S H a b c := by
  obtain ⟨b,hab,hbc,inside,he⟩ := g.tail_before (opener_sub ha) hac hc hs
  refine ⟨b,hab,hbc,hc,ha,inside,?_,he,hs⟩
  intro t ht ht' h
  obtain ⟨v,hv,hv',ho⟩ := g.first_after he ht (ht'.trans hc) h
  exact hn _ (by omega) (hv'.trans ht') ho

private theorem positions (g : Gate G p n S H) (h0 : p 0 ∈ openers p n S H)
    (h3 : (openers p n S H).card = 3) :
    ∃ i j, i < j ∧ j < n ∧ p i ∈ S ∧ p j ∈ S ∧
      p (i+1) ∈ openers p n S H ∧ p (j+1) ∈ openers p n S H ∧
      ∀ t, t ≤ n → p t ∈ openers p n S H → t = 0 ∨ t = i+1 ∨ t = j+1 := by
  classical
  let F := (openers p n S H).erase (p 0)
  have hf : F.card = 2 := by rw [show F = (openers p n S H).erase (p 0) from rfl,
    card_erase_of_mem h0,h3]
  obtain ⟨x,y,hne,he⟩ := card_eq_two.mp hf
  have hx : x ∈ F := by rw [he]; simp
  have hy : y ∈ F := by rw [he]; simp
  obtain ⟨hx0,hxo⟩ := mem_erase.mp hx
  obtain ⟨hy0,hyo⟩ := mem_erase.mp hy
  obtain ⟨i,hi,hsi,rfl⟩ := g.opener_position hxo hx0
  obtain ⟨j,hj,hsj,rfl⟩ := g.opener_position hyo hy0
  have main (t : ℕ) (ht : t ≤ n) (ho : p t ∈ openers p n S H) :
      t = 0 ∨ t = i+1 ∨ t = j+1 := by
    by_cases h : p t = p 0
    · exact .inl (g.inj ht (Nat.zero_le _) h)
    have hF : p t ∈ F := mem_erase.mpr ⟨h,ho⟩
    rw [he,mem_insert,mem_singleton] at hF
    exact .inr (hF.imp (g.inj ht hi) (g.inj ht hj))
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨i,j,h,hj,hsi,hsj,hxo,hyo,main⟩
  · exact (hne rfl).elim
  exact ⟨j,i,h,hi,hsj,hsi,hyo,hxo,fun t ht ho => (main t ht ho).imp_right Or.symm⟩

private def triple (x y z : ℕ) (t : Fin 3) := if t = 0 then x else if t = 1 then y else z

private theorem windows (g : Gate G p n S H) (h0 : p 0 ∈ openers p n S H)
    (hn : p n ∈ S) (h3 : (openers p n S H).card = 3) :
    ∃ a b c : Fin 3 → ℕ, a 0 = 0 ∧ a 1 = c 0 + 1 ∧ a 2 = c 1 + 1 ∧ c 2 = n ∧
      ∀ i, Window p n S H (a i) (b i) (c i) := by
  obtain ⟨i,j,hij,hj,hsi,hsj,hoi,hoj,main⟩ := g.positions h0 h3
  obtain ⟨b0,hb0⟩ := g.window h0 (Nat.zero_le i) (by omega) hsi
    (fun t ht ht' ho => by have := main t (by omega) ho; omega)
  obtain ⟨b1,hb1⟩ := g.window hoi hij hj.le hsj
    (fun t ht ht' ho => by have := main t (by omega) ho; omega)
  obtain ⟨b2,hb2⟩ := g.window hoj hj le_rfl hn
    (fun t ht ht' ho => by have := main t ht' ho; omega)
  refine ⟨triple 0 (i+1) (j+1),triple b0 b1 b2,triple i j n,rfl,rfl,rfl,rfl,?_⟩
  intro t
  rcases (show ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 by decide) t with rfl | rfl | rfl
  · exact hb0
  · exact hb1
  exact hb2

end Gate

variable [DecidableEq V]

/-- A nonempty interval of an indexed simple line, with prescribed ends. -/
theorem block_route (hp : Line G p n) (hab : a ≤ b) (hbn : b ≤ n) :
    Six.Route G (block p a b) (p a) (p b) := by
  let f := fun t => p (a+t)
  have hf : Line G f (b-a) := by
    constructor
    · intro i j hi hj he
      exact Nat.add_left_cancel (hp.inj (i := a+i) (j := a+j) (by omega) (by omega) he)
    intro i hi
    exact hp.adj (a+i) (by omega)
  have he : (lineList f (b-a)).toFinset = block p a b := by
    ext x
    rw [List.mem_toFinset,mem_lineList,block,mem_image]
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨a+i,mem_Icc.mpr ⟨by omega,by omega⟩,e⟩
    rintro ⟨t,ht,rfl⟩
    obtain ⟨hat,htb⟩ := mem_Icc.mp ht
    exact ⟨t-a,by omega,congrArg p (Nat.add_sub_of_le hat)⟩
  have hend := lineList_ends f (b-a)
  refine ⟨_,lineList_path hf,he,hend.1,?_⟩
  rw [hend.2]
  exact congrArg some (congrArg p (Nat.add_sub_of_le hab))

namespace Gate

private theorem from_windows (g : Gate G p n S H) (gq : Gate G q n S H)
    (ho : ∀ v, On q n v ↔ On p n v) (harc : ∀ x y, Arc q n x y ↔ Arc p n x y)
    (hl : openers q n S H = openers p n S H)
    (hr : openers (rev q n) n S H = openers (rev p n) n S H)
    (a b c : Fin 3 → ℕ) (h0 : a 0 = 0) (h1 : a 1 = c 0 + 1)
    (h2 : a 2 = c 1 + 1) (hn : c 2 = n)
    (W : ∀ i, Window q n S H (a i) (b i) (c i)) :
    Nonempty (ThreeRuns G p n S H) := by
  let Q := fun i => block q (a i) (b i)
  let Z := fun i => block q (b i + 1) (c i)
  have end_le (i : Fin 3) : b i < n := (W i).bc.trans_le (W i).bound
  have bounds (i : Fin 3) : a i < c i := (W i).ab.trans_lt (W i).bc
  have order {i j : Fin 3} (hne : i ≠ j) : c i < a j ∨ c j < a i := by
    have h := bounds 1
    have three : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;> omega
  have sep {i j : Fin 3} (hne : i ≠ j) :
      Disjoint (block q (a i) (c i)) (block q (a j) (c j)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,he⟩ := mem_image.mp hy
    obtain ⟨hti,htc⟩ := mem_Icc.mp ht
    obtain ⟨huj,huc⟩ := mem_Icc.mp hu
    have eq := gq.inj (huc.trans (W j).bound) (htc.trans (W i).bound) he
    have := order hne
    omega
  have qs (i : Fin 3) : Q i ⊆ block q (a i) (c i) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨h,h'⟩ := mem_Icc.mp ht
    exact block_mem h (h'.trans (W i).bc.le)
  have zs (i : Fin 3) : Z i ⊆ block q (a i) (c i) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨h,h'⟩ := mem_Icc.mp ht
    exact block_mem ((W i).ab.trans (Nat.le_of_succ_le h)) h'
  refine ⟨⟨g,fun i => q (a i),fun i => q (b i),fun i => q (b i + 1),fun i => q (c i),Q,Z,
    ⟨q,ho,harc,a,b,c,h0,h1,h2,hn,fun i => ⟨(W i).ab,(W i).bc,(W i).bound,
      rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
    fun i => block_route gq.toLine (W i).ab (end_le i).le,
    fun i => block_route gq.toLine (W i).bc (W i).bound,?_,?_,
    fun {i j} h => (sep h).mono (qs i) (qs j),
    fun {i j} h => (sep h).mono (zs i) (zs j),?_,?_,
    fun i => (W i).leftS,fun i => (W i).rightS,fun i => gq.adj _ (end_le i),?_,?_⟩⟩
  · intro i x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact (W i).inside t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
  · intro i
    apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact (W i).outside t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
  · intro i
    rw [← hl]
    exact (W i).start
  · intro i
    rw [← hr]
    exact mem_closers.mpr ⟨(W i).inside _ (W i).ab le_rfl,_,(W i).leftS,
      .inl ⟨_,end_le i,rfl,rfl⟩⟩
  · intro i
    have h := bounds 1
    have h' := bounds 2
    rcases (show ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 by decide) i with rfl | rfl | rfl
    · change G.Adj (q (c 0)) (q (a 1))
      rw [h1]
      exact gq.adj _ (by omega)
    · change G.Adj (q (c 1)) (q (a 2))
      rw [h2]
      exact gq.adj _ (by omega)
    change G.Adj (q (c 2)) (q (a 0))
    rw [hn,h0]
    exact gq.close
  intro v
  rw [← ho]
  constructor
  · rintro ⟨t,ht,rfl⟩
    have cut : ∃ i, a i ≤ t ∧ t ≤ c i := by
      by_cases e : t ≤ c 0
      · exact ⟨0,by omega,e⟩
      by_cases f : t ≤ c 1
      · exact ⟨1,by omega,f⟩
      exact ⟨2,by omega,by omega⟩
    obtain ⟨i,hi,hi'⟩ := cut
    rcases le_or_gt t (b i) with h | h
    · exact ⟨i,.inl (block_mem hi h)⟩
    exact ⟨i,.inr (block_mem h hi')⟩
  rintro ⟨i,hm⟩
  exact block_on (W i).bound (hm.elim (fun h => qs i h) (fun h => zs i h))

theorem three_runs (g : Gate G p n S H) (h3 : (openers p n S H).card = 3) :
    Nonempty (ThreeRuns G p n S H) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (openers p n S H).card by omega)
  obtain ⟨_,s,hs,he⟩ := mem_openers.mp hx
  obtain ⟨q,gq,hq,ho,harc,hl,hr⟩ := g.cut he.on.1
  have hx' : q 0 = x := g.toCircuit.out_eq ((harc _ _).mp (.inr ⟨hq,rfl⟩)) he
  have hstart : q 0 ∈ openers q n S H := by rwa [hx',hl]
  obtain ⟨a,b,c,h0,h1,h2,hn,W⟩ := gq.windows hstart (hq.symm ▸ hs) (by rwa [hl])
  exact g.from_windows gq ho harc hl hr a b c h0 h1 h2 hn W

end Gate

namespace ThreeRuns

theorem starts_eq (r : ThreeRuns G p n S H) (h3 : (openers p n S H).card = 3) :
    univ.image r.L = openers p n S H := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact r.starts i
  rw [card_image_of_injective _ r.left_inj,card_univ,Fintype.card_fin,h3]

theorem finishes_eq (r : ThreeRuns G p n S H) (h3 : (openers p n S H).card = 3) :
    univ.image r.R = openers (rev p n) n S H := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact r.finishes i
  rw [card_image_of_injective _ r.right_inj,card_univ,Fintype.card_fin,r.gate.equal_tips,h3]

theorem singleton_iff (r : ThreeRuns G p n S H) (i : Fin 3) :
    r.L i = r.R i ↔ r.Q i = {r.L i} := by
  constructor
  · intro e
    obtain ⟨l,hp,he,hx,hy⟩ := r.run i
    cases l with
    | nil => exact (hp.1 rfl).elim
    | cons x l =>
      have ex : x = r.L i := Option.some.inj hx
      by_cases h : l = []
      · rw [← he,h,ex]
        simp
      rw [List.getLast?_cons_of_ne_nil h,← e,← ex] at hy
      exact ((List.nodup_cons.mp hp.2.1).1 (List.mem_of_mem_getLast? hy)).elim
  intro h
  have ht := (r.run i).last
  rw [h,mem_singleton] at ht
  exact ht.symm

theorem shared_left (r : ThreeRuns G p n S H) {x : V} {i j : Fin 3}
    (hx : x ∈ H) (hne : i ≠ j) (hi : G.Adj x (r.L i)) (hj : G.Adj x (r.L j)) :
    x ∈ r.used :=
  r.mem_used.mpr ⟨r.gate.shared_on hx (r.starts i) (r.starts j) (r.tips_ne hne).1 hi hj,hx⟩

theorem shared_right (r : ThreeRuns G p n S H) {x : V} {i j : Fin 3}
    (hx : x ∈ H) (hne : i ≠ j) (hi : G.Adj x (r.R i)) (hj : G.Adj x (r.R j)) :
    x ∈ r.used :=
  r.mem_used.mpr ⟨rev_on.mp (r.gate.reverse.shared_on hx (r.finishes i) (r.finishes j)
    (r.tips_ne hne).2.2.2 hi hj),hx⟩

end ThreeRuns
end Wow199

end
