import PrescribedPaths.FanDomains
import PrescribedPaths.LocalFan

/- Place a fan at a missing requirement. Only the chosen tips are
   used as roots, so the exterior component need not be a clique.
   This module imposes no bound on the independence of the graph. -/
open SimpleGraph Finset Wow190 Wow199.Alpha Wow199.Alpha.Road
namespace Wow199

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {R S M A B : Finset V} {p : ℕ → V} {n i j a b k : ℕ} {u v w : V}

namespace MarkedOrder

theorem plain_before (d : MarkedOrder G p n R S M) (hn : i ≤ n) (hi : p i ∈ S) :
    ∃ a, a < i ∧ p a ∈ S ∪ M := by
  by_contra no
  apply d.window (block_route d.line hn le_rfl) hi (fun _ => block_on le_rfl)
  intro v hv
  obtain ⟨a,ha,rfl⟩ := d.pass _ hv
  exact block_mem (le_of_not_gt (fun h => no ⟨a,h,hv⟩)) ha

theorem plain_after (d : MarkedOrder G p n R S M) (hn : i ≤ n) (hi : p i ∈ S) :
    ∃ a, i < a ∧ a ≤ n ∧ p a ∈ S ∪ M := by
  by_contra no
  apply d.window (block_route d.line (Nat.zero_le _) hn).back hi (fun _ => block_on hn)
  intro v hv
  obtain ⟨a,ha,rfl⟩ := d.pass _ hv
  exact block_mem (Nat.zero_le _) (le_of_not_gt (fun h => no ⟨a,h,ha,hv⟩))

theorem plain_between (d : MarkedOrder G p n R S M) (ij : i < j) (jn : j ≤ n)
    (hi : p i ∈ S) (hj : p j ∈ S) :
    ∃ a, i < a ∧ a < j ∧ p a ∈ S ∪ M := by
  by_contra no
  have hn := ij.le.trans jn
  apply d.split (block_route d.line (Nat.zero_le i) hn).back hi (fun _ => block_on hn)
    ij jn rfl hj
  intro x h
  obtain ⟨t,ht,rfl⟩ := d.pass _ h
  rcases le_or_gt t i with z | z
  · exact mem_union_left _ (block_mem (Nat.zero_le _) z)
  exact mem_union_right _ (block_mem (le_of_not_gt (fun hl => no ⟨t,z,hl,h⟩)) ht)

theorem plain_pair (d : MarkedOrder G p n R S M)
    (ai : a < i) (ib : i < b) (bj : b < j) (jn : j ≤ n+1)
    (si : p i ∈ S) (sj : j ≤ n → p j ∈ S)
    (free : ∀ z, a < z → z < i → p z ∉ S ∪ M)
    (free' : ∀ z, b < z → z < j → p z ∉ S ∪ M) : ¬G.Adj (p a) (p b) := by
  intro e
  have bn : b ≤ n := by omega
  have an : a ≤ n := by omega
  have path := (block_route d.line ib.le bn).join
    (block_route d.line (Nat.zero_le a) an).back (dis d.line ai an bn).symm e.symm
  refine d.two_ends path si jn sj ?_ ?_
  · intro v hv
    rcases mem_union.mp hv with h | h <;> obtain ⟨l,hl,rfl⟩ := mem_image.mp h <;>
      obtain ⟨_,up⟩ := mem_Icc.mp hl <;> exact ⟨l,by omega,rfl⟩
  intro l lj h
  rcases le_or_gt l a with h₀ | h₀
  · exact mem_union_right _ (block_mem (Nat.zero_le _) h₀)
  exact mem_union_left _ (block_mem (le_of_not_gt (fun z => free _ h₀ z h))
    (le_of_not_gt (fun z => free' _ z lj h)))

theorem plain (d : MarkedOrder G p n R S M) (ne : S.Nonempty) :
    ∃ J ⊆ M \ S, Stable G J ∧ S.card+1 ≤ J.card := by
  exact count_slots d.line (fun _ h => d.pass _ (mem_union_left _ h))
    (fun _ => d.plain_before) (fun _ _ => d.plain_between) (fun _ => d.plain_after)
    (Subset.refl _) ne (fun ai ib bj jn si sj => d.plain_pair ai ib bj jn si sj)

end MarkedOrder

variable [Fintype V]

namespace Fan

theorem forbidden (no : ¬Passes G M) (cover : M ⊆ S ∪ A ∪ {u}) (size : 2 ≤ S.card)
    (one : ∀ x ∈ S, ∃ T ⊆ R, u ∈ T ∧ ∃ v, G.Adj x v ∧ Six.Route G T v u)
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ T ⊆ R, u ∈ T ∧ ∃ v z, G.Adj x v ∧ Six.Route G T v z ∧ G.Adj z y) :
    TerminalBlock G R S A := by
  intro L sub dis a ha b hb path
  have z := sub (mem_insert_self ..)
  have len : 3 ≤ L.card := by
    have h := card_le_card sub
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective V)] at h
    have hS := card_le_card (show S ⊆ S ∪ A from subset_union_left)
    omega
  have ne : b ≠ a := by
    obtain ⟨q,hq,rfl,first,last⟩ := path
    rw [List.toFinset_card_of_nodup hq.2.1] at len
    exact (K3.shortfall_ends_ne hq.2.1 (by omega) ⟨first,last⟩).symm
  have link : ∃ T ⊆ R, u ∈ T ∧ ∃ v t, (K3.plus G).Adj b (some v) ∧
      Six.Route G T v t ∧ (K3.plus G).Adj (some t) a := by
    rcases mem_insert.mp hb with rfl | h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_insert.mp ha).resolve_left ne.symm)
      obtain ⟨T,hT,hu,v,e,r⟩ := one x hx
      exact ⟨T,hT,hu,u,v,trivial,r.back,e.symm⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rcases mem_insert.mp ha with rfl | h
    · obtain ⟨T,hT,hu,v,e,r⟩ := one x hx
      exact ⟨T,hT,hu,v,u,e,r,trivial⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact pair x hx y hy (fun e => ne (congrArg some e))
  obtain ⟨T,hT,hu,v,t,e,r,f⟩ := link
  apply no
  refine cycle_passes (path.join (through r) (dis.mono_right (image_subset_image hT)) e)
    (len.trans (card_le_card subset_union_left)) f (mem_union_left _ z) ?_
  intro x hx
  rcases mem_union.mp (cover hx) with h | h
  · exact mem_union_left _ (sub (mem_insert_of_mem (mem_image_of_mem some h)))
  rw [mem_singleton.mp h]
  exact mem_union_right _ (mem_image_of_mem some hu)

omit [Fintype V] in
theorem avoid_head (no : ¬Passes G M) (hu : u ∈ R) (conn : (G.induce (R : Set V)).Connected)
    (order : MarkedOrder G p n R S A) (cover : M ⊆ S ∪ A ∪ {u}) :
    ¬ Hits G (p 0) R := by
  intro touch
  have outside : p 0 ∉ R := fun h => order.avoid _ h ⟨0,Nat.zero_le _,rfl⟩
  obtain ⟨T,zero,sub,y,z,path,hz,e⟩ := towards G conn (singleton_subset_iff.mpr hu)
    (singleton_nonempty _) touch outside
  rw [mem_singleton.mp hz] at e
  have nu : u ∉ T := by
    intro h
    rcases mem_insert.mp (sub h) with e' | g
    · exact outside (e' ▸ hu)
    exact (mem_sdiff.mp g).2 (mem_singleton_self _)
  have q := (path.after nu e).back
  have ne : u ≠ p 0 := fun h => outside (h ▸ hu)
  obtain ⟨x,a,r⟩ := drop_first q.back ne.symm
  have inc : (insert u T).erase (p 0) ⊆ R := by
    intro v hv
    obtain ⟨neq,mem⟩ := mem_erase.mp hv
    rcases mem_insert.mp mem with rfl | h
    · exact hu
    exact (mem_sdiff.mp ((mem_insert.mp (sub h)).resolve_left neq)).1
  have dis : Disjoint (block p 0 n) ((insert u T).erase (p 0)) :=
    Finset.disjoint_left.mpr fun _ h g => order.avoid _ (inc g) (block_on le_rfl h)
  obtain ⟨l,hl,hset,_,_⟩ := (block_route order.line (Nat.zero_le n) le_rfl).back.join r dis a
  obtain ⟨v,m,hv,mem⟩ := line_of_list hl
  apply no
  refine ⟨v,m,hv,?_⟩
  intro t ht
  apply (mem t).mpr
  apply List.mem_toFinset.mp
  rw [hset]
  rcases mem_union.mp (cover ht) with h | h
  · obtain ⟨i,hi,rfl⟩ := order.pass _ h
    exact mem_union_left _ (block_mem (Nat.zero_le _) hi)
  rw [mem_singleton.mp h]
  exact mem_union_right _ r.last

end Fan
end Wow199

namespace Wow199.Fan
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {u : V} {p : ℕ → V} {n k r t y s : ℕ} {M R S A J : Finset V}

/-- A marked path problem with a reserved exterior connected set R.
    Every neighbour of u on the path is chosen, but S is allowed to
    be a proper subset of the vertices adjacent to R. -/
structure Block (G : SimpleGraph V) (M : Finset V) (u : V)
    (k : ℕ) (R S A : Finset V) : Prop where
  missing : u ∈ M
  centre : u ∈ R
  connected : (G.induce (R : Set V)).Connected
  wide : k ≤ S.card
  tips : S ⊆ fringe G R
  required : A = M.erase u \ S
  miss : ∀ x ∈ A, ¬G.Adj u x
  witness : ∃ p n, MarkedOrder G p n R S A
  protected_head : ∀ p n, MarkedOrder G p n R S A → ¬ Hits G (p 0) R

theorem blocked (hk : 2 ≤ k) (hs : CutBound G k)
    (no : ¬Passes G M) (one : Passes G (M.erase u)) :
    ∃ R S A, Block G M u k R S A := by
  have hu : u ∈ M := by
    by_contra h
    rw [erase_eq_of_notMem h] at one
    exact no one
  obtain ⟨w,p,n,hp,rest⟩ := one.maximal
  have out : ¬On p n u := by
    intro h
    refine no ⟨p,n,hp.toLine,?_⟩
    intro v hv
    by_cases e : v = u
    · exact e.symm ▸ h
    exact rest _ (mem_erase.mpr ⟨e,hv⟩)
  obtain ⟨R,ur,conn,avoid,_,onP⟩ := exterior_fringe_max hp out hs
  have far : p 0 ∉ closedSet G R := by
    intro h
    rcases mem_closedSet.mp h with h | ⟨v,hv,e⟩
    · exact avoid _ h (hp.mem (Nat.zero_le _))
    exact hp.head (avoid _ hv) e
  obtain ⟨S,wide,tips,all,first,pair⟩ := from_centre hs ur far
  let A := M.erase u \ S
  have cover : M ⊆ S ∪ A ∪ {u} := by
    intro x hx
    by_cases e : x = u
    · exact mem_union_right _ (mem_singleton.mpr e)
    apply mem_union_left
    by_cases sx : x ∈ S
    · exact mem_union_left _ sx
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,hx⟩,sx⟩)
  refine ⟨R,S,A,hu,ur,conn,wide,tips,rfl,?_,⟨p,n,hp.toLine,?_,avoid,
    forbidden no cover (hk.trans wide) first pair⟩,fun _ _ order =>
      avoid_head no ur conn order cover⟩
  · intro x hx e
    obtain ⟨m,ns⟩ := mem_sdiff.mp hx
    exact ns (all x (fun h => avoid _ h (rest _ m)) e)
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact onP _ (tips h)
  exact rest _ (mem_sdiff.mp h).1

theorem Block.lift (d : Block G M u k R S A) (sub : J ⊆ A) (st : Stable G J) :
    insert u J ⊆ M ∧ Stable G (insert u J) ∧ (insert u J).card = J.card+1 := by
  have inc : J ⊆ M.erase u := sub.trans (by rw [d.required]; exact sdiff_subset)
  have nu : u ∉ J := fun h => notMem_erase u M (inc h)
  refine ⟨insert_subset d.missing (inc.trans (erase_subset ..)),?_,card_insert_of_notMem nu⟩
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | h <;> rcases mem_insert.mp hy with rfl | g
  · exact e.ne rfl
  · exact d.miss _ (sub g) e
  · exact d.miss _ (sub h) e.symm
  exact st _ h _ g e

theorem Block.baseline (d : Block G M u k R S A) (hk : 0 < k) :
    ∃ I ⊆ M, u ∈ I ∧ Stable G I ∧ S.card+2 ≤ I.card := by
  obtain ⟨p,n,h⟩ := d.witness
  obtain ⟨L,sub,st,lo⟩ := h.plain (card_pos.mp (hk.trans_le d.wide))
  obtain ⟨inc,stable,count⟩ := d.lift (sub.trans sdiff_subset) st
  exact ⟨_,inc,mem_insert_self ..,stable,by omega⟩

theorem Block.single (d : Block G M u k R S A)
    (h : MarkedOrder G p n R S A) (cr : Crossing G p n S) :
    ∃ I ⊆ M, u ∈ I ∧ Stable G I ∧ S.card+3 ≤ I.card := by
  obtain ⟨_,_,_,_,L,sub,st,lo⟩ := h.independent cr
  obtain ⟨inc,stable,count⟩ := d.lift (sub.trans sdiff_subset) st
  exact ⟨_,inc,mem_insert_self ..,stable,by omega⟩

theorem Block.dual (d : Block G M u k R S A) (h : MarkedOrder G p n R S A)
    (rt : r < t) (tn : t ≤ n) (non : p t ∉ S) (sr : p r ∈ S)
    (edge : G.Adj (p 0) (p t)) (ry : r < y) (ys : y < s) (sn : s ≤ n)
    (ynot : p y ∉ insert (p t) S) (ss : p s ∈ insert (p t) S)
    (back : G.Adj (p n) (p y)) :
    ∃ I ⊆ M, u ∈ I ∧ Stable G I ∧ S.card+4 ≤ I.card := by
  obtain ⟨L,sub,st,lo⟩ := h.opposite rt tn non sr edge ry ys sn ynot ss back
  obtain ⟨inc,stable,count⟩ := d.lift sub st
  exact ⟨_,inc,mem_insert_self ..,stable,by omega⟩

theorem Block.no_cross (d : Block G M u k R S A) (hk : 0 < k)
    (small : ∀ I ⊆ M, u ∈ I → Stable G I → I.card ≤ k+2) :
    S.card = k ∧ (∀ J ⊆ A, Stable G J → J.card ≤ k+1) ∧
      ∀ p n, MarkedOrder G p n R S A → ¬Crossing G p n S := by
  have w := d.wide
  obtain ⟨I,sub,hu,st,b⟩ := d.baseline hk
  have := small _ sub hu st
  refine ⟨by omega,?_,?_⟩
  · intro J inc stable
    obtain ⟨h,z,a⟩ := d.lift inc stable
    have := small _ h (mem_insert_self ..) z
    omega
  intro p n h cr
  obtain ⟨T,t,u',s,lo⟩ := d.single h cr
  have := small _ t u' s
  omega

/-- A terminal extension obstruction gives an independent set
    containing the omitted vertex, without using a tree bound. -/
theorem terminal (hk : 2 ≤ k) (hs : CutBound G k)
    (no : ¬Passes G M) (one : Passes G (M.erase u)) :
    ∃ I ⊆ M, u ∈ I ∧ Stable G I ∧ k+2 ≤ I.card := by
  obtain ⟨R,S,A,d⟩ := blocked hk hs no one
  obtain ⟨I,h,hu,st,b⟩ := d.baseline (by omega)
  exact ⟨I,h,hu,st,(Nat.add_le_add_right d.wide 2).trans b⟩

theorem passes (hc : G.Connected) (hk : 2 ≤ k) (hs : CutBound G k)
    (small : ∀ J ⊆ M, Stable G J → J.card ≤ k+1) : Passes G M := by
  classical
  by_contra no
  let F := M.powerset.filter fun D => ¬Passes G D
  have yes : M ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),no⟩
  obtain ⟨D,h,best⟩ := F.exists_min_image Finset.card ⟨_,yes⟩
  obtain ⟨sub,fail⟩ := mem_filter.mp h
  have inside := mem_powerset.mp sub
  have dn : D.Nonempty := by
    obtain ⟨x⟩ := hc.nonempty
    by_contra! h
    exact fail ((Passes.point G x).mono (by rw [h]; exact empty_subset _))
  obtain ⟨v,hv⟩ := dn
  have one : Passes G (D.erase v) := by
    by_contra miss
    have up := best (D.erase v)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset v D).trans inside),miss⟩)
    have := card_erase_add_one hv
    omega
  obtain ⟨J,hJ,_,st,lo⟩ := terminal hk hs fail one
  have := small _ (hJ.trans inside) st
  omega

end Wow199.Fan
