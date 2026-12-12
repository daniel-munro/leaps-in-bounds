module

public import LeapsInBounds.Proofs.U13.Classes
import Mathlib.Geometry.Euclidean.Basic
import all LeapsInBounds.Proofs.U11.Rhombus
import Mathlib.Tactic.Abel

namespace LeapsInBounds.Proofs.U13
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

private theorem count_groups {s l r : Finset Plane} {x : Plane}
    (hl : l ⊆ near x s) (hr : r ⊆ near x s) (h : Disjoint l r) :
    l.card + r.card ≤ (near x s).card := by
  rw [← card_union_of_disjoint h]
  exact card_le_card (union_subset hl hr)

private theorem size_two (x y : Plane) (h : x ≠ y) : ({x,y} : Finset Plane).card = 2 := by
  simp [h]

private theorem size_three (x y z : Plane) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x,y,z} : Finset Plane).card = 3 := by simp [hxy,hxz,hyz]

public theorem column_cap {s : Finset Plane} {o w : Plane} {a b : Finset Plane}
    (h : Good s o) (g : Grid s o a b) (hw : w ∈ outside s o) (hw' : w ∉ doubles s o)
    (v : Plane) (hv : v ∈ b) : (near w (near v (doubles s o))).card ≤ 1 := by
  let d := doubles s o
  let cell (i j : Plane) := i + j - o
  have ar {i : Plane} (hi : i ∈ a) : i ∈ near o s := g.part ▸ mem_union_left b hi
  have br {i : Plane} (hi : i ∈ b) : i ∈ near o s := g.part ▸ mem_union_right a hi
  have ds {x : Plane} (hx : x ∈ d) : x ∈ s := (mem_outside.mp (mem_doubles.mp hx).1).1.2
  have dnr {x : Plane} (hx : x ∈ d) : x ∉ near o s :=
    fun h' => (mem_outside.mp (mem_doubles.mp hx).1).2 (mem_near.mp h').2
  have formula {x i j : Plane} (hx : x ∈ d) (hi : i ∈ a) (hj : j ∈ b)
      (xi : dist x i = 1) (xj : dist x j = 1) : x = cell i j := by
    have ij : i ≠ j := fun e => disjoint_left.mp g.apart (e ▸ hi) hj
    have xo := (mem_outside.mp (mem_doubles.mp hx).1).1.1
    have eq := LeapsInBounds.Proofs.U11.rhombus_sum ij xo
      ((dist_comm _ _).trans xi) ((dist_comm _ _).trans (mem_near.mp (ar hi)).2)
      ((dist_comm _ _).trans xj) ((dist_comm _ _).trans (mem_near.mp (br hj)).2)
    dsimp [cell]; rw [← eq]; abel
  have cell_spec {i j : Plane} (hi : i ∈ a) (hj : j ∈ b) :
      cell i j ∈ d ∧ dist (cell i j) i = 1 ∧ dist (cell i j) j = 1 := by
    obtain ⟨x,hx,xi,xj⟩ := g.full i hi j hj
    rw [← formula hx hi hj xi xj]; exact ⟨hx,xi,xj⟩
  have vertical (i k j : Plane) : dist (cell i j) (cell k j) = dist i k := by
    simp only [dist_eq_norm]; congr 1; dsimp [cell]; abel
  have horizontal (i j k : Plane) : dist (cell i j) (cell i k) = dist j k := by
    simp only [dist_eq_norm]; congr 1; dsimp [cell]; abel
  have vinj (j : Plane) : Function.Injective (fun i => cell i j) := by
    intro i k e
    change cell i j = cell k j at e
    exact dist_eq_zero.mp (by rw [← vertical i k j,e,dist_self])
  have a3 := g.rows
  have b2 := g.columns
  have ea := g.edgesA
  have eb := g.edgesB
  obtain ⟨m,hm,mid⟩ : ∃ m ∈ a, 2 ≤ (near m a).card := by
    by_contra! e
    have upper : (∑ z ∈ a, (near z a).card) ≤ a.card := by
      simpa using sum_le_sum (s := a) (fun z hz => show (near z a).card ≤ 1 by
        have := e z hz; omega)
    rw [degree_sum] at upper; omega
  have all_tips : near m a = a.erase m := by
    apply eq_of_subset_of_card_le
    · intro z hz
      exact mem_erase.mpr ⟨fun e => not_self_near m a (e ▸ hz),(mem_near.mp hz).1⟩
    · rw [card_erase_of_mem hm,a3]; exact mid
  obtain ⟨p,q,hp,hq,pq⟩ := one_lt_card_iff.mp mid
  have pa := (mem_near.mp hp).1
  have qa := (mem_near.mp hq).1
  have mp := (mem_near.mp hp).2
  have mq := (mem_near.mp hq).2
  obtain ⟨k,ek⟩ := card_eq_one.mp (show (b.erase v).card = 1 by rw [card_erase_of_mem hv,b2])
  have hk' : k ∈ b.erase v := by rw [ek]; exact mem_singleton_self _
  obtain ⟨kv,hk⟩ := mem_erase.mp hk'
  have vk : dist v k = 1 := by
    have e := erase_count b hv
    rw [ek] at e
    have z := degree_sum ({k} : Finset Plane)
    have nk : near k {k} = ∅ := by
      ext x
      constructor
      · intro hx
        have ex : x = k := mem_singleton.mp (mem_near.mp hx).1
        exact False.elim (not_self_near k {k} (ex ▸ hx))
      · simp
    rw [sum_singleton,nk,card_empty] at z
    have pos : 0 < (near v b).card := by omega
    obtain ⟨j,hj⟩ := card_pos.mp pos
    have jmem := (mem_near.mp hj).1
    have jv : j ≠ v := fun eq => not_self_near v b (eq ▸ hj)
    have je : j ∈ b.erase v := mem_erase.mpr ⟨jv,jmem⟩
    rw [ek,mem_singleton] at je
    exact je ▸ (mem_near.mp hj).2
  let M := cell m v
  let P := cell p v
  let Q := cell q v
  let K := cell m k
  have cm := cell_spec hm hv
  have cp := cell_spec pa hv
  have cq := cell_spec qa hv
  have ck := cell_spec hm hk
  have adj {x y : Plane} (e : dist x y = 1) : dist y x = 1 := (dist_comm _ _).trans e
  have neq {x y : Plane} (e : dist x y = 1) : x ≠ y := by rintro rfl; simp at e
  have mP : dist M P = 1 := (vertical m p v).trans mp
  have mQ : dist M Q = 1 := (vertical m q v).trans mq
  have mK : dist M K = 1 := (horizontal m v k).trans vk
  have pQ : P ≠ Q := fun e => pq (vinj v e)
  have tipsK (i : Plane) (hi : i ∈ a) : cell i v ≠ K := by
    intro e
    have jv : v ∈ near K b := mem_near.mpr ⟨hv,e ▸ (cell_spec hi hv).2.2⟩
    have jk : k ∈ near K b := mem_near.mpr ⟨hk,ck.2.2⟩
    obtain ⟨z,hz⟩ := card_eq_one.mp (g.mixed K ck.1).2
    rw [hz,mem_singleton] at jv jk
    exact kv (jk.trans jv.symm)
  have os := h.center
  have on : o ∉ near o s := not_self_near o s
  have od : o ∉ d := fun hx => (mem_outside.mp (mem_doubles.mp hx).1).1.1 rfl
  have ws := (mem_outside.mp hw).1.2
  have wn : w ∉ near o s := fun hz => (mem_outside.mp hw).2 (mem_near.mp hz).2
  have mv : m ≠ v := fun e => disjoint_left.mp g.apart (e ▸ hm) hv
  have ringS {x : Plane} (hx : x ∈ near o s) := (mem_near.mp hx).1
  have mhigh : 5 ≤ (near m s).card := by
    have left : ({o,p,q} : Finset Plane) ⊆ near m s := by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_near.mpr ⟨os,adj (mem_near.mp (ar hm)).2⟩
      · exact mem_near.mpr ⟨ringS (ar pa),mp⟩
      · exact mem_near.mpr ⟨ringS (ar qa),mq⟩
    have right : ({M,K} : Finset Plane) ⊆ near m s := by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_near.mpr ⟨ds cm.1,adj cm.2.1⟩
      · exact mem_near.mpr ⟨ds ck.1,adj ck.2.1⟩
    have sep : Disjoint ({o,p,q} : Finset Plane) {M,K} := by
      apply disjoint_left.mpr
      intro z hx hy
      simp only [mem_insert,mem_singleton] at hx hy
      have dz : z ∈ d := by rcases hy with rfl | rfl <;> first | exact cm.1 | exact ck.1
      rcases hx with rfl | rfl | rfl
      · exact od dz
      · exact dnr dz (ar pa)
      · exact dnr dz (ar qa)
    have count := count_groups left right sep
    rw [size_two M K (neq mK),size_three o p q (fun e => on (e.symm ▸ ar pa))
      (fun e => on (e.symm ▸ ar qa)) pq] at count
    exact count
  have vhigh : 5 ≤ (near v s).card := by
    have left : ({o,k} : Finset Plane) ⊆ near v s := by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_near.mpr ⟨os,adj (mem_near.mp (br hv)).2⟩
      · exact mem_near.mpr ⟨ringS (br hk),vk⟩
    have right : ({M,P,Q} : Finset Plane) ⊆ near v s := by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_near.mpr ⟨ds cm.1,adj cm.2.2⟩
      · exact mem_near.mpr ⟨ds cp.1,adj cp.2.2⟩
      · exact mem_near.mpr ⟨ds cq.1,adj cq.2.2⟩
    have sep : Disjoint ({o,k} : Finset Plane) {M,P,Q} := by
      apply disjoint_left.mpr
      intro z hx hy
      simp only [mem_insert,mem_singleton] at hx hy
      have dz : z ∈ d := by rcases hy with rfl | rfl | rfl <;> first | exact cm.1 | exact cp.1 | exact cq.1
      rcases hx with rfl | rfl
      · exact od dz
      · exact dnr dz (br hk)
    have count := count_groups left right sep
    rw [size_two o k (fun e => on (e.symm ▸ br hk)),size_three M P Q (neq mP) (neq mQ) pQ] at count
    exact count
  have wm : dist w M ≠ 1 := by
    intro hit
    have left : ({m,v,w} : Finset Plane) ⊆ near M s := by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_near.mpr ⟨ringS (ar hm),cm.2.1⟩
      · exact mem_near.mpr ⟨ringS (br hv),cm.2.2⟩
      · exact mem_near.mpr ⟨ws,adj hit⟩
    have right : ({P,Q,K} : Finset Plane) ⊆ near M s := by
      intro z hz; simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_near.mpr ⟨ds cp.1,mP⟩
      · exact mem_near.mpr ⟨ds cq.1,mQ⟩
      · exact mem_near.mpr ⟨ds ck.1,mK⟩
    have sep : Disjoint ({m,v,w} : Finset Plane) {P,Q,K} := by
      apply disjoint_left.mpr
      intro z hx hy
      simp only [mem_insert,mem_singleton] at hx hy
      have dz : z ∈ d := by rcases hy with rfl | rfl | rfl <;> first | exact cp.1 | exact cq.1 | exact ck.1
      rcases hx with rfl | rfl | rfl
      · exact dnr dz (ar hm)
      · exact dnr dz (br hv)
      · exact hw' dz
    have count := count_groups left right sep
    rw [size_three m v w mv (fun e => wn (e ▸ ar hm)) (fun e => wn (e ▸ br hv)),
      size_three P Q K pQ (tipsK p pa) (tipsK q qa)] at count
    obtain ⟨_,z,hz,low⟩ := h.special M (mem_doubles.mp cm.1).1 count
    obtain ⟨zr,zu⟩ := mem_near.mp hz
    rw [← g.part] at zr
    rcases mem_union.mp zr with za | zb
    · obtain ⟨i,hi⟩ := card_eq_one.mp (g.mixed M cm.1).1
      have z' : z ∈ near M a := mem_near.mpr ⟨za,zu⟩
      have m' : m ∈ near M a := mem_near.mpr ⟨hm,cm.2.1⟩
      rw [hi,mem_singleton] at z' m'
      have zm := z'.trans m'.symm; rw [zm] at low; omega
    · obtain ⟨j,hj⟩ := card_eq_one.mp (g.mixed M cm.1).2
      have z' : z ∈ near M b := mem_near.mpr ⟨zb,zu⟩
      have v' : v ∈ near M b := mem_near.mpr ⟨hv,cm.2.2⟩
      rw [hj,mem_singleton] at z' v'
      have zv := z'.trans v'.symm; rw [zv] at low; omega
  have other {x : Plane} (hx : x ∈ near w (near v d)) : dist x M = 1 := by
    obtain ⟨hx,wx⟩ := mem_near.mp hx
    obtain ⟨xd,vx⟩ := mem_near.mp hx
    obtain ⟨i,hi⟩ := card_eq_one.mp (g.mixed x xd).1
    have hi' : i ∈ near x a := by rw [hi]; exact mem_singleton_self _
    obtain ⟨ia,xi⟩ := mem_near.mp hi'
    have eq := formula xd ia hv xi (adj vx)
    have im : i ≠ m := by
      intro im'
      have xm : x = M := by simpa only [im',M] using eq
      exact wm (xm ▸ wx)
    have tip : i ∈ near m a := by rw [all_tips]; exact mem_erase.mpr ⟨im,ia⟩
    rw [eq]; exact (vertical i m v).trans (adj (mem_near.mp tip).2)
  by_contra! big
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp big
  have mx := other hx
  have my := other hy
  obtain ⟨hx,wx⟩ := mem_near.mp hx
  obtain ⟨hy,wy⟩ := mem_near.mp hy
  have vx := (mem_near.mp hx).2
  have vy := (mem_near.mp hy).2
  have vm : v ≠ M := (neq cm.2.2).symm
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) xy vm
    vx (adj mx) wx vy (adj my) wy with e | e
  · exact wn (e.symm ▸ br hv)
  · exact hw' (e.symm ▸ cm.1)

end LeapsInBounds.Proofs.U13
