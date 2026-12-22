module
public import LeapsInBounds.Proofs.C1794.Twins

/-! Projection at a fivefold pair. Only the nine positions through
at least one anchor survive. Each row is restricted to the other
fourteen points. No row ordering or isomorphism assumption is needed. -/
@[expose] public section
namespace C1794.Five
open Finset
abbrev Set14 := Finset Ordinary
abbrev Common := Fin 5 → Set14
abbrev PrivateRows := Fin 2 → Set14

def support {n : ℕ} (C : Fin n → Set14) (i : Ordinary) := univ.filter fun r => i ∈ C r
def miss (C : Common) (i : Ordinary) := univ.filter fun j => Disjoint (support C i) (support C j)

structure Side (C : Common) (X : PrivateRows) : Prop where
  size : ∀ r, (X r).card = 7
  overlap : ∀ r s, r ≠ s → (X r ∩ X s).card ≤ 4
  mix : ∀ r s, (X r ∩ C s).card ≤ 4
  minimum : ∀ i, 3 ≤ (support C i).card + (support X i).card
  edge : ∀ i j, j ∈ miss C i → ∃ r, i ∈ X r ∧ j ∈ X r

structure Pattern (C : Common) (X Y : PrivateRows) : Prop where
  size : ∀ r, (C r).card = 6
  overlap : ∀ r s, r ≠ s → (C r ∩ C s).card ≤ 3
  seen : ∀ i, (support C i).Nonempty
  left : Side C X
  right : Side C Y
  across : ∀ r s, (X r ∩ Y s).card ≤ 5

def project {n : ℕ} (S : Matrix) (e : Ordinary ↪ Point) (a : Fin n ↪ Row) (r : Fin n) : Set14 :=
  univ.filter fun i => a r ∈ S (e i)

theorem proj_map {S : Matrix} {e : Ordinary ↪ Point} {x y : Point}
    (he : univ.map e = univ \ {x,y}) {n : ℕ} (a : Fin n ↪ Row) (r : Fin n) :
    (project S e a r).map e = row S (a r) \ {x,y} := by
  change (univ.filter ((fun i => a r ∈ S i) ∘ e)).map e = _
  rw [← filter_map,he]
  ext; simp [row,and_comm]

theorem proj_count {S : Matrix} (e : Ordinary ↪ Point) {n : ℕ}
    (a : Fin n ↪ Row) (i : Ordinary) :
    (support (project S e a) i).card = (S (e i) ∩ univ.map a).card := by
  simp only [support,project,mem_filter,mem_univ,true_and]
  rw [← card_map (f:=a)]
  change ((univ.filter ((fun r : Row => r ∈ S (e i)) ∘ a)).map a).card = _
  rw [← filter_map]
  congr 1
  ext; simp [and_comm]

theorem common_sub {S : Matrix} {x y : Point} {a : Fin 5 ↪ Row}
    (ha : univ.map a = S x ∩ S y) (r : Fin 5) : ({x,y} : Finset Point) ⊆ row S (a r) := by
  have m := (mem_map' a).mpr (mem_univ r)
  rw [ha] at m
  simpa only [insert_subset_iff,singleton_subset_iff,row_iff,mem_inter] using m

theorem own {S : Matrix} {x y : Point} {b : Fin 2 ↪ Row}
    (hb : univ.map b = S x \ S y) (r : Fin 2) : x ∈ row S (b r) ∧ y ∉ row S (b r) := by
  have m := (mem_map' b).mpr (mem_univ r)
  rw [hb] at m
  simpa only [row_iff,mem_sdiff] using m

theorem projected_inter {S : Matrix} {e : Ordinary ↪ Point} {x y : Point}
    (he : univ.map e = univ \ {x,y}) {m n : ℕ} (a : Fin m ↪ Row) (b : Fin n ↪ Row)
    (r : Fin m) (s : Fin n) :
    (project S e a r ∩ project S e b s).card = ((row S (a r) ∩ row S (b s)) \ {x,y}).card := by
  rw [← card_map (f:=e),map_inter,proj_map he,proj_map he]
  congr 1
  ext; simp only [mem_inter,mem_sdiff]; tauto

theorem get_side {S : Matrix} (h : Link S) {x y : Point} (xy : x ≠ y)
    {e : Ordinary ↪ Point} (he : univ.map e = univ \ {x,y})
    {a : Fin 5 ↪ Row} (ha : univ.map a = S x ∩ S y)
    {b : Fin 2 ↪ Row} (hb : univ.map b = S x \ S y) :
    Side (project S e a) (project S e b) := by
  have small (r : Fin 2) (s : Row) (ne : b r ≠ s) (xs : x ∈ row S s) :
      ((row S (b r) ∩ row S s) \ {x,y}).card ≤ 4 := by
    have m : x ∈ ({x,y} : Finset Point) ∩ (row S (b r) ∩ row S s) :=
      mem_inter.mpr ⟨by simp,mem_inter.mpr ⟨(own hb r).1,xs⟩⟩
    have p := card_pos.mpr ⟨x,m⟩
    have q := h.row_bound ne
    rw [card_sdiff]
    omega
  constructor
  · intro r
    have eq : row S (b r) \ {x,y} = (row S (b r)).erase x := by
      ext i
      have off : i ∈ row S (b r) → i ≠ y := by rintro hi rfl; exact (own hb r).2 hi
      simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
      tauto
    rw [← card_map (f:=e),proj_map he,eq,card_erase_of_mem (own hb r).1,h.balance]
  · intro r s ne
    rw [projected_inter he]
    exact small r _ (b.injective.ne ne) (own hb s).1
  · intro r s
    rw [projected_inter he]
    have t := insert_subset_iff.mp (common_sub ha s)
    apply small r _ _ t.1
    intro eq
    exact (own hb r).2 (eq.symm ▸ singleton_subset_iff.mp t.2)
  · intro i
    rw [proj_count,proj_count,ha,hb,← inter_sdiff_assoc,← inter_assoc,add_comm,
      card_sdiff_add_card_inter]
    exact h.pair _ _ (away he i).1.symm
  · intro i j missed
    have off := disjoint_left.mp (mem_filter.mp missed).2
    have ij : i ≠ j := by
      rintro rfl
      obtain ⟨z,zx,zy,zi⟩ := h.triple x y (e i) xy (away he i).1 (away he i).2
      have on : z ∈ univ.map a := by rw [ha]; exact mem_inter.mpr ⟨zx,zy⟩
      obtain ⟨k,_,rfl⟩ := mem_map.mp on
      have v : k ∈ support (project S e a) i := by simp [support,project,zi]
      exact off v v
    obtain ⟨z,zx,zi,zj⟩ := h.triple x (e i) (e j) (away he i).1 (away he j).1 (e.injective.ne ij)
    by_cases zy : z ∈ S y
    · have on : z ∈ univ.map a := by rw [ha]; exact mem_inter.mpr ⟨zx,zy⟩
      obtain ⟨k,_,rfl⟩ := mem_map.mp on
      exact (off (a:=k) (by simp [support,project,zi]) (by simp [support,project,zj])).elim
    have on : z ∈ univ.map b := by rw [hb]; exact mem_sdiff.mpr ⟨zx,zy⟩
    obtain ⟨k,_,rfl⟩ := mem_map.mp on
    exact ⟨k,by simp [project,zi,zj]⟩

theorem extract {S : Matrix} (h : Link S) {x y : Point} (five : multL S x y = 5) :
    ∃ C X Y, Pattern C X Y := by
  have xy : x ≠ y := by rintro rfl; simp [multL,h.weight] at five
  obtain ⟨e,he⟩ := indexSet (univ \ {x,y}) (show (univ \ ({x,y} : Finset Point)).card = 14 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair xy])
  obtain ⟨a,ha⟩ := indexSet (S x ∩ S y) five
  have diff (i j : Point) (eq : multL S i j = 5) : (S i \ S j).card = 2 := by
    rw [card_sdiff,h.weight,inter_comm,show (S i ∩ S j).card = 5 from eq]
  obtain ⟨b,hb⟩ := indexSet (S x \ S y) (diff x y five)
  obtain ⟨c,hc⟩ := indexSet (S y \ S x) (diff y x ((mc S y x).trans five))
  have he' : univ.map e = univ \ {y,x} := by rw [he,pair_comm]
  refine ⟨project S e a,project S e b,project S e c,?_,?_,?_,get_side h xy he ha hb,
    get_side h xy.symm he' (ha.trans (inter_comm _ _)) hc,?_⟩
  · intro r
    rw [← card_map (f:=e),proj_map he,card_sdiff_of_subset (common_sub ha r),h.balance,card_pair xy]
  · intro r s ne
    have m := h.row_bound (a.injective.ne ne)
    rw [projected_inter he,card_sdiff_of_subset (subset_inter (common_sub ha r) (common_sub ha s)),
      card_pair xy]
    omega
  · intro i
    obtain ⟨z,zx,zy,zi⟩ := h.triple x y (e i) xy (away he i).1 (away he i).2
    have on : z ∈ univ.map a := by rw [ha]; exact mem_inter.mpr ⟨zx,zy⟩
    obtain ⟨k,_,rfl⟩ := mem_map.mp on
    exact ⟨k,by simp [support,project,zi]⟩
  · intro r s
    have ne : b r ≠ c s := by
      intro eq
      exact (own hc s).2 (eq ▸ (own hb r).1)
    rw [projected_inter he]
    exact (card_le_card sdiff_subset).trans (h.row_bound ne)

end C1794.Five
