module
public import LeapsInBounds.Proofs.C1584.Capacity
public import LeapsInBounds.Proofs.C1584.Bill0
public import LeapsInBounds.Proofs.C1584.Bill1
public import LeapsInBounds.Proofs.C1584.Bill2
public import LeapsInBounds.Proofs.C1584.Bill3

/-! Two sevenfold marks in a 15-row link meet exactly three times.
The four-row and five-row intersections fail the incidence test. -/
@[expose] public section
namespace C1584.Packed
open Finset LeapsInBounds.Proofs.CoveringDesignSeven
set_option maxHeartbeats 2000000

theorem bills (k : Key) : over k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by exact (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) k
  rcases this with rfl|rfl|rfl|rfl
  · exact bill0
  · exact bill1
  · exact bill2
  · exact bill3

theorem absent {r : I → Block} {i j u : Label}
    (eq : code r i &&& code r j &&& code r u = 0) {b : Block} (hb : b ∈ univ.image r)
    (bi : i ∈ b) (bj : j ∈ b) (bu : u ∈ b) : False := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  have bad := congrArg (fun n : ℕ => n.testBit a.val) eq
  simp only [Nat.testBit_and, Nat.zero_testBit,(codeBit r i a).mpr bi,
    (codeBit r j a).mpr bj,(codeBit r u a).mpr bu] at bad
  contradiction

theorem anyPair {x y : Label} {X : Design} (l : C1584.Link x X) (xy : x ≠ y)
    {i j : Label} (hi : i ∈ field x y) (hj : j ∈ field x y) :
    ∃ b ∈ through X {y}, i ∈ b ∧ j ∈ b := by
  by_cases ij : i = j
  · subst j
    obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < 3 by decide) (markedMin l xy hi))
    obtain ⟨mem,sub⟩ := mem_filter.mp hb
    exact ⟨b,mem,singleton_subset_iff.mp sub,singleton_subset_iff.mp sub⟩
  exact markedPair l xy hi hj ij

def rest (X : Design) (y z : Label) := X \ (through X {y} ∪ through X {z})

theorem residual {x y z : Label} {X : Design} {k l : Key} {r s : I → Block}
    {w v : List ℕ} (L : C1584.Link x X) (xy : x ≠ y)
    (h : Heavy x y z X k r w) (g : Heavy x z y X l s v) {t : List Joint}
    (eq : (area x y z).val.map (fun i => (code r i,code s i)) = ↑t) :
    Finish (area x y z) (rest X y z) (fun i => (code r i,code s i)) t := by
  refine ⟨eq,?_,?_⟩
  · intro b hb
    obtain ⟨a,c⟩ := mem_sdiff.mp hb
    obtain ⟨sz,bx⟩ := L.rows b a
    have ny : y ∉ b := fun m => c (mem_union_left _ (mem_filter.mpr ⟨a,singleton_subset_iff.mpr m⟩))
    have nz : z ∉ b := fun m => c (mem_union_right _ (mem_filter.mpr ⟨a,singleton_subset_iff.mpr m⟩))
    have sub : b ∩ area x y z = b.erase x := by
      ext i
      simp only [mem_inter,area,field,mem_erase,mem_sdiff,mem_univ,mem_insert,mem_singleton]
      grind
    rw [sub,card_erase_of_mem bx,sz]
  · intro i hi j hj u hu miss
    simp only [hole,Bool.and_eq_true,beq_iff_eq] at miss
    have never (b : Block) (hb : b ∈ through X {y}) (bi : i ∈ b) (bj : j ∈ b) (bu : u ∈ b) :
        False := absent (r := r) (i := i) (j := j) (u := u) miss.1 (h.im.symm ▸ hb) bi bj bu
    have ai : i ∈ field x y := (mem_erase.mp hi).2
    have aj : j ∈ field x y := (mem_erase.mp hj).2
    have au : u ∈ field x y := (mem_erase.mp hu).2
    have ij : i ≠ j := by
      rintro rfl
      obtain ⟨b,hb,bi,bu⟩ := anyPair L xy ai au
      exact never b hb bi bi bu
    have iu : i ≠ u := by
      rintro rfl
      obtain ⟨b,hb,bi,bj⟩ := anyPair L xy ai aj
      exact never b hb bi bj bi
    have ju : j ≠ u := by
      rintro rfl
      obtain ⟨b,hb,bi,bj⟩ := anyPair L xy ai aj
      exact never b hb bi bj bj
    have diff {a : Label} (ha : a ∈ field x y) : a ≠ x := fun e =>
      (mem_sdiff.mp ha).2 (mem_insert.mpr (.inl e))
    have sz : ({i,j,u,x} : Block).card = 4 := by
      rw [card_insert_of_notMem (by simp [ij,iu,diff ai]),
        card_insert_of_notMem (by simp [ju,diff aj]),card_pair (diff au)]
    obtain ⟨b,hb,sub⟩ := L.cover _ sz (by simp)
    have bi : i ∈ b := sub (by simp)
    have bj : j ∈ b := sub (by simp)
    have bu : u ∈ b := sub (by simp)
    refine ⟨ij,iu,ju,b,mem_sdiff.mpr ⟨hb,?_⟩,bi,bj,bu⟩
    intro mem
    rcases mem_union.mp mem with m|m
    · exact never b m bi bj bu
    · exact absent (r := s) miss.2 (g.im.symm ▸ m) bi bj bu

theorem tight : LinkTight := by
  intro x X L y z yx zx yz dy dz
  have hz : z ∈ field x y := by simp [field,zx,yz.symm]
  have hy : y ∈ field x z := by simp [field,yx,yz]
  have lo : 3 ≤ mult X y z := by
    have a := markedMin L yx.symm hz
    rw [degree,shared] at a
    exact a
  by_contra ne
  have big : 4 ≤ mult X y z := by omega
  obtain ⟨k,r,w,h⟩ := heavyOf L yx.symm hz dy big
  rw [mult_comm] at big
  obtain ⟨l,s,v,g⟩ := heavyOf L zx.symm hy dz big
  obtain ⟨t,ht,eq⟩ := allCombos h g
  have upper := capacity (residual L yx.symm h g eq)
  have lower := bills k t ht
  have rows : mult X y z = (front k).length := by
    have nd : ∀ a : Key, (front a).Nodup := by decide +kernel
    have a := colSize h.inj h.im z
    rw [h.common,List.toFinset_card_of_nodup (nd k),degree,shared] at a
    exact a.symm
  have sub : through X {y} ∪ through X {z} ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have size := card_union_add_card_inter (through X {y}) (through X {z})
  rw [common,show (through X {y,z}).card = _ from rows] at size
  rw [rest,card_sdiff_of_subset sub,L.count] at upper
  unfold degree at dy dz
  omega

end C1584.Packed
