module
public import LeapsInBounds.Proofs.C1584.Masks

/-! Transport the bit test back to the original point labels. -/
@[expose] public section
namespace C1584.Matrix
open Finset Packed LeapsInBounds.CoveringDesign
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def word (r : I → Block) (s u : J → Block) (i : Label) : Entry :=
  (code r i,privateCode s i,privateCode u i)

theorem commonCode : ∀ k : Fin 6, ((cols k).map encode) = representatives k := by
  decide +kernel

variable {x y : Label} {X Y : Design} {r : I → Block} {s u : J → Block} {a : Fin 6}

structure Encoding (a : Fin 6) (x y : Label) (X Y : Design) (r : I → Block) (s u : J → Block)
    : Prop extends PairCase a x y X Y r where
  leftRows : univ.image s = X \ through X {y}
  rightRows : univ.image u = Y \ through Y {x}

theorem encValid (e : Encoding a x y X Y r s u) :
    valid a ((field x y).toList.map (word r s u)) := by
  refine ⟨?_,privateValid e.left e.diff (e.image.trans e.first.symm)
    e.leftRows _ _ (fun _ => rfl) (fun _ => rfl),?_⟩
  · have eq := congrArg (Multiset.map encode) e.table
    rw [Multiset.map_map,Multiset.map_coe,commonCode] at eq
    rw [← Multiset.coe_eq_coe,← Multiset.map_coe,← Multiset.map_coe,coe_toList,Multiset.map_map]
    exact eq
  · have sw : field x y = field y x := by unfold field; rw [Finset.pair_comm]
    rw [sw]
    exact privateValid e.right e.diff.symm (e.image.trans e.second.symm)
      e.rightRows _ _ (fun _ => rfl) (fun _ => rfl)

theorem noRow {a b c d n : ℕ} (z : a &&& b &&& c &&& d = 0) (wa : a.testBit n = true)
    (wb : b.testBit n = true) (wc : c.testBit n = true) (wd : d.testBit n = true) : False := by
  have bad := congrArg (fun v : ℕ => v.testBit n) z
  simp [Nat.testBit_and,wa,wb,wc,wd] at bad

theorem noPartial (e : Encoding a x y X Y r s u) {i j k l : Label}
    (z : miss4 (word r s u i) (word r s u j) (word r s u k) (word r s u l) = true)
    {b : Block} (hb : b ∈ X ∪ Y) (bi : i ∈ b) (bj : j ∈ b) (bk : k ∈ b) (bl : l ∈ b) :
    False := by
  simp only [miss4,zero4,sharedCol,leftCol,rightCol,word,Bool.and_eq_true,beq_iff_eq] at z
  by_cases com : b ∈ X ∩ Y
  · rw [← e.image] at com
    obtain ⟨t,_,rfl⟩ := mem_image.mp com
    exact noRow z.1.1 ((codeBit r i t).mpr bi) ((codeBit r j t).mpr bj)
      ((codeBit r k t).mpr bk) ((codeBit r l t).mpr bl)
  rcases mem_union.mp hb with bx|by'
  · have mem : b ∈ univ.image s := by rw [e.leftRows,e.first]; exact mem_sdiff.mpr ⟨bx,com⟩
    obtain ⟨t,_,rfl⟩ := mem_image.mp mem
    exact noRow z.1.2 ((privateBit s i t).mpr bi) ((privateBit s j t).mpr bj)
      ((privateBit s k t).mpr bk) ((privateBit s l t).mpr bl)
  · have mem : b ∈ univ.image u := by rw [e.rightRows,e.second]; exact mem_sdiff.mpr ⟨by',com⟩
    obtain ⟨t,_,rfl⟩ := mem_image.mp mem
    exact noRow z.2 ((privateBit u i t).mpr bi) ((privateBit u j t).mpr bj)
      ((privateBit u k t).mpr bk) ((privateBit u l t).mpr bl)

theorem counted (e : Encoding a x y X Y r s u) {i j k l : Label}
    (hi : i ∈ field x y) (hj : j ∈ field x y) (hk : k ∈ field x y) (hl : l ∈ field x y)
    (z : miss4 (word r s u i) (word r s u j) (word r s u k) (word r s u l) = true) :
    k ∈ third (missed (X ∪ Y)) i j := by
  have ij : i ≠ j ∧ i ≠ k ∧ i ≠ l := by
    obtain ⟨b,hb,bj,bk,bl⟩ := covers3 e.left e.diff hj hk hl
    have ni : i ∉ b := fun bi => noPartial e z (mem_union_left _ hb) bi bj bk bl
    exact ⟨fun h => ni (h.symm ▸ bj),fun h => ni (h.symm ▸ bk),fun h => ni (h.symm ▸ bl)⟩
  have jk : j ≠ k ∧ j ≠ l := by
    obtain ⟨b,hb,bi,bk,bl⟩ := covers3 e.left e.diff hi hk hl
    have nj : j ∉ b := fun bj => noPartial e z (mem_union_left _ hb) bi bj bk bl
    exact ⟨fun h => nj (h.symm ▸ bk),fun h => nj (h.symm ▸ bl)⟩
  have kl : k ≠ l := by
    obtain ⟨b,hb,bi,bj,bl⟩ := covers3 e.left e.diff hi hj hl
    exact fun h => noPartial e z (mem_union_left _ hb) bi bj (h.symm ▸ bl) bl
  have sz : ({i,j,k,l} : Block).card = 4 := by
    rw [card_insert_of_notMem (by simp [ij.1,ij.2.1,ij.2.2]),
      card_insert_of_notMem (by simp [jk.1,jk.2]),card_pair kl]
  have mem : ({i,j,k,l} : Block) ∈ missed (X ∪ Y) := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,?_⟩
    rintro ⟨b,hb,sub⟩
    exact noPartial e z hb (sub (by simp)) (sub (by simp)) (sub (by simp)) (sub (by simp))
  rw [third,ite_eq_right ij.1]
  exact mem_filter.mpr ⟨mem_univ _,ij.2.1.symm,jk.1.symm,_,mem,by simp,by simp,by simp⟩

theorem scoreLe (e : Encoding a x y X Y r s u) :
    score ((field x y).toList.map (word r s u)) ≤ ∑ i, demand (missed (X ∪ Y)) i := by
  let V := field x y
  let f := word r s u
  let t := V.toList.map f
  let U := missed (X ∪ Y)
  have pair (i) (hi : i ∈ V) (j) (hj : j ∈ V) :
      pairsNeeded t (f i) (f j) ≤ ((third U i j).card + 5) / 6 := by
    have sub : (V.filter fun k => t.any (miss4 (f i) (f j) (f k))) ⊆ third U i j := by
      intro k hk
      obtain ⟨kv,h⟩ := mem_filter.mp hk
      obtain ⟨w,hw,z⟩ := List.any_eq_true.mp h
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
      exact counted e hi hj kv (mem_toList.mp hl) z
    have le := card_le_card sub
    unfold pairsNeeded
    rw [show t = V.toList.map f from rfl,countList]
    exact Nat.div_le_div_right (Nat.add_le_add_right le _)
  have pt (i) (hi : i ∈ V) : needed t (f i) ≤ demand U i := by
    have a := sum_le_sum (pair i hi)
    have b := sum_le_sum_of_subset_of_nonneg (f := fun j => ((third U i j).card + 5) / 6)
      (subset_univ V) (fun _ _ _ => Nat.zero_le _)
    unfold needed demand
    rw [show t = V.toList.map f from rfl,sumList]
    exact Nat.div_le_div_right (Nat.add_le_add_right (a.trans b) _)
  rw [score,sumList]
  exact (sum_le_sum pt).trans (sum_le_sum_of_subset_of_nonneg (subset_univ V)
    (fun _ _ _ => Nat.zero_le _))

theorem lower_of_matrix (pass : ∀ k, check k) : LowerBound 15 8 4 30 := by
  intro B h
  by_contra! small
  have size : B.card = 29 := by have := lower29 B h; omega
  obtain ⟨k,x,y,X,Y,r,p,le,_⟩ := remaining h size
  obtain ⟨s,hs⟩ := chooseRows p.left (show degree X y = 7 by rw [degree,p.first,p.count])
  obtain ⟨u,hu⟩ := chooseRows p.right (show degree Y x = 7 by rw [degree,p.second,p.count])
  have e : Encoding k x y X Y r s u := ⟨p,hs,hu⟩
  have bad := (pass k _ (encValid e)).trans ((scoreLe e).trans le)
  omega

end C1584.Matrix
