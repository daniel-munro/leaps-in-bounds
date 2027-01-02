module

public import LeapsInBounds.Proofs.BookRamsey614.Permission

@[expose] public section

/-!
# Completeness of the row search
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {n m i j g : ℕ} {B : Array2}

def rest (B : Array2) (n i j : ℕ) := (adj B n i).filter fun x => ¬ x < j

theorem rest_size : (rest B n i j).card ≤ n-j := by
  have t : rest B n i j ⊆ Ico j n := by
    intro x hx
    exact mem_Ico.mpr ⟨le_of_not_gt (mem_filter.mp hx).2,(mem_adj.mp (mem_filter.mp hx).1).1⟩
  simpa using card_le_card t

theorem rest_join (jn : j < n) (e : B i j = 1) :
    (rest B n i j).card = (rest B n i (j+1)).card + 1 := by
  have t : rest B n i j = insert j (rest B n i (j+1)) := by
    ext k
    simp only [rest,mem_filter,mem_adj,mem_insert]
    by_cases h : k = j
    · simp [h,jn,e]
    grind
  rw [t,card_insert_of_notMem (by simp [rest])]

theorem rest_skip (e : B i j ≠ 1) : rest B n i j = rest B n i (j+1) := by
  ext k
  simp only [rest,mem_filter,mem_adj]
  grind

variable (l : Layout m B)
include l

theorem rest_pc (p : Partial B 18 i j g) (hi : i < 18) (ij : i < j) :
    presc m i - pc (rowBits g i) = (rest B 18 i j).card := by
  have t : (range 18).filter (fun k => (rowBits g i).testBit k) =
      (adj B 18 i).filter (fun k => k < j) := by
    ext k
    simp only [mem_filter,mem_range,mem_adj,row_bit]
    by_cases hk : k < 18
    · rw [p i (by omega) k hk]
      unfold Seen
      grind
    omega
  rw [pc_eq, t,← l.degree i hi]
  have r := card_filter_add_card_filter_not (s:=adj B 18 i) (fun k => k < j)
  unfold rest
  omega

theorem fill_row (r : ℕ) (p : Partial B 18 i j g) (ij : i < j) (z : j+r = 18) :
    ∃ g' ∈ fill m i r j (rest B 18 i j).card g, Partial B 18 (i+1) (i+2) g' := by
  induction r generalizing j g
  all_goals
    have ht := @rest_size 18 i j B
    by_cases q : (rest B 18 i j).card = 0
    · have a (k) (u : k ∈ adj B 18 i) : k < j := by
        by_contra h
        have w : k ∈ rest B 18 i j := mem_filter.mpr ⟨u,h⟩
        rw [card_eq_zero.mp q] at w; simp at w
      exact ⟨g,by simp [fill,q], next l p a⟩
  · omega
  · rename_i r ih
    have jn : j < 18 := by omega
    rw [fill,ite_eq_right q,ite_eq_right (by omega)]
    by_cases e : B i j = 1
    · obtain ⟨u,v,b⟩ := ih (join l p ij jn le_rfl e) (by omega) (by omega)
      rw [ite_eq_left (allowed_of l p ij jn e),rest_join jn e,Nat.add_sub_cancel]
      exact ⟨u,List.mem_append_left _ v,b⟩
    obtain ⟨u,v,b⟩ := ih (skip l p e) (by omega) (by omega)
    rw [rest_skip e]
    exact ⟨u,List.mem_append_right _ v,b⟩

theorem head_pair (p : Partial B 18 (i+1) (i+2) g) : advance m i g = true := by
  by_cases e : i = 1
  case neg => simp [advance,e]
  subst i
  have t : pc (rowBits g 0 &&& rowBits g 1) = (both B 0 1).card := by
    rw [pc_eq]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter,mem_range,mem_both,Nat.testBit_and,Bool.and_eq_true,row_bit]
    by_cases a : j < 18
    · rw [p 0 (by decide) j a,p 1 (by decide) j a]
      simp [Seen,a]
    simp [a]
  simp only [advance,t,bne_self_eq_false,Bool.false_or,beq_iff_eq]
  split_ifs with h q
  · exact decide_eq_true (l.small h)
  · exact decide_eq_true (l.large q)
  rfl

theorem finish_rows (r : ℕ) (z : i+r = 18) (p : Partial B 18 i (i+1) g) :
    ∃ g' ∈ finish m r i g, Partial B 18 18 19 g' := by
  induction r generalizing i g with
  | zero =>
    rw [Nat.add_zero] at z
    subst i
    exact ⟨g,by simp [finish],p⟩
  | succ r ih =>
    obtain ⟨x,u,v⟩ := fill_row l r p (by omega) (by omega)
    obtain ⟨y,t,w⟩ := ih (by omega) v
    rw [finish,nextRows,show 18-(i+1) = r by omega,rest_pc l p (by omega) (by omega)]
    exact ⟨y,List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨u,head_pair l v⟩,t⟩,w⟩

theorem complete_search : ∃ g, g ∈ candidates m := by
  obtain ⟨g,h,_⟩ := finish_rows l 18 (zero_add 18) (first B 18 l.diag)
  exact ⟨g,h⟩
end LeapsInBounds.Proofs.BookRamsey614
