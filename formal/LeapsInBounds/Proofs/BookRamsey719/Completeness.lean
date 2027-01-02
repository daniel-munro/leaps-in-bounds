module

public import LeapsInBounds.Proofs.BookRamsey719.Permission

@[expose] public section

/-!
# Completeness of the row search
-/

namespace LeapsInBounds.Proofs.BookRamsey719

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

variable (l : Layout n m B)
include l

theorem rest_pc (p : Partial B n i j g) (hi : i < n) (ij : i < j) :
    prescribed m i - pc (rowBits g i) 17 = (rest B n i j).card := by
  have bn := l.bound
  have t : (range 17).filter (fun k => (rowBits g i).testBit k) =
      (adj B n i).filter (fun k => k < j) := by
    ext k
    simp only [mem_filter,mem_range,mem_adj,row_bit]
    by_cases hk : k < 17
    · rw [p i (by omega) k hk]
      unfold Seen
      grind
    omega
  rw [pc_eq _ (le_refl 17), t,← l.degree i hi]
  have r := card_filter_add_card_filter_not (s:=adj B n i) (fun k => k < j)
  unfold rest
  omega

theorem fill_row (r : ℕ) (p : Partial B n i j g) (ij : i < j) (z : j+r = n) :
    ∃ g' ∈ fill n m i r j (rest B n i j).card g, Partial B n (i+1) (i+2) g' := by
  induction r generalizing j g
  all_goals
    have ht := @rest_size n i j B
    by_cases q : (rest B n i j).card = 0
    · have a (k) (u : k ∈ adj B n i) : k < j := by
        by_contra h
        have w : k ∈ rest B n i j := mem_filter.mpr ⟨u,h⟩
        rw [card_eq_zero.mp q] at w; simp at w
      exact ⟨g,by simp [fill,q], next l p a⟩
  · omega
  · rename_i r ih
    have jn : j < n := by omega
    rw [fill,ite_eq_right q,ite_eq_right (by omega)]
    by_cases e : B i j = 1
    · obtain ⟨u,v,b⟩ := ih (join l p ij jn e) (by omega) (by omega)
      rw [ite_eq_left (allowed_of l p ij jn e),rest_join jn e,Nat.add_sub_cancel]
      exact ⟨u,List.mem_append_left _ v,b⟩
    obtain ⟨u,v,b⟩ := ih (skip l p e) (by omega) (by omega)
    rw [rest_skip e]
    exact ⟨u,List.mem_append_right _ v,b⟩

theorem finish_rows (r : ℕ) (z : i+r = n) (p : Partial B n i (i+1) g) :
    ∃ g' ∈ finishRows n m r i g, Partial B n n (n+1) g' := by
  induction r generalizing i g with
  | zero =>
    rw [Nat.add_zero] at z
    subst i
    exact ⟨g,by simp [finishRows],p⟩
  | succ r ih =>
    obtain ⟨x,u,v⟩ := fill_row l r p (by omega) (by omega)
    obtain ⟨y,t,w⟩ := ih (by omega) v
    rw [finishRows,rest_pc l p (by omega) (by omega)]
    exact ⟨y,List.mem_flatMap.mpr ⟨x,u,t⟩,w⟩

def array (g : ℕ) : Array2 := fun i j => if (rowBits g i).testBit j then 1 else 0

theorem complete_search :
    ∃ g ∈ candidates n m, ∀ i < n, ∀ j < n, array g i j = B i j := by
  obtain ⟨g,h,p⟩ := finish_rows l n (zero_add n) (first B n l.diag)
  refine ⟨g,h,fun i hi j hj => ?_⟩
  have hn := l.bound
  have t : (rowBits g i).testBit j = true ↔ B i j = 1 := by
    rw [row_bit,p i (by omega) j (by omega)]
    simp [Seen,hi,hj,show j < 17 by omega]
  unfold array
  rcases l.bit i j with e|e <;> simp [t,e]
end LeapsInBounds.Proofs.BookRamsey719
