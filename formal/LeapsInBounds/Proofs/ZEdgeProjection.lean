module

public import LeapsInBounds.Proofs.ZEdgeCaps
public import LeapsInBounds.Proofs.ZEdgePrior

@[expose] public section
namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

variable {n : ℕ}

private theorem sum_subtype {α : Type} {k : ℕ} {s : Finset α} (hs : s.card = k) (f : α → ℤ) :
    (∑ i : Fin k, f ((s.equivFinOfCardEq hs).symm i)) = ∑ i ∈ s, f i := by
  have h := (s.equivFinOfCardEq hs).symm.sum_comp (fun i : s => f i)
  exact h.trans (s.sum_attach f)

def ClearRect (M : Board n) (s t : ℕ) (A B : Finset (Fin n)) : Prop :=
  ∀ X ⊆ A, ∀ Y ⊆ B, X.card = s → Y.card = t →
    (∀ i ∈ X, ∀ j ∈ Y, M i j = true) → False

theorem match_rect {s t a b u : ℕ} (h : RBound a b s t u)
    (M : Board n) (A B : Finset (Fin n)) (ha : A.card = a) (hb : B.card = b)
    (cl : ClearRect M s t A B) : mass M A B ≤ u := by
  let f : Fin a ↪ Fin n := ⟨fun i => ((A.equivFinOfCardEq ha).symm i).1,
    fun _ _ eq => (A.equivFinOfCardEq ha).symm.injective (Subtype.ext eq)⟩
  let g : Fin b ↪ Fin n := ⟨fun i => ((B.equivFinOfCardEq hb).symm i).1,
    fun _ _ eq => (B.equivFinOfCardEq hb).symm.injective (Subtype.ext eq)⟩
  let P : Fin a → Fin b → Bool := fun i j => M (f i) (g j)
  have cf : ¬ ∃ X : Finset (Fin a), ∃ Y : Finset (Fin b),
      X.card = s ∧ Y.card = t ∧ ∀ i ∈ X, ∀ j ∈ Y, P i j = true := by
    rintro ⟨X,Y,px,py,ok⟩
    apply cl (X.map f) _ (Y.map g) _ (by rw [card_map,px]) (by rw [card_map,py])
    · intro i hi j hj
      obtain ⟨a,ha',rfl⟩ := mem_map.mp hi
      obtain ⟨b,hb',rfl⟩ := mem_map.mp hj
      exact ok a ha' b hb'
    · intro i hi
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      exact ((A.equivFinOfCardEq ha).symm a).2
    · intro j hj
      obtain ⟨b,_,rfl⟩ := mem_map.mp hj
      exact ((B.equivFinOfCardEq hb).symm b).2
  have w : (∑ i, ∑ j, if P i j = true then (1:ℤ) else 0) = mass M A B := by
    unfold mass
    rw [← sum_subtype ha]
    apply sum_congr rfl
    intro i _
    exact sum_subtype hb (fun j => if M (f i) j = true then 1 else 0)
  rw [← w,← Fintype.sum_prod_type (fun p : Fin a × Fin b => if P p.1 p.2 = true then (1:ℤ) else 0),
    Finset.sum_boole]
  exact_mod_cast h P cf


theorem projected {M : Board n} {P B : Finset (Fin n)} {t s : ℕ}
    (cl : clear M t univ univ) (kp : s + P.card = t)
    (h : ∀ i ∈ P, ∀ j ∈ B, M i j = true) :
    ClearRect M s t (univ \ P) B := by
  intro X hx Y hy cx cy ok
  have dis : Disjoint X P := disjoint_left.mpr fun x he hf => (mem_sdiff.mp (hx he)).2 hf
  apply cl (X ∪ P) (subset_univ _) Y (subset_univ _) _ cy
  · intro i hi j hj
    rcases mem_union.mp hi with hu|hu
    · exact ok i hu j hj
    · exact h i hu j (hy hj)
  · rw [card_union_of_disjoint dis,cx,kp]

theorem projected_mass {M : Board n} {P B : Finset (Fin n)}
    (h : ∀ i ∈ P, ∀ j ∈ B, M i j = true) :
    mass M (univ \ P) B = (∑ j ∈ B, (deg (flipBoard M) j : ℤ)) - (P.card:ℤ)*B.card := by
  have q : mass M (univ \ P) B + mass M P B = mass M univ B :=
    sum_sdiff (subset_univ P)
  have ha : mass M P B = (P.card:ℤ)*B.card := by
    unfold mass
    calc
      _ = ∑ _i ∈ P, ∑ _j ∈ B, (1:ℤ) := by
        refine sum_congr rfl ?_
        intro i hi
        exact sum_congr rfl fun j hj => ite_eq_left (h i hi j hj)
      _ = _ := by simp
  have hb : mass M univ B = ∑ j ∈ B, (deg (flipBoard M) j : ℤ) := by
    unfold mass
    rw [sum_comm]
    simp only [Finset.sum_boole,deg,adj,flipBoard]
    rfl
  rw [ha,hb] at q
  exact eq_sub_of_add_eq q

abbrev Mid := Board 12
abbrev J := Fin 12
abbrev Part := Finset J

theorem degree12 {M : Mid} (cl : clear M 4 univ univ) (h : 101 ≤ ones M) (i : J) :
    8 ≤ deg M i := by
  have cap : Cap 4 11 12 93 :=
    cap_flip (grow (r:=11) (square_cap eleven) (by decide) (by decide))
  have q := cap M (univ.erase i) univ (by simp) (by simp) (clear_smaller cl (erase_subset _ _) (Subset.refl _))
  rw [row_erase _ _ _ _ (mem_univ _),← count_mass, Finset.sum_boole] at q
  change (ones M:ℤ) - (deg M i:ℤ) ≤ (93:ℤ) at q
  omega

def load (M : Mid) (B : Part) : ℤ := ∑ j ∈ B, ((deg (flipBoard M) j : ℤ)-8)
def point (M : Mid) (i : J) : ℤ := load M (adj M i)

theorem project_row {M : Mid} (cl : clear M 4 univ univ) (i : J) :
    ClearRect M 3 4 (univ \ {i}) (adj M i) :=
  projected cl (by simp) (by simp [mem_adj])

theorem project_weight (M : Mid) (i : J) :
    mass M (univ \ {i}) (adj M i) = point M i + 7 * (deg M i:ℤ) := by
  rw [projected_mass (by simp [mem_adj])]
  unfold point load deg
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_singleton]
  push_cast
  ring

theorem point_coarse {M : Mid} (cl : clear M 4 univ univ) (hi : 101 ≤ ones M) (i : J) :
    point M i ≤ 4 ∧ (10 ≤ deg M i → point M i ≤ 2) := by
  have lo := degree12 cl hi i
  have up : deg M i ≤ 12 := (card_le_univ (adj M i)).trans (by simp)
  have t := match_rect (small_row (deg M i) lo up) M (univ \ {i}) (adj M i)
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_singleton]) rfl (project_row cl i)
  rw [project_weight] at t
  generalize deg M i = d at *
  interval_cases d <;> norm_num [List.getD] at t <;> omega

end LeapsInBounds.Proofs.EdgeNeighborhood
