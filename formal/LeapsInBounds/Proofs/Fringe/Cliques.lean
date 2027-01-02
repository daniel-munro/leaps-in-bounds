import LeapsInBounds.Proofs.Fringe.Partitions
import LeapsInBounds.Proofs.Fringe.Plane

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset LeapsInBounds.Zarankiewicz
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


/-- Partition of the missed pairs into cliques, as seen by degree-six rows. -/
def Coherent (M : Grid) : Prop :=
  ∀ i, wt M i = 6 → ∀ j ∈ near M i, wt M j = 6 → near M i = near M j

def cliques (M : Grid) := (univ.filter fun i => wt M i = 6).image (near M)

def atRow (M : Grid) (i : Ix) := (cliques M).filter (i ∈ ·)

variable {M : Grid} {i j : Ix}

theorem clique_iff {s : IdxSet} : s ∈ cliques M ↔ ∃ i, wt M i = 6 ∧ near M i = s := by
  simp [cliques]
theorem atRow_iff {s} : s ∈ atRow M i ↔ s ∈ cliques M ∧ i ∈ s := mem_filter

theorem six_clique (q : Coherent M) (w : wt M i = 6) :
    atRow M i = {near M i} := by
  ext s
  rw [atRow_iff,mem_singleton]
  constructor
  · rintro ⟨c,u⟩
    obtain ⟨j,hj,rfl⟩ := clique_iff.mp c
    exact q _ hj _ u w
  · rintro rfl
    exact ⟨clique_iff.mpr ⟨i,w,rfl⟩,self_near _ _⟩

theorem seven_clique (C : complete M) (w : 7 ≤ wt M i) : atRow M i = ∅ := by
  apply eq_empty_of_forall_notMem
  intro s hs
  obtain ⟨c,u⟩ := atRow_iff.mp hs
  obtain ⟨j,hj,rfl⟩ := clique_iff.mp c
  exact (not_lt.mpr w) (near_small C (by omega) u)

theorem total_cliques (d : ∀ i, ((atRow M i).card : ℤ) + wt M i = 7)
    (a : (ones M : ℤ) = 243) :
    ∑ c ∈ cliques M, c.card = 23 := by
  have e := sumCards (cliques M) (fun c => c)
  have h := sum_congr (s₁ := univ) rfl (fun i _ => d i)
  rw [sum_add_distrib,weight_sum,a,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    ← Nat.cast_sum] at h
  rw [e]
  change (∑ i, (atRow M i).card) = 23
  exact (show ∀ n : ℕ, (n : ℤ) + 243 = (↑(38 : ℕ) : ℤ) * 7 → n = 23 by
    intro n eq; omega) _ h

theorem one_share (H : Candidate M) (q : Coherent M) (w : wt M i = 6) (ne : i ≠ j) :
    (adj M i ∩ adj M j).card + (atRow M i ∩ atRow M j).card = 1 := by
  rw [six_clique q w]
  by_cases z : (adj M i ∩ adj M j).card = 0
  · have u : near M i ∈ atRow M j := atRow_iff.mpr
      ⟨clique_iff.mpr ⟨i,w,rfl⟩,near_of_miss (miss_iff.mpr ⟨ne.symm,z⟩)⟩
    simp [z,u]
  · have u : near M i ∉ atRow M j := by
      intro p
      have h := (near_iff.mp (atRow_iff.mp p).2).resolve_left ne.symm
      exact z (miss_iff.mp h).2
    have b := hit_le_one H ne
    have c : (adj M i ∩ adj M j).card = 1 := by omega
    simp [c,u]

theorem shares (G : Good M) (q : Coherent M)
    (only : ∀ i j, i ≠ j → wt M i < 6 → wt M j < 6 → False) (i j) (ne : i ≠ j) :
    (adj M i ∩ adj M j).card + (atRow M i ∩ atRow M j).card = 1 := by
  by_cases a : wt M i = 6
  · exact one_share G.valid q a ne
  by_cases b : wt M j = 6
  · rw [inter_comm,inter_comm (atRow M i)]
    exact one_share G.valid q b ne.symm
  have e : 7 ≤ wt M i ∨ 7 ≤ wt M j := by
    by_contra! t
    exact only i j ne (by omega) (by omega)
  have c : (adj M i ∩ adj M j).card ≠ 0 := by
    intro z
    have y : j ∈ misses M i := miss_iff.mpr ⟨ne.symm,z⟩
    have u := missed_small G.full y
    have v := missed_small G.full (miss_comm.mp y)
    omega
  have bnd := hit_le_one G.valid ne
  have u : (adj M i ∩ adj M j).card = 1 := by omega
  rcases e with l|l <;> simp [seven_clique G.full l,u]

theorem impossible_cliques (G : Good M) (q : Coherent M)
    (only : ∀ i j, i ≠ j → wt M i < 6 → wt M j < 6 → False)
    (d : ∀ i, ((atRow M i).card : ℤ) + wt M i = 7)
    (num : (cliques M).card ≤ 5) : False := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(cliques M) ≤ Fintype.card (Fin 5) by simpa using num)
  let f : IdxSet → Fin 5 := fun x => if h : x ∈ cliques M then e ⟨x,h⟩ else 0
  have inj : Set.InjOn f ↑(cliques M) := by
    intro s hs t ht eq
    change s ∈ cliques M at hs
    change t ∈ cliques M at ht
    have u : e ⟨s,hs⟩ = e ⟨t,ht⟩ := by simpa only [f,dite_eq_left hs,dite_eq_left ht] using eq
    exact congrArg Subtype.val (e.injective u)
  let row := fun i => (adj M i).disjSum ((atRow M i).image f)
  have sub (i : Ix) : atRow M i ⊆ cliques M := filter_subset _ _
  apply Extension.impossible_rows (by simp) (by simp) row
  · intro i
    unfold row
    rw [card_disjSum,card_image_of_injOn
      (inj.mono (show (↑(atRow M i) : Set IdxSet) ⊆ ↑(cliques M) from sub i))]
    have a := d i
    rw [← adj_wt] at a
    omega
  · intro i j ne
    have sx : Set.InjOn f (↑(atRow M i) ∪ ↑(atRow M j)) :=
      inj.mono (Set.union_subset (sub i) (sub j))
    have eq : row i ∩ row j = (adj M i ∩ adj M j).disjSum
        ((atRow M i).image f ∩ (atRow M j).image f) := by
      ext t
      cases t <;> simp [row]
    have si : Set.InjOn f ↑(atRow M i ∩ atRow M j) :=
      inj.mono (show atRow M i ∩ atRow M j ⊆ cliques M from
        inter_subset_left.trans (sub _))
    rw [eq,card_disjSum,← image_inter_of_injOn _ _ sx,card_image_of_injOn si]
    exact shares G q only _ _ ne
