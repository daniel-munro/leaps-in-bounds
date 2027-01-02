import LeapsInBounds.Proofs.ZSixWords
import LeapsInBounds.Proofs.ZSixWalk

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000

variable {M : Board 36} {i j k p a b c : I} {S T : Finset I}

theorem other_high (h : Full M) (hi : i ∈ high M) (v : j ∈ adj M i) :
    ∃ k ∈ high M, k ≠ i ∧ j ∈ adj M k := by
  have a := low_part (reverse h) (high_column h hi v)
  obtain ⟨k,w,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset I).card < (part (flipBoard M) j (high M)).card by
      rw [card_singleton];exact lt_of_lt_of_eq (by decide : 1 < 2) a.symm)
  obtain ⟨t,m⟩ := mem_inter.mp w
  exact ⟨k,m,by simpa using ne,mem_adj.mpr ((mem_adj (M:=flipBoard M)).mp t)⟩

namespace Words
variable (L : Words M)

theorem cross (h : Full M) (hi : i ∈ high M) (hk : k ∈ high M) (ne : k ≠ i)
    (a : j ∈ adj M i) (b : j ∈ adj M k)
    (u : p ∈ adj M k) (v : p ≠ j) (z : c ∈ adj M i) :
    ok (L.word p) (L.word c) := by
  refine L.weak h (high_column h hk u) (high_column h hi z) ?_
  intro e
  subst c
  exact v (only_common h ne (mem_adj.mp u) (mem_adj.mp z) (mem_adj.mp b) (mem_adj.mp a))

theorem allowed (h : Full M) (hi : i ∈ high M) {Q : List ℕ}
    (e : Q.toFinset = L.star i) : live Q := by
  intro x mx z mz none
  obtain ⟨j,mj,rfl⟩ := mem_image.mp (e ▸ List.mem_toFinset.mpr mx : x ∈ L.star i)
  obtain ⟨k,hk,ne,b⟩ := other_high h hi mj
  obtain ⟨p,u,v⟩ := L.covered h hk mz
  have pn : p ≠ j := by
    rintro rfl
    have o := (List.mem_filter.mp v).2
    simp [none] at o
  refine ⟨L.word p,v,L.apart h hk b u (Ne.symm pn),?_⟩
  intro y my
  obtain ⟨c,t,rfl⟩ := mem_image.mp (e ▸ List.mem_toFinset.mpr my : y ∈ L.star i)
  exact L.cross h hi hk ne mj b u pn t

theorem listed (h : Full M) (hi : i ∈ high M) :
    ∃ Q ∈ run heads [] 0, Q.toFinset = L.star i ∧ live Q := by
  have f (z : ℕ) (mz : z ∈ heads) : ∃ b ∈ bucket z, b ∈ L.star i := by
    obtain ⟨j,mj,t⟩ := L.covered h hi (inside_labels mz)
    exact ⟨L.word j,t,mem_image_of_mem _ mj⟩
  obtain ⟨Q,r,v⟩ := follow (L.star_clean h hi) heads heads_ok f [] 0 (by simp)
    (by simp) (by rw [L.star_size h hi];decide) (by simp)
  exact ⟨Q,r,v,L.allowed h hi v⟩
end Words

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
