import LeapsInBounds.Proofs.ZSixStars
import LeapsInBounds.Proofs.ZSixLimit

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Square36
open Six Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000


theorem upper : UpperBound 36 2 223 := by
  intro M e
  by_contra! large
  have h : Full M := ⟨e,by omega⟩
  obtain ⟨L⟩ := words h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (high M).card by rw [high_count h];decide)
  obtain ⟨j,a⟩ := card_pos.mp (show 0 < (adj M i).card from
    lt_of_lt_of_eq (by decide : 0 < 7) (high_deg.mp hi).symm)
  obtain ⟨k,hk,ne,b⟩ := other_high h hi a
  obtain ⟨Q,u,x,v⟩ := L.listed h hi
  obtain ⟨R,t,y,w⟩ := L.listed h hk
  refine excluded (forced v u) (forced w t) (L.word j) ?_ ?_ ?_
  · apply List.mem_toFinset.mp
    rw [x]
    exact mem_image_of_mem _ a
  · apply List.mem_toFinset.mp
    rw [y]
    exact mem_image_of_mem _ b
  intro d md dj c mc
  have s := List.mem_toFinset.mpr md
  have r := List.mem_toFinset.mpr mc
  rw [x] at r
  rw [y] at s
  obtain ⟨p,mp,rfl⟩ := mem_image.mp s
  obtain ⟨z,mz,rfl⟩ := mem_image.mp r
  exact L.cross h hi hk ne a b mp (fun q => dj (congrArg L.word q)) mz

#print axioms upper
end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Square36
