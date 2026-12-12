module

public import LeapsInBounds.Proofs.T14.Weights

namespace LeapsInBounds.Proofs.T14

/-- The order of the labels in each alternative follows the cycle.
The lower estimates on its ordinary edges exceed the total available
from individual vertices and the paired endpoints of skips. -/
public theorem impossible {labels : Fin 14 → Fin 16} {r : ℝ} (g : Layout labels r)
    (inj : Function.Injective labels) : False := by
  rcases occupancy labels inj with h | h | h | h | h | h | h
  · obtain ⟨h1,h10,h4,h13,h5,h11⟩ := h
    linarith only [
      edge g 1 10 1 h1 h10 (by decide),
      edge g 4 10 0 h4 h10 (by decide),
      edge g 4 13 2 h4 h13 (by decide),
      edge g 5 13 1 h5 h13 (by decide),
      edge g 5 11 0 h5 h11 (by decide),
      edge g 1 11 2 h1 h11 (by decide),
      pair g 1 1 2 h1 (by decide),
      pair g 10 1 0 h10 (by decide),
      pair g 4 0 2 h4 (by decide),
      pair g 13 2 1 h13 (by decide),
      pair g 5 1 0 h5 (by decide),
      pair g 11 0 2 h11 (by decide)]
  · obtain ⟨h1,h10,h4,h13,h14,h6,h12,h2⟩ := h
    linarith only [
      edge g 1 10 1 h1 h10 (by decide),
      edge g 4 10 0 h4 h10 (by decide),
      edge g 4 13 2 h4 h13 (by decide),
      edge g 6 14 1 h6 h14 (by decide),
      edge g 6 12 0 h6 h12 (by decide),
      edge g 2 12 2 h2 h12 (by decide),
      pair g 10 1 0 h10 (by decide),
      pair g 4 0 2 h4 (by decide),
      pair g 6 1 0 h6 (by decide),
      pair g 12 0 2 h12 (by decide),
      skip g 13 14 2 1 h13 h14 (by decide),
      skip g 2 1 2 1 h2 h1 (by decide)]
  · obtain ⟨h1,h10,h4,h7,h15,h8,h14,h11⟩ := h
    linarith only [
      edge g 1 10 1 h1 h10 (by decide),
      edge g 4 10 0 h4 h10 (by decide),
      edge g 7 15 2 h7 h15 (by decide),
      edge g 8 15 1 h8 h15 (by decide),
      edge g 8 14 0 h8 h14 (by decide),
      edge g 1 11 2 h1 h11 (by decide),
      pair g 1 1 2 h1 (by decide),
      pair g 10 1 0 h10 (by decide),
      pair g 15 2 1 h15 (by decide),
      pair g 8 1 0 h8 (by decide),
      skip g 4 7 0 2 h4 h7 (by decide),
      skip g 14 11 0 2 h14 h11 (by decide)]
  · obtain ⟨h1,h10,h4,h7,h15,h8,h6,h12,h2⟩ := h
    linarith only [
      edge g 1 10 1 h1 h10 (by decide),
      edge g 4 10 0 h4 h10 (by decide),
      edge g 7 15 2 h7 h15 (by decide),
      edge g 8 15 1 h8 h15 (by decide),
      edge g 6 12 0 h6 h12 (by decide),
      edge g 2 12 2 h2 h12 (by decide),
      pair g 10 1 0 h10 (by decide),
      pair g 15 2 1 h15 (by decide),
      pair g 12 0 2 h12 (by decide),
      skip g 4 7 0 2 h4 h7 (by decide),
      skip g 8 6 1 0 h8 h6 (by decide),
      skip g 2 1 2 1 h2 h1 (by decide)]
  · obtain ⟨h2,h11,h13,h7,h15,h8,h6,h12⟩ := h
    linarith only [
      edge g 2 11 1 h2 h11 (by decide),
      edge g 7 13 0 h7 h13 (by decide),
      edge g 7 15 2 h7 h15 (by decide),
      edge g 8 15 1 h8 h15 (by decide),
      edge g 6 12 0 h6 h12 (by decide),
      edge g 2 12 2 h2 h12 (by decide),
      pair g 2 1 2 h2 (by decide),
      pair g 7 0 2 h7 (by decide),
      pair g 15 2 1 h15 (by decide),
      pair g 12 0 2 h12 (by decide),
      skip g 11 13 1 0 h11 h13 (by decide),
      skip g 8 6 1 0 h8 h6 (by decide)]
  · obtain ⟨h2,h11,h5,h14,h6,h12⟩ := h
    linarith only [
      edge g 2 11 1 h2 h11 (by decide),
      edge g 5 11 0 h5 h11 (by decide),
      edge g 5 14 2 h5 h14 (by decide),
      edge g 6 14 1 h6 h14 (by decide),
      edge g 6 12 0 h6 h12 (by decide),
      edge g 2 12 2 h2 h12 (by decide),
      pair g 2 1 2 h2 (by decide),
      pair g 11 1 0 h11 (by decide),
      pair g 5 0 2 h5 (by decide),
      pair g 14 2 1 h14 (by decide),
      pair g 6 1 0 h6 (by decide),
      pair g 12 0 2 h12 (by decide)]
  · obtain ⟨h5,h13,h7,h15,h8,h14⟩ := h
    linarith only [
      edge g 5 13 1 h5 h13 (by decide),
      edge g 7 13 0 h7 h13 (by decide),
      edge g 7 15 2 h7 h15 (by decide),
      edge g 8 15 1 h8 h15 (by decide),
      edge g 8 14 0 h8 h14 (by decide),
      edge g 5 14 2 h5 h14 (by decide),
      pair g 5 1 2 h5 (by decide),
      pair g 13 1 0 h13 (by decide),
      pair g 7 0 2 h7 (by decide),
      pair g 15 2 1 h15 (by decide),
      pair g 8 1 0 h8 (by decide),
      pair g 14 0 2 h14 (by decide)]

end LeapsInBounds.Proofs.T14
