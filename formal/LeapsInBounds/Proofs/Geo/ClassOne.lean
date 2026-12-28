import LeapsInBounds.Proofs.Geo.ProduceCoverage
import LeapsInBounds.Proofs.Geo.OneTies

namespace C1584.StarTable.ClassOne
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536

theorem checked (z : Fin 13) (hz : z ∈ reps)
    (p : Nat) (hp : p < width z) (q : Nat) (hq : q < width z)
    (U : Finset (Finset V)) (h : completeFor (data z) p q U) :
    LocalDemand.rejects U (cap z) := by
  simp [reps] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact forcedSound test0 cover0 hp hq h
  · exact forcedSound test2 cover2 hp hq h
  · exact forcedSound test4 cover4 hp hq h
  · exact Or.inl (sound test6 hp hq h)
  · exact forcedSound test10 cover10 hp hq h
  · exact Or.inl (sound test11 hp hq h)
  · exact Or.inl (sound test12 hp hq h)

private theorem width_eq : ∀ z ∈ reps, width z = Produce.widths (Produce.prep z catalog) := by
  decide +kernel

theorem fitsPrivate_of_template {b : Fin 13 → Nat} (h : FromCatalog b)
    (z : Fin 13) (hz : z ∈ reps) :
    ∃ p < width z, ∀ i : Fin 8, Matches (data z) p z b i.val := by
  rw [width_eq z hz]
  exact Produce.covers _ z (ts := catalog) (by decide +kernel) h

end C1584.StarTable.ClassOne
