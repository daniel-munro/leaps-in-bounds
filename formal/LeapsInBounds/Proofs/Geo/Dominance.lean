import LeapsInBounds.Proofs.Geo.CatalogTest

namespace C1584.StarTable
open ClassThree
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

def testCatalog (z : Fin 13) := CatalogTest.test (data z) (width z) catalog z
theorem fitsPrivate_of_pass {b : Fin 13 → Nat} (h : FromCatalog b)
    (pass : ∀ z, testCatalog z = true) : FitsPrivate b :=
  fun z => CatalogTest.captured (ts:=catalog) (z:=z) h (pass z)

-- Separate reductions keep peak kernel memory bounded by a single center.
local macro "dominatesAt " n:ident i:num : command =>
  `(private theorem $n : testCatalog $i = true := by decide +kernel)
dominatesAt pass0 0
dominatesAt pass1 1
dominatesAt pass2 2
dominatesAt pass3 3
dominatesAt pass4 4
dominatesAt pass5 5
dominatesAt pass6 6
dominatesAt pass7 7
dominatesAt pass8 8
dominatesAt pass9 9
dominatesAt pass10 10
dominatesAt pass11 11
dominatesAt pass12 12

theorem fitsPrivate_of_template {b : Fin 13 → Nat} (h : FromCatalog b) : FitsPrivate b := by
  apply fitsPrivate_of_pass h
  intro z
  have cases13 : ∀ x : Fin 13, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by decide
  rcases cases13 z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12

end C1584.StarTable
