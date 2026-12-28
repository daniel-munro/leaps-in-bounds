import LeapsInBounds.Proofs.Geo.Produce
import LeapsInBounds.Proofs.Geo.Sound
namespace C1584.StarTable.ClassThree
open LocalDemand Finset
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

/-- Two ordinary templates and two exception families. Dominance is
    checked separately against all original templates and exceptions. -/
def seeds := addSwaps 4 (addSwaps 2 (addSwaps 0 [
  row8 0xe4b6496e332aa674a568ecc2d5,
  row8 0xe8b6296d3332a6b4a368dcc355,
  row8 0xe4b64d6c333aa6ad33a4ecc3d5,
  row8 0xe12e65ad553396ad27a4ecc6d5]))

def data (z : P) := Produce.encode [7,7,25,25,42,42,52,76,77,82,97,114,116] z seeds
def width (z : P) := Produce.widths (Produce.prep z seeds)
def limit (z : P) := if z = 8 ∨ z = 11 ∨ z = 12 then 2 else 3

local macro "starAt " n:ident i:num : command =>
  `(private theorem $n : test (data $i) (width $i) (limit $i) = true := by decide +kernel)
starAt t0 0
starAt t1 1
starAt t2 2
starAt t3 3
starAt t4 4
starAt t5 5
starAt t6 6
starAt t7 7
starAt t8 8
starAt t9 9
starAt t10 10
starAt t11 11
starAt t12 12

theorem checked (z : P) : test (data z) (width z) (limit z) = true := by
  have ha : ∀ z : Fin 13, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 := by decide
  rcases ha z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact t4
  · exact t5
  · exact t6
  · exact t7
  · exact t8
  · exact t9
  · exact t10
  · exact t11
  · exact t12

def represented (U : P → Finset (Finset V)) : Prop :=
  ∀ z, ∃ p < width z, ∃ q < width z, completeFor (data z) p q (U z)

theorem target : (∑ z : P, (limit z + 1)) = 49 := by
  have all : (List.finRange 13).toFinset = (univ : Finset P) := by ext; simp
  rw [← all,List.sum_toFinset _ (List.nodup_finRange 13)]
  decide +kernel

end C1584.StarTable.ClassThree
