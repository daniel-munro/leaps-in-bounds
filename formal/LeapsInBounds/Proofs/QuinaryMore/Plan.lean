module
public import LeapsInBounds.Proofs.QuinaryMore.Checked
public import LeapsInBounds.Proofs.QuinaryMore.Derived
public import LeapsInBounds.Proofs.QuinaryMore.Routes00
public import LeapsInBounds.Proofs.QuinaryMore.Routes01
public import LeapsInBounds.Proofs.QuinaryMore.Routes02
public import LeapsInBounds.Proofs.QuinaryMore.Routes03
public import LeapsInBounds.Proofs.QuinaryMore.Routes04
public import LeapsInBounds.Proofs.QuinaryMore.Routes05
public import LeapsInBounds.Proofs.QuinaryMore.Routes06

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

def triples (p q : ℕ) (T : List ℕ) := T.map (fun s => (p,q,s))

def blocks : List (List (ℕ × ℕ × ℕ)) :=
  [triples 73250 73250 goalsR00,
   triples 73250 73150 goalsR01,
   triples 73250 73275 goalsR02,
   triples 73250 73400 goalsR03,
   triples 73250 71930 goalsR04,
   triples 73250 72555 goalsR05,
   triples 73250 73805 goalsR06,
   triples 73250 74180 goalsR07,
   triples 73250 77305 goalsR08,
   triples 73275 73250 goalsR10,
   triples 73275 73275 goalsR11,
   triples 73275 72150 goalsR12,
   triples 73275 72775 goalsR13,
   triples 73275 74025 goalsR14,
   triples 73275 73255 goalsR15,
   triples 73275 72130 goalsR16,
   triples 73275 72755 goalsR17,
   triples 73275 74005 goalsR18,
   triples 73275 62930 goalsR19,
   triples 73275 66055 goalsR20,
   triples 73275 69180 goalsR21,
   triples 73275 75430 goalsR22,
   triples 73275 77930 goalsR23]

theorem allTriples : batch.flatten = blocks.flatten := by decide +kernel

theorem third_of_path {p q : ℕ} {T : List ℕ} (h : Path p q T)
    (bt : triples p q T ∈ blocks) : Third p q := by
  apply plan_of_path h
  intro s hs
  refine batch_ok.sound (x := (p,q,s)) ?_
  rw [allTriples]
  exact List.mem_flatten.mpr ⟨_,bt,List.mem_map_of_mem hs⟩

theorem planR00 : Third 73250 73250 := third_of_path pathR00 (by decide +kernel)
theorem planR01 : Third 73250 73150 := third_of_path pathR01 (by decide +kernel)
theorem planR02 : Third 73250 73275 := third_of_path pathR02 (by decide +kernel)
theorem planR03 : Third 73250 73400 := third_of_path pathR03 (by decide +kernel)
theorem planR04 : Third 73250 71930 := third_of_path pathR04 (by decide +kernel)
theorem planR05 : Third 73250 72555 := third_of_path pathR05 (by decide +kernel)
theorem planR06 : Third 73250 73805 := third_of_path pathR06 (by decide +kernel)
theorem planR07 : Third 73250 74180 := third_of_path pathR07 (by decide +kernel)
theorem planR08 : Third 73250 77305 := third_of_path pathR08 (by decide +kernel)

theorem planR09 : Second 73250 := by
  apply plan_of_path pathR09
  intro x hx
  simp only [goalsR09,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact planR00
  · exact planR01
  · exact planR02
  · exact planR03
  · exact planR04
  · exact planR05
  · exact planR06
  · exact planR07
  · exact planR08

theorem planR10 : Third 73275 73250 := third_of_path pathR10 (by decide +kernel)
theorem planR11 : Third 73275 73275 := third_of_path pathR11 (by decide +kernel)
theorem planR12 : Third 73275 72150 := third_of_path pathR12 (by decide +kernel)
theorem planR13 : Third 73275 72775 := third_of_path pathR13 (by decide +kernel)
theorem planR14 : Third 73275 74025 := third_of_path pathR14 (by decide +kernel)
theorem planR15 : Third 73275 73255 := third_of_path pathR15 (by decide +kernel)
theorem planR16 : Third 73275 72130 := third_of_path pathR16 (by decide +kernel)
theorem planR17 : Third 73275 72755 := third_of_path pathR17 (by decide +kernel)
theorem planR18 : Third 73275 74005 := third_of_path pathR18 (by decide +kernel)
theorem planR19 : Third 73275 62930 := third_of_path pathR19 (by decide +kernel)
theorem planR20 : Third 73275 66055 := third_of_path pathR20 (by decide +kernel)
theorem planR21 : Third 73275 69180 := third_of_path pathR21 (by decide +kernel)
theorem planR22 : Third 73275 75430 := third_of_path pathR22 (by decide +kernel)
theorem planR23 : Third 73275 77930 := third_of_path pathR23 (by decide +kernel)

theorem planR24 : Second 73275 := by
  apply plan_of_path pathR24
  intro x hx
  simp only [goalsR24,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact planR10
  · exact planR11
  · exact planR12
  · exact planR13
  · exact planR14
  · exact planR15
  · exact planR16
  · exact planR17
  · exact planR18
  · exact planR19
  · exact planR20
  · exact planR21
  · exact planR22
  · exact planR23


theorem planR25 : First := by
  apply plan_of_path pathR25
  intro x hx
  simp only [goalsR25,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact planR09
  · exact planR24


theorem start : First := planR25

end LeapsInBounds.Proofs.QuinaryMore
