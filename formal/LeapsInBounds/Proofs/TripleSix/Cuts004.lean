module
public meta import LeapsInBounds.Proofs.TripleSix.GenerateCases
public import LeapsInBounds.Proofs.TripleSix.Fast

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/- The largest trace is case 11 of link 1, with points 9, 10 and 11
   pinned. Separate the choices at point 9 so the kernel can release
   intermediate reductions after each branch. -/

private def impossibleAt (s : Live) : Prop :=
  ∃ t, litVerify 1 3584 t s = true

private def skipChoice (s : Live) (r : ℕ) : Live :=
  replaceAt s 9 (peek s 9 ^^^ (peek s 9 &&& (1 <<< r)))

private theorem splitChoice (s : Live) (r : ℕ)
    (yes : impossibleAt (replaceAt s 9 (1 <<< r)))
    (no : impossibleAt (skipChoice s r)) : impossibleAt s := by
  obtain ⟨a, ha⟩ := yes
  obtain ⟨b, hb⟩ := no
  refine ⟨.fork 9 r a b, ?_⟩
  rw [litVerify]
  exact Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

open Generate in
run_cmd do
  let C := instanceAt 1 3584
  let start := C.M.map LinkData.full
  let choices := listBits start[9]!
  let mut s := "(beginAt 1)"
  let mut proof := ""
  for r in choices do
    let branch := visit C (start.set! 9 (1 <<< r)) 3584 true
    let name := s!"pinNineCase{r}"
    emit s!"private theorem {name} : impossibleAt (replaceAt {s} 9 (1 <<< {r})) :=
      ⟨{branch.tree}, by decide +kernel⟩"
    proof := proof ++ s!"(splitChoice {s} {r} {name} "
    s := s!"(skipChoice {s} {r})"
  let close := String.ofList (List.replicate choices.size ')')
  emit s!"theorem exclude1_11 : Excluded 1 3584 :=
    {proof}(show impossibleAt {s} from ⟨.no 9, by decide +kernel⟩){close}"

end LeapsInBounds.Proofs.TripleSix
