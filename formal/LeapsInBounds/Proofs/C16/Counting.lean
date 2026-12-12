module

public import LeapsInBounds.Proofs.C16.Boxes
import Init.Data.Nat.Bitwise.Lemmas

namespace LeapsInBounds.Proofs.C16

/-- Bit k is set when the k-th forbidden pattern avoids cell i. -/
@[expose] public def avoidMask (i : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | r :: rs => 2 * avoidMask i rs + (if i ∈ r then 0 else 1)

/-- Search both choices for the next cell. The mask records those forbidden
patterns still disjoint from all cells chosen absent so far. The public
recursion equations allow concrete checks to be split at either branch. -/
@[expose] public def maskSearch : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], n, m => n != 0 || m != 0
  | _ :: _, 0, m => m != 0
  | (_, v) :: rest, n+1, m => maskSearch rest n (m &&& v) && maskSearch rest (n+1) m

@[expose] public def covers (xs : List (List ℕ)) : Bool :=
  maskSearch ((List.range 20).map fun i => (i, avoidMask i xs)) 4 (2^xs.length-1)

private theorem mask_sound (i : ℕ) (xs : List (List ℕ)) (k : ℕ) (hk : k < xs.length)
    (h : (avoidMask i xs).testBit k = true) : i ∉ xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons r rs ih =>
    cases k with
    | zero =>
      change i ∉ r
      intro hi
      simp [avoidMask,hi] at h
    | succ k =>
      have hk' : k < rs.length := by simpa using hk
      apply ih k hk'
      rw [avoidMask,Nat.testBit_succ] at h
      have half : (2 * avoidMask i rs + (if i ∈ r then 0 else 1))/2 = avoidMask i rs := by
        split <;> omega
      rwa [half] at h

private theorem bit_witness {m : ℕ} (hm : m ≠ 0) : ∃ k, m.testBit k = true := by
  by_contra! h
  apply hm
  apply Nat.eq_of_testBit_eq
  intro k
  simpa using h k

private theorem search_sound (xs : List (List ℕ)) (cells : List ℕ)
    (e : Finset ℕ) (n m : ℕ) (subset : e ⊆ cells.toFinset) (size : e.card=n)
    (ok : maskSearch (cells.map fun i => (i,avoidMask i xs)) n m = true) :
    ∃ k, m.testBit k=true ∧ ∀ i ∈ e, (avoidMask i xs).testBit k=true := by
  induction cells generalizing e n m with
  | nil =>
    have empty : e=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      simpa using subset hi)
    subst e
    simp at size
    subst n
    obtain ⟨k,hk⟩ := bit_witness (by simpa [maskSearch] using ok : m≠0)
    exact ⟨k,hk,by simp⟩
  | cons i is ih =>
    cases n with
    | zero =>
      have empty := Finset.card_eq_zero.mp size
      subst e
      obtain ⟨k,hk⟩ := bit_witness (by simpa [maskSearch] using ok : m≠0)
      exact ⟨k,hk,by simp⟩
    | succ n =>
      simp only [List.map_cons,maskSearch,Bool.and_eq_true] at ok
      by_cases hi : i ∈ e
      · have sub : e.erase i ⊆ is.toFinset := by
          intro j hj
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
          simpa [ne] using subset mem
        have card : (e.erase i).card=n := by rw [Finset.card_erase_of_mem hi,size]; omega
        obtain ⟨k,hk,all⟩ := ih (e.erase i) n (m &&& avoidMask i xs) sub card ok.1
        rw [Nat.testBit_and,Bool.and_eq_true] at hk
        refine ⟨k,hk.1,?_⟩
        intro j hj
        by_cases eq : j=i
        · simpa only [eq] using hk.2
        · exact all j (Finset.mem_erase.mpr ⟨eq,hj⟩)
      · have sub : e ⊆ is.toFinset := by
          intro j hj
          have ne : j≠i := fun h => hi (h ▸ hj)
          simpa [ne] using subset hj
        exact ih e (n+1) m sub size ok.2

public theorem cover_impossible (xs : List (List ℕ)) (banned : ∀ r ∈ xs, Banned r)
    (bounds : ∀ r ∈ xs, ∀ i ∈ r, i < 20) (ok : covers xs = true)
    (s : Finset ℕ) (p : ℕ → Point) (hs : s ⊆ Finset.range 20)
    (hc : s.card = 16) (hv : Valid p s) : False := by
  let e := Finset.range 20 \ s
  have card : e.card=4 := by
    change (Finset.range 20 \ s).card=4
    rw [Finset.card_sdiff_of_subset hs,Finset.card_range,hc]
  have sub : e ⊆ (List.range 20).toFinset := by
    intro i hi
    have lt := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
    simpa using lt
  obtain ⟨k,bit,all⟩ := search_sound xs (List.range 20) e 4 (2^xs.length-1) sub card ok
  have hk : k < xs.length := by simpa using bit
  let r := xs[k]
  have hr : r ∈ xs := List.getElem_mem ..
  have kept : r.toFinset ⊆ s := by
    intro i hi
    have hir : i ∈ r := by simpa using hi
    by_contra h
    have missing : i ∈ e := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (bounds r hr i hir),h⟩
    exact mask_sound i xs k hk (all i missing) hir
  apply banned r hr p
  exact ⟨fun i hi => hv.1 i (kept hi), fun i hi j hj ne => hv.2 i (kept hi) j (kept hj) ne⟩

end LeapsInBounds.Proofs.C16
