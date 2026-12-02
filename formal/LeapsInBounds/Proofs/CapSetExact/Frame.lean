import LeapsInBounds.Proofs.CapSetExact.FrameData
import Mathlib.Tactic.Ring

namespace LeapsInBounds.Proofs.CapSetExact.Internal.Four
open LeapsInBounds.Proofs.CapSetExact.CapMask LeapsInBounds.CapSet Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Sufficient line obstructions among the 21 eligible points, including the fixed frame. -/
private def lines : List ℕ := [
  56,146,161,3584,28672,37376,43008,50176,71680,74752,82432,136192,139776,149504,
  229376,525314,526337,532608,557088,589840,655368,2099328,2101256,2105376,2113552,
  2129921,2228226,4195456,4198432,4202512,4210696,4259842,4325377,8389248,8392720,
  8396808,8405024,8421378,8454145,14680064,33554976,33555472,33556488,33562626,
  33570817,33620096,38273024,67109392,67109896,67110944,67112962,67117057,67141760,
  69730304]

/-- Survivor masks and the invertible matrix producing each one from the paraboloid. -/
private def images : List (ℕ × Columns) := [
  (582171,20,22,23), (602667,10,15,22), (2123403,12,19,22), (2173467,10,5,14),
  (4209291,4,15,16), (4236843,24,16,25), (8526379,10,4,13), (8537627,26,15,24),
  (33719947,4,12,13), (33755675,13,19,20), (44565019,12,10,13), (46142987,13,5,8),
  (67289643,23,8,10), (67308171,14,4,12), (77613579,22,10,4), (80216619,14,10,12),
  (101286411,17,24,4), (106955403,16,12,10)]

/-- Evaluate the same subset test down a depth-17 tree so the kernel need not traverse a long flat list. -/
private def checkPicks (p : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, _ => p 0
  | _+1, [] => true
  | k+1, i::xs => checkPicks (fun m => p (2^i ||| m)) k xs && checkPicks p (k+1) xs

/-- The bounded-depth traversal tests exactly the masks listed by the subset enumerator. -/
private theorem checkPicks_eq (p : ℕ → Bool) (k : ℕ) (xs : List ℕ) :
    (picks k xs).all p = checkPicks p k xs := by
  induction xs generalizing k p with
  | nil => cases k <;> simp [picks, checkPicks]
  | cons i xs ih => cases k <;> simp [picks, checkPicks, List.all_map, ih, Function.comp_def]

/-- Each enumerated candidate either contains a known line or has an image witness. -/
private theorem cover : (picks 5 extras).all (fun extra =>
    let m := frameMask ||| extra
    images.any (fun e => e.1 == m) || lines.any (fun l => l &&& m == l)) := by
  rw [checkPicks_eq]
  decide

/-- Every listed obstruction really violates the shared executable cap test. -/
private theorem lines_bad : lines.all (fun l => !isCap 3 l) := by decide

/-- No point outside these 21 can join the frame: each is an additive completion. -/
private theorem eligible : ∀ i : Fin 27, mem frameMask i ∨ i.val ∈ extras ∨
    ∃ x y : Fin 27, mem frameMask x ∧ mem frameMask y ∧ x ≠ y ∧ third 3 x y = i := by decide

/-- Adding two masks by disjunction decodes as union of their board sets. -/
private theorem points_or (m n : ℕ) : points 3 (m ||| n) = points 3 m ∪ points 3 n := by
  ext p
  simp [mem, Nat.testBit_or]

/-- Encoding one point gives a singleton. -/
private theorem points_bit (p : Point 3) : points 3 (2^(index p).val) = {p} := by
  ext q
  simp [mem, Nat.testBit_two_pow, Fin.val_inj, eq_comm]

/-- The subset enumeration covers every board set of the specified size in the supplied list. -/
private theorem picks_complete (xs : List ℕ) (s : Finset (Point 3))
    (h : ∀ p ∈ s, (index p).val ∈ xs) : ∃ m ∈ picks s.card xs, points 3 m = s := by
  induction xs generalizing s with
  | nil =>
    have : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      simpa using h p hp
    subst s
    exact ⟨0, by simp [picks], by ext; simp [mem]⟩
  | cons i xs ih =>
    by_cases has : ∃ p ∈ s, (index p).val = i
    · obtain ⟨p, hp, rfl⟩ := has
      have rest (q) (hq : q ∈ s.erase p) : (index q).val ∈ xs := by
        rcases List.mem_cons.mp (h q (mem_erase.mp hq).2) with he | he
        · exact ((mem_erase.mp hq).1 (index.injective (Fin.ext he))).elim
        · exact he
      obtain ⟨m, hm, hm'⟩ := ih _ rest
      have size : s.card = (s.erase p).card + 1 := by
        have := card_pos.mpr ⟨p, hp⟩
        rw [card_erase_of_mem hp]; omega
      refine ⟨2^(index p).val ||| m, ?_, ?_⟩
      · rw [size, picks]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
      · rw [points_or, points_bit p, hm']
        simp [hp]
    · have rest (p) (hp : p ∈ s) : (index p).val ∈ xs :=
        (List.mem_cons.mp (h p hp)).resolve_left (fun he => has ⟨p, hp, he⟩)
      obtain ⟨m, hm, eq⟩ := ih _ rest
      refine ⟨m, ?_, eq⟩
      cases hsize : s.card with
      | zero => simpa [hsize, picks] using hm
      | succ k => exact List.mem_append_right _ (hsize ▸ hm)

/-- A nine-cap over the standard frame must occur in the short survivor list. -/
private theorem frame_survivor {s : Finset (Point 3)} (hs : IsCap s) (h9 : s.card = 9)
    (frame : points 3 frameMask ⊆ s) : ∃ e ∈ images, points 3 e.1 = s := by
  let t := s \ points 3 frameMask
  have inEx (p) (hp : p ∈ t) : (index p).val ∈ extras := by
    obtain ⟨hps, hpf⟩ := mem_sdiff.mp hp
    rcases eligible (index p) with h | h | ⟨x,y,hx,hy,hne,he⟩
    · exact (hpf ((mem_points _).mpr h)).elim
    · exact h
    · have thirdEq := third_index (n := 3) (index.symm x) (index.symm y)
      simp only [Equiv.apply_symm_apply] at thirdEq
      have ep : -(index.symm x + index.symm y) = p :=
        index.injective (Fin.ext (thirdEq.symm.trans he))
      apply False.elim
      apply (cap_iff_completion s).mp hs _ (frame (by simpa using hx)) _ (frame (by simpa using hy))
        (index.symm.injective.ne hne)
      rwa [ep]
  obtain ⟨m, hm, eq⟩ := picks_complete extras t inEx
  have five : t.card = 5 := by
    rw [show t = _ from rfl, card_sdiff_of_subset frame, h9, card_points]
    decide
  rw [five] at hm
  have union : points 3 (frameMask ||| m) = s := by
    rw [points_or, eq]
    exact union_sdiff_of_subset frame
  have cases := List.all_eq_true.mp cover m hm
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at cases
  rcases cases with ⟨e, he, heq⟩ | ⟨l, hl, hland⟩
  · exact ⟨e, he, heq ▸ union⟩
  · have sub : points 3 l ⊆ s := by
      rw [← union]
      intro p hp
      have bits := congrArg (fun a : ℕ => a.testBit (index p)) hland
      have b := (mem_points _).mp hp
      simp only [Nat.testBit_and] at bits
      simpa [mem, (show l.testBit (index p) = true from b)] using bits
    have hline : IsCap (points 3 l) := fun x hx y hy z hz => hs x (sub hx) y (sub hy) z (sub hz)
    have := List.all_eq_true.mp lines_bad l hl
    simp [(isCap_points 3 l).mpr hline] at this

/-- The matrices have trivial kernel and send exactly the paraboloid bits onto their survivor masks. -/
private theorem image_check : images.all (fun e => decide (∀ i : Fin 27,
    (linear e.2 (index.symm i) = 0 → i = 0) ∧
    mem paraboloid i = mem e.1 (index (linear e.2 (index.symm i))))) := by decide

/-- A matrix on this finite space is bijective if its only zero is the origin. -/
theorem bijective_of_kernel (c : Columns)
    (test : ∀ i : Fin 27, linear c (index.symm i) = 0 → i = 0) : Function.Bijective (linear c) := by
  have inj : Function.Injective (linear c) := by
    intro p q h
    have z : linear c (p-q) = 0 := by
      have sub : linear c (p-q) = linear c p - linear c q := by
        ext i; simp only [linear, Pi.sub_apply]; ring
      rw [sub, h, sub_self]
    have ix := test (index (p-q)) (by simpa using z)
    have zero : (index (n := 3)).symm 0 = 0 := by decide
    have eq := congrArg (fun j => (index (n := 3)).symm j) ix
    exact sub_eq_zero.mp (by simpa only [Equiv.symm_apply_apply, zero] using eq)
  exact ⟨inj, Finite.surjective_of_injective inj⟩

/-- Each standard-frame nine-cap comes with an invertible matrix taking the paraboloid onto it. -/
theorem frame_classification : FrameClassification := by
  intro s hs h9 frame
  obtain ⟨e, he, hset⟩ := frame_survivor hs h9 frame
  have test := of_decide_eq_true (List.all_eq_true.mp image_check e he)
  obtain ⟨inj, sur⟩ := bijective_of_kernel e.2 (fun i => (test i).1)
  refine ⟨e.2, ⟨inj, sur⟩, ?_⟩
  rw [← hset]
  ext y
  obtain ⟨p, rfl⟩ := sur y
  rw [Finset.mem_image]
  simp only [inj.eq_iff, exists_eq_right, mem_points]
  rw [(show mem paraboloid (index p) = mem e.1 (index (linear e.2 p)) by
      simpa using (test (index p)).2)]

end LeapsInBounds.Proofs.CapSetExact.Internal.Four
