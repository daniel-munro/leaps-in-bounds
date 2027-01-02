module

/- The 3 × 7 specialization uses a larger radix. Adapted with OpenAI Codex
   from Leaps in Bounds (Strip18Intervals), under the repository MIT licence. -/

/- Base-64 adaptation of the Strip18 specialization of MapFoldingIntervals.
   For the original base-16 kernel enumeration see the source module. -/

public import LeapsInBounds.Proofs.Strip64Packed

/-!
# Gap intervals for rank insertion

An inserted chord crosses an older chord exactly when the attached endpoint
and the insertion gap lie on opposite sides of the older chord's interval.
Compute the three existing ranks once per rule before filtering the gaps.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.Strip64Intervals

open Folding MapFoldingEnumeration Strip64Packed

def inside (x lo hi : ℕ) : Bool := lo < x && x < hi

def gapInside (g lo hi : ℕ) : Bool := lo < g && g ≤ hi

private theorem crossb_true (a b c d : ℕ) :
    crossb a b c d = true ↔ Cross a b c d := by
  simp only [crossb, Cross, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem noncross_gap (a c d r : ℕ) (hac : a ≠ c) (had : a ≠ d) :
    (!crossb (raiseRank r a) r (raiseRank r c) (raiseRank r d)) =
      (inside a (min c d) (max c d) == gapInside r (min c d) (max c d)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, crossb_true]
  rw [beq_iff_eq, Bool.eq_iff_iff]
  simp only [inside, gapInside, Bool.and_eq_true, decide_eq_true_eq]
  unfold Cross raiseRank
  split <;> split <;> split <;> omega

def restrict (rule : Rule) (enc place : ℕ) (gaps : List ℕ) : List ℕ :=
  if rule.a < place && rule.b == place && rule.c < place && rule.d < place then
    let a := enc / rule.a % 64
    let c := enc / rule.c % 64
    let d := enc / rule.d % 64
    if a != c && a != d then
      let lo := min c d
      let hi := max c d
      let side := inside a lo hi
      gaps.filter fun r => side == gapInside r lo hi
    else gaps.filter (insertionOK rule enc place)
  else gaps.filter (insertionOK rule enc place)

private theorem restrict_eq (rule : Rule) (enc place : ℕ) (gaps : List ℕ) :
    restrict rule enc place gaps = gaps.filter (insertionOK rule enc place) := by
  unfold restrict
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := h
    dsimp only
    split
    · rename_i hne
      simp only [Bool.and_eq_true, bne_iff_ne] at hne
      apply List.filter_congr
      intro r _
      simp only [insertionOK, readInsertion, ha, hc, hd, ite_true, hb, lt_self_iff_false,
        ite_false]
      exact (noncross_gap _ _ _ _ hne.1 hne.2).symm
    · rfl
  · rfl

def allowed (stage : List Rule) (enc place : ℕ) : List ℕ → List ℕ
  | gaps => stage.foldl (fun keep rule => restrict rule enc place keep) gaps

private theorem allowed_eq (stage : List Rule) (enc place : ℕ) (gaps : List ℕ) :
    allowed stage enc place gaps = gaps.filter (fun r => stage.all fun u => insertionOK u enc place r) := by
  induction stage generalizing gaps with
  | nil => simp [allowed]
  | cons u us ih =>
    change allowed us enc place (restrict u enc place gaps) = _
    simp only [ih, restrict_eq, List.filter_filter, List.all_cons, Bool.and_comm]

def children (tests : List Rule) (depth enc place : ℕ) : List ℕ :=
  (allowed tests enc place (List.range' 1 depth)).map fun r =>
    raisePacked depth enc r + r * place

def fastInsert : List (List Rule) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 1
  | tests :: rest, depth, enc, place =>
    ((children tests depth enc place).map fun child =>
      fastInsert rest (depth + 1) child (place * 64)).sum

theorem fastInsert_eq (tests : List (List Rule)) (depth enc place : ℕ) :
    fastInsert tests depth enc place = packedInsert tests depth enc place := by
  induction tests generalizing depth enc place with
  | nil => rfl
  | cons stage rest ih =>
    simp only [fastInsert, children, allowed_eq, packedInsert, List.map_map, ih]
    rfl

/-- At the final stage only the admissible gaps are needed. -/
def countGaps : List (List Rule) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 1
  | [tests], depth, enc, place => (allowed tests enc place (List.range' 1 depth)).length
  | tests :: next :: rest, depth, enc, place =>
    ((children tests depth enc place).map fun child =>
      countGaps (next :: rest) (depth + 1) child (place * 64)).sum

theorem countGaps_eq (tests : List (List Rule)) (depth enc place : ℕ) :
    countGaps tests depth enc place = fastInsert tests depth enc place := by
  induction tests generalizing depth enc place with
  | nil => rfl
  | cons stage rest ih =>
    cases rest with
    | nil => simp [countGaps, fastInsert, children, Function.comp_def]
    | cons next rest => simp only [countGaps, fastInsert, ih]

theorem count_intervals (m n : ℕ) (h : 0 < m*n) (hw : m*n ≤ 64) :
    count m n = (m*n) * countGaps
      ((schedule (rules m n) 1 (m*n-1)).map (·.map packRule)) 1 0 64 := by
  rw [countGaps_eq, fastInsert_eq, count_packed_insertions m n h hw]

/-- Prefix expansion used to split kernel normalization into separate theorems. -/
def frontier : List (List Rule) → ℕ → ℕ → ℕ → List ℕ
  | [], _, enc, _ => [enc]
  | tests :: rest, depth, enc, place =>
    (children tests depth enc place).flatMap fun child =>
      frontier rest (depth + 1) child (place * 64)

private theorem sum_flatMap (l : List ℕ) (f : ℕ → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem fastInsert_split (front rest : List (List Rule)) (depth enc place : ℕ) :
    fastInsert (front ++ rest) depth enc place =
      ((frontier front depth enc place).map fun child =>
        fastInsert rest (depth + front.length) child (place * 64^front.length)).sum := by
  induction front generalizing depth enc place with
  | nil => simp [frontier]
  | cons s ss ih =>
    simp only [List.cons_append, fastInsert, frontier, List.map_flatMap, sum_flatMap]
    congr 1
    apply List.map_congr_left
    intro child _
    simpa only [List.length_cons, Nat.add_right_comm depth 1 ss.length, Nat.add_assoc,
      Nat.pow_succ', Nat.mul_assoc] using ih (depth + 1) child (place * 64)

theorem countGaps_split (front rest : List (List Rule)) (depth enc place : ℕ) :
    countGaps (front ++ rest) depth enc place =
      ((frontier front depth enc place).map fun child =>
        countGaps rest (depth + front.length) child (place * 64^front.length)).sum := by
  simp only [countGaps_eq, fastInsert_split]

/-- Each proposed subtotal is proved separately. -/
def BlockCounts (total : List ℕ → ℕ) : List (List ℕ × ℕ) → Prop
  | [] => True
  | (xs, n) :: rest => total xs = n ∧ BlockCounts total rest

theorem sum_blocks (f : ℕ → ℕ) (parts : List (List ℕ × ℕ))
    (h : BlockCounts (fun xs => (xs.map f).sum) parts) :
    ((parts.flatMap Prod.fst).map f).sum = (parts.map Prod.snd).sum := by
  induction parts with
  | nil => rfl
  | cons part parts ih =>
    obtain ⟨xs, n⟩ := part
    change (xs.map f).sum = n ∧ BlockCounts (fun xs => (xs.map f).sum) parts at h
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, h.1, ih h.2]

/-- Within the represented width, equal-length rank lists have distinct encodings. -/
theorem encode_injective_at_length {p q : List ℕ} (hlen : p.length = q.length)
    (hp : ∀ x ∈ p, x < 64) (hq : ∀ x ∈ q, x < 64) (he : encode p = encode q) : p = q := by
  apply List.ext_getElem hlen
  intro i hi hj
  have h := congrArg (fun code : ℕ => code / 64^i % 64) he
  simpa only [encode_get p hp, encode_get q hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] using h

theorem children_encode (stage : List Rule) (p : List ℕ) (hp : ∀ x ∈ p, x < 64) :
    children (stage.map packRule) p.length (encode p) (64^p.length) =
      (extensions stage p).map encode := by
  simp only [children, allowed_eq, extensions, List.filter_map, List.map_map]
  have hf (r : ℕ) :
      (stage.map packRule).all (fun u => insertionOK u (encode p) (64^p.length) r) =
        stage.all (fun u => u.ok (addRank p r)) := by
    simp only [List.all_map]
    congr 1
    funext u
    exact insertionOK_eq u p r hp
  simp only [hf, Function.comp_def, encode_addRank p _ hp]

private theorem extension_invariants (stage : List Rule) {p q : List ℕ}
    (hp : ∀ x ∈ p, x < p.length) (hq : q ∈ extensions stage p) :
    q.length = p.length + 1 ∧ ∀ x ∈ q, x < q.length := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  simp only [addRank, List.length_append, List.length_map, List.length_singleton]
  refine ⟨True.intro, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := hp y hy
    unfold raiseRank
    split <;> omega
  · have hr' := (List.mem_range'_1.mp hr).2
    have he := List.mem_singleton.mp hx
    omega

theorem frontier_encode (tests : List (List Rule)) (p : List ℕ)
    (hLen : p.length + tests.length ≤ 64) (hp : ∀ x ∈ p, x < p.length) :
    frontier (tests.map (·.map packRule)) p.length (encode p) (64^p.length) =
      (insertions tests p).map encode := by
  induction tests generalizing p with
  | nil => rfl
  | cons stage rest ih =>
    have hp' : ∀ x ∈ p, x < 64 := fun x hx => by have := hp x hx; omega
    rw [List.map_cons, frontier, children_encode stage p hp', List.flatMap_map,
      insertions, List.map_flatMap]
    apply List.flatMap_congr
    intro q hq
    obtain ⟨hl, hq'⟩ := extension_invariants stage hp hq
    simpa only [Function.comp_apply, hl, Nat.pow_succ] using
      ih q (by simp only [hl, List.length_cons] at *; omega) hq'

/-- Every generated packed frontier has one entry per distinct partial stack. -/
theorem scheduled_frontier_nodup (m n k : ℕ) (hk : k+1 ≤ 64) :
    (frontier ((schedule (rules m n) 1 k).map (·.map packRule)) 1 0 64).Nodup := by
  have hlen : [0].length + (schedule (rules m n) 1 k).length ≤ 64 := by
    simpa [schedule, Nat.add_comm] using hk
  have hf := frontier_encode (schedule (rules m n) 1 k) [0] hlen (by simp)
  change frontier _ 1 0 64 = _ at hf
  rw [hf]
  apply (scheduled_insertions_nodup (rules m n) k).map_on
  intro p hp q hq he
  obtain ⟨hlp, hbp⟩ := scheduled_insertions_bounds (fun _ => rules_pos) hp
  obtain ⟨hlq, hbq⟩ := scheduled_insertions_bounds (fun _ => rules_pos) hq
  exact encode_injective_at_length (hlp.trans hlq.symm)
    (fun x hx => (hbp x hx).trans_le hk) (fun x hx => (hbq x hx).trans_le hk) he

theorem countGaps_cardinality (tests : List (List Rule)) (p : List ℕ)
    (hLen : p.length + tests.length ≤ 64) (hp : ∀ x ∈ p, x < p.length) :
    countGaps (tests.map (·.map packRule)) p.length (encode p) (64^p.length) =
      (insertions tests p).length := by
  rw [countGaps_eq, fastInsert_eq, packedInsert_eq tests p hLen hp, length_insertions]

/-- Check the partition of the frontier, the local counts, and their sum. -/
theorem assemble (front suffix : List (List Rule)) (depth place : ℕ)
    (blocks : List (List ℕ × ℕ)) (total : ℕ)
    (hd : 1 + front.length = depth) (hp : 64 * 64^front.length = place)
    (hf : frontier front 1 0 64 = blocks.flatMap Prod.fst)
    (hc : BlockCounts (fun xs => (xs.map fun x => countGaps suffix depth x place).sum) blocks)
    (ht : (blocks.map Prod.snd).sum = total) :
    countGaps (front ++ suffix) 1 0 64 = total := by
  rw [countGaps_split, hd, hp, hf]
  exact (sum_blocks _ blocks hc).trans ht

theorem count_from_table (m n : ℕ) (hmn : 0 < m*n) (hw : m*n ≤ 64)
    (table : List (List Rule)) (total result : ℕ)
    (ht : ((schedule (rules m n) 1 (m*n-1)).map (·.map packRule)) = table)
    (hc : countGaps table 1 0 64 = total) (hr : (m*n) * total = result) :
    count m n = result := by
  rw [count_intervals m n hmn hw, ht, hc, hr]

end LeapsInBounds.Proofs.Strip64Intervals
