module
public import LeapsInBounds.Proofs.BandThreeSeven.Quick

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
open LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

/-!
Visit only occupied gaps. A residue calculation suggests an occupied
position. The test of membership and the terminal fallback keep the
proof independent of the accuracy of this suggestion.
-/
private theorem zeros (k : ℕ) (f : ℕ → ℕ) : scanGaps 0 f k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scanGaps,ih]

private theorem clear (x i : ℕ) : (x &&& 2^i) = 0 ↔ x.testBit i = false := by
  constructor
  · intro h
    simpa using congrArg (fun t : ℕ => t.testBit i) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst i;simp [h]
    · simp [same]

private theorem changeOne (x i j : ℕ) (h : i ≠ j) :
    ((x ^^^ 2^i) &&& 2^j) = 0 ↔ (x &&& 2^j) = 0 := by
  simp [clear,h]

private theorem safe (x i d : ℕ) (f : ℕ → ℕ) (hd : d < i) :
    scanGaps (x ^^^ 2^i) f d = scanGaps x f d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [scanGaps,scanGaps,ih (by omega)]
    simp only [changeOne x i (d+1) (by omega)]

private theorem pop (x i d : ℕ) (f : ℕ → ℕ) (hi : 0 < i) (hd : i ≤ d)
    (hh : (x &&& 2^i) ≠ 0) :
    scanGaps x f d = f i + scanGaps (x ^^^ 2^i) f d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [scanGaps,scanGaps]
    by_cases eq : i = d+1
    · subst i
      have h : x.testBit (d+1) = true := Bool.eq_true_of_not_eq_false (fun h => hh ((clear _ _).mpr h))
      have hz : ((x ^^^ 2^(d+1)) &&& 2^(d+1)) = 0 := by simp [clear,h]
      simp only [safe x (d+1) d f (by omega),ite_eq_right hh,ite_eq_left hz,Nat.add_zero]
      exact Nat.add_comm _ _
    · rw [ih (by omega)]
      simp only [changeOne x i (d+1) eq,Nat.add_assoc]

def pickGap (x : ℕ) :=
  (586071561316881526783405834731957085311003 >>> (5 * ((x ^^^ (x-1)) % 29))) % 32

def visit (d : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,x => scanGaps x f d
  | n+1,x =>
    if x = 0 then 0 else
    let i := pickGap x
    if 0 < i ∧ i ≤ d ∧ (x &&& 2^i) ≠ 0 then
      f i + visit d f n (x ^^^ 2^i)
    else scanGaps x f d

theorem visit_eq (d : ℕ) (f : ℕ → ℕ) (n x : ℕ) :
    visit d f n x = scanGaps x f d := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [visit]
    by_cases hz : x = 0
    · subst x; simp [zeros]
    rw [ite_eq_right hz]
    dsimp only
    split
    · rename_i h
      rw [ih]
      exact (pop x _ d f h.1 h.2.1 h.2.2).symm
    · rfl

def gaps (x d : ℕ) (f : ℕ → ℕ) := visit d f d ((x >>> 1) * 2)
theorem gaps_eq (x d : ℕ) (f : ℕ → ℕ) :
    gaps x d f = weighted x d f := by
  rw [gaps,visit_eq,weighted_eq,scanGaps_eq]
  have hh : (List.range' 1 d).filter (fun i => ((x >>> 1) * 2).testBit i) =
            (List.range' 1 d).filter (fun i => x.testBit i) := by
    apply List.filter_congr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
    rw [Nat.one_mul,show (x >>> 1) * 2 = (x >>> 1) * 2 ^ 1 from rfl,
      Nat.testBit_mul_two_pow, Nat.testBit_shiftRight]
    simp [Nat.add_comm]
  rw [hh]

def sparse : List (List Rule) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 1
  | [tests], d, enc, place =>
    gaps (scan tests enc place (d+1) (lowBits (d+1))) d (fun _ => 1)
  | tests :: next :: rest, d, enc, place =>
    gaps (scan tests enc place (d+1) (lowBits (d+1))) d (fun r =>
      sparse (next :: rest) (d+1) (parallel d enc r + r*place) (place*64))

theorem sparse_eq (tests : List (List Rule)) (d enc place : ℕ) :
    sparse tests d enc place = quick tests d enc place := by
  induction tests generalizing d enc place with
  | nil => rfl
  | cons stage rest ih =>
    cases rest with
    | nil => simp only [sparse,quick,gaps_eq]
    | cons next rest => simp only [sparse,quick,gaps_eq,ih]

end LeapsInBounds.Proofs.BandFourSix
