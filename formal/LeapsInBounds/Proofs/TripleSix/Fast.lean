module
public import LeapsInBounds.Proofs.TripleSix.Replay


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


/-! The optimized version evaluates the same checker on literal indices.
The extensional equalities below allow us to use the simpler specification. -/

/-- Evaluate each live set at a literal index to share previous reductions. -/
def peek (s : Live) (j : ℕ) : ℕ :=
  if j == 0 then s 0 else
  if j == 1 then s 1 else
  if j == 2 then s 2 else
  if j == 3 then s 3 else
  if j == 4 then s 4 else
  if j == 5 then s 5 else
  if j == 6 then s 6 else
  if j == 7 then s 7 else
  if j == 8 then s 8 else
  if j == 9 then s 9 else
  if j == 10 then s 10 else
  if j == 11 then s 11 else s j

theorem peek_eq (s : Live) (j : ℕ) : peek s j = s j := by
  have t (k : ℕ) : (if j == k then s k else s j) = s j := by
    split
    · rename_i h
      rw [beq_iff_eq.mp h]
    · rfl
  simp only [peek,t]

def litMove (i g : ℕ) (s : Live) (w : ℕ) (j : ℕ) : ℕ :=
  if j == ((w >>> 16) &&& 15) then
    let b := w &&& 4095
    let y := (w >>> 12) &&& 15
    if enabled g y && b.testBit y && b.testBit j then
      let p := peek s y &&& supports i y b
      let q := s j &&& supports i j b
      if p == 0 then s j ^^^ q else if p == peek s y then q else s j
    else s j
  else s j

def litRunMoves (i g : ℕ) : ℕ → ℕ → Live → Live
  | 0, _, s => s
  | n+1, w, s => litRunMoves i g n (w >>> 20) (litMove i g s w)

def litCertified (i g : ℕ) (s : Live) (b y : ℕ) :=
  enabled g y && b.testBit y && (peek s y &&& supports i y b == peek s y)

def litBudget (i g : ℕ) (s : Live) (t w : ℕ) :=
  (t == 0 || firstMiss i t) &&
    allTo (fun j =>
      let b := item w j
      let y := owner w j
      litCertified i g s b y && (t == 0 || !coversThree b t) &&
        (j == 0 || decide (item w (j-1) < b))) (bound t)

def litVerify (i g : ℕ) : Trace → Live → Bool
  | .no j, s => enabled g j && (peek s j == 0)
  | .done t w, s => litBudget i g s t w
  | .steps n z sub, s => litVerify i g sub (litRunMoves i g n z s)
  | .fork j r a b, s =>
    let v := 1 <<< r
    litVerify i g a (replaceAt s j v) &&
      litVerify i g b (replaceAt s j (peek s j ^^^ (peek s j &&& v)))

def litRefute (i g : ℕ) (t : Trace) := litVerify i g t (beginAt i)

theorem litMove_eq : litMove = move := by
  funext i g s w j
  simp only [litMove,move,peek_eq]

theorem litRun_eq : litRunMoves = runMoves := by
  funext i g n w s
  induction n generalizing w s with
  | zero => rfl
  | succ n ih => rw [litRunMoves,runMoves,ih,litMove_eq]

theorem litCert_eq : litCertified = certified := by
  funext i g s b y
  simp only [litCertified,certified,peek_eq]

theorem litBudget_eq : litBudget = budget := by
  funext i g s t w
  simp only [litBudget,budget,litCert_eq]

theorem litVerify_eq : litVerify = verify := by
  funext i g t s
  induction t generalizing s with
  | no j => simp only [litVerify,verify,peek_eq]
  | done t w => rw [litVerify,verify,litBudget_eq]
  | steps n w t ih => rw [litVerify,verify,litRun_eq,ih]
  | fork j r t u it iu => simp only [litVerify,verify,it,iu,peek_eq]

theorem eval_eq : litRefute = refute := by
  funext i g t
  rw [litRefute,refute,litVerify_eq]

def Excluded (i g : ℕ) : Prop := ∃ t, litRefute i g t = true
