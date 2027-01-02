import LeapsInBounds.Proofs.ZRecStep
import LeapsInBounds.Proofs.ZRecBill

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz Missing Thirteen
namespace Record
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

variable {u : Rules} {W : List ℕ} {B E : Deck} {k b i m j : ℕ}

def costCheck (u : Rules) (L : List ℕ) (k b : ℕ) (W : List ℕ) : Bool :=
  let U := need u L 13
  narrow L && rate u W && decide (k*13+maxScore (fees W) < 32768) &&
    decide (b ≤ 32768) &&
    decide (k*(u.total-spent L) + buy u L W < (u.rows-L.length)*b) &&
    ((matrix k W + (32768-b)*fill 13) &&& U == U)

theorem impossible (pass : costCheck u L k b W = true) : Reject u L := by
  intro p D C P φ r
  simp only [costCheck,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨sz,rt⟩,lim⟩,lb⟩,gap⟩,w⟩ := pass
  have eq := eq_of_beq w
  rw [vector,fill_eq,plane_times,plane_plus] at eq
  have h (x) (hx : x ∈ D \ C) : b ≤ remaining k φ W (p x) := by
    obtain ⟨xd,xc⟩ := mem_sdiff.mp hx
    obtain ⟨z,hz,a,v,g⟩ := r.code xd
    have t := congrArg (fun j : ℕ => j.testBit (16*z+15)) eq
    have n := needed hz g (show nextMin L ≤ weight z by rw [v]; exact r.sorted _ xd xc)
      (weight_at_most z)
    simp only [Nat.testBit_and,n,Bool.and_true] at t
    have hj (i) (_ : i < 8192) : grade k W i + (32768-b)*1 < 65536 := by
      have := grade_at k W i
      omega
    have := (table_high hj hz).mp t
    rw [a,res_board r hz]
    omega
  have q := (sum_le_sum h).trans (amount_upper r sz rt k)
  rw [sum_const,smul_eq_mul,r.leaves.1] at q
  omega

/-- A zero first field supplies a case split. Otherwise the first field
    packs a scale and a lower bound for each remaining set. -/
abbrev Job := ℕ × List ℕ × List ℕ

def check (u : Rules) (L : List ℕ) (E : Deck) (v : Job) : Bool :=
  if v.1 = 0 then step u L E v.2.1 v.2.2
  else costCheck u L (v.1%4096) (v.1/4096) v.2.1

theorem check_ok (h : Safe u E) (v : Job) (t : check u L E v = true) : Reject u L := by
  unfold check at t
  split at t
  · exact resolve h t
  · exact impossible t

def segment (u : Rules) (B E : Deck) : ℕ → List Job → Bool
  | _,[] => true
  | i,w::ws => check u (B.row i) E w && segment u B E (i+1) ws

def Link (u : Rules) (B E : Deck) (i j : ℕ) : Prop :=
  Safe u E → ∀ x, i ≤ x → x < j → Reject u (B.row x)

theorem verify (ws : List Job)
    (t : segment u B E i ws = true) (r : j ≤ i+ws.length := by decide) :
    Link u B E i j := by
  intro h x
  induction ws generalizing i with
  | nil => simp only [List.length_nil] at r;omega
  | cons w ws ih =>
    intro a b
    obtain ⟨d,s⟩ := Bool.and_eq_true_iff.mp t
    rcases eq_or_lt_of_le a with e|l
    · subst x
      exact check_ok h _ d
    · refine ih s ?_ ?_ b
      · simp only [List.length_cons] at r
        omega
      · omega

theorem splice (a : Link u B E i m) (b : Link u B E m j) : Link u B E i j := by
  intro h x l r
  rcases lt_or_ge x m with t|t
  · exact a h x l t
  · exact b h x t r

theorem finish (q : Link u B E 0 B.count) (h : Safe u E) : Safe u B :=
  fun x t => q h x (Nat.zero_le _) t

def blank : Deck := ⟨0,0,0⟩

theorem start (u : Rules) : Safe u blank := by
  intro x h
  exact False.elim (Nat.not_lt_zero x h)

theorem from_first (q : Safe u B) (h : B.depth=0) (n : 0 < B.count) : Reject u [] := by
  have s : Reject u (B.row 0) := q 0 n
  rw [Deck.row,h,lips] at s
  intro p D C P φ r
  exact s r


/- The encodings only supply proposed data. The kernel checks every branch. -/
open Lean in
def unword (s : String) : ℕ :=
  let digit (c : Char) : ℕ :=
    if c.isUpper then c.toNat-65 else if c.isLower then c.toNat-71
    else if c.isDigit then c.toNat+4 else if c='-' then 62 else 63
  s.foldr (fun c v => v*64 + digit c) 0

open Lean in
elab "rdata% " s:str : term => do
  return toExpr (unword s.getString)

def unpackWords (n : ℕ) (s : String) : List ℕ :=
  let a := unword s
  (List.range (6*s.length/n)).map fun i => (a >>> (n*i)) % 2^n

def readJob (s : String) : Job :=
  match s.splitOn "." with
  | [a,b] => (0,unpackWords 12 a,unpackWords 60 b)
  | [a,b,c] => (unword a,unpackWords 24 b,unpackWords 60 c)
  | _ => (0,[],[])

open Lean in
elab "rjobs% " s:str : term => do
  return toExpr ((s.getString.splitOn "!").map readJob)

end Record

end LeapsInBounds.Proofs.EdgeNeighborhood
