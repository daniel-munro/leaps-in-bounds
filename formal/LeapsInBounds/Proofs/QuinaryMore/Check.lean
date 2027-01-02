module
public import LeapsInBounds.Proofs.QuinarySeven.Normal
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 35000000

open LeapsInBounds.Proofs.QuinarySeven

/-!
A column on seven marked rows taking all five values has either a
triple or two pairs. The entries of each column are base-five digits.
-/
def words : List ℕ := [73250, 73150, 73275, 72150, 72775, 73400, 64650, 67775, 70900, 74025, 14650, 30275, 45900, 61525, 77150, 73130, 73255, 72130, 72755, 73380, 64630, 67755, 70880, 74005, 14630, 30255, 45880, 61505, 77130, 73155, 73280, 72155, 72780, 73405, 64655, 67780, 70905, 74030, 14655, 30280, 45905, 61530, 77155, 71930, 72555, 73180, 64430, 67555, 70680, 73805, 14430, 30055, 45680, 61305, 76930, 72055, 72680, 73305, 64555, 67680, 70805, 73930, 14555, 30180, 45805, 61430, 77055, 72180, 72805, 73430, 64680, 67805, 70930, 74055, 14680, 30305, 45930, 61555, 77180, 62930, 66055, 69180, 72305, 12930, 28555, 44180, 59805, 75430, 63555, 66680, 69805, 72930, 13555, 29180, 44805, 60430, 76055, 64180, 67305, 70430, 73555, 14180, 29805, 45430, 61055, 76680, 64805, 67930, 71055, 74180, 14805, 30430, 46055, 61680, 77305, 2930, 18555, 34180, 49805, 65430, 6055, 21680, 37305, 52930, 68555, 9180, 24805, 40430, 56055, 71680, 12305, 27930, 43555, 59180, 74805, 15430, 31055, 46680, 62305, 77930]

def word (p q s t r : ℕ) :=
  digit p r + 5*digit q r + 25*digit s r + 125*digit t r

def rows (p q s t : ℕ) : List ℕ :=
  [word p q s t 0, word p q s t 1, word p q s t 2,
   word p q s t 3, word p q s t 4, word p q s t 5, word p q s t 6]

/-- If the first greedy packing is short, start at other holes. -/
def retry (z : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => (z.testBit i && !packed 5 (exc z (twice i))) || retry z i

def reject (z : ℕ) := !packed 6 z || retry z 625
def check (p q s : ℕ) : Bool :=
  words.all (fun t => reject (uncovered (rows p q s t)))

theorem retry_sound {z : ℕ} {P : List ℕ} (lo : Low z) (hc : CanFill z P)
    (len : P.length = 6) (n : ℕ) : retry z n = false := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [retry,ih,Bool.or_false]
    by_cases hz : z.testBit i = true
    · obtain ⟨v,hv,hs⟩ := hc i hz
      have hp := List.perm_cons_erase hv
      have lt := hp.length_eq
      rw [List.length_cons] at lt
      have rest : CanFill (exc z (twice i)) (P.erase v) := by
        intro x hx
        rw [bit_exc,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff] at hx
        obtain ⟨u,hu,ha⟩ := hc x hx.1
        rcases List.mem_cons.mp (hp.mem_iff.mp hu) with rfl|hm
        · have ht := score_triangle x u i
          rw [score_comm i] at hs
          exact False.elim (hx.2 ((bit_twice (lo _ hx.1) _).mpr (by omega)))
        · exact ⟨u,hm,ha⟩
      rw [packed_ok (lo.exc _) rest (by omega)]
      simp
    · simp [hz]

theorem check_sound {p q s t : ℕ} (cert : check p q s = true) (ht : t ∈ words)
    {P : List ℕ} (len : P.length = 6) :
    ¬CanFill (uncovered (rows p q s t)) P := by
  intro hc
  have bad := List.all_eq_true.mp cert t ht
  have h := low_start (rows p q s t)
  simp [reject,packed_ok h hc len,retry_sound h hc len] at bad

end LeapsInBounds.Proofs.QuinaryMore
