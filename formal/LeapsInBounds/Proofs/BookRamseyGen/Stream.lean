module

public import LeapsInBounds.Proofs.BookRamseyGen.Hist

/-!
# Book Ramsey cells: checking every admissible degree histogram without listing them

The histograms are enumerated in natural numbers: a vertex of degree `d` costs `c(d) = M - f(d) ≥ 0` out of the
budget `B = N M`, and a branch is cut when even the cheapest later degree cannot fit the remaining vertices
(`allE`). A predicate is evaluated on each complete count vector, so cells with many histograms need no list.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen

variable [Cell]
set_option linter.concreteInstances false

/-- `k l`, with the list `l` evaluated first (kernel reduction is lazy). -/
def forceList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | a :: l, k => forceNat a (fun a' => forceList l (fun l' => k (a' :: l')))

/-- `∑ a_i b_i` in natural numbers. -/
def dotN : List ℕ → List ℕ → ℕ
  | a :: l, b :: m => a * b + dotN l m
  | _, _ => 0

/-- Each entry `(cost, least later cost)` is consistent with the later costs. -/
def minsOK : List (ℕ × ℕ) → Bool
  | [] => true
  | cm :: rest => rest.all (fun x => Nat.ble cm.2 x.1) && minsOK rest

/-- `ok` holds on every count vector with total `left` over the costs `cms` and total cost at most `B - spent`.
`pre` is the reversed vector chosen so far; `ok` receives the reversed vector and the total cost. -/
def allE (B : ℕ) (ok : List ℕ → ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | [], left, spent, pre => !(Nat.beq left 0) || ok pre spent
  | cm :: rest, left, spent, pre =>
      (List.range (left + 1)).all (fun k =>
        forceNat (spent + cm.1 * k) (fun sp =>
          !(Nat.ble (sp + cm.2 * (left - k)) B) || allE B ok rest (left - k) sp (k :: pre)))

omit [Cell] in
/-- One level of `allE`, for splitting a large check into separate declarations. -/
theorem allE_cons {B : ℕ} {ok : List ℕ → ℕ → Bool} {c m : ℕ} {rest : List (ℕ × ℕ)} {left spent : ℕ} {pre : List ℕ}
    (h : ∀ k, k ≤ left → Nat.ble (spent + c * k + m * (left - k)) B = true →
      allE B ok rest (left - k) (spent + c * k) (k :: pre) = true) :
    allE B ok ((c, m) :: rest) left spent pre = true := by
  simp only [allE, List.all_eq_true, List.mem_range, forceNat_eq, Bool.or_eq_true]
  intro k hk
  rcases Bool.eq_false_or_eq_true (Nat.ble (spent + c * k + m * (left - k)) B) with hb | hb
  · exact Or.inr (h k (by omega) hb)
  · exact Or.inl (by rw [hb]; rfl)

end LeapsInBounds.Proofs.BookRamseyGen
