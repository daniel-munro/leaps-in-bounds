module
public import LeapsInBounds.Proofs.C1584.Pairings

/-! A missed triple requires a further row. For a fixed point i, count
its co-occurrences with j. Each supplies at most five further points.
If two partners j and k each occur only once with i and ijk is missing,
they share their one row. Their combined requirements must fit in six places. -/
@[expose] public section
namespace C1584.Packed
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

def hole (i j u : Joint) : Bool :=
  (i.1 &&& j.1 &&& u.1 == 0) && (i.2 &&& j.2 &&& u.2 == 0)

def cost (t : List Joint) (i j : Joint) : ℕ :=
  ((t.filter (hole i j)).length + 4) / 5

def clash (t : List Joint) (i j k : Joint) : Bool :=
  hole i j k && (cost t i j == 1) && (cost t i k == 1) &&
    decide (6 < (t.filter (fun u => hole i j u || hole i k u)).length)

def edge (t : List Joint) (i : Joint) (ok : Joint → Bool) : Bool :=
  t.any fun j => ok j && t.any fun k => ok k && clash t i j k

def need (t : List Joint) (i : Joint) : ℕ :=
  let n := (t.map (cost t i)).sum
  if n == 12 && edge t i (fun _ => true) then 3
  else if n == 11 && t.all (fun a => edge t i (fun j => j != a)) then 3
  else (n+5)/6

def total (t : List Joint) : ℕ := (t.map (need t)).sum

def over (k : Key) : Prop :=
  ∀ t ∈ combos k, 7 * (1 + (front k).length) < total t

instance (k : Key) : Decidable (over k) := by unfold over; infer_instance

end C1584.Packed
