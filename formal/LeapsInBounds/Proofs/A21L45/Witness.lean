import LeapsInBounds.Proofs.A21L45.CellEnergy
namespace A21L45.Energy
open Finset
set_option maxHeartbeats 1800000

/-- A signed combination of agreement indicators of actual binary words. -/
abbrev Terms := List (ℤ × Word)
def sig (i : Word) : Terms → J → ℤ
  | [], _ => 0
  | (w,x)::xs, z => w * agree i x z + sig i xs z

def mixed (i x : Word) : Terms → ℤ
  | [] => 0
  | (w,y)::ys => w * ((42-dist i x-dist i y-dist x y)/2) + mixed i x ys

def energy (i : Word) : Terms → ℤ
  | [] => 0
  | (w,x)::xs => w*w*(21-dist i x) + 2*w*mixed i x xs + energy i xs

theorem evalMixed (i x : Word) (xs : Terms) :
    ∑ z, agree i x z * sig i xs z = mixed i x xs := by
  induction xs with
  | nil => simp [mixed,sig]
  | cons p ys ih =>
    obtain ⟨w,y⟩ := p
    simp only [mixed,sig,mul_add,sum_add_distrib,ih]
    rw [← agrPair i x y,mul_sum]; congr 1
    apply sum_congr rfl; intro z _; ring

theorem evalEnergy (i : Word) (xs : Terms) :
    ∑ z, (sig i xs z)^2 = energy i xs := by
  induction xs with
  | nil => simp [energy,sig]
  | cons p ys ih =>
    obtain ⟨w,x⟩ := p
    have e (z : J) : (sig i ((w,x)::ys) z)^2 = w*w*agree i x z +
        2*w*(agree i x z * sig i ys z) + (sig i ys z)^2 := by
      simp only [sig,agree]; split <;> ring
    simp only [e,energy,sum_add_distrib,← mul_sum,agrSize,evalMixed,ih]

def profileOf (c : Cells) (vs : List Cell) (i x : Word) : List ℤ :=
  vs.map (part c (agree i x))

def vecAdd (w : ℤ) : List ℤ → List ℤ → List ℤ
  | q::qs, t::ts => (w*q+t)::vecAdd w qs ts
  | _, _ => []

theorem evalParts (c : Cells) (vs : List Cell) (i x : Word) (w : ℤ) (xs : Terms) :
    vs.map (part c (sig i ((w,x)::xs))) =
    vecAdd w (profileOf c vs i x) (vs.map (part c (sig i xs))) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,ih]
    simp only [profileOf,List.map_cons,vecAdd]
    congr 1
    exact (partAdd c (fun z => w*agree i x z) (sig i xs) v).trans
      (congrArg (· + part c (sig i xs) v) (partScale c w (agree i x) v))

theorem evalNil (c : Cells) (vs : List Cell) (i : Word) :
    vs.map (part c (sig i [])) = List.replicate vs.length 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,ih,List.length_cons,List.replicate_succ]; simp [part,sig]

theorem contradictionOfScore {c : Cells} {vs : List Cell} {ms : List ℤ} (i : Word)
    (xs : Terms) (as : List ℤ) (hn : vs.Nodup) (hm : vs.map (freq c) = ms)
    (hc : energy i xs < bound ms (vs.map (part c (sig i xs))) as) : False :=
  exclude as hn hm rfl (evalEnergy i xs) hc
end A21L45.Energy
