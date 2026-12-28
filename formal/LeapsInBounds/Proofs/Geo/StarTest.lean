import LeapsInBounds.Proofs.Geo.Strict
import LeapsInBounds.Proofs.Geo.ProduceCoverage

namespace C1584.Geo
open Finset Matrix StarTable
open LeapsInBounds.Proofs.CoveringDesignSeven (I)

def CatalogOf (k : Fin 6) (ts : List (List Nat)) : Prop :=
  ∀ x y X r c, Scan.Side x y X r → Aligned k x y r c →
    ∃ s : J → Block, univ.image s = X \ through X {y} ∧
      CatalogTest.Expands ts (fun j => privateCode s (c j))

def present (k : Fin 6) (z : Ctr) (a : StarTable.Rows) (n : Nat) : Prop :=
  ∀ i : I, (traceCode k z).testBit i.val = true → ∃ r ∈ a, ∀ j : Fin 12,
    (traceCode k (z.succAbove j)).testBit i.val = true → col r j = ones n

instance (k z a n) : Decidable (present k z a n) := by unfold present; infer_instance
def matrix (k : Fin 6) (ts : List (List Nat)) (z : Ctr) :=
  Produce.encode (Packed.representatives k) z ts
def sizeAt (ts : List (List Nat)) (z : Ctr) := Produce.widths (Produce.prep z ts)

private theorem certifyWith {k : Fin 6} {ts : List (List Nat)} (h : CatalogOf k ts) (z : Ctr)
    (shared : present k z (matrix k ts z) (sizeAt ts z))
    (ok : test (matrix k ts z) (sizeAt ts z) (strictCap k z) = true)
    (covered : ∀ {b}, CatalogTest.Expands ts b →
      ∃ p < sizeAt ts z, ∀ i : Fin 8, Matches (matrix k ts z) p z b i.val) : Strict k z := by
  apply centerRule_of_match (n:=sizeAt ts z) (a:=matrix k ts z)
  · intro p hp i m
    obtain ⟨r,hr,w⟩ := shared i m
    refine ⟨r,hr,fun j hj => ?_⟩
    rw [w j hj,ones,Nat.testBit_two_pow_sub_one,decide_eq_true hp]
  · intro x y X r c side al
    obtain ⟨s,hs,cat⟩ := h _ _ _ _ _ side al
    exact ⟨s,hs,covered cat⟩
  · exact fun p hp q hq U hit => sound ok hp hq hit

theorem certify {k : Fin 6} {ts : List (List Nat)} (h : CatalogOf k ts) (z : Ctr)
    (shared : present k z (matrix k ts z) (sizeAt ts z))
    (ok : test (matrix k ts z) (sizeAt ts z) (strictCap k z) = true)
    (pass : CatalogTest.test (matrix k ts z) (sizeAt ts z) ts z = true) : Strict k z :=
  certifyWith h z shared ok (fun cat => CatalogTest.captured cat pass)

theorem certifyEncoded {k : Fin 6} {ts : List (List Nat)} (h : CatalogOf k ts)
    (len : ∀ t ∈ ts, t.length ≤ 8) (z : Ctr)
    (shared : present k z (matrix k ts z) (sizeAt ts z))
    (ok : test (matrix k ts z) (sizeAt ts z) (strictCap k z) = true) : Strict k z :=
  certifyWith h z shared ok (fun cat => Produce.covers _ z len cat)

end C1584.Geo
