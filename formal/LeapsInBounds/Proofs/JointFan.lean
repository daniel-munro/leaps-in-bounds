import LeapsInBounds.Proofs.RamseyCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace LeapsInBounds.Proofs.JointDegree
open Finset LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 2000000


/- Count all red and blue edges as one graph. Parameter b=2 suppresses blue,
   so the same proof also supplies the two-color bounds used in this file. -/
variable {V : Type} [DecidableEq V]

def loss (b k : ℕ) := if b = 2 then 0 else k
def edge (c : V → V → Fin 3) (x y : V) : ℤ := if x ≠ y ∧ c x y ≠ 2 then 1 else 0
def joint (c : V → V → Fin 3) (S : Finset V) (x : V) := S.filter (fun y => x ≠ y ∧ c x y ≠ 2)
def degree (c : V → V → Fin 3) (S : Finset V) (x : V) := (joint c S x).card
def vol (c : V → V → Fin 3) (S : Finset V) : ℤ := ∑ x ∈ S, (degree c S x : ℤ)
def Match (c : V → V → Fin 3) (x y z : V) : Prop :=
  (x ≠ y ∧ c x y ≠ 2) ∧ (x ≠ z ∧ c x z = c x y) ∧ (y ≠ z ∧ c y z ≠ 2)
instance (c : V → V → Fin 3) (x y z : V) : Decidable (Match c x y z) := by
  unfold Match
  infer_instance
def tip (c : V → V → Fin 3) (x y z : V) : ℤ := if Match c x y z then 1 else 0

variable {c : V → V → Fin 3} {S : Finset V} {k b : ℕ}
variable {x y z : V}

theorem deg_sum (c : V → V → Fin 3) (S : Finset V) (x : V) :
    (degree c S x : ℤ) = ∑ y ∈ S, edge c x y := by
  simp only [degree,edge,joint,sum_boole]

theorem esym (sym : ∀ x y, c x y = c y x) (x y : V) : edge c x y = edge c y x := by
  simp only [edge,ne_comm,sym x y]

theorem no_blue (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,2,k])
    (hx : x ∈ S) (hy : y ∈ S) (e : x ≠ y) : c x y ≠ 1 := by
  intro a
  apply ok 1 {x,y} (insert_subset hx (singleton_subset_iff.mpr hy))
    (card_pair_eq_two_iff.mpr e)
  simp only [mem_insert,mem_singleton]
  rintro _ (rfl|rfl) _ (rfl|rfl) h
  · exact (h rfl).elim
  · exact a
  · exact (sym _ _).trans a
  · exact (h rfl).elim

theorem mono (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,b,k]) (hb : b = 2 ∨ b = 3)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (xy : x ≠ y) (xz : x ≠ z)
    (e : c x y ≠ 2) (eq : c x z = c x y) (yz : y ≠ z) : c y z ≠ c x y := by
  intro a
  have K : ![3,b,k] (c x y) = 3 := by
    by_cases l : c x y = 0
    · rw [l]; rfl
    have p := fin3_eq_one _ l e
    rcases hb with rfl|rfl
    · exact (no_blue sym ok hx hy xy p).elim
    · rw [p]; rfl
  have sub : ({y,z} : Finset V) ⊆ nbhd c S (c x y) x := by
    exact insert_subset (mem_filter.mpr ⟨hy,xy,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz,xz,eq⟩))
  have H : ∀ u ∈ ({y,z} : Finset V), ∀ v ∈ ({y,z} : Finset V), u ≠ v → c u v = c x y := by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl) _ (rfl|rfl) h
    · exact (h rfl).elim
    · exact a
    · exact (sym _ _).trans a
    · exact (h rfl).elim
  obtain ⟨n,h⟩ := extend sym sub H
  refine ok _ _ (insert_subset hx (sub.trans (filter_subset _ _))) ?_ h
  rw [n,card_pair_eq_two_iff.mpr yz,K]

theorem twin (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,b,k]) (hb : b = 2 ∨ b = 3)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (p : Match c x y z) :
    c y z ≠ c x y ∧ b ≠ 2 := by
  have l := mono sym ok hb hx hy hz p.1.1 p.2.1.1 p.1.2 p.2.1.2 p.2.2.1
  refine ⟨l,?_⟩
  rintro rfl
  have h := no_blue sym ok hx hy p.1.1
  have h' := no_blue sym ok hy hz p.2.2.1
  have zz := p.1.2
  have zx := p.2.2.2
  omega

theorem fan (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,b,k+1]) (hb : b = 2 ∨ b = 3)
    (hx : x ∈ S) (hy : y ∈ S) :
    ∑ z ∈ S, tip c x y z ≤ (loss b k : ℤ) * edge c x y := by
  simp only [tip,sum_boole]
  by_cases empty : (S.filter (Match c x y)).card = 0
  · rw [empty]
    unfold edge
    split <;> simp
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨zs,p⟩ := mem_filter.mp hz
  have bb := (twin sym ok hb hx hy zs p).2
  rw [edge,ite_eq_left p.1,mul_one,loss,ite_eq_right bb]
  suffices (S.filter (Match c x y)).card ≤ k by exact Int.ofNat_le.mpr this
  by_contra! bad
  obtain ⟨T,t,n⟩ := exists_subset_card_eq bad
  apply ok 2 T (t.trans (filter_subset _ _)) n
  intro u hu v hv uv
  obtain ⟨us,pu⟩ := mem_filter.mp (t hu)
  obtain ⟨vs,pv⟩ := mem_filter.mp (t hv)
  have r := (twin sym ok hb hx hy us pu).1
  have s := (twin sym ok hb hx hy vs pv).1
  have h := pu.1.2
  have h' := pu.2.2.2
  have h'' := pv.2.2.2
  have ex : c x v = c x u := pv.2.1.2.trans pu.2.1.2.symm
  have ey : c y v = c y u := by omega
  have m := mono sym ok hb hx us vs pu.2.1.1 pv.2.1.1 (by rw [pu.2.1.2]; exact h) ex uv
  have g := mono sym ok hb hy us vs pu.2.2.1 pv.2.2.1 h' ey uv
  rw [pu.2.1.2] at m
  omega

end LeapsInBounds.Proofs.JointDegree
