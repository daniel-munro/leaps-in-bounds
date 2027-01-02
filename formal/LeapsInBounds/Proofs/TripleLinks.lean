import LeapsInBounds.Proofs.CoveringDesignCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

abbrev Point := Fin 13
abbrev Block := Finset Point
abbrev Family := Finset Block

def Cover (B : Family) := IsCovering 13 5 3 B
def tight (B : Family) (x : Point) := deg B x = 12
def high (B : Family) := univ.filter (fun x : Point => 13 ≤ deg B x)
def other (x : Point) := univ.erase x
def both (B : Family) (x y : Point) := rows (rows B x) y
def n3 (B : Family) (x y z : Point) := deg (both B x y) z
def share (x : Point) (U V : Block) := ((other x ∩ U) ∩ V).card

variable {B : Family} {x y z a b : Point} {U V : Block}

@[simp] theorem mem_other : a ∈ other x ↔ a ≠ x := by simp [other]
@[simp] theorem card_other (x : Point) : (other x).card = 12 := by simp [other]
@[simp] theorem mem_both : U ∈ both B x y ↔ U ∈ B ∧ x ∈ U ∧ y ∈ U := by
  simp [both,and_assoc]
theorem p4 (h : Cover B) : Pairs B 4 := pairs_three h (by decide)
theorem r12 (h : Cover B) (x : Point) : 12 ≤ deg B x := point_min h (p4 h) (by decide) x
theorem not_high (h : Cover B) : x ∉ high B ↔ tight B x := by
  have d := r12 h x
  simp only [high,tight,mem_filter,mem_univ,true_and]
  omega

theorem at_tight (h : Cover B) (tx : tight B x) (e : y ≠ x) :
    mult B x y = 4 := by
  have l := p4 h x y e
  have u := pair_max h (p4 h) e
  unfold tight at tx
  omega

theorem card_both (h : Cover B) (tx : tight B x) (e : y ≠ x) :
    (both B x y).card = 4 := at_tight h tx e

theorem triple_pos (h : Cover B) (e : y ≠ x) (zx : z ≠ x) (zy : z ≠ y) :
    1 ≤ n3 B x y z := by
  obtain ⟨U,hu,s⟩ := h.2 {z,y,x} (by
    rw [card_insert_of_notMem (by simp [zy,zx]),card_pair_eq_two_iff.mpr e])
  exact card_pos.mpr ⟨U,mem_rows.mpr ⟨mem_both.mpr ⟨hu,s (by simp),s (by simp)⟩,s (by simp)⟩⟩

theorem n3_left (B : Family) (x y z : Point) : n3 B x y z = n3 B y x z :=
  congrArg (fun A => deg A z) (swap B x y)
theorem n3_right (B : Family) (x y z : Point) : n3 B x y z = n3 B x z y :=
  CoveringDesignCounts.symm (rows B x) y z

theorem load (h : Cover B) (tx : tight B x) (e : y ≠ x) :
    ∑ z ∈ (other x).erase y, n3 B x y z = 12 := by
  unfold n3
  rw [sum_deg, sum_const_nat (m := 3) (by
    intro U hu
    obtain ⟨b,p,q⟩ := mem_both.mp hu
    rw [show (other x).erase y ∩ U = (U.erase x).erase y by ext; simp,
      card_erase_of_mem (mem_erase.mpr ⟨e,q⟩),card_erase_of_mem p,h.1 U b]),
    card_both h tx e]

/-- The four blocks containing a tight point x and y have twelve slots
    for the other eleven points. Exactly one point occurs twice. -/
theorem mate (h : Cover B) (tx : tight B x) (e : y ≠ x) :
    ∃ z : Point, z ≠ x ∧ z ≠ y ∧ n3 B x y z = 2 ∧
      ∀ u, u ≠ x → u ≠ y → u ≠ z → n3 B x y u = 1 := by
  let L := (other x).erase y
  have eq : ∑ u ∈ L, n3 B x y u = 12 := load h tx e
  have c : L.card = 11 := by
    rw [show L = _ from rfl, card_erase_of_mem (mem_other.mpr e),card_other]
  have pos : ∀ u ∈ L, 1 ≤ n3 B x y u := by
    intro u hu
    obtain ⟨uy,ux⟩ := mem_erase.mp hu
    exact triple_pos h e (mem_other.mp ux) uy
  have ex : ∃ z ∈ L, 2 ≤ n3 B x y z := by
    by_contra! bad
    have r := sum_le_sum (fun u hu => show n3 B x y u ≤ 1 from Nat.le_of_lt_succ (bad u hu))
    rw [eq,sum_const,Nat.nsmul_eq_mul,c] at r
    omega
  obtain ⟨z,hz,q⟩ := ex
  have card : (L.erase z).card = 10 := by rw [card_erase_of_mem hz,c]
  rw [← sum_erase_add L _ hz] at eq
  have lower : ∀ u ∈ L.erase z, 1 ≤ n3 B x y u :=
    fun u hu => pos u (mem_erase.mp hu).2
  have t := sum_le_sum lower
  rw [sum_const,Nat.nsmul_eq_mul,card] at t
  obtain ⟨zy,zx⟩ := mem_erase.mp hz
  refine ⟨z,mem_other.mp zx,zy,by omega,?_⟩
  intro u ux uy uz
  have hu : u ∈ L.erase z := mem_erase.mpr ⟨uz,mem_erase.mpr ⟨uy,mem_other.mpr ux⟩⟩
  have p := point_upper lower hu
  have r := lower u hu
  omega

theorem unique (h : Cover B) (tx : tight B x) (e : y ≠ x)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (pa : 2 ≤ n3 B x y a) (pb : 2 ≤ n3 B x y b) : a = b := by
  obtain ⟨z,_,_,_,q⟩ := mate h tx e
  have az : a = z := by by_contra ne; have := q a ax ay ne; omega
  have bz : b = z := by by_contra ne; have := q b bx by' ne; omega
  exact az.trans bz.symm

theorem repeated (hu : U ∈ B) (hv : V ∈ B) (ne : U ≠ V)
    (p : x ∈ U) (q : x ∈ V) (r : y ∈ U) (s : y ∈ V) (l : z ∈ U) (m : z ∈ V) :
    2 ≤ n3 B x y z := by
  have sub : ({U,V} : Family) ⊆ rows (both B x y) z :=
    insert_subset (mem_rows.mpr ⟨mem_both.mpr ⟨hu,p,r⟩,l⟩)
      (singleton_subset_iff.mpr (mem_rows.mpr ⟨mem_both.mpr ⟨hv,q,s⟩,m⟩))
  exact (card_pair_eq_two_iff.mpr ne).symm.le.trans (card_le_card sub)

theorem block_size (h : Cover B) (hu : U ∈ rows B x) : (other x ∩ U).card = 4 := by
  obtain ⟨u,p⟩ := mem_rows.mp hu
  rw [show other x ∩ U = U.erase x by ext; simp,card_erase_of_mem p,h.1 _ u]

theorem one_moment (h : Cover B) (tx : tight B x) (hu : U ∈ rows B x) :
    ∑ V ∈ rows B x, share x U V = 16 := by
  have p : ∀ y ∈ other x ∩ U, deg (rows B x) y = 4 :=
    fun y hy => at_tight h tx (mem_other.mp (mem_inter.mp hy).1)
  unfold share
  rw [← sum_deg, sum_const_nat p,block_size h hu]

theorem second_link (h : Cover B) (tx : tight B x) (e : y ≠ x) :
    ∑ z ∈ other x, n3 B x y z * n3 B x y z = 30 := by
  have hy := mem_other.mpr e
  obtain ⟨z,zx,zy,p,q⟩ := mate h tx e
  have hz : z ∈ (other x).erase y := mem_erase.mpr ⟨zy,mem_other.mpr zx⟩
  have same : n3 B x y y = 4 := by
    have eq : rows (both B x y) y = both B x y := by ext; simp [and_assoc]
    rw [n3,deg,eq,card_both h tx e]
  have rest : ∀ u ∈ ((other x).erase y).erase z, n3 B x y u * n3 B x y u = 1 := by
    intro u hu
    simp only [mem_erase,mem_other] at hu
    rw [q u hu.2.2 hu.2.1 hu.1]
  rw [← sum_erase_add _ _ hy, ← sum_erase_add _ _ hz, sum_const_nat rest,
    card_erase_of_mem hz,card_erase_of_mem hy,card_other,p,same]

theorem exchange (L : Family) (X : Block) (f : Block → Point → ℕ) :
    ∑ U ∈ L, ∑ y ∈ X ∩ U, f U y = ∑ y ∈ X, ∑ U ∈ rows L y, f U y := by
  simp only [rows,← filter_mem_eq_inter, sum_filter]
  exact sum_comm

/-- The sum of squares of all block intersections equals the sum
    of squares of the pair multiplicities in the link. -/
theorem dual (B : Family) (x : Point) :
    (∑ U ∈ rows B x, ∑ V ∈ rows B x, share x U V * share x U V) =
      ∑ y ∈ other x, ∑ z ∈ other x, n3 B x y z * n3 B x y z := by
  let L := rows B x
  let X := other x
  have first (U : Block) :
      (∑ V ∈ L, share x U V * share x U V) =
      ∑ y ∈ X ∩ U, ∑ z ∈ X ∩ U, n3 B x y z := by
    have t := exchange L (X ∩ U) (fun V _ => share x U V)
    simp only [sum_const,Nat.nsmul_eq_mul] at t
    refine t.trans (sum_congr rfl ?_)
    intro y _
    exact (sum_deg (both B x y) (X ∩ U)).symm
  have a := sum_congr (rfl : L = L) (fun U _ => first U)
  refine a.trans ?_
  rw [exchange]
  apply sum_congr rfl
  intro y _
  rw [exchange]
  exact sum_congr rfl fun z _ => by rw [sum_const,Nat.nsmul_eq_mul]; rfl

theorem squares (h : Cover B) (tx : tight B x) :
    ∑ U ∈ rows B x, ∑ V ∈ rows B x, share x U V * share x U V = 360 := by
  rw [dual, sum_const_nat (fun y hy => second_link h tx (mem_other.mp hy)),card_other]

theorem diagonal (h : Cover B) (hu : U ∈ rows B x) : share x U U = 4 := by
  rw [share,inter_eq_left.mpr inter_subset_right,block_size h hu]

theorem apart (h : Cover B) (tx : tight B x) (hu : U ∈ rows B x) :
    ((rows B x).erase U).card = 11 ∧
    ∑ V ∈ (rows B x).erase U, share x U V = 12 := by
  have q := one_moment h tx hu
  rw [← sum_erase_add _ _ hu,diagonal h hu] at q
  change (rows B x).card = 12 at tx
  rw [card_erase_of_mem hu,tx]
  exact ⟨rfl,Nat.add_right_cancel (show _ + 4 = 12 + 4 from q)⟩

theorem poly (r : ℕ) : 3*r ≤ r*r+2 := by
  by_cases h : r = 0
  · simp [h]
  by_cases p : r = 1
  · simp [p]
  nlinarith [show 2 ≤ r by omega]

theorem min_row (h : Cover B) (tx : tight B x) (hu : U ∈ rows B x) :
    30 ≤ ∑ V ∈ rows B x, share x U V * share x U V := by
  obtain ⟨cl,sl⟩ := apart h tx hu
  have a := sum_le_sum (s := (rows B x).erase U) fun V _ => poly (share x U V)
  rw [← mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,cl,sl] at a
  rw [← sum_erase_add _ _ hu,diagonal h hu]
  linarith only [a]

theorem max_row (h : Cover B) (tx : tight B x) (hu : U ∈ rows B x) :
    ∑ V ∈ rows B x, share x U V * share x U V ≤ 30 := by
  have q := point_upper (fun _ hv => min_row h tx hv) hu
  rw [squares h tx, show (rows B x).card = 12 from tx] at q
  omega

/-- Two blocks through a tight point meet in at least one further point. -/
theorem meet (h : Cover B) (tx : tight B x) (hu : U ∈ rows B x) (hv : V ∈ rows B x) :
    1 ≤ share x U V := by
  by_cases e : V = U
  · rw [e,diagonal h hu]; decide
  have v := mem_erase.mpr ⟨e,hv⟩
  obtain ⟨cl,sl⟩ := apart h tx hu
  have p := max_row h tx hu
  rw [← sum_erase_add _ _ hu,diagonal h hu,← sum_erase_add _ _ v] at p
  rw [← sum_erase_add _ _ v] at sl
  have a := sum_le_sum (s := ((rows B x).erase U).erase V) fun W _ => poly (share x U W)
  rw [← mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_erase_of_mem v,cl] at a
  by_contra! small
  have z : share x U V = 0 := by omega
  rw [z] at p sl
  linarith only [p,sl,a]

end LeapsInBounds.Proofs.TripleLinks
