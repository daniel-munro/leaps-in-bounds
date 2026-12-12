module

public import LeapsInBounds.Proofs.U11.Common

/-!
# Neighborhoods of a matched pair

Each center has five neighbors. Besides the other center and the two common
neighbors (the tips), each has two private neighbors (its side). Three points
lie outside both neighborhoods. Each private neighbor has exactly one contact
among the tips and the opposite side, in addition to its own center.
-/

@[expose] public section
namespace LeapsInBounds.Proofs.U11
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

noncomputable def links (s t : Finset Plane) := ∑ x ∈ s, (near x t).card

theorem flip (s t : Finset Plane) : links s t = links t s := cross_sum s t

theorem links_union {s t : Finset Plane} (d : Disjoint s t) (u : Finset Plane) :
    links (s ∪ t) u = links s u + links t u := sum_union d

theorem lower_links {s t : Finset Plane} {k : ℕ} (h : ∀ x ∈ s, k ≤ (near x t).card) :
    s.card * k ≤ links s t := by
  simpa [links] using Finset.sum_le_sum h

theorem exact_links {s t : Finset Plane} {k : ℕ} (h : ∀ x ∈ s, (near x t).card = k) :
    links s t = s.card * k := by
  unfold links
  rw [sum_congr rfl h]
  simp

noncomputable def tips (s : Finset Plane) (a b : Plane) := near b (near a s)
noncomputable def side (s : Finset Plane) (a b : Plane) :=
  (near a s).erase b \ tips s a b
noncomputable def remote (s : Finset Plane) (a b : Plane) :=
  s \ (near a s ∪ near b s)

variable {s : Finset Plane} {a b x : Plane}

@[simp] theorem mem_tips : x ∈ tips s a b ↔ (x ∈ s ∧ dist a x = 1) ∧ dist b x = 1 := by
  simp [tips]

@[simp] theorem mem_side : x ∈ side s a b ↔
    (x ≠ b ∧ x ∈ s ∧ dist a x = 1) ∧ dist b x ≠ 1 := by
  simp only [side, mem_sdiff, mem_erase, mem_near, mem_tips]
  grind

@[simp] theorem mem_remote : x ∈ remote s a b ↔
    x ∈ s ∧ dist a x ≠ 1 ∧ dist b x ≠ 1 := by
  simp only [remote, mem_sdiff, mem_union, mem_near]
  grind

theorem tips_comm (s : Finset Plane) (a b : Plane) : tips s a b = tips s b a := by
  ext
  simp only [mem_tips]
  grind

theorem remote_comm (s : Finset Plane) (a b : Plane) : remote s a b = remote s b a := by
  unfold remote
  rw [union_comm]

structure Joined (s : Finset Plane) (a b : Plane) : Prop where
  size : s.card = 11
  minimum : ∀ x ∈ s, 4 ≤ (near x s).card
  localBounds : LocalBound s
  left : a ∈ s
  right : b ∈ s
  highLeft : 5 ≤ (near a s).card
  highRight : 5 ≤ (near b s).card
  edge : dist a b = 1
  two : (tips s a b).card = 2

namespace Joined
variable (h : Joined s a b)
include h

theorem swap : Joined s b a :=
  ⟨h.size,h.minimum,h.localBounds,h.right,h.left,h.highRight,h.highLeft,
   (dist_comm _ _).trans h.edge,by rw [tips_comm,h.two]⟩

theorem center : b ∈ near a s := mem_near.mpr ⟨h.right,h.edge⟩

theorem double {x : Plane} (hx : x ∈ s) (hxa : x ≠ a) (he : dist a x ≠ 1) :
    (near x (near a s)).card = 2 :=
  (h.localBounds a h.left h.highLeft).2.2.2 ⟨b,h.center,h.highRight⟩ x hx hxa he

omit h in
theorem disjointTS (s : Finset Plane) (a b : Plane) : Disjoint (tips s a b) (side s a b) :=
  disjoint_left.mpr fun _ hp hu => (mem_side.mp hu).2 (mem_tips.mp hp).2

omit h in
theorem disjointSS (s : Finset Plane) (a b : Plane) : Disjoint (side s a b) (side s b a) :=
  disjoint_left.mpr fun _ hu hv => (mem_side.mp hu).2 (mem_side.mp hv).1.2.2

omit h in
theorem center_out (s : Finset Plane) (a b : Plane) : b ∉ tips s a b ∪ side s a b := by
  simp

theorem partition : near a s = insert b (tips s a b ∪ side s a b) := by
  have hb := h.center
  ext x
  simp only [mem_insert, mem_union, mem_tips, mem_side, mem_near] at *
  grind

theorem side_two : (side s a b).card = 2 := by
  have size := (h.localBounds a h.left h.highLeft).1
  rw [h.partition, card_insert_of_notMem (center_out _ _ _),
      card_union_of_disjoint (disjointTS _ _ _),h.two] at size
  omega

theorem tip_degrees : links (tips s a b) s = 8 := by
  have total := (h.localBounds a h.left h.highLeft).2.2.1
  have b5 := h.highRight
  have p := lower_links (s := tips s a b) (fun x hx => h.minimum x (mem_tips.mp hx).1.1)
  have u := lower_links (s := side s a b) (fun x hx => h.minimum x (mem_side.mp hx).1.2.1)
  rw [h.two] at p
  rw [h.side_two] at u
  rw [h.partition,sum_insert (center_out _ _ _), sum_union (disjointTS _ _ _)] at total
  unfold links at *
  omega

theorem side_degrees : links (side s a b) (tips s a b) + links (side s a b) (side s b a) = 2 := by
  have step (x : Plane) (hx : x ∈ side s a b) :
      (near x (tips s a b)).card + (near x (side s b a)).card = 1 := by
    obtain ⟨⟨xb,xs,ax⟩,bx⟩ := mem_side.mp hx
    have d := h.swap.double xs xb bx
    rw [h.swap.partition,near_insert_card _ _ _ (center_out _ _ _),
        ite_eq_left ((dist_comm _ _).trans ax),near_union _ (disjointTS _ _ _), tips_comm s b a] at d
    omega
  unfold links
  rw [← sum_add_distrib, sum_congr rfl step]
  simp [h.side_two]

theorem remote_size : (remote s a b).card = 3 := by
  have overlap : near a s ∩ near b s = tips s a b := by ext; simp; grind
  have un := card_union_add_card_inter (near a s) (near b s)
  rw [overlap,h.two,(h.localBounds a h.left h.highLeft).1,
      (h.localBounds b h.right h.highRight).1] at un
  have sub := union_subset (near_subset a s) (near_subset b s)
  rw [remote,card_sdiff_of_subset sub,h.size]
  omega

end Joined
end LeapsInBounds.Proofs.U11
