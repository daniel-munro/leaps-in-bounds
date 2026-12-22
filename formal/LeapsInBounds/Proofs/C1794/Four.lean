module
public import LeapsInBounds.Proofs.C1794.Tiles

/-! A failed triple test forces a common front position.
Two failures among four groups would require four groups at that position. -/
@[expose] public section
namespace C1794
open Finset Terminal

theorem three_true : ∀ a b c d : Bool, (a = false → b = false → False) →
    (a = false → c = false → False) → (a = false → d = false → False) →
    (b = false → c = false → False) → (b = false → d = false → False) →
    (c = false → d = false → False) → three a b c d = true := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [three]

theorem Frame.share_one {A : Traces} (h : Frame A) {g k : Trace}
    (u : g ∈ groups A) (v : k ∈ groups A) (ne : g ≠ k)
    {r s : Pos} (rg : r ∈ g) (rk : r ∈ k) (sg : s ∈ g) (sk : s ∈ k) : r = s := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  obtain ⟨j,_,rfl⟩ := mem_image.mp v
  have n := h.meet_formula i j
  rw [ite_eq_right ne.symm] at n
  exact card_le_one.mp n.le r (mem_inter.mpr ⟨rg,rk⟩) s (mem_inter.mpr ⟨sg,sk⟩)

theorem Layout.four_ok {A B : Traces} (h : Layout A B)
    {a b c d : Tile} {ga gb gc gd : Trace}
    (ua : Represents A B ga a) (ub : Represents A B gb b)
    (uc : Represents A B gc c) (ud : Represents A B gd d)
    (ab : ga ≠ gb) (ac : ga ≠ gc) (ad : ga ≠ gd)
    (bc : gb ≠ gc) (bd : gb ≠ gd) (cd : gc ≠ gd) : four a b c d = true := by
  have no (r : Pos) (ra : r ∈ ga) (rb : r ∈ gb) (rc : r ∈ gc) (rd : r ∈ gd) : False := by
    have sub : ({ga,gb,gc,gd} : Finset Trace) ⊆ (groups A).filter (fun g => r ∈ g) := by
      rw [insert_subset_iff,insert_subset_iff,insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨ua.mem,ra⟩,mem_filter.mpr ⟨ub.mem,rb⟩,
        mem_filter.mpr ⟨uc.mem,rc⟩,mem_filter.mpr ⟨ud.mem,rd⟩⟩
    have sz : ({ga,gb,gc,gd} : Finset Trace).card = 4 :=
      card_eq_four.mpr ⟨ga,gb,gc,gd,ab,ac,ad,bc,bd,cd,rfl⟩
    have m := card_le_card sub
    rw [h.frame.at_row,sz] at m
    exact (by decide : ¬(4:ℕ) ≤ 3) m
  apply three_true
  · intro m n
    obtain ⟨r,ur⟩ := h.back_bad ua ub uc ab ac bc m
    simp only [mem_inter] at ur
    obtain ⟨⟨ra,rb⟩,rc⟩ := ur
    obtain ⟨s,us⟩ := h.back_bad ua ub ud ab ad bd n
    simp only [mem_inter] at us
    obtain ⟨⟨sa,sb⟩,sd⟩ := us
    have eq := h.frame.share_one ua.mem ub.mem ab ra rb sa sb
    subst s
    exact no r ra rb rc sd
  · intro m n
    obtain ⟨r,ur⟩ := h.back_bad ua ub uc ab ac bc m
    simp only [mem_inter] at ur
    obtain ⟨⟨ra,rb⟩,rc⟩ := ur
    obtain ⟨s,us⟩ := h.back_bad ua uc ud ac ad cd n
    simp only [mem_inter] at us
    obtain ⟨⟨sa,sc⟩,sd⟩ := us
    have eq := h.frame.share_one ua.mem uc.mem ac ra rc sa sc
    subst s
    exact no r ra rb rc sd
  · intro m n
    obtain ⟨r,ur⟩ := h.back_bad ua ub uc ab ac bc m
    simp only [mem_inter] at ur
    obtain ⟨⟨ra,rb⟩,rc⟩ := ur
    obtain ⟨s,us⟩ := h.back_bad ub uc ud bc bd cd n
    simp only [mem_inter] at us
    obtain ⟨⟨sb,sc⟩,sd⟩ := us
    have eq := h.frame.share_one ub.mem uc.mem bc rb rc sb sc
    subst s
    exact no r ra rb rc sd
  · intro m n
    obtain ⟨r,ur⟩ := h.back_bad ua ub ud ab ad bd m
    simp only [mem_inter] at ur
    obtain ⟨⟨ra,rb⟩,rd⟩ := ur
    obtain ⟨s,us⟩ := h.back_bad ua uc ud ac ad cd n
    simp only [mem_inter] at us
    obtain ⟨⟨sa,sc⟩,sd⟩ := us
    have eq := h.frame.share_one ua.mem ud.mem ad ra rd sa sd
    subst s
    exact no r ra rb sc rd
  · intro m n
    obtain ⟨r,ur⟩ := h.back_bad ua ub ud ab ad bd m
    simp only [mem_inter] at ur
    obtain ⟨⟨ra,rb⟩,rd⟩ := ur
    obtain ⟨s,us⟩ := h.back_bad ub uc ud bc bd cd n
    simp only [mem_inter] at us
    obtain ⟨⟨sb,sc⟩,sd⟩ := us
    have eq := h.frame.share_one ub.mem ud.mem bd rb rd sb sd
    subst s
    exact no r ra rb sc rd
  · intro m n
    obtain ⟨r,ur⟩ := h.back_bad ua uc ud ac ad cd m
    simp only [mem_inter] at ur
    obtain ⟨⟨ra,rc⟩,rd⟩ := ur
    obtain ⟨s,us⟩ := h.back_bad ub uc ud bc bd cd n
    simp only [mem_inter] at us
    obtain ⟨⟨sb,sc⟩,sd⟩ := us
    have eq := h.frame.share_one uc.mem ud.mem cd rc rd sc sd
    subst s
    exact no r ra sb rc rd

end C1794
