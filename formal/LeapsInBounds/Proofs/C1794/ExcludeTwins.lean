module
public import LeapsInBounds.Proofs.C1794.Four
@[expose] public section
namespace C1794
open Finset Terminal

theorem not_fixed {A B : Traces} {g : Trace} {r : Pos}
    (m : g ∈ doubles A B r) (out : r ∉ tail4) : ¬ pinned A B g := by
  intro pin
  obtain ⟨i,_,hi⟩ := mem_image.mp pin.1
  have mem := (mem_filter.mp ((mem_filter.mp m).2 (in_group.mpr hi))).2
  exact out (pin.2 i hi ▸ mem)

namespace Layout
variable {A B : Traces} (h : Layout A B)
include h

theorem filtered {g k : Trace} {r : Pos} (pin : pinned A B k)
    (m : g ∈ doubles A B r) (out : r ∉ tail4) :
    ∃ t ∈ twoList r, Represents A B g t := by
  obtain ⟨t,mem,rep⟩ := h.get_tile m (not_fixed m out)
  obtain ⟨i,ai,bi⟩ := rep.left
  have ne : A i ≠ k := by
    rw [ai]
    intro eq
    exact not_fixed m out (eq.symm ▸ pin)
  refine ⟨t,List.mem_filter.mpr ⟨mem,?_⟩,rep⟩
  change decide ((t.1 ∩ tail4).card = 2) = true
  rw [← bi]
  exact decide_eq_true (h.hits_two pin i ne)

theorem all_split (free : ∀ g, ¬ pinned A B g) : False := by
  obtain ⟨ga,ma⟩ := h.one_full 0
  obtain ⟨gb,mb⟩ := h.one_full 1
  obtain ⟨gc,mc⟩ := h.one_full 2
  obtain ⟨gd,md⟩ := h.one_full 3
  obtain ⟨ge,me⟩ := h.one_full 4
  obtain ⟨gf,mf⟩ := h.one_full 5
  obtain ⟨a,la,ua⟩ := h.get_tile ma (free _)
  obtain ⟨b,lb,ub⟩ := h.get_tile mb (free _)
  obtain ⟨c,lc,uc⟩ := h.get_tile mc (free _)
  obtain ⟨d,ld,ud⟩ := h.get_tile md (free _)
  obtain ⟨e,le,ue⟩ := h.get_tile me (free _)
  obtain ⟨f,lf,uf⟩ := h.get_tile mf (free _)
  have ab : ga ≠ gb := fun eq => (by decide : (0 : Pos) ≠ 1)
    (h.full_unique ma (eq.symm ▸ mb) (free _))
  have ac : ga ≠ gc := fun eq => (by decide : (0 : Pos) ≠ 2)
    (h.full_unique ma (eq.symm ▸ mc) (free _))
  have ad : ga ≠ gd := fun eq => (by decide : (0 : Pos) ≠ 3)
    (h.full_unique ma (eq.symm ▸ md) (free _))
  have ae : ga ≠ ge := fun eq => (by decide : (0 : Pos) ≠ 4)
    (h.full_unique ma (eq.symm ▸ me) (free _))
  have af : ga ≠ gf := fun eq => (by decide : (0 : Pos) ≠ 5)
    (h.full_unique ma (eq.symm ▸ mf) (free _))
  have bc : gb ≠ gc := fun eq => (by decide : (1 : Pos) ≠ 2)
    (h.full_unique mb (eq.symm ▸ mc) (free _))
  have bd : gb ≠ gd := fun eq => (by decide : (1 : Pos) ≠ 3)
    (h.full_unique mb (eq.symm ▸ md) (free _))
  have be : gb ≠ ge := fun eq => (by decide : (1 : Pos) ≠ 4)
    (h.full_unique mb (eq.symm ▸ me) (free _))
  have bf : gb ≠ gf := fun eq => (by decide : (1 : Pos) ≠ 5)
    (h.full_unique mb (eq.symm ▸ mf) (free _))
  have cd : gc ≠ gd := fun eq => (by decide : (2 : Pos) ≠ 3)
    (h.full_unique mc (eq.symm ▸ md) (free _))
  have ce : gc ≠ ge := fun eq => (by decide : (2 : Pos) ≠ 4)
    (h.full_unique mc (eq.symm ▸ me) (free _))
  have cf : gc ≠ gf := fun eq => (by decide : (2 : Pos) ≠ 5)
    (h.full_unique mc (eq.symm ▸ mf) (free _))
  have de : gd ≠ ge := fun eq => (by decide : (3 : Pos) ≠ 4)
    (h.full_unique md (eq.symm ▸ me) (free _))
  have df : gd ≠ gf := fun eq => (by decide : (3 : Pos) ≠ 5)
    (h.full_unique md (eq.symm ▸ mf) (free _))
  have ef : ge ≠ gf := fun eq => (by decide : (4 : Pos) ≠ 5)
    (h.full_unique me (eq.symm ▸ mf) (free _))
  refine Bool.false_ne_true (test6_false.symm.trans ?_)
  unfold test6
  refine List.any_eq_true.mpr ⟨a,la,?_⟩
  refine List.any_eq_true.mpr ⟨b,lb,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · exact h.adj_ok ua ub ab
  refine List.any_eq_true.mpr ⟨c,lc,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · simp only [Bool.and_eq_true_iff]
    exact ⟨h.adj_ok ua uc ac,
      h.adj_ok ub uc bc⟩
  refine List.any_eq_true.mpr ⟨d,ld,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · simp only [partial4,Bool.and_eq_true_iff]
    exact ⟨⟨⟨h.adj_ok ua ud ad,
      h.adj_ok ub ud bd⟩,
      h.adj_ok uc ud cd⟩,
      h.four_ok ua ub uc ud ab ac ad bc bd cd⟩
  refine List.any_eq_true.mpr ⟨e,le,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · simp only [partial5,Bool.and_eq_true_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨h.adj_ok ua ue ae,
      h.adj_ok ub ue be⟩,
      h.adj_ok uc ue ce⟩,
      h.adj_ok ud ue de⟩,
      h.four_ok ua ub uc ue ab ac ae bc be ce⟩,
      h.four_ok ua ub ud ue ab ad ae bd be de⟩,
      h.four_ok ua uc ud ue ac ad ae cd ce de⟩,
      h.four_ok ub uc ud ue bc bd be cd ce de⟩
  refine List.any_eq_true.mpr ⟨f,lf,?_⟩
  simp only [partial6,Bool.and_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.adj_ok ua uf af,
      h.adj_ok ub uf bf⟩,
      h.adj_ok uc uf cf⟩,
      h.adj_ok ud uf df⟩,
      h.adj_ok ue uf ef⟩,
      h.four_ok ua ub uc uf ab ac af bc bf cf⟩,
      h.four_ok ua ub ud uf ab ad af bd bf df⟩,
      h.four_ok ua ub ue uf ab ae af be bf ef⟩,
      h.four_ok ua uc ud uf ac ad af cd cf df⟩,
      h.four_ok ua uc ue uf ac ae af ce cf ef⟩,
      h.four_ok ua ud ue uf ad ae af de df ef⟩,
      h.four_ok ub uc ud uf bc bd bf cd cf df⟩,
      h.four_ok ub uc ue uf bc be bf ce cf ef⟩,
      h.four_ok ub ud ue uf bd be bf de df ef⟩,
      h.four_ok uc ud ue uf cd ce cf de df ef⟩

theorem one_pinned {k : Trace} (pin : pinned A B k) : False := by
  obtain ⟨ga,ma,gb,mb,ab⟩ := one_lt_card.mp (h.two_full pin (r:=0) (by decide))
  obtain ⟨gc,mc,gd,md,cd⟩ := one_lt_card.mp (h.two_full pin (r:=1) (by decide))
  obtain ⟨ge,me⟩ := h.one_full 2
  obtain ⟨a,la,ua⟩ := h.filtered pin ma (by decide)
  obtain ⟨b,lb,ub⟩ := h.filtered pin mb (by decide)
  obtain ⟨c,lc,uc⟩ := h.filtered pin mc (by decide)
  obtain ⟨d,ld,ud⟩ := h.filtered pin md (by decide)
  obtain ⟨e,le,ue⟩ := h.filtered pin me (by decide)
  have ac : ga ≠ gc := fun eq => (by decide : (0 : Pos) ≠ 1)
    (h.full_unique ma (eq.symm ▸ mc) (not_fixed ma (by decide)))
  have ad : ga ≠ gd := fun eq => (by decide : (0 : Pos) ≠ 1)
    (h.full_unique ma (eq.symm ▸ md) (not_fixed ma (by decide)))
  have ae : ga ≠ ge := fun eq => (by decide : (0 : Pos) ≠ 2)
    (h.full_unique ma (eq.symm ▸ me) (not_fixed ma (by decide)))
  have bc : gb ≠ gc := fun eq => (by decide : (0 : Pos) ≠ 1)
    (h.full_unique mb (eq.symm ▸ mc) (not_fixed mb (by decide)))
  have bd : gb ≠ gd := fun eq => (by decide : (0 : Pos) ≠ 1)
    (h.full_unique mb (eq.symm ▸ md) (not_fixed mb (by decide)))
  have be : gb ≠ ge := fun eq => (by decide : (0 : Pos) ≠ 2)
    (h.full_unique mb (eq.symm ▸ me) (not_fixed mb (by decide)))
  have ce : gc ≠ ge := fun eq => (by decide : (1 : Pos) ≠ 2)
    (h.full_unique mc (eq.symm ▸ me) (not_fixed mc (by decide)))
  have de : gd ≠ ge := fun eq => (by decide : (1 : Pos) ≠ 2)
    (h.full_unique md (eq.symm ▸ me) (not_fixed md (by decide)))
  refine Bool.false_ne_true (test5_false.symm.trans ?_)
  unfold test5
  refine List.any_eq_true.mpr ⟨a,la,?_⟩
  refine List.any_eq_true.mpr ⟨b,lb,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · exact h.adj_ok ua ub ab
  refine List.any_eq_true.mpr ⟨c,lc,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · simp only [Bool.and_eq_true_iff]
    exact ⟨h.adj_ok ua uc ac,
      h.adj_ok ub uc bc⟩
  refine List.any_eq_true.mpr ⟨d,ld,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · simp only [partial4,Bool.and_eq_true_iff]
    exact ⟨⟨⟨h.adj_ok ua ud ad,
      h.adj_ok ub ud bd⟩,
      h.adj_ok uc ud cd⟩,
      h.four_ok ua ub uc ud ab ac ad bc bd cd⟩
  refine List.any_eq_true.mpr ⟨e,le,?_⟩
  simp only [partial5,Bool.and_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨h.adj_ok ua ue ae,
      h.adj_ok ub ue be⟩,
      h.adj_ok uc ue ce⟩,
      h.adj_ok ud ue de⟩,
      h.four_ok ua ub uc ue ab ac ae bc be ce⟩,
      h.four_ok ua ub ud ue ab ad ae bd be de⟩,
      h.four_ok ua uc ud ue ac ad ae cd ce de⟩,
      h.four_ok ub uc ud ue bc bd be cd ce de⟩

theorem impossible : False := by
  by_cases ex : ∃ g, pinned A B g
  · obtain ⟨g,hg⟩ := ex
    exact h.one_pinned hg
  exact h.all_split fun g m => ex ⟨g,m⟩

end Layout

theorem Link.five_required {S : Matrix} (h : Link S) (many : 11 ≤ (singles S).card) :
    ∃ i j, multL S i j = 5 := by
  by_contra no
  obtain ⟨x,y,xy,tw⟩ := h.five_or_twins.resolve_left no
  obtain ⟨A,B,layout⟩ := split_twins h many xy tw (fun i j n => no ⟨i,j,n⟩)
  exact layout.impossible

end C1794
