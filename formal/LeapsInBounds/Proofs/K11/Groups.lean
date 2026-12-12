module

public import LeapsInBounds.Proofs.K11.GroupBound

@[expose] public section

namespace Kissing11Field

/-- Signed images taken from a single seed. -/
structure SignGroup where
  seed : Row
  masks : List Nat

def members (g : SignGroup) : List Row := g.masks.map (signRow g.seed)

/-- Test each unordered pair of list positions once, in its list order. -/
def pairsGood {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | a :: xs => xs.all (p a) && pairsGood p xs

private theorem pairsGood_sound {α : Type} (p : α → α → Bool) (xs : List α)
    (h : pairsGood p xs = true) : xs.Pairwise (fun a b => p a b = true) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    simp only [pairsGood, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨h.1, ih h.2⟩

def within (g : SignGroup) : Bool :=
  let rows := members g
  rows.all valid && pairsGood fits rows

def across (g h : SignGroup) : Bool :=
  headOK g.seed && headOK h.seed &&
    fits g.seed h.seed && fits g.seed (signRow h.seed 256)

def groupsGood (gs : List SignGroup) : Bool :=
  gs.all within && pairsGood across gs

/-- Check just the contribution of the first group when appending the verified tail. -/
def groupStep (g : SignGroup) (gs : List SignGroup) : Bool :=
  within g && gs.all (across g)

theorem groupsGood_cons (g : SignGroup) (gs : List SignGroup)
    (here : groupStep g gs = true) (tail : groupsGood gs = true) :
    groupsGood (g :: gs) = true := by
  simp only [groupStep, Bool.and_eq_true] at here
  simp only [groupsGood, Bool.and_eq_true] at tail
  simp only [groupsGood, List.all_cons, pairsGood, Bool.and_eq_true]
  exact ⟨⟨here.1, tail.1⟩, here.2, tail.2⟩

private theorem across_sound (g h : SignGroup) (checked : across g h = true) :
    ∀ x ∈ members g, ∀ y ∈ members h, fits x y = true := by
  simp only [across, Bool.and_eq_true] at checked
  rcases checked with ⟨⟨⟨hg, hh⟩, hp⟩, hn⟩
  intro x hx y hy
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hy
  exact cross_sound g.seed h.seed hg hh hp hn m n

/-- A passing group certificate supplies one actual unit center for every listed mask. -/
theorem of_groups (gs : List SignGroup) (h : groupsGood gs = true) :
    LeapsInBounds.KissingNumber.LowerBound 11 (gs.flatMap members).length := by
  simp only [groupsGood, Bool.and_eq_true, List.all_eq_true] at h
  have good (g : SignGroup) (mem : g ∈ gs) :
      (members g).all valid = true ∧ pairsGood fits (members g) = true := by
    simpa only [within, Bool.and_eq_true] using h.1 g mem
  have pair : (gs.flatMap members).Pairwise (fun a b => fits a b = true) := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun g mem => pairsGood_sound fits _ (good g mem).2, ?_⟩
    exact (pairsGood_sound across gs h.2).imp (fun {a b} => across_sound a b)
  apply of_rows (fun i => (gs.flatMap members)[i.val])
  · intro i
    obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp (List.getElem_mem i.isLt)
    exact List.all_eq_true.mp (good g hg).1 _ hm
  · intro i j hij
    rcases lt_or_gt_of_ne hij with lt | gt
    · exact pair.rel_getElem_of_lt i.isLt j.isLt lt
    · apply (fits_iff _ _).mpr
      simpa only [mul_comm] using
        (fits_iff _ _).mp (pair.rel_getElem_of_lt j.isLt i.isLt gt)

end Kissing11Field
