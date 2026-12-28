module
public import LeapsInBounds.Proofs.C1584.Certificates

/-! Complete search on a fixed order of the tags. A surviving assignment
keeps a member in each of the domains at every level. -/
@[expose] public section
namespace C1584.Scan
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

def allows (i d : Item) := i.1 = d.1 ∧ d.2.testBit i.2 = true

theorem noEmpty {xs ds : List Item} (h : List.Forall₂ allows xs ds) :
    (ds.any fun d => d.2 == 0) = false := by
  induction h with
  | nil => rfl
  | @cons i d xs ds a _ ih =>
    have ne : d.2 ≠ 0 := by
      intro z
      have bad := a.2
      simp [z] at bad
    simp [ih,ne]

theorem strengthen {α β : Type} {R S : α → β → Prop} {xs : List α} {ds : List β}
    (h : List.Forall₂ R xs ds)
    (f : ∀ i ∈ xs, ∀ d, R i d → S i d) : List.Forall₂ S xs ds := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    exact .cons (f _ (by simp) _ a) (ih (fun i hi => f i (List.mem_cons_of_mem _ hi)))

structure Legal (u xs : List Item) : Prop where
  ht : ∀ i ∈ xs, sizeOK i
  balance : rows (u ++ xs)
  pair : xs.Pairwise couple
  cover : ∀ j ∈ u ++ xs, ∀ i ∈ u ++ xs, ∀ k ∈ u ++ xs, triple j i k
  order : ordered u xs

theorem advance {u xs : List Item} {i : Item} (h : Legal u (i::xs)) :
    Legal (i::u) xs := by
  have perm : (u ++ i::xs).Perm ((i::u) ++ xs) := List.perm_middle
  refine ⟨fun j hj => h.ht _ (List.mem_cons_of_mem i hj),?_,
    (List.pairwise_cons.mp h.pair).2,?_,(show ascending u i.2 ∧ ordered (i::u) xs from h.order).2⟩
  · intro n hn
    rw [← (perm.filter _).length_eq]
    exact h.balance n hn
  · intro j hj k hk l hl
    exact h.cover _ (perm.mem_iff.mpr hj) _ (perm.mem_iff.mpr hk) _ (perm.mem_iff.mpr hl)

theorem survives (n : ℕ) {u xs ds : List Item} (h : Legal u xs)
    (sm : supply xs < 16) (a : List.Forall₂ allows xs ds) :
    dead n u (supply xs) ds = false := by
  induction n generalizing u xs ds with
  | zero => rfl
  | succ n ih =>
    cases a with
    | nil => rfl
    | @cons i d xs ds matchHead matchTail =>
      obtain ⟨t,mask⟩ := d
      have tt : i.1 = t := matchHead.1
      subst t
      have bi := (h.ht i (by simp)).1
      have ord := (show ascending u i.2 ∧ ordered (i::u) xs from h.order).1
      have remain : supply (i::xs) = extra i.1 i.2 + supply xs := by
        simp [supply]
      have small : supply xs < 16 := by omega
      have next := advance h
      have valid : List.Forall₂ allows xs
          (ds.map (restrict u i (supply xs) (room (i::u) ds.length))) := by
        rw [← matchTail.length_eq,List.forall₂_map_right_iff]
        apply strengthen matchTail
        intro x hx d hd
        obtain ⟨t,v⟩ := d
        have eq : x.1 = t := hd.1
        subst t
        refine ⟨rfl,preserve next.balance hx (next.ht _ hx) ((List.pairwise_cons.mp h.pair).1 x hx)
          ?_ bi small _ hd.2⟩
        intro j hj
        exact h.cover _ (List.mem_append_left _ hj) _ (List.mem_append_right _ (by simp))
          _ (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      have take : i.2 ∈ choices 256 (mask &&& ties u) := by
        have bit : mask.testBit i.2 = true := matchHead.2
        have lim : ties u < 2^256 := by
          unfold ties
          generalize List.range 7 = ns
          induction ns with
          | nil => exact (show 2^256-1 < (2:ℕ)^256 by decide)
          | cons k ks hk =>
            rw [List.foldr_cons]
            split
            · exact Nat.lt_of_le_of_lt Nat.and_le_left hk
            · exact hk
        apply choicesMem _ (Nat.lt_of_le_of_lt Nat.and_le_right lim)
        simp only [Nat.testBit_and,bit,tiesAllowed bi ord,Bool.and_self]
      rw [dead]
      apply Bool.eq_false_iff.mpr
      intro ok
      have bad := List.all_eq_true.mp ok i.2 take
      have eq : supply (i::xs) - extra i.1 i.2 = supply xs := by omega
      simp only [eq] at bad
      have rest := ih next small valid
      have pair : (i.1,i.2) = i := rfl
      simp only [pair,noEmpty valid,rest] at bad
      contradiction

theorem viable {xs : List Item} (h : Legal [] xs)
    (eq : budget (xs.map Prod.fst) = supply xs) : blocked (xs.map Prod.fst) = false := by
  have sm : supply xs < 16 := by rw [← eq,budget]; omega
  rw [blocked,eq]
  apply survives _ h sm
  rw [List.map_map,List.forall₂_map_right_iff]
  have refl : List.Forall₂ Eq xs xs := by
    clear h eq sm
    induction xs with
    | nil => exact .nil
    | cons i is ih => exact .cons rfl ih
  apply strengthen refl
  intro i hi j e
  subst j
  exact ⟨rfl,available (h.ht _ hi) (flexible hi) sm⟩

end C1584.Scan
