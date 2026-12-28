module
public import LeapsInBounds.Proofs.C1584.Arrange

/-! Exhaust the possible permutations on the four or five common rows.
A permutation may be discarded only when the projected column multisets differ. -/
@[expose] public section
namespace C1584.Packed
open Finset LeapsInBounds.Proofs.CoveringDesignSeven
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def profile (k : Key) (p : List I) := ((forms k).headD []).map (view p)

def symmetries : Key → List (List I)
  | 0 => [[0,1,2,3],[0,2,1,3]]
  | 1 => [[0,1,2,3,4],[0,2,1,4,3]]
  | 2 => [[0,1,2,3]]
  | 3 => [[0,1,2,3],[1,0,2,3]]

theorem sameProfile : ∀ k : Key, ∀ p ∈ reorder (front k).length (front k),
    ∀ w ∈ forms k, w.map (view p) = profile k p := by decide +kernel

theorem matchProfile : ∀ k l : Key, ∀ p ∈ reorder (front l).length (front l),
    (profile k (front k)).Perm (profile l p) → k = l ∧ p ∈ symmetries k := by decide +kernel

def combos (k : Key) : List (List Joint) :=
  (forms k).flatMap fun w => (symmetries k).flatMap fun q =>
    (forms k).flatMap fun v => join (front k) q w v

theorem allCombos {x y z : Label} {X : Design} {k l : Key} {r s : I → Block}
    {w v : List ℕ} (h : Heavy x y z X k r w) (g : Heavy x z y X l s v) :
    ∃ t ∈ combos k, (area x y z).val.map (fun i => (code r i,code s i)) = ↑t := by
  obtain ⟨q,hq,e⟩ := aligned h g
  have a := codeForm h
  have b := codeForm g
  have eq : area x z y = area x y z := by ext; simp [area,field]; tauto
  rw [eq] at b
  have pv : (profile k (front k)).Perm (profile l q) := by
    rw [← sameProfile k _ (memReorder (.refl _)) w h.form,← sameProfile l q hq v g.form,
      ← Multiset.coe_eq_coe,← Multiset.map_coe,← Multiset.map_coe,← a,← b,
      Multiset.map_map,Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => e i
  obtain ⟨rfl,mem⟩ := matchProfile k l q hq pv
  obtain ⟨t,ht,ht'⟩ := joinComplete _ _ e a b
  exact ⟨t,List.mem_flatMap.mpr ⟨w,h.form,List.mem_flatMap.mpr ⟨q,mem,
    List.mem_flatMap.mpr ⟨v,g.form,ht⟩⟩⟩,ht'⟩

end C1584.Packed
