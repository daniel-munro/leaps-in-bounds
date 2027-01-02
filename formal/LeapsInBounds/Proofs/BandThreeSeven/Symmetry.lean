module
public import LeapsInBounds.Proofs.BandThreeSeven.Packed
import all LeapsInBounds.Proofs.MapFoldingEnumeration

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
set_option maxHeartbeats 2000000


/-- Reversal of a cyclic order with its initial cell kept at level zero. -/
def revAt (n i : ℕ) := if i = 0 then 0 else n-i

def mirror (p : List ℕ) := p.map (revAt p.length)

private theorem crossing {n a b c d : ℕ} (x : a < n) (y : b < n) (z : c < n) (w : d < n) :
    crossb (revAt n a) (revAt n b) (revAt n c) (revAt n d) = crossb a b c d := by
  have e (k : ℕ) (h : k<n) : revAt n k = cut n (n-1) (n-1-k) := by
    unfold cut revAt; split_ifs <;> omega
  rw [Bool.eq_iff_iff,crossb_iff,crossb_iff,e _ x,e _ y,e _ z,e _ w,
    cross_cut (by omega) (by omega) (by omega) (by omega) (by omega)]
  have mn (i j : ℕ) (u : i<n) (v : j<n) :
      min (n-1-i) (n-1-j) = n-1-max i j := by omega
  have mx (i j : ℕ) (u : i<n) (v : j<n) :
      max (n-1-i) (n-1-j) = n-1-min i j := by omega
  simp only [Cross,mn _ _ x y,mn _ _ z w,mx _ _ x y,mx _ _ z w]
  exact ⟨fun h => h.elim (fun s => Or.inr (by omega)) (fun s => Or.inl (by omega)),
    fun h => h.elim (fun s => Or.inr (by omega)) (fun s => Or.inl (by omega))⟩

theorem read_mirror (p : List ℕ) (k : ℕ) :
    (mirror p).getD k 0 = revAt p.length (p.getD k 0) := by
  simp only [mirror,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases p[k]? <;> simp [revAt]

theorem ok_rev {p : List ℕ} (pos : 0 < p.length) (h : ∀ x ∈ p, x < p.length)
    (r : Rule) : r.ok (mirror p) = r.ok p := by
  have b (k : ℕ) : p.getD k 0 < p.length := by
    rw [List.getD_eq_getElem?_getD]
    cases e : p[k]? with
    | none => exact pos
    | some x => exact h x (List.mem_of_getElem? e)
  simp only [Rule.ok,read_mirror,crossing (b _) (b _) (b _) (b _)]

theorem push_rev {p : List ℕ} {r : ℕ} (h : ∀ x ∈ p, x < p.length)
    (hr : r ∈ List.range' 1 p.length) :
    addRank (mirror p) (p.length+1-r) = mirror (addRank p r) := by
  have j := List.mem_range'_1.mp hr
  simp only [addRank,mirror,List.map_append,List.map_map,List.length_map,
    List.length_append,List.length_singleton,List.map_cons,List.map_nil]
  refine congrArg₂ (· ++ ·) (List.map_congr_left ?_) ?_
  · intro x hx
    have hx' := h x hx
    simp only [Function.comp_apply]
    by_cases h0 : x=0
    · subst x
      simp [revAt,raiseRank,show ¬r ≤ 0 by omega, show ¬ p.length+1-r ≤ 0 by omega]
    by_cases xs : r ≤ x
    · simp only [revAt,raiseRank,ite_eq_right h0,ite_eq_left xs,
        ite_eq_right (show ¬ p.length+1-r ≤ p.length-x by omega),
        ite_eq_right (show x+1≠0 by omega)]
      omega
    · simp only [revAt,raiseRank,ite_eq_right h0,ite_eq_right xs,
        ite_eq_left (show p.length+1-r ≤ p.length-x by omega)]
      omega
  · simp only [revAt,ite_eq_right (show r ≠ 0 by omega)]

theorem reflect_range (n : ℕ) :
    ((List.range' 1 n).map (fun i => n+1-i)).Perm (List.range' 1 n) := by
  have nod : (List.range' 1 n).Nodup := List.nodup_range' 1 (by decide)
  refine (List.perm_ext_iff_of_nodup ?_ nod).mpr ?_
  · apply nod.map_on
    intro x hx y hy e
    have u := List.mem_range'_1.mp hx
    have v := List.mem_range'_1.mp hy
    omega
  · intro j
    simp only [List.mem_map,List.mem_range'_1]
    constructor
    · rintro ⟨x,hx,rfl⟩;omega
    · intro hj;exact ⟨n+1-j,by omega,by omega⟩

theorem count_mirror (ts : List (List Rule)) (p : List ℕ) (h : ∀ x ∈ p, x < p.length) :
    countInsertions ts (mirror p) = countInsertions ts p := by
  induction ts generalizing p with
  | nil => rfl
  | cons u ts ih =>
    have len : (mirror p).length=p.length := by simp [mirror]
    have eq (r : ℕ) (hr : r ∈ List.range' 1 p.length) :
        ∀ x ∈ addRank p r, x < (addRank p r).length := by
      have j := List.mem_range'_1.mp hr
      simp only [addRank,List.length_append,List.length_map,List.length_singleton,
        List.mem_append,List.mem_map,List.mem_singleton]
      rintro x (⟨a,ha,rfl⟩|rfl)
      · have := h a ha
        unfold raiseRank;split <;>omega
      · omega
    have perm := (((reflect_range p.length).map (addRank (mirror p))).filter
      (fun q => u.all (fun r => r.ok q))).map (countInsertions ts)
    rw [countInsertions,countInsertions,extensions,len,← perm.sum_eq,extensions,
      List.map_map,List.filter_map,List.filter_map,List.map_map,List.map_map]
    have good : (List.range' 1 p.length).filter
        ((fun q => u.all (fun r => r.ok q)) ∘ (addRank (mirror p) ∘ fun i => p.length+1-i)) =
      (List.range' 1 p.length).filter ((fun q => u.all (fun r => r.ok q)) ∘ addRank p) := by
      apply List.filter_congr
      intro r hr
      simp only [Function.comp_apply,push_rev h hr,
        ok_rev (by simp [addRank] : 0 < (addRank p r).length) (eq r hr)]
    rw [good]
    congr 1
    apply List.map_congr_left
    intro r hr
    have hr' := (List.mem_filter.mp hr).1
    simpa only [Function.comp_apply,push_rev h hr'] using ih (addRank p r) (eq r hr')


end LeapsInBounds.Proofs.BandThreeSeven
