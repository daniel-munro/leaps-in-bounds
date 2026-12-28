import LeapsInBounds.Proofs.Geo.Structural.Link
import LeapsInBounds.Proofs.Geo.Structural.BoxSound

namespace C1584.Geo.Structural
open Matrix Packed Scan Finset
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
variable {x y : Label} {X : Design} {r : I → Block} {s : J → Block}
local notation "E" => entry X r s

theorem fromRows (xs : CList) (good : ∀ i ∈ xs, i.2 < 256) (h : Scan.rows xs) :
    (xs.map fun i => wt i.2).sum = 56 := by
  have eq : ∀ i ∈ List.range 256,
      (((List.range 8).filter fun j => i.testBit (atF (List.range 8) j)).length = wt i) :=
    by decide +kernel
  have v := sum_count xs (List.range 8) (List.range 8) h (by decide +kernel)
  rw [← show 7 * (List.range 8).length = 56 by decide,← v]
  exact congrArg List.sum (List.map_congr_left fun i hi => (eq i.2 (List.mem_range.mpr (good i hi))).symm)

theorem liveFill (h : Fill x y X r s) {l : List Label} (p : (field x y).toList.Perm l) :
    Live (l.map E) := by
  have mem (i : Label) (hi : i ∈ l) := mem_toList.mp (p.mem_iff.mpr hi)
  have small (v : Item) (hv : v ∈ l.map E) : v.2 < 256 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact privLt s i
  have rows : Scan.rows (l.map E) := by
    intro i hi
    have w := (privateValid h.link h.diff h.im h.imB (word r s s) leftCol
      (fun _ => rfl) (fun _ => rfl)).2.1 i hi
    rw [← ((p.map E).filter _).length_eq,List.filter_map,List.length_map]
    rw [List.filter_map,List.length_map] at w
    exact w
  refine ⟨small,rows,fromRows _ small rows,?_,?_⟩
  · intro a ma b mb c mc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ma
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mc
    exact h.cover (mem i hi) (mem j hj) (mem k hk)
  · intro a ma low b mb c mc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ma
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mc
    exact oddLaw h (fieldNe (mem i hi)).1 (fieldNe (mem j hj)).1
      (fieldNe (mem k hk)).1 (of_decide_eq_true low)

theorem budgetFill (h : Fill x y X r s) {l g : List Label}
    (p : (field x y).toList.Perm (l ++ g))
    (lo : ∀ i ∈ l, degree X i = 7)
    (hi : ∀ i ∈ g, degree X i ≠ 7) :
    supply (g.map E) = 7 - (g.map E).length := by
  have len : l.length + g.length = 13 := by
    rw [← List.length_append,← p.length_eq,length_toList,fieldCard h.diff]
  have total := h.degreeSum
  rw [← toList_toFinset (field x y), List.sum_toFinset _ (nodup_toList _),
      (p.map (degree X)).sum_eq,List.map_append,List.sum_append] at total
  have first : (l.map (degree X)).sum = 7*l.length := by
    rw [List.map_congr_left (show ∀ i ∈ l, degree X i = (fun _ => 7) i from lo)]
    simp [Nat.mul_comm]
  have good (z : Item) (hz : z ∈ g.map E) : sizeOK z := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact h.good (mem_toList.mp (p.mem_iff.mpr (List.mem_append_right _ hj)))
  have yes : ((g.map E).map Prod.fst).filter (fun t => !t.2) = (g.map E).map Prod.fst := by
    apply List.filter_eq_self.mpr
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hj
    simp [entry,tag,hi i hi']
  have eq := tally _ good
  rw [yes,List.length_map,List.length_map] at eq
  simp only [List.map_map,Function.comp_def,entry,tag,h.point] at eq
  rw [List.length_map]
  rw [List.length_map] at eq
  change (g.map (degree X)).sum = 7 * g.length + g.length + supply (g.map E) at eq
  omega

theorem makeInput (h : Fill x y X r s) {l g : List Label}
    (p : (field x y).toList.Perm (l ++ g))
    (lo : ∀ i ∈ l, degree X i = 7)
    (hi : ∀ i ∈ g, degree X i ≠ 7)
    (ord : ordered [] ((l ++ g.reverse).map E)) :
    Input (l.reverse.map E) (g.reverse.map E) := by
  have mem (i : Label) (hi : i ∈ l ++ g) := mem_toList.mp (p.mem_iff.mpr hi)
  have pr : (field x y).toList.Perm (l.reverse ++ g.reverse) :=
    p.trans (List.reverse_perm l |>.append (List.reverse_perm g)).symm
  have live := liveFill h pr
  rw [List.map_append] at live
  have nl : l.Nodup := (List.nodup_append.mp (p.nodup (nodup_toList _))).1
  rw [List.map_append] at ord
  have low := lowOrder h (a := []) (l := l)
    (fun v m => ⟨mem v (List.mem_append_left _ m),lo v m⟩) nl (by rw [List.map_nil,Low]; trivial) ord
  simp only [List.map_nil,List.append_nil] at low
  have info (i : Label) (m : i ∈ y::l.reverse) : i ≠ x ∧ degree X i = 7 := by
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨h.diff.symm,h.seven⟩
    have mi := List.mem_reverse.mp m
    exact ⟨(fieldNe (mem i (List.mem_append_left _ mi))).1,lo i mi⟩
  have nd : (y::l.reverse).Nodup := List.nodup_cons.mpr ⟨fun m =>
    (fieldNe (mem y (List.mem_append_left _ (List.mem_reverse.mp m)))).2 rfl,List.nodup_reverse.mpr nl⟩
  have enc : mark::(l.reverse.map E) = (y::l.reverse).map E := by rw [List.map_cons,entryMark h]
  refine ⟨live,low.1,?_,?_,?_,low.2,budgetFill h pr (fun i m => lo i (List.mem_reverse.mp m))
    (fun i m => hi i (List.mem_reverse.mp m))⟩
  · rw [enc]
    apply List.Nodup.map_on _ nd
    intro i mi j mj eq
    by_contra ne
    have a := Packed.tight x X h.link i j (info i mi).1 (info j mj).1 ne (info i mi).2 (info j mj).2
    rw [← contact h,eq,contact h,mult_self,(info j mj).2] at a
    contradiction
  · rw [enc]
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact privLt s i
  · rw [enc]
    intro a ma
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp ma
    have m := List.mem_reverse.mp mi
    have fi := mem i (List.mem_append_right _ m)
    exact ⟨decide_eq_false (hi i m),h.good fi,acrossLaw h info (fieldNe fi).1 (hi i m)⟩

theorem fromInput {l g : CList} {ts : Table} {zs : List Nat}
    (c : chart zs ts = true) (w : weightOK zs = true) (d : Done zs ts (roster zs))
    (u : Input l.reverse g.reverse)
    (q : (l.map tr,g.map tr) ∈ roster zs) :
    Goal zs ts (l.reverse ++ g.reverse) ∧ Sparse (l.reverse ++ g.reverse) := by
  obtain ⟨prog,h⟩ := d
  have m : (l.reverse,g.map tr) ∈ decks (roster zs) := by
    refine List.mem_flatMap.mpr ⟨_,q,List.mem_map.mpr ⟨l.reverse,?_,rfl⟩⟩
    simpa only [List.append_nil] using lowMem (xs := l) (u := []) (by simpa using u.low)
  obtain ⟨p,hp⟩ := lookup h m
  have v := seedValid u
  rw [List.map_reverse,List.reverse_reverse] at v
  exact boxSound c w u.live v (bounds u _) hp
end C1584.Geo.Structural
