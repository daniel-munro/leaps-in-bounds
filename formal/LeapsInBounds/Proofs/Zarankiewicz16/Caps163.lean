import LeapsInBounds.Proofs.Zarankiewicz16.SixFacts
import LeapsInBounds.Proofs.Zarankiewicz16.Six93
import LeapsInBounds.Proofs.Zarankiewicz16.Six100
import LeapsInBounds.Proofs.Zarankiewicz16.Reduce
import LeapsInBounds.Proofs.Zarankiewicz16.Weights163
import LeapsInBounds.Proofs.Zarankiewicz16.Nine
import LeapsInBounds.Proofs.Zarankiewicz16.Match

namespace LeapsInBounds.Proofs.Zarankiewicz16
namespace Karp
open Z16 Z16Core Z16Core.Rect
set_option maxRecDepth 100000
theorem K10.tree93 : hv 10 14 210 (219+1) 160 B93.front B93.count K10.hP K10.hR K10.hH K10.hX B93.tree
    (next K10.hP K10.hR K10.hH (2^210 * (2^(10-1)-1)) ((219+1)*((heavyList 10).length+1))) 15 93 (2^(10-1)-1) 0 0 1 1 = true := by decide +kernel
namespace K10
theorem load93 (done : ∀ f < B93.count, Fine six go (fld 160 B93.front f)) {M : Square} (free : Free M) {a : I} {cs : List I} (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) (len' : cs.length = 10)
    (hleaf : ∀ r c d, c.Perm cs → (a::r).Perm ids → wt 10 (encode M r c) = 93 + d → leaf d (encode M r c) = true → False) :
    (cs.map (deg (tr M))).sum < 93 + 10 := by
  have s : ∀ x, S x < 2^210 := fun x => by rw [← sgEq, ← len]; exact sg4_lt _ _ x
  have ch : Chain (sg4 10 l4) 210 10 (p6::[p5,p4,p3,p2,p1,p0]) 0 := by rw [sgEq]; exact chainOk_sound s _ _ chain
  have six : ∀ x ∈ (layer 10 6).reverse, x < 2^10 := fun x hx => (mem_layer.mp (List.mem_reverse.mp hx)).1
  exact search_cap6 (k := 10) (w := 14) (q := 210) (m := 219) (need := 93) (l4 := l4) (hs := heavyList 10) (h6 := (layer 10 6).reverse) (six := p6) (rest := [p5,p4,p3,p2,p1,p0])
    (fd := fd) (wd := wd) (tx := tx) (st := st) (q4 := q4) (ts := [40,24,16,12,9,7,5,4,3,2]) (leaf := leaf) (tree := B93.tree) (W := 160) (F := B93.front) (cnt := B93.count)
    (P := hP) (R := hR) (H := hH) (X := hX) (P6 := sP) (R6 := sR) (H6 := sH) (X6 := sX) (n6 := p6.n)
    len (by decide) (by decide) rfl (fun T hT => Nat.le_of_ble_eq_true (List.all_eq_true.mp four T hT))
    (by rw [sgEq]; exact tabOk_sound tab (fun x hx => hsig_lt (s x) (heavy_lt hx) (by decide)) (fun x hx => heavy_lt hx))
    (desc_sound _ ord) (fun x hx h => mem_heavy hx h)
    (by rw [sgEq]; exact tabOk_sound sTab (fun x hx => hsig_lt (s x) (six x hx) (by decide)) six)
    sLen (desc_sound _ sOrd) (fun x hx h => List.mem_reverse.mpr (mem_layer.mpr ⟨hx, h⟩))
    (by rw [sgEq]; exact hwd) (by rw [sgEq]; exact fours_sound qOk)
    (by
      obtain ⟨⟨ps, hp, hn, _, _⟩, _⟩ := ch
      have pl : Holds (sg4 10 l4) 210 10 (layer 10 6) p6.P p6.R p6.H p6.X := by
        have c := chain
        simp only [chainOk, poolOk, Bool.and_eq_true] at c
        rw [sgEq]; exact tabOk_sound c.1.1 (fun x _ => s x) (fun x hx => (mem_layer.mp hx).1)
      exact asc_of pl (by have := sLen; rw [List.length_reverse] at this; exact this.symm) (layer_asc 10 6))
    ch (by decide) (by decide) tree93 (by rw [sgEq]; exact done) free hc hit len' hleaf
end K10
theorem K11.tree100 : hv 11 15 330 (340+1) 160 A100.front A100.count K11.hP K11.hR K11.hH K11.hX A100.tree
    (next K11.hP K11.hR K11.hH (2^330 * (2^(11-1)-1)) ((340+1)*((heavyList 11).length+1))) 15 100 (2^(11-1)-1) 0 0 1 1 = true := by decide +kernel
namespace K11
theorem load100 (done : ∀ f < A100.count, Fine six go (fld 160 A100.front f)) {M : Square} (free : Free M) {a : I} {cs : List I} (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) (len' : cs.length = 11)
    (hleaf : ∀ r c d, c.Perm cs → (a::r).Perm ids → wt 11 (encode M r c) = 100 + d → leaf d (encode M r c) = true → False) :
    (cs.map (deg (tr M))).sum < 100 + 11 := by
  have s : ∀ x, S x < 2^330 := fun x => by rw [← sgEq, ← len]; exact sg4_lt _ _ x
  have ch : Chain (sg4 11 l4) 330 11 (p6::[p5,p4,p3,p2,p1,p0]) 0 := by rw [sgEq]; exact chainOk_sound s _ _ chain
  have six : ∀ x ∈ (layer 11 6).reverse, x < 2^11 := fun x hx => (mem_layer.mp (List.mem_reverse.mp hx)).1
  exact search_cap6 (k := 11) (w := 15) (q := 330) (m := 340) (need := 100) (l4 := l4) (hs := heavyList 11) (h6 := (layer 11 6).reverse) (six := p6) (rest := [p5,p4,p3,p2,p1,p0])
    (fd := fd) (wd := wd) (tx := tx) (st := st) (q4 := q4) (ts := [40,24,16,12,9,7,5,4,3,2]) (leaf := leaf) (tree := A100.tree) (W := 160) (F := A100.front) (cnt := A100.count)
    (P := hP) (R := hR) (H := hH) (X := hX) (P6 := sP) (R6 := sR) (H6 := sH) (X6 := sX) (n6 := p6.n)
    len (by decide) (by decide) rfl (fun T hT => Nat.le_of_ble_eq_true (List.all_eq_true.mp four T hT))
    (by rw [sgEq]; exact tabOk_sound tab (fun x hx => hsig_lt (s x) (heavy_lt hx) (by decide)) (fun x hx => heavy_lt hx))
    (desc_sound _ ord) (fun x hx h => mem_heavy hx h)
    (by rw [sgEq]; exact tabOk_sound sTab (fun x hx => hsig_lt (s x) (six x hx) (by decide)) six)
    sLen (desc_sound _ sOrd) (fun x hx h => List.mem_reverse.mpr (mem_layer.mpr ⟨hx, h⟩))
    (by rw [sgEq]; exact hwd) (by rw [sgEq]; exact fours_sound qOk)
    (by
      obtain ⟨⟨ps, hp, hn, _, _⟩, _⟩ := ch
      have pl : Holds (sg4 11 l4) 330 11 (layer 11 6) p6.P p6.R p6.H p6.X := by
        have c := chain
        simp only [chainOk, poolOk, Bool.and_eq_true] at c
        rw [sgEq]; exact tabOk_sound c.1.1 (fun x _ => s x) (fun x hx => (mem_layer.mp hx).1)
      exact asc_of pl (by have := sLen; rw [List.length_reverse] at this; exact this.symm) (layer_asc 11 6))
    ch (by decide) (by decide) tree100 (by rw [sgEq]; exact done) free hc hit len' hleaf
end K11
theorem core10 {M : Square} (free : Free M) {maxM room : Nat} {plan : List Nat} {rs cs os : List I} (lr : rs.length = 15) (nr : rs.Nodup) (hk : cs.length = 10) (nc : (cs ++ os).Nodup) (hm : os.length ≤ maxM)
    (h : C10.lf maxM room plan (encode M rs cs) = true) : (os.map fun o => (rs.filter fun i => M i o).length).sum ≤ os.length * 9 + room :=
  core_sound (k := 10) Rows.nEq Rows.yEq Rows.fullBit Rows.allBit C10.e3 C10.e3' C10.e2 C10.e2' C10.c3 C10.c2 free lr nr hk nc hm h
theorem core11 {M : Square} (free : Free M) {maxM room : Nat} {plan : List Nat} {rs cs os : List I} (lr : rs.length = 15) (nr : rs.Nodup) (hk : cs.length = 11) (nc : (cs ++ os).Nodup) (hm : os.length ≤ maxM)
    (h : C11.lf maxM room plan (encode M rs cs) = true) : (os.map fun o => (rs.filter fun i => M i o).length).sum ≤ os.length * 9 + room :=
  core_sound (k := 11) Rows.nEq Rows.yEq Rows.fullBit Rows.allBit C11.e3 C11.e3' C11.e2 C11.e2' C11.c3 C11.c2 free lr nr hk nc hm h
def Done10 : Prop := ∀ f < B93.count, Fine K10.six K10.go (fld 160 B93.front f)
def Done11 : Prop := ∀ f < A100.count, Fine K11.six K11.go (fld 160 A100.front f)
theorem cap10' (done : Done10) (M : Square) (free : Free M) (hW : weight M = 163) (a : I) (cs : List I) (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) (lc : cs.length = 10) :
    (cs.map (deg (tr M))).sum ≤ 104 ∧ (deg M a ≤ 10 → (cs.map (deg (tr M))).sum ≤ 102) := by
  have key : 103 ≤ (cs.map (deg (tr M))).sum → (cs.map (deg (tr M))).sum ≤ 104 ∧ 11 ≤ deg M a := by
    intro ge
    apply Classical.byContradiction; intro no
    have := K10.load93 done free hc hit lc (by
      intro r c d pc pr wd h
      have nc := pc.symm.nodup hc
      have nr := (List.nodup_cons.mp (pr.symm.nodup distinct)).2
      have lr : r.length = 15 := by have := pr.length_eq; simp [ids] at this; omega
      obtain ⟨os, po, no'⟩ := split_cols nc
      have lo : os.length = 6 := by
        have := po.length_eq; rw [List.length_append, pc.length_eq, lc] at this; simp [ids] at this; omega
      have t := outside_total pr po (fun j hj => hit j (pc.subset hj))
      have e := load_eq (M := M) pc pr hit
      have e2 : (c.map (deg (tr M))).sum = (cs.map (deg (tr M))).sum := (pc.map _).sum_eq
      rw [lc] at e; rw [pc.length_eq, lc, hW, e2] at t
      change cond (Nat.beq d 0) (C10.lf 6 5 [20,19,18,17] (encode M r c))
        (cond (Nat.beq d 1) (C10.lf 6 4 [] (encode M r c)) false) = true at h
      cases hd0 : Nat.beq d 0 with
      | true =>
        have d0 : d = 0 := Nat.eq_of_beq_eq_true hd0
        subst d0; rw [hd0, Bool.cond_true] at h
        have l := core10 free lr nr (pc.length_eq.trans lc) no' (by omega) h
        rw [lo] at l; exact no ⟨by omega, by omega⟩
      | false =>
        rw [hd0, Bool.cond_false] at h
        obtain ⟨hd1, h'⟩ := cond_and h
        have d1 : d = 1 := Nat.eq_of_beq_eq_true hd1
        subst d1
        have l := core10 free lr nr (pc.length_eq.trans lc) no' (by omega) h'
        rw [lo] at l; exact no ⟨by omega, by omega⟩)
    omega
  constructor
  · apply Nat.le_of_not_lt; intro gt; have := key (by omega); omega
  · intro hd; apply Nat.le_of_not_lt; intro gt; have := key (by omega); omega
theorem cap11' (done : Done11) (M : Square) (free : Free M) (hW : weight M = 163) (a : I) (cs : List I) (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) (lc : cs.length = 11) :
    (cs.map (deg (tr M))).sum ≤ 111 ∧ (deg M a ≤ 11 → (cs.map (deg (tr M))).sum ≤ 110) := by
  have key : 111 ≤ (cs.map (deg (tr M))).sum → (cs.map (deg (tr M))).sum = 111 ∧ 12 ≤ deg M a := by
    intro ge
    apply Classical.byContradiction; intro no
    have := K11.load100 done free hc hit lc (by
      intro r c d pc pr wd h
      obtain ⟨d0, h'⟩ := cond_and (show cond (Nat.beq d 0) (C11.lf 5 6 [16] (encode M r c)) false = true from h)
      have d0 : d = 0 := Nat.eq_of_beq_eq_true d0
      subst d0
      have nc := pc.symm.nodup hc
      have nr := (List.nodup_cons.mp (pr.symm.nodup distinct)).2
      have lr : r.length = 15 := by have := pr.length_eq; simp [ids] at this; omega
      obtain ⟨os, po, no'⟩ := split_cols nc
      have lo : os.length = 5 := by
        have := po.length_eq; rw [List.length_append, pc.length_eq, lc] at this; simp [ids] at this; omega
      have l := core11 free lr nr (pc.length_eq.trans lc) no' (by omega) h'
      have t := outside_total pr po (fun j hj => hit j (pc.subset hj))
      have e := load_eq (M := M) pc pr hit
      have e2 : (c.map (deg (tr M))).sum = (cs.map (deg (tr M))).sum := (pc.map _).sum_eq
      rw [lc] at e; rw [pc.length_eq, lc, hW, e2] at t
      rw [lo] at l
      exact no ⟨by omega, by omega⟩)
    omega
  constructor
  · apply Nat.le_of_not_lt; intro gt; have := key (by omega); omega
  · intro hd; apply Nat.le_of_not_lt; intro gt; have := key (by omega); omega
theorem capped163 (d10 : Done10) (d11 : Done11) (M : Square) (free : Free M) (w : weight M = 163) : Capped W163.cap M := by
  intro i c nd hit pos
  have hd := deg_le M i
  have le : c.length ≤ 16 := by
    have := (List.subperm_of_subset nd (fun j _ => allIds j : c ⊆ ids)).length_le
    simpa [ids] using this
  have big : (c.map (deg (tr M))).sum ≤ 16 * c.length := by
    clear hit pos nd le
    induction c with
    | nil => simp
    | cons j c ih => have := deg_le (tr M) j; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have t : ∀ d : Fin 17, ∀ k : Fin 17, 1 ≤ k.val →
      (if k.val ≤ 8 then cap k.val + k.val else if k.val = 9 then 96 else
        if k.val = 10 then (if d.val ≤ 10 then 102 else 104) else
        if k.val = 11 then (if d.val ≤ 11 then 110 else 111) else 16 * k.val) ≤ entry W163.cap d.val k.val := by decide +kernel
  refine Nat.le_trans ?_ (t ⟨deg M i, by omega⟩ ⟨c.length, by omega⟩ pos)
  show _ ≤ (if c.length ≤ 8 then cap c.length + c.length else if c.length = 9 then 96 else
        if c.length = 10 then (if deg M i ≤ 10 then 102 else 104) else
        if c.length = 11 then (if deg M i ≤ 11 then 110 else 111) else 16 * c.length)
  split
  · exact smallBound M free i c nd hit (by assumption)
  split
  · exact Quad.width9 M free i c nd hit (by assumption)
  split
  · rename_i h
    have := cap10' d10 M free w i c nd hit h
    split
    · exact this.2 (by assumption)
    · exact this.1
  split
  · rename_i h
    have := cap11' d11 M free w i c nd hit h
    split
    · exact this.2 (by assumption)
    · exact this.1
  · exact big
end Karp
end LeapsInBounds.Proofs.Zarankiewicz16
