import LeapsInBounds.Proofs.Geo.Structural.Required
import LeapsInBounds.Proofs.Geo.Trace
import LeapsInBounds.Proofs.Geo.Relabel
import LeapsInBounds.Proofs.C1584.Realize

namespace C1584.Geo.Structural
open Matrix Packed Scan Finset
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
variable {x y i j u : Label} {X : Design} {r : I → Block} {s : J → Block}
local notation "E" => entry X r s
theorem fieldNe (hi : i ∈ field x y) : i ≠ x ∧ i ≠ y := by simpa [field] using hi

theorem entryMark (h : Fill x y X r s) : E y = mark := by
  have col : column r y = univ := by
    refine filter_eq_self.mpr fun a ha => singleton_subset_iff.mp ?_
    have m : r a ∈ through X {y} := h.im ▸ mem_image_of_mem r ha
    exact (mem_filter.mp m).2
  have no : (univ.filter fun j => y ∈ s j) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro j hj hit
    have m : s j ∈ X \ through X {y} := h.imB ▸ mem_image_of_mem s hj
    obtain ⟨m,n⟩ := mem_sdiff.mp m
    exact n (mem_filter.mpr ⟨m,singleton_subset_iff.mpr hit⟩)
  have z : encode univ = 127 := by decide +kernel
  simp [entry,tag,h.seven,Packed.code,col,z,mark,privateCode,no]

theorem contact (h : Fill x y X r s) (i j : Label) : amount (E i) (E j) = mult X i j :=
  h.partner i j

theorem oddLaw (h : Fill x y X r s) (ix : i ≠ x) (jx : j ≠ x) (ux : u ≠ x)
    (di : degree X i = 7) : parity (E i) (E j) (E u) := by
  intro a b
  rw [contact h] at a b
  have t := traceCount h.link ix jx ux di a b
  change (wt (code r i &&& code r j &&& code r u) +
    wt (privateCode s i &&& privateCode s j &&& privateCode s u)) % 2 = 1
  rw [h.tripleCount]
  dsimp only at t
  omega

theorem pairLaw (h : Fill x y X r s) (ix : i ≠ x) (ux : u ≠ x)
    (di : degree X i = 7) (du : degree X u ≠ 7) : Pair (E i) (E u) := by
  have ui : u ≠ i := by rintro rfl; contradiction
  obtain ⟨l,t,inj,im,tab⟩ := markedClass h.link ix.symm di
  have mem : u ∈ field x i := by simp [field,ux,ui]
  have m : column t u ∈ (field x i).val.map (column t) := Multiset.mem_map.mpr ⟨u,mem,rfl⟩
  rw [tab,Multiset.mem_coe] at m
  have b := (show ∀ k : Fin 6, ∀ v ∈ cols k, 3 ≤ v.card ∧ v.card ≤ 5 by decide +kernel)
    l _ m
  rw [colSize inj im,degree,C1584.shared] at b
  rw [Pair,contact h]
  exact b

theorem acrossLaw (h : Fill x y X r s) {l : List Label}
    (b : ∀ v ∈ l, v ≠ x ∧ degree X v = 7)
    (ux : u ≠ x) (du : degree X u ≠ 7) : Across (l.map E) (E u) := by
  intro a ma
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ma
  obtain ⟨ix,di⟩ := b i hi
  have ui : u ≠ i := by rintro rfl; contradiction
  have p := pairLaw h ix ux di du
  refine ⟨p,?_⟩
  intro z mz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mz
  obtain ⟨jx,dj⟩ := b j hj
  have uj : u ≠ j := by rintro rfl; contradiction
  refine ⟨?_,fun ne => ⟨oddLaw h ix jx ux di,oddLaw h jx ix ux dj,?_⟩⟩
  · have non : 0 < count3 (E i) (E j) (E u) := by
      by_cases e : i = j
      · subst j
        have lo := p.1
        simp only [count3,meet,Nat.and_self]
        exact lt_of_lt_of_le (by decide : 0 < 3) lo
      obtain ⟨d,hd,v,w⟩ := markedPair h.link ix.symm
        (show j ∈ field x i by simp [field,jx,Ne.symm e])
        (show u ∈ field x i by simp [field,ux,ui]) uj.symm
      change 0 < wt (code r i &&& code r j &&& code r u) +
        wt (privateCode s i &&& privateCode s j &&& privateCode s u)
      rw [h.tripleCount]
      obtain ⟨g,k⟩ := mem_filter.mp hd
      exact card_pos.mpr ⟨d,mem_filter.mpr ⟨g,by simp [insert_subset_iff,v,w,singleton_subset_iff.mp k]⟩⟩
    intro common own
    rw [← Nat.and_assoc] at common
    unfold count3 meet tr at non
    rw [common,own] at non
    exact (by decide : ¬ 0 < wt 0 + wt 0) non
  · rw [contact h]
    exact Packed.tight x X h.link _ _ ix jx (fun e => ne (congrArg E e)) di dj

theorem lowOrder (h : Fill x y X r s) {a l : List Label} {t : CList}
    (b : ∀ v ∈ a ++ l, v ∈ field x y ∧ degree X v = 7) (d : (a ++ l).Nodup)
    (lo : Low (a.map E)) (ord : ordered (a.map E) (l.map E ++ t)) :
    Low (l.reverse.map E ++ a.map E) ∧ ordered (l.reverse.map E ++ a.map E) t := by
  induction l generalizing a with
  | nil => exact ⟨lo,ord⟩
  | cons i l ih =>
    have p : (a ++ i::l).Perm (i::a ++ l) := List.perm_middle
    have bn := fun v m => b v (p.mem_iff.mpr m)
    have dn := p.nodup d
    have ni := (List.nodup_cons.mp dn).1
    have hi := bn i (by simp)
    have ba (j : Label) (hj : j ∈ a) := bn j (by simp [hj])
    have pair (j : Label) (hj : j ∈ a) : amount (E j) (E i) = 3 := by
      rw [contact h]
      exact Packed.tight x X h.link j i (fieldNe (ba j hj).1).1 (fieldNe hi.1).1
        (by rintro rfl; exact ni (by simp [hj])) (ba j hj).2 hi.2
    change ascending (a.map E) (E i).2 ∧ ordered (E i::a.map E) (l.map E ++ t) at ord
    have next : Low ((i::a).map E) := by
      rw [List.map_cons,Low]
      refine ⟨h.good hi.1,decide_eq_true hi.2,ord.1,lo,?_⟩
      intro j mj
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mj
      refine ⟨pair j hj,?_⟩
      intro k mk
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mk
      by_cases e : j = k
      · subst k
        unfold Inside count3 meet
        simp only [Nat.and_self]
        exact congrArg (· % 2) (pair j hj)
      have q : amount (E j) (E k) = 3 := by
        rw [contact h]
        exact Packed.tight x X h.link j k (fieldNe (ba j hj).1).1 (fieldNe (ba k hk).1).1
          e (ba j hj).2 (ba k hk).2
      exact oddLaw h (fieldNe (ba j hj).1).1 (fieldNe (ba k hk).1).1
        (fieldNe hi.1).1 (ba j hj).2 q (pair j hj)
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append] using ih (a := i::a) bn dn next ord.2
end C1584.Geo.Structural
