module
public import LeapsInBounds.Proofs.C1584.Star
public import LeapsInBounds.Proofs.C1584.Triangle

/-! Completeness of the two small integer searches. The remaining columns
need not be distinct. Selecting a mask removes just one point. -/
@[expose] public section
open Finset LeapsInBounds.Proofs.CoveringDesignSeven
namespace C1584.Packed
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def price (s : Bool) (u : Col) := ∑ i ∈ u, charge s i

def color (s : Bool) (u : Col) (p : Opt) : Prop :=
  decode p.1 = u ∧ price s u = p.2 + offset

instance (s : Bool) (u : Col) (p : Opt) : Decidable (color s u p) := by
  unfold color
  infer_instance

theorem supply : ∀ s : Bool, ∀ u ∈ (univ : Col).powerset, valid s u →
    ∃ z ∈ optionsFor s, color s u z := by decide +kernel

theorem sorted : ∀ s : Bool, (optionsFor s).Pairwise (fun a b => b.2 ≤ a.2) := by
  decide +kernel

theorem overlap {m n : ℕ} (hit : (decode m ∩ decode n).Nonempty) :
    ((m &&& n) != 0) = true := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨hm,hn⟩ := mem_inter.mp hi
  have a : m.testBit i.val = true := (mem_filter.mp hm).2
  have b : n.testBit i.val = true := (mem_filter.mp hn).2
  have ne : m &&& n ≠ 0 := by
    intro h
    have e := Nat.testBit_and m n i.val
    rw [h,a,b,Nat.zero_testBit] at e
    contradiction
  simpa using ne

theorem enumerate (s : Bool) (f : Label → Col) (fuel : ℕ) (P : Block)
    (n total : ℕ) (L : List Opt) (time : n+L.length < fuel)
    (len : P.card = n) (cover : ∀ i ∈ P, ∃ z ∈ L, color s (f i) z)
    (meet : ∀ i ∈ P, ∀ j ∈ P, (f i ∩ f j).Nonempty)
    (order : L.Pairwise (fun a b => b.2 ≤ a.2))
    (eq : (∑ i ∈ P, price s (f i)) = total+n*offset) :
    ∃ r ∈ branch fuel n total L, P.val.map f = ↑(r.map decode) := by
  induction fuel generalizing P n total L with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero =>
      have emp := card_eq_zero.mp len
      subst P
      simp at eq
      subst total
      exact ⟨[], by simp [branch], by simp⟩
    | succ n =>
      cases L with
      | nil =>
        obtain ⟨i,hi⟩ := card_pos.mp (show P.card > 0 by omega)
        obtain ⟨z,hz,_⟩ := cover i hi
        simp at hz
      | cons z L =>
        obtain ⟨m,w⟩ := z
        rw [List.length_cons] at time
        have hi : ∀ i ∈ P, price s (f i) ≤ w+offset := by
          intro i hi
          obtain ⟨z,hz,_,cost⟩ := cover i hi
          rw [cost]
          rcases List.mem_cons.mp hz with rfl|g
          · exact le_rfl
          exact Nat.add_le_add_right ((List.pairwise_cons.mp order).1 _ g) _
        have bound := sum_le_sum hi
        rw [sum_const,Nat.nsmul_eq_mul,len,Nat.mul_add,eq] at bound
        have le : total ≤ (n+1)*w := by omega
        rw [branch,ite_eq_right (Nat.not_lt_of_ge le)]
        by_cases found : ∃ j ∈ P, color s (f j) (m,w)
        · obtain ⟨j,hj,hc⟩ := found
          let S := P.erase j
          let K := ((m,w)::L).filter fun z => (m &&& z.1) != 0
          have rem (i) (hi : i ∈ S) : ∃ z ∈ K, color s (f i) z := by
            have mem := (mem_erase.mp hi).2
            obtain ⟨z,hz,cz⟩ := cover i mem
            refine ⟨z,List.mem_filter.mpr ⟨hz,overlap ?_⟩,cz⟩
            rw [show decode m = _ from hc.1,cz.1]
            exact meet _ hj _ mem
          have low : ∀ i ∈ S, offset ≤ price s (f i) := by
            intro i hi
            obtain ⟨z,_,_,cost⟩ := rem _ hi
            rw [cost]
            omega
          have sn : S.card = n := by unfold S; rw [card_erase_of_mem hj,len]; rfl
          have lo := sum_le_sum low
          rw [sum_const,Nat.nsmul_eq_mul,sn] at lo
          have cut : (∑ i ∈ S, price s (f i)) + (w+offset) = total+(n+1)*offset := by
            rw [← eq,← show price s (f j) = w+offset from hc.2]
            exact sum_erase_add P _ hj
          rw [Nat.succ_mul] at cut
          have small : w ≤ total := by omega
          have less : n+K.length < fuel := by
            have dec : K.length ≤ L.length+1 := List.length_filter_le _ _
            omega
          obtain ⟨r,hr,rr⟩ := ih S n (total-w) K less sn rem
            (fun i hi j hj' => meet i (mem_erase.mp hi).2 j (mem_erase.mp hj').2)
            (order.filter _) (by omega)
          refine ⟨m::r, ?_, ?_⟩
          · rw [ite_eq_right (Nat.not_lt_of_ge small)]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
          · have v : P.val = j ::ₘ S.val := by
              unfold S
              rw [erase_val,Multiset.cons_erase (show j ∈ P.val from hj)]
            rw [v,Multiset.map_cons,rr,List.map_cons,← Multiset.cons_coe,
              show decode m = f j from hc.1]
        · have sub : ∀ i ∈ P, ∃ z ∈ L, color s (f i) z := by
            intro i hi
            obtain ⟨z,hz,c⟩ := cover _ hi
            rcases List.mem_cons.mp hz with e|e
            · exact False.elim (found ⟨i,hi,e ▸ c⟩)
            exact ⟨z,e,c⟩
          obtain ⟨r,hr,rr⟩ := ih P (n+1) total L (by omega) len sub meet
            (List.pairwise_cons.mp order).2 eq
          refine ⟨r,?_,rr⟩
          split
          · exact hr
          · exact List.mem_append_right _ hr

end C1584.Packed
