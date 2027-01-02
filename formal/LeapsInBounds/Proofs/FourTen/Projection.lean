module
public import LeapsInBounds.Proofs.FourTen.Order
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

/-!
Relate a projected array on nine labelled rows to the word lists in the
finite calculation. Rows may repeat as words. Indices of rows never do.
-/

abbrev Row := Fin 9
def grant (D : Finset Row) (r : Row) : ℕ := if r ∈ D then 1 else 0

structure Projected (D : Finset Row) (w c : Row → ℕ) : Prop where
  lo : 4 ≤ D.card
  hi : D.card ≤ 6
  tags : ∀ r ∈ D, c r < 3
  groups : D.card = 6 → ∀ d < 3, (D.filter fun r => c r = d).card ≤ 3
  cover : ∀ x < 256, ∃ r, 3 ≤ score x (w r) + grant D r
  change : 5 ≤ D.card → ∀ r ∈ D, ∀ s ∈ D, c r = c s →
    ∃ k : Row → ℕ, (∀ t, k t < 3) ∧ ∀ x < 256, ∀ d < 3, ∃ t,
      3 ≤ score x (w t) + (if t = r ∨ t = s then 0 else
          grant D t + if k t = d then 1 else 0)

theorem Projected.map {D : Finset Row} {w c : Row → ℕ} {f : ℕ → ℕ}
    (a : Projected D w c) (hf : Iso f) : Projected D (f ∘ w) c := by
  refine ⟨a.lo,a.hi,a.tags,a.groups,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := hf.onto _ hx
    obtain ⟨r,hr⟩ := a.cover _ hu
    exact ⟨r,by simpa only [Function.comp_apply,hf.preserve] using hr⟩
  · intro hn r hr s hs e
    obtain ⟨k,hk,t⟩ := a.change hn r hr s hs e
    refine ⟨k,hk,?_⟩
    intro x hx d hd
    obtain ⟨u,hu,rfl⟩ := hf.onto _ hx
    obtain ⟨v,hv⟩ := t _ hu _ hd
    exact ⟨v,by simpa only [Function.comp_apply,hf.preserve] using hv⟩

theorem order_lift {I : List Row} {w : Row → ℕ} {l : List ℕ}
    (per : (I.map w).Perm l) : ∃ J, I.Perm J ∧ J.map w = l := by
  induction l generalizing I with
  | nil =>
    have e : I = [] := by simpa using per.length_eq
    exact ⟨[],by simp [e],rfl⟩
  | cons u l ih =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (per.mem_iff.mpr List.mem_cons_self)
    have a := List.perm_cons_erase hr
    have hh : (w r :: (I.erase r).map w).Perm (w r :: l) := (a.map w).symm.trans per
    obtain ⟨J,hJ,hj⟩ := ih hh.cons_inv
    exact ⟨r::J,a.trans (hJ.cons _),by simp [hj]⟩

theorem contains_iff {D : Finset Row} {I : List Row} (p : D.toList.Perm I) (x : Row) :
    x ∈ I ↔ x ∈ D := by rw [← p.mem_iff,mem_toList]

variable {D : Finset Row} {w c : Row → ℕ} {I J : List Row}

private theorem live_ok (a : Projected D w c) (lo : 5 ≤ D.card)
    (pi : D.toList.Perm I) (pj : Dᶜ.toList.Perm J) :
    Live I w c (J.map w) := by
  intro r s R perm eq
  have h := pi.trans perm
  have dr := (contains_iff h r).mp List.mem_cons_self
  have ds := (contains_iff h s).mp (by simp)
  have act : ∀ z ∈ R, z ∈ D := fun z hz => (contains_iff h _).mp (by simp [hz])
  have pas : ∀ z ∈ J, z ∉ D := fun z hz => mem_compl.mp ((contains_iff pj _).mp hz)
  obtain ⟨k,hk,re⟩ := a.change lo r dr s ds eq
  let f := fun z => if z ∈ D then fast1 (w z) else fast2 (w z)
  have len : (R ++ J).length = 7 := by
    have hl := h.length_eq
    have hj := pj.length_eq
    simp only [length_toList,List.length_cons,card_compl,Row,Fintype.card_fin] at hl hj
    rw [List.length_append]
    have := a.hi
    omega
  have em : (R ++ J).map f = aid (R.map w) (J.map w) := by
    rw [List.map_append,aid,List.map_map,List.map_map]
    exact congrArg₂ List.append
      (List.map_congr_left fun z hz => by simp [f,act z hz])
      (List.map_congr_left fun z hz => by simp [f,pas z hz])
  refine ⟨R ++ J,f,k,len,fun z _ => hk z,em,?_⟩
  intro x hx d hd
  obtain ⟨xb,xr,xs,xA,xP⟩ := bit_gap hx
  obtain ⟨t,ht⟩ := re _ xb _ hd
  have tr : t ≠ r := by
    intro e
    subst t
    simp at ht
    omega
  have ts : t ≠ s := by
    intro e
    subst t
    simp at ht
    omega
  simp only [tr,ts,or_self,↓reduceIte] at ht
  by_cases hm : t ∈ D
  · have tm : t ∈ R := by simpa [tr,ts] using (contains_iff h _).mpr hm
    have b := xA _ (List.mem_map_of_mem tm)
    simp only [grant,hm,↓reduceIte] at ht
    have ktd : k t = d := by split at ht <;> omega
    simp only [ktd,↓reduceIte] at ht
    refine ⟨t,List.mem_append_left _ tm,ktd,?_⟩
    simp only [f,hm,↓reduceIte,fast1_eq,bit_once xb]
    omega
  · have tm := (contains_iff pj _).mpr (mem_compl.mpr hm)
    have b := xP _ (List.mem_map_of_mem tm)
    simp only [grant,hm,↓reduceIte] at ht
    have ktd : k t = d := by split at ht <;> omega
    simp only [ktd,↓reduceIte] at ht
    refine ⟨t,List.mem_append_right _ tm,ktd,?_⟩
    simp only [f,hm,↓reduceIte,fast2_eq,bit_twice xb]
    omega

theorem short_classes (a : Projected D w c) (p : D.toList.Perm I)
    (hd : D.card = 6) : smallClasses (I.map c) := by
  have one (d : ℕ) (hb : d < 3) : (I.map c).count d ≤ 3 := by
    let T := fun r => c r == d
    have he : (I.filter T).toFinset = D.filter (fun z => c z = d) := by
      ext z
      simp [T,contains_iff p]
    rw [List.count_eq_length_filter,List.filter_map,List.length_map]
    change (I.filter T).length ≤ 3
    rw [← List.toFinset_card_of_nodup ((p.nodup D.nodup_toList).filter T),he]
    exact a.groups hd d hb
  exact ⟨one 0 (by decide),one 1 (by decide),one 2 (by decide)⟩

theorem Projected.candidate (a : Projected D w c) (bound : ∀ r, w r < 256)
    {A : List ℕ} (perm : (D.toList.map w).Perm A) : Candidate A := by
  obtain ⟨I,pi,rfl⟩ := order_lift perm
  have hi : I.length = D.card := by simpa using pi.length_eq.symm
  have rev : D.toList.Perm I.reverse := pi.trans (List.reverse_perm _).symm
  let P := Dᶜ.toList.map w
  refine ⟨P,?_,?_,?_,?_⟩
  · simp [P,card_compl,hi,Row]
  · intro u hu
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
    exact bound _
  · intro x hx
    have xb := uncovered_low _ x hx
    obtain ⟨r,hr⟩ := a.cover x xb
    by_cases hd : r ∈ D
    · have low := (uncovered_ok _ xb).mp hx (w r)
        (List.mem_map_of_mem ((contains_iff pi r).mpr hd))
      simp [grant,hd] at hr
      omega
    · refine ⟨w r,List.mem_map_of_mem (by simpa using hd : r ∈ Dᶜ.toList),?_⟩
      simpa [grant,hd] using hr
  · intro Q hQ
    by_cases hh : D.card = 4
    · exact Or.inl (by simp [hi,hh])
    have h₁ := a.lo
    have h₂ := a.hi
    obtain ⟨J,pj,rfl⟩ := order_lift (w := w) (I := Dᶜ.toList) hQ.symm
    rw [← List.map_reverse]
    refine Or.inr (failed_false (c := c) (by rw [List.length_reverse];omega)
      (fun r hr => a.tags r ((contains_iff rev _).mp hr)) ?_ (live_ok a (by omega) rev pj))
    intro l
    rw [List.length_reverse,hi] at l
    exact short_classes a rev l

theorem project_obstruction (a : Projected D w c) :
    ∃ A : List ℕ, 4 ≤ A.length ∧ A.length ≤ 6 ∧ Short A ∧ Best A ∧ Candidate A := by
  obtain ⟨f,A,hf,pr,ht⟩ := exists_best (D.toList.map w)
  rw [List.map_map] at pr
  have l := pr.length_eq
  rw [List.length_map,length_toList] at l
  refine ⟨A,by rw [← l];exact a.lo,by rw [← l];exact a.hi,?_,ht,
    (a.map hf).candidate (fun r => hf.small _) pr⟩
  intro v hv
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp (pr.mem_iff.mpr hv)
  exact hf.small _

end LeapsInBounds.Proofs.FourTen
