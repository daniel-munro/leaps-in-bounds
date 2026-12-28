import LeapsInBounds.Proofs.Geo.Structural.Spec
import LeapsInBounds.Proofs.C1584.Certificates
namespace C1584.Geo.Structural
open Scan
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def portion (p : Nat) (a : Nat) := wt (shared p &&& a)
def value (p : Nat) (f : List Nat) (x : Item) :=
  portion p (tr x) + ((indices p).filter fun i => x.2.testBit (atF f i)).length
def covers (f : List Nat) (x : Item) (q : Nat) : Prop :=
  q ∈ bases ∧ sub (shared q) (tr x) = true ∧
    ∀ i ∈ indices q, x.2.testBit (atF f i) = true
def chart (zs : List Nat) (ts : Table) :=
  assign (fun z p => sub (shared p) z) (fun cs => agrees ts (project (cs.map outside))) zs bases []
def weightOK (zs : List Nat) :=
  zs.length == 13 && bases.all fun p => (zs.map (portion p)).sum == 18

theorem table : ∀ p ∈ bases, (indices p).length = 4 ∧ ∀ q ∈ bases,
    portion p (shared q) + ((indices p).filter (outside q).testBit).length =
    3 + if p = q then 4 else 0 := by decide +kernel

theorem lower {p q : Nat} {f : List Nat} {x : Item}
    (hp : p ∈ bases) (h : covers f x q) :
    3 + (if p = q then 4 else 0) ≤ value p f x := by
  rw [← (table p hp).2 q h.1]
  apply Nat.add_le_add
  · have eq := eq_of_beq h.2.1
    have inc : shared p &&& shared q = (shared p &&& tr x) &&& shared q := by
      rw [Nat.and_assoc,Nat.and_comm (tr x),eq]
    have sm : shared p < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have t : ∀ m ∈ List.range 128, ∀ n ∈ [7,25,42,52,76,82,97],
        wt (m &&& n) ≤ wt m := by decide +kernel
    have u : ∀ z ∈ bases, shared z ∈ [7,25,42,52,76,82,97] := by decide +kernel
    unfold portion
    rw [inc]
    exact t _ (List.mem_range.mpr (Nat.lt_of_le_of_lt Nat.and_le_left sm)) _ (u _ h.1)
  · generalize e : indices p = l
    have subl : l ⊆ List.range 8 := e ▸ List.filter_sublist.subset
    clear e
    induction l with
    | nil => simp
    | cons i l ih =>
      have le := ih (List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _)) subl)
      have pos : (outside q).testBit i = true → x.2.testBit (atF f i) = true :=
        fun hi => h.2.2 i (List.mem_filter.mpr ⟨subl (by simp),hi⟩)
      simp only [List.filter_cons]
      split <;> split <;> grind

theorem sum_count (xs : CList) (s : List Nat) (f : List Nat) (h : Scan.rows xs)
    (lim : ∀ i ∈ s, atF f i < 8) :
    (xs.map fun x => (s.filter fun i => x.2.testBit (atF f i)).length).sum = 7*s.length := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have e := h _ (List.mem_range.mpr (lim a (by simp)))
    have eq (ys : CList) :
        (ys.map fun x => ((a::s).filter fun i => x.2.testBit (atF f i)).length).sum =
        (ys.map fun x => (s.filter fun i => x.2.testBit (atF f i)).length).sum +
        (ys.filter fun x => x.2.testBit (atF f a)).length := by
      induction ys with
      | nil => rfl
      | cons y ys ind =>
        rw [List.map_cons,List.sum_cons,ind]
        simp only [List.map_cons,List.sum_cons,List.filter_cons]
        split <;> grind
    rw [eq,e,ih (fun i hi => lim i (List.mem_cons_of_mem _ hi)),List.length_cons]
    omega

theorem distinct {xs : CList} {f : List Nat} {a : Item → Nat}
    (row : Scan.rows xs) (cap : weightOK (xs.map tr) = true) (vf : valid f = true)
    (ha : ∀ x ∈ xs, covers f x (a x)) : (xs.map a).Nodup := by
  simp only [weightOK,Bool.and_eq_true,beq_iff_eq,List.length_map,List.all_eq_true] at cap
  apply List.nodup_iff_count_le_one.mpr
  intro p
  by_cases hp : p ∈ bases
  · have total : (xs.map (value p f)).sum = 46 := by
      have hc := cap.2 p hp
      rw [List.map_map] at hc
      unfold value
      rw [List.sum_map_add, sum_count xs (indices p) f row (fun i hi => of_decide_eq_true
          (List.all_eq_true.mp vf i (List.mem_filter.mp hi).1)),(table p hp).1]
      exact congrArg (· + 28) hc
    have le := List.sum_le_sum (fun x hx => lower hp (ha x hx))
    have cnt (ys : CList) :
        (ys.map fun x => 3 + if p = a x then 4 else 0).sum =
          3 * ys.length + 4 * (ys.map a).count p := by
      induction ys with
      | nil => rfl
      | cons x ys ih =>
        simp only [List.map_cons,List.sum_cons,ih,List.length_cons,List.count_cons,beq_iff_eq]
        by_cases e : p = a x <;> simp [e,Ne.symm] <;> grind
    rw [cnt,cap.1,total] at le
    omega
  · have n : p ∉ xs.map a := by
      intro m
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact hp (ha x hx).1
    simp [List.count_eq_zero_of_not_mem n]

theorem peel {cs xs : List Nat} (d : cs.Nodup) (s : cs ⊆ xs) :
    ∃ us, xs.Perm (cs ++ us) := by
  induction cs generalizing xs with
  | nil => exact ⟨xs,.refl _⟩
  | cons a cs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have m := s (List.mem_cons_self ..)
    obtain ⟨us,p⟩ := ih (xs := xs.erase a) d fun b hb => by
      have ne : b ≠ a := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (s (List.mem_cons_of_mem _ hb))
    exact ⟨us,(List.perm_cons_erase m).trans (p.cons _)⟩

theorem ordinary {zs : List Nat} {ts : Table} {xs : CList} {f : List Nat}
    (ok : chart zs ts = true) (cap : weightOK zs = true) (row : Scan.rows xs)
    (vf : valid f = true) (h : ∀ x ∈ xs, ∃ p, covers f x p) : Goal zs ts xs := by
  intro ys perm hy
  have r : Scan.rows ys := fun n hn => (perm.filter _).length_eq.symm.trans (row n hn)
  have e : ∀ x : Item, ∃ p, x ∈ ys → covers f x p := by
    intro x
    by_cases m : x ∈ ys
    · obtain ⟨p,hp⟩ := h x (perm.mem_iff.mpr m)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun hx => False.elim (m hx)⟩
  choose a ha using e
  obtain ⟨us,pu⟩ := peel (distinct r (hy.symm ▸ cap) vf ha) (xs := bases) fun p hp => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (ha _ hx).1
  have same (l : CList) (sl : l ⊆ ys) : List.Forall₂ (fun z p => sub (shared p) z = true)
      (l.map tr) (l.map a) := by
    induction l with
    | nil => exact .nil
    | cons x l ih =>
      simp only [List.map_cons]
      refine .cons (ha x (sl (by simp))).2.1 ?_
      exact (ih fun _ m => sl (List.mem_cons_of_mem _ m))
  unfold chart at ok
  have use := assign_sound ok pu (hy ▸ same ys (List.Subset.refl _) :
    List.Forall₂ (fun z p => sub (shared p) z = true) zs (ys.map a))
  refine project_sound (cs := (ys.map a).map outside) use ?_
  intro i hi
  refine ⟨_,List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp vf i hi)),?_⟩
  intro j x hx
  exact ⟨outside (a x),by simp [hx],fun b =>
    (ha x (List.mem_of_getElem? hx)).2.2 i (List.mem_filter.mpr ⟨hi,b⟩)⟩
end C1584.Geo.Structural
