import LeapsInBounds.Proofs.Geo.Structural.Required
namespace C1584.Geo.Structural
open Scan
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def Bounded (ds : CList) := ∀ d ∈ ds, d.2 < 2^256

theorem lowBound (l : CList) (a : Nat) : limits a l < 2^256 := by
  induction l with
  | nil => exact (show 2^256-1 < (2:Nat)^256 by decide)
  | cons i is ih =>
    rw [limits]
    have b := Nat.lt_of_le_of_lt (Nat.and_le_left (m := load i.2 (wt (tr i &&& a)))) ih
    generalize limits a is &&& load i.2 (wt (tr i &&& a)) = n at *
    clear ih
    induction is with
    | nil => exact b
    | cons j js ind => exact Nat.lt_of_le_of_lt Nat.and_le_left ind

theorem bounds {l xs : CList} (h : Input l xs) (hs : List Nat) : Bounded (seed l hs) := by
  intro d hd
  rcases List.mem_append.mp hd with a|a
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
    exact Nat.pow_lt_pow_right (by decide) (h.bound i (by simp [hi]))
  · have b : Bounded (hs.reverse.map fun i => ((i,false),privateSet l hs i)) := by
      intro i hi
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
      exact Nat.lt_of_le_of_lt Nat.and_le_right (lowBound (mark::l) i)
    generalize hs.reverse.map (fun i => ((i,false),privateSet l hs i)) = vs at b a
    cases vs with
    | nil => contradiction
    | cons x vs =>
      rcases List.mem_cons.mp a with rfl|a
      · exact Nat.lt_of_le_of_lt Nat.and_le_left (b x (by simp))
      · exact b d (by simp [a])

theorem boundToggle {ds : CList} (h : Bounded ds) (i m : Nat) : Bounded (toggle ds i m) := by
  induction ds generalizing i with
  | nil => cases i <;> exact h
  | cons d ds ih =>
    intro x hx
    cases i with
    | zero =>
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Nat.lt_of_le_of_lt Nat.and_le_left (h d (by simp))
      · exact h x (by simp [hx])
    | succ i =>
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h x (by simp)
      · exact ih (fun j hj => h j (by simp [hj])) i x hx

theorem splitBox {xs ds : CList} (v : List.Forall₂ allows xs ds)
    (b : ∀ x ∈ xs, x.2 < 256) (i m : Nat) :
    List.Forall₂ allows xs (toggle ds i m) ∨ List.Forall₂ allows xs (toggle ds i (ones ^^^ m)) := by
  induction v generalizing i with
  | nil => cases i <;> exact .inl .nil
  | @cons x d xs ds a v ih =>
    cases i with
    | zero =>
      cases e : m.testBit x.2 with
      | false =>
        refine .inr (.cons ⟨a.1,?_⟩ v)
        change (d.2 &&& (ones ^^^ m)).testBit x.2 = true
        rw [Nat.testBit_and,a.2,Nat.testBit_xor,validOnes (b _ (by simp)),e]
        rfl
      | true =>
        refine .inl (.cons ⟨a.1,?_⟩ v)
        change (d.2 &&& m).testBit x.2 = true
        rw [Nat.testBit_and,a.2,e,Bool.and_self]
    | succ i =>
      rcases ih (fun j hj => b j (by simp [hj])) i with r|r
      · exact .inl (.cons a r)
      · exact .inr (.cons a r)

theorem countMono {xs ds : CList} {p q : Item → Bool}
    (v : List.Forall₂ allows xs ds)
    (step : ∀ x ∈ xs, ∀ d, allows x d → p x = true → q d = true) :
    (xs.filter p).length ≤ (ds.filter q).length := by
  induction v with
  | nil => exact le_rfl
  | @cons x d xs ds a v ih =>
    have t := ih (fun j hj => step j (by simp [hj]))
    have f := step x (by simp) d a
    simp only [List.filter_cons]
    split <;> split <;> grind

theorem rowOk {xs ds : CList} (v : List.Forall₂ allows xs ds) (h : Live xs) (i : Nat) :
    badRow ds i ≠ true := by
  intro no
  simp only [badRow,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at no
  have ri := no.1
  have eq := h.rows i (List.mem_range.mpr ri)
  have part (x : Item) (hx : x ∈ xs) (d : Item) (a : allows x d) :
      d.2 &&& rowBits i (x.2.testBit i) ≠ 0 := by
    intro z
    have t := congrArg (fun m : Nat => m.testBit x.2) z
    simp only [Nat.testBit_and,a.2,rowBits,memo_eq 3 _ _ ri,Bool.true_and] at t
    rw [(bitsBit (fun b => b.testBit i == x.2.testBit i) x.2).mpr ⟨h.good _ hx,beq_self_eq_true _⟩] at t
    simp at t
  rcases no.2 with fail|fail
  · change 7 < _ at fail
    have ub (l b : CList) (a : List.Forall₂ allows l b) (sub : l ⊆ xs) :
        (b.filter fun d => d.2 &&& rowBits i false == 0).length ≤
        (l.filter fun x => x.2.testBit i).length := by
      induction a with
      | nil => exact le_rfl
      | @cons x d l b m a ih =>
        have t := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
        have f := part x (sub (by simp)) d m
        simp only [List.filter_cons,beq_iff_eq]
        split <;> split <;> grind
    exact (not_le.mpr fail) ((ub xs ds v (List.Subset.refl _)).trans eq.le)
  · apply (not_le.mpr fail)
    rw [← eq]
    apply countMono v
    intro x hx d a m
    have p := part x hx d a
    rw [m] at p
    exact bne_iff_ne.mpr p

theorem minOk {x d : Item} (a : allows x d) (b : d.2 < 2^256) : least d ≤ wt x.2 := by
  have m : x.2 ∈ masks d := choicesMem a.2 b
  unfold least
  generalize masks d = l at *
  induction l with
  | nil => contradiction
  | cons i is ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp m with e|m
    · rw [e]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih m)

theorem budgetOk {xs ds : CList} (v : List.Forall₂ allows xs ds) (b : Bounded ds) :
    (ds.map least).sum ≤ (xs.map fun x => wt x.2).sum := by
  induction v with
  | nil => exact le_rfl
  | cons a _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (minOk a (b _ (by simp))) (ih fun _ m => b _ (List.mem_cons_of_mem _ m))

theorem subBit {a b i : Nat} (h : sub a b = true) (m : a.testBit i = true) :
    b.testBit i = true := by
  have z := congrArg (fun x : Nat => x.testBit i) (eq_of_beq h)
  simpa only [Nat.testBit_and,m,Bool.true_and] using z

theorem allBits {s f : List Nat} {b : Nat} (vf : valid f = true) (hs : s ⊆ List.range 8)
    (h : (containsAll s f).testBit b = true) : ∀ i ∈ s, b.testBit (atF f i) = true := by
  unfold containsAll at h
  induction s with
  | nil => simp
  | cons a s ih =>
    have bd : atF f a < 2^3 := of_decide_eq_true (List.all_eq_true.mp vf a (hs (by simp)))
    rw [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true,rowBits,memo_eq 3 _ _ bd,bitsBit] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · exact eq_of_beq h.2.2
    · exact ih (fun _ hm => hs (List.mem_cons_of_mem _ hm)) h.1 _ m

theorem realPlane {x d : Item} {f : List Nat} (vf : valid f = true) (m : allows x d)
    (h : ordinaryBox f d = true) : ∃ p, covers f x p := by
  have bit := subBit (i := x.2) h m.2
  change (planesAt f (tr d)).testBit x.2 = true at bit
  rw [show tr d = tr x from congrArg Prod.fst m.1.symm, planesAt] at bit
  suffices ∀ l : List Nat, l ⊆ bases →
      (l.foldr (fun p z => if sub (shared p) (tr x) then z ||| containsAll (indices p) f
        else z) 0).testBit x.2 = true → ∃ p, covers f x p from
    this bases (List.Subset.refl _) bit
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro s
    specialize ih (fun _ hm => s (List.mem_cons_of_mem _ hm))
    rw [List.foldr_cons]
    split
    · rename_i ha
      rw [Nat.testBit_or,Bool.or_eq_true]
      exact fun u => u.elim ih (fun v => ⟨a,s (by simp),ha,allBits vf List.filter_sublist.subset v⟩)
    · exact ih

theorem pointwiseSound {xs ds : CList} {bs : List Nat} (a : List.Forall₂ allows xs ds)
    (ok : pointwise ds bs = true) : List.Forall₂ under xs (drawRows ds bs) := by
  induction a generalizing bs with
  | nil => cases bs <;> exact .nil
  | @cons x d xs ds b _ ih =>
    cases bs with
    | nil => simp [pointwise] at ok
    | cons i bs =>
      rw [pointwise,Bool.and_eq_true] at ok
      refine .cons ⟨congrArg Prod.fst b.1,fun j hj hit => ?_⟩ (ih ok.2)
      have u := subBit (i := x.2) ok.1 b.2
      have t := allBits (f := List.range 8) (by decide) List.filter_sublist.subset u j
        (List.mem_filter.mpr ⟨hj,hit⟩)
      simpa [atF,List.getElem?_range (List.mem_range.mp hj)] using t
end C1584.Geo.Structural
