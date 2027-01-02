import LeapsInBounds.Proofs.SevenLists

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

def fromLow (D : List ℕ) (i j : ℕ) :=
  (D.getD i 0).testBit (j-i-1)

def edgeAt (D : List ℕ) (i j : ℕ) :=
  if i < j then fromLow D i j else if j < i then fromLow D j i else false

def permuted (D : List ℕ) : List ℕ → List ℕ
  | [] => []
  | i::is => tag (edgeAt D i) is :: permuted D is

def legal (D I : List ℕ) : Bool :=
  decide (I.length = D.length ∧ I.Nodup) && I.all (fun i => decide (i < D.length))

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}


theorem get_of_lt {W : Type} {l : List W} {i : ℕ} (w : W) (h : i < l.length) :
    l.getD i w = l[i] := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  rfl

omit [DecidableEq V] in
theorem low_correct {i j : ℕ} (lo : i < j) (hi : j < xs.length) :
    fromLow (deck G xs) i j =
      decide (G.Adj (xs.getD i x) (xs.getD j x)) := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      have h : j < xs.length := by simpa using hi
      cases i with
      | zero =>
        have hzero : 0 < (a::xs).length := by simp
        rw [fromLow,deck,List.getD_cons_succ,get_of_lt x h,get_of_lt x hzero]
        change (row G xs a).testBit (j+1-0-1) = decide (G.Adj a xs[j])
        rw [show j+1-0-1 = j by omega,row,tag_bit h]
      | succ i =>
        rw [fromLow,deck,List.getD_cons_succ,List.getD_cons_succ,List.getD_cons_succ,
          show j+1-(i+1)-1 = j-i-1 by omega]
        exact ih (by omega : i < j) h

omit [DecidableEq V] in
theorem edge_correct {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length) :
    edgeAt (deck G xs) i j = decide (G.Adj (xs.getD i x) (xs.getD j x)) := by
  unfold edgeAt
  split
  next h => exact low_correct h hj
  next h =>
    split
    next e =>
      rw [low_correct (x:=x) e hi]
      simp only [SimpleGraph.adj_comm]
    next e => simp [show i=j by omega]

theorem transform {W : Type} (f : ℕ → W) (P : W → Bool) (is : List ℕ) :
    tag P (is.map f) = tag (fun i => P (f i)) is := by
  induction is <;> simp_all [tag]

omit [DecidableEq V] in
theorem permuted_eq {I : List ℕ} (hi : ∀ i ∈ I, i < xs.length) :
    permuted (deck G xs) I = deck G (I.map (fun i => xs.getD i x)) := by
  induction I with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi,h⟩ := List.forall_mem_cons.mp hi
    rw [permuted,List.map_cons,deck,ih h,row,transform]
    congr 1
    exact tag_eq fun j hj => edge_correct hi (h j hj)

def Model (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (g : List ℕ) :=
  ∃ xs : List V, xs.Nodup ∧ xs.toFinset = D ∧ deck G xs = g

theorem Model.permute (x : V) {g I : List ℕ} (modl : Model G D g) (ok : legal g I = true) :
    Model G D (permuted g I) := by
  obtain ⟨xs,nd,rfl,rfl⟩ := modl
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,deck_length,List.all_eq_true] at ok
  obtain ⟨⟨len,d⟩,hi⟩ := ok
  let f := fun i => xs.getD i x
  have hn : (I.map f).Nodup := by
    refine List.Nodup.map_on ?_ d
    intro i h j k e
    dsimp [f] at e
    rw [get_of_lt x (hi _ h),get_of_lt x (hi _ k)] at e
    have v : (⟨i,hi _ h⟩ : Fin xs.length) = ⟨j,hi _ k⟩ :=
      List.nodup_iff_injective_getElem.mp nd e
    exact congrArg Fin.val v
  refine ⟨_,hn,eq_of_subset_of_card_le ?_ ?_,(permuted_eq hi).symm⟩
  · intro y h
    obtain ⟨i,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    dsimp [f]
    rw [get_of_lt x (hi _ he)]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  · rw [List.toFinset_card_of_nodup hn,List.toFinset_card_of_nodup nd,List.length_map,len]

def Covered (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (family : List (List ℕ)) :=
  ∃ g ∈ family, Model G D g

def matchList (family : List (List ℕ)) : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | g::gs, i::is => legal g i && family.contains (permuted g i) && matchList family gs is
  | _, _ => false

theorem matches_ok {gs refs family : List (List ℕ)} {g : List ℕ}
    (x : V) (good : matchList family gs refs = true) (hg : g ∈ gs) (model : Model G D g) :
    Covered G D family := by
  induction gs generalizing refs with
  | nil => simp at hg
  | cons a as ih =>
    cases refs with
    | nil => simp [matchList] at good
    | cons i is =>
      simp only [matchList,Bool.and_eq_true,List.contains_iff_mem] at good
      rcases List.mem_cons.mp hg with rfl|h
      · exact ⟨_,good.1.2,model.permute x good.1.1⟩
      · exact ih good.2 h

end LeapsInBounds.Proofs.Seven
