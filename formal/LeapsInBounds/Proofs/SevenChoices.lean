import LeapsInBounds.Proofs.SevenAvoid

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY
def weight (L : List Item) := (L.map Item.size).sum

def key (x : Item) : ℕ := 8192*x.size+x.code

def firstKey : List Item → ℕ
  | [] => 0
  | x::_ => key x

def ordered (L : List Item) := L.Pairwise fun u v => key v ≤ key u

theorem first_le {x : Item} {L : List Item} (ord : ordered (x::L)) :
    firstKey L ≤ key x := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons y ys => exact (List.pairwise_cons.mp ord).1 y List.mem_cons_self

/-- The third coordinate is the sum of the chosen link sizes. -/
structure Partial where
  items : List Item
  paid : ℕ
  total : ℕ

def partialOf (s : List Item) (t : ℕ) (L : List Item) : Partial :=
  ⟨L,bias t s + sumVal s L,weight L⟩

def choices (D s : List Item) (l u : ℕ) :=
  (D.filter (fun x => decide (l ≤ x.size ∧ x.size ≤ u))).map (fun x => (x,value s x))

def extend (b cap : ℕ) (p : Partial) (pair : Item × ℕ) : Option Partial :=
  if firstKey p.items ≤ key pair.1 ∧ p.total + pair.1.size ≤ cap ∧
      (pair.2+p.paid) &&& b = 0 then
    some ⟨pair.1 :: p.items,pair.2+p.paid,p.total+pair.1.size⟩
  else none

def fill (pool : List (Item × ℕ)) (b cap start : ℕ) : ℕ → List Partial
  | 0 => [⟨[],start,0⟩]
  | k+1 => (fill pool b cap start k).flatMap fun p => pool.filterMap (extend b cap p)

def options (D : List ℕ) (t c lo hi cap : ℕ) : List (List Item) :=
  let s := tests t c D
  (fill (choices (picks D) s lo hi) (bars s) cap (bias t s) c).map Partial.items

theorem extend_ok {x : Item} {L s : List Item} {t cap : ℕ}
    (ord : ordered (x::L)) (vol : weight (x::L) ≤ cap)
    (h : safe s t (x::L) = true) :
    extend (bars s) cap (partialOf s t L) (x,value s x) =
      some (partialOf s t (x::L)) := by
  have w : weight (x::L) = weight L + x.size := by simp [weight,add_comm]
  have e : bias t s + sumVal s (x::L) = value s x + (bias t s + sumVal s L) := by
    simp only [sumVal,List.map_cons,List.sum_cons];omega
  rw [w] at vol
  rw [safe,beq_iff_eq,e] at h
  simp only [extend,partialOf,w,e,first_le ord,vol,h,ite_true,and_self]

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}

theorem ordered_list (E : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] (xs : List V) :
    ∃ ys : List V, ys.Nodup ∧ ys.toFinset = E ∧ ordered (links G xs ys) := by
  let f := fun a b => decide (key (linkItem G xs b) ≤ key (linkItem G xs a))
  let ys := E.toList.mergeSort f
  have hp : ys.Perm E.toList := List.mergeSort_perm _ _
  refine ⟨ys,hp.symm.nodup E.nodup_toList,?_,?_⟩
  · ext x
    simp only [List.mem_toFinset,hp.mem_iff,mem_toList]
  · have ord := List.pairwise_mergeSort (le:=f) (by
      simp only [f,decide_eq_true_eq]
      intro a b c p q
      exact q.trans p) (by
      simp only [f,Bool.or_eq_true,decide_eq_true_eq]
      intro a b
      exact le_total _ _) E.toList
    simp only [ordered,links,List.pairwise_map]
    simpa only [f,decide_eq_true_eq] using ord

theorem fill_links {t c lo hi cap : ℕ}
    (tr : Tri G) (ht : t ≤ 7) (nd : xs.Nodup) (ne : ys.Nodup)
    (ss : xs.toFinset ⊆ S) (se : ys.toFinset ⊆ S) (sep : Disjoint xs.toFinset ys.toFinset)
    (he : Stable G ys.toFinset) (hi' : IndepLt G S (t+1))
    (range' : ∀ y ∈ ys.toFinset, lo ≤ dS G xs.toFinset y ∧ dS G xs.toFinset y ≤ hi)
    (vol : weight (links G xs ys) ≤ cap) (ord : ordered (links G xs ys)) :
    let s := tests t c (deck G xs)
    partialOf s t (links G xs ys) ∈
      fill (choices (picks (deck G xs)) s lo hi) (bars s) cap (bias t s) ys.length := by
  induction ys with
  | nil =>
    simp [partialOf,weight,sumVal,links,fill]
  | cons y ys ih =>
    let s := tests t c (deck G xs)
    have sub : ys.toFinset ⊆ (y::ys).toFinset := by rw [List.toFinset_cons];exact subset_insert _ _
    have good := safe_links (c:=c) ht nd ne ss se sep he hi'
    have small : weight (links G xs ys) ≤ cap := by
      simp only [weight,links,List.map_cons,List.sum_cons] at vol ⊢
      omega
    have prev := ih ne.of_cons (sub.trans se) (sep.mono_right sub) (he.mono sub)
      (fun z hz => range' z (sub hz)) small (List.pairwise_cons.mp ord).2
    have rng := range' y (by simp)
    have ch : (linkItem G xs y,value s (linkItem G xs y)) ∈ choices (picks (deck G xs)) s lo hi :=
      List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨link_mem tr nd y,decide_eq_true rng⟩,rfl⟩
    simp only [List.length_cons,fill]
    exact List.mem_flatMap.mpr ⟨_,prev,List.mem_filterMap.mpr ⟨_,ch,extend_ok ord vol good⟩⟩

theorem options_links {t c lo hi cap : ℕ}
    (tr : Tri G) (ht : t ≤ 7) (nd : xs.Nodup) (ne : ys.Nodup)
    (ss : xs.toFinset ⊆ S) (se : ys.toFinset ⊆ S) (sep : Disjoint xs.toFinset ys.toFinset)
    (he : Stable G ys.toFinset) (hi' : IndepLt G S (t+1))
    (range' : ∀ y ∈ ys.toFinset, lo ≤ dS G xs.toFinset y ∧ dS G xs.toFinset y ≤ hi)
    (vol : weight (links G xs ys) ≤ cap) (ord : ordered (links G xs ys)) (len : ys.length = c) :
    links G xs ys ∈ options (deck G xs) t c lo hi cap := by
  subst c
  exact List.mem_map.mpr ⟨_,fill_links (c:=ys.length) tr ht nd ne ss se sep he hi' range' vol ord,rfl⟩

end LeapsInBounds.Proofs.Seven
