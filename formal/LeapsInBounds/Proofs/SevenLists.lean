import LeapsInBounds.Proofs.SevenMask

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY

/-- An independent set, recorded by its bit pattern and cardinality. -/
structure Item where
  code : ℕ
  size : ℕ
  deriving DecidableEq, Repr

def push0 (x : Item) : Item := ⟨Nat.bit false x.code,x.size⟩
def push1 (x : Item) : Item := ⟨Nat.bit true x.code,x.size+1⟩

def picks : List ℕ → List Item
  | [] => [⟨0,0⟩]
  | m::ds =>
    let p := picks ds
    p.map push0 ++ (p.filter fun x => m &&& x.code == 0).map push1

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}


def item (xs : List V) (S : Finset V) : Item := ⟨mask xs S,S.card⟩
def linkItem (G : SimpleGraph V) [DecidableRel G.Adj] (xs : List V) (x : V) : Item :=
  item xs (nb G xs.toFinset x)

theorem add_empty (u : x ∉ S) : item (x::xs) S = push0 (item xs S) := by
  simp [item,mask,tag,u,push0]

theorem add_member (u : x ∉ S) (v : x ∉ xs.toFinset) :
    item (x::xs) (insert x S) = push1 (item xs S) := by
  have eq : mask (x::xs) (insert x S) = Nat.bit true (mask xs S) := by
    change Nat.bit (decide (x ∈ insert x S)) (mask xs (insert x S)) = _
    rw [mask_insert v,decide_eq_true (mem_insert_self _ _)]
  rw [item,eq,card_insert_of_notMem u]
  rfl

theorem picks_intro (nd : xs.Nodup) (sub : S ⊆ xs.toFinset) (st : Stable G S) :
    item xs S ∈ picks (deck G xs) := by
  induction xs generalizing S with
  | nil =>
    have : S = ∅ := by simpa using sub
    subst S
    exact List.mem_singleton.mpr (by simp [item,mask,tag])
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    have ex : x ∉ xs.toFinset := by simpa
    rw [deck,picks,List.mem_append]
    rw [List.toFinset_cons] at sub
    by_cases h : x ∈ S
    · right
      have v : S.erase x ⊆ xs.toFinset := by
        intro y he
        exact (mem_insert.mp (sub (mem_erase.mp he).2)).resolve_left (mem_erase.mp he).1
      refine List.mem_map.mpr ⟨item xs (S.erase x),List.mem_filter.mpr ⟨ih hn v (st.mono
        (erase_subset x S)),beq_iff_eq.mpr ?_⟩,?_⟩
      · exact (row_zero v).mpr fun y hy => st x h y (mem_erase.mp hy).2
      · rw [←add_member (notMem_erase x S) ex,insert_erase h]
    · left
      have v : S ⊆ xs.toFinset := by
        intro y he
        exact (mem_insert.mp (sub he)).resolve_left (by rintro rfl;exact h he)
      exact List.mem_map.mpr ⟨_,ih hn v st,(add_empty h).symm⟩

theorem picks_out (nd : xs.Nodup) {u : Item} (hu : u ∈ picks (deck G xs)) :
    ∃ S ⊆ xs.toFinset, Stable G S ∧ item xs S = u := by
  induction xs generalizing u with
  | nil =>
    have e : u = ⟨0,0⟩ := List.mem_singleton.mp hu
    exact ⟨∅,empty_subset _,fun _ h => False.elim (notMem_empty _ h),
      by simp [e,item,mask,tag]⟩
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    have ex : x ∉ xs.toFinset := by simpa
    rw [deck,picks,List.mem_append] at hu
    rw [List.toFinset_cons]
    rcases hu with hu|hu
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      obtain ⟨S,hs,st,rfl⟩ := ih hn ha
      exact ⟨S,hs.trans (subset_insert _ _),st,add_empty (fun h => ex (hs h))⟩
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      obtain ⟨ha,e⟩ := List.mem_filter.mp ha
      obtain ⟨S,hs,st,rfl⟩ := ih hn ha
      exact ⟨insert x S,insert_subset_insert x hs,
        R36.indep_insert st ((row_zero hs).mp (beq_iff_eq.mp e)),
        add_member (fun h => ex (hs h)) ex⟩

theorem link_mem (tri : Tri G) (nd : xs.Nodup) (x : V) :
    linkItem G xs x ∈ picks (deck G xs) :=
  picks_intro nd (filter_subset _ _) (stable_nb tri _ _)

theorem link_code : (linkItem G xs x).code = row G xs x := row_mask.symm
theorem link_size : (linkItem G xs x).size = dS G xs.toFinset x := rfl

end LeapsInBounds.Proofs.Seven
