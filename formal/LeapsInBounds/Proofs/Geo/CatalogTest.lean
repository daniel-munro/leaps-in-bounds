import LeapsInBounds.Proofs.Geo.Catalog
import LeapsInBounds.Proofs.Geo.Match

namespace C1584.StarTable
namespace CatalogTest
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536

/-- The set of packed star indices in which some row contains the given
    row with the center deleted. A row missing the center gives no restriction. -/
def candidates (a : Rows) (n : Nat) (z : Fin 13) (w : Nat) : Nat :=
  if w.testBit z.val then
    unionBits a fun r =>
      (vs.filter fun j => w.testBit (z.succAbove j).val).foldr (fun j x => col r j &&& x)
        (ones n)
  else ones n

def allChoices (a : Rows) (n : Nat) (z : Fin 13) : List Nat → Nat → Bool
  | [], s => s != 0
  | r :: t, s =>
    ((expand r).map (candidates a n z)).eraseDups.all (fun v => allChoices a n z t (s &&& v))

def test (a : Rows) (n : Nat) (ts : List (List Nat)) (z : Fin 13) := ts.all fun t => allChoices a n z t (ones n)

private theorem row_match (p n : Nat) (r : Array Nat) (l : List V)
    (h : (l.foldr (fun j x => col r j &&& x) n).testBit p = true) :
    ∀ j ∈ l, (col r j).testBit p = true := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true] at h
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hm
    · exact h.1
    · exact ih h.2 _ hm

private theorem getStar (a : Rows) (n : Nat) (z : Fin 13) (g : Nat → Nat) (t : List Nat) (s : Nat)
    (hg : ∀ r ∈ t, g r ∈ expand r)
    (ok : allChoices a n z t s = true) :
    ∃ p, s.testBit p = true ∧ ∀ r ∈ t, (candidates a n z (g r)).testBit p = true := by
  induction t generalizing s with
  | nil =>
    simp [allChoices] at ok
    by_contra h
    apply ok
    apply Nat.eq_of_testBit_eq
    intro p
    simp only [Nat.zero_testBit]
    cases e : s.testBit p
    · rfl
    · exact False.elim (h ⟨p,e,by simp⟩)
  | cons r t ih =>
    rw [allChoices,List.all_eq_true] at ok
    have ht := ok _ (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨g r,hg r (by simp),rfl⟩))
    obtain ⟨p,hp,hm⟩ := ih _ (fun i hi => hg i (List.mem_cons_of_mem _ hi)) ht
    rw [Nat.testBit_and,Bool.and_eq_true] at hp
    refine ⟨p,hp.1,fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|hx
    · exact hp.2
    · exact hm i hx

def Expands (ts : List (List Nat)) (b : Fin 13 → Nat) : Prop :=
  ∃ t ∈ ts, ∃ g : Nat → Nat, (∀ r ∈ t, g r ∈ expand r) ∧
    ∀ i : Fin 8, ∃ r ∈ t, ∀ j : Fin 13, (b j).testBit i.val = true → (g r).testBit j.val = true

theorem captured {b : Fin 13 → Nat} {a : Rows} {n : Nat} {z : Fin 13} {ts : List (List Nat)}
    (h : Expands ts b) (pass : test a n ts z = true) :
    ∃ p < n, ∀ i : Fin 8, Matches a p z b i.val := by
  obtain ⟨t,ht,g,hg,sub⟩ := h
  obtain ⟨p,hp,inc⟩ := getStar a n z g t _ hg (List.all_eq_true.mp pass t ht)
  rw [ones,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hp
  refine ⟨p,hp,fun i hi => ?_⟩
  obtain ⟨r,hr,holds⟩ := sub i
  have a := inc _ hr
  rw [candidates,ite_eq_left (holds z hi),unionBit] at a
  obtain ⟨row,rmem,hit⟩ := a
  exact ⟨row,rmem,fun j hj => row_match p _ row _ hit j
    (List.mem_filter.mpr ⟨List.mem_finRange j,holds _ hj⟩)⟩

end CatalogTest
end C1584.StarTable
