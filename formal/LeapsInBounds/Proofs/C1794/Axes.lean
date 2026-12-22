module
public import LeapsInBounds.Proofs.C1794.Slice
/-! Four residual positions. Opposite pairs have the same multiplicity
among twelve weight-two columns, and hence also among the eight outside. -/
@[expose] public section
namespace C1794.Five
open Finset
variable {C : Common} {X Y : PrivateRows} {i j : Ordinary} {r a b c d : R}

structure Axes (r a b c d : R) : Prop where
  ar : a ≠ r
  br : b ≠ r
  cr : c ≠ r
  dr : d ≠ r
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

namespace Axes
variable (m : Axes r a b c d)
include m
theorem swap : Axes r c d a b :=
  ⟨m.cr,m.dr,m.ar,m.br,m.cd,m.ac.symm,m.bc.symm,m.ad.symm,m.bd.symm,m.ab⟩
theorem second : Axes r a c b d :=
  ⟨m.ar,m.cr,m.br,m.dr,m.ac,m.ab,m.ad,m.bc.symm,m.cd,m.bd⟩
theorem third : Axes r a d b c :=
  ⟨m.ar,m.dr,m.br,m.cr,m.ad,m.ab,m.ac,m.bd.symm,m.cd.symm,m.bc⟩
theorem all : univ.erase r = {a,b,c,d} := by
  have sub : ({a,b,c,d} : Finset R) ⊆ univ.erase r := by
    simp [insert_subset_iff,singleton_subset_iff,m.ar,m.br,m.cr,m.dr]
  have size : ({a,b,c,d} : Finset R).card = 4 :=
    card_eq_four.mpr ⟨a,b,c,d,m.ab,m.ac,m.ad,m.bc,m.bd,m.cd,rfl⟩
  exact (eq_of_subset_of_card_le sub (by rw [size,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin])).symm

theorem apart : Disjoint ({a,b} : Finset R) {c,d} := by
  simp [m.ac.symm,m.ad.symm,m.bc.symm,m.bd.symm]

theorem fill {E : Finset R} (n : E.card = 2) (e : r ∉ E) (u : a ∉ E)
    (v : b ∉ E) : E = {c,d} := by
  apply eq_of_subset_of_card_le _ (by rw [n,card_pair m.cd])
  intro q hq
  have hn : q ∈ univ.erase r := mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
  rw [m.all] at hn
  simp only [mem_insert,mem_singleton] at hn ⊢
  rcases hn with eq|eq|eq|eq
  · exact (u (eq ▸ hq)).elim
  · exact (v (eq ▸ hq)).elim
  · exact .inl eq
  · exact .inr eq
end Axes

theorem extend_axes (ar : a ≠ r) (br : b ≠ r) (ab : a ≠ b) : ∃ c d, Axes r a b c d := by
  have sub : ({a,b} : Finset R) ⊆ univ.erase r := by simp [insert_subset_iff,singleton_subset_iff,ar,br]
  have count : ((univ.erase r) \ ({a,b} : Finset R)).card = 2 := by
    rw [card_sdiff_of_subset sub,card_pair ab,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]
  obtain ⟨c,d,cd,eq⟩ := card_eq_two.mp count
  have off {q : R} (u : q ∈ ({c,d} : Finset R)) : q ≠ r ∧ a ≠ q ∧ b ≠ q := by
    rw [← eq] at u
    simpa [ne_comm] using u
  obtain ⟨cr,ac,bc⟩ := off (q:=c) (by simp)
  obtain ⟨dr,ad,bd⟩ := off (q:=d) (by simp)
  exact ⟨c,d,ar,br,cr,dr,ab,ac,ad,bc,bd,cd⟩

def bucket (C : Common) (r a b : R) := (C a ∩ C b) ∩ (univ \ C r)

namespace Slice
variable (s : Slice C X r)
include s

theorem balance (h : Pattern C X Y) (m : Axes r a b c d) :
    (C a ∩ C b).card = (C c ∩ C d).card := by
  have sub : C a ∪ C b ⊆ univ \ once C := by
    intro p hp
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_union.mp hp).elim (s.in_D m.ar) (s.in_D m.br)⟩
  have eq : C c ∩ C d = (univ \ once C) \ (C a ∪ C b) := by
    ext p
    constructor
    · intro hp
      have e := s.axis_pair m.cr m.dr m.cd hp
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,s.in_D m.cr (mem_inter.mp hp).1⟩,?_⟩
      intro yes
      have off : ∀ q ∈ ({a,b} : Finset R), q ≠ r → p ∉ C q := by
        intro q hq qr pq
        have t := mem_erase.mpr ⟨qr,supp_iff.mpr pq⟩
        rw [e] at t
        exact disjoint_left.mp m.apart hq t
      exact (mem_union.mp yes).elim (off a (by simp) m.ar) (off b (by simp) m.br)
    · intro hp
      obtain ⟨u,v⟩ := mem_sdiff.mp hp
      have bad := not_or.mp (mt mem_union.mpr v)
      have e := m.fill (s.two p (mem_sdiff.mp u).2) (notMem_erase _ _)
        (fun z => bad.1 (supp_iff.mp (mem_erase.mp z).2))
        (fun z => bad.2 (supp_iff.mp (mem_erase.mp z).2))
      have f {q : R} (mq : q ∈ ({c,d} : Finset R)) : p ∈ C q := by
        rw [← e] at mq
        exact supp_iff.mp (mem_erase.mp mq).2
      exact mem_inter.mpr ⟨f (by simp),f (by simp)⟩
  rw [eq,card_sdiff_of_subset sub,card_univ_sdiff,Fintype.card_fin,s.singles]
  have l := card_union_add_card_inter (C a) (C b)
  rw [h.size,h.size] at l
  omega

theorem opposite (m : Axes r a b c d) (p : i ∈ bucket C r a b) (q : j ∈ C c ∩ C d) :
    j ∈ miss C i := by
  obtain ⟨z,w⟩ := mem_inter.mp p
  have no := (mem_sdiff.mp w).2
  have ei := s.axis_pair m.ar m.br m.ab z
  have ej := s.axis_pair m.cr m.dr m.cd q
  refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩
  intro t ti tj
  have tr : t ≠ r := by rintro rfl; exact no (supp_iff.mp ti)
  have fi := mem_erase.mpr ⟨tr,ti⟩
  have fj := mem_erase.mpr ⟨tr,tj⟩
  rw [ei] at fi
  rw [ej] at fj
  exact disjoint_left.mp m.apart fi fj

theorem whole (h : Pattern C X Y) (m : Axes r a b c d) (p : i ∈ bucket C r a b) :
    bucket C r c d = C c ∩ C d := by
  apply inter_eq_left.mpr
  intro j q
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro t
  have o : j ∈ outside X :=
    (mem_union.mp (s.row ▸ t : j ∈ once C ∪ outside X)).resolve_left (s.in_D m.cr (mem_inter.mp q).1)
  have eq : miss C j = ∅ := (mem_filter.mp (out_iso h.left o)).2
  have a' := symm_miss (s.opposite m p q)
  rw [eq] at a'
  exact notMem_empty _ a'

theorem bucket_balance (h : Pattern C X Y) (m : Axes r a b c d) :
    (bucket C r a b).card = (bucket C r c d).card := by
  have le {u v w z : R} (f : Axes r u v w z) :
      (bucket C r u v).card ≤ (bucket C r w z).card := by
    by_cases pos : (bucket C r u v).Nonempty
    · obtain ⟨p,hp⟩ := pos
      rw [s.whole h f hp,← s.balance h f]
      exact card_le_card inter_subset_left
    · rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
      exact Nat.zero_le _
  exact le_antisymm (le m) (le m.swap)

end Slice
end C1794.Five
