import LeapsInBounds.Proofs.SevenPair
import LeapsInBounds.Proofs.SevenSearch

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY GY.R37

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}

variable {p q : V}

namespace Fork
variable (f : Fork G S p q)
include f

theorem unused : E2 G (middle G S p q) < 48 := by
  by_contra! bad
  have eq := f.count_side
  have lo : ∀ v ∈ side G S p q, 2 ≤ dS G (middle G S p q) v :=
    fun _ hv => (f.limits hv).1
  have h := sum_le_sum lo
  rw [sum_const,smul_eq_mul,f.three] at h
  have all : ∀ v ∈ side G S p q, dS G (middle G S p q) v = 2 := by
    have z : (∑ v ∈ side G S p q, 2:ℕ) = ∑ v ∈ side G S p q, dS G (middle G S p q) v := by
      rw [sum_const,smul_eq_mul,f.three];omega
    exact fun v hv => ((sum_eq_sum_iff_of_le lo).mp z v hv).symm
  have cross : ∀ v ∈ side G S p q, ∀ z ∈ side G S q p, G.Adj v z := by
    intro v hv z hz
    have a := f.across hv
    rw [all v hv] at a
    have b : side G S q p = nb G (side G S q p) v :=
      (eq_of_subset_of_card_le (filter_subset _ _) (by
        change _ ≤ dS G (side G S q p) v
        rw [f.rev.three]
        omega)).symm
    exact (mem_nb.mp (b ▸ hz)).2
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (side G S p q).card by rw [f.three];decide)
  have hu' := mem_nb.mp (side_sub hu)
  have hv' := mem_nb.mp (side_sub hv)
  have c := link_le f.tri f.order f.indep f.six hu'.1
    (q:=v) (mem_nonN.mpr ⟨hv'.1,ne.symm,f.tri hu'.2 hv'.2⟩)
  have d : insert p (side G S q p) ⊆ link G S u v := by
    intro z hz
    rw [mem_link]
    rcases mem_insert.mp hz with rfl|h
    · exact ⟨f.hp,hu'.2.symm,hv'.2.symm⟩
    · exact ⟨(mem_side.mp h).1.1,cross _ hu _ h,cross _ hv _ h⟩
  have g := (card_le_card d).trans c
  rw [card_insert_of_notMem (show p ∉ side G S q p from
    fun h => (mem_side.mp h).1.2.1 rfl),f.rev.three] at g
  omega

theorem link_four (hx : x ∈ link G S p q) : dS G (middle G S p q) x = 4 := by
  obtain ⟨u,a,b⟩ := mem_link.mp hx
  have e : nb G S x = insert p (insert q (nb G (middle G S p q) x)) := by
    ext z
    rw [mem_nb,mem_insert,mem_insert,mem_nb,middle,mem_nonN,mem_nonN]
    constructor
    · rintro ⟨h,w⟩
      by_cases ep : z=p
      · exact Or.inl ep
      by_cases eq : z=q
      · exact Or.inr (Or.inl eq)
      exact Or.inr (Or.inr ⟨⟨⟨h,eq,f.tri b.symm w⟩,ep,f.tri a.symm w⟩,w⟩)
    · rintro (rfl|rfl|⟨⟨⟨h,_,_⟩,_,_⟩,w⟩)
      · exact ⟨f.hp,a.symm⟩
      · exact ⟨f.rev.hp,b.symm⟩
      · exact ⟨h,w⟩
  have ep : p ∉ insert q (nb G (middle G S p q) x) := by
    intro h
    rcases mem_insert.mp h with a|b
    · exact (mem_nonN.mp f.hq).2.1 a.symm
    · exact (mem_nonN.mp (mem_nb.mp b).1).2.1 rfl
  have eq : q ∉ nb G (middle G S p q) x := fun h =>
    (mem_nonN.mp (inside_sub (mem_nb.mp h).1)).2.1 rfl
  have m := f.six x u
  rw [dS,e,card_insert_of_notMem ep,card_insert_of_notMem eq] at m
  unfold dS
  omega

theorem sum_full (hx : x ∈ middle G S p q) : dS G (middle G S p q) x +
    (dS G (link G S p q) x + (dS G (side G S p q) x + dS G (side G S q p) x)) = 6 := by
  have u := mem_nonN.mp hx
  have a := d_non (G:=G) u.1
  have b := d_non (G:=G) hx
  have c : dS G (nb G S q) x = dS G (link G S p q) x + dS G (side G S q p) x := by
    rw [common_flip (p:=p) (q:=q)]
    exact dS_split side_separate link_sub side_sub
      (by rw [f.rev.whole];exact filter_subset _ _)
  have d := f.six x (inside_S hx)
  unfold middle side at *
  omega

end Fork

end LeapsInBounds.Proofs.Seven
