import LeapsInBounds.Proofs.ZArcGrow
import LeapsInBounds.Proofs.ZOutside

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz Missing Thirteen
namespace Record
namespace Apex
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

open Cut

def gapAt (M : Large) (i : I) : F := vacant M univ i

def off (M : Large) (i : I) : ℤ := ((marked M univ i).card:ℤ) - 13

def net (M : Large) (A : F) : ℤ := ∑ i ∈ A, off M i

def energy (M : Large) : ℤ := ∑ i, off M i * off M i

structure Dense (M : Large) : Prop where
  cap : LongCap
  avoid : ClearRect M 5 5 univ univ
  big : 235 ≤ mass M univ univ

theorem swap_dense (h : Dense M) : Dense (flipBoard M) :=
  ⟨h.cap,turn h.avoid,by rw [mass_flip];exact h.big⟩

@[simp] theorem in_gapAt : j ∈ gapAt M i ↔ M i j ≠ true := by simp [gapAt]

theorem gapAt_swap : i ∈ gapAt (flipBoard M) j ↔ j ∈ gapAt M i := by
  simp [flipBoard]

theorem net_mass (M : Large) (A : F) :
    net M A = mass M A univ - (A.card:ℤ)*13 := by
  rw [net,as_sum]
  simp only [off,sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem gapAt_size (M : Large) (i : I) :
    ((gapAt M i).card:ℤ) + off M i = 5 := by
  have e := line M univ i
  rw [card_univ,Fintype.card_fin] at e
  unfold gapAt off
  omega

theorem off_min (h : Dense M) (i : I) : -1 ≤ off M i := by
  have := min_all h.cap h.avoid h.big i
  unfold off
  omega

theorem fanNet (M : Large) :
    ∑ j, net M (marked (flipBoard M) univ j) = 13*net M univ + energy M := by
  unfold net energy
  rw [left_sum (fun _ i => off M i) (flipBoard M) univ univ, mul_sum,←sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_const,nsmul_eq_mul]
  change ((marked M univ i).card:ℤ) * off M i = _
  unfold off
  ring

theorem fan_one (h : Dense M) (j : I) :
    net M (marked (flipBoard M) univ j) ≤ 1 := by
  have d := swap_dense h
  have e := fan_max d.cap d.avoid (by decide) (mem_univ j)
    (min_all d.cap d.avoid d.big j)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at e
  rw [net_mass,as_sum]
  change (∑ i ∈ marked (flipBoard M) univ j, ((marked M univ i).card:ℤ)) -
    ((marked (flipBoard M) univ j).card:ℤ) * 1 ≤ _ at e
  omega

theorem stats (h : Dense M) : net M univ = 1 ∧ energy M ≤ 5 := by
  have e := sum_le_sum (s:=univ) fun j _ => fan_one h j
  rw [fanNet,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at e
  have l : 0 ≤ energy M := sum_nonneg fun _ _ => mul_self_nonneg _
  have r : 1 ≤ net M univ := by
    rw [net_mass,card_univ,Fintype.card_fin]
    have := h.big
    omega
  omega

def rich (M : Large) : F := univ.filter fun i => 0 < off M i

@[simp] theorem in_rich : i ∈ rich M ↔ 0 < off M i := by simp [rich]

theorem some_rich (h : Dense M) : ∃ i, i ∈ rich M := by
  by_contra! f
  have w : net M univ ≤ 0 := sum_nonpos fun i _ => le_of_not_gt (fun d => f i (in_rich.mpr d))
  have := (stats h).1
  omega

theorem restrict_full (h : Dense M) (hit : ∀ i ∈ D, ∀ j ∈ A, M i j = true)
    {n : ℕ} (d : D.card+n=5) :
    ClearRect M n 5 (univ \ D) A ∧
    mass M (univ \ D) A = net (flipBoard M) A + (13-(D.card:ℤ))*A.card := by
  constructor
  · intro X e Y f x y ok
    have q : Disjoint D X := disjoint_left.mpr fun _ u v => (mem_sdiff.mp (e v)).2 u
    apply h.avoid (D ∪ X) (subset_univ _) Y (subset_univ _)
      (by rw [card_union_of_disjoint q,x,d]) y
    intro i hi j hj
    rcases mem_union.mp hi with l|l
    · exact hit i l j (f hj)
    · exact ok i l j hj
  · have a : mass M D A = (D.card:ℤ)*A.card := by
      have u (i) (hi : i ∈ D) : marked M A i = A := by
        ext j
        exact ⟨fun t => mk_sub _ _ _ t,fun t => in_mk.mpr ⟨t,hit i hi j t⟩⟩
      rw [as_sum,sum_congr (s₂:=D) (g:=fun _ => (A.card:ℤ)) rfl
        (by intro i hi;rw [u i hi]),sum_const,nsmul_eq_mul]
    have u : mass M (univ \ D) A + mass M D A = mass M univ A := by
      rw [as_sum,as_sum,as_sum,sum_sdiff (subset_univ D)]
    rw [net_mass,mass_flip]
    linarith

theorem tinyCap (cl : ClearRect M 2 5 D A) (d : D.card=15) (a : A.card=8) :
    mass M D A ≤ 79 := by
  have e := traces8 (p:=vacant M A) d a (fun i _ => vac_sub _ _ _) (by
    intro x hx y hy ne
    have f := no_seed (D:={x,y}) (P:=vacant M A x ∪ vacant M A y) cl
      (by simp [insert_subset_iff,hx,hy]) (by simp [ne]) (by
        intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl
        · exact subset_union_left
        · exact subset_union_right)
    omega)
  have r := full_sum M D A
  rw [d,a] at r
  omega

theorem triple_net (h : Dense M) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : A.card=8) (s : A ⊆ univ \ (gapAt M x ∪ gapAt M y ∪ gapAt M z)) :
    net (flipBoard M) A ≤ -1 := by
  have q : ({x,y,z} : F).card=3 := by simp [xy,xz,yz]
  obtain ⟨c,d⟩ := restrict_full h (A:=A) (D:={x,y,z}) (n:=2) (by
    intro i hi j hj
    have u := (mem_sdiff.mp (s hj)).2
    by_contra g
    apply u
    simp only [mem_insert,mem_singleton] at hi
    simp only [mem_union,in_gapAt]
    rcases hi with rfl|rfl|rfl <;> tauto) (by rw [q])
  have k := tinyCap c (by rw [card_sdiff_of_subset (subset_univ _),q];decide) a
  rw [q,a] at d
  omega


end Apex
end Record

end LeapsInBounds.Proofs.EdgeNeighborhood
