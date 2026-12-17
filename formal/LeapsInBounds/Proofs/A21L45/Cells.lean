import LeapsInBounds.Proofs.A21L45.Spec
namespace A21L45
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- Agreement counts in the five blocks j, (k,l), A, u, B relative to i. -/
structure Cell where
  s : ℤ
  v : ℤ
  a : ℤ
  w : ℤ
  b : ℤ
  deriving DecidableEq, Repr

abbrev Cells := J → Cell

def agree (i j : Word) (z : J) : ℤ := if i z = j z then 1 else 0

theorem agrSize (i j : Word) : ∑ z, agree i j z = 21 - dist i j := by
  have e (x y : Bool) : (if x=y then (1:ℤ) else 0) = 1-bit (x ^^ y) := by cases x <;> cases y <;> decide
  simp [agree,e,dist,sum_sub_distrib]

theorem agrPair (i j k : Word) :
    (∑ z, agree i j z * agree i k z) = (42-dist i j-dist i k-dist j k)/2 := by
  have e (a b c : Bool) : 2*((if a=b then (1:ℤ) else 0) * (if a=c then 1 else 0)) =
      2-bit (a ^^ b)-bit (a ^^ c)-bit (b ^^ c) := by cases a <;> cases b <;> cases c <;> decide
  have eq : 2*(∑ z, agree i j z * agree i k z) = 42 - dist i j - dist i k - dist j k := by
    unfold agree; rw [mul_sum]; simp only [e,sum_sub_distrib]; simp [dist]
  omega

theorem agrBit (i j : Word) (z : J) : 0 ≤ agree i j z ∧ agree i j z ≤ 1 := by
  unfold agree; split <;> decide

theorem selfWord (i : Word) : dist i i = 0 := by simp [dist,bit]
theorem flipWord (i j : Word) : dist i j = dist j i := by
  unfold dist; apply sum_congr rfl; intro z _; rw [Bool.xor_comm]

def cell2 (i j k l u a0 a1 b0 b1 b2 b3 b4 b5 : Word) : Cells := fun z =>
  ⟨agree i j z,agree i k z + agree i l z,agree i a0 z + agree i a1 z,agree i u z,agree i b0 z + agree i b1 z + agree i b2 z + agree i b3 z + agree i b4 z + agree i b5 z⟩

def range2 (t : Cell) : Prop :=
  0 ≤ t.s ∧ t.s ≤ 1 ∧ 0 ≤ t.v ∧ t.v ≤ 2 ∧ 0 ≤ t.a ∧ t.a ≤ 2 ∧
  0 ≤ t.w ∧ t.w ≤ 1 ∧ 0 ≤ t.b ∧ t.b ≤ 6

structure Counts2 (c : Cells) : Prop where
  valid : ∀ z, range2 (c z)
  hs : (∑ z, ((c z).s)) = 5
  hv : (∑ z, ((c z).v)) = 10
  ha : (∑ z, ((c z).a)) = 14
  hw : (∑ z, ((c z).w)) = 11
  hb : (∑ z, ((c z).b)) = 66
  hss : (∑ z, (((c z).s)*((c z).s))) = 5
  hsv : (∑ z, (((c z).s)*((c z).v))) = 0
  hsa : (∑ z, (((c z).s)*((c z).a))) = 2
  hsw : (∑ z, (((c z).s)*((c z).w))) = 0
  hsb : (∑ z, (((c z).s)*((c z).b))) = 6
  hvv : (∑ z, (((c z).v)*((c z).v))) = 10
  hva : (∑ z, (((c z).v)*((c z).a))) = 4
  hvw : (∑ z, (((c z).v)*((c z).w))) = 6
  hvb : (∑ z, (((c z).v)*((c z).b))) = 36
  haa : (∑ z, (((c z).a)*((c z).a))) = 18
  haw : (∑ z, (((c z).a)*((c z).w))) = 8
  hab : (∑ z, (((c z).a)*((c z).b))) = 48
  hww : (∑ z, (((c z).w)*((c z).w))) = 11
  hwb : (∑ z, (((c z).w)*((c z).b))) = 36
  hbb : (∑ z, (((c z).b)*((c z).b))) = 246

def types2 : List Cell := [
  ⟨0,0,1,0,6⟩, ⟨0,0,1,1,4⟩, ⟨0,0,2,0,5⟩, ⟨0,0,2,1,3⟩, ⟨0,1,0,0,5⟩, ⟨0,1,0,1,3⟩, ⟨0,1,1,0,4⟩, ⟨0,1,1,0,5⟩, ⟨0,1,1,1,2⟩, ⟨0,1,1,1,3⟩, ⟨1,0,0,0,1⟩, ⟨1,0,0,0,2⟩, ⟨1,0,1,0,1⟩]

def score2 (t : Cell) : ℤ :=
  130 -124*t.s -58*t.v -31*t.a -66*t.w -39*t.b +46*(t.s*t.v) +24*(t.s*t.a) +62*(t.s*t.w) +30*(t.s*t.b) +8*(t.v*t.v) +8*(t.v*t.a) +16*(t.v*t.w) +8*(t.v*t.b) +3*(t.a*t.a) +8*(t.a*t.w) +4*(t.a*t.b) +12*(t.w*t.b) +3*(t.b*t.b)

theorem allowed2 (t : Cell) (ht : range2 t) :
    0 ≤ score2 t ∧ (score2 t = 0 → t ∈ types2) := by
  have h : ∀ v0 : Fin 2, ∀ v1 : Fin 3, ∀ v2 : Fin 3, ∀ v3 : Fin 2, ∀ v4 : Fin 7,
      let q : Cell := ⟨v0.val,v1.val,v2.val,v3.val,v4.val⟩
      0 ≤ score2 q ∧ (score2 q = 0 → q ∈ types2) := by decide +kernel
  unfold range2 at ht
  have u := h ⟨t.s.toNat,by omega⟩ ⟨t.v.toNat,by omega⟩ ⟨t.a.toNat,by omega⟩ ⟨t.w.toNat,by omega⟩ ⟨t.b.toNat,by omega⟩
  have e : (⟨t.s.toNat,t.v.toNat,t.a.toNat,t.w.toNat,t.b.toNat⟩ : Cell) = t := by
    rw [Int.toNat_of_nonneg (show 0 ≤ t.s by omega),Int.toNat_of_nonneg (show 0 ≤ t.v by omega),Int.toNat_of_nonneg (show 0 ≤ t.a by omega),Int.toNat_of_nonneg (show 0 ≤ t.w by omega),Int.toNat_of_nonneg (show 0 ≤ t.b by omega)]
  exact e ▸ (show 0 ≤ score2 ⟨t.s.toNat,t.v.toNat,t.a.toNat,t.w.toNat,t.b.toNat⟩ ∧
    (score2 ⟨t.s.toNat,t.v.toNat,t.a.toNat,t.w.toNat,t.b.toNat⟩ = 0 →
    (⟨t.s.toNat,t.v.toNat,t.a.toNat,t.w.toNat,t.b.toNat⟩ : Cell) ∈ types2) from u)

theorem support2 {c : Cells} (h : Counts2 c) (z : J) : c z ∈ types2 := by
  have total : ∑ p, score2 (c p) = 0 := by
    simp only [score2,sum_add_distrib,sum_sub_distrib,← mul_sum,
      h.hs,h.hv,h.ha,h.hw,h.hb,h.hsv,h.hsa,h.hsw,h.hsb,h.hvv,h.hva,h.hvw,h.hvb,h.haa,h.haw,h.hab,h.hwb,h.hbb]
    norm_num
  have m := (sum_eq_zero_iff_of_nonneg (fun p _ => (allowed2 (c p) (h.valid p)).1)).mp total
  exact (allowed2 (c z) (h.valid z)).2 (m z (mem_univ _))

def cell3 (i j k l u a0 a1 a2 b0 b1 b2 b3 b4 : Word) : Cells := fun z =>
  ⟨agree i j z,agree i k z + agree i l z,agree i a0 z + agree i a1 z + agree i a2 z,agree i u z,agree i b0 z + agree i b1 z + agree i b2 z + agree i b3 z + agree i b4 z⟩

def range3 (t : Cell) : Prop :=
  0 ≤ t.s ∧ t.s ≤ 1 ∧ 0 ≤ t.v ∧ t.v ≤ 2 ∧ 0 ≤ t.a ∧ t.a ≤ 3 ∧
  0 ≤ t.w ∧ t.w ≤ 1 ∧ 0 ≤ t.b ∧ t.b ≤ 5

structure Counts3 (c : Cells) : Prop where
  valid : ∀ z, range3 (c z)
  hs : (∑ z, ((c z).s)) = 5
  hv : (∑ z, ((c z).v)) = 10
  ha : (∑ z, ((c z).a)) = 21
  hw : (∑ z, ((c z).w)) = 11
  hb : (∑ z, ((c z).b)) = 55
  hss : (∑ z, (((c z).s)*((c z).s))) = 5
  hsv : (∑ z, (((c z).s)*((c z).v))) = 0
  hsa : (∑ z, (((c z).s)*((c z).a))) = 3
  hsw : (∑ z, (((c z).s)*((c z).w))) = 0
  hsb : (∑ z, (((c z).s)*((c z).b))) = 5
  hvv : (∑ z, (((c z).v)*((c z).v))) = 10
  hva : (∑ z, (((c z).v)*((c z).a))) = 6
  hvw : (∑ z, (((c z).v)*((c z).w))) = 6
  hvb : (∑ z, (((c z).v)*((c z).b))) = 30
  haa : (∑ z, (((c z).a)*((c z).a))) = 33
  haw : (∑ z, (((c z).a)*((c z).w))) = 12
  hab : (∑ z, (((c z).a)*((c z).b))) = 60
  hww : (∑ z, (((c z).w)*((c z).w))) = 11
  hwb : (∑ z, (((c z).w)*((c z).b))) = 30
  hbb : (∑ z, (((c z).b)*((c z).b))) = 175

def types3 : List Cell := [
  ⟨0,0,2,0,5⟩, ⟨0,0,2,1,3⟩, ⟨0,1,0,1,2⟩, ⟨0,1,0,1,3⟩, ⟨0,1,1,0,3⟩, ⟨0,1,1,0,4⟩, ⟨0,1,1,1,1⟩, ⟨0,1,1,1,2⟩, ⟨1,0,0,0,1⟩, ⟨1,0,0,0,2⟩, ⟨1,0,1,0,0⟩, ⟨1,0,1,0,1⟩]

def score3 (t : Cell) : ℤ :=
  112 -108*t.s -89*t.v -41*t.a -52*t.w -28*t.b +68*(t.s*t.v) +32*(t.s*t.a) +50*(t.s*t.w) +22*(t.s*t.b) +19*(t.v*t.v) +18*(t.v*t.a) +22*(t.v*t.w) +10*(t.v*t.b) +5*(t.a*t.a) +10*(t.a*t.w) +4*(t.a*t.b) +8*(t.w*t.b) +2*(t.b*t.b)

theorem allowed3 (t : Cell) (ht : range3 t) :
    0 ≤ score3 t ∧ (score3 t = 0 → t ∈ types3) := by
  have h : ∀ v0 : Fin 2, ∀ v1 : Fin 3, ∀ v2 : Fin 4, ∀ v3 : Fin 2, ∀ v4 : Fin 6,
      let q : Cell := ⟨v0.val,v1.val,v2.val,v3.val,v4.val⟩
      0 ≤ score3 q ∧ (score3 q = 0 → q ∈ types3) := by decide +kernel
  unfold range3 at ht
  have u := h ⟨t.s.toNat,by omega⟩ ⟨t.v.toNat,by omega⟩ ⟨t.a.toNat,by omega⟩ ⟨t.w.toNat,by omega⟩ ⟨t.b.toNat,by omega⟩
  have e : (⟨t.s.toNat,t.v.toNat,t.a.toNat,t.w.toNat,t.b.toNat⟩ : Cell) = t := by
    rw [Int.toNat_of_nonneg (show 0 ≤ t.s by omega),Int.toNat_of_nonneg (show 0 ≤ t.v by omega),Int.toNat_of_nonneg (show 0 ≤ t.a by omega),Int.toNat_of_nonneg (show 0 ≤ t.w by omega),Int.toNat_of_nonneg (show 0 ≤ t.b by omega)]
  exact e ▸ (show 0 ≤ score3 ⟨t.s.toNat,t.v.toNat,t.a.toNat,t.w.toNat,t.b.toNat⟩ ∧
    (score3 ⟨t.s.toNat,t.v.toNat,t.a.toNat,t.w.toNat,t.b.toNat⟩ = 0 →
    (⟨t.s.toNat,t.v.toNat,t.a.toNat,t.w.toNat,t.b.toNat⟩ : Cell) ∈ types3) from u)

theorem support3 {c : Cells} (h : Counts3 c) (z : J) : c z ∈ types3 := by
  have total : ∑ p, score3 (c p) = 0 := by
    simp only [score3,sum_add_distrib,sum_sub_distrib,← mul_sum,
      h.hs,h.hv,h.ha,h.hw,h.hb,h.hsv,h.hsa,h.hsw,h.hsb,h.hvv,h.hva,h.hvw,h.hvb,h.haa,h.haw,h.hab,h.hwb,h.hbb]
    norm_num
  have m := (sum_eq_zero_iff_of_nonneg (fun p _ => (allowed3 (c p) (h.valid p)).1)).mp total
  exact (allowed3 (c z) (h.valid z)).2 (m z (mem_univ _))
end A21L45