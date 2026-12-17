import LeapsInBounds.Proofs.A21L45.Witness
namespace A21L45.Energy
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

structure Group (i : Word) (c : Cells) (G : Finset Word) (f : Cell → ℤ)
    (n d : ℤ) (u : Cell) : Prop where
  size : (G.card : ℤ) = n
  total : ∀ z, ∑ x ∈ G, agree i x z = f (c z)
  anchor : ∀ x ∈ G, dist i x = d
  apart : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → dist x y = 10
  s : ∀ x ∈ G, ∑ z, agree i x z * (c z).s = u.s
  v : ∀ x ∈ G, ∑ z, agree i x z * (c z).v = u.v
  a : ∀ x ∈ G, ∑ z, agree i x z * (c z).a = u.a
  w : ∀ x ∈ G, ∑ z, agree i x z * (c z).w = u.w
  b : ∀ x ∈ G, ∑ z, agree i x z * (c z).b = u.b

def Cross (G H : Finset Word) := ∀ x ∈ G, ∀ y ∈ H, dist x y = 10

variable {i : Word} {c : Cells} {G : Finset Word} {f : Cell → ℤ} {n d : ℤ} {u : Cell}

theorem Group.usage (h : Group i c G f n d u) (v : Cell) :
    ∑ x ∈ G, part c (agree i x) v = freq c v * f v := by
  unfold part freq; rw [sum_comm, sum_mul]; apply sum_congr rfl; intro z _
  rw [← mul_sum,h.total]; unfold hit; split
  · rename_i e; rw [e]
  · simp

theorem Group.box (h : Group i c G f n d u) {x : Word} (hx : x ∈ G) (v : Cell) :
    0 ≤ part c (agree i x) v ∧ part c (agree i x) v ≤ freq c v ∧
    part c (agree i x) v ≤ freq c v * f v ∧
    freq c v - part c (agree i x) v ≤ freq c v * (n-f v) := by
  have hn (y : Word) : 0 ≤ part c (agree i y) v := by
    apply sum_nonneg; intro z _; unfold hit; split <;> simp [agrBit]
  have hl (y : Word) : part c (agree i y) v ≤ freq c v := by
    apply sum_le_sum; intro z _; unfold hit; split <;> simp [agrBit]
  refine ⟨hn x, hl x, ?_, ?_⟩
  · rw [← h.usage]; exact single_le_sum (f := fun y => part c (agree i y) v) (fun y _ => hn y) hx
  · have g := single_le_sum (f := fun y => freq c v - part c (agree i y) v)
        (fun y _ => sub_nonneg.mpr (hl y)) hx
    rw [sum_sub_distrib,h.usage,sum_const,nsmul_eq_mul,h.size] at g
    convert g using 1; ring

theorem cover {vs : List Cell} {ms : List ℤ} (hn : vs.Nodup) (hm : vs.map (freq c) = ms)
    (ht : ms.sum = 21) (z : J) : c z ∈ vs := by
  have ht' := collect c (fun _ => 1) vs
  have e : part c (fun _ => 1) = freq c := by funext v; simp [part,freq]
  simp only [e,hm,ht,mul_one,hit_le _ _ hn] at ht'
  by_contra bad
  have l : (∑ j : J, if c j ∈ vs then (1:ℤ) else 0) < ∑ _ : J, (1:ℤ) := by
    apply sum_lt_sum
    · intro j _; split <;> decide
    · exact ⟨z,mem_univ _,by simp [bad]⟩
  rw [← ht'] at l; simp at l

theorem weight (c : Cells) (g : J → ℤ) (vs : List Cell) (hn : vs.Nodup)
    (hc : ∀ z, c z ∈ vs) (a : Cell → ℤ) :
    (vs.map (fun v => part c g v * a v)).sum = ∑ z, g z * a (c z) := by
  have w : (fun v => part c g v * a v) = part c (fun z => g z * a (c z)) := by
    funext v; unfold part; rw [sum_mul]; apply sum_congr rfl; intro z _
    unfold hit; split
    · rename_i e; simp [e]
    · simp
  rw [w,collect]; simp only [hit_le _ _ hn, hc, ite_true, one_mul]

def occ (q v : List ℤ) : ℤ := if q = v then 1 else 0
def pop (G : Finset Word) (p : Word → List ℤ) (v : List ℤ) : ℤ := ∑ x ∈ G, occ (p x) v

theorem popcard (G : Finset Word) (p : Word → List ℤ) (v : List ℤ) :
    pop G p v = ((G.filter fun x => p x = v).card : ℤ) := by
  simp [pop,occ]

theorem popNN (G : Finset Word) (p : Word → List ℤ) (v : List ℤ) : 0 ≤ pop G p v := by
  rw [popcard]; exact Int.natCast_nonneg _

theorem pick {p : Word → List ℤ} {v : List ℤ} (h : 1 ≤ pop G p v) :
    ∃ x ∈ G, p x = v := by
  rw [popcard] at h
  have h' : 0 < (G.filter fun x => p x = v).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp h'; exact ⟨x,mem_filter.mp hx⟩

theorem pickTwo {p : Word → List ℤ} {v : List ℤ} (h : 2 ≤ pop G p v) :
    ∃ x ∈ G, p x = v ∧ ∃ y ∈ G, p y = v ∧ x ≠ y := by
  rw [popcard] at h
  have h' : 1 < (G.filter fun x => p x = v).card := by omega
  obtain ⟨x,hx,y,hy,e⟩ := one_lt_card.mp h'
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,e⟩

theorem diff {p : Word → List ℤ} {x y : Word} {s t : List ℤ} (a : p x = s) (b : p y = t)
    (e : s ≠ t) : x ≠ y := fun h => e (a.symm.trans ((congrArg p h).trans b))

theorem apartOf {x y : Word} (h : dist x y = 10) : x ≠ y := by
  intro e; subst y; rw [selfWord] at h; contradiction
end A21L45.Energy