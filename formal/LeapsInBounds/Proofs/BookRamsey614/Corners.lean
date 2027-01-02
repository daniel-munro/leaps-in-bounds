module

public import LeapsInBounds.Proofs.BookRamsey614.Entry

@[expose] public section

/-!
# Testing the square created at a deficient position
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {B : Array2} {c g i j v b r z m : ℕ}

def panel (z i j v : ℕ) := z ||| (1 <<< i) ||| (1 <<< j) ||| (1 <<< v)

theorem panel_bit (nz : z ≠ 0) (i j v t : ℕ) :
    (panel z i j v).testBit t = true ↔ ∃ r, z.testBit r = true ∧ t ∈ cell v j i r := by
  obtain ⟨u,hu⟩ : ∃ r, z.testBit r = true := by
    by_contra! e
    exact nz (zero_bits fun r h => e r h)
  simp only [panel,Nat.testBit_or,Bool.or_eq_true,single_bit,cell,mem_insert,mem_singleton]
  constructor
  · rintro (((a|a)|a)|a)
    · exact ⟨t,a,by tauto⟩
    all_goals exact ⟨u,hu,by tauto⟩
  rintro ⟨r,q,h|h|h|h⟩
  all_goals try tauto
  rw [h]
  tauto

theorem Box.inside (p : Box B v j i r) {t : ℕ} (e : t ∈ cell v j i r) : t < 18 := by
  simp only [cell,mem_insert,mem_singleton] at e
  rcases e with e|e|e|e <;> rw [e]
  exact p.one
  exact p.two
  exact (mem_both.mp p.left).1
  exact (mem_both.mp p.right).1

private theorem free_bit (bm : m < 2^18) (t : ℕ) :
    (fullMask ^^^ m).testBit t = true ↔ t < 18 ∧ m.testBit t ≠ true := by
  simp only [xor_bit,ne_eq,full_bit]
  have e := @bit_lt m t bm
  tauto

private theorem away (bm : m < 2^18) (hb : b < 18) (nb : m.testBit b ≠ true) (t : ℕ) :
    ((fullMask ^^^ m) ^^^ (1 <<< b)).testBit t = true ↔
      (t < 18 ∧ m.testBit t ≠ true) ∧ t ≠ b := by
  by_cases e : t = b
  · subst t
    simp only [xor_bit,ne_eq,single_bit,full_bit,hb,nb]
    tauto
  rw [xor_bit]
  simp only [ne_eq,single_bit,free_bit bm,e]
  tauto

theorem disjoint_test (l : Layout c B) (known : Known B g) (hc : c = 3)
    (hv : v ≤ 1) (q : Box B v j i r) (bm : m < 2^18) (nb : m.testBit (1-v) ≠ true)
    (sub : ∀ t ∈ cell v j i r, m.testBit t = true) :
    atMostOne g ((fullMask ^^^ m) ^^^ (1 <<< (1-v)))
      (rowBits g (1-v) &&& (fullMask ^^^ m)) = true := by
  have hb : 1-v < 18 := by omega
  apply atMostOne_of (bound_bits fun t a => ((away bm hb nb t).mp a).1.1)
    (Nat.and_le_left.trans_lt (small_row _ _))
  intro u hu x y ux vx uy vy
  obtain ⟨⟨un,um⟩,ne⟩ := (away bm hb nb u).mp hu
  rw [Nat.testBit_and,Bool.and_eq_true,free_bit bm] at vx vy
  by_contra d
  have p : Box B (1-v) u x y := ⟨hb,un,ne.symm,
    mem_both.mpr ⟨vx.2.1,(known _ hb _ vx.1).2,(known _ un _ ux).2⟩,
    mem_both.mpr ⟨vy.2.1,(known _ hb _ vy.1).2,(known _ un _ uy).2⟩,d⟩
  apply l.meet hc _ _ _ _ _ _ _ hv q p
  refine disjoint_left.mpr fun t ht ha => ?_
  have w := sub t ht
  simp only [cell,mem_insert,mem_singleton] at ha
  rcases ha with h|h|h|h <;> rw [h] at w
  exact nb w
  exact um w
  exact vx.2.2 w
  exact vy.2.2 w

theorem Entry.cornerOK (p : Entry c B g i j) (hc : 2 ≤ c) (hv : v ≤ 1)
    (e : c = 2 → v = 0) :
    corner c g i j (rowBits g i) (rowBits g j) v = true := by
  let z := rowBits g v &&& rowBits g j
  by_cases t : (rowBits g i).testBit v = true
  case neg => simp [corner,t]
  by_cases a : z = 0
  · simp [corner,t,show rowBits g v &&& rowBits g j = 0 from a]
  have vn : v < 18 := by omega
  have b (r : ℕ) (hr : z.testBit r = true) : Box B v j i r := by
    unfold z at hr
    rw [Nat.testBit_and,Bool.and_eq_true] at hr
    have ne : v ≠ j := by rintro rfl;rw [p.miss] at t; contradiction
    have di : i ≠ r := by rintro rfl;rw [p.other] at hr; simp at hr
    have vi := (p.props.symm v i).trans (p.known i p.ii _ t).2
    obtain ⟨rn,vr⟩ := p.known v vn r hr.1
    exact ⟨vn,p.jj,ne,mem_both.mpr ⟨p.ii,vi,p.swap.edge⟩,
      mem_both.mpr ⟨rn,vr,(p.known j p.jj r hr.2).2⟩,di⟩
  obtain ⟨r,hr⟩ : ∃ r, z.testBit r = true := by
    by_contra! u
    exact a (zero_bits fun r w => u r w)
  let m := panel z i j v
  have bm : m < 2^18 := by
    apply bound_bits
    intro s h
    obtain ⟨w,f,g⟩ := (panel_bit a i j v s).mp h
    exact (b w f).inside g
  have nb : m.testBit (1-v) ≠ true := by
    intro h
    obtain ⟨w,f,g⟩ := (panel_bit a i j v (1-v)).mp h
    exact (p.props.rule v j i w hc hv e (b _ f)).2.1 g
  have sub (s) (h : s ∈ cell v j i r) : m.testBit s = true :=
    (panel_bit a i j v _).mpr ⟨r,hr,h⟩
  obtain ⟨nc,_,d⟩ := p.props.rule v j i r hc hv e (b r hr)
  have nbb : (rowBits g v &&& rowBits g j ||| (1 <<< i) ||| (1 <<< j) ||| (1 <<< v)).testBit (1-v) ≠ true := nb
  unfold corner
  simp only [t,Bool.not_true,Bool.false_eq_true,ite_false,beq_iff_eq,
    show rowBits g v &&& rowBits g j ≠ 0 from a,nc,nbb]
  by_cases k : c = 4
  · rw [ite_eq_left k]; exact sub _ (d k)
  rw [ite_eq_right k]
  have l := p.props.type
  exact disjoint_test p.props p.known (by omega) hv (b r hr) bm nb sub
end LeapsInBounds.Proofs.BookRamsey614
