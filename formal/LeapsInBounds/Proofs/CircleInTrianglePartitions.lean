module

public import LeapsInBounds.Proofs.CircleInTriangleBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Eight, eleven and twelve unit disks in an equilateral triangle

Melissen (1993), §§2.3 and 2.5 proves the bounds for eight and twelve. For eight disks
we reconstruct the partition and the additional midpoint cut. For twelve
we use a symmetric thirteen-piece cover with a forbidden quadruple at
each corner, inspired by Graham (1967), Figures 11–14, and Melissen.

The proof for eleven centers uses the landmarks of Melissen (1994)
and a cyclic ordering argument on a polygonal subdivision.

P records distances to the sides of the triangle of centers after
rescaling to a fixed height. Squared Euclidean distances are two thirds
of the squared distances between these triples. The common lemmas
handle normalization, subdivision and diameter comparisons.

Prepared by OpenAI Codex for Leaps in Bounds.
-/

namespace LeapsInBounds.Proofs.CircleInTrianglePartitions
open LeapsInBounds CircleInTriangle CircleInTriangleBasic

private structure P where
  x : ℝ
  y : ℝ
  z : ℝ

private def Close (p q : P) : Prop :=
  (p.x-q.x)^2 + (p.y-q.y)^2 + (p.z-q.z)^2 ≤ 6

private def Tri (a b c p : P) : Prop :=
  ∃ i j k : ℝ, 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ i+j+k = 1 ∧
    p.x = i*a.x+j*b.x+k*c.x ∧ p.y = i*a.y+j*b.y+k*c.y ∧ p.z = i*a.z+j*b.z+k*c.z

private def Interior (a b c p : P) : Prop :=
  ∃ i j k : ℝ, 0 < i ∧ 0 < j ∧ 0 < k ∧ i+j+k = 1 ∧
    p.x = i*a.x+j*b.x+k*c.x ∧ p.y = i*a.y+j*b.y+k*c.y ∧ p.z = i*a.z+j*b.z+k*c.z

private def MidSeg (a b p : P) : Prop :=
  ∃ i j : ℝ, 0 < i ∧ 0 < j ∧ i+j = 1 ∧
    p.x = i*a.x+j*b.x ∧ p.y = i*a.y+j*b.y ∧ p.z = i*a.z+j*b.z

/-! ## Subdividing a triangle by a point in its interior or on an edge -/

private lemma fan {a b c d p : P} (inner : Interior a b c d) (hp : Tri a b c p) :
    Tri a b d p ∨ Tri b c d p ∨ Tri c a d p := by
  obtain ⟨u,v,w,hu,hv,hw,hs,dx,dy,dz⟩ := inner
  obtain ⟨i,j,k,hi,hj,hk,ht,px,py,pz⟩ := hp
  let t := min (i/u) (min (j/v) (k/w))
  have tn : 0 ≤ t := le_min (div_nonneg hi hu.le)
    (le_min (div_nonneg hj hv.le) (div_nonneg hk hw.le))
  have ti : t ≤ i/u := min_le_left _ _
  have tj : t ≤ j/v := (min_le_right _ _).trans (min_le_left _ _)
  have tk : t ≤ k/w := (min_le_right _ _).trans (min_le_right _ _)
  let I := i-t*u
  let J := j-t*v
  let K := k-t*w
  have hI : 0 ≤ I := sub_nonneg.mpr ((le_div_iff₀ hu).mp ti)
  have hJ : 0 ≤ J := sub_nonneg.mpr ((le_div_iff₀ hv).mp tj)
  have hK : 0 ≤ K := sub_nonneg.mpr ((le_div_iff₀ hw).mp tk)
  have mass : I+J+K+t = 1 := by dsimp only [I,J,K]; linear_combination ht - t*hs
  have ex : p.x = I*a.x+J*b.x+K*c.x+t*d.x := by
    dsimp only [I,J,K]; linear_combination px - t*dx
  have ey : p.y = I*a.y+J*b.y+K*c.y+t*d.y := by
    dsimp only [I,J,K]; linear_combination py - t*dy
  have ez : p.z = I*a.z+J*b.z+K*c.z+t*d.z := by
    dsimp only [I,J,K]; linear_combination pz - t*dz
  have zero : I = 0 ∨ J = 0 ∨ K = 0 := by
    by_cases h : i/u ≤ min (j/v) (k/w)
    · have eq : t = i/u := min_eq_left h
      exact Or.inl (sub_eq_zero.mpr ((eq_div_iff hu.ne').mp eq).symm)
    · have eq : t = min (j/v) (k/w) := min_eq_right (le_of_lt (lt_of_not_ge h))
      rcases le_total (j/v) (k/w) with h' | h'
      · rw [min_eq_left h'] at eq
        exact Or.inr (Or.inl (sub_eq_zero.mpr ((eq_div_iff hv.ne').mp eq).symm))
      · rw [min_eq_right h'] at eq
        exact Or.inr (Or.inr (sub_eq_zero.mpr ((eq_div_iff hw.ne').mp eq).symm))
  rcases zero with e | e | e
  · simp only [e,zero_mul,zero_add] at mass ex ey ez
    exact Or.inr (Or.inl ⟨J,K,t,hJ,hK,tn,mass,ex,ey,ez⟩)
  · simp only [e,zero_mul,add_zero] at mass ex ey ez
    exact Or.inr (Or.inr ⟨K,I,t,hK,hI,tn,by linarith only [mass],
      by linarith only [ex],by linarith only [ey],by linarith only [ez]⟩)
  · simp only [e,zero_mul,add_zero] at mass ex ey ez
    exact Or.inl ⟨I,J,t,hI,hJ,tn,mass,ex,ey,ez⟩

private lemma split_edge {a b c d p : P} (edge : MidSeg a b d) (hp : Tri a b c p) :
    Tri a d c p ∨ Tri d b c p := by
  obtain ⟨u,v,hu,hv,hs,dx,dy,dz⟩ := edge
  obtain ⟨i,j,k,hi,hj,hk,ht,px,py,pz⟩ := hp
  let t := min (i/u) (j/v)
  have tn : 0 ≤ t := le_min (div_nonneg hi hu.le) (div_nonneg hj hv.le)
  let I := i-t*u
  let J := j-t*v
  have hI : 0 ≤ I := sub_nonneg.mpr ((le_div_iff₀ hu).mp (min_le_left _ _))
  have hJ : 0 ≤ J := sub_nonneg.mpr ((le_div_iff₀ hv).mp (min_le_right _ _))
  have mass : I+J+t+k = 1 := by dsimp only [I,J]; linear_combination ht - t*hs
  have ex : p.x = I*a.x+J*b.x+t*d.x+k*c.x := by
    dsimp only [I,J]; linear_combination px - t*dx
  have ey : p.y = I*a.y+J*b.y+t*d.y+k*c.y := by
    dsimp only [I,J]; linear_combination py - t*dy
  have ez : p.z = I*a.z+J*b.z+t*d.z+k*c.z := by
    dsimp only [I,J]; linear_combination pz - t*dz
  rcases le_total (i/u) (j/v) with h | h
  · have eq : t = i/u := min_eq_left h
    have e : I = 0 := sub_eq_zero.mpr ((eq_div_iff hu.ne').mp eq).symm
    simp only [e,zero_mul,zero_add] at mass ex ey ez
    exact Or.inr ⟨t,J,k,tn,hJ,hk,by linarith only [mass],
      by linarith only [ex],by linarith only [ey],by linarith only [ez]⟩
  · have eq : t = j/v := min_eq_right h
    have e : J = 0 := sub_eq_zero.mpr ((eq_div_iff hv.ne').mp eq).symm
    simp only [e,zero_mul,add_zero] at mass ex ey ez
    exact Or.inl ⟨I,t,k,hI,tn,hk,mass,ex,ey,ez⟩

/-! ## Testing a convex combination by its vertices -/

private lemma symmetric {p q : P} (h : Close p q) : Close q p := by
  unfold Close at *
  linarith only [h]

private lemma square_combo {i j k x y z p : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hs : i+j+k=1) (hp : p = i*x+j*y+k*z) :
    p^2 ≤ i*x^2+j*y^2+k*z^2 := by
  have hx := mul_nonneg hi (sq_nonneg (x-p))
  have hy := mul_nonneg hj (sq_nonneg (y-p))
  have hz := mul_nonneg hk (sq_nonneg (z-p))
  linarith only [hx,hy,hz,congrArg (fun t => p^2*t) hs,congrArg (fun t => 2*p*t) hp]

private lemma tri_close {a b c p q : P} (hp : Tri a b c p)
    (ha : Close a q) (hb : Close b q) (hc : Close c q) : Close p q := by
  obtain ⟨i,j,k,hi,hj,hk,hs,hx,hy,hz⟩ := hp
  have axis (f : P → ℝ) (hf : f p = i*f a+j*f b+k*f c) :
      (f p-f q)^2 ≤ i*(f a-f q)^2+j*(f b-f q)^2+k*(f c-f q)^2 := by
    apply square_combo hi hj hk hs
    linear_combination hf + f q * hs
  unfold Close at *
  linarith only [axis P.x hx, axis P.y hy, axis P.z hz,
    mul_le_mul_of_nonneg_left ha hi, mul_le_mul_of_nonneg_left hb hj,
    mul_le_mul_of_nonneg_left hc hk, hs]

/-- Every closed ball of radius √6 containing the listed points contains p.
This is the only convex hull property needed here. -/
private def Hull (s : List P) (p : P) : Prop :=
  ∀ q : P, (∀ a ∈ s, Close a q) → Close p q

private lemma member {s : List P} {p : P} (hp : p ∈ s) : Hull s p :=
  fun _ h => h p hp

private lemma tri_hull {s : List P} {a b c p : P} (hp : Tri a b c p)
    (ha : Hull s a) (hb : Hull s b) (hc : Hull s c) : Hull s p :=
  fun q h => tri_close hp (ha q h) (hb q h) (hc q h)

private lemma two_hulls {s t : List P} {p q : P} (hp : Hull s p) (hq : Hull t q)
    (near : ∀ a ∈ s, ∀ b ∈ t, Close a b) : Close p q := by
  apply hp
  intro a ha
  exact symmetric (hq a fun b hb => symmetric (near a ha b hb))

private def turn (p : P) : P := ⟨p.z,p.x,p.y⟩
private def mir (p : P) : P := ⟨p.y,p.x,p.z⟩
private def rev (p : P) : P := ⟨p.x,p.z,p.y⟩

private lemma unturn {p q : P} (h : Close (turn p) (turn q)) : Close p q := by
  simp only [Close, turn] at *
  linarith only [h]

private lemma move_mir {p q : P} (h : Close p (mir q)) : Close (mir p) q := by
  simp only [Close, mir] at *
  linarith only [h]

private lemma move_rev {p q : P} (h : Close p (rev q)) : Close (rev p) q := by
  simp only [Close, rev] at *
  linarith only [h]

private lemma scale {n : ℕ} {s H : ℝ} {p : Fin (n+2) → Plane} (pack : IsPacking s p)
    (hsmall : h s < H) :
    ∃ f : Fin (n+2) → P, (∀ i, 0 ≤ (f i).x ∧ 0 ≤ (f i).y ∧ 0 ≤ (f i).z ∧
      (f i).x + (f i).y + (f i).z = H) ∧ ∀ i j, i ≠ j → ¬ Close (f i) (f j) := by
  have pairBound (i j : Fin (n+2)) (hij : i ≠ j) :
      6 ≤ (a (p i)-a (p j))^2 + (b (p i)-b (p j))^2 + (c s (p i)-c s (p j))^2 := by
    have hd := four_le_dist_sq pack hij
    rw [dist_sq s] at hd
    linarith only [hd]
  obtain ⟨a₀,b₀,c₀⟩ := nonneg (pack.2.1 0)
  obtain ⟨a₁,b₁,c₁⟩ := nonneg (pack.2.1 1)
  have sum₀ := a_add_b_add_c s (p 0)
  have sum₁ := a_add_b_add_c s (p 1)
  have hpos : 0 < h s := by
    have hnon : 0 ≤ h s := by linarith only [a₀,b₀,c₀,sum₀]
    rcases hnon.eq_or_lt with he | he
    · have hcap := core a₀ b₀ c₀ a₁ b₁ c₁ sum₀ sum₁
      rw [← he] at hcap
      linarith only [hcap, pairBound 0 1 (by simp)]
    · exact he
  let t := H / h s
  have ht : 1 < t := (lt_div_iff₀ hpos).mpr (by simpa using hsmall)
  have htpos : 0 < t := by linarith only [ht]
  have hsum : t * h s = H := div_mul_cancel₀ _ hpos.ne'
  have ht2 : 1 < t^2 := by
    nlinarith only [ht, mul_lt_mul_of_pos_left ht htpos]
  refine ⟨fun i => ⟨t*a (p i), t*b (p i), t*c s (p i)⟩, ?_, ?_⟩
  · intro i
    obtain ⟨ha,hb,hc⟩ := nonneg (pack.2.1 i)
    refine ⟨mul_nonneg htpos.le ha, mul_nonneg htpos.le hb, mul_nonneg htpos.le hc, ?_⟩
    change t*a (p i) + t*b (p i) + t*c s (p i) = H
    rw [← mul_add, ← mul_add, a_add_b_add_c, hsum]
  · intro i j hij
    apply not_le_of_gt
    change 6 < (t*a (p i)-t*a (p j))^2 + (t*b (p i)-t*b (p j))^2 +
      (t*c s (p i)-t*c s (p j))^2
    calc
      6 < t^2*6 := by linarith only [ht2]
      _ ≤ t^2*_ := mul_le_mul_of_nonneg_left (pairBound i j hij) (sq_nonneg t)
      _ = _ := by ring

/-! ## Eight centers

There are three caps, three side strips and three intervening gaps.
Eight centers force a strip and both adjacent gaps to be occupied.
Splitting the strip at its midpoint rules out this triple. -/

namespace Eight

private noncomputable def H : ℝ := √3 + √11

/-! ## The vertices of one sixth of the triangle

A is the corner with largest third coordinate. D is the midpoint
of the side x = 0, and O is the center. The edge marks E and K
lie on AD and AO respectively. N lies inside ADO. -/

private noncomputable def A : P := ⟨0,0,H⟩
private noncomputable def D : P := ⟨0,H/2,H/2⟩
private noncomputable def O : P := ⟨H/3,H/3,H/3⟩
private noncomputable def E : P := ⟨0,√3,√11⟩
private noncomputable def N : P := ⟨√3/3,(3*√11-√3)/6,(5*√3+3*√11)/6⟩
private noncomputable def K : P := ⟨(√3+3*√11)/12,(√3+3*√11)/12,(5*√3+3*√11)/6⟩

private def Cap (p : P) := Hull [A,E,N,mir N,mir E] p
private def Gap (p : P) := Hull [N,mir N,O] p
private def Half (p : P) := Hull [E,D,N,O] p
private def Strip (p : P) := Half p ∨ Half (rev p)

private lemma rt11 : √11 * √11 = (11 : ℝ) := Real.mul_self_sqrt (by norm_num)

private lemma prod : 17/3 ≤ √3 * √11 ∧ √3 * √11 ≤ 6 := by
  have eq : (√3 * √11)^2 = (33 : ℝ) := by
    rw [sq, mul_mul_mul_comm, sqrt3_mul_self, rt11]
    norm_num
  have pos : 0 < √3 * √11 := by positivity
  constructor <;> nlinarith only [eq,pos]

set_option maxHeartbeats 1200000 in
/-- Every pair here belongs to the same radius-two vertex sector. -/
private lemma cap_close {p q : P} (hp : Cap p) (hq : Cap q) : Close p q := by
  apply two_hulls hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl|rfl)
  all_goals
    simp only [Close, A, E, N, mir, H]
    linarith only [sqrt3_mul_self,rt11,prod.1,prod.2]

set_option maxHeartbeats 1200000 in
/-- The gap and the adjacent half of a strip together have diameter two. -/
private lemma half_close {p q : P} (hp : Half p ∨ Gap p) (hq : Half q ∨ Gap q) :
    Close p q := by
  have ext {t : P} (ht : Half t ∨ Gap t) : Hull [E,D,N,O,mir N] t := by
    intro b hb
    rcases ht with h | h
    · apply h
      intro c hc
      apply hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      tauto
    · apply h
      intro c hc
      apply hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      tauto
  apply two_hulls (ext hp) (ext hq)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl|rfl)
  all_goals
    simp only [Close, E, D, N, O, mir, H]
    linarith only [sqrt3_mul_self,rt11,prod.1,prod.2]

set_option maxHeartbeats 900000 in
private lemma opposite {p q : P} (hp : Half p) (hq : Half (rev q)) : Close p q := by
  apply hp
  intro a ha
  apply move_rev (p := rev a)
  apply symmetric
  apply hq
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl
  all_goals
    simp only [Close, E, D, N, O, rev, H]
    linarith only [sqrt3_mul_self,rt11,prod.1,prod.2]

private lemma strip_close {p q : P} (hp : Strip p) (hq : Strip q) : Close p q := by
  rcases hp with l | r <;> rcases hq with l' | r'
  · exact half_close (.inl l) (.inl l')
  · exact opposite l r'
  · exact symmetric (opposite l' r)
  · exact move_rev (p := rev p) (half_close (.inl r) (.inl r'))

/-! ## Covering a sixth of the triangle -/

private lemma Hpos : 0 < H := by unfold H; positivity

private lemma coords {p : P} (hs : p.x+p.y+p.z=H) :
    (p.z-p.y)/H + 2*(p.y-p.x)/H + 3*p.x/H = 1 ∧
    p.x = (p.z-p.y)/H*A.x + 2*(p.y-p.x)/H*D.x + 3*p.x/H*O.x ∧
    p.y = (p.z-p.y)/H*A.y + 2*(p.y-p.x)/H*D.y + 3*p.x/H*O.y ∧
    p.z = (p.z-p.y)/H*A.z + 2*(p.y-p.x)/H*D.z + 3*p.x/H*O.z := by
  have hn := Hpos.ne'
  simp only [A, D, O]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith only [hs]

private lemma rt_lt : √3 < (√11 : ℝ) :=
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma interior_N : Interior A D O N := by
  refine ⟨(N.z-N.y)/H,2*(N.y-N.x)/H,3*N.x/H,?_,?_,?_,coords (p := N) ?_⟩
  · apply div_pos _ Hpos
    simp only [N]
    linarith only [sqrt3_pos]
  · apply div_pos _ Hpos
    simp only [N]
    linarith only [rt_lt]
  · apply div_pos _ Hpos
    simp only [N]
    linarith only [sqrt3_pos]
  · simp only [N,H]
    ring

private lemma edge_E : MidSeg A D E := by
  have hn := Hpos.ne'
  refine ⟨(√11-√3)/H,2*√3/H,div_pos (sub_pos.mpr rt_lt) Hpos,
    div_pos (by positivity) Hpos,?_,?_,?_,?_⟩
  · field_simp
    unfold H
    ring
  · simp [A,D,E]
  · simp only [A,D,E]
    field_simp
    ring
  · simp only [A,D,E]
    field_simp
    ring

private lemma edge_K : MidSeg O A K := by
  have hn := Hpos.ne'
  refine ⟨3*K.x/H,(H-3*K.x)/H,div_pos ?_ Hpos,div_pos ?_ Hpos,?_,?_,?_,?_⟩
  · simp only [K]
    positivity
  · simp only [H,K]
    linarith only [sqrt3_pos,rt_lt]
  all_goals
    simp only [O,A,K]
    field_simp
    unfold H
    ring

private lemma midpoint_K : Tri N (mir N) N K := by
  refine ⟨1/2,1/2,0,by norm_num,by norm_num,le_rfl,by norm_num,?_,?_,?_⟩
  all_goals simp only [K,N,mir]; ring

/-- Cut ADO at N. Further split the two triangles incident to A at
E on AD and K on OA. The resulting five triangles suffice. -/
private lemma ordered_cover {p : P} (hx : 0 ≤ p.x) (hy : p.x ≤ p.y)
    (hz : p.y ≤ p.z) (hs : p.x+p.y+p.z = H) : Cap p ∨ Gap p ∨ Half p := by
  have hp : Tri A D O p :=
    ⟨_,_,_,div_nonneg (sub_nonneg.mpr hz) Hpos.le,
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hy)) Hpos.le,
      div_nonneg (mul_nonneg (by norm_num) hx) Hpos.le,coords hs⟩
  have center {s : List P} (hm : N ∈ s) (hm' : mir N ∈ s) : Hull s K :=
    tri_hull midpoint_K (member hm) (member hm') (member hm)
  rcases fan interior_N hp with left | mid | right
  · rcases split_edge edge_E left with cap | half
    · left
      exact tri_hull cap (member (by simp)) (member (by simp)) (member (by simp))
    · right; right
      exact tri_hull half (member (by simp)) (member (by simp)) (member (by simp))
  · right; right
    exact tri_hull mid (member (by simp)) (member (by simp)) (member (by simp))
  · rcases split_edge edge_K right with gap | cap
    · right; left
      exact tri_hull gap (member (by simp)) (center (by simp) (by simp)) (member (by simp))
    · left
      exact tri_hull cap (center (by simp) (by simp)) (member (by simp)) (member (by simp))

/-! ## Rotations, boundary points and the extra cut -/

private lemma cap_mir {p : P} (hp : Cap p) : Cap (mir p) := by
  intro q hq
  apply move_mir
  apply hp
  intro a ha
  apply move_mir (p := mir a) (q := mir q)
  apply hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp [mir,A]

private lemma gap_mir {p : P} (hp : Gap p) : Gap (mir p) := by
  intro q hq
  apply move_mir
  apply hp
  intro a ha
  apply move_mir (p := mir a) (q := mir q)
  apply hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl <;> simp [mir,O]

private lemma top_cover {p : P} (hx : 0 ≤ p.x) (hy : 0 ≤ p.y)
    (hxz : p.x ≤ p.z) (hyz : p.y ≤ p.z) (hs : p.x+p.y+p.z=H) :
    Cap p ∨ Gap p ∨ Strip p ∨ Strip (turn (turn p)) := by
  rcases le_total p.x p.y with h | h
  · rcases ordered_cover hx h hyz hs with l | m | r
    · exact .inl l
    · exact .inr (.inl m)
    · exact .inr (.inr (.inl (.inl r)))
  · rcases ordered_cover (p := mir p) hy h hxz (by simp only [mir]; linarith only [hs]) with l | m | r
    · exact .inl (cap_mir l)
    · exact .inr (.inl (gap_mir m))
    · exact .inr (.inr (.inr (.inr r)))

private def piece (p : P) (i : Fin 9) : Prop :=
  ![Cap p, Cap (turn p), Cap (turn (turn p)), Strip p, Strip (turn p),
    Strip (turn (turn p)), Gap p, Gap (turn p), Gap (turn (turn p))] i

private lemma piece_exists (p : P) (hn : 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z ∧ p.x+p.y+p.z=H) :
    ∃ i : Fin 9, piece p i := by
  obtain ⟨hx,hy,hz,hs⟩ := hn
  have high : (p.x ≤ p.z ∧ p.y ≤ p.z) ∨ (p.z ≤ p.y ∧ p.x ≤ p.y) ∨
      (p.y ≤ p.x ∧ p.z ≤ p.x) := by
    rcases le_total p.x p.y with h | h
    · rcases le_total p.y p.z with k | k
      · exact .inl ⟨h.trans k,k⟩
      · exact .inr (.inl ⟨k,h⟩)
    · rcases le_total p.x p.z with k | k
      · exact .inl ⟨k,h.trans k⟩
      · exact .inr (.inr ⟨h,k⟩)
  rcases high with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · rcases top_cover hx hy a b hs with u | v | w | t
    · exact ⟨0,u⟩
    · exact ⟨6,v⟩
    · exact ⟨3,w⟩
    · exact ⟨5,t⟩
  · rcases top_cover (p := turn p) hz hx a b (by simp only [turn]; linarith only [hs]) with u | v | w | t
    · exact ⟨1,u⟩
    · exact ⟨7,v⟩
    · exact ⟨4,w⟩
    · exact ⟨3,t⟩
  · rcases top_cover (p := turn (turn p)) hy hz a b
        (by simp only [turn]; linarith only [hs]) with u | v | w | t
    · exact ⟨2,u⟩
    · exact ⟨8,v⟩
    · exact ⟨5,w⟩
    · exact ⟨4,t⟩

private lemma gap_close {p q : P} (hp : Gap p) (hq : Gap q) : Close p q :=
  half_close (.inr hp) (.inr hq)

private lemma piece_close {p q : P} {i : Fin 9} (hp : piece p i) (hq : piece q i) : Close p q := by
  fin_cases i
  · exact cap_close hp hq
  · exact unturn (cap_close hp hq)
  · exact unturn (unturn (cap_close hp hq))
  · exact strip_close hp hq
  · exact unturn (strip_close hp hq)
  · exact unturn (unturn (strip_close hp hq))
  · exact gap_close hp hq
  · exact unturn (gap_close hp hq)
  · exact unturn (unturn (gap_close hp hq))

/-- The strip is cut along DO. Each half fits together with the gap on its side. -/
private lemma blocked {p q r : P} (hp : Gap p) (hq : Strip q) (hr : Gap (turn r)) :
    Close p q ∨ Close q r := by
  rcases hq with l | h
  · exact .inl (half_close (.inr hp) (.inl l))
  · have g : Gap (rev r) := gap_mir hr
    exact .inr (move_rev (p := rev q) (half_close (.inl h) (.inr g)))

private lemma count_eight (f : Fin 8 → Fin 9) (inj : Function.Injective f)
    (bad₀ : ¬ (6 ∈ Set.range f ∧ 3 ∈ Set.range f ∧ 7 ∈ Set.range f))
    (bad₁ : ¬ (7 ∈ Set.range f ∧ 4 ∈ Set.range f ∧ 8 ∈ Set.range f))
    (bad₂ : ¬ (8 ∈ Set.range f ∧ 5 ∈ Set.range f ∧ 6 ∈ Set.range f)) : False := by
  let A := Finset.univ.image f
  have size : A.card = 8 := by
    change (Finset.univ.image f).card = 8
    rw [Finset.card_image_of_injective _ inj]
    simp
  have one : Aᶜ.card = 1 := by rw [Finset.card_compl, size]; decide
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp one
  have present {x : Fin 9} (hx : x ≠ j) : x ∈ Set.range f := by
    have outside : x ∉ Aᶜ := by simpa [hj] using hx
    have inside : x ∈ A := by simpa using outside
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp inside
    exact ⟨i, hi⟩
  have triple : ∀ j : Fin 9, (6 ≠ j ∧ 3 ≠ j ∧ 7 ≠ j) ∨
      (7 ≠ j ∧ 4 ≠ j ∧ 8 ≠ j) ∨ (8 ≠ j ∧ 5 ≠ j ∧ 6 ≠ j) := by decide
  rcases triple j with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact bad₀ ⟨present a, present b, present c⟩
  · exact bad₁ ⟨present a, present b, present c⟩
  · exact bad₂ ⟨present a, present b, present c⟩

private lemma normalize {s : ℝ} {p : Fin 8 → Plane} (pack : IsPacking s p)
    (short : s < 2+2*√3+2*√33/3) :
    ∃ f : Fin 8 → P, (∀ i, 0 ≤ (f i).x ∧ 0 ≤ (f i).y ∧ 0 ≤ (f i).z ∧
      (f i).x + (f i).y + (f i).z = H) ∧ ∀ i j, i ≠ j → ¬ Close (f i) (f j) := by
  have radical : √(33:ℝ) = √3 * √11 := calc
    √(33:ℝ) = √((3:ℝ)*11) := by norm_num
    _ = _ := Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3) _
  have product : √3 * √(33:ℝ) = 3 * √11 := by
    rw [radical, ← mul_assoc, sqrt3_mul_self]
  have hsmall : h s < H := by
    unfold H
    by_contra! hbig
    have ht : √3 * (1 + √33/3) ≤ h s := by linarith only [hbig, product]
    linarith only [short, le_side ht]
  exact scale (n := 6) pack hsmall

public theorem lower : RadicalLowerBound 8 [(6,1),(6,3),(2,33)] 3 := by
  intro s p pack
  norm_num [radical]
  by_contra! h
  obtain ⟨f, inside, far⟩ := normalize pack (by linarith only [h])
  choose labels assigned using fun i => piece_exists (f i) (inside i)
  have inj : Function.Injective labels := by
    intro i j e
    by_contra ne
    have hi := assigned i
    rw [e] at hi
    exact far i j ne (piece_close hi (assigned j))
  have exclude (a b c : Fin 9) (ab : a ≠ b) (bc : b ≠ c)
      (rule : ∀ x y z : P, piece x a → piece y b → piece z c → Close x y ∨ Close y z) :
      ¬ (a ∈ Set.range labels ∧ b ∈ Set.range labels ∧ c ∈ Set.range labels) := by
    rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩
    rcases rule (f i) (f j) (f k) (assigned i) (assigned j) (assigned k) with l | r
    · exact far i j (fun e => ab (congrArg labels e)) l
    · exact far j k (fun e => bc (congrArg labels e)) r
  apply count_eight labels inj
  · exact exclude 6 3 7 (by decide) (by decide) fun x y z => blocked (p := x) (q := y) (r := z)
  · apply exclude 7 4 8 (by decide) (by decide)
    intro x y z hx hy hz
    exact (blocked (p := turn x) (q := turn y) (r := turn z) hx hy hz).imp unturn unturn
  · apply exclude 8 5 6 (by decide) (by decide)
    intro x y z hx hy hz
    exact (blocked (p := turn (turn x)) (q := turn (turn y)) (r := turn (turn z)) hx hy hz).imp
      (fun e => unturn (unturn e)) (fun e => unturn (unturn e))

end Eight

/-! ## Twelve centers

There are three caps, six wings, three middle triangles and one
central region. Twelve centers force both wings and both adjacent
middle triangles at some corner to be occupied. Each middle triangle
excludes the outer part of its adjacent wing. The two remaining
inner parts together have diameter two. -/

namespace Twelve

private noncomputable def H : ℝ := 3 + 2*√3

/-! ## Thirteen regions

The sector x ≤ y ≤ z has vertices A, D and O. Its side AD contains
E and M, AO contains B and X, and DO contains J. The central label
is shared by all six triangles congruent to XJO. -/

private noncomputable def A : P := ⟨0,0,H⟩
private noncomputable def D : P := ⟨0,H/2,H/2⟩
private noncomputable def O : P := ⟨H/3,H/3,H/3⟩
private noncomputable def E : P := ⟨0,√3,3+√3⟩
private noncomputable def B : P := ⟨1,1,1+2*√3⟩
private noncomputable def X : P := ⟨√3,√3,3⟩
private noncomputable def M : P := ⟨0,3,2*√3⟩
private noncomputable def J : P := ⟨1,1+√3,1+√3⟩

private def Cap (p : P) := Hull [A,E,B,mir E] p
private def Inner (p : P) := Hull [B,E,X] p
private def Outer (p : P) := Hull [E,M,J,X] p
private def Wing (p : P) := Inner p ∨ Outer p
private def Middle (p : P) := Hull [M,rev M,J] p
private def Center (p : P) :=
  Hull [O,X,turn X,turn (turn X),J,turn J,turn (turn J)] p

private lemma limits : (5:ℝ)/3 ≤ √3 ∧ √3 ≤ (7:ℝ)/4 := by
  constructor <;> nlinarith only [sqrt3_pos,sqrt3_mul_self]

set_option maxHeartbeats 850000 in
private lemma cap_close {p q : P} (hp : Cap p) (hq : Cap q) : Close p q := by
  apply two_hulls hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl)
  all_goals
    simp only [Close,A,E,B,mir,H]
    linarith only [sqrt3_mul_self,limits.1,limits.2]

private lemma wing_ext {p : P} (hp : Wing p) : Hull [B,E,M,J,X] p := by
  intro q hq
  rcases hp with h | h
  · apply h
    intro a ha
    apply hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    tauto
  · apply h
    intro a ha
    apply hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    tauto

set_option maxHeartbeats 1200000 in
private lemma wing_close {p q : P} (hp : Wing p) (hq : Wing q) : Close p q := by
  apply two_hulls (wing_ext hp) (wing_ext hq)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl|rfl)
  all_goals
    simp only [Close,E,B,M,J,X]
    linarith only [sqrt3_mul_self,limits.1,limits.2]

private lemma middle_close {p q : P} (hp : Middle p) (hq : Middle q) : Close p q := by
  apply two_hulls hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl|rfl|rfl) b (rfl|rfl|rfl)
  all_goals
    simp only [Close,M,J,rev]
    linarith only [sqrt3_mul_self,limits.1,limits.2]

set_option maxHeartbeats 2000000 in
private lemma center_close {p q : P} (hp : Center p) (hq : Center q) : Close p q := by
  apply two_hulls hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals
    simp only [Close,O,X,J,turn,H]
    linarith only [sqrt3_mul_self,limits.1,limits.2]

set_option maxHeartbeats 750000 in
/-- Occupancy of the middle of a side rules out the outer part of its wing. -/
private lemma outer_middle {p q : P} (hp : Outer p) (hq : Middle q) : Close p q := by
  apply two_hulls hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl|rfl|rfl|rfl) b (rfl|rfl|rfl)
  all_goals
    simp only [Close,E,M,J,X,rev]
    linarith only [sqrt3_mul_self,limits.1,limits.2]

set_option maxHeartbeats 650000 in
/-- The two inner triangles at a vertex fit together in a set of diameter two. -/
private lemma inner_inner {p q : P} (hp : Inner p) (hq : Inner (mir q)) : Close p q := by
  apply hp
  intro a ha
  apply move_mir (p := mir a)
  apply symmetric
  apply hq
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  all_goals
    simp only [Close,E,B,X,mir]
    linarith only [sqrt3_mul_self,limits.1,limits.2]

/-! ## A sector covered by six triangles

Work in coordinates x ≤ y ≤ z. Three straight cuts separate the
triangles AXE, EDJ and XJO from the triangle EXJ in the middle.
The first two triangles split once more along an edge. -/

private lemma sector {p : P} (hx : 0 ≤ p.x) (hy : p.x ≤ p.y)
    (hz : p.y ≤ p.z) (hs : p.x+p.y+p.z=H) :
    Tri A X E p ∨ Tri E D J p ∨ Tri E X J p ∨ Tri X J O p := by
  have hx3 := congrArg (fun t => p.x*t) sqrt3_mul_self
  have hy3 := congrArg (fun t => p.y*t) sqrt3_mul_self
  have cube := congrArg (fun t => √3*t) sqrt3_mul_self
  have hc := congrArg (fun t => p.y*t) cube
  unfold H at hs
  rcases le_total p.y (√3) with h | h
  · left
    refine ⟨(√3-p.y)*√3/3,p.x*√3/3,(p.y-p.x)*√3/3,
      div_nonneg (mul_nonneg (sub_nonneg.mpr h) sqrt3_pos.le) (by norm_num),
      div_nonneg (mul_nonneg hx sqrt3_pos.le) (by norm_num),
      div_nonneg (mul_nonneg (sub_nonneg.mpr hy) sqrt3_pos.le) (by norm_num),?_,?_,?_,?_⟩
    all_goals
      try dsimp only [A,E,X,H]
      linarith only [sqrt3_mul_self,hx3,hy3,hs,cube]
  right
  rcases le_total (p.x + √3) p.y with e | e
  · left
    refine ⟨(H-p.x-2*p.y)/3,2*(p.y-√3-p.x)/3,p.x,?_,?_,hx,?_,?_,?_,?_⟩
    · unfold H
      linarith only [hs,hz]
    · linarith only [e]
    all_goals
      dsimp only [D,J,E,H]
      linarith only [hs,sqrt3_mul_self]
  right
  rcases le_total (p.x + (√3-1)*p.y) 3 with f | f
  · left
    refine ⟨(3-p.x-(√3-1)*p.y)*√3/3,(p.x+√3-p.y)*√3/3,p.y-√3,
      div_nonneg (mul_nonneg (by linarith only [f]) sqrt3_pos.le) (by norm_num),
      div_nonneg (mul_nonneg (sub_nonneg.mpr e) sqrt3_pos.le) (by norm_num),
      sub_nonneg.mpr h,?_,?_,?_,?_⟩
    all_goals
      try dsimp only [E,X,J]
      linarith only [hs,hx3,hy3,sqrt3_mul_self,cube,hc]
  right
  have nz : 0 ≤ 3+2*√3-p.x-2*p.y := by linarith only [hs,hz]
  refine ⟨(3+2*√3-p.x-2*p.y)*(3+√3)/6,(p.y-p.x)*√3/3,
    (p.x+(√3-1)*p.y-3)*(1+√3)/2,
    div_nonneg (mul_nonneg nz (by positivity)) (by norm_num),
    div_nonneg (mul_nonneg (sub_nonneg.mpr hy) sqrt3_pos.le) (by norm_num),
    div_nonneg (mul_nonneg (sub_nonneg.mpr f) (by positivity)) (by norm_num),?_,?_,?_,?_⟩
  all_goals
    try dsimp only [X,J,O,H]
    linarith only [hs,hx3,hy3,sqrt3_mul_self,cube,hc]

private lemma edge_B : MidSeg A X B := by
  refine ⟨1-√3/3,√3/3,by linarith only [limits.2],by positivity,
    by ring,?_,?_,?_⟩
  all_goals
    dsimp only [A,X,B,H]
    linarith only [sqrt3_mul_self]

private lemma edge_M : MidSeg E D M := by
  refine ⟨2*√3/3-1,2-2*√3/3,by linarith only [limits.1],by linarith only [limits.2],
    by ring,?_,?_,?_⟩
  all_goals
    dsimp only [E,D,M,H]
    linarith only [sqrt3_mul_self]

private lemma midpoint_D : Tri M (rev M) J D := by
  refine ⟨1/2,1/2,0,by norm_num,by norm_num,le_rfl,by norm_num,?_,?_,?_⟩
  all_goals simp only [D,H,M,J,rev]; ring

private lemma ordered_cover {p : P} (hx : 0 ≤ p.x) (hy : p.x ≤ p.y)
    (hz : p.y ≤ p.z) (hs : p.x+p.y+p.z=H) :
    Cap p ∨ Wing p ∨ Middle p ∨ Center p := by
  rcases sector hx hy hz hs with a | b | c | d
  · rcases split_edge edge_B a with h | h
    · left
      exact tri_hull h (member (by simp)) (member (by simp)) (member (by simp))
    · right; left; left
      exact tri_hull h (member (by simp)) (member (by simp)) (member (by simp))
  · rcases split_edge edge_M b with h | h
    · right; left; right
      exact tri_hull h (member (by simp)) (member (by simp)) (member (by simp))
    · right; right; left
      have hd : Middle D := tri_hull midpoint_D (member (by simp))
        (member (by simp)) (member (by simp))
      exact tri_hull h (member (by simp)) hd (member (by simp))
  · right; left; right
    exact tri_hull c (member (by simp)) (member (by simp)) (member (by simp))
  · right; right; right
    exact tri_hull d (member (by simp)) (member (by simp)) (member (by simp))

/-! ## Reflections and all six coordinate orders -/

private lemma cap_mir {p : P} (hp : Cap p) : Cap (mir p) := by
  intro q hq
  apply move_mir
  apply hp
  intro a ha
  apply move_mir (p := mir a) (q := mir q)
  apply hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> simp [mir,A,B]

private lemma middle_rev {p : P} (hp : Middle p) : Middle (rev p) := by
  intro q hq
  apply move_rev
  apply hp
  intro a ha
  apply move_rev (p := rev a) (q := rev q)
  apply hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl <;> simp [rev,J]

private lemma center_mir {p : P} (hp : Center p) : Center (mir p) := by
  intro q hq
  apply move_mir
  apply hp
  intro a ha
  apply move_mir (p := mir a) (q := mir q)
  apply hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mir,turn,O,X,J]

private lemma center_unturn {p : P} (hp : Center (turn p)) : Center p := by
  intro q hq
  apply unturn
  apply hp
  intro a ha
  apply unturn
  apply unturn
  apply hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [turn,O,X,J]

private lemma top_cover {p : P} (hx : 0 ≤ p.x) (hy : 0 ≤ p.y)
    (hxz : p.x ≤ p.z) (hyz : p.y ≤ p.z) (hs : p.x+p.y+p.z=H) :
    Cap p ∨ Wing p ∨ Wing (mir p) ∨ Middle p ∨ Middle (turn (turn p)) ∨ Center p := by
  rcases le_total p.x p.y with h | h
  · rcases ordered_cover hx h hyz hs with c | w | m | o
    · exact .inl c
    · exact .inr (.inl w)
    · exact .inr (.inr (.inr (.inl m)))
    · exact .inr (.inr (.inr (.inr (.inr o))))
  · rcases ordered_cover (p := mir p) hy h hxz (by simp only [mir]; linarith only [hs]) with c | w | m | o
    · exact .inl (cap_mir c)
    · exact .inr (.inr (.inl w))
    · exact .inr (.inr (.inr (.inr (.inl (middle_rev m)))))
    · exact .inr (.inr (.inr (.inr (.inr (center_mir o)))))

private def piece (p : P) (i : Fin 13) : Prop :=
  ![Cap p, Cap (turn p), Cap (turn (turn p)), Wing p, Wing (turn p), Wing (turn (turn p)),
    Wing (mir p), Wing (mir (turn p)), Wing (mir (turn (turn p))),
    Middle p, Middle (turn p), Middle (turn (turn p)), Center p] i

private lemma piece_exists (p : P) (hn : 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z ∧ p.x+p.y+p.z=H) :
    ∃ i : Fin 13, piece p i := by
  obtain ⟨hx,hy,hz,hs⟩ := hn
  have high : (p.x ≤ p.z ∧ p.y ≤ p.z) ∨ (p.z ≤ p.y ∧ p.x ≤ p.y) ∨
      (p.y ≤ p.x ∧ p.z ≤ p.x) := by
    rcases le_total p.x p.y with h | h
    · rcases le_total p.y p.z with k | k
      · exact .inl ⟨h.trans k,k⟩
      · exact .inr (.inl ⟨k,h⟩)
    · rcases le_total p.x p.z with k | k
      · exact .inl ⟨k,h.trans k⟩
      · exact .inr (.inr ⟨h,k⟩)
  rcases high with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · rcases top_cover hx hy a b hs with c | w | v | m | n | o
    · exact ⟨0,c⟩
    · exact ⟨3,w⟩
    · exact ⟨6,v⟩
    · exact ⟨9,m⟩
    · exact ⟨11,n⟩
    · exact ⟨12,o⟩
  · rcases top_cover (p := turn p) hz hx a b (by simp only [turn]; linarith only [hs]) with c | w | v | m | n | o
    · exact ⟨1,c⟩
    · exact ⟨4,w⟩
    · exact ⟨7,v⟩
    · exact ⟨10,m⟩
    · exact ⟨9,n⟩
    · exact ⟨12,center_unturn o⟩
  · rcases top_cover (p := turn (turn p)) hy hz a b
        (by simp only [turn]; linarith only [hs]) with c | w | v | m | n | o
    · exact ⟨2,c⟩
    · exact ⟨5,w⟩
    · exact ⟨8,v⟩
    · exact ⟨11,m⟩
    · exact ⟨10,n⟩
    · exact ⟨12,center_unturn (center_unturn o)⟩

private lemma unmir {p q : P} (h : Close (mir p) (mir q)) : Close p q :=
  move_mir (p := mir p) h

private lemma piece_close {p q : P} {i : Fin 13} (hp : piece p i) (hq : piece q i) : Close p q := by
  fin_cases i
  · exact cap_close hp hq
  · exact unturn (cap_close hp hq)
  · exact unturn (unturn (cap_close hp hq))
  · exact wing_close hp hq
  · exact unturn (wing_close hp hq)
  · exact unturn (unturn (wing_close hp hq))
  · exact unmir (wing_close hp hq)
  · exact unturn (unmir (wing_close hp hq))
  · exact unturn (unturn (unmir (wing_close hp hq)))
  · exact middle_close hp hq
  · exact unturn (middle_close hp hq)
  · exact unturn (unturn (middle_close hp hq))
  · exact center_close hp hq

/-- If both middle triangles at one vertex are occupied, both wings
would have to use their inner parts. -/
private lemma blocked {p q u v : P} (hp : Wing p) (hq : Wing (mir q))
    (hu : Middle u) (hv : Middle (turn (turn v))) :
    Close p u ∨ Close q v ∨ Close p q := by
  rcases hp with l | t
  · rcases hq with r | s
    · exact .inr (.inr (inner_inner l r))
    · have h : Middle (mir v) := middle_rev hv
      exact .inr (.inl (unmir (outer_middle s h)))
  · exact .inl (outer_middle t hu)

private lemma count_twelve (f : Fin 12 → Fin 13) (inj : Function.Injective f)
    (bad₀ : ¬ (3 ∈ Set.range f ∧ 6 ∈ Set.range f ∧ 9 ∈ Set.range f ∧ 11 ∈ Set.range f))
    (bad₁ : ¬ (4 ∈ Set.range f ∧ 7 ∈ Set.range f ∧ 10 ∈ Set.range f ∧ 9 ∈ Set.range f))
    (bad₂ : ¬ (5 ∈ Set.range f ∧ 8 ∈ Set.range f ∧ 11 ∈ Set.range f ∧ 10 ∈ Set.range f)) : False := by
  let A := Finset.univ.image f
  have size : A.card = 12 := by
    change (Finset.univ.image f).card = 12
    rw [Finset.card_image_of_injective _ inj]
    simp
  have one : Aᶜ.card = 1 := by rw [Finset.card_compl, size]; decide
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp one
  have present {x : Fin 13} (hx : x ≠ j) : x ∈ Set.range f := by
    have outside : x ∉ Aᶜ := by simpa [hj] using hx
    have inside : x ∈ A := by simpa using outside
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp inside
    exact ⟨i, hi⟩
  have quadruple : ∀ j : Fin 13, (3 ≠ j ∧ 6 ≠ j ∧ 9 ≠ j ∧ 11 ≠ j) ∨
      (4 ≠ j ∧ 7 ≠ j ∧ 10 ≠ j ∧ 9 ≠ j) ∨ (5 ≠ j ∧ 8 ≠ j ∧ 11 ≠ j ∧ 10 ≠ j) := by decide
  rcases quadruple j with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · exact bad₀ ⟨present a, present b, present c, present d⟩
  · exact bad₁ ⟨present a, present b, present c, present d⟩
  · exact bad₂ ⟨present a, present b, present c, present d⟩

private lemma normalize {s : ℝ} {p : Fin 12 → Plane} (pack : IsPacking s p)
    (short : s < 4+4*√3) :
    ∃ f : Fin 12 → P, (∀ i, 0 ≤ (f i).x ∧ 0 ≤ (f i).y ∧ 0 ≤ (f i).z ∧
      (f i).x + (f i).y + (f i).z = H) ∧ ∀ i j, i ≠ j → ¬ Close (f i) (f j) := by
  have hsmall : h s < H := by
    unfold H
    by_contra! hbig
    have ht : √3 * (2 + √3) ≤ h s := by linarith only [hbig, sqrt3_mul_self]
    linarith only [short, le_side ht]
  exact scale (n := 10) pack hsmall

public theorem lower : RadicalLowerBound 12 [(4,1),(4,3)] 1 := by
  intro s p pack
  norm_num [radical]
  by_contra! h
  obtain ⟨f, inside, far⟩ := normalize pack (by linarith only [h])
  choose labels assigned using fun i => piece_exists (f i) (inside i)
  have inj : Function.Injective labels := by
    intro i j e
    by_contra ne
    have hi := assigned i
    rw [e] at hi
    exact far i j ne (piece_close hi (assigned j))
  have exclude (a b c d : Fin 13) (ac : a ≠ c) (bd : b ≠ d) (ab : a ≠ b)
      (rule : ∀ x y u v : P, piece x a → piece y b → piece u c → piece v d →
        Close x u ∨ Close y v ∨ Close x y) :
      ¬ (a ∈ Set.range labels ∧ b ∈ Set.range labels ∧
        c ∈ Set.range labels ∧ d ∈ Set.range labels) := by
    rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,⟨l,rfl⟩⟩
    rcases rule (f i) (f j) (f k) (f l) (assigned i) (assigned j) (assigned k) (assigned l)
      with h₁ | h₂ | h₃
    · exact far i k (fun e => ac (congrArg labels e)) h₁
    · exact far j l (fun e => bd (congrArg labels e)) h₂
    · exact far i j (fun e => ab (congrArg labels e)) h₃
  apply count_twelve labels inj
  · apply exclude 3 6 9 11 (by decide) (by decide) (by decide)
    intro x y u v
    exact blocked (p := x) (q := y) (u := u) (v := v)
  · apply exclude 4 7 10 9 (by decide) (by decide) (by decide)
    intro x y u v hx hy hu hv
    have e := blocked (p := turn x) (q := turn y) (u := turn u) (v := turn v) hx hy hu hv
    exact e.imp unturn (Or.imp unturn unturn)
  · apply exclude 5 8 11 10 (by decide) (by decide) (by decide)
    intro x y u v hx hy hu hv
    have e := blocked (p := turn (turn x)) (q := turn (turn y))
      (u := turn (turn u)) (v := turn (turn v)) hx hy hu hv
    exact e.imp (fun g => unturn (unturn g))
      (Or.imp (fun g => unturn (unturn g)) (fun g => unturn (unturn g)))

end Twelve

/-! ## Eleven centers

Melissen (1994), Figures 2 and 3, suggests where to place the cuts.
Here the points are never moved onto the boundary. The argument uses
21 spokes (line segments), indexed cyclically, between the central
region and three polygonal corner caps. A point between successive
spokes has a phase, the weight of the second spoke. Three consecutive
slots have diameter at most two. At offset three, separated points
must have strictly increasing phases. Seven such points are impossible. -/

namespace Eleven

/-! ## Spokes and their endpoints -/

private abbrev Spoke := P × P

private def Mix (t : ℝ) (a b p : P) :=
  p.x = (1-t)*a.x + t*b.x ∧ p.y = (1-t)*a.y + t*b.y ∧ p.z = (1-t)*a.z + t*b.z

private def Cell (s u : Spoke) (t : ℝ) (p : P) :=
  ∃ a b : P, Hull [s.1,s.2] a ∧ Hull [u.1,u.2] b ∧ 0 ≤ t ∧ t ≤ 1 ∧ Mix t a b p

private def Near (s u : Spoke) :=
  Close s.1 u.1 ∧ Close s.1 u.2 ∧ Close s.2 u.1 ∧ Close s.2 u.2

private noncomputable def H : ℝ := 2*√3+2*√2
private noncomputable def A : P := ⟨0,0,H⟩
private noncomputable def O : P := ⟨H/3,H/3,H/3⟩
private noncomputable def D : P := ⟨0,H/2,H/2⟩
private noncomputable def E : P := ⟨0,√3,√3+2*√2⟩
private noncomputable def F : P := ⟨0,2*√2,2*√3⟩
private noncomputable def G : P := ⟨√2-√3/3,2*√3/3,√2+5*√3/3⟩
private noncomputable def K : P := ⟨√3,√3,2*√2⟩
private noncomputable def Q : P := ⟨2*√3/3,√2+2*√3/3,√2+2*√3/3⟩
private noncomputable def N : P := ⟨(√2+√3/3)/2,(√2+√3/3)/2,√2+5*√3/3⟩

private def spin (p : P) : P := turn (turn p)
private def nextSide (s : Spoke) : Spoke := (spin s.1,spin s.2)

private noncomputable def spoke : Fin 21 → Spoke :=
  ![(mir E,K), (mir G,K), (G,K), (E,K), (F,Q), (D,Q), (rev F,Q),
    (spin (mir E),spin K), (spin (mir G),spin K), (spin G,spin K), (spin E,spin K),
    (spin F,spin Q), (spin D,spin Q), (spin (rev F),spin Q),
    (turn (mir E),turn K), (turn (mir G),turn K), (turn G,turn K), (turn E,turn K),
    (turn F,turn Q), (turn D,turn Q), (turn (rev F),turn Q)]

private def Slot (k : Fin 21) (t : ℝ) (p : P) := Cell (spoke k) (spoke (k+1)) t p

private def Row (i : Fin 21) :=
  Near (spoke i) (spoke i) ∧ Near (spoke i) (spoke (i+1)) ∧
  Near (spoke i) (spoke (i+2)) ∧ Near (spoke i) (spoke (i+3))

private lemma rt2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

private lemma prod : 12/5 ≤ √2*√3 ∧ √2*√3 ≤ 5/2 := by
  have eq : (√2 * √3)^2 = (6 : ℝ) := by
    rw [sq, mul_mul_mul_comm, rt2, sqrt3_mul_self]
    norm_num
  have pos : 0 < √2 * √3 := by positivity
  constructor <;> nlinarith only [eq,pos]

private lemma cell_left {a b c d p : P} (hp : Tri a b c p) :
    ∃ t, Cell (a,b) (c,d) t p := by
  obtain ⟨i,j,k,hi,hj,hk,hs,hx,hy,hz⟩ := hp
  have ha : Hull [a,b] a := member (by simp)
  have hb : Hull [a,b] b := member (by simp)
  have hc : Hull [c,d] c := member (by simp)
  by_cases h : i+j = 0
  · have ei : i = 0 := by linarith
    have ej : j = 0 := by linarith
    have ek : k = 1 := by linarith
    refine ⟨1,a,c,ha,hc,by norm_num,le_rfl,?_⟩
    simpa [Mix,ei,ej,ek] using And.intro hx (And.intro hy hz)
  · let r := i/(i+j)
    let s := j/(i+j)
    have hd : 0 ≤ i+j := add_nonneg hi hj
    have hrs : r+s = 1 := by
      dsimp only [r,s]
      rw [← add_div,div_self h]
    let q : P := ⟨r*a.x+s*b.x,r*a.y+s*b.y,r*a.z+s*b.z⟩
    have hq : Hull [a,b] q := by
      apply tri_hull (a := a) (b := b) (c := b) _ ha hb hb
      exact ⟨r,s,0,div_nonneg hi hd,div_nonneg hj hd,le_rfl,
        by simpa using hrs,by simp [q],by simp [q],by simp [q]⟩
    have restore (x y : ℝ) : (1-k)*(r*x+s*y) = i*x+j*y := by
      rw [show 1-k = i+j by linarith only [hs]]
      dsimp only [r,s]
      field_simp [h]
    refine ⟨k,q,c,hq,hc,hk,by linarith,?_⟩
    simpa only [Mix,q,restore] using And.intro hx (And.intro hy hz)

private lemma cell_right {a b c d p : P} (hp : Tri a c d p) :
    ∃ t, Cell (a,b) (c,d) t p := by
  obtain ⟨i,j,k,hi,hj,hk,hs,hx,hy,hz⟩ := hp
  have rotated : Tri c d a p := by
    exact ⟨j,k,i,hj,hk,hi,by linarith only [hs],by linarith only [hx],
      by linarith only [hy],by linarith only [hz]⟩
  obtain ⟨t,u,v,hu,hv,ht0,ht1,hx,hy,hz⟩ := cell_left (d := b) rotated
  refine ⟨1-t,v,u,hv,hu,by linarith,by linarith,?_⟩
  exact ⟨by nlinarith only [hx],by nlinarith only [hy],by nlinarith only [hz]⟩

private lemma ordered_close {a b c d p q : P} {t u : ℝ} (hp : Mix t a b p) (hq : Mix u c d q)
    (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1) (hac : Close a c) (hbc : Close b c)
    (hbd : Close b d) : Close p q := by
  obtain ⟨px,py,pz⟩ := hp
  obtain ⟨qx,qy,qz⟩ := hq
  have ha := sub_nonneg.mpr ht
  have hb := sub_nonneg.mpr hut
  have hs : (1-t)+(t-u)+u = 1 := by ring
  have coord {A B C D X Y : ℝ} (hx : X = (1-t)*A+t*B) (hy : Y = (1-u)*C+u*D) :
      (X-Y)^2 ≤ (1-t)*(A-C)^2+(t-u)*(B-C)^2+u*(B-D)^2 := by
    apply square_combo ha hb hu hs
    rw [hx, hy]
    ring
  unfold Close at hac hbc hbd ⊢
  linarith only [coord px qx, coord py qy, coord pz qz,
    mul_le_mul_of_nonneg_left hac ha, mul_le_mul_of_nonneg_left hbc hb,
    mul_le_mul_of_nonneg_left hbd hu]

/-! ## Spokes up to three steps apart fit the distance test -/

private lemma rotate_spoke (i : Fin 21) : spoke (i+7) = nextSide (spoke i) := by
  fin_cases i <;> rfl

private lemma rotate_near {a b : Spoke} (h : Near a b) : Near (nextSide a) (nextSide b) :=
  ⟨unturn h.1,unturn h.2.1,unturn h.2.2.1,unturn h.2.2.2⟩

private lemma rotate_row {i : Fin 21} (h : Row i) : Row (i+7) := by
  unfold Row
  rw [add_right_comm i 7 1,add_right_comm i 7 2,add_right_comm i 7 3]
  simp only [rotate_spoke]
  exact ⟨rotate_near h.1,rotate_near h.2.1,rotate_near h.2.2.1,rotate_near h.2.2.2⟩

private def Four (a b c d : Spoke) := Near a a ∧ Near a b ∧ Near a c ∧ Near a d

set_option maxHeartbeats 6000000 in
private lemma first_rows : Row 0 ∧ Row 1 ∧ Row 2 ∧ Row 3 ∧ Row 4 ∧ Row 5 ∧ Row 6 := by
  change
    Four (mir E,K) (mir G,K) (G,K) (E,K) ∧
    Four (mir G,K) (G,K) (E,K) (F,Q) ∧
    Four (G,K) (E,K) (F,Q) (D,Q) ∧
    Four (E,K) (F,Q) (D,Q) (rev F,Q) ∧
    Four (F,Q) (D,Q) (rev F,Q) (spin (mir E),spin K) ∧
    Four (D,Q) (rev F,Q) (spin (mir E),spin K) (spin (mir G),spin K) ∧
    Four (rev F,Q) (spin (mir E),spin K) (spin (mir G),spin K) (spin G,spin K)
  simp only [Four,Near,Close,spin,turn,mir,rev,G,K,E,F,Q,D,H]
  repeat' constructor
  all_goals linarith only [sqrt3_mul_self,rt2,prod.1,prod.2]

private lemma rotate_all (R : Fin 21 → Prop) (h : R 0 ∧ R 1 ∧ R 2 ∧ R 3 ∧ R 4 ∧ R 5 ∧ R 6)
    (step : ∀ {i}, R i → R (i+7)) (i : Fin 21) : R i := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact step a
  · exact step b
  · exact step c
  · exact step d
  · exact step e
  · exact step f
  · exact step g
  · exact step (step a)
  · exact step (step b)
  · exact step (step c)
  · exact step (step d)
  · exact step (step e)
  · exact step (step f)
  · exact step (step g)

private lemma row (i : Fin 21) : Row i :=
  rotate_all Row first_rows rotate_row i

private lemma spoke_hulls_close {s v : Spoke} {a b : P} (hn : Near s v)
    (ha : Hull [s.1,s.2] a) (hb : Hull [v.1,v.2] b) : Close a b := by
  obtain ⟨h11,h12,h21,h22⟩ := hn
  apply two_hulls ha hb
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

private lemma spoke_near_symm {s v : Spoke} (h : Near s v) : Near v s :=
  ⟨symmetric h.1, symmetric h.2.2.1, symmetric h.2.1, symmetric h.2.2.2⟩

private lemma cells_ordered_close {A B C D : Spoke} {p q : P} {t u : ℝ}
    (hp : Cell A B t p) (hq : Cell C D u q) (hut : u ≤ t)
    (hac : Near A C) (hbc : Near B C) (hbd : Near B D) : Close p q := by
  obtain ⟨a,b,ha,hb,_,ht,hm⟩ := hp
  obtain ⟨c,d,hc,hd,hu,_,hn⟩ := hq
  exact ordered_close hm hn hu hut ht (spoke_hulls_close hac ha hc)
    (spoke_hulls_close hbc hb hc) (spoke_hulls_close hbd hb hd)

private lemma cells_all_close {A B C D : Spoke} {p q : P} {t u : ℝ}
    (hp : Cell A B t p) (hq : Cell C D u q)
    (hac : Near A C) (had : Near A D) (hbc : Near B C) (hbd : Near B D) : Close p q := by
  rcases le_total u t with hut | htu
  · exact cells_ordered_close hp hq hut hac hbc hbd
  · exact symmetric (cells_ordered_close hq hp htu (spoke_near_symm hac)
      (spoke_near_symm had) (spoke_near_symm hbd))

private lemma gap_small {i : Fin 21} {p q : P} {t u : ℝ} (hp : Slot i t p)
    (hq : Slot i u q ∨ Slot (i+1) u q ∨ Slot (i+2) u q) : Close p q := by
  have h0 := row i
  have h1 := row (i+1)
  have e11 : i+1+1 = i+2 := by rw [add_assoc]; rfl
  have e12 : i+1+2 = i+3 := by rw [add_assoc]; rfl
  have e21 : i+2+1 = i+3 := by rw [add_assoc]; rfl
  rcases hq with hq | hq | hq
  · exact cells_all_close hp hq h0.1 h0.2.1 (spoke_near_symm h0.2.1) h1.1
  · apply cells_all_close hp hq h0.2.1 _ h1.1 h1.2.1
    simpa only [e11] using h0.2.2.1
  · apply cells_all_close hp hq h0.2.2.1
    · simpa only [e21] using h0.2.2.2
    · simpa only [e11] using h1.2.1
    · simpa only [e12,e21] using h1.2.2.1

private lemma gap_three {i : Fin 21} {p q : P} {t u : ℝ} (hp : Slot i t p)
    (hq : Slot (i+3) u q) (hut : u ≤ t) : Close p q := by
  have h0 := row i
  have h1 := row (i+1)
  have e12 : i+1+2 = i+3 := by rw [add_assoc]; rfl
  have e13 : i+1+3 = i+4 := by rw [add_assoc]; rfl
  have e31 : i+3+1 = i+4 := by rw [add_assoc]; rfl
  apply cells_ordered_close hp hq hut h0.2.2.2
  · simpa only [e12] using h1.2.2.1
  · simpa only [e13,e31] using h1.2.2.2

/-! ## The three caps and the central hexagon -/

private def Cap (p : P) := Hull [A,E,G,mir G,mir E] p
private def Center (p : P) := Hull [O,Q,K,turn Q,turn K,spin Q,spin K] p

set_option maxHeartbeats 1600000 in
private lemma cap_close {p q : P} (hp : Cap p) (hq : Cap q) : Close p q := by
  apply two_hulls hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl|rfl)
  all_goals
    simp only [Close, A, E, G, mir, H]
    linarith only [sqrt3_mul_self,rt2,prod.1,prod.2]

set_option maxHeartbeats 3200000 in
private lemma center_close {p q : P} (hp : Center p) (hq : Center q) : Close p q := by
  apply two_hulls hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals
    simp only [Close, O, Q, K, spin, turn, H]
    linarith only [sqrt3_mul_self,rt2,prod.1,prod.2]

private lemma cap_mir {p : P} (hp : Cap p) : Cap (mir p) := by
  intro q hq
  apply move_mir
  apply hp
  intro a ha
  apply move_mir (p := mir a) (q := mir q)
  apply hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp [mir,A,G,E]

private lemma center_mir {p : P} (hp : Center p) : Center (mir p) := by
  intro q hq
  apply move_mir
  apply hp
  intro a ha
  apply move_mir (p := mir a) (q := mir q)
  apply hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mir,spin,turn,O,K,Q]

private lemma center_spin {p : P} (hp : Center p) : Center (spin p) := by
  intro q hq
  apply unturn
  apply hp
  intro a ha
  apply unturn
  apply unturn
  apply hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [turn,spin,O,K,Q]

/-! ## Subdivision in coordinate order x ≤ y ≤ z

Split AOD at K on AO and then on the edges DO, AD and ED.
The triangle AEK is subdivided around G. The last split, at N,
is on the median AK and handles the slot crossing the median. -/

private lemma tri_flip {a b c p : P} (h : Tri a b c p) : Tri a c b p := by
  obtain ⟨i,j,k,hi,hj,hk,hs,hx,hy,hz⟩ := h
  exact ⟨i,k,j,hi,hk,hj,by linarith only [hs],by linarith only [hx],
    by linarith only [hy],by linarith only [hz]⟩

private lemma tri_rot {a b c p : P} (h : Tri a b c p) : Tri b c a p := by
  obtain ⟨i,j,k,hi,hj,hk,hs,hx,hy,hz⟩ := h
  exact ⟨j,k,i,hj,hk,hi,by linarith only [hs],by linarith only [hx],
    by linarith only [hy],by linarith only [hz]⟩

private lemma height : 0 < H := by unfold H; positivity

private lemma sector {p : P} (hx : 0 ≤ p.x) (hy : p.x ≤ p.y)
    (hz : p.y ≤ p.z) (hs : p.x+p.y+p.z=H) : Tri A O D p := by
  refine ⟨(p.z-p.y)/H,3*p.x/H,2*(p.y-p.x)/H,
    div_nonneg (sub_nonneg.mpr hz) height.le,div_nonneg (by positivity) height.le,
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hy)) height.le,?_,?_,?_,?_⟩
  all_goals
    try dsimp only [A,O,D]
    field_simp [height.ne']
    linarith only [hs]

private lemma limits : √2 < √3 ∧ √3 < 2*√2 := by
  have hp : (0 : ℝ) < √2 := by positivity
  constructor <;> nlinarith only [sqrt3_pos,hp,sqrt3_mul_self,rt2]

private lemma edge_K : MidSeg A O K := by
  refine ⟨(H-3*√3)/H,3*√3/H,div_pos (by unfold H; linarith only [limits.2]) height,
    div_pos (by positivity) height,?_,?_,?_,?_⟩
  all_goals
    try dsimp only [A,K,O]
    field_simp [height.ne']
  all_goals unfold H
  all_goals ring

private lemma edge_Q : MidSeg O D Q := by
  refine ⟨2*√3/H,(H-2*√3)/H,div_pos (by positivity) height,
    div_pos (by unfold H; linarith only [limits.2,sqrt3_pos]) height,?_,?_,?_,?_⟩
  all_goals
    try dsimp only [O,D,Q]
    field_simp [height.ne']
  all_goals unfold H
  all_goals ring

private lemma edge_E : MidSeg A D E := by
  refine ⟨2*√2/H,2*√3/H,div_pos (by positivity) height,div_pos (by positivity) height,?_,?_,?_,?_⟩
  all_goals
    try dsimp only [A,D,E]
    field_simp [height.ne']
  all_goals try unfold H
  all_goals ring

private lemma edge_F : MidSeg E D F := by
  have hp : (0 : ℝ) < √2 := by positivity
  refine ⟨(√3-√2)/√2,(2*√2-√3)/√2,div_pos (sub_pos.mpr limits.1) hp,
    div_pos (sub_pos.mpr limits.2) hp,?_,?_,?_,?_⟩
  all_goals
    try dsimp only [E,D,F,H]
    field_simp [hp.ne']
  all_goals ring

private lemma inner_G : Interior A E K G := by
  refine ⟨1/3,(√3-√2)/√3,(√2-√3/3)/√3,by norm_num,
    div_pos (sub_pos.mpr limits.1) sqrt3_pos,div_pos (by linarith only [limits.2,sqrt3_pos])
      sqrt3_pos,?_,?_,?_,?_⟩
  all_goals
    try dsimp only [A,E,K,G,H]
    field_simp [sqrt3_pos.ne']
  all_goals ring

private lemma edge_N : MidSeg K A N := by
  refine ⟨(√2+√3/3)/(2*√3),(5*√3/3-√2)/(2*√3),by positivity,
    div_pos (by linarith only [limits.1,sqrt3_pos]) (by positivity),?_,?_,?_,?_⟩
  all_goals
    try dsimp only [K,A,N,H]
    field_simp [sqrt3_pos.ne']
  all_goals ring

/-! ## Switching the diagonal from DK to FQ -/

private lemma on_edge {a b c d p : P} (hd : MidSeg a b d) (hp : Tri d b c p) :
    Tri a b c p := by
  obtain ⟨u,v,hu,hv,hs,dx,dy,dz⟩ := hd
  obtain ⟨i,j,k,hi,hj,hk,ht,px,py,pz⟩ := hp
  exact ⟨i*u,i*v+j,k,mul_nonneg hi hu.le,add_nonneg (mul_nonneg hi hv.le) hj,hk,
    by linear_combination ht + i*hs,
    by linear_combination px + i*dx,by linear_combination py + i*dy,
    by linear_combination pz + i*dz⟩

private lemma mid_flip {a b d : P} (hd : MidSeg a b d) : MidSeg b a d := by
  obtain ⟨i,j,hi,hj,hs,hx,hy,hz⟩ := hd
  exact ⟨j,i,hj,hi,by linarith only [hs],by linarith only [hx],
    by linarith only [hy],by linarith only [hz]⟩

private lemma diagonals : ∃ t : P, MidSeg D K t ∧ MidSeg F Q t := by
  let m := 2*√3-√2
  have hm : 0 < m := by unfold m; linarith only [limits.1,sqrt3_pos]
  let i := √2/m
  let j := (2*√3-2*√2)/m
  let t : P := ⟨i*D.x+j*K.x,i*D.y+j*K.y,i*D.z+j*K.z⟩
  refine ⟨t,⟨i,j,div_pos (by positivity) hm,div_pos (by linarith only [limits.1]) hm,
    ?_,rfl,rfl,rfl⟩,⟨(2*√2-√3)/m,(3*√3-3*√2)/m,div_pos (sub_pos.mpr limits.2) hm,
      div_pos (by linarith only [limits.1]) hm,?_,?_,?_,?_⟩⟩
  all_goals
    try dsimp only [t,i,j,D,K,F,Q,H]
    field_simp [hm.ne']
  all_goals try unfold m
  all_goals ring

private lemma cross {p : P} (hp : Tri D K F p ∨ Tri D K Q p) :
    Tri F Q D p ∨ Tri F Q K p := by
  obtain ⟨t,e,g⟩ := diagonals
  rcases hp with h | h
  · rcases split_edge e h with a | b
    · exact .inl (tri_flip (tri_rot (on_edge (mid_flip g) (tri_rot a))))
    · exact .inr (tri_flip (tri_rot (on_edge (mid_flip g) (tri_flip b))))
  · rcases split_edge e h with a | b
    · exact .inl (on_edge g (tri_rot a))
    · exact .inr (on_edge g (tri_flip b))

private lemma edge_G : MidSeg (mir G) G N := by
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  all_goals simp only [N,mir,G]; ring

private lemma cell_reverse_first {a b c d p : P} (hp : Tri b c d p) :
    ∃ t, Cell (a,b) (c,d) t p := by
  obtain ⟨t,x,y,hx,hy,h₀,h₁,e⟩ := cell_right (b := a) hp
  refine ⟨t,x,y,?_,hy,h₀,h₁,e⟩
  intro q hq
  apply hx
  intro z hz
  apply hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  exact Or.symm hz

private def Part (p : P) :=
  Cap p ∨ Center p ∨ (∃ t, Cell (mir G,K) (G,K) t p) ∨ (∃ t, Cell (G,K) (E,K) t p) ∨
    (∃ t, Cell (E,K) (F,Q) t p) ∨ ∃ t, Cell (F,Q) (D,Q) t p

private lemma middle_pair {p : P} (hp : Tri D K F p ∨ Tri D K Q p) : Part p := by
  rcases cross hp with a | b
  · exact .inr (.inr (.inr (.inr (.inr (cell_right (tri_flip a))))))
  · exact .inr (.inr (.inr (.inr (.inl (cell_reverse_first (tri_rot (tri_rot b)))))))

private lemma ordered_cover {p : P} (hx : 0 ≤ p.x) (hy : p.x ≤ p.y)
    (hz : p.y ≤ p.z) (hs : p.x+p.y+p.z=H) : Part p := by
  rcases split_edge edge_K (sector hx hy hz hs) with a | b
  · rcases split_edge edge_E (tri_flip a) with e | f
    · rcases fan inner_G e with c | d | r
      · exact .inl (tri_hull c (member (by simp)) (member (by simp)) (member (by simp)))
      · exact .inr (.inr (.inr (.inl (cell_right (tri_rot (tri_rot d))))))
      · rcases split_edge edge_N r with w | v
        · exact .inr (.inr (.inl (cell_right (on_edge edge_G (tri_rot w)))))
        · have hn : Cap N := by
            apply tri_hull (a := mir G) (b := G) (c := G) _ (member (by simp))
              (member (by simp)) (member (by simp))
            obtain ⟨i,j,hi,hj,sm,ex,ey,ez⟩ := edge_G
            exact ⟨i,j,0,hi.le,hj.le,le_rfl,by simpa using sm,by simpa using ex,
              by simpa using ey,by simpa using ez⟩
          exact .inl (tri_hull v hn (member (by simp)) (member (by simp)))
    · rcases split_edge edge_F f with u | v
      · exact .inr (.inr (.inr (.inr (.inl (cell_left (tri_flip u))))))
      · exact middle_pair (.inl (tri_rot v))
  · rcases split_edge edge_Q (tri_rot b) with u | v
    · exact .inr (.inl (tri_hull u (member (by simp)) (member (by simp)) (member (by simp))))
    · exact middle_pair (.inr (tri_rot v))

/-! ## Reflections, rotations and the cover of the entire triangle -/

private def special (p : P) : Fin 4 → Prop := ![Cap p,Cap (turn p),Cap (spin p),Center p]

private def Assigned (p : P) (i : Fin 4 ⊕ Fin 21) (t : ℝ) :=
  match i with
  | .inl j => special p j
  | .inr j => Slot j t p

private def Covered (p : P) := ∃ i t, Assigned p i t

private lemma cell_spin {a b : Spoke} {t : ℝ} {p : P} (h : Cell a b t p) :
    Cell (nextSide a) (nextSide b) t (spin p) := by
  have move {s : Spoke} {w : P} (hw : Hull [s.1,s.2] w) : Hull [spin s.1,spin s.2] (spin w) := by
    intro q hq
    apply unturn
    apply hw
    intro r hr
    apply unturn
    apply unturn
    apply hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> simp [spin]
  obtain ⟨x,y,hx,hy,h₀,h₁,ex,ey,ez⟩ := h
  exact ⟨spin x,spin y,move (s := a) hx,move (s := b) hy,h₀,h₁,ey,ez,ex⟩

private def reflectSpoke (s : Spoke) : Spoke := (mir s.1,mir s.2)

private lemma cell_mir {a b : Spoke} {t : ℝ} {p : P} (h : Cell a b t p) :
    Cell (reflectSpoke b) (reflectSpoke a) (1-t) (mir p) := by
  have move {s : Spoke} {w : P} (hw : Hull [s.1,s.2] w) : Hull [mir s.1,mir s.2] (mir w) := by
    intro q hq
    apply move_mir
    apply hw
    intro r hr
    apply move_mir (p := mir r) (q := mir q)
    apply hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> simp [mir]
  obtain ⟨x,y,hx,hy,h₀,h₁,ex,ey,ez⟩ := h
  refine ⟨mir y,mir x,move (s := b) hy,move (s := a) hx,sub_nonneg.mpr h₁,
    sub_le_self _ h₀,?_⟩
  simp only [Mix,mir]
  exact ⟨by linarith only [ey],by linarith only [ex],by linarith only [ez]⟩

private lemma spin_cover {p : P} (h : Covered p) : Covered (spin p) := by
  obtain ⟨k,t,hk⟩ := h
  rcases k with i | i
  · fin_cases i
    · exact ⟨.inl 1,t,hk⟩
    · exact ⟨.inl 2,t,hk⟩
    · exact ⟨.inl 0,t,hk⟩
    · exact ⟨.inl 3,t,center_spin (p := p) hk⟩
  · refine ⟨.inr (i+7),t,?_⟩
    change Cell (spoke (i+7)) (spoke (i+7+1)) t (spin p)
    rw [add_right_comm i 7 1,rotate_spoke,rotate_spoke]
    exact cell_spin hk

private lemma part_cover {p : P} (h : Part p) : Covered p ∧ Covered (mir p) := by
  rcases h with c | c | ⟨t,a⟩ | ⟨t,a⟩ | ⟨t,a⟩ | ⟨t,a⟩
  · exact ⟨⟨.inl 0,0,c⟩,⟨.inl 0,0,cap_mir c⟩⟩
  · exact ⟨⟨.inl 3,0,c⟩,⟨.inl 3,0,center_mir c⟩⟩
  · exact ⟨⟨.inr 1,t,a⟩,⟨.inr 1,1-t,cell_mir a⟩⟩
  · exact ⟨⟨.inr 2,t,a⟩,⟨.inr 0,1-t,cell_mir a⟩⟩
  · exact ⟨⟨.inr 3,t,a⟩,⟨.inr 20,1-t,cell_mir a⟩⟩
  · exact ⟨⟨.inr 4,t,a⟩,⟨.inr 19,1-t,cell_mir a⟩⟩

private lemma top_cover {p : P} (hx : 0 ≤ p.x) (hy : 0 ≤ p.y)
    (hxz : p.x ≤ p.z) (hyz : p.y ≤ p.z) (hs : p.x+p.y+p.z=H) : Covered p := by
  rcases le_total p.x p.y with e | e
  · exact (part_cover (ordered_cover hx e hyz hs)).1
  · exact (part_cover (ordered_cover (p := mir p) hy e hxz
      (by simp only [mir]; linarith only [hs]))).2

private lemma covered (p : P) (hn : 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z ∧ p.x+p.y+p.z=H) :
    Covered p := by
  obtain ⟨hx,hy,hz,hs⟩ := hn
  have high : (p.x ≤ p.z ∧ p.y ≤ p.z) ∨ (p.z ≤ p.y ∧ p.x ≤ p.y) ∨
      (p.y ≤ p.x ∧ p.z ≤ p.x) := by
    rcases le_total p.x p.y with h | h
    · rcases le_total p.y p.z with k | k
      · exact .inl ⟨h.trans k,k⟩
      · exact .inr (.inl ⟨k,h⟩)
    · rcases le_total p.x p.z with k | k
      · exact .inl ⟨k,h.trans k⟩
      · exact .inr (.inr ⟨h,k⟩)
  rcases high with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact top_cover hx hy a b hs
  · rw [show p = spin (turn p) from rfl]
    exact spin_cover (top_cover (p := turn p) hz hx a b (by simp only [turn]; linarith only [hs]))
  · rw [show p = spin (spin (spin p)) from rfl]
    exact spin_cover (spin_cover (top_cover (p := spin p) hy hz a b
      (by simp only [spin,turn]; linarith only [hs])))

private lemma special_close {p q : P} {k : Fin 4} (hp : special p k) (hq : special q k) :
    Close p q := by
  fin_cases k
  · exact cap_close hp hq
  · exact unturn (cap_close hp hq)
  · exact unturn (unturn (cap_close hp hq))
  · exact center_close hp hq

private lemma count_eleven (f : Fin 11 → Fin 4 ⊕ Fin 21) (t : Fin 11 → ℝ)
    (unique : ∀ i j k, f i = .inl k → f j = .inl k → i = j)
    (apart : ∀ i j k, f i = .inr k →
      (f j = .inr k ∨ f j = .inr (k+1) ∨ f j = .inr (k+2)) → i = j)
    (strict : ∀ i j k, f i = .inr k → f j = .inr (k+3) → t i < t j) : False := by
  classical
  let offsetOf (a : Fin 3) : Fin 21 := a.castLE (by decide : 3 ≤ 21)
  let slot (k : Fin 21) (a : Fin 3) := k + (offsetOf a)
  let stamp (z : Fin 11 × Fin 3) : (Fin 4 × Fin 3) ⊕ Fin 21 :=
    match f z.1 with
    | .inl k => .inl (k,z.2)
    | .inr k => .inr (slot k z.2)
  have overlap : ∀ (k l : Fin 21) (a b : Fin 3), slot k a = slot l b →
      (l = k ∨ l = k+1 ∨ l = k+2) ∨ (k = l+1 ∨ k = l+2) := by
    dsimp [slot,offsetOf]
    decide +kernel
  have inj : Function.Injective stamp := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    cases hi : f i with
    | inl k =>
      cases hj : f j with
      | inl l =>
        have pair : (k,a) = (l,b) := by simpa only [stamp,hi,hj,Sum.inl.injEq] using eq
        obtain ⟨kl,ab⟩ := Prod.mk.inj pair
        exact Prod.ext (unique i j k hi (kl.symm ▸ hj)) ab
      | inr l => simp [stamp,hi,hj] at eq
    | inr k =>
      cases hj : f j with
      | inl l => simp [stamp,hi,hj] at eq
      | inr l =>
        have e : slot k a = slot l b := by simpa [stamp,hi,hj] using eq
        have ij : i = j := by
          rcases overlap k l a b e with (h | h | h) | (h | h)
          · exact apart i j k hi (Or.inl (h ▸ hj))
          · exact apart i j k hi (Or.inr (Or.inl (h ▸ hj)))
          · exact apart i j k hi (Or.inr (Or.inr (h ▸ hj)))
          · exact (apart j i l hj (Or.inr (Or.inl (h ▸ hi)))).symm
          · exact (apart j i l hj (Or.inr (Or.inr (h ▸ hi)))).symm
        subst j
        have kl : k = l := Sum.inr.inj (hi.symm.trans hj)
        subst l
        have offset : (offsetOf a) = (offsetOf b) := add_left_cancel e
        have embed : ∀ x y : Fin 3, (offsetOf x) = (offsetOf y) → x = y := by dsimp [offsetOf]; decide
        exact congrArg (fun z => (i,z)) (embed a b offset)
  have full : Finset.univ.image stamp = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ inj]; decide
  have outer (k : Fin 21) : ∃ (i : Fin 11) (l : Fin 21) (a : Fin 3),
      f i = .inr l ∧ slot l a = k := by
    have mem : Sum.inr k ∈ Finset.univ.image stamp := by rw [full]; simp
    obtain ⟨⟨i,a⟩,_,eq⟩ := Finset.mem_image.mp mem
    cases hi : f i with
    | inl u => simp [stamp,hi] at eq
    | inr l => exact ⟨i,l,a,hi,by simpa [stamp,hi] using eq⟩
  let occupied := Finset.univ.filter (fun i => ∃ k : Fin 21, f i = .inr k)
  obtain ⟨i₀,l₀,_,h₀,_⟩ := outer 0
  have nonempty : occupied.Nonempty :=
    ⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l₀,h₀⟩⟩
  obtain ⟨i,hi,maximum⟩ := occupied.exists_max_image t nonempty
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨j,l,a,hj,slotEq⟩ := outer (k+3)
  have next : ∀ (k l : Fin 21) (a : Fin 3), slot l a = k+3 →
      l = k+3 ∨ ((l = k+1 ∨ l = k+2) ∧ k ≠ l) := by
    dsimp [slot,offsetOf]
    decide +kernel
  rcases next k l a slotEq with h | ⟨h,ne⟩
  · have mem : j ∈ occupied := Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hj⟩
    exact (not_lt_of_ge (maximum j mem)) (strict i j k hk (h ▸ hj))
  · have ij : i = j := by
      rcases h with h | h
      · exact apart i j k hk (Or.inr (Or.inl (h ▸ hj)))
      · exact apart i j k hk (Or.inr (Or.inr (h ▸ hj)))
    subst j
    exact ne (Sum.inr.inj (hk.symm.trans hj))

private lemma normalize {s : ℝ} {p : Fin 11 → Plane} (pack : IsPacking s p)
    (short : s < 4+2*√3+4*√6/3) :
    ∃ f : Fin 11 → P, (∀ i, 0 ≤ (f i).x ∧ 0 ≤ (f i).y ∧ 0 ≤ (f i).z ∧
      (f i).x + (f i).y + (f i).z = H) ∧ ∀ i j, i ≠ j → ¬ Close (f i) (f j) := by
  have rad : √(6:ℝ) = √3 * √2 := calc
    √(6:ℝ) = √((3:ℝ)*2) := by norm_num
    _ = _ := Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3) _
  have product : √3 * √(6:ℝ) = 3 * √2 := by rw [rad, ← mul_assoc, sqrt3_mul_self]
  have hsmall : h s < H := by
    unfold H
    by_contra! hbig
    have ht : √3 * (2+2*√6/3) ≤ h s := by linarith only [hbig,product]
    linarith only [short, le_side ht]
  exact scale (n := 9) pack hsmall

public theorem lower : RadicalLowerBound 11 [(12,1),(6,3),(4,6)] 3 := by
  intro s p pack
  norm_num [radical]
  by_contra! h
  obtain ⟨f, inside, far⟩ := normalize pack (by linarith only [h])
  have assign (i : Fin 11) : ∃ k t, Assigned (f i) k t := covered (f i) (inside i)
  choose labels phase hpos using assign
  apply count_eleven labels phase
  · intro i j k hi hj
    by_contra ne
    have pi := hpos i
    have pj := hpos j
    rw [hi] at pi
    rw [hj] at pj
    exact far i j ne (special_close (k := k) pi pj)
  · intro i j k hi hj
    by_contra ne
    have pi := hpos i
    have pj := hpos j
    rw [hi] at pi
    apply far i j ne
    apply gap_small (i := k) (t := phase i) (u := phase j) pi
    rcases hj with e | e | e <;> rw [e] at pj
    · exact .inl pj
    · exact .inr (.inl pj)
    · exact .inr (.inr pj)
  · intro i j k hi hj
    have ne : i ≠ j := by
      intro eq
      subst j
      have impossible : ∀ l : Fin 21, l ≠ l+3 := by decide
      exact impossible k (Sum.inr.inj (hi.symm.trans hj))
    have pi := hpos i
    have pj := hpos j
    rw [hi] at pi
    rw [hj] at pj
    by_contra! hu
    exact far i j ne (gap_three (i := k) pi pj hu)

end Eleven

end LeapsInBounds.Proofs.CircleInTrianglePartitions
