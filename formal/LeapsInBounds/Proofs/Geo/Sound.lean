import LeapsInBounds.Proofs.Geo.Packed
import LeapsInBounds.Proofs.Geo.LocalDemand

namespace C1584.StarTable
open LocalDemand Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536

-- The tiling and rank arguments are specialized from Spread, Batch and RankSound.
theorem ones_pos {a : Nat} (h : 0 < a) : 0 < ones a := by
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  simp only [Nat.pow_zero] at this
  unfold ones
  omega

theorem full_add (a b : Nat) : ones (a+b) = ones a + 2^a * ones b := by
  have h : 0 < 2^a := Nat.pow_pos (by decide)
  have g : 0 < 2^b := Nat.pow_pos (by decide)
  unfold ones
  rw [Nat.pow_add,Nat.mul_sub,Nat.mul_one]
  have := Nat.le_mul_of_pos_right (2^a) g
  omega

theorem chunk {w : Nat} (_hw : 0 < w) (n : Nat) :
    ones (n*w) = ones w * (ones (n*w) / ones w) := by
  apply (Nat.mul_div_cancel' _).symm
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm,full_add]
    exact Nat.dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)

theorem tile_step {w : Nat} (hw : 0 < w) (n x : Nat) :
    tile w (n+1) x = x % 2^w + 2^w * tile w n x := by
  unfold tile
  conv => lhs; rw [Nat.succ_mul,Nat.add_comm,full_add,chunk hw n]
  have eq (y : Nat) : (ones w + 2^w * (ones w * y)) / ones w = 1 + 2^w*y := by
    rw [Nat.mul_left_comm (2^w),Nat.add_mul_div_left _ _ (ones_pos hw),Nat.div_self (ones_pos hw)]
  rw [eq,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]

theorem bit_tile {w n i : Nat} (hw : 0 < w) (hi : i < n*w) (x : Nat) :
    (tile w n x).testBit i = x.testBit (i%w) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [Nat.succ_mul] at hi
    rw [tile_step hw]
    have h0 : 0 < 2^w := Nat.pow_pos (by decide)
    by_cases e : i < w
    · have z := Nat.testBit_mod_two_pow (x % 2^w + 2^w * tile w n x) w i
      rw [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.testBit_mod_two_pow,decide_eq_true e,
        Bool.true_and,Bool.true_and] at z
      rw [Nat.mod_eq_of_lt e]
      exact z.symm
    · have he : w ≤ i := by omega
      conv => lhs; arg 2; rw [← Nat.sub_add_cancel he]
      rw [Nat.testBit_add,Nat.add_mul_div_left _ _ h0,Nat.div_eq_of_lt (Nat.mod_lt x h0),
        Nat.zero_add,ih (by omega)]
      have a := Nat.add_mod_right (i-w) w
      rw [Nat.sub_add_cancel he] at a
      rw [a]

theorem together {n w : Nat} (hn : 0 < n) (hw : w % n = 1 % n)
    {i j : Nat} (hi : i < n) (hj : j < w) :
    ∃ k, k < n*w ∧ k%n = i ∧ k%w = j := by
  let t := i + n - j%n
  let a := t % n
  have ha : a < n := Nat.mod_lt t hn
  have h : (j + a*w)%n = i := by
    rw [Nat.add_mod,Nat.mul_mod,hw,← Nat.mul_mod, Nat.mul_one]
    simp only [a,Nat.mod_mod,Nat.mod_add_mod,Nat.add_mod_mod]
    rw [Nat.add_mod,← Nat.mod_add_mod]
    have b : j%n + t = i + n := by
      have := Nat.mod_lt j hn
      unfold t
      omega
    rw [Nat.mod_mod, Nat.add_mod_mod,b,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  refine ⟨j + a*w,?_,h,?_⟩
  · have := Nat.mul_le_mul_right w (show a+1 ≤ n from ha)
    rw [Nat.succ_mul] at this
    omega
  · rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]

def count (r : ℕ) (ws : List ℕ) := (ws.filter fun w => w.testBit r).length

def atleast (live : ℕ) : List ℕ → ℕ → ℕ
  | _, 0 => live
  | [], _+1 => 0
  | w::ws, n+1 => atleast live ws (n+1) ||| (w &&& atleast live ws n)

section
variable {live r : ℕ}

theorem atBit (hr : live.testBit r = true) (ws : List ℕ) (n : ℕ) :
    (atleast live ws n).testBit r = true ↔ n ≤ count r ws := by
  induction ws generalizing n with
  | nil => cases n <;> simp [count,atleast,hr]
  | cons w ws ih =>
    cases n with
    | zero => simp [atleast,hr]
    | succ n =>
      rw [atleast,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,ih]
      cases h : w.testBit r <;> simp [count,h]; omega

end
theorem update (w a : Nat) (entries : List Nat) (n : Nat) :
    level a (augment w a entries) (n+1) =
      level a entries (n+1) ||| (w &&& level a entries n) := by
  induction entries generalizing a n with
  | nil =>
    cases n with
    | zero => simp [level,augment]
    | succ n => simp [level,augment]
  | cons b bs ih =>
    cases n with
    | zero => simp [level,augment]
    | succ n =>
      have z := ih b n
      cases n <;> simp [level,augment] at z ⊢ <;> exact z

theorem level_eq (live : Nat) (ws : List Nat) (n : Nat) :
    level live (ranks live ws) n = atleast live ws n := by
  induction ws generalizing n with
  | nil => cases n <;> simp [ranks,level,atleast]
  | cons w ws ih =>
    cases n with
    | zero => rfl
    | succ n => rw [ranks,update,ih,ih,atleast]

theorem unionBit {α : Type} (L : List α) (f : α → Nat) (n : Nat) :
    (unionBits L f).testBit n = true ↔ ∃ i ∈ L, (f i).testBit n = true := by
  induction L with
  | nil => simp [unionBits]
  | cons j js ih =>
    change (f j ||| unionBits js f).testBit n = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp

/-- A triple has no row in the encoded star containing its three labels. -/
def misses (a : Rows) (p : Nat) (i j k : V) : Prop :=
  ¬ ∃ r ∈ a, ((col r i).testBit p = true ∧ (col r j).testBit p = true) ∧
      (col r k).testBit p = true

def completeFor (a : Rows) (p q : Nat) (U : Finset (Finset V)) : Prop :=
  ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k → misses a p i j k → misses a q i j k →
    ({i,j,k} : Finset V) ∈ U

variable {a : Rows} {U : Finset (Finset V)} {p q n d : Nat}

theorem hole {i j k : V} (hp : p < n) (b : (missBits a n i j k).testBit p = true) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ misses a p i j k := by
  unfold missBits at b
  split at b
  · simp at b
  next h =>
    simp only [Bool.or_eq_true, beq_iff_eq,not_or] at h
    have hon : (ones n).testBit p = true := by simp [ones,Nat.testBit_two_pow_sub_one,hp]
    rw [Nat.testBit_xor,hon,Bool.true_xor,Bool.not_eq_true',← Bool.not_eq_true,unionBit] at b
    simp only [Nat.testBit_and,Bool.and_eq_true] at b
    exact ⟨h.1.1,h.1.2,h.2,b⟩

theorem neighbors (hp : p < n) (hq : q < n) (hd : d < n*(n+1))
    (dp : d % n = p) (dq : d % (n+1) = q) (hs : completeFor a p q U)
    {i j : V} (hit : (edge a n i j).testBit d = true) :
    i ≠ j ∧ i ∈ hood U i ∧ j ∈ hood U i := by
  rw [edge,unionBit] at hit
  obtain ⟨k,_,h⟩ := hit
  have hd' : d < (n+1)*n := by rw [Nat.mul_comm]; exact hd
  rw [pairWord,Nat.testBit_and,Bool.and_eq_true,bit_tile (by omega : 0 < n) hd',
    bit_tile (by omega : 0 < n+1) hd,dp,dq] at h
  obtain ⟨ij,ik,jk,m⟩ := hole hp h.1
  have u := hs i j k ij ik jk m (hole hq h.2).2.2.2
  have z : ({i,j,k} : Finset V) ∈ U.filter (fun t => i ∈ t) :=
    mem_filter.mpr ⟨u,by simp⟩
  exact ⟨ij,mem_biUnion.mpr ⟨_,z,by simp⟩,mem_biUnion.mpr ⟨_,z,by simp⟩⟩

theorem oneCost (hp : p < n) (hq : q < n) (hd : d < n*(n+1))
    (dp : d % n = p) (dq : d % (n+1) = q) (hs : completeFor a p q U)
    (hl : (live n).testBit d = true) (i : V) :
    count d (contribution (live n) (vs.map (edge a n i))) ≤ cost U i := by
  let L := vs.filter fun j => (edge a n i j).testBit d
  have card : count d (vs.map (edge a n i)) = L.toFinset.card := by
    have lnd : L.Nodup := List.Nodup.filter _ (List.nodup_finRange 12)
    rw [List.toFinset_card_of_nodup lnd]
    simp [count,L,vs,List.filter_map,Function.comp_def]
  have subset : L.toFinset ⊆ hood U i := by
    intro j hj
    exact (neighbors hp hq hd dp dq hs (List.mem_filter.mp (List.mem_toFinset.mp hj)).2).2.2
  have more (h : 1 ≤ L.toFinset.card) : L.toFinset.card < (hood U i).card := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp h
    have mem := (neighbors hp hq hd dp dq hs (i:=i) (j:=j)
      (List.mem_filter.mp (List.mem_toFinset.mp hj)).2).2.1
    apply Finset.card_lt_card
    refine ⟨subset,fun contra => ?_⟩
    exact (neighbors hp hq hd dp dq hs (i:=i) (j:=i)
      (List.mem_filter.mp (List.mem_toFinset.mp (contra mem))).2).1 rfl
  have eq (k) :
      (level (live n) (ranks (live n) (vs.map (edge a n i))) k).testBit d = true ↔
        k ≤ L.toFinset.card := by rw [level_eq,atBit hl,card]
  unfold contribution
  rw [show ∀ l, count d l = List.countP (fun w : Nat => w.testBit d) l
    from fun _ => List.countP_eq_length_filter.symm]
  simp only [List.countP_cons,eq,List.countP_nil,cost]
  by_cases h : 1 ≤ L.toFinset.card
  · have := more h
    split_ifs <;> omega
  · split_ifs <;> omega

theorem sound {h : Nat} (ok : test a n h = true) (hp : p < n) (hq : q < n)
    (hs : completeFor a p q U) : 7*h < demand U := by
  have hn : 0 < n := by omega
  have mod : (n+1) % n = 1 % n := by rw [Nat.add_mod_left]
  obtain ⟨d,hd,dp,dq⟩ := together hn mod hp (by omega : q < n+1)
  have hl : (live n).testBit d = true := by
    rw [live,bit_tile (by omega : 0 < n+1) hd,dq]
    simp [ones,Nat.testBit_two_pow_sub_one,hq]
  have lb : 7*h+1 ≤ count d (tokens a n) := by
    rw [← atBit hl,← level_eq,show level (live n) (ranks (live n) (tokens a n)) (7*h+1) =
      live n from beq_iff_eq.mp ok]
    exact hl
  have upper (xs : List V) :
      count d (xs.flatMap fun i => contribution (live n) (vs.map (edge a n i))) ≤
        (xs.map (cost U)).sum := by
    induction xs with
    | nil => simp [count]
    | cons i xs ih =>
      have b := oneCost hp hq hd dp dq hs hl i
      simp only [List.flatMap_cons,List.map_cons,List.sum_cons,count,List.filter_append,
        List.length_append] at ih b ⊢
      exact Nat.add_le_add b ih
  have all : vs.toFinset = univ := by ext; simp [vs]
  unfold demand
  rw [← all,List.sum_toFinset _ (show vs.Nodup from List.nodup_finRange 12)]
  exact Nat.le_trans lb (upper vs)

theorem exclusion {h : Nat} (ok : test a n h = true) (hp : p < n) (hq : q < n)
    (hs : completeFor a p q U) {J : Type} {I : Finset J} {R : J → Finset V}
    (cov : covers U I R) (sz : ∀ j ∈ I, (R j).card = 7) : h < I.card := by
  have := sound ok hp hq hs
  have := budget cov sz
  omega

end C1584.StarTable
