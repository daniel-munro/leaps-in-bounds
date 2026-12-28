import LeapsInBounds.Proofs.Geo.Sound
import LeapsInBounds.Proofs.Geo.ShortTie

/-! A packed check of the equality rule, with a short list of candidate
pairs. The witnesses can vary between the pairs of input stars. -/
namespace C1584.StarTable
open Finset LocalDemand
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

def beyond (a : Rows) (n : Nat) (v j : V) :=
  if j == v then 0 else live n ^^^ edge a n v j

def remEdge (a : Rows) (n : Nat) (v w i : V) :=
  unionBits vs fun j => pairWord n (missBits a n w i j) &&&
    (beyond a n v i ||| beyond a n v j)

def witness (a : Rows) (n : Nat) (v w : V) :=
  let f := ranks (live n) (vs.map (edge a n v))
  let g := ranks (live n) (vs.map (remEdge a n v w))
  (level (live n) f 6 ^^^ level (live n) f 7) &&& edge a n v w &&& level (live n) g 7

/-- The two checks are split to bound kernel memory. The mask e is
    an untrusted hint for possible ties. -/
def includesTies (a : Rows) (n e : Nat) :=
  let t := ranks (live n) (tokens a n)
  (level (live n) t 22 ||| (level (live n) t 21 &&& e)) == live n

def rejectsTies (a : Rows) (n e : Nat) (L : List (V × V)) :=
  let h := unionBits L fun vw => witness a n vw.1 vw.2
  (e &&& h) == e

/-- Compress the suggested pair indices by block permutations. Their
    action need not be justified since both checks inspect the result. -/
def ties (n r : Nat) (pairs : List (Nat × Nat)) :=
  let u := n / r
  let index := fun i j => j + (n+1)*((n+i-j)%n)
  unionBits (List.range r) fun k =>
    let swap := fun i => (i / u ^^^ k) * u + i % u
    unionBits pairs fun ij =>
      let p := swap ij.1
      let q := swap ij.2
      (1 <<< index p q) ||| (1 <<< index q p)

variable {a : Rows} {U : Finset (Finset V)} {p q n d : Nat}

private def adj (d : Nat) (f : V → Nat) := (vs.filter fun j => (f j).testBit d).toFinset

private theorem adjCard (d : Nat) (f : V → Nat) :
    count d (vs.map f) = (adj d f).card := by
  unfold adj vs
  rw [List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange 12))]
  simp [count,List.filter_map,Function.comp_def]

private theorem adjMem (d : Nat) (f : V → Nat) (j : V) :
    j ∈ adj d f ↔ (f j).testBit d = true := by simp [adj,vs]

private theorem upper (hp : p < n) (hq : q < n) (hd : d < n*(n+1))
    (dp : d % n = p) (dq : d % (n+1) = q) (hs : completeFor a p q U)
    (hl : (live n).testBit d = true) (lb : 21 ≤ count d (tokens a n))
    (small : demand U ≤ 21) (v : V) :
    count d (contribution (live n) (vs.map (edge a n v))) = cost U v ∧
    demand U = 21 ∧ count d (tokens a n) = 21 := by
  let f := fun i => count d (contribution (live n) (vs.map (edge a n i)))
  have h (xs : List V) : count d (xs.flatMap fun i => contribution (live n) (vs.map (edge a n i))) =
      (xs.map f).sum := by
    induction xs with
    | nil => simp [count]
    | cons i xs ih => simp [f,count] at ih ⊢; exact ih
  have le : ∀ i ∈ (univ : Finset V), f i ≤ cost U i :=
    fun i _ => oneCost hp hq hd dp dq hs hl i
  have all : vs.toFinset = univ := by ext; simp [vs]
  have cnt : count d (tokens a n) = ∑ i, f i := by
    rw [tokens,h,← List.sum_toFinset _ (show vs.Nodup from List.nodup_finRange 12),all]
  rw [cnt] at lb
  have eq : (∑ i, f i) = demand U := (sum_le_sum le).antisymm (small.trans lb)
  have eq21 := small.antisymm (lb.trans eq.le)
  exact ⟨(sum_eq_sum_iff_of_le le).mp eq v (mem_univ _),eq21,cnt.trans (eq.trans eq21)⟩

private theorem hoodEq (hp : p < n) (hq : q < n) (hd : d < n*(n+1))
    (dp : d % n = p) (dq : d % (n+1) = q) (hs : completeFor a p q U)
    (hl : (live n).testBit d = true) (v : V)
    (eq : count d (contribution (live n) (vs.map (edge a n v))) = cost U v)
    (six : (adj d (edge a n v)).card = 6) :
    (hood U v).card = 7 ∧ insert v (adj d (edge a n v)) = hood U v := by
  have h (j) (hj : j ∈ adj d (edge a n v)) :=
    neighbors hp hq hd dp dq hs ((adjMem ..).mp hj)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (adj d (edge a n v)).card by omega)
  have sub : insert v (adj d (edge a n v)) ⊆ hood U v := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact (h j hj).2.1
    · exact (h k hk).2.2
  have c : (insert v (adj d (edge a n v))).card = 7 := by
    rw [card_insert_of_notMem (fun e => (h _ e).1 rfl),six]
  have lo := card_le_card sub
  have ge (k) : (level (live n) (ranks (live n) (vs.map (edge a n v))) k).testBit d = true ↔
      k ≤ 6 := by rw [level_eq,atBit hl,adjCard,six]
  unfold contribution at eq
  rw [show ∀ l, count d l = List.countP (fun w : Nat => w.testBit d) l
    from fun _ => List.countP_eq_length_filter.symm] at eq
  simp [ge,cost] at eq
  have hi : (hood U v).card = 7 := by split_ifs at eq <;> omega
  exact ⟨hi,eq_of_subset_of_card_le sub (by omega)⟩

private theorem remBig (hp : p < n) (hq : q < n) (hd : d < n*(n+1))
    (dp : d % n = p) (dq : d % (n+1) = q) (hs : completeFor a p q U)
    (v w : V) (hv : insert v (adj d (edge a n v)) = hood U v)
    (hg : 7 ≤ (adj d (remEdge a n v w)).card) :
    8 ≤ (hood (remaining U v) w).card := by
  have away (j : V) (hj : (beyond a n v j).testBit d = true) : j ∉ hood U v := by
    rw [← hv,mem_insert,adjMem]
    unfold beyond at hj
    split at hj
    · simp at hj
    next ne =>
      rw [Nat.testBit_xor] at hj
      have hl : (live n).testBit d = true := by
        rw [live,bit_tile (by omega : 0 < n+1) hd,dq]
        simp [ones,Nat.testBit_two_pow_sub_one,hq]
      simp [hl] at hj
      simp [hj,show j ≠ v from by simpa using ne]
  have hit (i : V) (hi : i ∈ adj d (remEdge a n v w)) :
      w ≠ i ∧ w ∈ hood (remaining U v) w ∧ i ∈ hood (remaining U v) w := by
    rw [adjMem,remEdge,unionBit] at hi
    obtain ⟨j,_,h⟩ := hi
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at h
    obtain ⟨h,rem⟩ := h
    have hd' : d < (n+1)*n := by rw [Nat.mul_comm]; exact hd
    rw [pairWord,Nat.testBit_and,Bool.and_eq_true,bit_tile (by omega : 0 < n) hd',
      bit_tile (by omega : 0 < n+1) hd,dp,dq] at h
    obtain ⟨wi,wj,ij,hm⟩ := hole hp h.1
    have m := hs w i j wi wj ij hm (hole hq h.2).2.2.2
    have sub : ¬ ({w,i,j} : Finset V) ⊆ hood U v :=
      fun e => rem.elim (fun g => away i g (e (by simp))) (fun g => away j g (e (by simp)))
    have z : ({w,i,j} : Finset V) ∈ (remaining U v).filter (fun t => w ∈ t) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨m,sub⟩,by simp⟩
    exact ⟨wi,mem_biUnion.mpr ⟨_,z,by simp⟩,mem_biUnion.mpr ⟨_,z,by simp⟩⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (adj d (remEdge a n v w)).card by omega)
  exact Nat.lt_of_le_of_lt hg (card_lt_card
    ⟨fun j hj => (hit j hj).2.2,fun g => (hit _ (g (hit i hi).2.1)).1 rfl⟩)

theorem forcedSound {L : List (V × V)} {x : Nat} (ok : includesTies a n x = true)
    (rej : rejectsTies a n x L = true) (hp : p < n)
    (hq : q < n) (hs : completeFor a p q U) : rejects U 3 := by
  by_cases small : demand U ≤ 21
  · have hn : 0 < n := by omega
    have mod : (n+1) % n = 1 % n := by rw [Nat.add_mod_left]
    obtain ⟨d,hd,dp,dq⟩ := together hn mod hp (by omega : q < n+1)
    have hl : (live n).testBit d = true := by
      rw [live,bit_tile (by omega : 0 < n+1) hd,dq]
      simp [ones,Nat.testBit_two_pow_sub_one,hq]
    have e := congrArg (fun x : Nat => x.testBit d) (beq_iff_eq.mp ok)
    rw [hl,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
      level_eq,level_eq,atBit hl,atBit hl] at e
    rcases e with strict|⟨lb,he⟩
    · have := (upper hp hq hd dp dq hs hl (by omega) small 0).2.2
      omega
    have tie := congrArg (fun y : Nat => y.testBit d) (beq_iff_eq.mp rej)
    rw [he,Nat.testBit_and,he,Bool.true_and,unionBit] at tie
    obtain ⟨⟨v,w⟩,_,h⟩ := tie
    obtain ⟨eq,c,_⟩ := upper hp hq hd dp dq hs hl lb small v
    have diff : ∀ a b : Bool, (a ^^ b) = true ↔ (a = true ∧ ¬ b = true) ∨ (¬ a = true ∧ b = true) := by decide
    simp only [witness,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor,
      diff,level_eq,atBit hl,adjCard] at h
    have six : (adj d (edge a n v)).card = 6 := by omega
    obtain ⟨seven,hv⟩ := hoodEq hp hq hd dp dq hs hl v eq six
    exact shortTie c.ge seven (neighbors hp hq hd dp dq hs h.1.2).2.2
      (remBig hp hq hd dp dq hs v w hv h.2)
  exact Or.inl (by omega)

end C1584.StarTable
