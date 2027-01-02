module
public import LeapsInBounds.Proofs.BandThreeSeven.Symmetry
public import LeapsInBounds.Proofs.BandTwoEndSetup
public import LeapsInBounds.Proofs.BandFourSix.Work
import all LeapsInBounds.Proofs.MapFoldingEnumeration

/-!
Column reflection on a partly filled 6 by 4 map. Reflect all four columns
of each row, then cut the cyclic stack so that the new first cell is at
height zero. The relative order of the first twelve cells is enough to
know which subtree receives the resulting complete folding.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
open LeapsInBounds.Proofs.BandThreeSeven LeapsInBounds.Proofs.BoundaryBand.TwoEnds
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

abbrev pos (p : List ℕ) (i : ℕ) := p.getD i 0
def reverseCol (i : ℕ) := i / 4 * 4 + (3 - i%4)
def turn (p : List ℕ) :=
  (List.range p.length).map fun i => cut p.length (pos p 3) (pos p (reverseCol i))

theorem turn_length (p) : (turn p).length = p.length := by simp [turn]

private theorem idx {i d : ℕ} (hi : i < d) (hd : d % 4 = 0) :
    reverseCol i < d := by unfold reverseCol;omega

private theorem twice (i : ℕ) : reverseCol (reverseCol i) = i := by
  unfold reverseCol;omega

theorem turn_at (p : List ℕ) {i : ℕ} (hi : i < p.length) :
    pos (turn p) i = cut p.length (pos p 3) (pos p (reverseCol i)) := by
  simp [pos,turn,List.getD_eq_getElem?_getD,hi]

def start := insertions (schedule (rules 6 4) 1 11) [0]
def finish := insertions (schedule (rules 6 4) 1 23) [0]

private theorem starts {p} (hp : p ∈ start) :
    p.length = 12 ∧ RankGood (rules 6 4) p := by
  unfold start at hp
  rw [← layers_insertions,mem_layers (fun _ => rules_pos)] at hp
  exact hp

private theorem ends {p} :
    p ∈ finish ↔ p.length = 24 ∧ RankGood (rules 6 4) p := by
  unfold finish
  rw [← layers_insertions,mem_layers (fun _ => rules_pos)]

private theorem whole : finish = start.flatMap (insertions tail) := by
  unfold finish start tail
  rw [← insertions_append,←schedule_append]

private theorem readBound {p : List ℕ} (h : ∀ z ∈ p, z < p.length) {i}
    (hi : i < p.length) : pos p i < p.length := by
  rw [pos,List.getD_eq_getElem _ _ hi]
  exact h _ (List.getElem_mem hi)

private theorem first {p : List ℕ} (h : p.head? = some 0) : pos p 0 = 0 := by
  cases p <;> simp_all [pos]

private theorem turn_twice {p} (h : p ∈ start ∨ p ∈ finish) : turn (turn p) = p := by
  have hshape : (p.length = 12 ∨ p.length = 24) ∧ RankGood (rules 6 4) p := by
    rcases h with h|h
    · exact ⟨.inl (starts h).1,(starts h).2⟩
    · exact ⟨.inr (ends.mp h).1,(ends.mp h).2⟩
  obtain ⟨hlen,hg,h0⟩ := hshape
  have h3 : 3 < p.length := by omega
  have hb := readBound hg.2.1 h3
  apply List.ext_getElem
  · rw [turn_length,turn_length]
  intro i hi hi'
  rw [← List.getD_eq_getElem _ 0 hi,← List.getD_eq_getElem _ 0 hi']
  change pos _ i = pos _ i
  have hri := idx hi' (by omega)
  rw [turn_at (turn p) (by rw [turn_length];exact hi'),turn_length,turn_at p h3,turn_at p hri,
    twice,show reverseCol 3=0 by rfl,first h0]
  have hx := readBound hg.2.1 hi'
  unfold cut
  split_ifs <;> omega

private theorem shortEnds {p} :
    p ∈ start ↔ p.length = 12 ∧ RankGood (rules 3 4) p := by
  have hs : schedule (rules 6 4) 1 11 = schedule (rules 3 4) 1 11 := by decide +kernel
  unfold start
  rw [hs,← layers_insertions,mem_layers (fun _ => rules_pos)]

private theorem recover {m : ℕ} {p : List ℕ}
    (hp : p.length = m*4 ∧ RankGood (rules m 4) p) :
    ∃ l : Cell m 4 ≃ Fin (m*4), IsFolding l ∧ levels l = p := by
  obtain ⟨hn,hg,_⟩ := hp
  have hj : Good (m*4) (rules m 4) p := by rwa [← hn]
  let l := equivOfLevels (m:=m) (n:=4) hn hj
  have he : levels l = p := equivOfLevels_spec hn hj
  refine ⟨l, (folding_iff _).mpr ?_,he⟩
  intro r hr
  rw [he]
  exact hg.2.2 r hr (by rw [hn];exact rules_lt hr)

private theorem reflected {m : ℕ} (hm : 0 < m)
    (col_at : ∀ i : Fin (m*4),
      cellId (flipCell m 4 (finProdFinEquiv.symm i)) = reverseCol i.val)
    (l : Cell m 4 ≃ Fin (m*4)) :
    turn (levels l) = normalizedLevels ((flipCell m 4).trans l) := by
  let y := (flipCell m 4).trans l
  have hread (i : ℕ) (hi : i < (m*4)) :
      pos (levels y) i = pos (levels l) (reverseCol i) := by
    let a : Fin (m*4) := ⟨i,hi⟩
    let b : Cell m 4 := finProdFinEquiv.symm a
    have hι : cellId b = i := by
      unfold cellId b
      rw [Equiv.apply_symm_apply]
    have e := levels_get y b
    rw [hι] at e
    rw [pos,e,pos,← col_at a,levels_get]
    rfl
  have hn : (levels l).length = (m*4) := by simp [levels]
  have hn' : (levels y).length = (m*4) := by simp [levels]
  have hhead : (levels y).headD 0 = pos (levels l) 3 := by
    rw [← show pos (levels y) 0 = pos (levels l) 3 from hread 0 (by omega)]
    cases levels y <;> rfl
  change turn (levels l) = (levels y).map (cut (m*4) ((levels y).headD 0))
  apply List.ext_getElem
  · rw [turn_length,List.length_map,hn,hn']
  intro i hi hj
  have hi' : i < (levels l).length := by rwa [← turn_length]
  have hi'' : i < (levels y).length := by omega
  rw [← List.getD_eq_getElem _ 0 hi,← List.getD_eq_getElem _ 0 hj]
  rw [getD_map_cut _ _ _ hi'']
  change pos _ i = cut _ _ (pos _ i)
  rw [turn_at _ hi',hhead,hread i (by omega),hn]

theorem reflected_mem {p} (hp : p ∈ finish) : turn p ∈ finish := by
  obtain ⟨l,h,rfl⟩ := recover (m:=6) (ends.mp hp)
  rw [ends,reflected (by decide) (by decide +kernel)]
  exact normalizedLevels_correct (by decide) (flip_folding h)

theorem shortTurn_mem {p} (hp : p ∈ start) : turn p ∈ start := by
  obtain ⟨l,h,rfl⟩ := recover (m:=3) (shortEnds.mp hp)
  rw [shortEnds,reflected (by decide) (by decide +kernel)]
  exact normalizedLevels_correct (by decide) (flip_folding h)

/-- The relative order at the frontier survives every later insertion. -/
private theorem extendsOrder {p q : List ℕ} {ts : List (List Rule)}
    (hq : q ∈ insertions ts p) (i j : ℕ) (hi : i < p.length) (hj : j < p.length) :
    pos p i < pos p j ↔ pos q i < pos q j := by
  induction ts generalizing p with
  | nil => simp only [insertions,List.mem_singleton] at hq;rw [hq]
  | cons t ts ih =>
    rw [insertions,List.mem_flatMap] at hq
    obtain ⟨u,hu,hr⟩ := hq
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hu).1
    have hget (k : ℕ) (hk : k < p.length) :
        pos (addRank p r) k = raiseRank r (pos p k) := by
      simp [pos,addRank,List.getD_eq_getElem?_getD,List.getElem?_append_left,hk]
    rw [← ih hr (by simp [addRank];omega) (by simp [addRank];omega)]
    rw [hget _ hi,hget _ hj,(raiseRank_strict r).lt_iff_lt]

private theorem afterCut {w a b z : ℕ} (ha : a<w) (hb : b<w) (hz : z<w) :
    cut w z a < cut w z b ↔
      ((a < z ↔ b < z) ∧ a < b) ∨ (¬a < z ∧ b < z) := by
  unfold cut;split_ifs <;> omega

private theorem turnOrder {p q : List ℕ} (hp : p ∈ start) (hq : q ∈ insertions tail p)
    (i j : ℕ) (hi : i<12) (hj : j<12) :
    pos (turn p) i < pos (turn p) j ↔ pos (turn q) i < pos (turn q) j := by
  obtain ⟨lp,gp,_⟩ := starts hp
  have hf : q ∈ finish := whole.symm ▸ List.mem_flatMap.mpr ⟨p,hp,hq⟩
  obtain ⟨lq,gq,_⟩ := ends.mp hf
  have ri : reverseCol i < 12 := idx hi (by decide)
  have rj : reverseCol j < 12 := idx hj (by decide)
  rw [turn_at p (i:=i) (by omega),turn_at p (i:=j) (by omega),
      turn_at q (i:=i) (by omega),turn_at q (i:=j) (by omega)]
  rw [afterCut (readBound gp.2.1 (i:=reverseCol i) (by omega))
        (readBound gp.2.1 (i:=reverseCol j) (by omega)) (readBound gp.2.1 (i:=3) (by omega)),
      afterCut (readBound gq.2.1 (i:=reverseCol i) (by omega))
        (readBound gq.2.1 (i:=reverseCol j) (by omega)) (readBound gq.2.1 (i:=3) (by omega))]
  rw [extendsOrder hq (reverseCol i) 3 (by omega) (by omega),
      extendsOrder hq (reverseCol j) 3 (by omega) (by omega),
      extendsOrder hq (reverseCol i) (reverseCol j) (by omega) (by omega)]

private theorem uniqueRanks {p q} (hp : p ∈ start) (hq : q ∈ start)
    (h : ∀ i j, i<12 → j<12 → (pos p i < pos p j ↔ pos q i < pos q j)) : p=q := by
  obtain ⟨lp,gp,_⟩ := starts hp
  obtain ⟨lq,gq,_⟩ := starts hq
  let a : Fin 12 → Fin 12 := fun i =>
    ⟨pos p i.val, by have e := readBound gp.2.1 (i:=i.val) (by omega);omega⟩
  let b : Fin 12 → Fin 12 := fun i =>
    ⟨pos q i.val, by have e := readBound gq.2.1 (i:=i.val) (by omega);omega⟩
  have ia : Function.Injective a := by
    intro i j e
    have he : pos p i.val = pos p j.val := congrArg Fin.val e
    have ii : i.val < p.length := by omega
    have ij : j.val < p.length := by omega
    rw [pos,pos,List.getD_eq_getElem _ _ ii,List.getD_eq_getElem _ _ ij] at he
    have eq : (⟨i.val,ii⟩ : Fin p.length) = ⟨j.val,ij⟩ :=
      (List.nodup_iff_injective_get.mp gp.1) he
    exact Fin.ext (congrArg (Fin.val : Fin p.length → ℕ) eq)
  let e := Equiv.ofBijective a (Finite.injective_iff_bijective.mp ia)
  have asc : StrictMono (fun i => b (e.symm i)) := by
    intro i j lt
    apply (h _ _ (e.symm i).isLt (e.symm j).isLt).mp
    change e (e.symm i) < e (e.symm j)
    simpa
  apply List.ext_getElem
  · omega
  intro i hi hi'
  let t : Fin 12 := ⟨i,by omega⟩
  have he := congrFun asc.eq_id (e t)
  simp only [Equiv.symm_apply_apply,id_eq] at he
  have ee : pos p i = pos q i := congrArg Fin.val he.symm
  rwa [pos,pos,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hi'] at ee

private theorem turn_complete {p q} (hp : p ∈ start) (hq : q ∈ insertions tail p) :
    turn q ∈ insertions tail (turn p) := by
  have hf : q ∈ finish := by rw [whole];exact List.mem_flatMap.mpr ⟨p,hp,hq⟩
  have ht := reflected_mem hf
  rw [whole,List.mem_flatMap] at ht
  obtain ⟨a,ha,hb⟩ := ht
  have eq : turn p = a := by
    apply uniqueRanks (shortTurn_mem hp) ha
    intro i j hi hj
    have la := (starts ha).1
    exact (turnOrder hp hq i j hi hj).trans (extendsOrder hb i j (by omega) (by omega)).symm
  rwa [eq]

private theorem no_repeats {p} (hp : p ∈ start) : (insertions tail p).Nodup := by
  have h : finish.Nodup := scheduled_insertions_nodup _ _
  rw [whole,List.nodup_flatMap] at h
  exact h.1 p hp

private theorem send {p} (hp : p ∈ start) :
    countInsertions tail p ≤ countInsertions tail (turn p) := by
  rw [← length_insertions,←length_insertions]
  have hn : ((insertions tail p).map turn).Nodup := by
    refine (no_repeats hp).map_on ?_
    intro x hx y hy e
    have fx : x ∈ finish := by rw [whole];exact List.mem_flatMap.mpr ⟨p,hp,hx⟩
    have fy : y ∈ finish := by rw [whole];exact List.mem_flatMap.mpr ⟨p,hp,hy⟩
    rw [← turn_twice (.inr fx),← turn_twice (.inr fy),e]
  have hs : (insertions tail p).map turn ⊆ insertions tail (turn p) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact turn_complete hp hy
  simpa using List.Nodup.length_le_of_subset hn hs

theorem turn_count {p} (hp : p ∈ start) :
    countInsertions tail p = countInsertions tail (turn p) := by
  apply Nat.le_antisymm (send hp)
  have h := send (shortTurn_mem hp)
  rwa [turn_twice (.inl hp)] at h

end LeapsInBounds.Proofs.BandFourSix
