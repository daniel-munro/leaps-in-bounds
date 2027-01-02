module
public import LeapsInBounds.Proofs.BandFourSix.Orbit
public import LeapsInBounds.Proofs.BandThreeSeven.Split
import all LeapsInBounds.Proofs.MapFoldingEnumeration

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
open LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 170000

def leftHalf := insertions (schedule (rules 6 4) 3 9) [0,2,1]
def canonical (p : List ℕ) :=
  let u := turn p
  let q := if pos u 1 < pos u 2 then mirror u else u
  min (encode p) (encode q)

private theorem parts {p} (h : p ∈ leftHalf) : p ∈ start := by
  have e : schedule (rules 6 4) 1 11 = [[],[]] ++ schedule (rules 6 4) 3 9 := by decide +kernel
  unfold start
  rw [e,insertions_append,List.mem_flatMap]
  exact ⟨[0,2,1],by decide +kernel,h⟩

private theorem matchCount {p : List ℕ} (h : p.length = 12) (b : ∀ x ∈ p, x < p.length) :
    value (encode p) = countInsertions tail p := by
  have hl : tail.length = 12 := by simp [tail,schedule]
  have t := countGaps_cardinality tail p (by omega) b
  rw [length_insertions,h] at t
  rw [value,core_eq,sparse_eq,quick_eq,maskedCount_eq]
  exact t

private theorem basic {p} (h : p ∈ start) :
    p.length = 12 ∧ ∀ x ∈ p, x < p.length := by
  obtain ⟨a,b⟩ := scheduled_insertions_bounds (rs:=rules 6 4) (k:=11) (fun _ => rules_pos) h
  exact ⟨a,by rw [a];exact b⟩

theorem canonical_count {p} (h : p ∈ start) :
    countInsertions tail p = value (canonical p) := by
  obtain ⟨lp,bp⟩ := basic h
  obtain ⟨lu,bu⟩ := basic (shortTurn_mem h)
  have lm : (mirror (turn p)).length = 12 := by simp [mirror,lu]
  have bm : ∀ x ∈ mirror (turn p), x < (mirror (turn p)).length := by
    rw [lm]
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    unfold revAt
    split <;> omega
  unfold canonical
  dsimp only
  split
  · rcases le_total (encode p) (encode (mirror (turn p))) with t|t
    · rw [min_eq_left t,matchCount lp bp]
    · rw [min_eq_right t,matchCount lm bm,count_mirror _ _ bu,turn_count h]
  · rcases le_total (encode p) (encode (turn p)) with t|t
    · rw [min_eq_left t,matchCount lp bp]
    · rw [min_eq_right t,matchCount lu bu,turn_count h]

private theorem splitCount (u v : List (List Rule)) (p : List ℕ) :
    countInsertions (u++v) p = ((insertions u p).map (countInsertions v)).sum := by
  rw [←length_insertions,insertions_append,List.length_flatMap]
  simp only [length_insertions]

private theorem boundary (n : ℕ) (tests a b : List (List Rule)) (ps : List (List ℕ))
    (hp : ps = insertions a [0,2,1]) (hcount : n = (6*4)*countInsertions tests [0]) (he : tests = [] :: [] :: (a++b))
    (hval : ∀ p ∈ ps, countInsertions b p = value (canonical p)) :
    n = 48*((ps.map canonical).map value).sum := by
  have same : ps.map (countInsertions b) =
      ps.map (value ∘ canonical) := List.map_congr_left hval
  rw [hcount,he,first_two,splitCount,←hp,List.map_map,← same,← Nat.mul_assoc]

theorem to_frontier : count 4 6 = 48*((leftHalf.map canonical).map value).sum :=
  boundary (count 4 6) (schedule (rules 6 4) 1 (6*4-1)) (schedule (rules 6 4) 3 9) tail leftHalf rfl
    ((MapFoldingTranspose.count_transpose 4 6).trans (count_by_insertion 6 4 (by decide)))
    (by decide +kernel) (fun _ h => canonical_count (parts h))

def expand (x : ℕ) := List.replicate (x%2+1) (x/2)
private theorem distrib (r : ℕ) (f : ℕ → ℕ) (l : List ℕ) :
    (l.map fun x => r * f x).sum = r * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons u t ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem tasks_correct (j : ℕ) : block (tasks j) = weight j := by
  have aux (x : ℕ) : work (2*x+j%2) = (j%2+1)*countGaps (packed.drop 1) 13 x 302231454903657293676544 := by
    rw [work,core_eq,sparse_eq,quick_eq,maskedCount_eq,
       show (2*x+j%2)%2 = j%2 by omega,show (2*x+j%2)/2=x by omega]
  rw [block,tasks,List.map_map]
  simp only [Function.comp_def,aux]
  rw [distrib,weight,value,core_eq,sparse_eq,quick_eq,maskedCount_eq]
  have h := countGaps_split (packed.take 1) (packed.drop 1) 12 (j/2) 4722366482869645213696
  rw [List.take_append_drop,show (packed.take 1).length=1 by decide +kernel] at h
  rw [show 12+1=(13:ℕ) by decide,show 4722366482869645213696*64^1 = (302231454903657293676544:ℕ) by decide] at h
  exact congrArg ((j%2+1)*·) h.symm

private theorem conclude (ans : ℕ) (startList : List ℕ) (form : ans = 48*(startList.map value).sum)
    (keys : List ℕ) (rows : List (List ℕ × ℕ))
    (cover : startList.Perm (keys.flatMap expand))
    (cat : keys.flatMap tasks = rows.flatMap Prod.fst)
    (checks : BlockCounts block rows)
    (total : (rows.map Prod.snd).sum = 1975186) : ans = 94808928 := by
  have replace (xs : List ℕ) :
      ((xs.flatMap expand).map value).sum = block (xs.flatMap tasks) := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append]
      rw [ih]
      have h : ((expand a).map value).sum = weight a := by
        simp only [expand,List.map_replicate,List.sum_replicate_nat,weight]
      rw [h,←tasks_correct]
      simp only [block,List.map_append,List.sum_append]
  have u := (cover.map value).sum_eq.trans (replace keys)
  rw [cat,block,sum_blocks work rows checks,total] at u
  rw [form,u]

theorem combine (keys : List ℕ) (rows : List (List ℕ × ℕ))
    (cover : (leftHalf.map canonical).Perm (keys.flatMap expand))
    (cat : keys.flatMap tasks = rows.flatMap Prod.fst)
    (checks : BlockCounts block rows)
    (total : (rows.map Prod.snd).sum = 1975186) : count 4 6 = 94808928 :=
  conclude (count 4 6) (leftHalf.map canonical) to_frontier keys rows cover cat checks total

end LeapsInBounds.Proofs.BandFourSix
