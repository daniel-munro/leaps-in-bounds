module
public import LeapsInBounds.Proofs.FourTen.Moves
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Split the enumeration after the fourth active row. A job either
exhibits a smaller equivalent prefix, or tests all admissible extensions.
The very few active arrays where the passive rows can fill every hole
are passed to the separate compatibility proof. -/

def smaller (A : List ℕ) (k : ℕ) (U : List ℕ) : Bool :=
  validMap k && decide (A.Perm U) && decide (rank (U.map (acts k)) < rank A)

theorem smaller_sound {A U : List ℕ} {k : ℕ} (h : smaller A k U = true) : ¬Best A := by
  simp only [smaller,Bool.and_eq_true,decide_eq_true_eq] at h
  exact fun hm => Nat.not_lt.mpr (hm U h.1.2 _ (valid_iso h.1.1)) h.2

def screened (saved : List (List ℕ)) (k z : ℕ) (A : List ℕ) : Bool :=
  !packed k z || saved.contains A || solve (fun _ => false) k z []

theorem screened_ok {saved : List (List ℕ)} {A : List ℕ} {k z : ℕ}
    (pass : screened saved k z A = true)
    (len : 9-A.length = k) (hz : uncovered A = z) (hc : Candidate A) :
    A ∈ saved := by
  obtain ⟨P,hP,hb,hf,_⟩ := hc
  rw [← hz] at pass
  have e := hP.trans len
  rw [screened,packed_ok (uncovered_low A) hf e] at pass
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at pass
  rcases pass with hs | h
  · exact hs
  · obtain ⟨_,_,no⟩ := solve_ok (uncovered_low A) hb hf e h
    contradiction

def explore (p : List ℕ) (saved : List (List ℕ)) :=
  let z := uncovered p
  screened saved 5 z p &&
  forallBits (fun u =>
    let z' := exc z (fast2 u)
    let q := p ++ [u]
    screened saved 4 z' q &&
    forallBits (fun v => screened saved 3 (exc z' (fast2 v)) (q ++ [v]))
      256 (options q)) 256 (options p)

structure Job where
  first : List ℕ
  symm : ℕ
  order : List ℕ
  saved : List (List ℕ)

def runJob (w : Job) :=
  if w.symm == 0 then explore w.first w.saved else smaller w.first w.symm w.order

theorem uncovered_step (P : List ℕ) (x : ℕ) :
    uncovered (P ++ [x]) = exc (uncovered P) (fast2 x) := by
  simp [uncovered,List.foldl_append]

theorem job_sound {w : Job} (h : runJob w = true) {t : List ℕ} (len : w.first.length = 4)
    (ht : t.length ≤ 2) (hb : Best (w.first ++ t)) (hs : Short (w.first ++ t))
    (hc : Candidate (w.first ++ t)) :
    w.first ++ t ∈ w.saved := by
  rw [runJob] at h
  split at h
  · rw [explore,Bool.and_eq_true] at h
    cases t with
    | nil =>
      rw [List.append_nil] at hc ⊢
      exact screened_ok h.1 (by omega) rfl hc
    | cons u t =>
      have hb' : Best ((w.first ++ [u]) ++ t) := by simpa using hb
      have hs' : Short ((w.first ++ [u]) ++ t) := by simpa using hs
      have check := forallBits_ok h.2 (options_ok hb'.front hs'.left)
      rw [Bool.and_eq_true] at check
      cases t with
      | nil =>
        exact screened_ok check.1 (by simp [len]) (uncovered_step _ _) hc
      | cons v t =>
        have e : t = [] := by simp at ht;exact ht
        subst t
        have hh := forallBits_ok check.2 (options_ok hb' hs')
        have hc' : Candidate ((w.first ++ [u]) ++ [v]) := by simpa using hc
        simpa using screened_ok hh (by simp [len]) (by rw [uncovered_step,uncovered_step]) hc'
  · exact False.elim (smaller_sound h hb.front)

def extractBits : ℕ → ℕ → List ℕ
  | 0, _ => List.range 256
  | k+1, z => if z == 0 then [] else high z :: extractBits k (rest z)

theorem extract_ok {z v : ℕ} (hv : v < 256) (b : z.testBit v = true) (k : ℕ) :
    v ∈ extractBits k z := by
  induction k generalizing z with
  | zero => exact List.mem_range.mpr hv
  | succ k ih =>
    have hn : z ≠ 0 := fun e => by simp [e] at b
    simp only [extractBits,beq_iff_eq,hn,↓reduceIte,List.mem_cons]
    by_cases e : v = high z
    · exact Or.inl e
    · exact Or.inr (ih ((bit_rest z v).mpr ⟨e,b⟩))

def grow : ℕ → List ℕ → List (List ℕ)
  | 0, p => [p]
  | k+1, p => (extractBits 256 (options p)).flatMap (fun v => grow k (p ++ [v]))

theorem grow_ok (p t : List ℕ) (b : Best (p ++ t)) (s : Short (p ++ t)) :
    p ++ t ∈ grow t.length p := by
  induction t generalizing p with
  | nil => simp [grow]
  | cons v t ih =>
    have hb : Best ((p ++ [v]) ++ t) := by simpa using b
    have hs : Short ((p ++ [v]) ++ t) := by simpa using s
    rw [List.length_cons,grow,List.mem_flatMap]
    refine ⟨v,extract_ok (s.right _ List.mem_cons_self) (options_ok hb.front hs.left) _,?_⟩
    simpa using ih _ hb hs

inductive AllJobs : List (List Job) → Prop where
  | nil : AllJobs []
  | cons {s t} (h : s.all runJob = true) (rest : AllJobs t) : AllJobs (s::t)

theorem AllJobs.ok {L : List (List Job)} {w : Job} (h : AllJobs L) (hw : w ∈ L.flatten) :
    runJob w = true := by
  induction h with
  | nil => simp at hw
  | cons hs _ ih =>
    rw [List.flatten_cons,List.mem_append] at hw
    exact hw.elim (List.all_eq_true.mp hs _) ih

def Refute (A : List ℕ) : Prop := Best A → ¬Candidate A

theorem joint {L : List (List Job)} (allJobs : AllJobs L)
    (cover : L.flatten.map Job.first = grow 4 [])
    (last : ∀ U ∈ L.flatten.flatMap Job.saved, Refute U) {A : List ℕ}
    (lower : 4 ≤ A.length) (upper : A.length ≤ 6) (s : Short A) : Refute A := by
  intro b hc
  have len : (A.take 4).length = 4 := by simp [List.length_take,lower]
  have e : Best (A.take 4 ++ A.drop 4) := by simpa using b
  have se : Short (A.take 4 ++ A.drop 4) := by simpa using s
  have ha : A.take 4 ∈ grow 4 [] := by
    have gg := grow_ok [] (A.take 4) (by simpa using e.front) (by simpa using se.left)
    simpa [len] using gg
  rw [← cover,List.mem_map] at ha
  obtain ⟨w,hw,he⟩ := ha
  rw [← he] at e se len
  have hca : Candidate (w.first ++ A.drop 4) := by simpa [he] using hc
  have a := job_sound (allJobs.ok hw) len (by simp [List.length_drop];omega) e se hca
  rw [he,List.take_append_drop] at a
  exact last _ (List.mem_flatMap.mpr ⟨w,hw,a⟩) b hc

end LeapsInBounds.Proofs.FourTen
