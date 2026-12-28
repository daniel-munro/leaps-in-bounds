import LeapsInBounds.Proofs.Geo.Structural.Boxes
import LeapsInBounds.Proofs.Geo.Structural.Schedule
namespace C1584.Geo.Structural
open Scan
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

theorem upperBit {x d : Item} (a : allows x d) (b : d.2 < 2^256) (i : Nat)
    (m : x.2.testBit i = true) : (upper d).testBit i = true := by
  have v : x.2 ∈ masks d := choicesMem a.2 b
  unfold upper
  generalize masks d = l at *
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp v with e|v
    · exact .inl (e ▸ m)
    · exact .inr (ih v)

theorem absentFail {a b c x y z : Item} (ax : allows x a) (by' : allows y b) (cz : allows z c)
    (ba : a.2 < 2^256) (bb : b.2 < 2^256) (bc : c.2 < 2^256)
    (t : triple x y z) : absent a b c ≠ true := by
  intro fail
  simp only [absent,Bool.and_eq_true,beq_iff_eq,tr,← ax.1,← by'.1,← cz.1] at fail
  apply t fail.1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff]
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.zero_testBit,Bool.false_eq_true]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    have w := congrArg (fun n : Nat => n.testBit i) fail.2
    simp [upperBit ax ba i h₁,upperBit by' bb i h₂,upperBit cz bc i h₃] at w
  · exact False.elim

theorem clashFail {a b c x y z : Item} (ax : allows x a) (by' : allows y b) (cz : allows z c)
    (ba : a.2 < 2^256) (bb : b.2 < 2^256) (bc : c.2 < 2^256)
    (t : x.1.2 = true → parity x y z) : clashes a b c ≠ true := by
  intro fail
  obtain ⟨low,f⟩ := Bool.and_eq_true_iff.mp fail
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp f x.2
    (choicesMem ax.2 ba)) y.2 (choicesMem by'.2 bb)) z.2 (choicesMem cz.2 bc)
  simp only [← ax.1,← by'.1,← cz.1,Prod.mk.eta,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at e
  exact e.2 (t (ax.1.symm ▸ low) e.1.1 e.1.2)

theorem getActual {xs ds : CList} (v : List.Forall₂ allows xs ds) {d : Item} (m : d ∈ ds) :
    ∃ x ∈ xs, allows x d := by
  induction v with
  | nil => contradiction
  | @cons x a xs ds r _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨x,by simp,r⟩
    obtain ⟨y,g,h⟩ := ih m
    exact ⟨y,by simp [g],h⟩

theorem getBox {xs ds : CList} (v : List.Forall₂ allows xs ds) {x : Item} (m : x ∈ xs) :
    ∃ d ∈ ds, allows x d := by
  induction v with
  | nil => contradiction
  | @cons y d xs ds r _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨d,by simp,r⟩
    obtain ⟨z,g,h⟩ := ih m
    exact ⟨z,by simp [g],h⟩

theorem getThree {xs ds : CList} (v : List.Forall₂ allows xs ds) {i j k : Nat}
    {ok : Item → Item → Item → Bool} (p : onThree ds i j k ok = true) :
    ∃ a ∈ ds, ∃ b ∈ ds, ∃ c ∈ ds, ∃ x ∈ xs, ∃ y ∈ xs, ∃ z ∈ xs,
      allows x a ∧ allows y b ∧ allows z c ∧ ok a b c = true := by
  simp only [onThree,Option.any_eq_true] at p
  obtain ⟨a,ha,b,hb,c,hc,h⟩ := p
  have ma := List.mem_of_getElem? ha
  have mb := List.mem_of_getElem? hb
  have mc := List.mem_of_getElem? hc
  obtain ⟨x,hx,s⟩ := getActual v ma
  obtain ⟨y,hy,t⟩ := getActual v mb
  obtain ⟨z,hz,u⟩ := getActual v mc
  exact ⟨a,ma,b,mb,c,mc,x,hx,y,hy,z,hz,s,t,u,h⟩

/-- At most one exceptional occurrence. The row map is simultaneous for all
    the other columns. The bound is on positions, not on distinct values. -/
def Sparse (xs : CList) :=
  ∃ f, valid f = true ∧ xs.Pairwise (fun x y => (∃ p, covers f x p) ∨ (∃ p, covers f y p))

theorem sparse {xs ds : CList} {f : List Nat} (vf : valid f = true)
    (v : List.Forall₂ allows xs ds)
    (h : (ds.filter fun d => !ordinaryBox f d).length ≤ 1) : Sparse xs := by
  refine ⟨f,vf,?_⟩
  induction v with
  | nil => exact .nil
  | @cons x d xs ds m v ih =>
    rw [List.pairwise_cons]
    rw [List.filter_cons] at h
    constructor
    · intro y hy
      by_cases a : ordinaryBox f d = true
      · exact .inl (realPlane vf m a)
      obtain ⟨b,hb,bm⟩ := getBox v hy
      exact .inr (realPlane vf bm (by
        by_contra ne
        have w := List.length_filter_pos_iff.mpr (show ∃ b ∈ ds, (!ordinaryBox f b) = true from
          ⟨b,hb,by simpa using ne⟩)
        rw [ite_eq_left (by simpa using a),List.length_cons] at h
        omega))
    · apply ih
      split at h
      · rw [List.length_cons] at h; omega
      · exact h

theorem boxSound {zs : List Nat} {ts : Table} (chartOK : chart zs ts = true)
    (charge : weightOK zs = true) {xs : CList} (h : Live xs)
    {ds : CList} (v : List.Forall₂ allows xs ds) (b : Bounded ds)
    {p : Plan} (ok : check zs ts p ds = true) : Goal zs ts xs ∧ Sparse xs := by
  induction p generalizing ds with
  | empty i =>
    rw [check,Option.any_eq_true] at ok
    obtain ⟨d,hp,e⟩ := ok
    obtain ⟨x,_,_,m⟩ := getActual v (List.mem_of_getElem? hp)
    simp [eq_of_beq e] at m
  | cut i m y n iy in' =>
    rw [check,Bool.and_eq_true] at ok
    rcases splitBox v h.good i m with yes|no
    · exact iy yes (boundToggle b i m) ok.1
    · exact in' no (boundToggle b i _) ok.2
  | row r => exact False.elim (rowOk v h r (by simpa only [check] using ok))
  | sum =>
    rw [check,decide_eq_true_eq] at ok
    exact False.elim ((not_le.mpr ok) ((budgetOk v b).trans h.sum.le))
  | miss i j k =>
    rw [check] at ok
    obtain ⟨a,ma,d,md,c,mc,x,hx,y,hy,z,hz,u,w,q,t⟩ := getThree v ok
    exact False.elim (absentFail u w q (b a ma) (b d md) (b c mc) (h.cover x hx y hy z hz) t)
  | par i j k =>
    rw [check] at ok
    obtain ⟨a,ma,d,md,c,mc,x,hx,y,hy,z,hz,u,w,q,t⟩ := getThree v ok
    exact False.elim (clashFail u w q (b a ma) (b d md) (b c mc)
      (fun low => h.odd x hx low y hy z hz) t)
  | plain f =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
    have full (x : Item) (hx : x ∈ xs) : ∃ p, covers f x p := by
      obtain ⟨d,hd,m⟩ := getBox v hx
      exact realPlane ok.1 m (ok.2 d hd)
    refine ⟨ordinary chartOK charge h.rows ok.1 full,sparse ok.1 v ?_⟩
    have : ds.filter (fun d => !ordinaryBox f d) = [] :=
      List.filter_eq_nil_iff.mpr (fun d hd => by simp [ok.2 d hd])
    simp [this]
  | draw f bs =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨aligned_sound ok.2 (pointwiseSound v ok.1.2),sparse ok.1.1.1 v ok.1.1.2⟩

theorem lookup {zs : List Nat} {ts : Table} {ps : List Plan} {us : List (CList × List Nat)}
    (ok : checkList zs ts ps us = true) {l : CList} {h : List Nat} (m : (l,h) ∈ us) :
    ∃ p, check zs ts p (seed l h) = true := by
  induction us generalizing ps with
  | nil => contradiction
  | cons u us ih =>
    cases ps with
    | nil => simp [checkList] at ok
    | cons p ps =>
      rw [checkList,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨p,ok.1⟩
      · exact ih ok.2 m
end C1584.Geo.Structural
