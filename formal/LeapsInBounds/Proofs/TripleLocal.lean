import LeapsInBounds.Proofs.TripleFrame

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

attribute [local instance 2500] Finset.decidableDforallFinset
def sixSet : Family := {Q0,Q1,Q2,Q3,Q4,Q5}
def fullSet : Family := {Q0,Q1,Q2,Q3,Q4,Q5,Q6,Q7,Q8,Q9,Q10,Q11}
def K1 : Block := {0,4,5,7,10}
def K2 : Block := {0,3,6,7,10}
def K3 : Block := {0,4,6,7,10}

def oneMore (S T : Block) : Prop := S = T ∨ (S ∩ T).card = 2
def onLine (S T : Block) : Prop := S = T ∨ (S ∩ T).card = 2 ∨ (S ∩ T).card = 3
def fine (S : Block) : Prop := ∀ T ∈ sixSet, oneMore S T

instance (S T : Block) : Decidable (oneMore S T) := by unfold oneMore; infer_instance
instance (S T : Block) : Decidable (onLine S T) := by unfold onLine; infer_instance
instance (S : Block) : Decidable (fine S) := by unfold fine; infer_instance

def select (S : Block) : Prop := (7 ∈ S → 10 ∈ S → S = Q6 ∨ S = K1 ∨ S = K2 ∨ S = K3)
def fill (S : Block) : Prop :=
      (7 ∈ S → 11 ∈ S → S = Q7) ∧
      (8 ∈ S → 10 ∈ S → S = Q8) ∧
      (8 ∈ S → 11 ∈ S → S = Q9)
def lastTwo (S : Block) : Prop := (4 ∈ S → 9 ∈ S → S = Q11) ∧ (6 ∈ S → 9 ∈ S → S = Q10)
instance (S : Block) : Decidable (select S) := by unfold select; infer_instance
instance (S : Block) : Decidable (fill S) := by unfold fill; infer_instance
instance (S : Block) : Decidable (lastTwo S) := by unfold lastTwo; infer_instance

def test (S : Block) : Prop :=
  fine S → select S ∧ (onLine S Q6 → lastTwo S ∧ (oneMore S Q10 → oneMore S Q11 → fill S))

instance (S : Block) : Decidable (test S) := by unfold test; infer_instance
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000 in
theorem finite_check : ∀ A ∈ (other 0).powersetCard 4, test (insert 0 A) := by
  decide +kernel

theorem classify {U : Block} (h : 0 ∈ U) (c : U.card = 5) : test U := by
  have p : U.erase 0 ∈ (other 0).powersetCard 4 := by
    rw [mem_powersetCard,card_erase_of_mem h,c]
    exact ⟨erase_subset_erase _ (subset_univ _),rfl⟩
  simpa [h] using finite_check _ p

variable {B : Family} {x y z a b : Point} {U V W T D E : Block}

variable {f : Label}

def Has (B : Family) (f : Label) (S : Block) : Prop := tagged B f S ∧ 0 ∈ S

theorem Has.real (p : Has B f U) : paint f U ∈ rows B (f 0) := by
  exact mem_rows.mpr ⟨p.1,by simpa using p.2⟩

theorem Has.size (p : Has B f U) (q : root B f) : U.card = 5 := by
  rw [← paint_card f]
  exact q.1.1 _ p.1

theorem Has.witness (q : root B f) (i j : Point) (n : i ≠ 0) (m : j ≠ 0) (l : i ≠ j) :
    ∃ S, Has B f S ∧ i ∈ S ∧ j ∈ S := by
  obtain ⟨A,b,sub⟩ := q.1.2 {f i,f j,f 0} (by
    rw [card_insert_of_notMem (by simp [l,n]),card_pair_eq_two_iff.mpr (f.injective.ne m)])
  refine ⟨paint f.symm A,⟨?_,?_⟩,?_,?_⟩
  · rw [tagged,paint_back]; exact b
  all_goals rw [paint_mem,Equiv.symm_symm]; exact sub (by simp)

theorem regular (q : root B f) (p : Has B f U) (r : Has B f V) : onLine U V := by
  by_cases e : U = V
  · exact Or.inl e
  right
  have v := mem_erase.mpr ⟨(paint_inj f).ne (Ne.symm e),r.real⟩
  obtain ⟨c,g⟩ := apart q.1 q.2 p.real
  have l := point_upper (m:=1) (S := (rows B (f 0)).erase (paint f U))
    (f := share (f 0) (paint f U)) (fun _ hz => meet q.1 q.2 p.real (mem_erase.mp hz).2) v
  rw [c,g] at l
  have ge := meet q.1 q.2 p.real r.real
  rw [← paint_inter f,full_meet (mem_rows.mp p.real).2 (mem_rows.mp r.real).2]
  omega

theorem partner (q : root B f) (p : Has B f U) (r : Has B f V)
    (s : Has B f W) (ne : U ≠ V) (meet3 : (U ∩ V).card = 3) :
    W = V ∨ oneMore W U := by
  by_cases e : W = V
  · exact Or.inl e
  by_cases d : W = U
  · exact Or.inr (Or.inl d)
  right; right
  have v := mem_erase.mpr ⟨(paint_inj f).ne ne.symm,r.real⟩
  have w := mem_erase.mpr ⟨(paint_inj f).ne e,mem_erase.mpr ⟨(paint_inj f).ne d,s.real⟩⟩
  obtain ⟨c,g⟩ := apart q.1 q.2 p.real
  have l := point_upper (m:=1)
    (S := ((rows B (f 0)).erase (paint f U)).erase (paint f V))
    (f := share (f 0) (paint f U))
    (fun _ hz => meet q.1 q.2 p.real (mem_erase.mp (mem_erase.mp hz).2).2) w
  rw [← paint_inter f,full_meet (mem_rows.mp p.real).2 (mem_rows.mp r.real).2] at meet3
  rw [card_erase_of_mem v,c] at l
  rw [← sum_erase_add _ _ v] at g
  have a : share (f 0) (paint f U) (paint f W) + 9 + share (f 0) (paint f U) (paint f V) ≤ 12 :=
    (Nat.add_le_add_right l _).trans g.le
  have ge := meet q.1 q.2 p.real s.real
  rw [inter_comm,← paint_inter f,full_meet (mem_rows.mp p.real).2 (mem_rows.mp s.real).2]
  omega

def good (B : Family) (f : Label) : Prop := ∀ U ∈ sixSet, Has B f U
def whole (B : Family) (f : Label) : Prop := ∀ U ∈ fullSet, Has B f U

theorem couples : ∀ U ∈ sixSet, ∃ V ∈ sixSet, U ≠ V ∧ (U ∩ V).card = 3 := by decide +kernel

theorem extra (q : root B f) (g : good B f) (p : Has B f U) (n : U ∉ sixSet) :
    select U ∧ (onLine U Q6 → lastTwo U ∧ (oneMore U Q10 → oneMore U Q11 → fill U)) := by
  apply classify p.2 (p.size q)
  intro D hd
  obtain ⟨E,he,ne,c⟩ := couples D hd
  exact (partner q (g _ hd) (g _ he) p ne c).resolve_left (fun l => n (l.symm ▸ he))

theorem find_cell (q : root B f) (g : good B f) (a b : Point)
    (fresh : (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) ∧ ∀ D ∈ sixSet, a ∈ D → b ∉ D) :
    ∃ U, Has B f U ∧ a ∈ U ∧ b ∈ U ∧ select U ∧
      (onLine U Q6 → lastTwo U ∧ (oneMore U Q10 → oneMore U Q11 → fill U)) := by
  obtain ⟨S,p,u,v⟩ := Has.witness q a b fresh.1.1 fresh.1.2.1 fresh.1.2.2
  exact ⟨S,p,u,v,extra q g p (fun r => fresh.2 S r u v)⟩

theorem pivot (q : root B f) (g : good B f) :
    Has B f Q6 ∨ Has B f K1 ∨ Has B f K2 ∨ Has B f K3 := by
  obtain ⟨U,p,a,b,v,_⟩ := find_cell q g 7 10 (by decide +kernel)
  rcases v a b with rfl|rfl|rfl|rfl
  · exact .inl p
  · exact .inr (.inl p)
  · exact .inr (.inr (.inl p))
  · exact .inr (.inr (.inr p))

theorem fill_pair (q : root B f) (g : good B f) (k : Has B f Q6) :
    Has B f Q10 ∧ Has B f Q11 := by
  constructor
  · obtain ⟨S,p,a,b,_,v⟩ := find_cell q g 6 9 (by decide +kernel)
    exact ((v (regular q p k)).1.2 a b) ▸ p
  · obtain ⟨S,p,a,b,_,v⟩ := find_cell q g 4 9 (by decide +kernel)
    exact ((v (regular q p k)).1.1 a b) ▸ p

theorem fill_last (q : root B f) (g : good B f) (k : Has B f Q6) (a b : Point)
    (fresh : (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) ∧ (∀ D ∈ sixSet, a ∈ D → b ∉ D) ∧
      (a ∈ Q10 → b ∉ Q10) ∧ (a ∈ Q11 → b ∉ Q11)) :
    ∃ U, Has B f U ∧ a ∈ U ∧ b ∈ U ∧ fill U := by
  obtain ⟨u,v⟩ := fill_pair q g k
  obtain ⟨S,p,i,j,_,r⟩ := find_cell q g a b ⟨fresh.1,fresh.2.1⟩
  have ne : S ≠ Q10 := by rintro rfl; exact fresh.2.2.1 i j
  have nf : S ≠ Q11 := by rintro rfl; exact fresh.2.2.2 i j
  have m := (partner q u v p (by decide +kernel) (by decide +kernel)).resolve_left nf
  have n := (partner q v u p (by decide +kernel) (by decide +kernel)).resolve_left ne
  exact ⟨S,p,i,j,(r (regular q p k)).2 m n⟩

theorem done_link (q : root B f) (g : good B f) (k : Has B f Q6) : whole B f := by
  obtain ⟨u,v⟩ := fill_pair q g k
  obtain ⟨_,p,a,b,w⟩ := fill_last q g k 7 11 (by decide +kernel)
  obtain ⟨_,r,d,e,j⟩ := fill_last q g k 8 10 (by decide +kernel)
  obtain ⟨_,s,l,n,m⟩ := fill_last q g k 8 11 (by decide +kernel)
  have c7 : Has B f Q7 := w.1 a b ▸ p
  have c8 : Has B f Q8 := j.2.1 d e ▸ r
  have c9 : Has B f Q9 := m.2.2 l n ▸ s
  intro A hA
  by_cases ha : A ∈ sixSet
  · exact g A ha
  simp only [fullSet,mem_insert,mem_singleton] at hA
  simp only [sixSet,mem_insert,mem_singleton] at ha
  grind

end LeapsInBounds.Proofs.TripleLinks
