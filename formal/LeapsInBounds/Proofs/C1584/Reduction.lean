module
public import LeapsInBounds.Proofs.C1584.Search

/-! From a pair covering to one of the 131 normalized completions. -/
@[expose] public section
namespace C1584.Packed
open Finset LeapsInBounds.Proofs.CoveringDesignSeven
abbrev Seven := LeapsInBounds.Proofs.CoveringDesignSeven.Link (α := Label)
variable {P : Block} {f : Label → Col}
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem recolor (h : Seven P f 6) (e : I ≃ I) :
    Seven P (fun x => (f x).map e.toEmbedding) 6 := by
  refine ⟨h.range,h.count,?_,?_,?_⟩
  · intro x hx
    rw [card_map]
    exact h.low x hx
  · intro x hx y hy
    obtain ⟨i,hi⟩ := h.meet x hx y hy
    rw [← map_inter]
    exact ⟨e i,mem_map.mpr ⟨i,hi,rfl⟩⟩
  · intro i
    rw [← h.load (e.symm i)]
    congr 1
    ext x
    simp

theorem rotateTwin {a : Col} (h : twin P f a) (e : I ≃ I) :
    twin P (fun x => (f x).map e.toEmbedding) (a.map e.toEmbedding) := by
  refine ⟨by rw [card_map,h.1],?_⟩
  unfold group
  simp only [(map_injective e.toEmbedding).eq_iff]
  exact h.2

theorem fixed (h : Seven P f 6) :
    ∃ (e : I ≃ I) (s : Bool), let g := fun i => (f i).map e.toEmbedding
    twin P g first ∧ twin P g second ∧ twin P g (last s) := by
  obtain ⟨a,b,c,ta,tb,tc,ab,ac,bc⟩ := partners h
  obtain ⟨m,s,bij,fa,fb,fc⟩ := normalize a b c ta.1 tb.1 tc.1
    (meetOne h ta tb ab) (meetOne h ta tc ac) (meetOne h tb tc bc)
  let e := Equiv.ofBijective m bij
  have eq (u v : Col) (uv : u.image m = v) : v.map e.symm.toEmbedding = u := by
    have me : u.map e.toEmbedding = v := by rw [map_eq_image]; exact uv
    rw [← me,map_map]
    have emb : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl _ := by
      ext i; simp
    rw [emb,map_refl]
  refine ⟨e.symm,s,?_⟩
  exact ⟨eq _ _ fa ▸ rotateTwin ta e.symm,eq _ _ fb ▸ rotateTwin tb e.symm,
    eq _ _ fc ▸ rotateTwin tc e.symm⟩

theorem incompatible {a b : Col} (ne : a ≠ b) :
    Disjoint (group P f a) (group P f b) :=
  disjoint_left.mpr fun _ x y => ne ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)

theorem restrictTwin (h : Seven P f 6) {a : Col} (t : twin P f a)
    {i : Label} (hi : i ∈ P) (out : i ∉ group P f a) :
    (f i ∩ a).Nonempty ∧ ¬ a ⊆ f i := by
  have n := t.2
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (group P f a).card by omega)
  obtain ⟨mem,eq⟩ := mem_filter.mp hj
  refine ⟨eq ▸ h.meet i hi j mem,?_⟩
  intro sub
  have lightj : j ∈ light P f := mem_filter.mpr ⟨mem,eq.symm ▸ t.1⟩
  have lim := cap h lightj
  rw [eq] at lim
  have cover : insert i (group P f a) ⊆ P.filter (fun x => a ⊆ f x) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|m
    · exact mem_filter.mpr ⟨hi,sub⟩
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.symm.subset⟩
  have cut := (card_le_card cover).trans lim
  rw [card_insert_of_notMem out,n] at cut
  contradiction

theorem valU {A B : Block} (d : Disjoint A B) : (A ∪ B).val = A.val + B.val := by
  rw [← disjUnion_eq_union A B d]
  rfl

theorem groupMap {a : Col} (t : twin P f a) :
    (group P f a).val.map f = ↑([a,a] : List Col) := by
  rw [Multiset.map_congr (g := fun _ => a) rfl
      (fun _ hi => (mem_filter.mp (show _ ∈ group P f a from hi)).2),
      Multiset.map_const',show (group P f a).val.card = 2 from t.2]
  rfl

theorem groupPrice (s : Bool) {a : Col} (t : twin P f a) :
    ∑ x ∈ group P f a, price s (f x) = 2 * price s a := by
  rw [← t.2]
  exact sum_const_nat (fun x hx => congrArg _ (mem_filter.mp hx).2)

theorem allPrice (s : Bool) (h : Seven P f 6) :
    ∑ x ∈ P, price s (f x) = ∑ i : I, 6 * charge s i := by
  have line (x : Label) : price s (f x) =
      ∑ i : I, if i ∈ f x then charge s i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]; rfl
  simp only [line]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_filter,sum_const,h.load,Nat.nsmul_eq_mul]

theorem priceCheck : ∀ s : Bool, (∑ i : I, 6 * charge s i) =
    2 * price s first + 2 * price s second + 2 * price s (last s) +
    (target s + 7 * offset) := by decide +kernel

def shapeList (s : Bool) (r : List ℕ) : List Col :=
  [first,first,second,second,last s,last s] ++ r.map decode

theorem normalized (h : Seven P f 6) {s : Bool} (a : twin P f first)
    (b : twin P f second) (c : twin P f (last s)) :
    ∃ r ∈ tails s, P.val.map f = ↑(shapeList s r) := by
  let A := group P f first
  let B := group P f second
  let C := group P f (last s)
  let U := A ∪ B ∪ C
  let R := P \ U
  have ab : Disjoint A B := incompatible (by decide)
  have abc : Disjoint (A ∪ B) C := disjoint_union_left.mpr
    ⟨incompatible (by cases s <;> decide),incompatible (by cases s <;> decide)⟩
  have sub : U ⊆ P :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have nr : R.card = 7 := by
    rw [show R = P \ U from rfl,card_sdiff_of_subset sub,h.count,
      show U = A ∪ B ∪ C from rfl,card_union_of_disjoint abc,card_union_of_disjoint ab,
      show A.card = 2 from a.2,show B.card = 2 from b.2,show C.card = 2 from c.2]
  have dis : Disjoint U R := disjoint_sdiff
  have eq : U ∪ R = P := union_sdiff_of_subset sub
  have cost : (∑ i ∈ R, price s (f i)) = target s + 7 * offset := by
    have tot := allPrice s h
    rw [← eq,sum_union dis,show U = _ ∪ _ from rfl,sum_union abc,sum_union ab,
      groupPrice s a,groupPrice s b,groupPrice s c,priceCheck] at tot
    exact Nat.add_left_cancel tot
  have acceptable : ∀ i ∈ R, ∃ z ∈ optionsFor s, color s (f i) z := by
    intro i hi
    obtain ⟨mem,out⟩ := mem_sdiff.mp hi
    unfold U at out
    rw [mem_union,mem_union] at out
    have f1 := restrictTwin h a mem (fun m => out (.inl (.inl m)))
    have f2 := restrictTwin h b mem (fun m => out (.inl (.inr m)))
    have f3 := restrictTwin h c mem (fun m => out (.inr m))
    exact supply s _ (mem_powerset.mpr (subset_univ _))
      ⟨h.low i mem,f1.1,f2.1,f3.1,f1.2,f2.2,f3.2⟩
  have meet : ∀ i ∈ R, ∀ j ∈ R, (f i ∩ f j).Nonempty :=
    fun i hi j hj => h.meet i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  obtain ⟨r,hr,rr⟩ := enumerate s f 60 R 7 (target s) (optionsFor s)
    (by cases s <;> decide) nr acceptable meet (sorted s) cost
  have done : outputs s = tails s := by cases s; exact outTriangle; exact outStar
  refine ⟨r,done ▸ (show r ∈ outputs s from hr),?_⟩
  rw [← eq,valU dis,show U = _ ∪ _ from rfl,valU abc,valU ab]
  simp only [Multiset.map_add,rr, A,B,C,groupMap a,groupMap b,groupMap c,Multiset.coe_add]
  rfl

end C1584.Packed
