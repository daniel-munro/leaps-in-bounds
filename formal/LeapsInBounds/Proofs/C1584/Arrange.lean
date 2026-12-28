module
public import LeapsInBounds.Proofs.C1584.Heavy

/-! Choose a common order on the rows of the two marks. Retain every
possible alignment of the private rows and the twelve point labels. -/
@[expose] public section
namespace C1584.Packed
open Finset LeapsInBounds.Proofs.CoveringDesignSeven
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def encode (c : Col) : ℕ := ∑ i ∈ c, 2^i.val

theorem encCol : ∀ c ∈ (univ : Col).powerset, decode (encode c) = c := by decide +kernel

theorem encForm : ∀ k : Key, ∀ w ∈ forms k, (w.map decode).map encode = w := by decide +kernel

def code (r : I → Block) (i : Label) := encode (column r i)

theorem codeBit (r : I → Block) (i : Label) (t : I) :
    (code r i).testBit t.val = true ↔ i ∈ r t := by
  have eq := encCol (column r i) (mem_powerset.mpr (subset_univ _))
  rw [← mem_column,← eq]
  simp [decode,code]

theorem codeForm {x y z : Label} {X : Design} {k : Key} {r : I → Block} {w : List ℕ}
    (h : Heavy x y z X k r w) : (area x y z).val.map (code r) = ↑w := by
  have a := congrArg (Multiset.map encode) h.cols
  rw [Multiset.map_map,Multiset.map_coe,encForm k w h.form] at a
  exact a

def reorder : ℕ → List I → List (List I)
  | 0, _ => [[]]
  | n+1, p => p.flatMap fun i => (reorder n (p.erase i)).map (i :: ·)

theorem memReorder {p q : List I} (e : q.Perm p) : q ∈ reorder p.length p := by
  induction q generalizing p with
  | nil => rw [← e.length_eq]; simp [reorder]
  | cons i q ih =>
    have h : i ∈ p := e.mem_iff.mp (by simp)
    have r := (e.trans (List.perm_cons_erase h)).cons_inv
    have mem := ih r
    rw [← r.length_eq] at mem
    rw [← e.length_eq,List.length_cons,reorder]
    exact List.mem_flatMap.mpr ⟨i,h,List.mem_map.mpr ⟨q,mem,rfl⟩⟩

def view (p : List I) (a : ℕ) : List Bool := p.map fun i => a.testBit i.val

theorem aligned {x y z : Label} {X : Design} {k l : Key} {r s : I → Block}
    {w v : List ℕ} (h : Heavy x y z X k r w) (g : Heavy x z y X l s v) :
    ∃ q ∈ reorder (front l).length (front l),
      ∀ i, view (front k) (code r i) = view q (code s i) := by
  have nodup : ∀ j : Key, (front j).Nodup := by decide +kernel
  have idem : ((front k).map r).Perm ((front l).map s) := by
    rw [List.perm_ext_iff_of_nodup ((nodup k).map h.inj) ((nodup l).map g.inj)]
    intro b
    have a : b ∈ (front k).map r ↔ b ∈ through (through X {y}) {z} := by
      rw [← h.im]
      simp only [List.mem_map,← List.mem_toFinset (l := front k),← h.common,mem_column,through,
        mem_filter,mem_image,mem_univ,true_and,singleton_subset_iff]
      constructor
      · rintro ⟨i,m,rfl⟩; exact ⟨⟨i,rfl⟩,m⟩
      · rintro ⟨⟨i,rfl⟩,m⟩; exact ⟨i,m,rfl⟩
    have c : b ∈ (front l).map s ↔ b ∈ through (through X {z}) {y} := by
      rw [← g.im]
      simp only [List.mem_map,← List.mem_toFinset (l := front l),← g.common,mem_column,through,
        mem_filter,mem_image,mem_univ,true_and,singleton_subset_iff]
      constructor
      · rintro ⟨i,m,rfl⟩; exact ⟨⟨i,rfl⟩,m⟩
      · rintro ⟨⟨i,rfl⟩,m⟩; exact ⟨i,m,rfl⟩
    rw [a,c,shared,shared,Finset.pair_comm y z]
  let f := Function.invFun s
  have inv : ∀ i, f (s i) = i := Function.leftInverse_invFun g.inj
  have eq : ((front l).map s).map f = front l := by simp [Function.comp_def,inv]
  have perm := idem.map f
  rw [eq,List.map_map] at perm
  refine ⟨_,memReorder perm,?_⟩
  intro i
  unfold view
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  obtain ⟨b,_,e⟩ := List.mem_map.mp (idem.mem_iff.mp (List.mem_map.mpr ⟨a,ha,rfl⟩))
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,codeBit,← e,inv]

abbrev Joint := ℕ × ℕ
def join (p q : List I) : List ℕ → List ℕ → List (List Joint)
  | [], _ => [[]]
  | a::as, bs => bs.dedup.flatMap fun b =>
    if view p a = view q b then (join p q as (bs.erase b)).map ((a,b) :: ·) else []

theorem joinComplete {p q : List I} (f g : Label → ℕ) (ok : ∀ i, view p (f i) = view q (g i))
    {w v : List ℕ} {V : Block} (a : V.val.map f = ↑w) (b : V.val.map g = ↑v) :
    ∃ t ∈ join p q w v, V.val.map (fun i => (f i,g i)) = ↑t := by
  induction w generalizing V v with
  | nil =>
    have len := congrArg Multiset.card a
    simp at len
    subst V
    exact ⟨[],by simp [join],by simp⟩
  | cons z w ih =>
    have hz : z ∈ V.val.map f := by rw [a]; simp
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hz
    have hg : g i ∈ v := by
      rw [← Multiset.mem_coe,b.symm]
      exact Multiset.mem_map.mpr ⟨i,hi,rfl⟩
    have ca : (V.erase i).val.map f = ↑w := by
      rw [erase_val,Multiset.map_erase_of_mem f _ hi,a,Multiset.coe_erase,List.erase_cons_head]
    have cb : (V.erase i).val.map g = ↑(v.erase (g i)) := by
      rw [erase_val,Multiset.map_erase_of_mem g _ hi,b,Multiset.coe_erase]
    obtain ⟨t,ht,eq⟩ := ih ca cb
    refine ⟨(f i,g i)::t,?_,?_⟩
    · rw [join]
      apply List.mem_flatMap.mpr
      refine ⟨g i,List.mem_dedup.mpr hg,?_⟩
      rw [ite_eq_left (ok i)]
      exact List.mem_map.mpr ⟨t,ht,rfl⟩
    · have e : V.val = i ::ₘ (V.erase i).val := by rw [erase_val,Multiset.cons_erase hi]
      rw [e,Multiset.map_cons,eq,Multiset.cons_coe]

end C1584.Packed
