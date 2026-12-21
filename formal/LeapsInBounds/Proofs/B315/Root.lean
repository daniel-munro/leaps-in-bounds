module

public import LeapsInBounds.Proofs.B315.Ground
public import LeapsInBounds.Proofs.BookRamseyMore.Extra
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMore.Flags
set_option maxHeartbeats 2500000

/-! Rooted induced counts for the order-34 argument.
The operations on graphs, allowed extensions and bit masks come from
BookRamseyMore.Flags. Insertions at the front preserve the last position. -/
namespace Sample

variable {t : ℕ} {A : M} {S : Finset V} {H K : Mat t}

def pinned (S : Finset V) (u : Fin t → V) := ∀ i : Fin t, i.val+1=t → u i ∈ S

theorem pin_extend (pos : 0 < t) (u : Fin t → V) (x : V) :
    pinned S (extend x u) ↔ pinned S u := by
  constructor
  · intro h i hi
    simpa [extend] using h i.succ (by rw [Fin.val_succ]; omega)
  intro h i hi
  cases i using Fin.cases with
  | zero => rw [Fin.val_zero] at hi; omega
  | succ i =>
    rw [Fin.val_succ] at hi
    simpa [extend] using h i (by omega)

open scoped Classical in
noncomputable def pick (A : M) (S : Finset V) (H : Mat t) (f : (Fin t → V) → ℤ) :=
  select A H fun u => if pinned S u then f u else 0

noncomputable def cnt (A : M) (S : Finset V) (H : Mat t) := pick A S H (fun _ => 1)

theorem pick_nn {f : (Fin t → V) → ℤ}
    (g : ∀ u, Fits A H u → pinned S u → 0 ≤ f u) : 0 ≤ pick A S H f := by
  apply select_nn
  intro u e
  split
  · exact g u e ‹_›
  exact le_rfl

theorem cnt_nn (A : M) (S : Finset V) (H : Mat t) : 0 ≤ cnt A S H :=
  pick_nn (fun _ _ _ => by decide)

theorem cnt_zero (zero : count A H = 0) : cnt A S H = 0 := by
  refine le_antisymm ?_ (cnt_nn A S H)
  rw [←zero]
  unfold cnt pick count select
  refine sum_le_sum fun u _ => ?_
  simp only
  split_ifs <;> norm_num

theorem pin_all (u : Fin t → V) : pinned univ u := fun _ _ => mem_univ _

theorem cnt_all (A : M) (H : Mat t) : cnt A univ H = count A H := by
  simp [cnt,pick,count,pin_all]

theorem rename_cnt (p : Fin t → Fin t) (hp : Function.Injective p)
    (e : ∀ i j, H (p i) (p j) = K i j)
    (fix : S = univ ∨ ∀ i, i.val + 1 = t → p i = i) : cnt A S H = cnt A S K := by
  classical
  rcases fix with hu|fix
  · rw [hu,cnt_all,cnt_all]
    exact rename p hp e
  have bp := (Fintype.bijective_iff_injective_and_card p).mpr ⟨hp,rfl⟩
  let eqv := Equiv.ofBijective p bp
  unfold cnt pick select
  refine Fintype.sum_equiv (Equiv.arrowCongr eqv.symm (Equiv.refl _)) _ _ ?_
  intro u
  have spec : Fits A H u ↔ Fits A K (u ∘ p) := by
    constructor
    · rintro ⟨inj,he⟩
      exact ⟨inj.comp hp,fun i j => (he _ _).trans (e i j)⟩
    · rintro ⟨inj,hk⟩
      constructor
      · intro i j
        obtain ⟨i,rfl⟩ := bp.2 i
        obtain ⟨j,rfl⟩ := bp.2 j
        exact fun a => congrArg p (inj (a : (u ∘ p) i = (u ∘ p) j))
      · intro i j
        obtain ⟨i,rfl⟩ := bp.2 i
        obtain ⟨j,rfl⟩ := bp.2 j
        exact (hk i j).trans (e i j).symm
  have same : pinned S u ↔ pinned S (u ∘ p) := by
    unfold pinned
    exact forall_congr' fun i => forall_congr' fun a => by simp [fix i a]
  rw [if_congr spec (if_congr same rfl rfl) rfl]
  rfl

theorem pick_scale (A : M) (S : Finset V) (H : Mat t) (a : ℤ) :
    a * cnt A S H = pick A S H (fun _ => a) := by
  simp only [cnt,pick,select,mul_sum,mul_ite,mul_one,mul_zero]

theorem pick_expand (h : Avoid A) (S : Finset V) (H : Mat t) (pos : 0 < t)
    (f : ℕ → (Fin (t+1) → V) → ℤ) :
    (∑ m ∈ range (2^t), pick A S (ins H m) (f m)) =
      pick A S H fun u => ∑ x ∈ spare u, f (mask A u x) (extend x u) := by
  classical
  unfold pick
  rw [expand h H (fun m u => if pinned S u then f m u else 0)]
  simp only [pin_extend pos]
  apply congrArg (select A H)
  funext u
  split <;> simp_all only [sum_const_zero]

theorem one (h : Avoid A) (S : Finset V) (H : Mat t) (pos : 0 < t) (w : ℕ → ℤ) :
    (∑ m ∈ range (2^t), w m * cnt A S (ins H m)) =
      pick A S H fun u => ∑ x ∈ spare u, w (mask A u x) := by
  simp only [pick_scale]
  exact pick_expand h S H pos (fun m _ => w m)

theorem two (h : Avoid A) (S : Finset V) (H : Mat t) (pos : 0 < t) (f : ℕ → ℕ → ℤ) :
    (∑ i ∈ range (2^t), ∑ j ∈ range (2^(t+1)), f i (j/2) * cnt A S (ins (ins H i) j)) =
      pick A S H fun u => ∑ x ∈ spare u, ∑ y ∈ (spare u).erase x, f (mask A u x) (mask A u y) := by
  have inner (i : ℕ) := one h S (ins H i) (by omega) (fun j => f i (j/2))
  simp only [inner]
  rw [pick_expand h S H pos (fun i v => ∑ y ∈ spare v, f i (mask A v y/2))]
  simp only [spare_cons,mask_cons h]

theorem grows_cnt (h : Avoid A) (H : Mat t) (pos : 0 < t) (lt : t < 34)
    (p : 0 < cnt A S H) : ∃ i : ℕ, i < 2^t ∧ 0 < cnt A S (ins H i) := by
  have a := one h S H pos (fun _ => 1)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at a
  have eq : pick A S H (fun u => ((spare u).card:ℤ)) = ((34:ℤ)-t)*cnt A S H := by
    rw [pick_scale]
    unfold pick select
    apply sum_congr rfl
    intro u _
    simp only
    split_ifs
    · exact spare_card (show Fits A H u from ‹_›).1
    all_goals rfl
  rw [eq] at a
  by_contra! bad
  have s := sum_nonpos (s:=range (2^t)) fun i hi => bad i (mem_range.mp hi)
  have z := mul_pos (show 0 < (34:ℤ)-t by omega) p
  omega

theorem cnt_one_pos (h : Avoid A) (s : S.Nonempty) : 0 < cnt A S (matrix 1 0) := by
  classical
  obtain ⟨v,hv⟩ := s
  let u : Fin 1 → V := fun _ => v
  have matchv : Fits A (matrix 1 0) u := by
    refine ⟨fun i j _ => Subsingleton.elim _ _,?_⟩
    intro i j
    simp [u,h.loopless,matrix,atBit,cell]
  have pu : pinned S u := fun _ _ => hv
  unfold cnt pick select
  refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ => ?_) (mem_univ u))
  · simp [matchv,pu]
  simp only
  split_ifs <;> decide

end Sample

/-! Check that all relabellings used by an insertion table fix the root.
A stage on all vertices can also use the unrooted tables. -/
namespace Sample

variable {t i x q : ℕ} {A : M} {S : Finset V} {H : Mat t}
  {xs ys zs : List ℕ} {es fs : List (List ℕ)}

noncomputable def F (A : M) (S : Finset V) (t : ℕ) (xs : List ℕ) (i : ℕ) :=
  if i = 0 then 0 else cnt A S (matrix t (get xs (i-1)))

theorem Fnn (A : M) (S : Finset V) (t : ℕ) (xs : List ℕ) (i : ℕ) :
    0 ≤ F A S t xs i := by
  unfold F
  split
  · exact le_rfl
  exact cnt_nn _ _ _

def Fixed (S : Finset V) (t q : ℕ) :=
  S = univ ∨ index q = 0 ∨ digit (permCode q) (t-1) = t-1

structure Stage (S : Finset V) (t : ℕ) (xs ys : List ℕ) (es : List (List ℕ)) : Prop where
  pos : 0 < t
  small : t < 16
  good : valid t 2 xs ys es
  stop : ∀ i, i < xs.length → ∀ x, x < 2^t → Fixed S (t+1) (move es i x)

def lock (t : ℕ) (es : List (List ℕ)) (i x : ℕ) : Bool :=
  let q := move es i x
  decide (index q = 0 ∨ digit (permCode q) t = t)

def locked (t : ℕ) (xs : List ℕ) (es : List (List ℕ)) : Bool :=
  loop (fun i => loop (fun x => lock t es i x) (2^t)) xs.length

theorem stage_of_valid (pos : 0 < t) (lt : t < 16) (good : valid t 2 xs ys es)
    (test : S = univ ∨ locked t xs es = true) : Stage S t xs ys es := by
  refine ⟨pos,lt,good,?_⟩
  intro i hi x hx
  rcases test with a|a
  · exact Or.inl a
  exact Or.inr (of_decide_eq_true (loop_get (loop_get a hi) hx))

structure Ref (A : M) (S : Finset V) (H : Mat t) (xs : List ℕ) (q : ℕ) : Prop where
  seen : Seen A H xs q
  pos : 0 < t
  fixed : Fixed S t q

theorem Stage.first (e : Stage S t xs ys es) (h : Avoid A) (hi : i < xs.length) (hx : x < 2^t) :
    Ref A S (ins (matrix t (get xs i)) x) ys (move es i x) :=
  ⟨seen_first h e.good hi hx, by omega, e.stop i hi x hx⟩

theorem Ref.read (a : Ref A S H xs q) : cnt A S H = F A S t xs (index q) := by
  have v := a.seen
  unfold Seen at v
  unfold F
  by_cases no : index q = 0
  · rw [ite_eq_left no] at v ⊢
    exact cnt_zero v
  rw [ite_eq_right no] at v ⊢
  refine rename_cnt (fun i => ⟨digit (permCode q) i,v.2.bounded i⟩)
    (fun i j h => v.2.inj i j (congrArg Fin.val h)) v.2.eq ?_
  rcases a.fixed with su|nz|fi
  · exact Or.inl su
  · exact (no nz).elim
  right
  intro i hi
  apply Fin.ext
  change digit (permCode q) i = i.val
  rw [show i.val = t-1 by omega]
  exact fi

theorem Ref.next (a : Ref A S H xs q) (h : Avoid A) (u : Stage S t xs ys es) (hx : x < 2^t) :
    Ref A S (ins H x) ys (advance t es q x) := by
  refine ⟨a.seen.advance h u.good u.small hx, by omega,?_⟩
  have lt := u.small
  have pos := u.pos
  by_cases no : index q = 0
  · rw [advance, ite_eq_left no]; exact Or.inr (Or.inl rfl)
  have v := a.seen
  rw [Seen,ite_eq_right no] at v
  let y := shuffle t (permCode q) x
  have hy : y < 2^t := (shuffle_spec t (permCode q) x).1
  let z := move es (index q-1) y
  have f : Fixed S (t+1) z := u.stop _ (by omega) y hy
  rw [advance,ite_eq_right no]
  change Fixed S (t+1) (recode t q z)
  unfold Fixed
  rw [recode_idx,recode_perm,Nat.add_sub_cancel]
  rcases f with all|zero|last
  · exact .inl all
  · exact .inr (.inl zero)
  rcases a.fixed with all|zero|old
  · exact .inl all
  · exact (no zero).elim
  right; right
  change digit (permCode z) t = t at last
  have size (i : ℕ) (hi : i < t+1) :
      (if i=0 then 0 else digit (permCode q) (i-1)+1) < 16 := by
    split
    · decide
    have := v.2.bounded ⟨i-1,by omega⟩
    change digit (permCode q) (i-1) < t at this
    omega
  have bd (i : ℕ) (_ : i < t+1) :
      digit (extendCode t (permCode q)) (digit (permCode z) i) < 16 :=
    Nat.mod_lt _ (by decide)
  rw [joinCode,packOrder_ok bd (by omega),last,extendCode,packOrder_ok size (by omega)]
  rw [ite_eq_right (by omega : t ≠ 0),old]
  omega

theorem Ref.last (a : Ref A S H xs q) (h : Avoid A) (u : Stage S t xs ys es) (hx : x < 2^t) :
    cnt A S (ins H x) = F A S (t+1) ys
      (if index q=0 then 0 else index (move es (index q-1) (shuffle t (permCode q) x))) := by
  rw [(a.next h u hx).read]
  rw [advance]
  by_cases no : index q=0
  · rw [ite_eq_left no,ite_eq_left no]; rfl
  rw [ite_eq_right no,ite_eq_right no,recode_idx]

def Occurs (A : M) (S : Finset V) (t : ℕ) (xs : List ℕ) :=
  ∃ i, i < xs.length ∧ 0 < F A S t xs (i+1)

theorem occurs_first (h : Avoid A) (s : S.Nonempty) : Occurs A S 1 [0] :=
  ⟨0,by decide,cnt_one_pos h s⟩

theorem Stage.grow (e : Stage S t xs ys es) (h : Avoid A) (o : Occurs A S t xs) :
    Occurs A S (t+1) ys := by
  obtain ⟨i,hi,p⟩ := o
  have sz := e.small
  have val : 0 < cnt A S (matrix t (get xs i)) := by
    simpa [F] using p
  obtain ⟨x,hx,hp⟩ := grows_cnt h _ e.pos (by omega) val
  rw [(e.first h hi hx).read] at hp
  have u := (test_eq h (e.good i hi x hx)).1
  unfold F at hp
  split at hp
  · omega
  exact ⟨index (move es i x)-1,by omega,by simpa [F] using hp⟩

end Sample

end LeapsInBounds.Proofs.B315
