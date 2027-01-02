module
public import LeapsInBounds.Proofs.TripleSix.Labels


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


open LeapsInBounds.CoveringDesign

def flip (j : ℕ) (x : ℕ) :=
  recordBits (fun i => x.testBit (if i = j then j-1 else if i = j-1 then j else i)) 9

set_option maxHeartbeats 0 in
theorem flip_test : ∀ j : Fin 9, 0 < j.val → ∀ x : Fin 512,
    (x.val.testBit j.val = x.val.testBit (j.val-1) → flip j.val x.val = x.val) ∧
    (x.val.testBit j.val = true → x.val.testBit (j.val-1) = false →
      key (flip j.val x.val) < key x.val) := by decide +kernel

def exchange (j : ℕ) := Equiv.swap (slot j) (slot (j-1))

theorem exchange_slot {j i : ℕ} (hj : j < 9) (hi : i < 9) :
    exchange j (slot i) = slot (if i = j then j-1 else if i = j-1 then j else i) := by
  have h0 : slot i = slot j ↔ i = j := by
    rw [← Fin.val_inj,slot_val hj,slot_val hi]
  have h1 : slot i = slot (j-1) ↔ i = j-1 := by
    rw [← Fin.val_inj,slot_val hi,slot_val (by omega)]
  by_cases a : i = j
  · simp [a,exchange]
  by_cases b : i = j-1
  · rw [ite_eq_right a,ite_eq_left b,b,exchange,Equiv.swap_apply_right]
  · rw [ite_eq_right a,ite_eq_right b,exchange]
    exact Equiv.swap_apply_of_ne_of_ne (mt h0.mp a) (mt h1.mp b)

theorem flip_col (R : Fin 9 → Block) (y : Point) {j : ℕ} (hj : j < 9) :
    col (R ∘ exchange j) y = flip j (col R y) := by
  unfold flip
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,col,recordBits_eq,recordBits_eq]
  by_cases hi : i < 9
  · have lt : (if i = j then j-1 else if i = j-1 then j else i) < 9 := by split_ifs <;> omega
    rw [col_bit _ _ lt]
    simp [exchange_slot hj hi]
  · simp [hi]

theorem permute_rows {B x R} (hr : Rows B x R) (e : Equiv.Perm (Fin 9)) :
    Rows B x (R ∘ e) := by
  refine ⟨fun i => hr.good _, hr.inj.comp e.injective, ?_⟩
  intro b hb
  obtain ⟨i,rfl⟩ := hr.all _ hb
  exact ⟨e.symm i,by simp⟩

theorem map_split {Y : List Point} {P : List ℕ} {a : ℕ} {T : List ℕ} {f : Point → ℕ}
    (eq : Y.map f = P ++ a :: T) :
    ∃ M y N, Y = M ++ y::N ∧ M.map f = P ∧ f y = a ∧ N.map f = T := by
  obtain ⟨M,L,h,p,q⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨y,N,r,s,t⟩ := List.map_eq_cons_iff.mp q
  exact ⟨M,y,N,r ▸ h,p,s,t⟩

theorem link_sorted {B x R Y} (h : Optimal B x R Y)
    (P : List ℕ) (a : ℕ) (T : List ℕ) (eq : Y.map (col R) = P ++ a :: T)
    (b : ℕ) (hb : b ∈ T) : key a ≤ key b := by
  obtain ⟨M,y,N,rfl,rfl,rfl,rfl⟩ := map_split eq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  obtain ⟨A,C,rfl⟩ := List.append_of_mem hz
  have perm : (M ++ y::(A ++ z::C)).Perm (M ++ z::y::(A++C)) :=
    (List.perm_middle.cons y |>.trans (List.Perm.swap z y _)).append_left M
  have t := h.best R _ h.rows (show Columns x (M ++ z::y::(A++C)) from perm.symm.trans h.cols)
  rw [List.map_append,List.map_append,List.map_cons,List.map_cons] at t
  by_contra! bad
  exact Nat.not_le_of_gt (cheaper (M.map (col R)) (by simp [Nat.add_assoc]) bad (by
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact col_small _ _)) t

theorem link_adj {B x R Y} (h : Optimal B x R Y)
    (P : List ℕ) (a : ℕ) (T : List ℕ) (eq : Y.map (col R) = P ++ a :: T)
    (j : ℕ) (pos : 0 < j) (hj : j < 9)
    (ties : ∀ y ∈ P, y.testBit j = y.testBit (j-1))
    (yes : a.testBit j = true) : a.testBit (j-1) = true := by
  obtain ⟨M,y,N,rfl,rfl,rfl,rfl⟩ := map_split eq
  have c : M.map (col (R ∘ exchange j)) = M.map (col R) := by
    apply List.map_congr_left
    intro v hv
    rw [flip_col R _ hj]
    exact (flip_test ⟨j,hj⟩ pos ⟨col R v,col_small _ _⟩).1
      (ties _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
  have t := h.best _ _ (permute_rows h.rows (exchange j)) h.cols
  rw [List.map_append,List.map_append,c,List.map_cons,List.map_cons] at t
  by_contra! bad
  have l : key (col (R ∘ exchange j) y) < key (col R y) := by
    rw [flip_col R _ hj]
    exact (flip_test ⟨j,hj⟩ pos ⟨_,col_small R y⟩).2 yes (Bool.eq_false_iff.mpr bad)
  apply Nat.not_lt_of_ge t
  refine cheaper _ (by simp) l ?_
  intro v hv
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
  exact col_small _ _

theorem link_of_optimal {B : Family} (h : IsCovering 13 6 3 B)
    {x R Y} (opt : Optimal B x R Y) : Link (Y.map (col R)) := by
  refine ⟨by rw [List.length_map,opt.cols.len], ?_, usedAt_col h opt.rows opt.cols,
    ?_, link_sorted opt, link_adj opt⟩
  · intro a ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨col_small _ _,col_lb h opt.rows opt.cols _⟩
  · intro a ha b hb
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
    exact cols_touch h opt.rows _ _
