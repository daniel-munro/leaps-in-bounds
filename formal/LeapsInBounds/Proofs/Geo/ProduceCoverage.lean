import LeapsInBounds.Proofs.Geo.Produce
import LeapsInBounds.Proofs.Geo.CatalogTest
import LeapsInBounds.Proofs.Geo.Sound

/-! Coverage of the mixed-radix table. No assumption on common rows or on
    uniqueness, order, or disjointness of the template rows. -/
namespace C1584.StarTable.Produce

/-- Without the center a long row is irrelevant. For a short row that
    acquires it, deleting that added bit leaves exactly the original row. -/
private theorem optionRow {r v : Nat} (z : Fin 13) (hv : v ∈ expand r) :
    ∃ u ∈ options z r, v.testBit z.val = true → ∀ j : Fin 12,
      v.testBit (z.succAbove j).val = true → u.testBit (z.succAbove j).val = true := by
  unfold options
  split
  · exact ⟨v,hv,fun _ _ h => h⟩
  next miss =>
    unfold expand at hv ⊢
    split at hv
    next six =>
      have both (l : List Nat) : (l.filter r.testBit).length +
          (l.filter fun i => !r.testBit i).length = l.length := by
        induction l with
        | nil => rfl
        | cons i l ih => cases e : r.testBit i <;> simp [e] <;> omega
      have n := both (List.range 13)
      rw [List.length_range] at n
      rw [beq_iff_eq] at six
      have ne : ((List.range 13).filter fun i => !r.testBit i).length ≠ 1 := by
        intro e
        rw [six,e] at n
        contradiction
      rw [ite_eq_left (beq_iff_eq.mpr six),List.length_map,ite_eq_right (mt beq_iff_eq.mp ne)]
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
      refine ⟨r,by simp,fun hit j hj => ?_⟩
      simp [Nat.testBit_or,Nat.testBit_two_pow,miss] at hit
      subst k
      have ne : z.val ≠ (z.succAbove j).val := fun e => z.succAbove_ne j (Fin.ext e.symm)
      simpa [Nat.testBit_or,Nat.testBit_two_pow,ne] using hj
    next other =>
      rw [ite_eq_right other]
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨0,by simp,fun hit => False.elim (miss hit)⟩

private theorem bound {d n p w : Nat} (hd : d < n) (hp : p < w) :
    d*w + p < n*w :=
  (Nat.add_lt_add_left hp _).trans_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hd)

private theorem shifted {x y i w : Nat} (h : y.testBit i = true) :
    (x ||| (y <<< w)).testBit (w+i) = true := by
  simp [Nat.testBit_or,Nat.testBit_shiftLeft,h]

private theorem digit {u : Nat} {rs : List Nat} (hu : u ∈ rs) :
    ∃ d < rs.length, ∀ w p : Nat, p < w → ∀ j, u.testBit j = true →
      (mask j w rs).testBit (d*w+p) = true := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp hu with rfl|h
    · refine ⟨0,by simp,fun w p hp j hj => ?_⟩
      simp [mask,Nat.testBit_or,hj,ones,Nat.testBit_two_pow_sub_one,hp]
    · obtain ⟨d,hd,bit⟩ := ih h
      refine ⟨d+1,by simpa,fun w p hp j hj => ?_⟩
      rw [Nat.succ_mul,Nat.add_comm (d*w),Nat.add_assoc]
      exact shifted (bit w p hp j hj)

private theorem consSize (rs : List Nat) (t : Template) :
    size (rs :: t) = rs.length * size t := by simp [size]

private theorem factor {t : Template} {i : Nat} (hi : i < t.length) :
    size t = size (t.take i) * (size (t.drop (i+1)) * t[i].length) := by
  calc
    _ = size (t.take i ++ t.drop i) := by rw [List.take_append_drop]
    _ = _ := by
      rw [List.drop_eq_getElem_cons hi,Nat.mul_comm _ t[i].length]
      simp only [size,List.map_append,List.prod_append,List.map_cons,List.prod_cons]

/-- A valid index forces a positive period, even without any nonempty
    hypotheses on the option lists. -/
private theorem readBit {t : Template} {i p : Nat} (hi : i < t.length) (hp : p < size t)
    (j : Nat) :
    let w := size (t.drop (i+1))
    (bits t i j).testBit p = (mask j w t[i]).testBit (p % (w*t[i].length)) := by
  rw [factor hi] at hp
  simp only [bits,List.getElem?_eq_getElem hi,Option.getD_some]
  exact bit_tile (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp)) hp _

/-- One index works simultaneously for every row and column. A head digit
    selects a block of size equal to the number of choices for the tail. -/
private theorem selectIndex (z : Fin 13) (t : List Nat) (g : Nat → Nat)
    (hg : ∀ r ∈ t, g r ∈ expand r) :
    ∃ p < size (t.map (options z)), ∀ r ∈ t, (g r).testBit z.val = true →
      ∃ i < t.length, ∀ j : Fin 12, (g r).testBit (z.succAbove j).val = true →
        (bits (t.map (options z)) i (z.succAbove j).val).testBit p = true := by
  induction t with
  | nil => exact ⟨0,by simp [size],by simp⟩
  | cons r t ih =>
    obtain ⟨p,hp,tail⟩ := ih fun s hs => hg s (List.mem_cons_of_mem _ hs)
    obtain ⟨u,hu,keep⟩ := optionRow z (hg r (by simp))
    obtain ⟨d,hd,hit⟩ := digit hu
    let T := t.map (options z)
    let R := options z r
    have lim : d * size T + p < size (R :: T) := by
      rw [consSize]
      exact bound hd hp
    refine ⟨_,lim,fun s hs hz => ?_⟩
    rcases List.mem_cons.mp hs with rfl|hs
    · refine ⟨0,by simp,fun j hj => ?_⟩
      rw [List.map_cons,readBit (i:=0) (by simp) lim]
      simp only [List.drop_succ_cons,List.drop_zero,List.getElem_cons_zero]
      rw [Nat.mul_comm (size T),Nat.mod_eq_of_lt (bound hd hp)]
      exact hit _ _ hp _ (keep hz j hj)
    · obtain ⟨i,hi,h⟩ := tail s hs hz
      have hi' : i < T.length := by simpa [T]
      refine ⟨i+1,by simpa,fun j hj => ?_⟩
      have b := h j hj
      rw [readBit hi' hp] at b
      rw [List.map_cons,readBit (i:=i+1) (by simpa using hi') lim]
      simp only [List.drop_succ_cons,List.getElem_cons_succ]
      -- The preceding digit contributes a multiple of the tail row's period.
      rw [factor hi',← Nat.mul_assoc,Nat.mul_add_mod_self_right]
      exact b

/-- Preceding templates contribute their full widths to the bit position. -/
private theorem offset {ts : List Template} {t : Template} {p : Nat}
    (ht : t ∈ ts) (hp : p < size t) :
    ∃ q < widths ts, ∀ i j, (bits t i j).testBit p = true →
      (packed ts i j).testBit q = true := by
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    rw [show widths (a :: ts) = size a + widths ts by simp [widths]]
    rcases List.mem_cons.mp ht with rfl|ht
    · refine ⟨p,by omega,fun i j h => ?_⟩
      simp [packed,Nat.testBit_or,h]
    · obtain ⟨q,hq,b⟩ := ih ht
      exact ⟨size a + q,by omega,fun i j h => shifted (b i j h)⟩

private theorem readCol (f : Nat → Nat) (z : Fin 13) (j : Fin 12) :
    col ((vs.map fun k => (z.succAbove k).val).map f).toArray j = f (z.succAbove j).val := by
  have h : j.val < vs.length := by simp [vs]
  rw [col,List.getElem?_toArray,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem h]
  simp [vs]

/-- The encoder emits eight private rows. Only their length bound is
    required of the templates. Shared rows may be arbitrary. -/
theorem covers (a : List Nat) (z : Fin 13) {ts : List (List Nat)} {b : Fin 13 → Nat}
    (len : ∀ t ∈ ts, t.length ≤ 8) (h : CatalogTest.Expands ts b) :
    ∃ p < widths (prep z ts), ∀ i : Fin 8, Matches (encode a z ts) p z b i.val := by
  obtain ⟨t,ht,g,hg,sub⟩ := h
  obtain ⟨p,hp,rows⟩ := selectIndex z t g hg
  have mem : t.map (options z) ∈ prep z ts := List.mem_map.mpr ⟨t,ht,rfl⟩
  obtain ⟨q,hq,lift⟩ := offset mem hp
  refine ⟨q,hq,fun i hi => ?_⟩
  obtain ⟨r,hr,inc⟩ := sub i
  obtain ⟨k,hk,hit⟩ := rows r hr (inc z hi)
  refine ⟨_,List.mem_append_right _ (List.mem_map.mpr
    ⟨k,List.mem_range.mpr (hk.trans_le (len t ht)),rfl⟩),fun j hj => ?_⟩
  rw [readCol]
  exact lift _ _ (hit j (inc _ hj))

end C1584.StarTable.Produce
