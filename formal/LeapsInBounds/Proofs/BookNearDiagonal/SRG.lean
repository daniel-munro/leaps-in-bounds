import LeapsInBounds.Proofs.BookNearDiagonal.Force
import LeapsInBounds.Proofs.BookNearDiagonal.Trace5
import LeapsInBounds.Proofs.BookNearDiagonal.Trace7
namespace Goodman
def diag (x y : Nat) := ind (x==y)
def rr (V : List Nat) (e : Nat → Nat → Bool) (x y : Nat) :=
  total V (fun z => red e x z * red e y z)
theorem kronecker (nd : V.Nodup) (hy : y ∈ V) (f : Nat → Nat) :
    total V (fun z => f z * diag z y) = f y := by
  have h : total V (fun z => f z * diag z y) = f y * total V (fun z => ind (z==y)) := by
    rw [←scale]; apply total_congr; intro z _
    by_cases zy : z=y <;> simp [diag,ind,zy]
  rw [h,count_filter]
  have count : (V.filter (fun z => z==y)).length = 1 := by
    let l := V.filter (fun z => z==y)
    have single : l ⊆ [y] := by
      intro z hz; exact List.mem_singleton.mpr (eq_of_beq (List.mem_filter.mp hz).2)
    have hi : l.length ≤ 1 := List.Nodup.length_le_of_subset (nd.filter _) single
    have lo : 0 < l.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hy,by simp⟩ : y ∈ l)
    change l.length=1; omega
  rw [count,Nat.mul_one]
theorem total_bb_rr (sym : ∀ a b, e a b = e b a) (xy : x≠y) (bluexy : e x y=false) (z) :
    red e x z + red e y z + mono e x y z = ind (distinct x y z) + red e x z * red e y z := by
  by_cases xz : x=z
  · subst z; simp [red,mono,distinct,ind,bluexy,←sym x y]
  by_cases yz : y=z
  · subst z; simp [red,mono,distinct,ind,bluexy]
  cases h : e x z <;> cases k : e y z <;>
    simp [red,mono,distinct,ind,xy,xz,yz,Ne.symm xz,←sym x z,bluexy,h,k]
theorem overlap (nd : V.Nodup) (hx : x∈V) (hy : y∈V) (sym : ∀ a b, e a b = e b a)
    (deg : ∀ u ∈ V, degree V e u=k)
    (sat : ∀ u ∈ V, ∀ v ∈ V, actual V e u v = allowance e r b u v) :
    rr V e x y = if x=y then k else if e x y then r else 2*k+b-(V.length-2) := by
  by_cases same : x=y
  · subst y; simp only [if_true]; rw [←deg x hx]; apply total_congr; intro z _
    unfold red ind; split <;> decide
  simp only [same,if_false]
  by_cases color : e x y=true
  · simp [color]
    have h := sat x hx y hy
    have eq : rr V e x y = actual V e x y := by
      apply total_congr; intro z _
      by_cases xz : x=z
      · subst z; simp [red,mono,distinct,ind]
      by_cases yz : y=z
      · subst z; simp [red,mono,distinct,ind]
      cases a : e x z <;> cases d : e y z <;>
        simp [red,mono,distinct,ind,color,same,xz,yz,Ne.symm xz,a,d,←sym x z]
    simpa [eq,allowance,red,blue,ind,color,same] using h
  · have c : e x y=false := by cases h : e x y <;> simp_all
    simp [c]
    have h := total_congr (V:=V) (fun z _ => total_bb_rr sym same c z)
    simp only [add] at h
    change degree V e x + degree V e y + actual V e x y = _ + rr V e x y at h
    rw [deg x hx,deg y hy,sat x hx y hy,doub nd hx hy same] at h
    simp [allowance,red,blue,ind,same,c] at h
    omega
#print axioms overlap
end Goodman
namespace Goodman
def cell (e : Nat → Nat → Bool) (a d b x y : Nat) :=
  if x=y then a else if e x y then d else b
theorem red_symm (sym : ∀ u v, e u v=e v u) :
    red e x y=red e y x := by
  by_cases xy : x=y
  · subst y;rfl
  simp [red,ind,xy,Ne.symm xy,sym x y]
theorem cell_sum (e : Nat → Nat → Bool) (a d b x y) :
    cell e a d b x y = a*diag x y+d*red e x y+b*blue e x y := by
  by_cases xy : x=y <;> cases h : e x y <;> simp [cell,diag,red,blue,ind,xy,h]
def rb (V : List Nat) (e : Nat → Nat → Bool) (x y : Nat) :=
  total V (fun z => red e x z * blue e z y)
theorem rb_balance (V : List Nat) (nd : V.Nodup) (hx : x∈V) (hy : y∈V) (sym : ∀ u v, e u v=e v u) :
    red e x y + rr V e x y + rb V e x y = degree V e x := by
  rw [←kronecker nd hy (red e x)]
  unfold rr rb degree
  rw [←add,←add]
  apply total_congr; intro z _
  rw [red_symm (x:=y) (y:=z) sym]
  by_cases zy : z=y <;> cases h : e z y <;> simp [red,blue,diag,ind,zy,h]
theorem mul_cells (nd : V.Nodup) (hy : y∈V) (sym : ∀ u v, e u v=e v u) :
    PrimeWalk.mul V (red e) (cell e a d b) x y =
    a*red e x y + d*rr V e x y + b*rb V e x y := by
  change total V (fun z => red e x z * cell e a d b z y) = _
  rw [←kronecker nd hy (red e x)]
  unfold rr rb
  rw [←scale,←scale,←scale,←add,←add]
  apply total_congr; intro z _
  rw [cell_sum,red_symm (x:=y) (y:=z) sym]
  simp only [Nat.mul_add];ac_rfl
structure Triple where
  a : Nat
  d : Nat
  b : Nat
  deriving Repr
def next (k l m : Nat) (v : Triple) : Triple :=
  ⟨v.d*k,v.a+v.d*l+v.b*(k-1-l),v.d*m+v.b*(k-m)⟩
def coeff (k l m : Nat) : Nat → Triple
  | 0 => ⟨0,1,0⟩
  | n+1 => next k l m (coeff k l m n)
theorem power_cells (nd : V.Nodup) (sym : ∀ u v, e u v=e v u)
    (deg : ∀ x ∈ V, degree V e x=k)
    (common : ∀ x ∈ V, ∀ y ∈ V, rr V e x y=cell e k l m x y)
    (j : Nat) : ∀ x∈V, ∀ y∈V, PrimeWalk.powerSucc V (red e) j x y =
        cell e (coeff k l m j).a (coeff k l m j).d (coeff k l m j).b x y := by
  induction j with
  | zero =>
    intro x _ y _
    by_cases xy : x=y <;> cases h : e x y <;> simp [PrimeWalk.powerSucc,coeff,red,ind,cell,xy,h]
  | succ j ih =>
    intro x hx y hy
    let v := coeff k l m j
    have update : PrimeWalk.powerSucc V (red e) (j+1) x y =
        PrimeWalk.mul V (red e) (cell e v.a v.d v.b) x y := by
      apply total_congr; intro z hz; rw [ih z hz y hy]
    rw [update,mul_cells nd hy sym]
    have comm := common x hx y hy
    have bal := rb_balance V nd hx hy sym
    rw [deg x hx,comm] at bal
    rw [comm]
    change _ = cell e (next k l m v).a (next k l m v).d (next k l m v).b x y
    by_cases xy : x=y
    · subst y
      simp [cell,red,ind] at bal ⊢; have zb : rb V e x x=0 := by omega
      simp [next,zb]
    · cases h : e x y
      · simp [cell,red,ind,xy,h] at bal ⊢
        have zb : rb V e x y=k-m := by omega
        simp [next,zb]
      · simp [cell,red,ind,xy,h] at bal ⊢
        have zb : rb V e x y=k-1-l := by omega
        simp [next,zb]
theorem trace_coeff (nd : V.Nodup) (sym : ∀ u v, e u v=e v u)
    (deg : ∀ x ∈ V, degree V e x=k)
    (common : ∀ x ∈ V, ∀ y ∈ V, rr V e x y=cell e k l m x y) (j : Nat) :
    PrimeWalk.trace V (PrimeWalk.powerSucc V (red e) j) = (coeff k l m j).a*V.length := by
  rw [←constant]; apply total_congr; intro x hx
  simpa [cell] using power_cells nd sym deg common j x hx x hx
#print axioms trace_coeff
end Goodman
