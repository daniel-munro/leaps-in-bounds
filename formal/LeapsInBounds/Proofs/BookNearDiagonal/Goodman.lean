import Init
namespace Goodman
def total (V : List Nat) (f : Nat → Nat) := (V.map f).sum
theorem add (V : List Nat) (f g : Nat → Nat) :
    total V (fun x => f x + g x) = total V f + total V g := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
theorem scale (V : List Nat) (k : Nat) (f : Nat → Nat) :
    total V (fun x => k * f x) = k * total V f := by
  induction V with
  | nil => simp [total]
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *; rw [ih]
theorem zero (V : List Nat) : total V (fun _ => 0) = 0 := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp [total] at *; exact ih
theorem swap (U V : List Nat) (f : Nat → Nat → Nat) :
    total U (fun u => total V (f u)) = total V (fun v => total U (fun u => f u v)) := by
  induction U with
  | nil => simpa [total] using (zero V).symm
  | cons x xs ih =>
    change total V (f x) + total xs (fun u => total V (f u)) =
      total V (fun v => f x v + total xs (fun u => f u v))
    rw [add,ih]
def triple (V : List Nat) (f : Nat → Nat → Nat → Nat) :=
  total V (fun x => total V (fun y => total V (f x y)))
theorem rotate (V : List Nat) (f : Nat → Nat → Nat → Nat) :
    triple V (fun x y z => f y z x) = triple V f := by
  unfold triple
  rw [swap V V (fun x y => total V (fun z => f y z x))]
  exact congrArg (total V) (funext fun y => swap V V (fun x z => f y z x))
theorem triple_add (V : List Nat) (f g : Nat → Nat → Nat → Nat) :
    triple V (fun x y z => f x y z + g x y z) = triple V f + triple V g := by
  simp only [triple,add]
def ind (b : Bool) : Nat := if b then 1 else 0
def distinct (x y z : Nat) := x != y && y != z && z != x
def mono (e : Nat → Nat → Bool) (x y z : Nat) :=
  ind (distinct x y z && (e x y == e y z) && (e y z == e z x))
def red (e : Nat → Nat → Bool) (x y : Nat) := ind (x != y && e x y)
def blue (e : Nat → Nat → Bool) (x y : Nat) := ind (x != y && !(e x y))
def mix (e : Nat → Nat → Bool) (x y z : Nat) := red e x y * blue e x z
theorem triangle (e : Nat → Nat → Bool) (sym : ∀ u v, e u v = e v u) (x y z : Nat) :
    ind (distinct x y z) = mono e x y z + mix e x y z + mix e y z x + mix e z x y := by
  by_cases xy : x=y
  · subst y; by_cases xz : x=z
    · subst z; simp [distinct,mono,mix,red,blue,ind]
    · cases h : e x z <;> simp [distinct,mono,mix,red,blue,ind,xz,Ne.symm xz,h,←sym x z]
  by_cases yz : y=z
  · subst z; cases h : e x y <;> simp [distinct,mono,mix,red,blue,ind,xy,Ne.symm xy,h,←sym x y]
  by_cases zx : z=x
  · subst z; cases h : e x y <;> simp [distinct,mono,mix,red,blue,ind,xy,Ne.symm xy,h,←sym x y]
  cases h : e x y <;> cases j : e y z <;> cases k : e z x <;>
    simp [distinct,mono,mix,red,blue,ind,xy,Ne.symm xy,yz,Ne.symm yz,zx,Ne.symm zx,h,j,k,←sym x y,←sym y z,←sym z x]
theorem wedges (V : List Nat) (e : Nat → Nat → Bool) :
    triple V (mix e) = total V (fun x => total V (red e x) * total V (blue e x)) := by
  unfold triple mix
  simp only [scale]
  congr 1
  funext x
  simpa only [Nat.mul_comm] using scale V (total V (blue e x)) (red e x)
theorem goodman (V : List Nat) (e : Nat → Nat → Bool) (sym : ∀ u v, e u v = e v u) :
    triple V (fun x y z => ind (distinct x y z)) =
    triple V (mono e) + 3 * total V (fun x => total V (red e x) * total V (blue e x)) := by
  have h := congrArg (triple V) (funext fun x => funext fun y => funext fun z => triangle e sym x y z)
  simp only [triple_add] at h
  have r := rotate V (mix e)
  have s := rotate V (fun x y z => mix e y z x)
  rw [s,r,wedges] at h
  omega
#print axioms goodman
end Goodman
namespace Goodman
theorem total_congr (h : ∀ x ∈ V, f x = g x) : total V f = total V g := by
  apply congrArg List.sum
  exact List.map_congr_left h
theorem count_filter (V : List Nat) (p : Nat → Bool) :
    total V (fun x => ind (p x)) = (V.filter p).length := by
  induction V with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [total,ind,h] at ih ⊢ <;> omega
theorem single (nd : V.Nodup) (hx : x ∈ V) :
    total V (fun y => ind (y != x)) = V.length - 1 := by
  rw [count_filter,←nd.erase_eq_filter,List.length_erase_of_mem hx]
theorem doub (nd : V.Nodup) (hx : x ∈ V) (hy : y ∈ V) (ne : x≠y) :
    total V (fun z => ind (distinct x y z)) = V.length - 2 := by
  have h : distinct x y = (fun z => (z != y) && (z != x)) := by
    funext z
    by_cases a : z=x <;> by_cases b : z=y <;> simp_all [distinct, beq_iff_eq, bne_iff_ne] <;> grind
  have hy' : y ∈ V.erase x := (List.mem_erase_of_ne (Ne.symm ne)).mpr hy
  rw [count_filter,h,←List.filter_filter]
  rw [←nd.erase_eq_filter,←(nd.erase x).erase_eq_filter,List.length_erase_of_mem hy',List.length_erase_of_mem hx]
  omega
theorem constant (V : List Nat) (k : Nat) : total V (fun _ => k) = k*V.length := by
  induction V with
  | nil => simp [total]
  | cons x xs ih => simp only [total,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one] at *; omega
theorem distinct_count (nd : V.Nodup) : triple V (fun x y z => ind (distinct x y z)) =
    (V.length-2)*(V.length-1)*V.length := by
  unfold triple
  rw [←constant]
  apply total_congr; intro x hx
  rw [←single nd hx,←scale]
  apply total_congr; intro y hy
  by_cases h : x=y
  · subst y; simpa [distinct,ind] using zero V
  · rw [doub nd hx hy h]; simp [ind,Ne.symm h]
def degree (V : List Nat) (e : Nat → Nat → Bool) (x : Nat) := total V (red e x)
def codegree (V : List Nat) (e : Nat → Nat → Bool) (x : Nat) := total V (blue e x)
theorem degrees (nd : V.Nodup) (hx : x ∈ V) :
    degree V e x + codegree V e x = V.length-1 := by
  unfold degree codegree
  rw [←add,←single nd hx]
  apply total_congr; intro y _
  by_cases h : x=y
  · subst y; simp [red,blue,ind]
  · cases b : e x y <;> simp [red,blue,ind,h,Ne.symm h,b]
def allowance (e : Nat → Nat → Bool) (r b x y : Nat) := r * red e x y + b * blue e x y
def actual (V : List Nat) (e : Nat → Nat → Bool) (x y : Nat) := total V (mono e x y)
def slack (V : List Nat) (e : Nat → Nat → Bool) (r b x : Nat) :=
  total V (fun y => allowance e r b x y - actual V e x y)
theorem deficit (nd : V.Nodup) (sym : ∀ u v, e u v = e v u)
    (cap : ∀ x ∈ V, ∀ y ∈ V, actual V e x y ≤ allowance e r b x y) :
    (V.length-2)*(V.length-1)*V.length + total V (slack V e r b) =
    total V (fun x => r*degree V e x + b*codegree V e x + 3*(degree V e x * codegree V e x)) := by
  have per (x) (hx : x ∈ V) :
      total V (actual V e x) + slack V e r b x = r*degree V e x + b*codegree V e x := by
    unfold slack degree codegree
    rw [←add,←scale,←scale,←add]
    apply total_congr; intro y hy
    exact Nat.add_sub_of_le (cap x hx y hy)
  have hh := total_congr per
  simp only [add] at hh ⊢
  simp only [scale] at hh ⊢
  have gg := goodman V e sym
  rw [distinct_count nd] at gg
  change triple V (mono e) + _ = _ at hh
  unfold degree codegree at hh ⊢
  omega
#print axioms deficit
end Goodman
