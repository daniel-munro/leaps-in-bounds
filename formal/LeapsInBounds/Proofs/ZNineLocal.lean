import LeapsInBounds.Proofs.ZNineLayout

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000


abbrev Pair := Cell × Cell
def start : Cell := (0,0)
def safe (A B : Square) (p q : Cell) : Bool :=
  p.1 != q.1 && p.2 != q.2 && A p != A q && B p != B q

def board := (List.finRange 4).flatMap (fun x => (List.finRange 5).map (fun y => (x,y)))
def viable (A B : Square) := board.filter (safe A B start)
def options (A B : Square) : List Pair :=
  let U := viable A B
  U.flatMap (fun x => ((U.filter (safe A B x)).map (fun y => (x,y))))

def touches (u v : Pair) : Bool :=
  u.1 == v.1 || u.1 == v.2 || u.2 == v.1 || u.2 == v.2

def blocked (A B : Square) : Bool :=
  let S := options A B
  S.all fun x => S.all fun y => touches x y || S.all fun z => touches x z || touches y z

theorem safe_ok {A B : Square} {p q : Cell} (h : Different A B p q) :
    safe A B p q := by
  simp only [safe,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩

theorem opt {A B : Square} {p q : Cell} (a : Different A B start p)
    (b : Different A B start q) (c : Different A B p q) : (p,q) ∈ options A B := by
  have e (x : Cell) : x ∈ board :=
    List.mem_flatMap.mpr ⟨x.1,by simp,List.mem_map.mpr ⟨x.2,by simp,rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨e p,safe_ok a⟩,
    List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨e q,safe_ok b⟩,safe_ok c⟩,rfl⟩⟩

theorem cannot {A B : Square} (u : blocked A B) {x y z : Pair}
    (a : x ∈ options A B) (b : y ∈ options A B) (c : z ∈ options A B)
    (t : touches x y = false) (q : touches x z = false) (r : touches y z = false) : False := by
  have p := List.all_eq_true.mp (List.all_eq_true.mp u x a) y b
  rw [t,Bool.false_or] at p
  have e := List.all_eq_true.mp p z c
  simp [q,r] at e

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
