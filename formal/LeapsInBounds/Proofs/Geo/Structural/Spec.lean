import LeapsInBounds.Proofs.Geo.Structural.Check
import LeapsInBounds.Proofs.C1584.Domain
import Mathlib.Data.List.Forall2

/-! A conclusion on unordered columns. Permutations act on occurrences,
    even if the two masks of several columns happen to agree. -/
namespace C1584.Geo.Structural
open Scan
def Witness (ts : Table) (ys : CList) :=
  ∃ t ∈ ts, ∀ r ∈ t, ∃ i ∈ List.range 8, ∀ (j : Nat) (x : Item), ys[j]? = some x →
    r.testBit j = true → x.2.testBit i = true
def Goal (zs : List Nat) (ts : Table) (xs : CList) :=
  ∀ ys, xs.Perm ys → ys.map tr = zs → Witness ts ys

theorem ins_perm (w : Nat) (l : List Nat) : (ins w l).Perm (w::l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [ins]
    split
    · rfl
    · exact (ih.cons a).trans (List.Perm.swap _ _ _)
theorem sort_perm (l : List Nat) : (sortRows l).Perm l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (ins_perm a (sortRows l)).trans (ih.cons _)

theorem readRow (i j : Nat) {cs : List Nat} {c : Nat} (h : cs[j]? = some c) :
    (encodeRow i cs).testBit j = c.testBit i := by
  induction cs generalizing j with
  | nil => simp at h
  | cons a cs ih =>
    change (2 * encodeRow i cs + if a.testBit i then 1 else 0).testBit j = _
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst a
      cases e : c.testBit i <;> simp [Nat.testBit_zero, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      convert ih (j := j) h using 2
      split <;> omega

theorem project_sound {ts : Table} {cs : List Nat} {ys : CList}
    (h : agrees ts (project cs) = true)
    (lift : ∀ i ∈ List.range 8, ∃ n ∈ List.range 8, ∀ (j : Nat) (x : Item), ys[j]? = some x →
      ∃ c : Nat, cs[j]? = some c ∧ (c.testBit i = true → x.2.testBit n = true)) :
    Witness ts ys := by
  obtain ⟨t,ht,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  have p := (sort_perm (project cs)).symm.trans (e ▸ sort_perm t : (sortRows (project cs)).Perm t)
  refine ⟨t,ht,fun r hr => ?_⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (p.mem_iff.mpr hr)
  obtain ⟨n,hn,u⟩ := lift i hi
  refine ⟨n,hn,fun j x hx v => ?_⟩
  obtain ⟨c,hc,b⟩ := u j x hx
  exact b ((readRow i j hc) ▸ v)

theorem assign_sound {α : Type} [BEq α] [LawfulBEq α]
    {ok : Nat → α → Bool} {done : List α → Bool}
    {zs : List Nat} {xs cs rev unused : List α}
    (pass : assign ok done zs xs rev = true)
    (perm : xs.Perm (cs ++ unused))
    (link : List.Forall₂ (fun z c => ok z c = true) zs cs) :
    done (rev.reverse ++ cs) = true := by
  induction link generalizing xs rev with
  | nil => simpa [assign] using pass
  | @cons z c zs cs head tail ih =>
    have mem : c ∈ xs := perm.mem_iff.mpr (by simp)
    rw [assign, List.all_eq_true] at pass
    have next := pass c mem
    simp only [head,Bool.not_true,Bool.false_or] at next
    have reduced : (xs.erase c).Perm (cs ++ unused) := by simpa using perm.erase c
    simpa using ih next reduced

theorem perm_lift {α β : Type} {R : α → β → Prop} {xs zs : List α} {ds : List β}
    (p : xs.Perm zs) (h : List.Forall₂ R xs ds) :
    ∃ es, ds.Perm es ∧ List.Forall₂ R zs es := by
  induction p generalizing ds with
  | nil => exact ⟨ds,.refl _,h⟩
  | cons a p ih =>
    cases h with
    | cons b f =>
      obtain ⟨es,pe,r⟩ := ih f
      exact ⟨_,pe.cons _,.cons b r⟩
  | swap a b l =>
    cases h with
    | cons x t => cases t with
      | cons y f => exact ⟨_,List.Perm.swap _ _ _,.cons y (.cons x f)⟩
  | trans _ _ i j =>
    obtain ⟨es,p,r⟩ := i h
    obtain ⟨fs,q,s⟩ := j r
    exact ⟨fs,p.trans q,s⟩

theorem index_rel {α β : Type} {R : α → β → Prop} {xs : List α} {ds : List β}
    (h : List.Forall₂ R xs ds) {i : Nat} {x : α} (e : xs[i]? = some x) :
    ∃ d, ds[i]? = some d ∧ R x d := by
  induction h generalizing i with
  | nil => simp at e
  | cons a f ih =>
    cases i with
    | zero => simp at e; subst x; exact ⟨_,rfl,a⟩
    | succ i => exact ih (i:=i) e

def under (x d : Item) := tr x = tr d ∧ ∀ i ∈ List.range 8, d.2.testBit i = true → x.2.testBit i = true
theorem aligned_sound {zs : List Nat} {ts : Table} {xs ds : CList}
    (pass : aligned zs ts ds = true) (sub : List.Forall₂ under xs ds) :
    Goal zs ts xs := by
  intro ys p hy
  obtain ⟨es,q,r⟩ := perm_lift p sub
  have eq : List.Forall₂ (fun z d => (z == tr d) = true) zs es := by
    rw [← hy]
    clear hy p q pass sub
    induction r with
    | nil => exact .nil
    | cons a _ ih => exact .cons (beq_iff_eq.mpr a.1) ih
  unfold aligned at pass
  have ok := assign_sound (unused := []) pass (by simpa using q) eq
  refine project_sound (cs := es.map Prod.snd) ok ?_
  intro i hi
  refine ⟨i,hi,fun j x hx => ?_⟩
  obtain ⟨d,hd,b⟩ := index_rel r hx
  exact ⟨d.2,by simp [hd],b.2 i hi⟩
end C1584.Geo.Structural
