module
public import LeapsInBounds.Proofs.QuinaryMore.Part00
public import LeapsInBounds.Proofs.QuinaryMore.Part01
public import LeapsInBounds.Proofs.QuinaryMore.Part02
public import LeapsInBounds.Proofs.QuinaryMore.Part03
public import LeapsInBounds.Proofs.QuinaryMore.Part04
public import LeapsInBounds.Proofs.QuinaryMore.Part05
public import LeapsInBounds.Proofs.QuinaryMore.Part06
public import LeapsInBounds.Proofs.QuinaryMore.Part07
public import LeapsInBounds.Proofs.QuinaryMore.Part08
public import LeapsInBounds.Proofs.QuinaryMore.Part09
public import LeapsInBounds.Proofs.QuinaryMore.Part10
public import LeapsInBounds.Proofs.QuinaryMore.Part11
public import LeapsInBounds.Proofs.QuinaryMore.Part12
public import LeapsInBounds.Proofs.QuinaryMore.Part13
public import LeapsInBounds.Proofs.QuinaryMore.Part14
public import LeapsInBounds.Proofs.QuinaryMore.Part15
public import LeapsInBounds.Proofs.QuinaryMore.Part16
public import LeapsInBounds.Proofs.QuinaryMore.Part17
public import LeapsInBounds.Proofs.QuinaryMore.Part18
public import LeapsInBounds.Proofs.QuinaryMore.Part19
public import LeapsInBounds.Proofs.QuinaryMore.Part20
public import LeapsInBounds.Proofs.QuinaryMore.Part21
public import LeapsInBounds.Proofs.QuinaryMore.Part22
public import LeapsInBounds.Proofs.QuinaryMore.Part23
public import LeapsInBounds.Proofs.QuinaryMore.Part24
public import LeapsInBounds.Proofs.QuinaryMore.Part25
public import LeapsInBounds.Proofs.QuinaryMore.Part26
public import LeapsInBounds.Proofs.QuinaryMore.Part27
public import LeapsInBounds.Proofs.QuinaryMore.Part28
public import LeapsInBounds.Proofs.QuinaryMore.Part29
public import LeapsInBounds.Proofs.QuinaryMore.Part30
public import LeapsInBounds.Proofs.QuinaryMore.Part31
public import LeapsInBounds.Proofs.QuinaryMore.Part32
public import LeapsInBounds.Proofs.QuinaryMore.Part33
public import LeapsInBounds.Proofs.QuinaryMore.Part34
public import LeapsInBounds.Proofs.QuinaryMore.Part35
public import LeapsInBounds.Proofs.QuinaryMore.Part36
public import LeapsInBounds.Proofs.QuinaryMore.Part37
public import LeapsInBounds.Proofs.QuinaryMore.Part38
public import LeapsInBounds.Proofs.QuinaryMore.Part39
public import LeapsInBounds.Proofs.QuinaryMore.Part40
public import LeapsInBounds.Proofs.QuinaryMore.Part41
public import LeapsInBounds.Proofs.QuinaryMore.Part42
public import LeapsInBounds.Proofs.QuinaryMore.Part43
public import LeapsInBounds.Proofs.QuinaryMore.Part44
public import LeapsInBounds.Proofs.QuinaryMore.Part45
public import LeapsInBounds.Proofs.QuinaryMore.Part46
public import LeapsInBounds.Proofs.QuinaryMore.Part47

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

abbrev Item := ℕ × ℕ × ℕ

inductive Run (f : Item → Bool) : List (List Item) → Prop
  | nil : Run f []
  | cons {a : List Item} {t} (h : a.all f = true)
      (more : Run f t) : Run f (a::t)

theorem Run.sound {f L} (h : Run f L) {x : Item} (m : x ∈ L.flatten) :
    f x = true := by
  induction h with
  | nil => simp at m
  | cons j _ ih =>
    simp only [List.flatten_cons,List.mem_append] at m
    exact m.elim (fun e => List.all_eq_true.mp j _ e) ih

def batch : List (List (ℕ × ℕ × ℕ)) := [rowsPart00, rowsPart01, rowsPart02, rowsPart03, rowsPart04, rowsPart05, rowsPart06, rowsPart07, rowsPart08, rowsPart09, rowsPart10, rowsPart11, rowsPart12, rowsPart13, rowsPart14, rowsPart15, rowsPart16, rowsPart17, rowsPart18, rowsPart19, rowsPart20, rowsPart21, rowsPart22, rowsPart23, rowsPart24, rowsPart25, rowsPart26, rowsPart27, rowsPart28, rowsPart29, rowsPart30, rowsPart31, rowsPart32, rowsPart33, rowsPart34, rowsPart35, rowsPart36, rowsPart37, rowsPart38, rowsPart39, rowsPart40, rowsPart41, rowsPart42, rowsPart43, rowsPart44, rowsPart45, rowsPart46, rowsPart47]
theorem batch_ok : Run (fun b => check b.1 b.2.1 b.2.2) batch :=
  .cons donePart00 (.cons donePart01 (.cons donePart02 (.cons donePart03 (.cons donePart04 (.cons donePart05 (.cons donePart06 (.cons donePart07 (.cons donePart08 (.cons donePart09 (.cons donePart10 (.cons donePart11 (.cons donePart12 (.cons donePart13 (.cons donePart14 (.cons donePart15 (.cons donePart16 (.cons donePart17 (.cons donePart18 (.cons donePart19 (.cons donePart20 (.cons donePart21 (.cons donePart22 (.cons donePart23 (.cons donePart24 (.cons donePart25 (.cons donePart26 (.cons donePart27 (.cons donePart28 (.cons donePart29 (.cons donePart30 (.cons donePart31 (.cons donePart32 (.cons donePart33 (.cons donePart34 (.cons donePart35 (.cons donePart36 (.cons donePart37 (.cons donePart38 (.cons donePart39 (.cons donePart40 (.cons donePart41 (.cons donePart42 (.cons donePart43 (.cons donePart44 (.cons donePart45 (.cons donePart46 (.cons donePart47 (.nil))))))))))))))))))))))))))))))))))))))))))))))))

end LeapsInBounds.Proofs.QuinaryMore
