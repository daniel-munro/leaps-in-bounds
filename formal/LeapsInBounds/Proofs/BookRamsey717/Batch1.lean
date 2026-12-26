module
public import LeapsInBounds.Proofs.BookRamsey717.Cases0
public import LeapsInBounds.Proofs.BookRamseyClasses.Cover5
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey717
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
def b1 : List Case := [cu21_3,cu21_5,cu21_7_47]
theorem ou21_3 : caseOk 5 116 49 cu21_3 = true := by decide +kernel
theorem ou21_5 : caseOk 5 116 49 cu21_5 = true := by decide +kernel
theorem ou21_7_47 : caseOk 5 116 49 cu21_7_47 = true := by decide +kernel
theorem ok1 : b1.all (caseOk 5 116 49) = true := by
  simp only [b1, List.all_cons, List.all_nil, Bool.and_self, ou21_3, ou21_5, ou21_7_47]
end LeapsInBounds.Proofs.BookRamsey717
