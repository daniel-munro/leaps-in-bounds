module
public import LeapsInBounds.Proofs.BookRamsey717.Check1_2
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey717
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
theorem w1_3 : packedOk 5 116 49 b1 ((reps5.drop 327).take 109) = true := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey717
