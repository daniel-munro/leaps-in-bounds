module
public import LeapsInBounds.Proofs.BookRamsey717.SixW7
@[expose] public section
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted LeapsInBounds.Proofs.BookRamsey717
set_option maxRecDepth 9999 in
theorem LeapsInBounds.Proofs.BookRamsey717.w6_8 : chkS sixL 49 sixOff sixS ((reps6.drop 512).take 64) = true := by decide +kernel
