module
public import LeapsInBounds.Proofs.BookRamsey717.SixW6
@[expose] public section
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted LeapsInBounds.Proofs.BookRamsey717
set_option maxRecDepth 9999 in
theorem LeapsInBounds.Proofs.BookRamsey717.w6_7 : chkS sixL 49 sixOff sixS ((reps6.drop 448).take 64) = true := by decide +kernel
