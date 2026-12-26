module
public import LeapsInBounds.Proofs.BookRamsey717.SixW24
@[expose] public section
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted LeapsInBounds.Proofs.BookRamsey717
set_option maxRecDepth 9999 in
theorem LeapsInBounds.Proofs.BookRamsey717.w6_25 : chkS sixL 49 sixOff sixS ((reps6.drop 1600).take 64) = true := by decide +kernel
