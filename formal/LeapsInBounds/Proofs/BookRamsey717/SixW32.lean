module
public import LeapsInBounds.Proofs.BookRamsey717.SixW31
@[expose] public section
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted LeapsInBounds.Proofs.BookRamsey717
set_option maxRecDepth 9999 in
theorem LeapsInBounds.Proofs.BookRamsey717.w6_32 : chkS sixL 49 sixOff sixS ((reps6.drop 2048).take 64) = true := by decide +kernel
