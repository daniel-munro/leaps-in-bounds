module
public import LeapsInBounds.Proofs.BookRamsey717.Data
public import LeapsInBounds.Proofs.BookRamseyClasses.Cover5
public import LeapsInBounds.Proofs.BookRamsey717.SixCases
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey717
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
def b0 : List Case := [cmax_16,cmax_17,cmax_18,cmax_19,cmax_20,cmax_23,cmax_24,cmax_25,cmax_26,cmax_27,cmax_28,cmax_29,cmax_30,cmin_21_10,cmin_21_11,cmin_21_12,cmin_21_13,cmin_21_14,cmin_21_15,cmin_21_16,cmin_21_17,cmin_21_18,cmin_21_19,cmin_22_10,cmin_22_11,cmin_22_12,cmin_22_13,cmin_22_14,cmin_22_15,cmin_22_16,cmin_22_9]
theorem omax_16 : caseOk 5 95 48 cmax_16 = true := by decide +kernel
theorem omax_17 : caseOk 5 95 48 cmax_17 = true := by decide +kernel
theorem omax_18 : caseOk 5 95 48 cmax_18 = true := by decide +kernel
theorem omax_19 : caseOk 5 95 48 cmax_19 = true := by decide +kernel
theorem omax_20 : caseOk 5 95 48 cmax_20 = true := by decide +kernel
theorem omax_23 : caseOk 5 95 48 cmax_23 = true := by decide +kernel
theorem omax_24 : caseOk 5 95 48 cmax_24 = true := by decide +kernel
theorem omax_25 : caseOk 5 95 48 cmax_25 = true := by decide +kernel
theorem omax_26 : caseOk 5 95 48 cmax_26 = true := by decide +kernel
theorem omax_27 : caseOk 5 95 48 cmax_27 = true := by decide +kernel
theorem omax_28 : caseOk 5 95 48 cmax_28 = true := by decide +kernel
theorem omax_29 : caseOk 5 95 48 cmax_29 = true := by decide +kernel
theorem omax_30 : caseOk 5 95 48 cmax_30 = true := by decide +kernel
theorem omin_21_10 : caseOk 5 95 48 cmin_21_10 = true := by decide +kernel
theorem omin_21_11 : caseOk 5 95 48 cmin_21_11 = true := by decide +kernel
theorem omin_21_12 : caseOk 5 95 48 cmin_21_12 = true := by decide +kernel
theorem omin_21_13 : caseOk 5 95 48 cmin_21_13 = true := by decide +kernel
theorem omin_21_14 : caseOk 5 95 48 cmin_21_14 = true := by decide +kernel
theorem omin_21_15 : caseOk 5 95 48 cmin_21_15 = true := by decide +kernel
theorem omin_21_16 : caseOk 5 95 48 cmin_21_16 = true := by decide +kernel
theorem omin_21_17 : caseOk 5 95 48 cmin_21_17 = true := by decide +kernel
theorem omin_21_18 : caseOk 5 95 48 cmin_21_18 = true := by decide +kernel
theorem omin_21_19 : caseOk 5 95 48 cmin_21_19 = true := by decide +kernel
theorem omin_22_10 : caseOk 5 95 48 cmin_22_10 = true := by decide +kernel
theorem omin_22_11 : caseOk 5 95 48 cmin_22_11 = true := by decide +kernel
theorem omin_22_12 : caseOk 5 95 48 cmin_22_12 = true := by decide +kernel
theorem omin_22_13 : caseOk 5 95 48 cmin_22_13 = true := by decide +kernel
theorem omin_22_14 : caseOk 5 95 48 cmin_22_14 = true := by decide +kernel
theorem omin_22_15 : caseOk 5 95 48 cmin_22_15 = true := by decide +kernel
theorem omin_22_16 : caseOk 5 95 48 cmin_22_16 = true := by decide +kernel
theorem omin_22_9 : caseOk 5 95 48 cmin_22_9 = true := by decide +kernel
theorem ok0 : b0.all (caseOk 5 95 48) = true := by
  simp only [b0, List.all_cons, List.all_nil, Bool.and_self, omax_16, omax_17, omax_18, omax_19, omax_20, omax_23, omax_24, omax_25, omax_26, omax_27, omax_28, omax_29, omax_30, omin_21_10, omin_21_11, omin_21_12, omin_21_13, omin_21_14, omin_21_15, omin_21_16, omin_21_17, omin_21_18, omin_21_19, omin_22_10, omin_22_11, omin_22_12, omin_22_13, omin_22_14, omin_22_15, omin_22_16, omin_22_9]
end LeapsInBounds.Proofs.BookRamsey717
