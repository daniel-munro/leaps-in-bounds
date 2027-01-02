module

public import LeapsInBounds.Proofs.BookRamsey418.Dual

@[expose] public section

/-!
# Integer multipliers for the exterior inequalities

Each leaf gives a multiplier followed by a pair of labels. Repeated labels
use the corresponding vertex inequality. The kernel checks every mask.
-/

namespace LeapsInBounds.Proofs.BookRamsey418

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def nb12 : Pattern := unpack 176696784570146680346404433047618551870996150657991899295385685461536081664

def witness12_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 21 7 7) (.leaf 4 0 1))
          (.add (.leaf 2 0 2) (.add (.leaf 2 0 3) (.leaf 2 0 4))))
         (.add
          (.add (.leaf 2 0 5) (.add (.leaf 6 0 7) (.leaf 14 0 8)))
          (.add (.leaf 11 0 9) (.add (.leaf 11 0 10) (.leaf 9 0 14)))))
        (.add
         (.add
          (.add (.leaf 2 1 2) (.leaf 2 1 3))
          (.add (.leaf 2 1 4) (.add (.leaf 2 1 5) (.leaf 6 1 7))))
         (.add
          (.add (.leaf 14 1 8) (.add (.leaf 11 1 11) (.leaf 11 1 12)))
          (.add (.leaf 9 1 14) (.add (.leaf 2 2 3) (.leaf 2 2 4))))))
       (.add
        (.add
         (.add
          (.add (.leaf 5 2 5) (.leaf 5 2 6))
          (.add (.leaf 8 2 9) (.add (.leaf 1 2 10) (.leaf 8 2 11))))
         (.add
          (.add (.leaf 1 2 12) (.add (.leaf 1 2 14) (.leaf 11 2 15)))
          (.add (.leaf 5 3 4) (.add (.leaf 2 3 5) (.leaf 5 3 6)))))
        (.add
         (.add
          (.add (.leaf 8 3 9) (.leaf 1 3 10))
          (.add (.leaf 1 3 11) (.add (.leaf 8 3 12) (.leaf 11 3 13))))
         (.add
          (.add (.leaf 1 3 14) (.add (.leaf 2 4 5) (.leaf 5 4 6)))
          (.add (.leaf 1 4 9) (.add (.leaf 8 4 10) (.leaf 8 4 11)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 4 12) (.leaf 11 4 13))
          (.add (.leaf 1 4 14) (.add (.leaf 5 5 6) (.leaf 1 5 9))))
         (.add
          (.add (.leaf 8 5 10) (.add (.leaf 1 5 11) (.leaf 8 5 12)))
          (.add (.leaf 1 5 14) (.add (.leaf 11 5 15) (.leaf 14 6 7)))))
        (.add
         (.add
          (.add (.leaf 3 6 8) (.leaf 14 6 13))
          (.add (.leaf 18 6 14) (.add (.leaf 14 6 15) (.leaf 14 7 8))))
         (.add
          (.add (.leaf 6 7 13) (.add (.leaf 20 7 14) (.leaf 6 7 15)))
          (.add (.leaf 5 8 9) (.add (.leaf 5 8 10) (.leaf 5 8 11))))))
       (.add
        (.add
         (.add
          (.add (.leaf 5 8 12) (.leaf 18 8 14))
          (.add (.leaf 5 9 10) (.add (.leaf 2 9 11) (.leaf 2 9 12))))
         (.add
          (.add (.leaf 2 9 13) (.add (.leaf 1 9 14) (.leaf 2 9 15)))
          (.add (.leaf 2 10 11) (.add (.leaf 2 10 12) (.leaf 2 10 13)))))
        (.add
         (.add
          (.add (.leaf 1 10 14) (.add (.leaf 2 10 15) (.leaf 5 11 12)))
          (.add (.leaf 2 11 13) (.add (.leaf 1 11 14) (.leaf 2 11 15))))
         (.add
          (.add (.leaf 2 12 13) (.add (.leaf 1 12 14) (.leaf 2 12 15)))
          (.add (.leaf 9 13 14) (.add (.leaf 4 13 15) (.leaf 9 14 15))))))))

theorem ok12_0 : Cert.ok nb12 none 98 witness12_0 = true := by
  decide +kernel

theorem impossible12 : RuledOut nb12 := rule ok12_0

def nb13 : Pattern := unpack 243830502628892869155997587556745143694354643740861076603237337003940911360

def witness13_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 7 6 6) (.leaf 7 8 8))
          (.add (.leaf 4 0 1) (.leaf 1 0 2)))
         (.add
          (.add (.leaf 5 0 3) (.leaf 2 0 5))
          (.add (.leaf 2 0 7) (.add (.leaf 8 0 8) (.leaf 6 0 11)))))
        (.add
         (.add
          (.add (.leaf 9 0 12) (.leaf 2 0 15))
          (.add (.leaf 4 1 3) (.add (.leaf 2 1 4) (.leaf 2 1 5))))
         (.add
          (.add (.leaf 1 1 7) (.leaf 8 1 8))
          (.add (.leaf 2 1 12) (.add (.leaf 6 1 13) (.leaf 8 1 15))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 2 3) (.leaf 3 2 4))
          (.add (.leaf 1 2 5) (.add (.leaf 5 2 6) (.leaf 1 2 7))))
         (.add
          (.add (.leaf 9 2 9) (.leaf 8 2 10))
          (.add (.leaf 5 2 11) (.add (.leaf 2 2 14) (.leaf 2 3 4)))))
        (.add
         (.add
          (.add (.leaf 1 3 5) (.leaf 1 3 7))
          (.add (.leaf 3 3 8) (.add (.leaf 6 3 9) (.leaf 9 3 12))))
         (.add
          (.add (.leaf 9 3 15) (.leaf 1 4 5))
          (.add (.leaf 5 4 6) (.add (.leaf 1 4 7) (.leaf 9 4 9)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 4 10) (.leaf 5 4 13))
          (.add (.leaf 9 4 14) (.add (.leaf 3 5 6) (.leaf 2 5 8))))
         (.add
          (.add (.leaf 6 5 10) (.leaf 5 5 12))
          (.add (.leaf 6 5 13) (.add (.leaf 3 6 7) (.leaf 3 6 9)))))
        (.add
         (.add
          (.add (.leaf 8 6 10) (.leaf 2 6 11))
          (.add (.leaf 2 6 13) (.add (.leaf 8 6 14) (.leaf 2 7 8))))
         (.add
          (.add (.leaf 6 7 11) (.leaf 6 7 14))
          (.add (.leaf 5 7 15) (.add (.leaf 3 8 11) (.leaf 5 8 12))))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 8 13) (.leaf 5 8 15))
          (.add (.leaf 4 9 10) (.add (.leaf 1 9 11) (.leaf 2 9 12))))
         (.add
          (.add (.leaf 1 9 13) (.leaf 5 9 14))
          (.add (.leaf 1 9 15) (.add (.leaf 1 10 11) (.leaf 2 10 12)))))
        (.add
         (.add
          (.add (.leaf 2 10 13) (.leaf 4 10 14))
          (.add (.leaf 1 11 12) (.add (.leaf 2 11 14) (.leaf 1 11 15))))
         (.add
          (.add (.leaf 1 12 13) (.leaf 3 12 15))
          (.add (.leaf 2 13 14) (.add (.leaf 1 13 15) (.leaf 1 14 15))))))))

theorem ok13_0 : Cert.ok nb13 none 57 witness13_0 = true := by
  decide +kernel

theorem impossible13 : RuledOut nb13 := rule ok13_0

def nb14 : Pattern := unpack 243827105727446201731001449840725708428911010502502708325640657716096538880

def witness14_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 7 6 6) (.leaf 7 8 8))
          (.add (.leaf 3 0 1) (.leaf 1 0 3)))
         (.add
          (.add (.leaf 1 0 6) (.leaf 1 0 7))
          (.add (.leaf 5 0 8) (.add (.leaf 3 0 11) (.leaf 3 0 12)))))
        (.add
         (.add
          (.add (.leaf 2 0 14) (.leaf 1 0 15))
          (.add (.leaf 2 1 3) (.add (.leaf 3 1 4) (.leaf 6 1 6))))
         (.add
          (.add (.leaf 2 1 7) (.leaf 9 1 8))
          (.add (.leaf 2 1 10) (.add (.leaf 1 1 11) (.leaf 1 1 12))))))
       (.add
        (.add
         (.add
          (.add (.leaf 10 1 14) (.leaf 8 1 15))
          (.add (.leaf 1 2 3) (.add (.leaf 1 2 4) (.leaf 1 2 5))))
         (.add
          (.add (.leaf 2 2 6) (.leaf 1 2 7))
          (.add (.leaf 3 2 9) (.add (.leaf 3 2 10) (.leaf 2 2 11)))))
        (.add
         (.add
          (.add (.leaf 1 2 14) (.leaf 1 3 5))
          (.add (.leaf 1 3 7) (.add (.leaf 1 3 8) (.leaf 2 3 9))))
         (.add
          (.add (.leaf 3 3 12) (.leaf 4 3 15))
          (.add (.leaf 1 4 5) (.add (.leaf 4 4 6) (.leaf 2 4 8)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 4 4 9) (.leaf 1 4 10))
          (.add (.leaf 4 4 13) (.leaf 8 4 14)))
         (.add
          (.add (.leaf 2 5 6) (.leaf 1 5 7))
          (.add (.leaf 3 5 10) (.add (.leaf 2 5 12) (.leaf 3 5 13)))))
        (.add
         (.add
          (.add (.leaf 1 5 14) (.leaf 4 6 8))
          (.add (.leaf 1 6 9) (.add (.leaf 5 6 10) (.leaf 1 6 13))))
         (.add
          (.add (.leaf 9 6 14) (.leaf 2 6 15))
          (.add (.leaf 1 7 8) (.add (.leaf 3 7 11) (.leaf 2 7 13))))))
       (.add
        (.add
         (.add
          (.add (.leaf 4 7 15) (.leaf 1 8 10))
          (.add (.leaf 2 8 11) (.add (.leaf 2 8 12) (.leaf 6 8 14))))
         (.add
          (.add (.leaf 4 8 15) (.leaf 1 9 10))
          (.add (.leaf 1 9 11) (.add (.leaf 1 9 12) (.leaf 1 9 13)))))
        (.add
         (.add
          (.add (.leaf 2 9 14) (.leaf 1 10 13))
          (.add (.leaf 3 10 14) (.add (.leaf 1 11 12) (.leaf 1 11 13))))
         (.add
          (.add (.leaf 1 11 15) (.leaf 1 12 13))
          (.add (.leaf 1 12 15) (.add (.leaf 2 13 14) (.leaf 3 14 15))))))))

theorem ok14_0 : Cert.ok nb14 none 42 witness14_0 = true := by
  decide +kernel

theorem impossible14 : RuledOut nb14 := rule ok14_0

def nb15 : Pattern := unpack 128981183811722705138103725393649980728786963823777579783044295537490692352

def witness15_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 8 1 1) (.leaf 8 8 8))
          (.add (.leaf 7 0 1) (.add (.leaf 3 0 2) (.leaf 3 0 3))))
         (.add
          (.add (.leaf 3 0 6) (.leaf 3 0 7))
          (.add (.leaf 10 0 8) (.add (.leaf 8 0 11) (.leaf 1 0 14)))))
        (.add
         (.add
          (.add (.leaf 8 0 15) (.leaf 1 1 2))
          (.add (.leaf 1 1 3) (.add (.leaf 5 1 4) (.leaf 5 1 5))))
         (.add
          (.add (.leaf 1 1 6) (.leaf 1 1 7))
          (.add (.leaf 10 1 8) (.add (.leaf 1 1 9) (.leaf 1 1 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 1 11) (.leaf 1 1 12))
          (.add (.leaf 1 1 13) (.add (.leaf 10 1 14) (.leaf 3 1 15))))
         (.add
          (.add (.leaf 1 2 4) (.leaf 1 2 5))
          (.add (.leaf 2 2 7) (.add (.leaf 1 2 8) (.leaf 3 2 9)))))
        (.add
         (.add
          (.add (.leaf 3 2 10) (.leaf 5 2 11))
          (.add (.leaf 1 3 4) (.add (.leaf 1 3 5) (.leaf 2 3 6))))
         (.add
          (.add (.leaf 1 3 8) (.add (.leaf 3 3 9) (.leaf 3 3 12)))
          (.add (.leaf 5 3 15) (.add (.leaf 2 4 5) (.leaf 1 4 6)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 4 7) (.leaf 3 4 8))
          (.add (.leaf 5 4 9) (.add (.leaf 5 4 13) (.leaf 8 4 14))))
         (.add
          (.add (.leaf 1 5 6) (.leaf 1 5 7))
          (.add (.leaf 3 5 8) (.add (.leaf 5 5 10) (.leaf 5 5 12)))))
        (.add
         (.add
          (.add (.leaf 8 5 14) (.leaf 1 6 8))
          (.add (.leaf 3 6 10) (.add (.leaf 3 6 13) (.leaf 5 6 15))))
         (.add
          (.add (.leaf 1 7 8) (.leaf 5 7 11))
          (.add (.leaf 3 7 12) (.add (.leaf 3 7 13) (.leaf 1 8 9))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 8 10) (.leaf 5 8 11))
          (.add (.leaf 1 8 12) (.add (.leaf 1 8 13) (.leaf 7 8 14))))
         (.add
          (.add (.leaf 5 8 15) (.leaf 1 9 11))
          (.add (.leaf 2 9 13) (.add (.leaf 3 9 14) (.leaf 1 9 15)))))
        (.add
         (.add
          (.add (.leaf 1 10 11) (.leaf 2 10 12))
          (.add (.leaf 3 10 14) (.add (.leaf 1 10 15) (.leaf 1 11 12))))
         (.add
          (.add (.leaf 1 11 13) (.add (.leaf 2 11 15) (.leaf 3 12 14)))
          (.add (.leaf 1 12 15) (.add (.leaf 3 13 14) (.leaf 1 13 15))))))))

theorem ok15_0 : Cert.ok nb15 none 51 witness15_0 = true := by
  decide +kernel

theorem impossible15 : RuledOut nb15 := rule ok15_0

end LeapsInBounds.Proofs.BookRamsey418
