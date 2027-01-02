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

def nb22 : Pattern := unpack 494719982092523355917273155827320833403605415991552317537888307436637392000

def witness22_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 0 0) (.leaf 10 1 1))
          (.add (.leaf 1 2 2) (.add (.leaf 1 3 3) (.leaf 9 7 7))))
         (.add
          (.add (.leaf 7 8 8) (.leaf 11 9 9))
          (.add (.leaf 8 0 1) (.add (.leaf 1 0 4) (.leaf 1 0 5)))))
        (.add
         (.add
          (.add (.leaf 4 0 6) (.leaf 8 0 7))
          (.add (.leaf 3 0 8) (.add (.leaf 1 0 9) (.leaf 6 0 10))))
         (.add
          (.add (.leaf 12 0 11) (.add (.leaf 1 0 12) (.leaf 1 0 14)))
          (.add (.leaf 2 1 2) (.add (.leaf 2 1 3) (.leaf 3 1 6))))))
       (.add
        (.add
         (.add
          (.add (.leaf 6 1 7) (.leaf 9 1 8))
          (.add (.leaf 5 1 9) (.add (.leaf 1 1 10) (.leaf 11 1 11))))
         (.add
          (.add (.leaf 3 1 13) (.add (.leaf 3 1 15) (.leaf 2 2 3)))
          (.add (.leaf 1 2 4) (.add (.leaf 2 2 5) (.leaf 1 2 6)))))
        (.add
         (.add
          (.add (.leaf 5 2 8) (.leaf 5 2 9))
          (.add (.leaf 3 2 12) (.add (.leaf 7 2 13) (.leaf 1 2 15))))
         (.add
          (.add (.leaf 2 3 4) (.add (.leaf 1 3 5) (.leaf 1 3 6)))
          (.add (.leaf 5 3 8) (.add (.leaf 5 3 9) (.leaf 1 3 13)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 3 3 14) (.leaf 7 3 15))
          (.add (.leaf 1 4 5) (.add (.leaf 1 4 6) (.leaf 1 4 8))))
         (.add
          (.add (.leaf 1 4 9) (.leaf 4 4 10))
          (.add (.leaf 3 4 12) (.add (.leaf 4 4 15) (.leaf 1 5 6)))))
        (.add
         (.add
          (.add (.leaf 1 5 8) (.leaf 1 5 9))
          (.add (.leaf 4 5 10) (.add (.leaf 4 5 13) (.leaf 3 5 14))))
         (.add
          (.add (.leaf 2 6 7) (.add (.leaf 7 6 11) (.leaf 5 6 12)))
          (.add (.leaf 5 6 14) (.add (.leaf 3 7 8) (.leaf 1 7 9))))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 7 10) (.leaf 8 7 11))
          (.add (.leaf 6 8 9) (.add (.leaf 5 8 11) (.leaf 6 8 13))))
         (.add
          (.add (.leaf 6 8 15) (.add (.leaf 1 9 11) (.leaf 1 9 12)))
          (.add (.leaf 4 9 13) (.add (.leaf 1 9 14) (.leaf 4 9 15)))))
        (.add
         (.add
          (.add (.leaf 3 10 11) (.leaf 1 10 12))
          (.add (.leaf 1 10 13) (.add (.leaf 1 10 14) (.leaf 1 10 15))))
         (.add
          (.add (.leaf 2 11 12) (.add (.leaf 2 11 14) (.leaf 1 12 13)))
          (.add (.leaf 2 12 14) (.add (.leaf 2 13 15) (.leaf 1 14 15))))))))

theorem ok22_0 : Cert.ok nb22 none 66 witness22_0 = true := by
  decide +kernel

theorem impossible22 : RuledOut nb22 := rule ok22_0

def nb23 : Pattern := unpack 67152266560468769713835466204140578233149765970898575566296767690390374016

def witness23_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 12 7 7) (.leaf 12 8 8))
          (.add (.leaf 1 0 1) (.add (.leaf 3 0 2) (.leaf 3 0 3))))
         (.add
          (.add (.leaf 3 0 4) (.add (.leaf 3 0 5) (.leaf 1 0 6)))
          (.add (.leaf 16 0 7) (.add (.leaf 5 0 8) (.leaf 11 0 9)))))
        (.add
         (.add
          (.add (.leaf 11 0 10) (.leaf 10 0 14))
          (.add (.leaf 3 1 2) (.add (.leaf 3 1 3) (.leaf 3 1 4))))
         (.add
          (.add (.leaf 3 1 5) (.add (.leaf 1 1 6) (.leaf 5 1 7)))
          (.add (.leaf 16 1 8) (.add (.leaf 11 1 12) (.leaf 10 1 14))))))
       (.add
        (.add
         (.add
          (.add (.leaf 11 1 15) (.leaf 2 2 3))
          (.add (.leaf 2 2 5) (.add (.leaf 1 2 7) (.leaf 1 2 8))))
         (.add
          (.add (.leaf 6 2 9) (.add (.leaf 3 2 11) (.leaf 6 2 15)))
          (.add (.leaf 2 3 4) (.add (.leaf 1 3 7) (.leaf 1 3 8)))))
        (.add
         (.add
          (.add (.leaf 6 3 9) (.leaf 6 3 12))
          (.add (.leaf 3 3 13) (.add (.leaf 2 4 5) (.leaf 1 4 7))))
         (.add
          (.add (.leaf 1 4 8) (.add (.leaf 6 4 10) (.leaf 3 4 11)))
          (.add (.leaf 6 4 12) (.add (.leaf 1 5 7) (.leaf 1 5 8)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 6 5 10) (.leaf 3 5 13))
          (.add (.leaf 6 5 15) (.add (.leaf 7 6 7) (.leaf 7 6 8))))
         (.add
          (.add (.leaf 5 6 11) (.add (.leaf 5 6 13) (.leaf 11 6 14)))
          (.add (.leaf 14 7 8) (.add (.leaf 7 7 9) (.leaf 7 7 10)))))
        (.add
         (.add
          (.add (.leaf 1 7 11) (.leaf 1 7 12))
          (.add (.leaf 1 7 13) (.add (.leaf 18 7 14) (.leaf 1 7 15))))
         (.add
          (.add (.leaf 1 8 9) (.add (.leaf 1 8 10) (.leaf 1 8 11)))
          (.add (.leaf 7 8 12) (.add (.leaf 1 8 13) (.leaf 18 8 14))))))
       (.add
        (.add
         (.add
          (.add (.leaf 7 8 15) (.leaf 3 9 10))
          (.add (.leaf 1 9 11) (.add (.leaf 1 9 12) (.leaf 1 9 13))))
         (.add
          (.add (.leaf 3 9 14) (.add (.leaf 1 9 15) (.leaf 1 10 11)))
          (.add (.leaf 1 10 12) (.add (.leaf 1 10 13) (.leaf 3 10 14)))))
        (.add
         (.add
          (.add (.leaf 1 10 15) (.leaf 1 11 12))
          (.add (.leaf 1 11 13) (.add (.leaf 3 11 14) (.leaf 1 11 15))))
         (.add
          (.add (.leaf 1 12 13) (.add (.leaf 3 12 14) (.leaf 3 12 15)))
          (.add (.leaf 3 13 14) (.add (.leaf 1 13 15) (.leaf 3 14 15))))))))

theorem ok23_0 : Cert.ok nb23 none 79 witness23_0 = true := by
  decide +kernel

theorem impossible23 : RuledOut nb23 := rule ok23_0

def nb24 : Pattern := unpack 515931421014178389427993031392853031625929941088876558788321066997321303680

def witness24_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 0 0) (.leaf 8 1 1))
          (.add (.leaf 8 7 7) (.leaf 2 12 12)))
         (.add
          (.add (.leaf 2 0 1) (.leaf 1 0 2))
          (.add (.leaf 2 0 3) (.add (.leaf 2 0 4) (.leaf 1 0 5)))))
        (.add
         (.add
          (.add (.leaf 7 0 7) (.leaf 3 0 8))
          (.add (.leaf 5 0 9) (.leaf 5 0 10)))
         (.add
          (.add (.leaf 2 0 12) (.leaf 4 0 14))
          (.add (.leaf 3 1 3) (.add (.leaf 3 1 4) (.leaf 2 1 6))))))
       (.add
        (.add
         (.add
          (.add (.leaf 6 1 7) (.leaf 11 1 8))
          (.add (.leaf 7 1 12) (.leaf 9 1 14)))
         (.add
          (.add (.leaf 3 1 15) (.leaf 1 2 3))
          (.add (.leaf 1 2 4) (.add (.leaf 1 2 5) (.leaf 1 2 8)))))
        (.add
         (.add
          (.add (.leaf 2 2 9) (.leaf 2 2 11))
          (.add (.leaf 2 2 15) (.add (.leaf 1 3 4) (.leaf 1 3 5))))
         (.add
          (.add (.leaf 1 3 8) (.leaf 4 3 9))
          (.add (.leaf 5 3 12) (.add (.leaf 2 3 13) (.leaf 1 4 5)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 4 8) (.leaf 4 4 10))
          (.add (.leaf 2 4 11) (.leaf 5 4 12)))
         (.add
          (.add (.leaf 1 5 8) (.leaf 2 5 10))
          (.add (.leaf 2 5 13) (.add (.leaf 2 5 15) (.leaf 3 6 7)))))
        (.add
         (.add
          (.add (.leaf 3 6 8) (.leaf 2 6 11))
          (.add (.leaf 2 6 13) (.add (.leaf 6 6 14) (.leaf 9 7 8))))
         (.add
          (.add (.leaf 3 7 9) (.leaf 3 7 10))
          (.add (.leaf 2 7 12) (.add (.leaf 11 7 14) (.leaf 2 7 15))))))
       (.add
        (.add
         (.add
          (.add (.leaf 4 8 12) (.leaf 13 8 14))
          (.add (.leaf 6 8 15) (.leaf 1 9 10)))
         (.add
          (.add (.leaf 1 9 11) (.leaf 2 9 12))
          (.add (.leaf 1 9 13) (.add (.leaf 1 9 14) (.leaf 1 10 11)))))
        (.add
         (.add
          (.add (.leaf 2 10 12) (.leaf 1 10 13))
          (.add (.leaf 1 10 14) (.add (.leaf 1 11 12) (.leaf 1 11 13))))
         (.add
          (.add (.leaf 1 11 14) (.leaf 1 12 13))
          (.add (.leaf 3 12 14) (.add (.leaf 1 13 14) (.leaf 3 14 15))))))))

theorem ok24_0 : Cert.ok nb24 none 49 witness24_0 = true := by
  decide +kernel

theorem impossible24 : RuledOut nb24 := rule ok24_0

def nb25 : Pattern := unpack 19443513621915931225901767755095235830599938142603375561562371465072903296

def witness25_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 5 0 0) (.leaf 5 1 1))
          (.add (.leaf 18 7 7) (.add (.leaf 18 8 8) (.leaf 5 13 13))))
         (.add
          (.add (.leaf 5 14 14) (.add (.leaf 12 0 1) (.leaf 1 0 2)))
          (.add (.leaf 4 0 3) (.add (.leaf 2 0 4) (.leaf 1 0 5)))))
        (.add
         (.add
          (.add (.leaf 13 0 7) (.leaf 7 0 8))
          (.add (.leaf 7 0 10) (.add (.leaf 1 0 11) (.leaf 5 0 13))))
         (.add
          (.add (.leaf 2 0 14) (.add (.leaf 15 0 15) (.leaf 1 1 2)))
          (.add (.leaf 4 1 3) (.add (.leaf 2 1 4) (.leaf 1 1 6))))))
       (.add
        (.add
         (.add
          (.add (.leaf 7 1 7) (.leaf 13 1 8))
          (.add (.leaf 1 1 10) (.add (.leaf 7 1 11) (.leaf 2 1 13))))
         (.add
          (.add (.leaf 5 1 14) (.add (.leaf 15 1 15) (.leaf 1 2 4)))
          (.add (.leaf 1 2 5) (.add (.leaf 1 2 6) (.leaf 2 2 9)))))
        (.add
         (.add
          (.add (.leaf 3 2 10) (.leaf 3 2 11))
          (.add (.leaf 1 3 4) (.add (.leaf 1 3 7) (.leaf 1 3 8))))
         (.add
          (.add (.leaf 5 3 9) (.add (.leaf 2 3 12) (.leaf 6 3 15)))
          (.add (.leaf 2 4 5) (.add (.leaf 2 4 6) (.leaf 8 4 7)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 8 4 8) (.leaf 6 4 9))
          (.add (.leaf 15 4 13) (.add (.leaf 15 4 14) (.leaf 1 5 7))))
         (.add
          (.add (.leaf 5 5 8) (.add (.leaf 4 5 10) (.leaf 3 5 12)))
          (.add (.leaf 1 5 13) (.add (.leaf 7 5 14) (.leaf 5 6 7)))))
        (.add
         (.add
          (.add (.leaf 1 6 8) (.leaf 4 6 11))
          (.add (.leaf 3 6 12) (.add (.leaf 7 6 13) (.leaf 1 6 14))))
         (.add
          (.add (.leaf 8 7 8) (.add (.leaf 1 7 9) (.leaf 5 7 10)))
          (.add (.leaf 1 7 11) (.add (.leaf 13 7 13) (.leaf 7 7 14))))))
       (.add
        (.add
         (.add
          (.add (.leaf 8 7 15) (.leaf 1 8 9))
          (.add (.leaf 1 8 10) (.add (.leaf 5 8 11) (.leaf 7 8 13))))
         (.add
          (.add (.leaf 13 8 14) (.add (.leaf 8 8 15) (.leaf 4 9 13)))
          (.add (.leaf 4 9 14) (.add (.leaf 1 9 15) (.leaf 1 10 12)))))
        (.add
         (.add
          (.add (.leaf 1 10 14) (.leaf 2 10 15))
          (.add (.leaf 1 11 12) (.add (.leaf 1 11 13) (.leaf 2 11 15))))
         (.add
          (.add (.leaf 1 12 13) (.add (.leaf 1 12 14) (.leaf 1 12 15)))
          (.add (.leaf 12 13 14) (.add (.leaf 2 13 15) (.leaf 2 14 15))))))))

theorem ok25_0 : Cert.ok nb25 none 95 witness25_0 = true := by
  decide +kernel

theorem impossible25 : RuledOut nb25 := rule ok25_0

def nb26 : Pattern := unpack 1583101009077302274113793950818149234851746689693445455481338389034927399040

def witness26_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 9 0 0) (.leaf 1 5 5))
          (.add (.leaf 9 6 6) (.add (.leaf 2 7 7) (.leaf 2 14 14))))
         (.add
          (.add (.leaf 1 15 15) (.add (.leaf 3 0 1) (.leaf 3 0 4)))
          (.add (.leaf 1 0 5) (.add (.leaf 4 0 6) (.leaf 8 0 7)))))
        (.add
         (.add
          (.add (.leaf 2 0 8) (.leaf 2 0 9))
          (.add (.leaf 1 0 11) (.add (.leaf 7 0 13) (.leaf 6 0 14))))
         (.add
          (.add (.leaf 5 0 15) (.add (.leaf 1 1 2) (.leaf 1 1 3)))
          (.add (.leaf 2 1 4) (.add (.leaf 1 1 5) (.leaf 1 1 7))))))
       (.add
        (.add
         (.add
          (.add (.leaf 4 1 8) (.leaf 4 1 10))
          (.add (.leaf 6 1 13) (.add (.leaf 1 1 15) (.leaf 2 2 3))))
         (.add
          (.add (.leaf 1 2 4) (.add (.leaf 1 2 5) (.leaf 3 2 6)))
          (.add (.leaf 4 2 8) (.add (.leaf 6 2 11) (.leaf 4 2 12)))))
        (.add
         (.add
          (.add (.leaf 1 2 14) (.add (.leaf 1 2 15) (.leaf 1 3 4)))
          (.add (.leaf 1 3 5) (.add (.leaf 3 3 6) (.leaf 4 3 9))))
         (.add
          (.add (.leaf 4 3 10) (.add (.leaf 6 3 11) (.leaf 1 3 14)))
          (.add (.leaf 1 3 15) (.add (.leaf 1 4 5) (.leaf 1 4 7)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 4 4 9) (.leaf 4 4 12))
          (.add (.leaf 6 4 13) (.add (.leaf 1 4 15) (.leaf 5 5 6))))
         (.add
          (.add (.leaf 2 5 7) (.add (.leaf 5 5 10) (.leaf 2 5 11)))
          (.add (.leaf 5 5 12) (.add (.leaf 6 5 14) (.leaf 6 6 7)))))
        (.add
         (.add
          (.add (.leaf 2 6 10) (.leaf 6 6 11))
          (.add (.leaf 2 6 12) (.add (.leaf 1 6 13) (.leaf 8 6 14))))
         (.add
          (.add (.leaf 1 6 15) (.add (.leaf 2 7 8) (.leaf 2 7 9)))
          (.add (.leaf 1 7 11) (.add (.leaf 4 7 13) (.leaf 7 7 14))))))
       (.add
        (.add
         (.add
          (.add (.leaf 7 7 15) (.leaf 1 8 9))
          (.add (.leaf 1 8 10) (.add (.leaf 1 8 11) (.leaf 1 8 12))))
         (.add
          (.add (.leaf 2 8 13) (.add (.leaf 5 8 15) (.leaf 1 9 10)))
          (.add (.leaf 1 9 11) (.add (.leaf 1 9 12) (.leaf 2 9 13)))))
        (.add
         (.add
          (.add (.leaf 5 9 15) (.add (.leaf 2 10 11) (.leaf 1 10 12)))
          (.add (.leaf 1 10 13) (.add (.leaf 2 10 14) (.leaf 2 11 12))))
         (.add
          (.add (.leaf 3 11 14) (.add (.leaf 1 12 13) (.leaf 2 12 14)))
          (.add (.leaf 1 13 14) (.add (.leaf 2 13 15) (.leaf 2 14 15))))))))

theorem ok26_0 : Cert.ok nb26 none 55 witness26_0 = true := by
  decide +kernel

theorem impossible26 : RuledOut nb26 := rule ok26_0

end LeapsInBounds.Proofs.BookRamsey418
