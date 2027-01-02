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

def nb16 : Pattern := unpack 346306769680909866741709168224582455353058278804371281143815329197492012800

def witness16_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 0 1) (.leaf 1 0 2))
          (.add (.leaf 1 0 3) (.leaf 1 0 4)))
         (.add
          (.add (.leaf 1 0 5) (.leaf 1 0 6))
          (.add (.leaf 10 0 8) (.leaf 10 0 9))))
        (.add
         (.add
          (.add (.leaf 10 0 10) (.leaf 2 1 2))
          (.add (.leaf 2 1 3) (.leaf 2 1 4)))
         (.add
          (.add (.leaf 2 1 6) (.leaf 6 1 8))
          (.add (.leaf 3 1 11) (.leaf 1 1 12)))))
       (.add
        (.add
         (.add
          (.add (.leaf 6 1 13) (.leaf 2 2 3))
          (.add (.leaf 2 2 5) (.leaf 2 2 6)))
         (.add
          (.add (.leaf 6 2 8) (.leaf 6 2 12))
          (.add (.leaf 1 2 13) (.leaf 3 2 15))))
        (.add
         (.add
          (.add (.leaf 2 3 4) (.leaf 2 3 5))
          (.add (.leaf 6 3 9) (.leaf 3 3 11)))
         (.add
          (.add (.leaf 6 3 12) (.leaf 1 3 13))
          (.add (.leaf 2 4 5) (.add (.leaf 2 4 6) (.leaf 6 4 9)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 4 12) (.leaf 6 4 13))
          (.add (.leaf 3 4 14) (.leaf 2 5 6)))
         (.add
          (.add (.leaf 6 5 10) (.leaf 6 5 12))
          (.add (.leaf 1 5 13) (.leaf 3 5 14))))
        (.add
         (.add
          (.add (.leaf 6 6 10) (.leaf 1 6 12))
          (.add (.leaf 6 6 13) (.leaf 3 6 15)))
         (.add
          (.add (.leaf 4 8 9) (.leaf 4 8 10))
          (.add (.leaf 1 8 11) (.add (.leaf 2 8 12) (.leaf 2 8 13))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 8 15) (.leaf 4 9 10))
          (.add (.leaf 1 9 11) (.leaf 2 9 12)))
         (.add
          (.add (.leaf 2 9 13) (.leaf 1 9 14))
          (.add (.leaf 2 10 12) (.leaf 2 10 13))))
        (.add
         (.add
          (.add (.leaf 1 10 14) (.leaf 1 10 15))
          (.add (.leaf 1 11 12) (.leaf 1 11 13)))
         (.add
          (.add (.leaf 1 12 14) (.leaf 1 12 15))
          (.add (.leaf 1 13 14) (.add (.leaf 1 13 15) (.leaf 8 0 0))))))))

theorem ok16_0 : Cert.ok nb16 (some 0) 36 witness16_0 = true := by
  decide +kernel

def witness16_1 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 0 1) (.leaf 2 0 2))
          (.add (.leaf 2 0 3) (.leaf 2 0 4)))
         (.add
          (.add (.leaf 2 0 6) (.leaf 6 0 8))
          (.add (.leaf 6 0 9) (.leaf 3 0 10))))
        (.add
         (.add
          (.add (.leaf 1 0 15) (.leaf 1 1 2))
          (.add (.leaf 1 1 3) (.leaf 1 1 4)))
         (.add
          (.add (.leaf 1 1 6) (.leaf 1 1 7))
          (.add (.leaf 10 1 8) (.leaf 10 1 11)))))
       (.add
        (.add
         (.add
          (.add (.leaf 10 1 13) (.leaf 2 2 3))
          (.add (.leaf 2 2 6) (.leaf 2 2 7)))
         (.add
          (.add (.leaf 6 2 8) (.leaf 1 2 9))
          (.add (.leaf 3 2 12) (.leaf 6 2 15))))
        (.add
         (.add
          (.add (.leaf 2 3 4) (.leaf 2 3 7))
          (.add (.leaf 6 3 9) (.leaf 6 3 11)))
         (.add
          (.add (.leaf 3 3 12) (.leaf 1 3 15))
          (.add (.leaf 2 4 6) (.add (.leaf 2 4 7) (.leaf 6 4 9)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 6 4 13) (.leaf 3 4 14))
          (.add (.leaf 1 4 15) (.leaf 2 6 7)))
         (.add
          (.add (.leaf 1 6 9) (.leaf 3 6 10))
          (.add (.leaf 6 6 13) (.leaf 6 6 15))))
        (.add
         (.add
          (.add (.leaf 1 7 9) (.leaf 6 7 11))
          (.add (.leaf 3 7 14) (.leaf 6 7 15)))
         (.add
          (.add (.leaf 2 8 9) (.leaf 1 8 10))
          (.add (.leaf 4 8 11) (.add (.leaf 1 8 12) (.leaf 4 8 13))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 8 15) (.leaf 1 9 10))
          (.add (.leaf 2 9 11) (.leaf 1 9 12)))
         (.add
          (.add (.leaf 2 9 13) (.leaf 1 9 14))
          (.add (.leaf 1 10 13) (.leaf 1 10 15))))
        (.add
         (.add
          (.add (.leaf 1 11 12) (.leaf 4 11 13))
          (.add (.leaf 1 11 14) (.leaf 2 11 15)))
         (.add
          (.add (.leaf 1 12 15) (.leaf 1 13 14))
          (.add (.leaf 2 13 15) (.add (.leaf 1 14 15) (.leaf 8 1 1))))))))

theorem ok16_1 : Cert.ok nb16 (some 1) 36 witness16_1 = true := by
  decide +kernel

def witness16_2 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 0 1) (.leaf 1 0 2))
          (.add (.leaf 2 0 3) (.leaf 2 0 5)))
         (.add
          (.add (.leaf 2 0 6) (.leaf 6 0 8))
          (.add (.leaf 3 0 9) (.leaf 6 0 10))))
        (.add
         (.add
          (.add (.leaf 1 0 11) (.leaf 1 1 2))
          (.add (.leaf 2 1 3) (.leaf 2 1 6)))
         (.add
          (.add (.leaf 2 1 7) (.leaf 6 1 8))
          (.add (.leaf 1 1 10) (.leaf 6 1 11)))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 1 13) (.leaf 1 2 3))
          (.add (.leaf 1 2 5) (.leaf 1 2 6)))
         (.add
          (.add (.leaf 1 2 7) (.leaf 10 2 8))
          (.add (.leaf 10 2 12) (.leaf 10 2 15))))
        (.add
         (.add
          (.add (.leaf 2 3 5) (.leaf 2 3 7))
          (.add (.leaf 3 3 9) (.leaf 1 3 10)))
         (.add
          (.add (.leaf 6 3 11) (.leaf 6 3 12))
          (.add (.leaf 2 5 6) (.add (.leaf 2 5 7) (.leaf 6 5 10)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 5 11) (.leaf 6 5 12))
          (.add (.leaf 3 5 14) (.leaf 2 6 7)))
         (.add
          (.add (.leaf 6 6 10) (.leaf 1 6 11))
          (.add (.leaf 3 6 13) (.leaf 6 6 15))))
        (.add
         (.add
          (.add (.leaf 1 7 10) (.leaf 6 7 11))
          (.add (.leaf 3 7 14) (.leaf 6 7 15)))
         (.add
          (.add (.leaf 1 8 9) (.leaf 2 8 10))
          (.add (.leaf 2 8 11) (.add (.leaf 4 8 12) (.leaf 1 8 13))))))
       (.add
        (.add
         (.add
          (.add (.leaf 4 8 15) (.leaf 1 9 10))
          (.add (.leaf 1 9 11) (.leaf 1 9 12)))
         (.add
          (.add (.leaf 2 10 12) (.leaf 1 10 13))
          (.add (.leaf 1 10 14) (.leaf 2 10 15))))
        (.add
         (.add
          (.add (.leaf 2 11 12) (.leaf 1 11 13))
          (.add (.leaf 1 11 14) (.leaf 2 11 15)))
         (.add
          (.add (.leaf 1 12 14) (.leaf 4 12 15))
          (.add (.leaf 1 13 15) (.add (.leaf 1 14 15) (.leaf 8 2 2))))))))

theorem ok16_2 : Cert.ok nb16 (some 2) 36 witness16_2 = true := by
  decide +kernel

def witness16_3 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 0 1) (.leaf 2 0 2))
          (.add (.leaf 1 0 3) (.leaf 2 0 4)))
         (.add
          (.add (.leaf 2 0 5) (.leaf 6 0 8))
          (.add (.leaf 6 0 9) (.leaf 3 0 10))))
        (.add
         (.add
          (.add (.leaf 1 0 14) (.leaf 2 1 2))
          (.add (.leaf 1 1 3) (.leaf 2 1 4)))
         (.add
          (.add (.leaf 2 1 7) (.leaf 6 1 8))
          (.add (.leaf 6 1 11) (.leaf 3 1 13)))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 1 14) (.leaf 1 2 3))
          (.add (.leaf 2 2 5) (.leaf 2 2 7)))
         (.add
          (.add (.leaf 6 2 8) (.leaf 6 2 12))
          (.add (.leaf 1 2 14) (.leaf 3 2 15))))
        (.add
         (.add
          (.add (.leaf 1 3 4) (.leaf 1 3 5))
          (.add (.leaf 1 3 7) (.leaf 10 3 9)))
         (.add
          (.add (.leaf 10 3 11) (.leaf 10 3 12))
          (.add (.leaf 2 4 5) (.add (.leaf 2 4 7) (.leaf 1 4 8)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 6 4 9) (.leaf 3 4 13))
          (.add (.leaf 6 4 14) (.leaf 2 5 7)))
         (.add
          (.add (.leaf 1 5 8) (.leaf 3 5 10))
          (.add (.leaf 6 5 12) (.leaf 6 5 14))))
        (.add
         (.add
          (.add (.leaf 1 7 8) (.leaf 6 7 11))
          (.add (.leaf 6 7 14) (.leaf 3 7 15)))
         (.add
          (.add (.leaf 2 8 9) (.leaf 1 8 10))
          (.add (.leaf 2 8 11) (.add (.leaf 2 8 12) (.leaf 1 8 13))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 8 15) (.leaf 1 9 10))
          (.add (.leaf 4 9 11) (.leaf 4 9 12)))
         (.add
          (.add (.leaf 1 9 13) (.leaf 2 9 14))
          (.add (.leaf 1 10 12) (.leaf 1 10 14))))
        (.add
         (.add
          (.add (.leaf 4 11 12) (.leaf 1 11 13))
          (.add (.leaf 2 11 14) (.leaf 1 11 15)))
         (.add
          (.add (.leaf 2 12 14) (.leaf 1 12 15))
          (.add (.leaf 1 13 14) (.add (.leaf 1 14 15) (.leaf 8 3 3))))))))

theorem ok16_3 : Cert.ok nb16 (some 3) 36 witness16_3 = true := by
  decide +kernel

def witness16_4 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 0 1) (.leaf 2 0 3))
          (.add (.leaf 1 0 4) (.leaf 2 0 5)))
         (.add
          (.add (.leaf 2 0 6) (.leaf 3 0 8))
          (.add (.leaf 6 0 9) (.leaf 6 0 10))))
        (.add
         (.add
          (.add (.leaf 1 0 11) (.leaf 2 1 3))
          (.add (.leaf 1 1 4) (.leaf 2 1 6)))
         (.add
          (.add (.leaf 2 1 7) (.leaf 3 1 8))
          (.add (.leaf 1 1 10) (.leaf 6 1 11)))))
       (.add
        (.add
         (.add
          (.add (.leaf 6 1 13) (.leaf 1 3 4))
          (.add (.leaf 2 3 5) (.leaf 2 3 7)))
         (.add
          (.add (.leaf 6 3 9) (.leaf 1 3 10))
          (.add (.leaf 6 3 11) (.leaf 3 3 12))))
        (.add
         (.add
          (.add (.leaf 1 4 5) (.leaf 1 4 6))
          (.add (.leaf 1 4 7) (.leaf 10 4 9)))
         (.add
          (.add (.leaf 10 4 13) (.leaf 10 4 14))
          (.add (.leaf 2 5 6) (.add (.leaf 2 5 7) (.leaf 6 5 10)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 5 11) (.leaf 3 5 12))
          (.add (.leaf 6 5 14) (.leaf 2 6 7)))
         (.add
          (.add (.leaf 6 6 10) (.leaf 1 6 11))
          (.add (.leaf 6 6 13) (.leaf 3 6 15))))
        (.add
         (.add
          (.add (.leaf 1 7 10) (.leaf 6 7 11))
          (.add (.leaf 6 7 14) (.leaf 3 7 15)))
         (.add
          (.add (.leaf 1 8 9) (.leaf 1 8 10))
          (.add (.leaf 1 8 11) (.add (.leaf 1 8 13) (.leaf 2 9 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 9 11) (.leaf 1 9 12))
          (.add (.leaf 4 9 13) (.leaf 4 9 14)))
         (.add
          (.add (.leaf 1 10 12) (.leaf 2 10 13))
          (.add (.leaf 2 10 14) (.leaf 1 10 15))))
        (.add
         (.add
          (.add (.leaf 1 11 12) (.leaf 2 11 13))
          (.add (.leaf 2 11 14) (.leaf 1 11 15)))
         (.add
          (.add (.leaf 1 12 14) (.leaf 4 13 14))
          (.add (.leaf 1 13 15) (.add (.leaf 1 14 15) (.leaf 8 4 4))))))))

theorem ok16_4 : Cert.ok nb16 (some 4) 36 witness16_4 = true := by
  decide +kernel

def witness16_5 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 0 2) (.leaf 2 0 3))
          (.add (.leaf 2 0 4) (.leaf 1 0 5)))
         (.add
          (.add (.leaf 2 0 6) (.leaf 3 0 8))
          (.add (.leaf 6 0 9) (.leaf 6 0 10))))
        (.add
         (.add
          (.add (.leaf 1 0 15) (.leaf 2 2 3))
          (.add (.leaf 1 2 5) (.leaf 2 2 6)))
         (.add
          (.add (.leaf 2 2 7) (.leaf 3 2 8))
          (.add (.leaf 1 2 9) (.leaf 6 2 12)))))
       (.add
        (.add
         (.add
          (.add (.leaf 6 2 15) (.leaf 2 3 4))
          (.add (.leaf 1 3 5) (.leaf 2 3 7)))
         (.add
          (.add (.leaf 6 3 9) (.leaf 3 3 11))
          (.add (.leaf 6 3 12) (.leaf 1 3 15))))
        (.add
         (.add
          (.add (.leaf 1 4 5) (.leaf 2 4 6))
          (.add (.leaf 2 4 7) (.leaf 6 4 9)))
         (.add
          (.add (.leaf 3 4 13) (.leaf 6 4 14))
          (.add (.leaf 1 4 15) (.add (.leaf 1 5 6) (.leaf 1 5 7)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 10 5 10) (.leaf 10 5 12))
          (.add (.leaf 10 5 14) (.leaf 2 6 7)))
         (.add
          (.add (.leaf 1 6 9) (.leaf 6 6 10))
          (.add (.leaf 3 6 13) (.leaf 6 6 15))))
        (.add
         (.add
          (.add (.leaf 1 7 9) (.leaf 3 7 11))
          (.add (.leaf 6 7 14) (.leaf 6 7 15)))
         (.add
          (.add (.leaf 1 8 9) (.leaf 1 8 10))
          (.add (.leaf 1 8 12) (.add (.leaf 1 8 15) (.leaf 2 9 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 9 11) (.leaf 2 9 12))
          (.add (.leaf 1 9 13) (.leaf 2 9 14)))
         (.add
          (.add (.leaf 4 10 12) (.leaf 1 10 13))
          (.add (.leaf 4 10 14) (.leaf 2 10 15))))
        (.add
         (.add
          (.add (.leaf 1 11 12) (.leaf 1 11 14))
          (.add (.leaf 1 11 15) (.leaf 4 12 14)))
         (.add
          (.add (.leaf 2 12 15) (.leaf 1 13 14))
          (.add (.leaf 1 13 15) (.add (.leaf 2 14 15) (.leaf 8 5 5))))))))

theorem ok16_5 : Cert.ok nb16 (some 5) 36 witness16_5 = true := by
  decide +kernel

def witness16_6 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 0 1) (.leaf 2 0 2))
          (.add (.leaf 2 0 4) (.leaf 2 0 5)))
         (.add
          (.add (.leaf 1 0 6) (.leaf 6 0 8))
          (.add (.leaf 3 0 9) (.leaf 6 0 10))))
        (.add
         (.add
          (.add (.leaf 1 0 14) (.leaf 2 1 2))
          (.add (.leaf 2 1 4) (.leaf 1 1 6)))
         (.add
          (.add (.leaf 2 1 7) (.leaf 6 1 8))
          (.add (.leaf 3 1 11) (.leaf 6 1 13)))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 1 14) (.leaf 2 2 5))
          (.add (.leaf 1 2 6) (.leaf 2 2 7)))
         (.add
          (.add (.leaf 6 2 8) (.leaf 3 2 12))
          (.add (.leaf 1 2 14) (.leaf 6 2 15))))
        (.add
         (.add
          (.add (.leaf 2 4 5) (.leaf 1 4 6))
          (.add (.leaf 2 4 7) (.leaf 1 4 8)))
         (.add
          (.add (.leaf 3 4 9) (.leaf 6 4 13))
          (.add (.leaf 6 4 14) (.add (.leaf 1 5 6) (.leaf 2 5 7)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 5 8) (.leaf 6 5 10))
          (.add (.leaf 3 5 12) (.leaf 6 5 14)))
         (.add
          (.add (.leaf 1 6 7) (.leaf 10 6 10))
          (.add (.leaf 10 6 13) (.leaf 10 6 15))))
        (.add
         (.add
          (.add (.leaf 1 7 8) (.leaf 3 7 11))
          (.add (.leaf 6 7 14) (.leaf 6 7 15)))
         (.add
          (.add (.leaf 1 8 9) (.leaf 2 8 10))
          (.add (.leaf 1 8 11) (.add (.leaf 1 8 12) (.leaf 2 8 13))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 8 15) (.leaf 1 9 10))
          (.add (.leaf 1 9 13) (.leaf 1 9 14)))
         (.add
          (.add (.leaf 1 10 12) (.leaf 4 10 13))
          (.add (.leaf 2 10 14) (.leaf 4 10 15))))
        (.add
         (.add
          (.add (.leaf 1 11 13) (.leaf 1 11 14))
          (.add (.leaf 1 11 15) (.leaf 1 12 14)))
         (.add
          (.add (.leaf 1 12 15) (.leaf 2 13 14))
          (.add (.leaf 4 13 15) (.add (.leaf 2 14 15) (.leaf 8 6 6))))))))

theorem ok16_6 : Cert.ok nb16 (some 6) 36 witness16_6 = true := by
  decide +kernel

def witness16_7 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 1 2) (.leaf 2 1 3))
          (.add (.leaf 2 1 4) (.leaf 2 1 6)))
         (.add
          (.add (.leaf 1 1 7) (.leaf 3 1 8))
          (.add (.leaf 6 1 11) (.leaf 1 1 12))))
        (.add
         (.add
          (.add (.leaf 6 1 13) (.leaf 2 2 3))
          (.add (.leaf 2 2 5) (.leaf 2 2 6)))
         (.add
          (.add (.leaf 1 2 7) (.leaf 3 2 8))
          (.add (.leaf 6 2 12) (.leaf 1 2 13)))))
       (.add
        (.add
         (.add
          (.add (.leaf 6 2 15) (.leaf 2 3 4))
          (.add (.leaf 2 3 5) (.leaf 1 3 7)))
         (.add
          (.add (.leaf 3 3 9) (.leaf 6 3 11))
          (.add (.leaf 6 3 12) (.leaf 1 3 13))))
        (.add
         (.add
          (.add (.leaf 2 4 5) (.leaf 2 4 6))
          (.add (.leaf 1 4 7) (.leaf 3 4 9)))
         (.add
          (.add (.leaf 1 4 12) (.leaf 6 4 13))
          (.add (.leaf 6 4 14) (.add (.leaf 2 5 6) (.leaf 1 5 7)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 3 5 10) (.leaf 6 5 12))
          (.add (.leaf 1 5 13) (.leaf 6 5 14)))
         (.add
          (.add (.leaf 1 6 7) (.leaf 3 6 10))
          (.add (.leaf 1 6 12) (.leaf 6 6 13))))
        (.add
         (.add
          (.add (.leaf 6 6 15) (.leaf 10 7 11))
          (.add (.leaf 10 7 14) (.leaf 10 7 15)))
         (.add
          (.add (.leaf 1 8 11) (.leaf 1 8 12))
          (.add (.leaf 1 8 13) (.add (.leaf 1 8 15) (.leaf 1 9 11))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 9 12) (.leaf 1 9 13))
          (.add (.leaf 1 9 14) (.leaf 1 10 12)))
         (.add
          (.add (.leaf 1 10 13) (.leaf 1 10 14))
          (.add (.leaf 1 10 15) (.leaf 2 11 12))))
        (.add
         (.add
          (.add (.leaf 2 11 13) (.leaf 4 11 14))
          (.add (.leaf 4 11 15) (.leaf 2 12 14)))
         (.add
          (.add (.leaf 2 12 15) (.leaf 2 13 14))
          (.add (.leaf 2 13 15) (.add (.leaf 4 14 15) (.leaf 8 7 7))))))))

theorem ok16_7 : Cert.ok nb16 (some 7) 36 witness16_7 = true := by
  decide +kernel

def witness16_8 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 4 0 1) (.leaf 4 0 2))
          (.add (.leaf 2 0 3) (.leaf 1 0 4)))
         (.add
          (.add (.leaf 1 0 5) (.leaf 2 0 6))
          (.add (.leaf 10 0 8) (.leaf 6 0 9))))
        (.add
         (.add
          (.add (.leaf 6 0 10) (.leaf 4 1 2))
          (.add (.leaf 2 1 3) (.leaf 1 1 4)))
         (.add
          (.add (.leaf 2 1 6) (.leaf 1 1 7))
          (.add (.leaf 10 1 8) (.leaf 6 1 11)))))
       (.add
        (.add
         (.add
          (.add (.leaf 6 1 13) (.leaf 2 2 3))
          (.add (.leaf 1 2 5) (.leaf 2 2 6)))
         (.add
          (.add (.leaf 1 2 7) (.leaf 10 2 8))
          (.add (.leaf 6 2 12) (.leaf 6 2 15))))
        (.add
         (.add
          (.add (.leaf 1 3 4) (.leaf 1 3 5))
          (.add (.leaf 1 3 7) (.leaf 6 3 9)))
         (.add
          (.add (.leaf 1 3 10) (.leaf 6 3 11))
          (.add (.leaf 6 3 12) (.add (.leaf 1 3 13) (.leaf 1 3 15)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 4 6) (.leaf 3 4 9))
          (.add (.leaf 3 4 13) (.leaf 1 5 6)))
         (.add
          (.add (.leaf 3 5 10) (.leaf 3 5 12))
          (.add (.leaf 1 6 7) (.leaf 1 6 9))))
        (.add
         (.add
          (.add (.leaf 6 6 10) (.leaf 1 6 11))
          (.add (.leaf 1 6 12) (.leaf 6 6 13)))
         (.add
          (.add (.leaf 6 6 15) (.leaf 3 7 11))
          (.add (.leaf 3 7 15) (.add (.leaf 1 8 9) (.leaf 1 8 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 8 11) (.leaf 1 8 12))
          (.add (.leaf 1 8 13) (.leaf 1 8 15)))
         (.add
          (.add (.leaf 2 9 10) (.leaf 2 9 11))
          (.add (.leaf 2 9 12) (.leaf 2 9 13))))
        (.add
         (.add
          (.add (.leaf 2 10 12) (.leaf 2 10 13))
          (.add (.leaf 2 10 15) (.leaf 2 11 12)))
         (.add
          (.add (.leaf 2 11 13) (.leaf 2 11 15))
          (.add (.leaf 2 12 15) (.add (.leaf 2 13 15) (.leaf 8 8 8))))))))

theorem ok16_8 : Cert.ok nb16 (some 8) 36 witness16_8 = true := by
  decide +kernel

def witness16_9 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 0 1) (.leaf 1 0 2))
          (.add (.leaf 4 0 3) (.leaf 4 0 4)))
         (.add
          (.add (.leaf 2 0 5) (.leaf 1 0 6))
          (.add (.leaf 6 0 8) (.leaf 10 0 9))))
        (.add
         (.add
          (.add (.leaf 6 0 10) (.leaf 1 1 2))
          (.add (.leaf 2 1 3) (.leaf 2 1 4)))
         (.add
          (.add (.leaf 1 1 6) (.leaf 1 1 7))
          (.add (.leaf 6 1 8) (.leaf 1 1 10)))))
       (.add
        (.add
         (.add
          (.add (.leaf 6 1 11) (.leaf 1 1 12))
          (.add (.leaf 6 1 13) (.leaf 1 1 14)))
         (.add
          (.add (.leaf 1 2 3) (.leaf 1 2 5))
          (.add (.leaf 3 2 8) (.leaf 3 2 12))))
        (.add
         (.add
          (.add (.leaf 4 3 4) (.leaf 2 3 5))
          (.add (.leaf 1 3 7) (.leaf 10 3 9)))
         (.add
          (.add (.leaf 6 3 11) (.leaf 6 3 12))
          (.add (.leaf 2 4 5) (.add (.leaf 1 4 6) (.leaf 1 4 7)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 10 4 9) (.leaf 6 4 13))
          (.add (.leaf 6 4 14) (.leaf 1 5 6)))
         (.add
          (.add (.leaf 1 5 7) (.leaf 1 5 8))
          (.add (.leaf 6 5 10) (.leaf 1 5 11))))
        (.add
         (.add
          (.add (.leaf 6 5 12) (.leaf 1 5 13))
          (.add (.leaf 6 5 14) (.leaf 3 6 10)))
         (.add
          (.add (.leaf 3 6 13) (.leaf 3 7 11))
          (.add (.leaf 3 7 14) (.add (.leaf 1 8 9) (.leaf 2 8 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 8 11) (.leaf 2 8 12))
          (.add (.leaf 2 8 13) (.leaf 1 9 10)))
         (.add
          (.add (.leaf 1 9 11) (.leaf 1 9 12))
          (.add (.leaf 1 9 13) (.leaf 1 9 14))))
        (.add
         (.add
          (.add (.leaf 2 10 12) (.leaf 2 10 13))
          (.add (.leaf 2 10 14) (.leaf 2 11 12)))
         (.add
          (.add (.leaf 2 11 13) (.leaf 2 11 14))
          (.add (.leaf 2 12 14) (.add (.leaf 2 13 14) (.leaf 8 9 9))))))))

theorem ok16_9 : Cert.ok nb16 (some 9) 36 witness16_9 = true := by
  decide +kernel

def witness16_10 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 0 1) (.leaf 2 0 2))
          (.add (.leaf 1 0 3) (.leaf 2 0 4)))
         (.add
          (.add (.leaf 4 0 5) (.leaf 4 0 6))
          (.add (.leaf 6 0 8) (.leaf 6 0 9))))
        (.add
         (.add
          (.add (.leaf 10 0 10) (.leaf 1 1 2))
          (.add (.leaf 1 1 4) (.leaf 1 1 6)))
         (.add
          (.add (.leaf 3 1 8) (.leaf 3 1 13))
          (.add (.leaf 1 2 3) (.leaf 2 2 5)))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 2 6) (.leaf 1 2 7))
          (.add (.leaf 6 2 8) (.leaf 1 2 9)))
         (.add
          (.add (.leaf 6 2 12) (.leaf 1 2 13))
          (.add (.leaf 1 2 14) (.leaf 6 2 15))))
        (.add
         (.add
          (.add (.leaf 1 3 4) (.leaf 1 3 5))
          (.add (.leaf 3 3 9) (.leaf 3 3 12)))
         (.add
          (.add (.leaf 2 4 5) (.leaf 2 4 6))
          (.add (.leaf 1 4 7) (.add (.leaf 1 4 8) (.leaf 6 4 9)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 4 12) (.leaf 6 4 13))
          (.add (.leaf 6 4 14) (.leaf 1 4 15)))
         (.add
          (.add (.leaf 4 5 6) (.leaf 1 5 7))
          (.add (.leaf 10 5 10) (.leaf 6 5 12))))
        (.add
         (.add
          (.add (.leaf 6 5 14) (.leaf 1 6 7))
          (.add (.leaf 10 6 10) (.leaf 6 6 13)))
         (.add
          (.add (.leaf 6 6 15) (.leaf 3 7 14))
          (.add (.leaf 3 7 15) (.add (.leaf 2 8 9) (.leaf 1 8 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 8 12) (.leaf 2 8 13))
          (.add (.leaf 2 8 15) (.leaf 1 9 10)))
         (.add
          (.add (.leaf 2 9 12) (.leaf 2 9 13))
          (.add (.leaf 2 9 14) (.leaf 1 10 12))))
        (.add
         (.add
          (.add (.leaf 1 10 13) (.leaf 1 10 14))
          (.add (.leaf 1 10 15) (.leaf 2 12 14)))
         (.add
          (.add (.leaf 2 12 15) (.leaf 2 13 14))
          (.add (.leaf 2 13 15) (.add (.leaf 2 14 15) (.leaf 8 10 10))))))))

theorem ok16_10 : Cert.ok nb16 (some 10) 36 witness16_10 = true := by
  decide +kernel

def witness16_11 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 0 1) (.leaf 1 0 2))
          (.add (.leaf 1 0 3) (.leaf 1 0 4)))
         (.add
          (.add (.leaf 3 0 8) (.leaf 3 0 9))
          (.add (.leaf 2 1 2) (.leaf 4 1 3))))
        (.add
         (.add
          (.add (.leaf 2 1 4) (.leaf 1 1 6))
          (.add (.leaf 4 1 7) (.leaf 6 1 8)))
         (.add
          (.add (.leaf 10 1 11) (.leaf 6 1 13))
          (.add (.leaf 2 2 3) (.leaf 1 2 5)))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 2 6) (.leaf 2 2 7))
          (.add (.leaf 6 2 8) (.leaf 1 2 9)))
         (.add
          (.add (.leaf 6 2 12) (.leaf 1 2 13))
          (.add (.leaf 1 2 14) (.leaf 6 2 15))))
        (.add
         (.add
          (.add (.leaf 2 3 4) (.leaf 1 3 5))
          (.add (.leaf 4 3 7) (.leaf 6 3 9)))
         (.add
          (.add (.leaf 10 3 11) (.leaf 6 3 12))
          (.add (.leaf 1 4 5) (.add (.leaf 1 4 6) (.leaf 2 4 7)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 4 8) (.leaf 6 4 9))
          (.add (.leaf 1 4 12) (.leaf 6 4 13)))
         (.add
          (.add (.leaf 6 4 14) (.leaf 1 4 15))
          (.add (.leaf 1 5 7) (.leaf 3 5 12))))
        (.add
         (.add
          (.add (.leaf 3 5 14) (.leaf 1 6 7))
          (.add (.leaf 3 6 13) (.leaf 3 6 15)))
         (.add
          (.add (.leaf 10 7 11) (.leaf 6 7 14))
          (.add (.leaf 6 7 15) (.add (.leaf 2 8 9) (.leaf 1 8 11))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 8 12) (.leaf 2 8 13))
          (.add (.leaf 2 8 15) (.leaf 1 9 11)))
         (.add
          (.add (.leaf 2 9 12) (.leaf 2 9 13))
          (.add (.leaf 2 9 14) (.leaf 1 11 12))))
        (.add
         (.add
          (.add (.leaf 1 11 13) (.leaf 1 11 14))
          (.add (.leaf 1 11 15) (.leaf 2 12 14)))
         (.add
          (.add (.leaf 2 12 15) (.leaf 2 13 14))
          (.add (.leaf 2 13 15) (.add (.leaf 2 14 15) (.leaf 8 11 11))))))))

theorem ok16_11 : Cert.ok nb16 (some 11) 36 witness16_11 = true := by
  decide +kernel

def witness16_12 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 0 1) (.leaf 2 0 2))
          (.add (.leaf 2 0 3) (.leaf 1 0 4)))
         (.add
          (.add (.leaf 2 0 5) (.leaf 1 0 6))
          (.add (.leaf 6 0 8) (.leaf 6 0 9))))
        (.add
         (.add
          (.add (.leaf 6 0 10) (.leaf 1 0 11))
          (.add (.leaf 1 0 14) (.leaf 1 0 15)))
         (.add
          (.add (.leaf 1 1 2) (.leaf 1 1 3))
          (.add (.leaf 1 1 7) (.leaf 3 1 8)))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 1 11) (.leaf 4 2 3))
          (.add (.leaf 4 2 5) (.leaf 1 2 6)))
         (.add
          (.add (.leaf 2 2 7) (.leaf 6 2 8))
          (.add (.leaf 10 2 12) (.leaf 6 2 15))))
        (.add
         (.add
          (.add (.leaf 1 3 4) (.leaf 4 3 5))
          (.add (.leaf 2 3 7) (.leaf 6 3 9)))
         (.add
          (.add (.leaf 6 3 11) (.leaf 10 3 12))
          (.add (.leaf 1 4 5) (.add (.leaf 1 4 7) (.leaf 3 4 9)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 3 4 14) (.leaf 1 5 6))
          (.add (.leaf 2 5 7) (.leaf 6 5 10)))
         (.add
          (.add (.leaf 10 5 12) (.leaf 6 5 14))
          (.add (.leaf 1 6 7) (.leaf 3 6 10))))
        (.add
         (.add
          (.add (.leaf 3 6 15) (.leaf 1 7 8))
          (.add (.leaf 1 7 9) (.leaf 1 7 10)))
         (.add
          (.add (.leaf 6 7 11) (.leaf 6 7 14))
          (.add (.leaf 6 7 15) (.add (.leaf 2 8 9) (.leaf 2 8 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 8 11) (.leaf 1 8 12))
          (.add (.leaf 2 8 15) (.leaf 2 9 10)))
         (.add
          (.add (.leaf 2 9 11) (.leaf 1 9 12))
          (.add (.leaf 2 9 14) (.leaf 1 10 12))))
        (.add
         (.add
          (.add (.leaf 2 10 14) (.leaf 2 10 15))
          (.add (.leaf 1 11 12) (.leaf 2 11 14)))
         (.add
          (.add (.leaf 2 11 15) (.leaf 1 12 14))
          (.add (.leaf 1 12 15) (.add (.leaf 2 14 15) (.leaf 8 12 12))))))))

theorem ok16_12 : Cert.ok nb16 (some 12) 36 witness16_12 = true := by
  decide +kernel

def witness16_13 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 0 1) (.leaf 1 0 2))
          (.add (.leaf 1 0 3) (.leaf 2 0 4)))
         (.add
          (.add (.leaf 1 0 5) (.leaf 2 0 6))
          (.add (.leaf 6 0 8) (.leaf 6 0 9))))
        (.add
         (.add
          (.add (.leaf 6 0 10) (.leaf 1 0 11))
          (.add (.leaf 1 0 14) (.leaf 1 0 15)))
         (.add
          (.add (.leaf 1 1 2) (.leaf 1 1 3))
          (.add (.leaf 4 1 4) (.leaf 4 1 6)))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 1 7) (.leaf 6 1 8))
          (.add (.leaf 6 1 11) (.leaf 10 1 13)))
         (.add
          (.add (.leaf 1 2 6) (.leaf 1 2 7))
          (.add (.leaf 3 2 8) (.leaf 3 2 15))))
        (.add
         (.add
          (.add (.leaf 1 3 4) (.leaf 1 3 7))
          (.add (.leaf 3 3 9) (.leaf 3 3 11)))
         (.add
          (.add (.leaf 1 4 5) (.leaf 4 4 6))
          (.add (.leaf 2 4 7) (.add (.leaf 6 4 9) (.leaf 10 4 13)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 6 4 14) (.leaf 1 5 6))
          (.add (.leaf 1 5 7) (.leaf 3 5 10)))
         (.add
          (.add (.leaf 3 5 14) (.leaf 2 6 7))
          (.add (.leaf 6 6 10) (.leaf 10 6 13))))
        (.add
         (.add
          (.add (.leaf 6 6 15) (.leaf 1 7 8))
          (.add (.leaf 1 7 9) (.leaf 1 7 10)))
         (.add
          (.add (.leaf 6 7 11) (.leaf 6 7 14))
          (.add (.leaf 6 7 15) (.add (.leaf 2 8 9) (.leaf 2 8 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 8 11) (.leaf 1 8 13))
          (.add (.leaf 2 8 15) (.leaf 2 9 10)))
         (.add
          (.add (.leaf 2 9 11) (.leaf 1 9 13))
          (.add (.leaf 2 9 14) (.leaf 1 10 13))))
        (.add
         (.add
          (.add (.leaf 2 10 14) (.leaf 2 10 15))
          (.add (.leaf 1 11 13) (.leaf 2 11 14)))
         (.add
          (.add (.leaf 2 11 15) (.leaf 1 13 14))
          (.add (.leaf 1 13 15) (.add (.leaf 2 14 15) (.leaf 8 13 13))))))))

theorem ok16_13 : Cert.ok nb16 (some 13) 36 witness16_13 = true := by
  decide +kernel

def witness16_14 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 0 3) (.leaf 1 0 4))
          (.add (.leaf 1 0 5) (.leaf 1 0 6)))
         (.add
          (.add (.leaf 3 0 9) (.leaf 3 0 10))
          (.add (.leaf 1 1 3) (.leaf 1 1 4))))
        (.add
         (.add
          (.add (.leaf 1 1 6) (.leaf 1 1 7))
          (.add (.leaf 3 1 11) (.leaf 3 1 13)))
         (.add
          (.add (.leaf 1 2 3) (.leaf 1 2 5))
          (.add (.leaf 1 2 6) (.leaf 1 2 7)))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 2 12) (.leaf 3 2 15))
          (.add (.leaf 2 3 4) (.leaf 2 3 5)))
         (.add
          (.add (.leaf 2 3 7) (.leaf 6 3 9))
          (.add (.leaf 1 3 10) (.leaf 6 3 11))))
        (.add
         (.add
          (.add (.leaf 6 3 12) (.leaf 1 3 13))
          (.add (.leaf 1 3 15) (.leaf 4 4 5)))
         (.add
          (.add (.leaf 2 4 6) (.leaf 4 4 7))
          (.add (.leaf 6 4 9) (.add (.leaf 6 4 13) (.leaf 10 4 14)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 5 6) (.leaf 4 5 7))
          (.add (.leaf 6 5 10) (.leaf 6 5 12)))
         (.add
          (.add (.leaf 10 5 14) (.leaf 2 6 7))
          (.add (.leaf 1 6 9) (.leaf 6 6 10))))
        (.add
         (.add
          (.add (.leaf 1 6 11) (.leaf 1 6 12))
          (.add (.leaf 6 6 13) (.leaf 6 6 15)))
         (.add
          (.add (.leaf 6 7 11) (.leaf 10 7 14))
          (.add (.leaf 6 7 15) (.add (.leaf 2 9 10) (.leaf 2 9 11))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 9 12) (.leaf 2 9 13))
          (.add (.leaf 1 9 14) (.leaf 2 10 12)))
         (.add
          (.add (.leaf 2 10 13) (.leaf 1 10 14))
          (.add (.leaf 2 10 15) (.leaf 2 11 12))))
        (.add
         (.add
          (.add (.leaf 2 11 13) (.leaf 1 11 14))
          (.add (.leaf 2 11 15) (.leaf 1 12 14)))
         (.add
          (.add (.leaf 2 12 15) (.leaf 1 13 14))
          (.add (.leaf 2 13 15) (.add (.leaf 1 14 15) (.leaf 8 14 14))))))))

theorem ok16_14 : Cert.ok nb16 (some 14) 36 witness16_14 = true := by
  decide +kernel

def witness16_15 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 0 1) (.leaf 1 0 2))
          (.add (.leaf 1 0 5) (.leaf 1 0 6)))
         (.add
          (.add (.leaf 3 0 8) (.leaf 3 0 10))
          (.add (.leaf 2 1 2) (.leaf 1 1 3))))
        (.add
         (.add
          (.add (.leaf 1 1 4) (.leaf 2 1 6))
          (.add (.leaf 2 1 7) (.leaf 6 1 8)))
         (.add
          (.add (.leaf 1 1 10) (.leaf 6 1 11))
          (.add (.leaf 1 1 12) (.leaf 6 1 13)))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 1 14) (.leaf 1 2 3))
          (.add (.leaf 2 2 5) (.leaf 4 2 6)))
         (.add
          (.add (.leaf 4 2 7) (.leaf 6 2 8))
          (.add (.leaf 6 2 12) (.leaf 10 2 15))))
        (.add
         (.add
          (.add (.leaf 1 3 5) (.leaf 1 3 7))
          (.add (.leaf 3 3 11) (.leaf 3 3 12)))
         (.add
          (.add (.leaf 1 4 5) (.leaf 1 4 6))
          (.add (.leaf 1 4 7) (.add (.leaf 3 4 13) (.leaf 3 4 14)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 5 6) (.leaf 2 5 7))
          (.add (.leaf 1 5 8) (.leaf 6 5 10)))
         (.add
          (.add (.leaf 1 5 11) (.leaf 6 5 12))
          (.add (.leaf 1 5 13) (.leaf 6 5 14))))
        (.add
         (.add
          (.add (.leaf 4 6 7) (.leaf 6 6 10))
          (.add (.leaf 6 6 13) (.leaf 10 6 15)))
         (.add
          (.add (.leaf 6 7 11) (.leaf 6 7 14))
          (.add (.leaf 10 7 15) (.add (.leaf 2 8 10) (.leaf 2 8 11))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 8 12) (.leaf 2 8 13))
          (.add (.leaf 1 8 15) (.leaf 2 10 12)))
         (.add
          (.add (.leaf 2 10 13) (.leaf 2 10 14))
          (.add (.leaf 1 10 15) (.leaf 2 11 12))))
        (.add
         (.add
          (.add (.leaf 2 11 13) (.leaf 2 11 14))
          (.add (.leaf 1 11 15) (.leaf 2 12 14)))
         (.add
          (.add (.leaf 1 12 15) (.leaf 2 13 14))
          (.add (.leaf 1 13 15) (.add (.leaf 1 14 15) (.leaf 8 15 15))))))))

theorem ok16_15 : Cert.ok nb16 (some 15) 36 witness16_15 = true := by
  decide +kernel

theorem impossible16 : RuledOut nb16 := by
  apply rule_marked
  intro i
  fin_cases i
  · exact ⟨_,_,ok16_0⟩
  · exact ⟨_,_,ok16_1⟩
  · exact ⟨_,_,ok16_2⟩
  · exact ⟨_,_,ok16_3⟩
  · exact ⟨_,_,ok16_4⟩
  · exact ⟨_,_,ok16_5⟩
  · exact ⟨_,_,ok16_6⟩
  · exact ⟨_,_,ok16_7⟩
  · exact ⟨_,_,ok16_8⟩
  · exact ⟨_,_,ok16_9⟩
  · exact ⟨_,_,ok16_10⟩
  · exact ⟨_,_,ok16_11⟩
  · exact ⟨_,_,ok16_12⟩
  · exact ⟨_,_,ok16_13⟩
  · exact ⟨_,_,ok16_14⟩
  · exact ⟨_,_,ok16_15⟩

end LeapsInBounds.Proofs.BookRamsey418
