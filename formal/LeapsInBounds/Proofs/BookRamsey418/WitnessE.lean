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

def nb17 : Pattern := unpack 134281778874117007954248333600144869707003155415762313023883192880718679168

def witness17_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 15 0 0) (.leaf 15 1 1))
          (.add (.leaf 15 2 2) (.add (.leaf 2 7 7) (.leaf 2 8 8))))
         (.add
          (.add (.leaf 2 9 9) (.leaf 4 0 1))
          (.add (.leaf 4 0 2) (.add (.leaf 6 0 3) (.leaf 6 0 4)))))
        (.add
         (.add
          (.add (.leaf 6 0 5) (.leaf 6 0 6))
          (.add (.leaf 6 0 7) (.add (.leaf 1 0 8) (.leaf 1 0 9))))
         (.add
          (.add (.leaf 10 0 10) (.add (.leaf 11 0 11) (.leaf 3 0 12)))
          (.add (.leaf 3 0 13) (.add (.leaf 3 0 14) (.leaf 3 0 15))))))
       (.add
        (.add
         (.add
          (.add (.leaf 4 1 2) (.leaf 6 1 3))
          (.add (.leaf 6 1 4) (.add (.leaf 6 1 5) (.leaf 6 1 6))))
         (.add
          (.add (.leaf 1 1 7) (.add (.leaf 6 1 8) (.leaf 1 1 9)))
          (.add (.leaf 3 1 10) (.add (.leaf 3 1 11) (.leaf 10 1 12)))))
        (.add
         (.add
          (.add (.leaf 11 1 13) (.leaf 3 1 14))
          (.add (.leaf 3 1 15) (.add (.leaf 6 2 3) (.leaf 6 2 4))))
         (.add
          (.add (.leaf 6 2 5) (.add (.leaf 6 2 6) (.leaf 1 2 7)))
          (.add (.leaf 1 2 8) (.add (.leaf 6 2 9) (.leaf 3 2 10)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 3 2 11) (.leaf 3 2 12))
          (.add (.leaf 3 2 13) (.add (.leaf 11 2 14) (.leaf 10 2 15))))
         (.add
          (.add (.leaf 2 3 4) (.add (.leaf 2 3 5) (.leaf 2 3 6)))
          (.add (.leaf 11 3 10) (.add (.leaf 11 3 12) (.leaf 11 3 15)))))
        (.add
         (.add
          (.add (.leaf 1 4 5) (.leaf 1 4 6))
          (.add (.leaf 10 4 10) (.add (.leaf 10 4 13) (.leaf 10 4 14))))
         (.add
          (.add (.leaf 1 5 6) (.add (.leaf 10 5 11) (.leaf 10 5 12)))
          (.add (.leaf 10 5 14) (.add (.leaf 10 6 11) (.leaf 10 6 13))))))
       (.add
        (.add
         (.add
          (.add (.leaf 10 6 15) (.leaf 2 7 10))
          (.add (.leaf 2 7 11) (.add (.leaf 2 8 12) (.leaf 2 8 13))))
         (.add
          (.add (.leaf 2 9 14) (.add (.leaf 2 9 15) (.leaf 1 10 11)))
          (.add (.leaf 4 10 12) (.add (.leaf 3 10 13) (.leaf 3 10 14)))))
        (.add
         (.add
          (.add (.leaf 4 10 15) (.leaf 3 11 12))
          (.add (.leaf 4 11 13) (.add (.leaf 4 11 14) (.leaf 3 11 15))))
         (.add
          (.add (.leaf 1 12 13) (.add (.leaf 3 12 14) (.leaf 4 12 15)))
          (.add (.leaf 4 13 14) (.add (.leaf 3 13 15) (.leaf 1 14 15))))))))

theorem ok17_0 : Cert.ok nb17 none 97 witness17_0 = true := by
  decide +kernel

theorem impossible17 : RuledOut nb17 := rule ok17_0

def nb18 : Pattern := unpack 353374157940846156334871618629404624751632832008798769355540334004540539520

def witness18_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 16 0 0) (.leaf 2 1 1))
          (.add (.leaf 2 3 3) (.add (.leaf 2 4 4) (.leaf 2 5 5))))
         (.add
          (.add (.leaf 2 6 6) (.add (.leaf 5 8 8) (.leaf 18 9 9)))
          (.add (.leaf 1 12 12) (.add (.leaf 2 13 13) (.leaf 3 14 14)))))
        (.add
         (.add
          (.add (.leaf 4 15 15) (.add (.leaf 3 0 1) (.leaf 7 0 2)))
          (.add (.leaf 3 0 3) (.add (.leaf 3 0 4) (.leaf 3 0 5))))
         (.add
          (.add (.leaf 3 0 6) (.add (.leaf 12 0 7) (.leaf 4 0 8)))
          (.add (.leaf 15 0 9) (.add (.leaf 1 0 10) (.leaf 1 0 11))))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 0 12) (.leaf 3 0 13))
          (.add (.leaf 8 0 14) (.add (.leaf 8 0 15) (.leaf 1 1 2))))
         (.add
          (.add (.leaf 1 1 3) (.add (.leaf 1 1 4) (.leaf 1 1 5)))
          (.add (.leaf 1 1 6) (.add (.leaf 1 1 7) (.leaf 5 1 8)))))
        (.add
         (.add
          (.add (.leaf 3 1 9) (.add (.leaf 2 1 10) (.leaf 2 1 11)))
          (.add (.leaf 2 2 3) (.add (.leaf 2 2 4) (.leaf 2 2 5))))
         (.add
          (.add (.leaf 2 2 6) (.add (.leaf 1 2 7) (.leaf 2 2 8)))
          (.add (.leaf 10 2 9) (.add (.leaf 8 2 12) (.leaf 8 2 13)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 3 5) (.leaf 1 3 6))
          (.add (.leaf 2 3 7) (.add (.leaf 3 3 9) (.leaf 3 3 10))))
         (.add
          (.add (.leaf 5 3 12) (.add (.leaf 4 3 15) (.leaf 1 4 5)))
          (.add (.leaf 2 4 7) (.add (.leaf 3 4 9) (.leaf 3 4 10)))))
        (.add
         (.add
          (.add (.leaf 4 4 13) (.add (.leaf 5 4 14) (.leaf 2 5 7)))
          (.add (.leaf 3 5 9) (.add (.leaf 3 5 11) (.leaf 5 5 12))))
         (.add
          (.add (.leaf 5 5 14) (.add (.leaf 2 6 7) (.leaf 3 6 9)))
          (.add (.leaf 3 6 11) (.add (.leaf 4 6 13) (.leaf 4 6 15))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 7 8) (.add (.leaf 9 7 9) (.leaf 8 7 14)))
          (.add (.leaf 8 7 15) (.add (.leaf 4 8 9) (.leaf 2 8 10))))
         (.add
          (.add (.leaf 2 8 11) (.add (.leaf 1 9 10) (.leaf 1 9 11)))
          (.add (.leaf 6 9 12) (.add (.leaf 6 9 13) (.leaf 5 9 14)))))
        (.add
         (.add
          (.add (.leaf 5 9 15) (.add (.leaf 1 10 11) (.leaf 1 10 12)))
          (.add (.leaf 1 10 13) (.add (.leaf 1 10 14) (.leaf 1 10 15))))
         (.add
          (.add (.leaf 1 11 12) (.add (.leaf 1 11 13) (.leaf 1 11 14)))
          (.add (.leaf 1 11 15) (.add (.leaf 4 12 13) (.leaf 4 14 15))))))))

theorem ok18_0 : Cert.ok nb18 none 81 witness18_0 = true := by
  decide +kernel

theorem impossible18 : RuledOut nb18 := rule ok18_0

def nb19 : Pattern := unpack 72459709504441722376609240309853806839364816388186132300520397919460820096

def witness19_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 12 1 1) (.leaf 5 6 6))
          (.add (.leaf 5 7 7) (.add (.leaf 1 10 10) (.leaf 4 13 13))))
         (.add
          (.add (.leaf 15 14 14) (.leaf 2 15 15))
          (.add (.leaf 3 0 2) (.add (.leaf 3 0 3) (.leaf 2 0 4)))))
        (.add
         (.add
          (.add (.leaf 2 0 5) (.leaf 1 0 6))
          (.add (.leaf 12 0 7) (.add (.leaf 2 0 9) (.leaf 11 0 10))))
         (.add
          (.add (.leaf 9 0 14) (.leaf 11 0 15))
          (.add (.leaf 1 1 2) (.add (.leaf 1 1 3) (.leaf 4 1 4))))))
       (.add
        (.add
         (.add
          (.add (.leaf 4 1 5) (.leaf 3 1 6))
          (.add (.leaf 3 1 9) (.add (.leaf 4 1 11) (.leaf 4 1 12))))
         (.add
          (.add (.leaf 6 1 13) (.leaf 3 1 14))
          (.add (.leaf 5 2 3) (.add (.leaf 1 2 4) (.leaf 2 2 5)))))
        (.add
         (.add
          (.add (.leaf 3 2 7) (.leaf 13 2 9))
          (.add (.leaf 11 2 10) (.add (.leaf 6 2 11) (.leaf 6 2 14))))
         (.add
          (.add (.leaf 2 3 4) (.add (.leaf 3 3 7) (.leaf 13 3 9)))
          (.add (.leaf 6 3 12) (.add (.leaf 6 3 14) (.leaf 10 3 15)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 4 5) (.leaf 3 4 6))
          (.add (.leaf 7 4 10) (.add (.leaf 10 4 12) (.leaf 8 4 13))))
         (.add
          (.add (.leaf 2 4 14) (.leaf 3 5 6))
          (.add (.leaf 10 5 11) (.add (.leaf 8 5 13) (.leaf 2 5 14)))))
        (.add
         (.add
          (.add (.leaf 6 5 15) (.leaf 2 6 7))
          (.add (.leaf 2 6 9) (.add (.leaf 1 6 11) (.leaf 1 6 12))))
         (.add
          (.add (.leaf 6 6 13) (.leaf 5 6 14))
          (.add (.leaf 4 7 9) (.add (.leaf 6 7 10) (.leaf 10 7 14))))))
       (.add
        (.add
         (.add
          (.add (.leaf 6 7 15) (.leaf 4 9 10))
          (.add (.leaf 3 9 11) (.add (.leaf 3 9 12) (.leaf 1 9 13))))
         (.add
          (.add (.leaf 11 9 14) (.leaf 4 9 15))
          (.add (.leaf 1 10 11) (.add (.leaf 2 10 12) (.leaf 1 10 13)))))
        (.add
         (.add
          (.add (.leaf 5 10 14) (.leaf 2 10 15))
          (.add (.leaf 5 11 13) (.add (.leaf 1 11 14) (.leaf 2 11 15))))
         (.add
          (.add (.leaf 5 12 13) (.add (.leaf 1 12 14) (.leaf 1 12 15)))
          (.add (.leaf 3 13 14) (.add (.leaf 1 13 15) (.leaf 5 14 15))))))))

theorem ok19_0 : Cert.ok nb19 none 81 witness19_0 = true := by
  decide +kernel

theorem impossible19 : RuledOut nb19 := rule ok19_0

def nb20 : Pattern := unpack 72464885814201815299449816376756089794752489301486010313097799278922859648

def witness20_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 3 7 7) (.leaf 3 8 8))
          (.add (.leaf 1 9 9) (.leaf 1 10 10)))
         (.add
          (.add (.leaf 1 11 11) (.leaf 1 12 12))
          (.add (.leaf 9 14 14) (.add (.leaf 1 15 15) (.leaf 2 0 2)))))
        (.add
         (.add
          (.add (.leaf 2 0 3) (.leaf 2 0 4))
          (.add (.leaf 2 0 5) (.leaf 14 0 7)))
         (.add
          (.add (.leaf 3 0 8) (.leaf 2 0 9))
          (.add (.leaf 9 0 10) (.add (.leaf 10 0 14) (.leaf 9 0 15))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 1 2) (.leaf 2 1 3))
          (.add (.leaf 2 1 4) (.leaf 2 1 5)))
         (.add
          (.add (.leaf 3 1 7) (.leaf 13 1 8))
          (.add (.leaf 2 1 9) (.add (.leaf 9 1 11) (.leaf 9 1 12)))))
        (.add
         (.add
          (.add (.leaf 10 1 14) (.leaf 1 2 3))
          (.add (.leaf 2 2 4) (.leaf 2 2 5)))
         (.add
          (.add (.leaf 1 2 7) (.leaf 1 2 8))
          (.add (.leaf 8 2 9) (.add (.leaf 7 2 10) (.leaf 7 2 11)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 4 2 14) (.leaf 2 3 4))
          (.add (.leaf 2 3 5) (.leaf 1 3 7)))
         (.add
          (.add (.leaf 1 3 8) (.leaf 8 3 9))
          (.add (.leaf 7 3 12) (.add (.leaf 4 3 14) (.leaf 7 3 15)))))
        (.add
         (.add
          (.add (.leaf 6 4 10) (.leaf 6 4 12))
          (.add (.leaf 6 5 11) (.leaf 6 5 15)))
         (.add
          (.add (.leaf 8 7 8) (.leaf 3 7 9))
          (.add (.leaf 5 7 10) (.add (.leaf 14 7 14) (.leaf 5 7 15))))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 8 9) (.leaf 5 8 11))
          (.add (.leaf 5 8 12) (.leaf 13 8 14)))
         (.add
          (.add (.leaf 2 9 10) (.leaf 2 9 11))
          (.add (.leaf 2 9 12) (.add (.leaf 9 9 14) (.leaf 2 9 15)))))
        (.add
         (.add
          (.add (.leaf 1 10 11) (.leaf 3 10 12))
          (.add (.leaf 4 10 14) (.add (.leaf 2 10 15) (.leaf 2 11 12))))
         (.add
          (.add (.leaf 3 11 14) (.leaf 3 11 15))
          (.add (.leaf 3 12 14) (.add (.leaf 1 12 15) (.leaf 4 14 15))))))))

theorem ok20_0 : Cert.ok nb20 none 63 witness20_0 = true := by
  decide +kernel

theorem impossible20 : RuledOut nb20 := rule ok20_0

def nb21 : Pattern := unpack 45940827638813736203115590638608380010825240873574334315864008129706462336

def witness21_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 4 0 0) (.leaf 3 1 1))
          (.add (.leaf 4 3 3) (.leaf 3 5 5)))
         (.add
          (.add (.leaf 3 7 7) (.leaf 10 8 8))
          (.add (.leaf 11 9 9) (.add (.leaf 1 13 13) (.leaf 1 14 14)))))
        (.add
         (.add
          (.add (.leaf 5 0 1) (.leaf 1 0 4))
          (.add (.leaf 2 0 5) (.add (.leaf 2 0 6) (.leaf 3 0 7))))
         (.add
          (.add (.leaf 3 0 8) (.leaf 3 0 10))
          (.add (.leaf 6 0 11) (.add (.leaf 1 0 13) (.leaf 1 0 14))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 0 15) (.leaf 2 1 2))
          (.add (.leaf 4 1 3) (.add (.leaf 2 1 6) (.leaf 2 1 7))))
         (.add
          (.add (.leaf 9 1 8) (.leaf 4 1 9))
          (.add (.leaf 7 1 11) (.add (.leaf 3 1 13) (.leaf 7 1 15)))))
        (.add
         (.add
          (.add (.leaf 3 2 3) (.leaf 1 2 4))
          (.add (.leaf 4 2 5) (.add (.leaf 1 2 6) (.leaf 6 2 8))))
         (.add
          (.add (.leaf 9 2 9) (.leaf 6 2 12))
          (.add (.leaf 10 2 13) (.add (.leaf 1 2 14) (.leaf 2 3 4)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 3 3 5) (.leaf 3 3 8))
          (.add (.leaf 6 3 9) (.add (.leaf 1 3 11) (.leaf 3 3 13))))
         (.add
          (.add (.leaf 4 3 14) (.leaf 6 3 15))
          (.add (.leaf 2 4 10) (.add (.leaf 2 4 12) (.leaf 3 4 15)))))
        (.add
         (.add
          (.add (.leaf 4 5 8) (.leaf 4 5 9))
          (.add (.leaf 4 5 10) (.add (.leaf 10 5 13) (.leaf 6 5 14))))
         (.add
          (.add (.leaf 1 6 7) (.leaf 4 6 11))
          (.add (.leaf 3 6 12) (.add (.leaf 3 6 14) (.leaf 1 7 8))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 7 10) (.leaf 3 7 11))
          (.add (.leaf 6 8 9) (.add (.leaf 4 8 11) (.leaf 1 8 12))))
         (.add
          (.add (.leaf 9 8 13) (.leaf 4 8 15))
          (.add (.leaf 3 9 12) (.add (.leaf 8 9 13) (.leaf 2 9 14)))))
        (.add
         (.add
          (.add (.leaf 3 9 15) (.leaf 1 10 11))
          (.add (.leaf 2 10 13) (.add (.leaf 1 10 14) (.leaf 1 11 12))))
         (.add
          (.add (.leaf 1 11 14) (.leaf 2 11 15))
          (.add (.leaf 2 12 13) (.add (.leaf 3 13 14) (.leaf 1 14 15))))))))

theorem ok21_0 : Cert.ok nb21 none 63 witness21_0 = true := by
  decide +kernel

theorem impossible21 : RuledOut nb21 := rule ok21_0

end LeapsInBounds.Proofs.BookRamsey418
