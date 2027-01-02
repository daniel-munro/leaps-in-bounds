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

def nb6 : Pattern := unpack 74213615784946821949726170510800181429869773004557022226002984991465671936

def witness6_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 3 0 0) (.leaf 8 1 1))
          (.add (.leaf 8 2 2) (.add (.leaf 3 3 3) (.leaf 1 5 5))))
         (.add
          (.add (.leaf 1 6 6) (.leaf 12 8 8))
          (.add (.leaf 12 9 9) (.add (.leaf 11 14 14) (.leaf 2 0 1)))))
        (.add
         (.add
          (.add (.leaf 7 0 2) (.leaf 2 0 5))
          (.add (.leaf 4 0 6) (.add (.leaf 6 0 8) (.leaf 2 0 9))))
         (.add
          (.add (.leaf 4 0 10) (.add (.leaf 11 0 11) (.leaf 1 0 12)))
          (.add (.leaf 3 0 14) (.add (.leaf 7 1 2) (.leaf 7 1 3))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 1 4) (.leaf 3 1 5))
          (.add (.leaf 6 1 8) (.add (.leaf 6 1 9) (.leaf 2 1 11))))
         (.add
          (.add (.leaf 7 1 12) (.leaf 1 1 14))
          (.add (.leaf 10 1 15) (.add (.leaf 2 2 3) (.leaf 1 2 4)))))
        (.add
         (.add
          (.add (.leaf 3 2 6) (.leaf 6 2 8))
          (.add (.leaf 6 2 9) (.add (.leaf 9 2 11) (.leaf 6 2 12))))
         (.add
          (.add (.leaf 1 2 14) (.add (.leaf 2 2 15) (.leaf 4 3 5)))
          (.add (.leaf 2 3 6) (.add (.leaf 2 3 8) (.leaf 6 3 9)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 3 12) (.leaf 4 3 13))
          (.add (.leaf 3 3 14) (.add (.leaf 11 3 15) (.leaf 1 4 5))))
         (.add
          (.add (.leaf 1 4 6) (.leaf 1 4 8))
          (.add (.leaf 1 4 9) (.add (.leaf 3 4 10) (.leaf 3 4 12)))))
        (.add
         (.add
          (.add (.leaf 3 4 13) (.leaf 1 4 14))
          (.add (.leaf 2 5 8) (.add (.leaf 1 5 9) (.leaf 5 5 10))))
         (.add
          (.add (.leaf 4 5 14) (.add (.leaf 7 5 15) (.leaf 1 6 8)))
          (.add (.leaf 2 6 9) (.add (.leaf 6 6 11) (.leaf 5 6 13))))))
       (.add
        (.add
         (.add
          (.add (.leaf 4 6 14) (.leaf 3 8 9))
          (.add (.leaf 2 8 10) (.add (.leaf 6 8 11) (.leaf 3 8 12))))
         (.add
          (.add (.leaf 2 8 14) (.add (.leaf 3 8 15) (.leaf 3 9 11)))
          (.add (.leaf 3 9 12) (.add (.leaf 2 9 13) (.leaf 2 9 14)))))
        (.add
         (.add
          (.add (.leaf 6 9 15) (.leaf 2 10 11))
          (.add (.leaf 3 10 14) (.add (.leaf 2 10 15) (.leaf 2 11 12))))
         (.add
          (.add (.leaf 2 11 13) (.add (.leaf 3 11 14) (.leaf 2 12 15)))
          (.add (.leaf 3 13 14) (.add (.leaf 2 13 15) (.leaf 3 14 15))))))))

theorem ok6_0 : Cert.ok nb6 none 80 witness6_0 = true := by
  decide +kernel

theorem impossible6 : RuledOut nb6 := rule ok6_0

def nb7 : Pattern := unpack 964704536430785058138544961274525721629272062472764372530701350862923500800

def witness7_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 12 3 3) (.leaf 3 5 5))
          (.add (.leaf 8 7 7) (.add (.leaf 8 8 8) (.leaf 6 9 9))))
         (.add
          (.add (.leaf 3 11 11) (.add (.leaf 2 0 1) (.leaf 2 0 2)))
          (.add (.leaf 1 0 3) (.add (.leaf 1 0 5) (.leaf 1 0 6)))))
        (.add
         (.add
          (.add (.leaf 5 0 8) (.leaf 1 0 9))
          (.add (.leaf 4 0 10) (.add (.leaf 5 0 11) (.leaf 1 0 15))))
         (.add
          (.add (.leaf 3 1 3) (.add (.leaf 2 1 4) (.leaf 4 1 5)))
          (.add (.leaf 1 1 6) (.add (.leaf 9 1 8) (.leaf 6 1 9))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 1 10) (.leaf 6 1 13))
          (.add (.leaf 11 1 15) (.add (.leaf 6 2 3) (.leaf 3 2 4))))
         (.add
          (.add (.leaf 1 2 6) (.add (.leaf 7 2 7) (.leaf 1 2 8)))
          (.add (.leaf 10 2 9) (.add (.leaf 8 2 11) (.leaf 11 2 12)))))
        (.add
         (.add
          (.add (.leaf 1 2 14) (.leaf 1 2 15))
          (.add (.leaf 2 3 5) (.add (.leaf 2 3 7) (.leaf 2 3 8))))
         (.add
          (.add (.leaf 9 3 9) (.add (.leaf 2 3 11) (.leaf 3 3 12)))
          (.add (.leaf 1 3 14) (.add (.leaf 6 3 15) (.leaf 3 4 7)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 4 8) (.leaf 1 4 9))
          (.add (.leaf 3 4 10) (.add (.leaf 6 4 12) (.leaf 4 4 13))))
         (.add
          (.add (.leaf 1 5 6) (.add (.leaf 2 5 7) (.leaf 2 5 8)))
          (.add (.leaf 4 5 9) (.add (.leaf 4 5 10) (.leaf 5 5 14)))))
        (.add
         (.add
          (.add (.leaf 8 5 15) (.leaf 2 6 7))
          (.add (.leaf 4 6 11) (.add (.leaf 1 6 12) (.leaf 3 6 13))))
         (.add
          (.add (.leaf 4 6 14) (.add (.leaf 4 7 9) (.leaf 2 7 11)))
          (.add (.leaf 9 7 12) (.add (.leaf 1 7 13) (.leaf 5 7 14))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 7 15) (.leaf 4 8 9))
          (.add (.leaf 2 8 10) (.add (.leaf 2 8 11) (.leaf 3 8 13))))
         (.add
          (.add (.leaf 7 8 15) (.add (.leaf 4 9 11) (.leaf 6 9 12)))
          (.add (.leaf 1 9 13) (.add (.leaf 1 9 14) (.leaf 10 9 15)))))
        (.add
         (.add
          (.add (.leaf 1 10 11) (.leaf 1 10 12))
          (.add (.leaf 1 10 14) (.add (.leaf 1 10 15) (.leaf 4 11 12))))
         (.add
          (.add (.leaf 1 11 13) (.add (.leaf 1 11 14) (.leaf 2 12 13)))
          (.add (.leaf 2 12 14) (.add (.leaf 2 13 15) (.leaf 2 14 15))))))))

theorem ok7_0 : Cert.ok nb7 none 70 witness7_0 = true := by
  decide +kernel

theorem impossible7 : RuledOut nb7 := rule ok7_0

def nb8 : Pattern := unpack 144887498355517367849043230260527931525947588629706190088192607013046324480

def witness8_0 : Cert :=
  (.add
      (.add
       (.add
        (.leaf 1 3 3)
        (.add
         (.leaf 1 14 14)
         (.leaf 1 3 7)))
       (.add
        (.leaf 1 3 9)
        (.add
         (.leaf 1 3 12)
         (.leaf 1 3 14))))
      (.add
       (.add
        (.leaf 1 7 9)
        (.add
         (.leaf 1 7 12)
         (.leaf 1 7 14)))
       (.add
        (.leaf 1 9 12)
        (.add
         (.leaf 1 9 14)
         (.leaf 1 12 14)))))

theorem ok8_0 : Cert.ok nb8 none 3 witness8_0 = true := by
  decide +kernel

theorem impossible8 : RuledOut nb8 := rule ok8_0

def nb9 : Pattern := unpack 45940827534324196825287409346083924435766648908445855323321709767161810176

def witness9_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 8 1 1) (.leaf 1 2 2))
          (.add (.leaf 1 3 3) (.add (.leaf 11 7 7) (.leaf 12 8 8))))
         (.add
          (.add (.leaf 11 9 9) (.leaf 1 11 11))
          (.add (.leaf 6 0 1) (.add (.leaf 2 0 4) (.leaf 2 0 5)))))
        (.add
         (.add
          (.add (.leaf 3 0 6) (.leaf 9 0 7))
          (.add (.leaf 12 0 8) (.add (.leaf 1 0 9) (.leaf 9 0 10))))
         (.add
          (.add (.leaf 14 0 11) (.leaf 1 0 13))
          (.add (.leaf 1 0 15) (.add (.leaf 6 1 2) (.leaf 6 1 3))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 1 4) (.leaf 1 1 5))
          (.add (.leaf 3 1 7) (.add (.leaf 10 1 8) (.leaf 6 1 9))))
         (.add
          (.add (.leaf 1 1 10) (.leaf 4 1 11))
          (.add (.leaf 8 1 13) (.add (.leaf 8 1 15) (.leaf 2 2 3)))))
        (.add
         (.add
          (.add (.leaf 2 2 5) (.leaf 1 2 6))
          (.add (.leaf 2 2 8) (.add (.leaf 5 2 9) (.leaf 3 2 12))))
         (.add
          (.add (.leaf 7 2 13) (.add (.leaf 1 2 15) (.leaf 2 3 4)))
          (.add (.leaf 1 3 6) (.add (.leaf 2 3 8) (.leaf 5 3 9)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 3 13) (.leaf 3 3 14))
          (.add (.leaf 7 3 15) (.add (.leaf 2 4 5) (.leaf 1 4 9))))
         (.add
          (.add (.leaf 5 4 10) (.leaf 3 4 12))
          (.add (.leaf 4 4 15) (.add (.leaf 1 5 9) (.leaf 5 5 10)))))
        (.add
         (.add
          (.add (.leaf 4 5 13) (.leaf 3 5 14))
          (.add (.leaf 3 6 7) (.add (.leaf 3 6 8) (.leaf 1 6 9))))
         (.add
          (.add (.leaf 7 6 11) (.leaf 4 6 12))
          (.add (.leaf 4 6 14) (.add (.leaf 7 7 8) (.leaf 2 7 9))))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 7 10) (.leaf 9 7 11))
          (.add (.leaf 4 8 9) (.add (.leaf 3 8 10) (.leaf 10 8 11))))
         (.add
          (.add (.leaf 4 8 13) (.leaf 4 8 15))
          (.add (.leaf 2 9 11) (.add (.leaf 1 9 12) (.leaf 4 9 13)))))
        (.add
         (.add
          (.add (.leaf 1 9 14) (.leaf 4 9 15))
          (.add (.leaf 4 10 11) (.add (.leaf 1 10 12) (.leaf 1 10 14))))
         (.add
          (.add (.leaf 2 11 12) (.add (.leaf 2 11 14) (.leaf 2 12 13)))
          (.add (.leaf 1 12 14) (.add (.leaf 2 13 15) (.leaf 2 14 15))))))))

theorem ok9_0 : Cert.ok nb9 none 74 witness9_0 = true := by
  decide +kernel

theorem impossible9 : RuledOut nb9 := rule ok9_0

def nb10 : Pattern := unpack 257962313599883707027062331761025153680513694943196314472711404586205711616

def witness10_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 4 3 3) (.leaf 1 4 4))
          (.add (.leaf 1 5 5) (.add (.leaf 1 6 6) (.leaf 1 7 7))))
         (.add
          (.add (.leaf 2 8 8) (.leaf 20 9 9))
          (.add (.leaf 4 0 1) (.add (.leaf 1 0 2) (.leaf 1 0 3)))))
        (.add
         (.add
          (.add (.leaf 1 0 4) (.leaf 1 0 5))
          (.add (.leaf 1 0 6) (.add (.leaf 1 0 7) (.leaf 7 0 8))))
         (.add
          (.add (.leaf 4 0 9) (.leaf 4 0 10))
          (.add (.leaf 4 0 11) (.add (.leaf 1 1 2) (.leaf 1 1 3))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 1 4) (.leaf 1 1 5))
          (.add (.leaf 1 1 6) (.add (.leaf 1 1 7) (.leaf 7 1 8))))
         (.add
          (.add (.leaf 4 1 9) (.leaf 4 1 14))
          (.add (.leaf 4 1 15) (.add (.leaf 3 2 3) (.leaf 3 2 4)))))
        (.add
         (.add
          (.add (.leaf 3 2 5) (.leaf 3 2 6))
          (.add (.leaf 3 2 7) (.add (.leaf 9 2 9) (.leaf 7 2 12))))
         (.add
          (.add (.leaf 7 2 13) (.leaf 2 3 8))
          (.add (.leaf 3 3 9) (.add (.leaf 1 3 12) (.leaf 1 3 13)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 2 4 6) (.leaf 3 4 9))
          (.add (.leaf 2 4 10) (.add (.leaf 6 4 12) (.leaf 2 4 15))))
         (.add
          (.add (.leaf 2 5 7) (.leaf 3 5 9))
          (.add (.leaf 2 5 10) (.add (.leaf 6 5 13) (.leaf 2 5 14)))))
        (.add
         (.add
          (.add (.leaf 3 6 9) (.leaf 2 6 11))
          (.add (.leaf 6 6 12) (.add (.leaf 2 6 14) (.leaf 3 7 9))))
         (.add
          (.add (.leaf 2 7 11) (.leaf 6 7 13))
          (.add (.leaf 2 7 15) (.add (.leaf 5 8 9) (.leaf 2 8 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 8 11) (.leaf 2 8 14))
          (.add (.leaf 2 8 15) (.add (.leaf 2 9 10) (.leaf 2 9 11))))
         (.add
          (.add (.leaf 7 9 12) (.leaf 7 9 13))
          (.add (.leaf 2 9 14) (.add (.leaf 2 9 15) (.leaf 2 10 11)))))
        (.add
         (.add
          (.add (.leaf 1 10 12) (.leaf 1 10 13))
          (.add (.leaf 1 11 12) (.add (.leaf 1 11 13) (.leaf 2 12 13))))
         (.add
          (.add (.leaf 1 12 14) (.leaf 1 12 15))
          (.add (.leaf 1 13 14) (.add (.leaf 1 13 15) (.leaf 2 14 15))))))))

theorem ok10_0 : Cert.ok nb10 none 52 witness10_0 = true := by
  decide +kernel

theorem impossible10 : RuledOut nb10 := rule ok10_0

def nb11 : Pattern := unpack 257964092929216102541170456613635786420684940372792733488342843345837493504

def witness11_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 4 2 2) (.leaf 9 3 3))
          (.add (.leaf 7 5 5) (.add (.leaf 7 7 7) (.leaf 2 8 8))))
         (.add
          (.add (.leaf 22 9 9) (.add (.leaf 3 0 1) (.leaf 1 0 4)))
          (.add (.leaf 2 0 5) (.add (.leaf 1 0 6) (.leaf 2 0 7)))))
        (.add
         (.add
          (.add (.leaf 6 0 8) (.leaf 1 0 9))
          (.add (.leaf 5 0 10) (.add (.leaf 5 0 11) (.leaf 1 0 14))))
         (.add
          (.add (.leaf 1 1 4) (.add (.leaf 2 1 5) (.leaf 1 1 6)))
          (.add (.leaf 2 1 7) (.add (.leaf 6 1 8) (.leaf 1 1 9))))))
       (.add
        (.add
         (.add
          (.add (.leaf 5 1 13) (.leaf 1 1 14))
          (.add (.leaf 5 1 15) (.add (.leaf 6 2 3) (.leaf 11 2 5))))
         (.add
          (.add (.leaf 11 2 7) (.add (.leaf 16 2 9) (.leaf 3 2 12)))
          (.add (.leaf 22 2 14) (.add (.leaf 1 3 4) (.leaf 1 3 5)))))
        (.add
         (.add
          (.add (.leaf 1 3 6) (.leaf 1 3 7))
          (.add (.leaf 1 3 8) (.add (.leaf 8 3 9) (.leaf 5 3 12))))
         (.add
          (.add (.leaf 5 3 14) (.add (.leaf 1 4 5) (.leaf 4 4 6)))
          (.add (.leaf 1 4 7) (.add (.leaf 4 4 9) (.leaf 6 4 10)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 7 4 12) (.leaf 6 4 15))
          (.add (.leaf 1 5 6) (.add (.leaf 9 5 7) (.leaf 10 5 9))))
         (.add
          (.add (.leaf 7 5 10) (.add (.leaf 7 5 13) (.leaf 22 5 14)))
          (.add (.leaf 1 6 7) (.add (.leaf 4 6 9) (.leaf 6 6 11)))))
        (.add
         (.add
          (.add (.leaf 7 6 12) (.leaf 6 6 13))
          (.add (.leaf 10 7 9) (.add (.leaf 7 7 11) (.leaf 22 7 14))))
         (.add
          (.add (.leaf 7 7 15) (.add (.leaf 2 8 9) (.leaf 2 8 10)))
          (.add (.leaf 2 8 11) (.add (.leaf 2 8 13) (.leaf 1 8 14))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 8 15) (.leaf 2 9 10))
          (.add (.leaf 2 9 11) (.add (.leaf 9 9 12) (.leaf 2 9 13))))
         (.add
          (.add (.leaf 22 9 14) (.add (.leaf 2 9 15) (.leaf 1 10 11)))
          (.add (.leaf 1 10 12) (.add (.leaf 2 10 13) (.leaf 3 10 14)))))
        (.add
         (.add
          (.add (.leaf 2 10 15) (.leaf 1 11 12))
          (.add (.leaf 2 11 13) (.add (.leaf 3 11 14) (.leaf 2 11 15))))
         (.add
          (.add (.leaf 1 12 13) (.add (.leaf 3 12 14) (.leaf 1 12 15)))
          (.add (.leaf 3 13 14) (.add (.leaf 1 13 15) (.leaf 3 14 15))))))))

theorem ok11_0 : Cert.ok nb11 none 91 witness11_0 = true := by
  decide +kernel

theorem impossible11 : RuledOut nb11 := rule ok11_0

end LeapsInBounds.Proofs.BookRamsey418
