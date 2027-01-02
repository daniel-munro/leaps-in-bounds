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

def nb0 : Pattern := unpack 144883508289166041367194145296869101958950412059004892920554363524883680768

def witness0_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 4 0 1) (.leaf 5 0 2))
          (.add (.leaf 6 0 3) (.leaf 7 0 4)))
         (.add
          (.add (.leaf 8 0 5) (.leaf 2 0 6))
          (.add (.leaf 16 0 9) (.add (.leaf 20 0 10) (.leaf 16 0 11)))))
        (.add
         (.add
          (.add (.leaf 3 0 12) (.leaf 2 0 13))
          (.add (.leaf 7 1 2) (.add (.leaf 5 1 3) (.leaf 5 1 4))))
         (.add
          (.add (.leaf 5 1 5) (.leaf 6 1 6))
          (.add (.leaf 15 1 9) (.add (.leaf 15 1 12) (.leaf 1 1 13))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 1 14) (.leaf 16 1 15))
          (.add (.leaf 3 2 3) (.add (.leaf 7 2 4) (.leaf 3 2 5))))
         (.add
          (.add (.leaf 5 2 6) (.leaf 18 2 9))
          (.add (.leaf 1 2 10) (.add (.leaf 16 2 13) (.leaf 15 2 14)))))
        (.add
         (.add
          (.add (.leaf 4 2 15) (.leaf 2 3 4))
          (.add (.leaf 6 3 5) (.add (.leaf 5 3 6) (.leaf 1 3 9))))
         (.add
          (.add (.leaf 15 3 10) (.leaf 4 3 11))
          (.add (.leaf 17 3 12) (.add (.leaf 14 3 14) (.leaf 7 4 5)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 4 4 6) (.leaf 3 4 9))
          (.add (.leaf 15 4 10) (.add (.leaf 1 4 11) (.leaf 20 4 13))))
         (.add
          (.add (.leaf 15 4 15) (.leaf 6 5 6))
          (.add (.leaf 3 5 10) (.add (.leaf 21 5 11) (.leaf 16 5 12)))))
        (.add
         (.add
          (.add (.leaf 16 5 13) (.leaf 1 5 14))
          (.add (.leaf 1 5 15) (.add (.leaf 1 6 9) (.leaf 15 6 11))))
         (.add
          (.add (.leaf 3 6 12) (.leaf 2 6 13))
          (.add (.leaf 17 6 14) (.add (.leaf 15 6 15) (.leaf 7 9 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 9 11) (.leaf 3 9 12))
          (.add (.leaf 5 9 13) (.add (.leaf 5 9 14) (.leaf 6 9 15))))
         (.add
          (.add (.leaf 6 10 11) (.leaf 6 10 12))
          (.add (.leaf 6 10 13) (.add (.leaf 3 10 14) (.leaf 2 10 15)))))
        (.add
         (.add
          (.add (.leaf 7 11 12) (.leaf 7 11 13))
          (.add (.leaf 7 11 14) (.add (.leaf 3 11 15) (.leaf 2 12 13))))
         (.add
          (.add (.leaf 5 12 14) (.leaf 4 12 15))
          (.add (.leaf 5 13 14) (.add (.leaf 7 13 15) (.leaf 5 14 15))))))))

theorem ok0_0 : Cert.ok nb0 none 103 witness0_0 = true := by
  decide +kernel

theorem impossible0 : RuledOut nb0 := rule ok0_0

def nb1 : Pattern := unpack 134281778874117007954248333600189470857112657444248386169425351675649985792

def witness1_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 6 0 0) (.leaf 1 1 1))
          (.add (.leaf 7 2 2) (.add (.leaf 14 9 9) (.leaf 1 0 1))))
         (.add
          (.add (.leaf 1 0 2) (.leaf 2 0 3))
          (.add (.leaf 2 0 4) (.add (.leaf 2 0 5) (.leaf 2 0 6)))))
        (.add
         (.add
          (.add (.leaf 2 0 9) (.leaf 4 0 10))
          (.add (.leaf 4 0 11) (.add (.leaf 1 0 12) (.leaf 1 0 13))))
         (.add
          (.add (.leaf 1 0 14) (.leaf 1 0 15))
          (.add (.leaf 6 1 2) (.add (.leaf 5 1 3) (.leaf 4 1 4))))))
       (.add
        (.add
         (.add
          (.add (.leaf 5 1 5) (.leaf 4 1 6))
          (.add (.leaf 12 1 9) (.add (.leaf 15 1 12) (.leaf 14 1 13))))
         (.add
          (.add (.leaf 3 1 14) (.leaf 3 1 15))
          (.add (.leaf 5 2 3) (.add (.leaf 5 2 4) (.leaf 5 2 5)))))
        (.add
         (.add
          (.add (.leaf 5 2 6) (.leaf 12 2 9))
          (.add (.leaf 1 2 10) (.add (.leaf 1 2 11) (.leaf 3 2 12))))
         (.add
          (.add (.leaf 3 2 13) (.leaf 12 2 14))
          (.add (.leaf 12 2 15) (.add (.leaf 3 3 4) (.leaf 1 3 5)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 3 6) (.leaf 3 3 9))
          (.add (.leaf 8 3 10) (.add (.leaf 10 3 12) (.leaf 11 3 15))))
         (.add
          (.add (.leaf 1 4 5) (.leaf 2 4 6))
          (.add (.leaf 3 4 9) (.add (.leaf 8 4 10) (.leaf 10 4 13)))))
        (.add
         (.add
          (.add (.leaf 11 4 14) (.leaf 3 5 6))
          (.add (.leaf 3 5 9) (.add (.leaf 8 5 11) (.leaf 10 5 12))))
         (.add
          (.add (.leaf 11 5 14) (.leaf 3 6 9))
          (.add (.leaf 8 6 11) (.add (.leaf 10 6 13) (.leaf 11 6 15))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 9 10) (.leaf 1 9 11))
          (.add (.leaf 6 9 12) (.add (.leaf 6 9 13) (.leaf 6 9 14))))
         (.add
          (.add (.leaf 6 9 15) (.leaf 2 10 11))
          (.add (.leaf 2 10 12) (.add (.leaf 2 10 13) (.leaf 3 10 14)))))
        (.add
         (.add
          (.add (.leaf 3 10 15) (.leaf 2 11 12))
          (.add (.leaf 2 11 13) (.add (.leaf 3 11 14) (.leaf 3 11 15))))
         (.add
          (.add (.leaf 4 12 13) (.add (.leaf 3 12 14) (.leaf 3 12 15)))
          (.add (.leaf 3 13 14) (.add (.leaf 3 13 15) (.leaf 1 14 15))))))))

theorem ok1_0 : Cert.ok nb1 none 78 witness1_0 = true := by
  decide +kernel

theorem impossible1 : RuledOut nb1 := rule ok1_0

def nb2 : Pattern := unpack 134285984613456590189061697492962775850674143800255005815000801933451591936

def witness2_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 7 7) (.leaf 1 9 9))
          (.add (.leaf 4 1 2) (.leaf 1 1 3)))
         (.add
          (.add (.leaf 1 1 4) (.leaf 1 1 5))
          (.add (.leaf 1 1 6) (.leaf 5 1 9))))
        (.add
         (.add
          (.add (.leaf 4 1 10) (.leaf 4 1 11))
          (.add (.leaf 1 1 13) (.leaf 1 1 15)))
         (.add
          (.add (.leaf 1 2 3) (.leaf 1 2 4))
          (.add (.leaf 1 2 5) (.add (.leaf 1 2 6) (.leaf 5 2 9))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 2 10) (.leaf 1 2 11))
          (.add (.leaf 4 2 13) (.leaf 4 2 15)))
         (.add
          (.add (.leaf 1 3 4) (.leaf 1 3 5))
          (.add (.leaf 1 3 6) (.leaf 2 3 7))))
        (.add
         (.add
          (.add (.leaf 4 3 10) (.leaf 4 3 12))
          (.add (.leaf 1 3 14) (.leaf 4 3 15)))
         (.add
          (.add (.leaf 1 4 5) (.leaf 1 4 6))
          (.add (.leaf 2 4 7) (.add (.leaf 4 4 10) (.leaf 1 4 12)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 4 4 13) (.leaf 4 4 14))
          (.add (.leaf 1 5 6) (.leaf 2 5 7)))
         (.add
          (.add (.leaf 4 5 11) (.leaf 4 5 12))
          (.add (.leaf 4 5 13) (.leaf 1 5 14))))
        (.add
         (.add
          (.add (.leaf 2 6 7) (.leaf 4 6 11))
          (.add (.leaf 1 6 12) (.leaf 4 6 14)))
         (.add
          (.add (.leaf 4 6 15) (.leaf 1 7 9))
          (.add (.leaf 5 7 12) (.add (.leaf 5 7 14) (.leaf 2 9 10))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 9 11) (.leaf 2 9 13))
          (.add (.leaf 2 9 15) (.leaf 1 10 11)))
         (.add
          (.add (.leaf 1 10 12) (.leaf 1 10 13))
          (.add (.leaf 1 10 14) (.add (.leaf 1 10 15) (.leaf 1 11 12)))))
        (.add
         (.add
          (.add (.leaf 1 11 13) (.leaf 1 11 14))
          (.add (.leaf 1 11 15) (.leaf 1 12 13)))
         (.add
          (.add (.leaf 4 12 14) (.leaf 1 12 15))
          (.add (.leaf 1 13 14) (.add (.leaf 1 13 15) (.leaf 1 14 15))))))))

theorem ok2_0 : Cert.ok nb2 none 26 witness2_0 = true := by
  decide +kernel

theorem impossible2 : RuledOut nb2 := rule ok2_0

def nb3 : Pattern := unpack 65380890224650668147039042021701273633892237685198943674529547450442615040

def witness3_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 6 8 8) (.leaf 6 0 1))
          (.add (.leaf 6 0 2) (.leaf 6 0 5)))
         (.add
          (.add (.leaf 6 0 6) (.leaf 11 0 8))
          (.add (.leaf 17 0 11) (.leaf 6 0 14))))
        (.add
         (.add
          (.add (.leaf 17 0 15) (.leaf 3 1 3))
          (.add (.leaf 3 1 4) (.leaf 1 1 5)))
         (.add
          (.add (.leaf 6 1 6) (.leaf 8 1 9))
          (.add (.leaf 8 1 10) (.add (.leaf 15 1 11) (.leaf 2 1 15))))))
       (.add
        (.add
         (.add
          (.add (.leaf 3 2 3) (.leaf 3 2 4))
          (.add (.leaf 7 2 5) (.leaf 1 2 6)))
         (.add
          (.add (.leaf 8 2 9) (.leaf 1 2 11))
          (.add (.leaf 8 2 12) (.add (.leaf 16 2 15) (.leaf 10 3 4)))))
        (.add
         (.add
          (.add (.leaf 3 3 5) (.leaf 3 3 6))
          (.add (.leaf 6 3 8) (.leaf 15 3 9)))
         (.add
          (.add (.leaf 2 3 10) (.leaf 2 3 12))
          (.add (.leaf 15 3 13) (.add (.leaf 17 3 14) (.leaf 3 4 5)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 3 4 6) (.leaf 6 4 8))
          (.add (.leaf 2 4 9) (.leaf 15 4 10)))
         (.add
          (.add (.leaf 15 4 12) (.leaf 2 4 13))
          (.add (.leaf 17 4 14) (.add (.leaf 1 5 6) (.leaf 9 5 10)))))
        (.add
         (.add
          (.add (.leaf 2 5 11) (.leaf 9 5 13))
          (.add (.leaf 15 5 15) (.leaf 15 6 11)))
         (.add
          (.add (.leaf 9 6 12) (.leaf 8 6 13))
          (.add (.leaf 2 6 15) (.add (.leaf 6 8 11) (.leaf 11 8 14))))))
       (.add
        (.add
         (.add
          (.add (.leaf 6 8 15) (.leaf 3 9 11))
          (.add (.leaf 6 9 13) (.leaf 6 9 14)))
         (.add
          (.add (.leaf 3 9 15) (.leaf 3 10 11))
          (.add (.leaf 6 10 12) (.add (.leaf 1 10 13) (.leaf 6 10 14)))))
        (.add
         (.add
          (.add (.leaf 3 10 15) (.leaf 3 11 12))
          (.add (.leaf 3 11 13) (.leaf 10 11 15)))
         (.add
          (.add (.leaf 1 12 13) (.leaf 6 12 14))
          (.add (.leaf 3 12 15) (.add (.leaf 6 13 14) (.leaf 3 13 15))))))))

theorem ok3_0 : Cert.ok nb3 none 83 witness3_0 = true := by
  decide +kernel

theorem impossible3 : RuledOut nb3 := rule ok3_0

def nb4 : Pattern := unpack 65374015438250544746055585288471501265624031051870718027182902204027683072

def witness4_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 13 0 0) (.leaf 2 7 7))
          (.add (.leaf 2 8 8) (.add (.leaf 13 11 11) (.leaf 2 0 1))))
         (.add
          (.add (.leaf 5 0 2) (.add (.leaf 5 0 3) (.leaf 5 0 4)))
          (.add (.leaf 5 0 5) (.add (.leaf 2 0 6) (.leaf 1 0 7)))))
        (.add
         (.add
          (.add (.leaf 3 0 8) (.add (.leaf 2 0 9) (.leaf 2 0 10)))
          (.add (.leaf 5 0 11) (.add (.leaf 2 0 12) (.leaf 2 0 13))))
         (.add
          (.add (.leaf 9 0 14) (.add (.leaf 9 0 15) (.leaf 3 1 2)))
          (.add (.leaf 3 1 3) (.add (.leaf 3 1 4) (.leaf 3 1 5))))))
       (.add
        (.add
         (.add
          (.add (.leaf 4 1 6) (.leaf 1 1 7))
          (.add (.leaf 10 1 9) (.add (.leaf 10 1 10) (.leaf 9 1 11))))
         (.add
          (.add (.leaf 1 1 12) (.add (.leaf 1 1 13) (.leaf 2 2 3)))
          (.add (.leaf 2 2 4) (.add (.leaf 3 2 5) (.leaf 3 2 6)))))
        (.add
         (.add
          (.add (.leaf 9 2 9) (.add (.leaf 2 2 11) (.leaf 9 2 12)))
          (.add (.leaf 1 2 14) (.add (.leaf 10 2 15) (.leaf 3 3 4))))
         (.add
          (.add (.leaf 2 3 5) (.add (.leaf 3 3 6) (.leaf 9 3 9)))
          (.add (.leaf 2 3 11) (.add (.leaf 9 3 13) (.leaf 10 3 14)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 3 15) (.leaf 2 4 5))
          (.add (.leaf 3 4 6) (.add (.leaf 9 4 10) (.leaf 2 4 11))))
         (.add
          (.add (.leaf 9 4 12) (.add (.leaf 10 4 14) (.leaf 1 4 15)))
          (.add (.leaf 3 5 6) (.add (.leaf 9 5 10) (.leaf 2 5 11)))))
        (.add
         (.add
          (.add (.leaf 9 5 13) (.add (.leaf 1 5 14) (.leaf 10 5 15)))
          (.add (.leaf 1 6 7) (.add (.leaf 1 6 9) (.leaf 1 6 10))))
         (.add
          (.add (.leaf 9 6 11) (.add (.leaf 10 6 12) (.leaf 10 6 13)))
          (.add (.leaf 2 7 8) (.add (.leaf 3 7 11) (.leaf 1 8 11))))))
       (.add
        (.add
         (.add
          (.add (.leaf 1 8 14) (.leaf 1 8 15))
          (.add (.leaf 3 9 10) (.add (.leaf 5 9 11) (.leaf 2 9 12))))
         (.add
          (.add (.leaf 2 9 13) (.add (.leaf 3 9 14) (.leaf 3 9 15)))
          (.add (.leaf 5 10 11) (.add (.leaf 2 10 12) (.leaf 2 10 13)))))
        (.add
         (.add
          (.add (.leaf 3 10 14) (.add (.leaf 3 10 15) (.leaf 5 11 12)))
          (.add (.leaf 5 11 13) (.add (.leaf 2 11 14) (.leaf 2 11 15))))
         (.add
          (.add (.leaf 3 12 13) (.add (.leaf 3 12 14) (.leaf 3 12 15)))
          (.add (.leaf 3 13 14) (.add (.leaf 3 13 15) (.leaf 4 14 15))))))))

theorem ok4_0 : Cert.ok nb4 none 80 witness4_0 = true := by
  decide +kernel

theorem impossible4 : RuledOut nb4 := rule ok4_0

def nb5 : Pattern := unpack 289767016578332082734388290593738204524021813063119835958862945500518154496

def witness5_0 : Cert :=
  (.add
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 6 1 2) (.leaf 6 1 3))
          (.add (.leaf 6 1 4) (.add (.leaf 5 1 5) (.leaf 4 1 6))))
         (.add
          (.add (.leaf 4 1 7) (.leaf 19 1 9))
          (.add (.leaf 19 1 10) (.add (.leaf 16 1 11) (.leaf 2 1 12)))))
        (.add
         (.add
          (.add (.leaf 2 1 13) (.leaf 2 1 14))
          (.add (.leaf 2 1 15) (.add (.leaf 8 2 3) (.leaf 6 2 4))))
         (.add
          (.add (.leaf 8 2 5) (.add (.leaf 5 2 6) (.leaf 5 2 7)))
          (.add (.leaf 21 2 9) (.add (.leaf 1 2 10) (.leaf 16 2 12))))))
       (.add
        (.add
         (.add
          (.add (.leaf 2 2 13) (.leaf 1 2 14))
          (.add (.leaf 19 2 15) (.add (.leaf 6 3 4) (.leaf 7 3 5))))
         (.add
          (.add (.leaf 7 3 6) (.add (.leaf 6 3 7) (.leaf 18 3 9)))
          (.add (.leaf 1 3 10) (.add (.leaf 1 3 12) (.leaf 20 3 13)))))
        (.add
         (.add
          (.add (.leaf 20 3 14) (.leaf 2 3 15))
          (.add (.leaf 5 4 5) (.add (.leaf 5 4 6) (.leaf 6 4 7))))
         (.add
          (.add (.leaf 1 4 9) (.add (.leaf 19 4 10) (.leaf 2 4 11)))
          (.add (.leaf 19 4 12) (.add (.leaf 1 4 13) (.leaf 17 4 14)))))))
      (.add
       (.add
        (.add
         (.add
          (.add (.leaf 1 4 15) (.leaf 3 5 6))
          (.add (.leaf 5 5 7) (.add (.leaf 4 5 9) (.leaf 18 5 10))))
         (.add
          (.add (.leaf 1 5 12) (.leaf 17 5 13))
          (.add (.leaf 2 5 14) (.add (.leaf 20 5 15) (.leaf 5 6 7)))))
        (.add
         (.add
          (.add (.leaf 1 6 9) (.leaf 15 6 11))
          (.add (.leaf 16 6 12) (.add (.leaf 16 6 13) (.leaf 2 6 14))))
         (.add
          (.add (.leaf 1 7 9) (.add (.leaf 1 7 10) (.leaf 17 7 11)))
          (.add (.leaf 3 7 12) (.add (.leaf 2 7 13) (.leaf 19 7 14))))))
       (.add
        (.add
         (.add
          (.add (.leaf 16 7 15) (.leaf 7 9 10))
          (.add (.leaf 4 9 11) (.add (.leaf 4 9 12) (.leaf 6 9 13))))
         (.add
          (.add (.leaf 5 9 14) (.add (.leaf 9 9 15) (.leaf 6 10 11)))
          (.add (.leaf 7 10 12) (.add (.leaf 4 10 13) (.leaf 5 10 14)))))
        (.add
         (.add
          (.add (.leaf 7 10 15) (.leaf 6 11 12))
          (.add (.leaf 4 11 13) (.add (.leaf 6 11 14) (.leaf 4 11 15))))
         (.add
          (.add (.leaf 3 12 13) (.add (.leaf 5 12 14) (.leaf 4 12 15)))
          (.add (.leaf 7 13 14) (.add (.leaf 6 13 15) (.leaf 6 14 15))))))))

theorem ok5_0 : Cert.ok nb5 none 114 witness5_0 = true := by
  decide +kernel

theorem impossible5 : RuledOut nb5 := rule ok5_0

end LeapsInBounds.Proofs.BookRamsey418
