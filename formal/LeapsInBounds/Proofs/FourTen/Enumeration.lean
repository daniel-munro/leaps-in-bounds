module
public import LeapsInBounds.Proofs.FourTen.Residual
public import LeapsInBounds.Proofs.FourTen.Rows00
public import LeapsInBounds.Proofs.FourTen.Rows01
public import LeapsInBounds.Proofs.FourTen.Rows02
public import LeapsInBounds.Proofs.FourTen.Rows03
public import LeapsInBounds.Proofs.FourTen.Rows04
public import LeapsInBounds.Proofs.FourTen.Rows05
public import LeapsInBounds.Proofs.FourTen.Rows06
public import LeapsInBounds.Proofs.FourTen.Rows07
public import LeapsInBounds.Proofs.FourTen.Rows08
public import LeapsInBounds.Proofs.FourTen.Rows09
public import LeapsInBounds.Proofs.FourTen.Rows10
public import LeapsInBounds.Proofs.FourTen.Rows11
public import LeapsInBounds.Proofs.FourTen.Rows12
public import LeapsInBounds.Proofs.FourTen.Rows13
public import LeapsInBounds.Proofs.FourTen.Rows14
public import LeapsInBounds.Proofs.FourTen.Rows15
public import LeapsInBounds.Proofs.FourTen.Rows16
public import LeapsInBounds.Proofs.FourTen.Rows17
public import LeapsInBounds.Proofs.FourTen.Rows18
public import LeapsInBounds.Proofs.FourTen.Rows19
public import LeapsInBounds.Proofs.FourTen.Rows20
public import LeapsInBounds.Proofs.FourTen.Rows21
public import LeapsInBounds.Proofs.FourTen.Rows22
public import LeapsInBounds.Proofs.FourTen.Rows23
public import LeapsInBounds.Proofs.FourTen.Rows24
public import LeapsInBounds.Proofs.FourTen.Rows25
public import LeapsInBounds.Proofs.FourTen.Rows26
public import LeapsInBounds.Proofs.FourTen.Rows27
public import LeapsInBounds.Proofs.FourTen.Rows28
public import LeapsInBounds.Proofs.FourTen.Rows29
public import LeapsInBounds.Proofs.FourTen.Rows30
public import LeapsInBounds.Proofs.FourTen.Rows31
public import LeapsInBounds.Proofs.FourTen.Rows32
public import LeapsInBounds.Proofs.FourTen.Rows33
public import LeapsInBounds.Proofs.FourTen.Rows34
public import LeapsInBounds.Proofs.FourTen.Rows35
public import LeapsInBounds.Proofs.FourTen.Rows36
public import LeapsInBounds.Proofs.FourTen.Rows37
public import LeapsInBounds.Proofs.FourTen.Rows38
public import LeapsInBounds.Proofs.FourTen.Rows39
public import LeapsInBounds.Proofs.FourTen.Rows40
public import LeapsInBounds.Proofs.FourTen.Rows41
public import LeapsInBounds.Proofs.FourTen.Rows42
public import LeapsInBounds.Proofs.FourTen.Rows43
public import LeapsInBounds.Proofs.FourTen.Rows44

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def jobs : List (List Job) := [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,set14,set15,set16,set17,set18,set19,set20,set21,set22,set23,set24,set25,set26,set27,set28,set29,set30,set31,set32,set33,set34,set35,set36,set37,set38,set39,set40,set41,set42,set43,set44,set45,set46,set47,set48,set49,set50,set51,set52,set53,set54,set55,set56,set57,set58,set59,set60,set61,set62,set63,set64,set65,set66,set67,set68,set69,set70,set71,set72,set73,set74,set75,set76,set77,set78,set79,set80,set81,set82,set83,set84,set85,set86,set87,set88,set89,set90,set91,set92,set93,set94,set95,set96,set97,set98,set99,set100,set101,set102,set103,set104,set105,set106,set107,set108,set109,set110,set111,set112,set113,set114,set115,set116,set117,set118,set119,set120,set121,set122,set123,set124,set125,set126,set127,set128,set129,set130,set131,set132]
theorem all_jobs : AllJobs jobs :=
  .cons done0 (.cons done1 (.cons done2 (.cons done3 (.cons done4 (.cons done5 (.cons done6 (.cons done7 (.cons done8 (.cons done9 (.cons done10 (.cons done11 (.cons done12 (.cons done13 (.cons done14 (.cons done15 (.cons done16 (.cons done17 (.cons done18 (.cons done19 (.cons done20 (.cons done21 (.cons done22 (.cons done23 (.cons done24 (.cons done25 (.cons done26 (.cons done27 (.cons done28 (.cons done29 (.cons done30 (.cons done31 (.cons done32 (.cons done33 (.cons done34 (.cons done35 (.cons done36 (.cons done37 (.cons done38 (.cons done39 (.cons done40 (.cons done41 (.cons done42 (.cons done43 (.cons done44 (.cons done45 (.cons done46 (.cons done47 (.cons done48 (.cons done49 (.cons done50 (.cons done51 (.cons done52 (.cons done53 (.cons done54 (.cons done55 (.cons done56 (.cons done57 (.cons done58 (.cons done59 (.cons done60 (.cons done61 (.cons done62 (.cons done63 (.cons done64 (.cons done65 (.cons done66 (.cons done67 (.cons done68 (.cons done69 (.cons done70 (.cons done71 (.cons done72 (.cons done73 (.cons done74 (.cons done75 (.cons done76 (.cons done77 (.cons done78 (.cons done79 (.cons done80 (.cons done81 (.cons done82 (.cons done83 (.cons done84 (.cons done85 (.cons done86 (.cons done87 (.cons done88 (.cons done89 (.cons done90 (.cons done91 (.cons done92 (.cons done93 (.cons done94 (.cons done95 (.cons done96 (.cons done97 (.cons done98 (.cons done99 (.cons done100 (.cons done101 (.cons done102 (.cons done103 (.cons done104 (.cons done105 (.cons done106 (.cons done107 (.cons done108 (.cons done109 (.cons done110 (.cons done111 (.cons done112 (.cons done113 (.cons done114 (.cons done115 (.cons done116 (.cons done117 (.cons done118 (.cons done119 (.cons done120 (.cons done121 (.cons done122 (.cons done123 (.cons done124 (.cons done125 (.cons done126 (.cons done127 (.cons done128 (.cons done129 (.cons done130 (.cons done131 (.cons done132 (.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem has_seeds : jobs.flatten.map Job.first = grow 4 [] := by decide +kernel
theorem has_cases : jobs.flatten.flatMap Job.saved = special := by decide +kernel
theorem enumeration {A : List ℕ} (lo : 4 ≤ A.length) (hi : A.length ≤ 6)
    (s : Short A) (b : Best A) : ¬Candidate A := by
  refine joint all_jobs has_seeds ?_ lo hi s b
  rw [has_cases]
  exact fun _ ha => special_ok.mem ha

end LeapsInBounds.Proofs.FourTen
