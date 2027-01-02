module
public meta import LeapsInBounds.Proofs.TripleSix.GenerateCases
public import LeapsInBounds.Proofs.TripleSix.PinChecks
public import LeapsInBounds.Proofs.TripleSix.AllCuts

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

linkConflicts% ";HLA23GRb`PD[M@P8QQ38B:M2dW<IbLQ2[KhJ5;DX@Wh4bU;FBLi27>DFDP3V;<RP:]UZ<A1FjF[FSlDZ4X=OL593VGg`QSf=?d`eaU[I3S:E5XS?1iTJcXD
YFSW:"

theorem coveredAll : ∀ i < 107, RuledOut i := by
  intro i hi
  interval_cases i
  · exact ruled0
  · exact ruled1
  · exact ruled2
  · exact ruled3
  · exact ruled4
  · exact ruled5
  · exact ruled6
  · exact ruled7
  · exact ruled8
  · exact ruled9
  · exact ruled10
  · exact ruled11
  · exact ruled12
  · exact ruled13
  · exact ruled14
  · exact ruled15
  · exact ruled16
  · exact ruled17
  · exact ruled18
  · exact ruled19
  · exact ruled20
  · exact ruled21
  · exact ruled22
  · exact ruled23
  · exact ruled24
  · exact ruled25
  · exact ruled26
  · exact ruled27
  · exact ruled28
  · exact ruled29
  · exact ruled30
  · exact ruled31
  · exact ruled32
  · exact ruled33
  · exact ruled34
  · exact ruled35
  · exact ruled36
  · exact ruled37
  · exact ruled38
  · exact ruled39
  · exact ruled40
  · exact ruled41
  · exact ruled42
  · exact ruled43
  · exact ruled44
  · exact ruled45
  · exact ruled46
  · exact ruled47
  · exact ruled48
  · exact ruled49
  · exact ruled50
  · exact ruled51
  · exact ruled52
  · exact ruled53
  · exact ruled54
  · exact ruled55
  · exact ruled56
  · exact ruled57
  · exact ruled58
  · exact ruled59
  · exact ruled60
  · exact ruled61
  · exact ruled62
  · exact ruled63
  · exact ruled64
  · exact ruled65
  · exact ruled66
  · exact ruled67
  · exact ruled68
  · exact ruled69
  · exact ruled70
  · exact ruled71
  · exact ruled72
  · exact ruled73
  · exact ruled74
  · exact ruled75
  · exact ruled76
  · exact ruled77
  · exact ruled78
  · exact ruled79
  · exact ruled80
  · exact ruled81
  · exact ruled82
  · exact ruled83
  · exact ruled84
  · exact ruled85
  · exact ruled86
  · exact ruled87
  · exact ruled88
  · exact ruled89
  · exact ruled90
  · exact ruled91
  · exact ruled92
  · exact ruled93
  · exact ruled94
  · exact ruled95
  · exact ruled96
  · exact ruled97
  · exact ruled98
  · exact ruled99
  · exact ruled100
  · exact ruled101
  · exact ruled102
  · exact ruled103
  · exact ruled104
  · exact ruled105
  · exact ruled106

end LeapsInBounds.Proofs.TripleSix
