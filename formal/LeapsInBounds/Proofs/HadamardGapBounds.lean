module
public import LeapsInBounds.Proofs.HadamardGapCertificate
public import LeapsInBounds.Proofs.HadamardGapSpectral

/-! Determinant bounds from the excess of the two Gram matrices.
The two integer tests for nonsquareness and all the parameter
inequalities are checked by the kernel.
-/
namespace LeapsInBounds.Proofs.HadamardGapBounds

open LeapsInBounds.HadamardMaxdet HadamardGap

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

public theorem upper_65 : UpperBound 65 70883123058824977159074986847771177909470003373483795415040 := by
  apply from_excess (p := 102281662) (q := 100000000) (H := 192) (by decide)
  · exact lower (n := 65) (L := 192) (K := 17) (by decide) (by decide)
      (nonsquare 65 11 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_69 : UpperBound 69 2350996196634867628986915410640753348656781051151160511918243840 := by
  apply from_excess (p := 102192503) (q := 100000000) (H := 208) (by decide)
  · exact lower (n := 69) (L := 206) (K := 18) (by decide) (by decide)
      (nonsquare 69 11 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_73 : UpperBound 73 87566126255180541882985109296744796974187195618729802259098551451648 := by
  apply from_excess (p := 102108665) (q := 100000000) (H := 224) (by decide)
  · exact lower (n := 73) (L := 216) (K := 18) (by decide) (by decide)
      (nonsquare 73 12 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_77 : UpperBound 77 3639420555188489957246149120887248797260697006145678416658818839718395904 := by
  apply from_excess (p := 102029976) (q := 100000000) (H := 240) (by decide)
  · exact lower (n := 77) (L := 232) (K := 19) (by decide) (by decide)
      (nonsquare 77 12 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_81 : UpperBound 81 167828079267429869203454523877992618952461672916459069255930136864749770506240 := by
  apply from_excess (p := 101956175) (q := 100000000) (H := 256) (by decide)
  · exact lower (n := 81) (L := 245) (K := 20) (by decide) (by decide)
      (nonsquare 81 12 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_89 : UpperBound 89 477898997251071639103078649591614349063185957417871789931565566776724424347343088779264 := by
  apply from_excess (p := 101721645) (q := 100000000) (H := 272) (by decide)
  · exact lower (n := 89) (L := 272) (K := 21) (by decide) (by decide)
      (nonsquare 89 13 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_93 : UpperBound 93 29241265039158294843839832051188951715286970379788014543572329912671108831880639759228338176 := by
  apply from_excess (p := 101669099) (q := 100000000) (H := 288) (by decide)
  · exact lower (n := 93) (L := 288) (K := 21) (by decide) (by decide)
      (nonsquare 93 13 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_97 : UpperBound 97 1949949720526004627119659693200088965493138913111405650002903645703016844280207286845176639651840 := by
  apply from_excess (p := 101619193) (q := 100000000) (H := 304) (by decide)
  · exact lower (n := 97) (L := 300) (K := 22) (by decide) (by decide)
      (nonsquare 97 13 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_101 : UpperBound 101 141213461713577029015682632144009206311062292584907336321077550269168138415523150603698932095907790848 := by
  apply from_excess (p := 101571805) (q := 100000000) (H := 320) (by decide)
  · exact lower (n := 101) (L := 319) (K := 22) (by decide) (by decide)
      (nonsquare 101 14 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_105 : UpperBound 105 11069669856316471465975389447037330541130568225888446283853253892024917779845295310451041600075785736028160 := by
  apply from_excess (p := 101526805) (q := 100000000) (H := 336) (by decide)
  · exact lower (n := 105) (L := 326) (K := 23) (by decide) (by decide)
      (nonsquare 105 14 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_109 : UpperBound 109 936456966053822162662147187241597369751457418192816285435528311408036226114851098992504968192438974718205231104 := by
  apply from_excess (p := 101484060) (q := 100000000) (H := 352) (by decide)
  · exact lower (n := 109) (L := 344) (K := 23) (by decide) (by decide)
      (nonsquare 109 14 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

public theorem upper_117 : UpperBound 117 8331132979027087242600286596173685915951887861448470275530100528229234346311278528030773227444264821366274967081469345792 := by
  apply from_excess (p := 101404809) (q := 100000000) (H := 384) (by decide)
  · exact lower (n := 117) (L := 374) (K := 24) (by decide) (by decide)
      (nonsquare 117 15 (by decide) (by decide)) (by decide +kernel)
  all_goals decide +kernel

end LeapsInBounds.Proofs.HadamardGapBounds
