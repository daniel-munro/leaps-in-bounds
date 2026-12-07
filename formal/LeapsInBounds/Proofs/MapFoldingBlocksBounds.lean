module

public import LeapsInBounds.Proofs.MapFoldingBlocks
public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByEight
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySeven
public import LeapsInBounds.Proofs.MapFoldingParallel.TwoBySix
public import LeapsInBounds.Proofs.MapFoldingSmall
public import LeapsInBounds.Proofs.StampFoldingCount
public import LeapsInBounds.Proofs.StampFoldingEight
public import LeapsInBounds.Proofs.StampFoldingSmall

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingBlocksBounds

open Folding
open LeapsInBounds.Proofs.MapFoldingBlocks

private theorem upper_3_1 : UpperBound 3 1 6 :=
  upperBound_transpose StampFoldingSmall.upper_three

private theorem upper_3_5 : UpperBound 3 5 201240 :=
  MapFoldingParallel.ThreeByFive.upper_3_5

private theorem upper_3_10 : UpperBound 3 10 6281877598618752000 :=
  upperBound_vsplit (m := 3) (n₁ := 5) (n₂ := 5) (c := 155117520)
    upper_3_5 upper_3_5 (by decide) (by decide)

private theorem upper_3_15 : UpperBound 3 15 435969345598423932164308453048320000 :=
  upperBound_vsplit (m := 3) (n₁ := 5) (n₂ := 10) (c := 344867425584)
    upper_3_5 upper_3_10 (by decide) (by decide)

theorem upper_3_16 : UpperBound 3 16 45243154808822041984283274023542456320000 :=
  upperBound_vsplit (m := 3) (n₁ := 1) (n₂ := 15) (c := 17296)
    upper_3_1 upper_3_15 (by decide) (by decide)

private theorem upper_3_2 : UpperBound 3 2 60 :=
  upperBound_transpose MapFoldingSmall.upper_2_3

theorem upper_3_17 : UpperBound 3 17 471094349446859512161349590770135826432000000 :=
  upperBound_vsplit (m := 3) (n₁ := 2) (n₂ := 15) (c := 18009460)
    upper_3_2 upper_3_15 (by decide) (by decide)

private theorem upper_1_8 : UpperBound 1 8 1392 :=
  StampFoldingEight.upper_eight

private theorem upper_2_8 : UpperBound 2 8 320896 :=
  MapFoldingParallel.TwoByEight.upper_2_8

private theorem upper_3_8 : UpperBound 3 8 328525505206272 :=
  upperBound_hsplit (m₁ := 1) (m₂ := 2) (n := 8) (c := 735471)
    upper_1_8 upper_2_8 (by decide) (by decide)

private theorem upper_3_13 : UpperBound 3 13 1662123140977506694056832204800 :=
  upperBound_vsplit (m := 3) (n₁ := 5) (n₂ := 8) (c := 25140840660)
    upper_3_5 upper_3_8 (by decide) (by decide)

theorem upper_3_18 : UpperBound 3 18 2894748505284129866266572379186194505389834240000 :=
  upperBound_vsplit (m := 3) (n₁ := 5) (n₂ := 13) (c := 8654327655120)
    upper_3_5 upper_3_13 (by decide) (by decide)

private theorem upper_4_1 : UpperBound 4 1 16 :=
  upperBound_transpose StampFoldingCount.upper_four

private theorem upper_4_4 : UpperBound 4 4 300608 :=
  MapFoldingParallel.FourByFour.upper_4_4

private theorem upper_4_8 : UpperBound 4 8 54316731424053288960 :=
  upperBound_vsplit (m := 4) (n₁ := 4) (n₂ := 4) (c := 601080390)
    upper_4_4 upper_4_4 (by decide) (by decide)

private theorem upper_4_12 : UpperBound 4 12 36817272275204112284013324705225768960 :=
  upperBound_vsplit (m := 4) (n₁ := 4) (n₂ := 8) (c := 2254848913647)
    upper_4_4 upper_4_8 (by decide) (by decide)

theorem upper_4_13 : UpperBound 4 13 159477696587274132769432117293155940827136000 :=
  upperBound_vsplit (m := 4) (n₁ := 1) (n₂ := 12) (c := 270725)
    upper_4_1 upper_4_12 (by decide) (by decide)

private theorem upper_4_2 : UpperBound 4 2 320 :=
  upperBound_transpose MapFoldingSmall.upper_2_4

theorem upper_4_14 : UpperBound 4 14 16735589479868547492824206388743784430399651840000 :=
  upperBound_vsplit (m := 4) (n₁ := 2) (n₂ := 12) (c := 1420494075)
    upper_4_2 upper_4_12 (by decide) (by decide)

private theorem upper_4_3 : UpperBound 4 3 15552 :=
  upperBound_transpose MapFoldingParallel.ThreeByFour.upper_3_4

theorem upper_4_15 : UpperBound 4 15 801247991826995917199672584815007395125033542090752000 :=
  upperBound_vsplit (m := 4) (n₁ := 3) (n₂ := 12) (c := 1399358844975)
    upper_4_3 upper_4_12 (by decide) (by decide)

theorem upper_4_16 : UpperBound 4 16 5406804404256909451439510951176969184197695192217052774400 :=
  upperBound_vsplit (m := 4) (n₁ := 4) (n₂ := 12) (c := 488526937079580)
    upper_4_4 upper_4_12 (by decide) (by decide)

theorem upper_4_17 : UpperBound 4 17 70451526476172211257769058015588096785165439985818952378875904000 :=
  upperBound_vsplit (m := 4) (n₁ := 1) (n₂ := 16) (c := 814385)
    upper_4_1 upper_4_16 (by decide) (by decide)

theorem upper_4_18 : UpperBound 4 18 20708521692406059777108636913101965169031529429431622862246783221760000 :=
  upperBound_vsplit (m := 4) (n₁ := 4) (n₂ := 14) (c := 4116305022165108)
    upper_4_4 upper_4_14 (by decide) (by decide)

private theorem upper_5_3 : UpperBound 5 3 201240 :=
  upperBound_transpose MapFoldingParallel.ThreeByFive.upper_3_5

private theorem upper_5_8 : UpperBound 5 8 5814677879591816098070426419200 :=
  upperBound_hsplit (m₁ := 1) (m₂ := 4) (n := 8) (c := 76904685)
    upper_1_8 upper_4_8 (by decide) (by decide)

theorem upper_5_11 : UpperBound 5 11 13924384311737780254810587045937354036453048320000 :=
  upperBound_vsplit (m := 5) (n₁ := 3) (n₂ := 8) (c := 11899700525790)
    upper_5_3 upper_5_8 (by decide) (by decide)

private theorem upper_5_6 : UpperBound 5 6 6281877598618752000 :=
  upperBound_vsplit (m := 5) (n₁ := 3) (n₂ := 3) (c := 155117520)
    upper_5_3 upper_5_3 (by decide) (by decide)

private theorem upper_5_9 : UpperBound 5 9 435969345598423932164308453048320000 :=
  upperBound_vsplit (m := 5) (n₁ := 3) (n₂ := 6) (c := 344867425584)
    upper_5_3 upper_5_6 (by decide) (by decide)

theorem upper_5_12 : UpperBound 5 12 4666955281407134011358137330207232714150866845696000000 :=
  upperBound_vsplit (m := 5) (n₁ := 3) (n₂ := 9) (c := 53194089192720)
    upper_5_3 upper_5_9 (by decide) (by decide)

private theorem upper_2_2 : UpperBound 2 2 8 :=
  MapFoldingSmall.upper_2_2

private theorem upper_2_10 : UpperBound 2 10 12437928960 :=
  upperBound_vsplit (m := 2) (n₁ := 2) (n₂ := 8) (c := 4845)
    upper_2_2 upper_2_8 (by decide) (by decide)

private theorem upper_5_10 : UpperBound 5 10 3682372534406762143692645750264378163200000 :=
  upperBound_hsplit (m₁ := 2) (m₂ := 3) (n := 10) (c := 47129212243960)
    upper_2_10 upper_3_10 (by decide) (by decide)

theorem upper_5_13 : UpperBound 5 13 153673082105436761204318852213841880874763972725333557248000000 :=
  upperBound_vsplit (m := 5) (n₁ := 3) (n₂ := 10) (c := 207374699821536)
    upper_5_3 upper_5_10 (by decide) (by decide)

theorem upper_5_14 : UpperBound 5 14 2021692143364554442887444260833854732456940185575804899714872115200000 :=
  upperBound_vsplit (m := 5) (n₁ := 3) (n₂ := 11) (c := 721480692460864)
    upper_5_3 upper_5_11 (by decide) (by decide)

private theorem upper_2_7 : UpperBound 2 7 60788 :=
  MapFoldingParallel.TwoBySeven.upper_2_7

private theorem upper_2_15 : UpperBound 2 15 2836705740124838400 :=
  upperBound_vsplit (m := 2) (n₁ := 7) (n₂ := 8) (c := 145422675)
    upper_2_7 upper_2_8 (by decide) (by decide)

theorem upper_5_15 : UpperBound 5 15 966963384564967667576023759898055293494464541976721225199123892797440000000 :=
  upperBound_hsplit (m₁ := 2) (m₂ := 3) (n := 15) (c := 781879430625942976880)
    upper_2_15 upper_3_15 (by decide) (by decide)

private theorem upper_2_16 : UpperBound 2 16 61895798031795978240 :=
  upperBound_vsplit (m := 2) (n₁ := 8) (n₂ := 8) (c := 601080390)
    upper_2_8 upper_2_8 (by decide) (by decide)

theorem upper_5_16 : UpperBound 5 16 61356592798625445812096390664108784538633151401867732897267239284662694051840000000 :=
  upperBound_hsplit (m₁ := 2) (m₂ := 3) (n := 16) (c := 21910242651571684460050)
    upper_2_16 upper_3_16 (by decide) (by decide)

private theorem upper_5_2 : UpperBound 5 2 1980 :=
  upperBound_transpose MapFoldingParallel.TwoByFive.upper_2_5

theorem upper_5_17 : UpperBound 5 17 5991055742997203663761253062308143796958291179086352947089989924310008967938126643200000000 :=
  upperBound_vsplit (m := 5) (n₁ := 2) (n₂ := 15) (c := 3129162672636)
    upper_5_2 upper_5_15 (by decide) (by decide)

theorem upper_5_18 : UpperBound 5 18 8911458576491695209741584848958407196810290063457844309336997130212052629843049048545689600000000 :=
  upperBound_vsplit (m := 5) (n₁ := 3) (n₂ := 15) (c := 45795673964460816)
    upper_5_3 upper_5_15 (by decide) (by decide)

private theorem upper_6_1 : UpperBound 6 1 144 :=
  upperBound_transpose StampFoldingCount.upper_six

private theorem upper_6_8 : UpperBound 6 8 39302065826670942940609497566958059520 :=
  upperBound_hsplit (m₁ := 2) (m₂ := 4) (n := 8) (c := 2254848913647)
    upper_2_8 upper_4_8 (by decide) (by decide)

theorem upper_6_9 : UpperBound 6 9 146168775208266025540709763968965106587611955200 :=
  upperBound_vsplit (m := 6) (n₁ := 1) (n₂ := 8) (c := 25827165)
    upper_6_1 upper_6_8 (by decide) (by decide)

private theorem upper_6_2 : UpperBound 6 2 10512 :=
  upperBound_transpose MapFoldingParallel.TwoBySix.upper_2_6

theorem upper_6_10 : UpperBound 6 10 578135753444871627290190268885495542423562374610944000 :=
  upperBound_vsplit (m := 6) (n₁ := 2) (n₂ := 8) (c := 1399358844975)
    upper_6_2 upper_6_8 (by decide) (by decide)

private theorem upper_1_3 : UpperBound 1 3 6 :=
  StampFoldingSmall.upper_three

private theorem upper_6_3 : UpperBound 6 3 985271040 :=
  upperBound_hsplit (m₁ := 1) (m₂ := 5) (n := 3) (c := 816)
    upper_1_3 upper_5_3 (by decide) (by decide)

theorem upper_6_11 : UpperBound 6 11 265213408846305681589538190012982649275086610064631146741760000 :=
  upperBound_vsplit (m := 6) (n₁ := 3) (n₂ := 8) (c := 6848956078664700)
    upper_6_3 upper_6_8 (by decide) (by decide)

private theorem upper_2_4 : UpperBound 2 4 320 :=
  MapFoldingSmall.upper_2_4

private theorem upper_2_12 : UpperBound 2 12 75523104645120 :=
  upperBound_vsplit (m := 2) (n₁ := 4) (n₂ := 8) (c := 735471)
    upper_2_4 upper_2_8 (by decide) (by decide)

theorem upper_6_12 : UpperBound 6 12 22106137484718753187656526608961731606881858326414766240431205253120000 :=
  upperBound_hsplit (m₁ := 2) (m₂ := 4) (n := 12) (c := 7950261662089028100)
    upper_2_12 upper_4_12 (by decide) (by decide)

private theorem upper_6_5 : UpperBound 6 5 6281877598618752000 :=
  upperBound_hsplit (m₁ := 3) (m₂ := 3) (n := 5) (c := 155117520)
    upper_3_5 upper_3_5 (by decide) (by decide)

theorem upper_6_13 : UpperBound 6 13 849076126303017718905742079890222344960433476282040070769299932306420531200000 :=
  upperBound_vsplit (m := 6) (n₁ := 5) (n₂ := 8) (c := 3439076061765682117780)
    upper_6_5 upper_6_8 (by decide) (by decide)

private theorem upper_2_6 : UpperBound 2 6 10512 :=
  MapFoldingParallel.TwoBySix.upper_2_6

private theorem upper_2_14 : UpperBound 2 14 102620451304949760 :=
  upperBound_vsplit (m := 2) (n₁ := 6) (n₂ := 8) (c := 30421755)
    upper_2_6 upper_2_8 (by decide) (by decide)

theorem upper_6_14 : UpperBound 6 14 26257256470688502300180928434761839147186262910661956483386530571338633234969578700800000 :=
  upperBound_hsplit (m₁ := 2) (m₂ := 4) (n := 14) (c := 15288835636069088887512)
    upper_2_14 upper_4_14 (by decide) (by decide)

theorem upper_6_15 : UpperBound 6 15 1529967153769376092181605879749064731816536152345976910818346714546856206703195505479070515200000 :=
  upperBound_hsplit (m₁ := 2) (m₂ := 4) (n := 15) (c := 673132974506580171230064)
    upper_2_15 upper_4_15 (by decide) (by decide)

theorem upper_6_16 : UpperBound 6 16 9939941567127939167827817031653808415271876030764612299723530131981889002249000525009061608150794240000 :=
  upperBound_hsplit (m₁ := 2) (m₂ := 4) (n := 16) (c := 29701747773016666409906415)
    upper_2_16 upper_4_16 (by decide) (by decide)

theorem upper_6_17 : UpperBound 6 17 1927384566824755349372125148232628578780015880503108617486683109036278047382546606253076147075581534768883302400000 :=
  upperBound_vsplit (m := 6) (n₁ := 1) (n₂ := 16) (c := 1346548665)
    upper_6_1 upper_6_16 (by decide) (by decide)

theorem upper_6_18 : UpperBound 6 18 291380196007129417362824271746567864402194885579605915656676268743876435724672530567700803014843029093776937925895782400000 :=
  upperBound_vsplit (m := 6) (n₁ := 2) (n₂ := 16) (c := 2788629694000605)
    upper_6_2 upper_6_16 (by decide) (by decide)

theorem upper_7_8 : UpperBound 7 8 77713065485728103579144024510166448335747022848000 :=
  upperBound_hsplit (m₁ := 2) (m₂ := 5) (n := 8) (c := 41648951840265)
    upper_2_8 upper_5_8 (by decide) (by decide)

private theorem upper_1_1 : UpperBound 1 1 1 :=
  StampFoldingSmall.upper_one

private theorem upper_2_1 : UpperBound 2 1 2 :=
  upperBound_hsplit (m₁ := 1) (m₂ := 1) (n := 1) (c := 2)
    upper_1_1 upper_1_1 (by decide) (by decide)

private theorem upper_2_9 : UpperBound 2 9 98194176 :=
  upperBound_vsplit (m := 2) (n₁ := 1) (n₂ := 8) (c := 153)
    upper_2_1 upper_2_8 (by decide) (by decide)

theorem upper_7_9 : UpperBound 7 9 110821934210651510483883787654212894861608634176923238400000 :=
  upperBound_hsplit (m₁ := 2) (m₂ := 5) (n := 9) (c := 2588713818544245)
    upper_2_9 upper_5_9 (by decide) (by decide)

private theorem upper_4_10 : UpperBound 4 10 1336707558526854275418488832000 :=
  upperBound_vsplit (m := 4) (n₁ := 2) (n₂ := 8) (c := 76904685)
    upper_4_2 upper_4_8 (by decide) (by decide)

theorem upper_7_10 : UpperBound 7 10 464756814566564239744240059961805685622285100132368942463188992000000 :=
  upperBound_hsplit (m₁ := 3) (m₂ := 4) (n := 10) (c := 55347740058143507128)
    upper_3_10 upper_4_10 (by decide) (by decide)

private theorem upper_7_2 : UpperBound 7 2 60788 :=
  upperBound_transpose MapFoldingParallel.TwoBySeven.upper_2_7

theorem upper_7_11 : UpperBound 7 11 5658669726474190790654891042923419577529606499647772609865273020650618880000000 :=
  upperBound_vsplit (m := 7) (n₁ := 2) (n₂ := 9) (c := 839983521106400)
    upper_7_2 upper_7_9 (by decide) (by decide)

private theorem upper_3_12 : UpperBound 3 12 734147455894128971735040000 :=
  upperBound_vsplit (m := 3) (n₁ := 2) (n₂ := 10) (c := 1947792)
    upper_3_2 upper_3_10 (by decide) (by decide)

theorem upper_7_12 : UpperBound 7 12 19398803432831413713195657607593713452429928440955164689282537381938109401964478464000000 :=
  upperBound_hsplit (m₁ := 3) (m₂ := 4) (n := 12) (c := 717695188972926181773210)
    upper_3_12 upper_4_12 (by decide) (by decide)

private theorem upper_3_4 : UpperBound 3 4 15552 :=
  MapFoldingParallel.ThreeByFour.upper_3_4

private theorem upper_7_4 : UpperBound 7 4 142223396561326080 :=
  upperBound_hsplit (m₁ := 3) (m₂ := 4) (n := 4) (c := 30421755)
    upper_3_4 upper_4_4 (by decide) (by decide)

theorem upper_7_13 : UpperBound 7 13 3525301036171988108009258361886263727523627006334994012983444299521308393704925536170499112960000000 :=
  upperBound_vsplit (m := 7) (n₁ := 4) (n₂ := 9) (c := 223665724827234906181680)
    upper_7_4 upper_7_9 (by decide) (by decide)

theorem upper_7_14 : UpperBound 7 14 38474141068003928180463141007679095799671201232178152531267407560326134590786716406076372892192216186880000000 :=
  upperBound_vsplit (m := 7) (n₁ := 2) (n₂ := 12) (c := 32626924340528840)
    upper_7_2 upper_7_12 (by decide) (by decide)

theorem upper_7_15 : UpperBound 7 15 379508284320369409001442190757734003956208995706527308954067967683027289543810636450067009033274021567114982195200000000 :=
  upperBound_hsplit (m₁ := 3) (m₂ := 4) (n := 15) (c := 1086421503083650431205014277680)
    upper_3_15 upper_4_15 (by decide) (by decide)

theorem upper_7_16 : UpperBound 7 16 30663837197640877346362944453215499288472679321223620932846385786019246695497235845681091363833161883672340265101551258828800000000 :=
  upperBound_hsplit (m₁ := 3) (m₂ := 4) (n := 16) (c := 125352488754141750669548766260475)
    upper_3_16 upper_4_16 (by decide) (by decide)

theorem upper_7_17 : UpperBound 7 17 13641379816956081284876345433661192587257620577457923374346028774498014385882093129543745473567234819999100772199885561462628488629452800000000 :=
  upperBound_vsplit (m := 7) (n₁ := 2) (n₂ := 15) (c := 591315394579074378)
    upper_7_2 upper_7_15 (by decide) (by decide)

theorem upper_7_18 : UpperBound 7 18 2568761359859350252276323802287205109512963888840254684060438656955318433227845796307172927917278219057198509417348528563705559109093590197862400000000000 :=
  upperBound_vsplit (m := 7) (n₁ := 2) (n₂ := 16) (c := 1378095785451705375)
    upper_7_2 upper_7_16 (by decide) (by decide)

end LeapsInBounds.Proofs.MapFoldingBlocksBounds
