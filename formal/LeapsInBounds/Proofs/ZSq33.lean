import LeapsInBounds.Proofs.ZSqRules

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Square33
open LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

private theorem wide : width 33 199 14 := by decide

private def proof0 : Rule 33 199 :=
  let x := lead 33 199 8873520525 5793146169 2333333333 (table [0,0,0,45404969,43107453,57476604,57471795,86214907,100584058,108150488,112080981,113840765,114201013,117375641,120000000]) (table [0,0,0,134082211,35839915,109190062,94820911,80451760,66082609,51713458,37344307,28486121,19704670,10101127])
  x

theorem rule0 : Known 33 199 (table [0,5,4,3,2,1]) 19 :=
  collect wide proof0 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof1 : Rule 33 199 :=
  let x := lead 33 199 3156552609 8128670441 1785143643 (table [0,0,0,4760097,24641553,67536109,220252897,265409238,283820962,304281640,467999929,314150045,309057722,306002328,303965399]) (table [0,0,0,109465108,0,0,38331305,0,133246918,260945338,262760268,272882387,313661461,267258987,352260344])
  let x := plus x 4364848 false (use_pair (table [0,0,0,0,0,0,0,3,8,13]) rule0)
  let x := plus x 4821807 true (use_pair (table [0,0,0,0,0,0,1,3,8,0,17,0,0,32]) rule0)
  let x := plus x 7164506 true (use_pair (table [0,0,0,0,0,0,1,3,8,12,0,22,0,0,37]) rule0)
  let x := plus x 12269641 true (use_pair (table [0,0,0,0,0,0,1,3,8,12,17,0,27]) rule0)
  let x := plus x 4340417 true (use_pair (table [0,0,0,0,0,0,1,3,8,0,0,22,27,32]) rule0)
  x

theorem rule1 : Known 33 199 (table [0,0,0,0,0,0,0,1,2,3,4,5,6,7,8]) 17 :=
  collect wide proof1 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof2 : Rule 33 199 :=
  let x := lead 33 199 6993976392 4337349398 1825301205 (table [0,0,0,0,0,0,36144578,180722892,224021084,271084337,327237522,394046775,472138554,561812467,657265852]) (table [0,0,0,5104716,0,0,0,24096386,38403614,52826691,70281124,92718701,120697074,744564421,194779116])
  let x := plus x 2057699 false (use_pair (table [0,0,0,17,12,4,2]) rule1)
  let x := plus x 6613009 false (use_pair (table [0,0,2,16,4,4,2]) rule1)
  let x := plus x 4307326 false (use_pair (table [0,0,0,0,0,4,2,0,0,0,0,0,0,0,3]) rule1)
  let x := plus x 2082207 false (use_pair (table [0,0,6,8,3,4,2]) rule1)
  let x := plus x 7135348 true (use_pair (table [0,0,6,8,3,4,2]) rule1)
  let x := plus x 8736730 true (use_pair (table [0,8,1,2,4,4,2,1]) rule1)
  let x := plus x 10936941 true (use_pair (table [0,0,8,3,4,4,2]) rule1)
  let x := plus x 3841463 true (use_pair (table [0,7,15,8,4,4,2,1]) rule1)
  let x := plus x 5494096 true (use_pair (table [0,0,1,5,4,4,2,1]) rule1)
  x

theorem rule2 : Known 33 199 (table [0,1,1,1,1,1]) 10 :=
  collect wide proof2 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof3 : Rule 33 199 :=
  let x := lead 33 199 939168984 4646088280 868807061 (table [0,0,0,0,0,0,57394189,199968485,299839647,194901442,231083561,615065621,344411902,418820115,518810650]) (table [0,0,0,0,0,0,4199685,27776080,47198756,66621432,86044108,105466784,124889460,144159212,163734812])
  let x := plus x 110464 true (use_pair (table [0,0,2,16,4,4,2]) rule1)
  let x := plus x 17504068 true (use_pair (table [0,7,0,0,4,4,2]) rule1)
  let x := plus x 4150063 false (use_pair (table [0,0,0,0,0,0,0,3,4,0,0,10,0,0,13]) rule2)
  let x := plus x 154717 true (use_pair (table [0,0,0,0,0,0,0,3,4,0,0,10,0,0,13]) rule2)
  let x := plus x 294425 true (use_pair (table [0,0,0,0,0,0,0,2,4,8,9,10,0,0,13]) rule2)
  let x := plus x 2715868 false (use_pair (table [0,7,7,5,5,4,2]) rule1)
  let x := plus x 1596783 true (use_pair (table [0,0,0,0,0,0,0,2,5,8,0,0,11,12,13]) rule2)
  let x := plus x 10083254 true (use_pair (table [0,7,13,8,4,4,2]) rule1)
  let x := plus x 930358 true (use_pair (table [0,0,0,0,0,0,0,3,5,8,0,10,0,12,13]) rule2)
  let x := plus x 1657209 true (use_pair (table [0,0,0,0,0,0,0,3,5,8,9,0,0,12,13]) rule2)
  let x := plus x 2770616 true (use_pair (table [0,7,4,6,4,4,2]) rule1)
  let x := plus x 1127251 true (use_pair (table [0,0,0,0,0,0,0,3,4,8,9,10,11,12,13]) rule2)
  let x := plus x 1357934 false (use_pair (table [0,7,7,6,4,4,2]) rule1)
  let x := plus x 2921667 false (use_pair (table [0,7,7,6,5,4,2]) rule1)
  let x := plus x 1477862 true (use_pair (table [0,0,0,0,0,0,0,2,5,0,9,10,11,0,13]) rule2)
  let x := plus x 4073802 false (use_pair (table [0,7,6,6,5,4,2]) rule1)
  x

theorem rule3 : Known 33 199 (table [0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]) 11 :=
  collect wide proof3 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof4 : Rule 33 199 :=
  let x := lead 33 199 7663669025 3680857662 1840428831 (table [0,0,0,0,0,0,0,208922164,193891674,188110716,183871347,208922164,208922164,208922164,208922164]) (table [0,0,0,0,0,13821823,15030490,82222124,103707970,113955065,123761426,134535488,146679662,160352473,175629012])
  let x := plus x 8464573 false (use_pair (table [0,0,0,3,3,3,1]) rule3)
  let x := plus x 42129978 true (use_pair (table [0,0,0,3,3,3,1]) rule3)
  let x := plus x 2167011 false (use_pair (table [0,0,0,6,6,3,1]) rule1)
  let x := plus x 5502700 false (use_pair (table [0,0,0,3,3,1,1]) rule3)
  let x := plus x 27909449 true (use_pair (table [0,0,0,3,3,1,1]) rule3)
  let x := plus x 910292 false (use_pair (table [0,0,14,6,6,0,1]) rule1)
  let x := plus x 1219865 false (use_pair (table [0,0,11,6,6,7,1]) rule1)
  let x := plus x 5923747 false (use_pair (table [0,0,1,3,4,2,1]) rule3)
  let x := plus x 20805459 true (use_pair (table [0,0,1,3,4,2,1]) rule3)
  let x := plus x 6971088 true (use_pair (table [0,0,0,3,4,2,2]) rule3)
  x

theorem rule4 : Known 33 199 (table [0,5,4,3,2,1]) 8 :=
  collect wide proof4 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof5 : Rule 33 199 :=
  let x := lead 33 199 501279316 2243819267 411764706 (table [0,0,0,0,0,0,0,141233305,250780854,254733033,258738278,265552220,270145739,406289428,276177443]) (table [0,0,0,0,0,6837880,5967604,41773231,99245237,108157634,109406081,112865562,125557816,116639541,152009828])
  let x := plus x 1973330 false (use_pair (table [0,0,0,0,0,0,0,3,8]) rule4)
  let x := plus x 3211786 false (use_pair (table [0,0,0,0,0,0,0,3,8,13,17,0,0,0,37]) rule4)
  let x := plus x 2436086 true (use_pair (table [0,0,0,0,0,0,0,3,8,13,17,0,0,0,37]) rule4)
  let x := plus x 680722 false (use_pair (table [0,0,0,0,0,0,0,3,8,0,0,22,27]) rule4)
  let x := plus x 1306472 true (use_pair (table [0,0,0,0,0,0,0,3,8,0,0,22,27]) rule4)
  let x := plus x 583786 false (use_pair (table [0,0,0,0,0,0,0,3,0,13,0,0,27,32]) rule4)
  let x := plus x 31773941 true (use_pair (table [0,0,0,3,3,2,2]) rule3)
  let x := plus x 2983802 true (use_pair (table [0,0,0,2,3,3,1]) rule3)
  let x := plus x 4275995 false (use_pair (table [0,0,0,0,0,0,0,3,8,12,0,22,0,32]) rule4)
  let x := plus x 1123027 true (use_pair (table [0,0,0,0,0,0,0,3,8,12,0,22,0,32]) rule4)
  let x := plus x 10993890 true (use_pair (table [0,0,0,3,4,4,2]) rule3)
  let x := plus x 2914620 false (use_pair (table [0,0,0,0,0,0,0,3,7,0,17,0,27,32]) rule4)
  let x := plus x 606222 true (use_pair (table [0,0,0,0,0,0,0,3,7,0,17,0,27,32]) rule4)
  let x := plus x 495797 true (use_pair (table [0,0,0,0,0,0,0,3,7,12,0,0,27]) rule4)
  x

theorem rule5 : Known 33 199 (table [0,0,0,0,0,0,0,1,2,3,4,5,6,7,8]) 8 :=
  collect wide proof5 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof6 : Rule 33 199 :=
  let x := lead 33 199 1886396497 4191908413 976112261 (table [0,0,0,0,0,915609,0,227846981,161806850,234363315,843167713,540443932,748257553,989795768,1264342479]) (table [0,0,0,0,0,0,0,105467501,132551132,178631941,237049231,321141545,391063060,506006526,659985149])
  let x := plus x 603948 true (use_pair (table [0,0,0,0,0,0,0,3,0,0,0,22,0,32,37]) rule4)
  let x := plus x 1160277 true (use_pair (table [0,0,0,0,0,3,0,3,0,0,0,0,0,0,37]) rule4)
  let x := plus x 2352301 false (use_pair (table [0,7,7,4,4,2,1]) rule5)
  let x := plus x 1982018 true (use_pair (table [0,7,7,4,4,2,1]) rule5)
  let x := plus x 2698876 true (use_pair (table [0,4,1,4,4,4,1]) rule5)
  let x := plus x 4704602 false (use_pair (table [0,7,4,4,4,4,1]) rule5)
  let x := plus x 16389898 true (use_pair (table [0,7,4,4,4,4,1]) rule5)
  let x := plus x 823902 true (use_pair (table [0,7,6,3,4,4,1]) rule5)
  let x := plus x 16398506 true (use_pair (table [0,7,5,3,4,2,1]) rule5)
  let x := plus x 15720351 true (use_pair (table [0,4,5,4,4,0,1]) rule5)
  let x := plus x 565746 true (use_pair (table [0,2,4,4,3,3,1]) rule5)
  let x := plus x 14281040 true (use_pair (table [0,5,5,4,4,3,1]) rule5)
  let x := plus x 19167564 false (use_pair (table [0,5,5,4,3,3,1]) rule5)
  let x := plus x 10915859 true (use_pair (table [0,5,5,4,3,3,1]) rule5)
  let x := plus x 4814840 false (use_pair (table [0,7,5,4,4,0,1]) rule5)
  x

theorem rule6 : Known 33 199 (table [0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]) 6 :=
  collect wide proof6 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof7 : Rule 33 199 :=
  let x := lead 33 199 7149350258 3130261817 1683495146 (table [0,0,0,0,0,0,0,191804713,234924183,238661149,241488467,244029836,245663573,246802238,247641254]) (table [0,0,0,0,0,0,0,75509203,114590563,118587485,121186829,123523281,125025285,126072137,126843501])
  let x := plus x 794581 false (use_pair (table [0,0,0,0,0,0,0,3,8]) rule4)
  let x := plus x 1011150 true (use_pair (table [0,0,0,0,0,0,0,3,8]) rule4)
  let x := plus x 834475 false (use_pair (table [0,0,0,0,0,0,0,3,8,13,17,0,0,0,37]) rule4)
  let x := plus x 767189 true (use_pair (table [0,0,0,0,0,0,0,3,8,13,17,0,0,0,37]) rule4)
  let x := plus x 610503 false (use_pair (table [0,0,0,0,0,0,0,3,8,0,0,0,0,32]) rule4)
  let x := plus x 384299 false (use_pair (table [0,0,0,0,0,0,0,3,8,12,0,22,0,32]) rule4)
  let x := plus x 633950 true (use_pair (table [0,0,0,0,0,0,0,3,8,12,0,22,0,32]) rule4)
  let x := plus x 280638 true (use_pair (table [0,0,0,0,0,0,0,3,7,0,17,0,27,32]) rule4)
  let x := plus x 84047 false (use_pair (table [0,0,0,0,0,0,0,3,7,12,0,0,27]) rule4)
  let x := plus x 77270 true (use_pair (table [0,0,0,0,0,0,0,3,7,12,0,0,27]) rule4)
  let x := plus x 548755 true (use_pair (table [0,0,0,2,4,1,1]) rule6)
  let x := plus x 1400435 false (use_pair (table [0,0,0,0,0,0,0,3,8,12,17,22,27]) rule4)
  let x := plus x 1006876 true (use_pair (table [0,0,0,0,0,0,0,3,8,12,17,22,27]) rule4)
  let x := plus x 6075082 false (use_pair (table [0,0,0,2,3,0,1]) rule6)
  let x := plus x 18084197 true (use_pair (table [0,0,0,2,3,0,1]) rule6)
  let x := plus x 275521 false (use_pair (table [0,0,0,0,0,0,0,3,7,12,0,0,0,32,37]) rule4)
  let x := plus x 253305 true (use_pair (table [0,0,0,0,0,0,0,3,7,12,0,0,0,32,37]) rule4)
  let x := plus x 10846057 false (use_pair (table [0,0,0,3,3,3,1]) rule6)
  let x := plus x 50417486 true (use_pair (table [0,0,0,3,3,3,1]) rule6)
  let x := plus x 3348811 false (use_pair (table [0,0,0,3,3,4,1]) rule6)
  x

theorem rule7 : Known 33 199 (table [0,5,4,3,2,1]) 4 :=
  collect wide proof7 _ _ 1000000000 (by decide +kernel) (by decide +kernel)

private def proof8 : Rule 33 199 :=
  let x := lead 33 199 2842105716 3157894737 1000000000 (table [0,0,0,0,0,0,0,368421053,203007519,277743873,157894737,946169416,150375940,148325359,447467353]) (table [0,0,0,0,0,0,0,409356725,225563910,226834569,175438596,1051299351,167084378,164805954,497185947])
  let x := plus x 111111111 false (spend rule7)
  let x := plus x 7903281 false (use_pair (table [0,0,0,0,0,0,0,3,8,12,0,0,0,0,37]) rule7)
  let x := plus x 8781423 true (use_pair (table [0,0,0,0,0,0,0,3,8,12,0,0,0,0,37]) rule7)
  let x := plus x 1495215 false (use_pair (table [0,0,0,0,0,0,0,3,8,0,0,0,0,32,37]) rule7)
  let x := plus x 1661350 true (use_pair (table [0,0,0,0,0,0,0,3,8,0,0,0,0,32,37]) rule7)
  let x := plus x 3095975 false (use_pair (table [0,0,0,0,0,0,0,3,0,0,17]) rule7)
  let x := plus x 3439972 true (use_pair (table [0,0,0,0,0,0,0,3,0,0,17]) rule7)
  let x := plus x 38327027 false (use_pair (table [0,0,0,0,0,0,0,3,0,0,0,22]) rule7)
  let x := plus x 42585585 true (use_pair (table [0,0,0,0,0,0,0,3,0,0,0,22]) rule7)
  let x := plus x 1810081 false (use_pair (table [0,0,0,0,0,0,0,3,0,0,0,0,27]) rule7)
  let x := plus x 2011201 true (use_pair (table [0,0,0,0,0,0,0,3,0,0,0,0,27]) rule7)
  x

theorem upper : UpperBound 33 2 198 :=
  exclude wide proof8 (by decide +kernel) (by decide +kernel)

#print axioms upper

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Square33
