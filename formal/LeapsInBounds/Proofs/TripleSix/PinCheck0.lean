module
public import LeapsInBounds.Proofs.TripleSix.Pins

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pin0 (d : Defeated 0 [448, 576, 1088, 2112, 896, 1408, 2176, 640, 768, 1280, 2560]) : RuledOut 0 :=
  covered _ d (by decide +kernel)

theorem pin1 (d : Defeated 1 [448, 576, 1088, 2112, 896, 1408, 2432, 640, 1152, 768, 1280, 3584]) : RuledOut 1 :=
  covered _ d (by decide +kernel)

theorem pin2 (d : Defeated 2 [480, 736, 1184, 2208, 864, 1376, 2400, 1632, 2656, 1056, 416, 2336, 448, 1728, 2752, 1216, 1344, 2368, 1600, 1408, 2432, 1664, 1280]) : RuledOut 2 :=
  covered _ d (by decide +kernel)

theorem pin3 (d : Defeated 3 [480, 736, 1152, 2176, 864, 1376, 2400, 1632, 2656, 3136, 928, 1312, 2336, 1568, 960, 1344, 2368, 1280]) : RuledOut 3 :=
  covered _ d (by decide +kernel)

theorem pin4 (d : Defeated 4 [80, 144, 1840, 2832, 3344, 3600, 96, 160, 3872, 320, 576, 384]) : RuledOut 4 :=
  covered _ d (by decide +kernel)

theorem pin5 (d : Defeated 5 [496, 752, 1264, 2256, 880, 1392, 2384, 1648, 2640, 3152, 944, 1456, 2448, 1712, 2704, 3216, 1840, 2832, 3344, 3600, 976, 1488, 1744, 1872, 1936, 992, 1504, 2528, 1760, 2784, 3296, 1888, 2912, 3424, 3680, 1952, 2976, 3488, 3744, 3872, 1984, 3008, 3520, 3776, 3904, 3968]) : RuledOut 5 :=
  covered _ d (by decide +kernel)

theorem pin6 (d : Defeated 6 [496, 688, 1200, 2224, 816, 1328, 2352, 1648, 2608, 3120, 464, 1744, 2768, 3280, 848, 3408, 3664, 400, 3728, 2832, 992, 1504, 2464, 1696, 2720, 3232, 864, 3360, 3616, 960, 2496, 3776, 2880, 2944]) : RuledOut 6 :=
  covered _ d (by decide +kernel)

theorem pin7 (d : Defeated 7 [48, 976, 1488, 2256, 1744, 1872, 2896, 3408, 3664, 1936, 2960, 3472, 1680, 3856, 416, 672, 1184, 288, 544, 1984, 3008, 3520, 3776, 3904, 1920]) : RuledOut 7 :=
  covered _ d (by decide +kernel)

theorem pin8 (d : Defeated 8 [160, 288, 544, 1056, 192, 320, 576, 1936, 2704, 3216, 3856, 2176]) : RuledOut 8 :=
  covered _ d (by decide +kernel)

theorem pin9 (d : Defeated 9 [496, 752, 1264, 2256, 880, 1392, 2384, 1648, 2640, 3152, 912, 1424, 2448, 1712, 2704, 3216, 816, 3344, 3600, 1744, 848, 992, 1504, 2528, 1760, 2784, 3296, 864, 3360, 3616, 928, 960, 3520, 3776, 2880, 2944]) : RuledOut 9 :=
  covered _ d (by decide +kernel)

theorem pin10 (d : Defeated 10 [488, 696, 1208, 2232, 872, 1384, 2408, 1592, 2616, 3192, 1336, 456, 728, 1240, 1880, 2904, 1368, 1624, 392, 664, 1800, 1768, 2792, 1192, 1640, 712, 496, 1776, 2800, 1200, 1904, 2928, 1392, 1648, 432, 816, 464, 720, 848, 400, 928, 480, 672, 1888, 960]) : RuledOut 10 :=
  covered _ d (by decide +kernel)

theorem pin11 (d : Defeated 11 [488, 760, 1272, 2280, 872, 1384, 376, 1656, 2664, 3176, 936, 1448, 2472, 1720, 2728, 3240, 824, 3384, 3640, 968, 1480, 2504, 1752, 2760, 3272, 856, 3416, 3672, 904, 1416, 3720, 792, 1768, 2856, 2888, 1008, 1520, 2544, 1776, 2800, 3312, 880, 1392, 3696, 944, 1456, 3760, 2864, 976, 1488, 3792, 2896, 912, 992, 2528, 3808, 2912, 2976, 3008]) : RuledOut 11 :=
  covered _ d (by decide +kernel)

theorem pin12 (d : Defeated 12 [40, 200, 1880, 2904, 3416, 3672, 136, 3864, 3912, 48, 208, 3920, 144, 352, 544, 4032]) : RuledOut 12 :=
  covered _ d (by decide +kernel)

theorem pin13 (d : Defeated 13 [40, 200, 1880, 2904, 3416, 3672, 136, 3864, 3912, 48, 208, 3920, 144, 352, 544, 4032]) : RuledOut 13 :=
  covered _ d (by decide +kernel)


end LeapsInBounds.Proofs.TripleSix
