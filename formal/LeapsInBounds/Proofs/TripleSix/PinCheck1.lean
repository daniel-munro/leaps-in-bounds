module
public import LeapsInBounds.Proofs.TripleSix.Pins

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pin14 (d : Defeated 14 [40, 200, 1880, 2904, 3416, 3672, 136, 3864, 3912, 48, 208, 3920, 144, 864, 1376, 608, 800, 960]) : RuledOut 14 :=
  covered _ d (by decide +kernel)

theorem pin15 (d : Defeated 15 [352, 544, 1056, 2080, 960, 1344, 2368, 1728, 2752, 1152, 1600, 2816]) : RuledOut 15 :=
  covered _ d (by decide +kernel)

theorem pin16 (d : Defeated 16 [352, 736, 1056, 2080, 416, 448, 1728, 2752, 1088, 832, 1920, 2944, 1152, 1792]) : RuledOut 16 :=
  covered _ d (by decide +kernel)

theorem pin17 (d : Defeated 17 [480, 736, 1152, 2080, 864, 1376, 1632, 928, 1824, 960, 2368, 2752, 1856, 1600, 2944, 1792]) : RuledOut 17 :=
  covered _ d (by decide +kernel)

theorem pin18 (d : Defeated 18 [480, 736, 1056, 2080, 864, 928, 960, 1472, 2496, 1728, 2752, 1088, 2880, 1920, 2944, 1408, 1664, 1792]) : RuledOut 18 :=
  covered _ d (by decide +kernel)

theorem pin19 (d : Defeated 19 [368, 624, 1136, 2288, 944, 1456, 2480, 688, 3248, 816, 2352, 3632, 976, 1488, 2256, 1744, 848, 2384, 3664, 912, 2448, 3728, 2320, 992, 1504, 2272, 1760, 864, 2400, 3680, 928, 2464, 3744, 2336, 320, 3776, 384]) : RuledOut 19 :=
  covered _ d (by decide +kernel)

theorem pin20 (d : Defeated 20 [496, 752, 1264, 2288, 880, 1392, 2416, 624, 1136, 432, 1712, 2736, 3248, 1840, 2864, 3376, 3632, 464, 720, 1232, 848, 1360, 592, 912, 1424, 3728, 3856, 608, 1120, 2528, 1952, 2976, 3488, 3744, 3872, 1600, 2624, 3136, 3712]) : RuledOut 20 :=
  covered _ d (by decide +kernel)

theorem pin21 (d : Defeated 21 [496, 752, 1264, 2288, 368, 624, 1136, 432, 1712, 2736, 3248, 816, 1328, 3632, 464, 720, 1232, 336, 592, 400, 3728, 784, 352, 608, 3296, 416, 3744, 3872, 832, 1344, 3648, 384]) : RuledOut 21 :=
  covered _ d (by decide +kernel)

theorem pin22 (d : Defeated 22 [240, 368, 1648, 2672, 3184, 432, 1712, 2736, 3248, 816, 1328, 1584, 464, 720, 1232, 336, 3664, 400, 3728, 784, 352, 1760, 2784, 3296, 3680, 416, 3744, 3872, 320, 3648, 384]) : RuledOut 22 :=
  covered _ d (by decide +kernel)

theorem pin23 (d : Defeated 23 [112, 176, 304, 560, 208, 336, 592, 144, 272, 992, 1440, 2464, 1696, 2720, 1184, 1824, 2848, 1312, 1568, 1984, 3008, 1472, 1728, 1856, 896]) : RuledOut 23 :=
  covered _ d (by decide +kernel)

theorem pin24 (d : Defeated 24 [240, 368, 624, 1136, 432, 688, 1200, 304, 3632, 464, 720, 1232, 336, 3664, 400, 656, 784, 416, 1664, 2720, 3232, 288, 3616, 448, 320]) : RuledOut 24 :=
  covered _ d (by decide +kernel)

theorem pin25 (d : Defeated 25 [112, 176, 304, 560, 208, 336, 592, 144, 272, 992, 1440, 2464, 1696, 2720, 3232, 1824, 2848, 1312, 1568, 1984, 3008, 1472, 1728, 1856, 3968]) : RuledOut 25 :=
  covered _ d (by decide +kernel)

theorem pin26 (d : Defeated 26 [48, 464, 720, 1232, 336, 592, 400, 656, 272, 864, 1376, 2400, 1632, 2656, 3104, 1824, 2848, 1984, 3008, 3520, 3776, 3904, 3456]) : RuledOut 26 :=
  covered _ d (by decide +kernel)

theorem pin27 (d : Defeated 27 [80, 944, 1456, 2448, 1712, 2704, 3216, 816, 3344, 3600, 912, 96, 1952, 2976, 3488, 3744, 2848, 320, 576, 3968]) : RuledOut 27 :=
  covered _ d (by decide +kernel)


end LeapsInBounds.Proofs.TripleSix
