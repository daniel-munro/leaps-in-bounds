module
public import LeapsInBounds.Proofs.BandThreeSeven.Split
public import LeapsInBounds.Proofs.BandThreeSeven.Part00
public import LeapsInBounds.Proofs.BandThreeSeven.Part01
public import LeapsInBounds.Proofs.BandThreeSeven.Part02
public import LeapsInBounds.Proofs.BandThreeSeven.Part03
public import LeapsInBounds.Proofs.BandThreeSeven.Part04
public import LeapsInBounds.Proofs.BandThreeSeven.Part05
public import LeapsInBounds.Proofs.BandThreeSeven.Part06
public import LeapsInBounds.Proofs.BandThreeSeven.Part07
public import LeapsInBounds.Proofs.BandThreeSeven.Part08
public import LeapsInBounds.Proofs.BandThreeSeven.Part09
public import LeapsInBounds.Proofs.BandThreeSeven.Part10
public import LeapsInBounds.Proofs.BandThreeSeven.Part11
public import LeapsInBounds.Proofs.BandThreeSeven.Part12
public import LeapsInBounds.Proofs.BandThreeSeven.Part13
public import LeapsInBounds.Proofs.BandThreeSeven.Part14
public import LeapsInBounds.Proofs.BandThreeSeven.Part15
public import LeapsInBounds.Proofs.BandThreeSeven.Part16
public import LeapsInBounds.Proofs.BandThreeSeven.Part17
public import LeapsInBounds.Proofs.BandThreeSeven.Part18
public import LeapsInBounds.Proofs.BandThreeSeven.Part19
public import LeapsInBounds.Proofs.BandThreeSeven.Part20
public import LeapsInBounds.Proofs.BandThreeSeven.Part21
public import LeapsInBounds.Proofs.BandThreeSeven.Part22
public import LeapsInBounds.Proofs.BandThreeSeven.Part23
public import LeapsInBounds.Proofs.BandThreeSeven.Part24
public import LeapsInBounds.Proofs.BandThreeSeven.Part25
public import LeapsInBounds.Proofs.BandThreeSeven.Part26
public import LeapsInBounds.Proofs.BandThreeSeven.Part27
public import LeapsInBounds.Proofs.BandThreeSeven.Part28
public import LeapsInBounds.Proofs.BandThreeSeven.Part29
public import LeapsInBounds.Proofs.BandThreeSeven.Part30
public import LeapsInBounds.Proofs.BandThreeSeven.Part31
public import LeapsInBounds.Proofs.BandThreeSeven.Part32
public import LeapsInBounds.Proofs.BandThreeSeven.Part33
public import LeapsInBounds.Proofs.BandThreeSeven.Part34
public import LeapsInBounds.Proofs.BandThreeSeven.Part35
public import LeapsInBounds.Proofs.BandThreeSeven.Part36

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
open LeapsInBounds.Folding Strip64Intervals
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000

private def plan : List (List ℕ × ℕ) := [
  (u0,2505),(u1,2429),(u2,2340),(u3,1368),(u4,2847),(u5,1965),
  (u6,1990),(u7,3109),(u8,600),(u9,2987),(u10,849),(u11,2847),
  (u12,2482),(u13,2191),(u14,2438),(u15,2039),(u16,2989),(u17,2162),
  (u18,913),(u19,2008),(u20,2273),(u21,703),(u22,3109),(u23,147),
  (u24,2987),(u25,2240),(u26,1634),(u27,2429),(u28,2027),(u29,1855),
  (u30,2129),(u31,1956),(u32,2989),(u33,683),(u34,2241),(u35,1023),
  (u36,2273),(u37,2030),(u38,2384),(u39,1697),(u40,2164),(u41,1420),
  (u42,2505),(u43,1030),(u44,2051),(u45,2486),(u46,2334),(u47,2284),
  (u48,2493),(u49,2320),(u50,2323),(u51,2210),(u52,2010),(u53,1240),
  (u54,1524),(u55,2223),(u56,1626),(u57,1741),(u58,1985),(u59,2118),
  (u60,2253),(u61,2518),(u62,1827),(u63,2430),(u64,2239),(u65,1910),
  (u66,2481),(u67,2460),(u68,2036),(u69,1934),(u70,1842),(u71,2414),
  (u72,1949),(u73,2451),(u74,2156),(u75,2386),(u76,2153),(u77,2017),
  (u78,1150),(u79,3162),(u80,552),(u81,2656),(u82,1355),(u83,2507),
  (u84,806),(u85,2371),(u86,2120),(u87,2495),(u88,2044),(u89,2038),
  (u90,1700),(u91,1345),(u92,2395),(u93,2214),(u94,2506),(u95,2316),
  (u96,1599),(u97,1286),(u98,2163),(u99,2274),(u100,2186),(u101,1728),
  (u102,2406),(u103,2429),(u104,2542),(u105,1786),(u106,2470),(u107,1601),
  (u108,1449),(u109,2451),(u110,2322),(u111,2326),(u112,1615),(u113,2404),
  (u114,2170),(u115,2529),(u116,2512),(u117,1639),(u118,2417),(u119,2244),
  (u120,1823),(u121,2289),(u122,2203),(u123,1826),(u124,2446),(u125,2364),
  (u126,1267),(u127,1900),(u128,1897),(u129,2815),(u130,596),(u131,2072),
  (u132,1576),(u133,2422),(u134,2439),(u135,2190),(u136,2312),(u137,2394),
  (u138,2166),(u139,2366),(u140,2341),(u141,2067),(u142,1783),(u143,1617),
  (u144,2397),(u145,2137),(u146,2584),(u147,2282),(u148,1947),(u149,1159),
  (u150,2238),(u151,2473),(u152,2322),(u153,2057),(u154,2458),(u155,2443),
  (u156,1949),(u157,1860),(u158,2335),(u159,986),(u160,2092),(u161,2227),
  (u162,2091),(u163,1536),(u164,2532),(u165,2484),(u166,2280),(u167,1571),
  (u168,1756),(u169,2310),(u170,2346),(u171,2525),(u172,1531),(u173,1317),
  (u174,1546),(u175,1301),(u176,1789),(u177,2155),(u178,2288),(u179,2123),
  (u180,2059),(u181,2055),(u182,2410),(u183,2330),(u184,3162),(u185,538),
  (u186,2371),(u187,842),(u188,2448),(u189,806),(u190,2656),(u191,2203),
  (u192,2495),(u193,1431),(u194,1812),(u195,2053),(u196,2316),(u197,2398),
  (u198,2201),(u199,2542),(u200,538),(u201,2518),(u202,2326),(u203,1833),
  (u204,1838),(u205,2102),(u206,1567),(u207,1701),(u208,2264),(u209,1872),
  (u210,1827),(u211,1397),(u212,2423),(u213,2242),(u214,1531),(u215,1373),
  (u216,1351),(u217,2316),(u218,2085),(u219,1826),(u220,2533),(u221,2175),
  (u222,1570),(u223,1945),(u224,1969),(u225,2226),(u226,1193),(u227,2367),
  (u228,1786),(u229,2479),(u230,2397),(u231,2366),(u232,2067),(u233,2512),
  (u234,208),(u235,2815),(u236,1621),(u237,1018),(u238,2072),(u239,888),
  (u240,2422),(u241,2322),(u242,1773),(u243,2584),(u244,427),(u245,2312),
  (u246,2498),(u247,2506),(u248,1156),(u249,2014),(u250,2323),(u251,2232),
  (u252,816),(u253,1934)]


private theorem cats : pre = plan.flatMap Prod.fst := by decide +kernel
private theorem total : (plan.map Prod.snd).sum = 513872 := by decide +kernel

private theorem combine (ans : ℕ) (xs : List ℕ) (f : ℕ → ℕ) (parts : List (List ℕ × ℕ))
    (h : ans = 42 * (xs.map f).sum) (hx : xs = parts.flatMap Prod.fst)
    (hparts : BlockCounts (fun ys => (ys.map f).sum) parts)
    (hs : (parts.map Prod.snd).sum = 513872) : ans = 21582624 := by
  rw [h,hx,sum_blocks f parts hparts,hs]

private theorem checked : BlockCounts (fun xs => (xs.map calcOne).sum) plan :=
  ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,
   v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,
   v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,
   v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,
   v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,
   v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,
   v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,
   v77,v78,v79,v80,v81,v82,v83,v84,v85,v86,v87,
   v88,v89,v90,v91,v92,v93,v94,v95,v96,v97,v98,
   v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,
   v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120,
   v121,v122,v123,v124,v125,v126,v127,v128,v129,v130,v131,
   v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,
   v143,v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,
   v154,v155,v156,v157,v158,v159,v160,v161,v162,v163,v164,
   v165,v166,v167,v168,v169,v170,v171,v172,v173,v174,v175,
   v176,v177,v178,v179,v180,v181,v182,v183,v184,v185,v186,
   v187,v188,v189,v190,v191,v192,v193,v194,v195,v196,v197,
   v198,v199,v200,v201,v202,v203,v204,v205,v206,v207,v208,
   v209,v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,
   v220,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,
   v231,v232,v233,v234,v235,v236,v237,v238,v239,v240,v241,
   v242,v243,v244,v245,v246,v247,v248,v249,v250,v251,v252,
   v253,True.intro⟩


/-- Independent Lean verification of the known three by seven count. -/
theorem exact_3_7 : count 3 7 = 21582624 :=
  combine (count 3 7) pre calcOne plan as_sum cats checked total

end LeapsInBounds.Proofs.BandThreeSeven
