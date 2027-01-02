module
public import LeapsInBounds.Proofs.BandFourSix.ProofPlan
public import LeapsInBounds.Proofs.BandFourSix.Part00
public import LeapsInBounds.Proofs.BandFourSix.Part01
public import LeapsInBounds.Proofs.BandFourSix.Part02
public import LeapsInBounds.Proofs.BandFourSix.Part03
public import LeapsInBounds.Proofs.BandFourSix.Part04
public import LeapsInBounds.Proofs.BandFourSix.Part05
public import LeapsInBounds.Proofs.BandFourSix.Part06
public import LeapsInBounds.Proofs.BandFourSix.Part07
public import LeapsInBounds.Proofs.BandFourSix.Part08
public import LeapsInBounds.Proofs.BandFourSix.Part09
public import LeapsInBounds.Proofs.BandFourSix.Part10
public import LeapsInBounds.Proofs.BandFourSix.Part11
public import LeapsInBounds.Proofs.BandFourSix.Part12
public import LeapsInBounds.Proofs.BandFourSix.Part13
public import LeapsInBounds.Proofs.BandFourSix.Part14
public import LeapsInBounds.Proofs.BandFourSix.Part15
public import LeapsInBounds.Proofs.BandFourSix.Part16
public import LeapsInBounds.Proofs.BandFourSix.Part17
public import LeapsInBounds.Proofs.BandFourSix.Part18
public import LeapsInBounds.Proofs.BandFourSix.Part19
public import LeapsInBounds.Proofs.BandFourSix.Part20
public import LeapsInBounds.Proofs.BandFourSix.Part21
public import LeapsInBounds.Proofs.BandFourSix.Part22
public import LeapsInBounds.Proofs.BandFourSix.Part23
public import LeapsInBounds.Proofs.BandFourSix.Part24
public import LeapsInBounds.Proofs.BandFourSix.Part25
public import LeapsInBounds.Proofs.BandFourSix.Part26
public import LeapsInBounds.Proofs.BandFourSix.Part27
public import LeapsInBounds.Proofs.BandFourSix.Part28
public import LeapsInBounds.Proofs.BandFourSix.Part29
public import LeapsInBounds.Proofs.BandFourSix.Part30
public import LeapsInBounds.Proofs.BandFourSix.Part31
public import LeapsInBounds.Proofs.BandFourSix.Part32
public import LeapsInBounds.Proofs.BandFourSix.Part33
public import LeapsInBounds.Proofs.BandFourSix.Part34
public import LeapsInBounds.Proofs.BandFourSix.Part35
public import LeapsInBounds.Proofs.BandFourSix.Part36
public import LeapsInBounds.Proofs.BandFourSix.Part37
public import LeapsInBounds.Proofs.BandFourSix.Part38
public import LeapsInBounds.Proofs.BandFourSix.Part39
public import LeapsInBounds.Proofs.BandFourSix.Part40
public import LeapsInBounds.Proofs.BandFourSix.Part41
public import LeapsInBounds.Proofs.BandFourSix.Part42
public import LeapsInBounds.Proofs.BandFourSix.Part43
public import LeapsInBounds.Proofs.BandFourSix.Part44
public import LeapsInBounds.Proofs.BandFourSix.Part45
public import LeapsInBounds.Proofs.BandFourSix.Part46
public import LeapsInBounds.Proofs.BandFourSix.Part47
public import LeapsInBounds.Proofs.BandFourSix.Part48
public import LeapsInBounds.Proofs.BandFourSix.Part49
public import LeapsInBounds.Proofs.BandFourSix.Part50
public import LeapsInBounds.Proofs.BandFourSix.Part51
public import LeapsInBounds.Proofs.BandFourSix.Part52
public import LeapsInBounds.Proofs.BandFourSix.Part53
public import LeapsInBounds.Proofs.BandFourSix.Part54
public import LeapsInBounds.Proofs.BandFourSix.Part55
public import LeapsInBounds.Proofs.BandFourSix.Part56
public import LeapsInBounds.Proofs.BandFourSix.Part57
public import LeapsInBounds.Proofs.BandFourSix.Part58
public import LeapsInBounds.Proofs.BandFourSix.Part59
public import LeapsInBounds.Proofs.BandFourSix.Part60
public import LeapsInBounds.Proofs.BandFourSix.Part61
public import LeapsInBounds.Proofs.BandFourSix.Part62
public import LeapsInBounds.Proofs.BandFourSix.Part63
import all LeapsInBounds.Proofs.MapFoldingEnumeration
@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
set_option maxRecDepth 200000
set_option maxHeartbeats 5000000

def plan : List (List ℕ × ℕ) := [(u0,3552),(u1,3618),(u2,2992),(u3,4530),(u4,2578),(u5,2286),(u6,6112),(u7,2105),(u8,4804),(u9,4269),(u10,2462),(u11,4170),(u12,4258),(u13,594),(u14,2219),(u15,2614),(u16,3274),(u17,654),(u18,4220),(u19,1075),(u20,2741),(u21,3788),(u22,4972),(u23,4208),(u24,3328),(u25,2308),(u26,5074),(u27,3562),(u28,4592),(u29,3662),(u30,3475),(u31,1605),(u32,2558),(u33,4700),(u34,2878),(u35,1881),(u36,2764),(u37,910),(u38,2865),(u39,4578),(u40,3767),(u41,3656),(u42,3154),(u43,4772),(u44,3282),(u45,4616),(u46,5124),(u47,4926),(u48,4880),(u49,3816),(u50,4696),(u51,4156),(u52,4530),(u53,3848),(u54,4182),(u55,2228),(u56,5108),(u57,5400),(u58,3690),(u59,4874),(u60,4000),(u61,4045),(u62,2263),(u63,2650),(u64,2489),(u65,2925),(u66,1165),(u67,1934),(u68,2268),(u69,3784),(u70,1232),(u71,1924),(u72,2472),(u73,1880),(u74,3630),(u75,4984),(u76,4496),(u77,4734),(u78,5188),(u79,1554),(u80,6696),(u81,3386),(u82,3193),(u83,1449),(u84,3076),(u85,1947),(u86,3260),(u87,4823),(u88,3890),(u89,2956),(u90,4026),(u91,4934),(u92,2602),(u93,2643),(u94,1554),(u95,1718),(u96,2328),(u97,3548),(u98,3860),(u99,4738),(u100,3088),(u101,5458),(u102,4498),(u103,3450),(u104,4056),(u105,5098),(u106,4682),(u107,5238),(u108,4876),(u109,4058),(u110,4560),(u111,3784),(u112,4588),(u113,4828),(u114,3952),(u115,3918),(u116,2598),(u117,4368),(u118,4588),(u119,4130),(u120,4666),(u121,4834),(u122,2640),(u123,2760),(u124,4094),(u125,3270),(u126,4598),(u127,3690),(u128,4564),(u129,4948),(u130,3730),(u131,3446),(u132,4938),(u133,6968),(u134,4720),(u135,4424),(u136,3334),(u137,4060),(u138,3984),(u139,2978),(u140,4258),(u141,5132),(u142,4320),(u143,4154),(u144,4292),(u145,4920),(u146,2812),(u147,4638),(u148,1390),(u149,6638),(u150,2356),(u151,5108),(u152,3228),(u153,5274),(u154,3128),(u155,4490),(u156,5552),(u157,4530),(u158,2556),(u159,3130),(u160,3974),(u161,5106),(u162,4842),(u163,4290),(u164,5204),(u165,4090),(u166,2089),(u167,2903),(u168,2505),(u169,5306),(u170,2142),(u171,4170),(u172,4852),(u173,3860),(u174,4498),(u175,4576),(u176,4232),(u177,1718),(u178,3746),(u179,3207),(u180,2406),(u181,4071),(u182,3054),(u183,5204),(u184,1080),(u185,3006),(u186,1124),(u187,2325),(u188,969),(u189,3110),(u190,3986),(u191,1358),(u192,3345),(u193,2385),(u194,2486),(u195,3702),(u196,749),(u197,4990),(u198,3704),(u199,4372),(u200,4714),(u201,4528),(u202,4874),(u203,4482),(u204,3150),(u205,4646),(u206,4434),(u207,3930),(u208,3696),(u209,4524),(u210,3950),(u211,6700),(u212,5164),(u213,4780),(u214,4904),(u215,2904),(u216,3916),(u217,1560),(u218,5596),(u219,4216),(u220,1448),(u221,3744),(u222,1958),(u223,4662),(u224,2132),(u225,4728),(u226,3054),(u227,3912),(u228,1884),(u229,3502),(u230,4382),(u231,4926),(u232,3846),(u233,2889),(u234,2112),(u235,2107),(u236,1865),(u237,2128),(u238,2103),(u239,2857),(u240,2260),(u241,2268),(u242,5024),(u243,5222),(u244,4924),(u245,1988),(u246,4522),(u247,5410),(u248,4722),(u249,4318),(u250,4986),(u251,2124),(u252,6480),(u253,4700),(u254,2567),(u255,277),(u256,3408),(u257,2648),(u258,3258),(u259,5280),(u260,3482),(u261,3088),(u262,4836),(u263,4906),(u264,2916),(u265,3560),(u266,1618),(u267,2073),(u268,3011),(u269,1997),(u270,2888),(u271,3964),(u272,4680),(u273,4342),(u274,4986),(u275,4406),(u276,4598),(u277,3956),(u278,3936),(u279,4814),(u280,4664),(u281,4696),(u282,4440),(u283,4922),(u284,4264),(u285,3100),(u286,4998),(u287,4830),(u288,5220),(u289,9112),(u290,4414),(u291,5108),(u292,4476),(u293,3576),(u294,4080),(u295,3174),(u296,5258),(u297,4034),(u298,5066),(u299,4012),(u300,4840),(u301,4918),(u302,4900),(u303,4672),(u304,3512),(u305,7356),(u306,2910),(u307,4678),(u308,4112),(u309,4078),(u310,3572),(u311,4588),(u312,3820),(u313,4748),(u314,4104),(u315,4424),(u316,4256),(u317,4880),(u318,4386),(u319,3614),(u320,5694),(u321,3888),(u322,4334),(u323,4906),(u324,4818),(u325,4710),(u326,3638),(u327,4502),(u328,5062),(u329,4598),(u330,1872),(u331,5240),(u332,4010),(u333,4624),(u334,5024),(u335,4920),(u336,5034),(u337,2074),(u338,4344),(u339,4590),(u340,3990),(u341,3742),(u342,1968),(u343,3820),(u344,4314),(u345,3586),(u346,3702),(u347,5202),(u348,3788),(u349,2968),(u350,4852),(u351,3382),(u352,5962),(u353,3872),(u354,4838),(u355,5410),(u356,5018),(u357,5064),(u358,4674),(u359,4582),(u360,4450),(u361,4442),(u362,4544),(u363,3570),(u364,2570),(u365,4174),(u366,4878),(u367,3626),(u368,4006),(u369,4196),(u370,4454),(u371,4236),(u372,4056),(u373,4746),(u374,4572),(u375,4262),(u376,4584),(u377,3736),(u378,4464),(u379,5074),(u380,4450),(u381,2566),(u382,4828),(u383,3648),(u384,3842),(u385,5466),(u386,6384),(u387,5248),(u388,3952),(u389,4884),(u390,4088),(u391,5466),(u392,4138),(u393,4848),(u394,3186),(u395,3498),(u396,3766),(u397,3484),(u398,4876),(u399,1528),(u400,6424),(u401,4438),(u402,3620),(u403,4874),(u404,4904),(u405,4642),(u406,3018),(u407,4960),(u408,5020),(u409,1640),(u410,4116),(u411,4496),(u412,2984),(u413,4634),(u414,5088),(u415,2730),(u416,3232),(u417,4630),(u418,3500),(u419,2112),(u420,3434),(u421,4386),(u422,2876),(u423,4260),(u424,3838),(u425,2592),(u426,3642),(u427,2912),(u428,3952),(u429,4936),(u430,3320),(u431,2856),(u432,3056),(u433,5164),(u434,3340),(u435,4476),(u436,1574),(u437,5006),(u438,4408),(u439,4702),(u440,4656),(u441,4478),(u442,3854),(u443,4076),(u444,4224),(u445,4890),(u446,3300),(u447,4888),(u448,3760),(u449,2906),(u450,3972),(u451,4518),(u452,5126),(u453,3060),(u454,4974),(u455,4118),(u456,3462),(u457,6050),(u458,4376),(u459,5226),(u460,2176),(u461,4854),(u462,2554),(u463,4728),(u464,2562),(u465,3806),(u466,1612),(u467,4870),(u468,5606),(u469,3080),(u470,4292),(u471,3106),(u472,5282),(u473,2860),(u474,3496),(u475,5176),(u476,3580),(u477,4806),(u478,4360),(u479,3962),(u480,4450),(u481,4270),(u482,2762),(u483,3426),(u484,4862),(u485,2396),(u486,5060),(u487,4898),(u488,4896),(u489,1940),(u490,6430),(u491,2062),(u492,4274),(u493,4742),(u494,5138),(u495,3814),(u496,3454),(u497,5012),(u498,4002),(u499,4126),(u500,3022),(u501,4126),(u502,4330),(u503,4318),(u504,3102),(u505,4192),(u506,4510),(u507,1646)]
private theorem cats : keys.flatMap tasks = plan.flatMap Prod.fst := by decide +kernel
private theorem total : (plan.map Prod.snd).sum = 1975186 := by decide +kernel

private theorem checked : BlockCounts block plan :=
  ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83,v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95,v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v125,v126,v127,v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143,v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,v159,v160,v161,v162,v163,v164,v165,v166,v167,v168,v169,v170,v171,v172,v173,v174,v175,v176,v177,v178,v179,v180,v181,v182,v183,v184,v185,v186,v187,v188,v189,v190,v191,v192,v193,v194,v195,v196,v197,v198,v199,v200,v201,v202,v203,v204,v205,v206,v207,v208,v209,v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,v220,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,v231,v232,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v249,v250,v251,v252,v253,v254,v255,v256,v257,v258,v259,v260,v261,v262,v263,v264,v265,v266,v267,v268,v269,v270,v271,v272,v273,v274,v275,v276,v277,v278,v279,v280,v281,v282,v283,v284,v285,v286,v287,v288,v289,v290,v291,v292,v293,v294,v295,v296,v297,v298,v299,v300,v301,v302,v303,v304,v305,v306,v307,v308,v309,v310,v311,v312,v313,v314,v315,v316,v317,v318,v319,v320,v321,v322,v323,v324,v325,v326,v327,v328,v329,v330,v331,v332,v333,v334,v335,v336,v337,v338,v339,v340,v341,v342,v343,v344,v345,v346,v347,v348,v349,v350,v351,v352,v353,v354,v355,v356,v357,v358,v359,v360,v361,v362,v363,v364,v365,v366,v367,v368,v369,v370,v371,v372,v373,v374,v375,v376,v377,v378,v379,v380,v381,v382,v383,v384,v385,v386,v387,v388,v389,v390,v391,v392,v393,v394,v395,v396,v397,v398,v399,v400,v401,v402,v403,v404,v405,v406,v407,v408,v409,v410,v411,v412,v413,v414,v415,v416,v417,v418,v419,v420,v421,v422,v423,v424,v425,v426,v427,v428,v429,v430,v431,v432,v433,v434,v435,v436,v437,v438,v439,v440,v441,v442,v443,v444,v445,v446,v447,v448,v449,v450,v451,v452,v453,v454,v455,v456,v457,v458,v459,v460,v461,v462,v463,v464,v465,v466,v467,v468,v469,v470,v471,v472,v473,v474,v475,v476,v477,v478,v479,v480,v481,v482,v483,v484,v485,v486,v487,v488,v489,v490,v491,v492,v493,v494,v495,v496,v497,v498,v499,v500,v501,v502,v503,v504,v505,v506,v507,True.intro⟩
theorem exact_4_6 : count 4 6 = 94808928 :=
  combine keys plan cover cats checked total

end LeapsInBounds.Proofs.BandFourSix
