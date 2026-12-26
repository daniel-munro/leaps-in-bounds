module
public import LeapsInBounds.Proofs.B410.Profiles

@[expose] public section

namespace LeapsInBounds.Proofs.B410

namespace Balance
def b5 : Batch := ⟨Ext.actions 8 (number [">Q=1Dbj%qtWZOU42`n^s/Ym62+#&gfw7W9sXf7BB","qLdlK^oL5A(PPB&&a'u:"]),
  [(4079,5),(4067,4),(1007,4),(2279,3),(1816,2),(28,1),(1994,3),(875,3),(3047,4),(3253,3),(431,3),(2534,3),(2027,4),(1438,3),
    (3051,4),(3559,4),(1693,3),(1849,3),(995,3),(2915,3),(1180,2),(3220,2)],
  cut 16 296 (number ["$,@]f9@=W0aJXv+/cLI=CIhT/xBlL6d@eig1*=_0<5WYg8=f:2","*w7@^jAP6(B9G"]) 0 0,
  [cut 5 281 (number ["<@x&lL>0Cxk2;fE&mZB:vQwX-h7kJV3d[OBwg~"]) 3 0x997733,
  cut 3 143 (number ["H1#_d@*NE]X7#l3CRs;47"]) 2 0xaa22,
  cut 7 283 (number [";Q1ue0l3MZJ,A;9/-E17$YFj8MDU-M+`s`279oXd7#"]) 130 0xef33,
  cut 6 146 (number ["$,DG2M)^0*Y6DwNS8N*dtpO2`%"]) 1 0xaa,
  cut 7 419 (number ["-IH+4OBuY8(pBqE_>TQWpn1Vpcj[ORAX%EE,u%VurmE3r]CL0?","#2o1cwKA+8"]) 262 0x2edaa264881de22,
  cut 7 157 (number ["+vv-D0(apo(2=3If1dw]8.QD3qMxvfPu:f3ox-[4S"]) 130 0x26622,
  cut 12 288 (number ["=OF3Gi8LkQkW:GNQhtpTd@5`AKb`2'xP#?L4e]v-fo+[ogK)2:"]) 130 0x37722,
  cut 22 423 (number ["@F(@)#6TS.M4X$HB]-ArIYpI@_V7uvOp$>6a$)x8F$I^pJD;<)","<UL8]v?.PE'hfw=cI"]) 258 0x6ef22,
  cut 8 421 (number ["$xUFEVb^bb7/0krk$kS<XZFX<sJV`iD$H/xa>C[['V6d$LjY$V","G1,bgC2'%K,Vd."]) 264 0x6eeaa264881985588811,
  cut 7 285 (number ["Q,w$?>HMC+U(AwuEG?2w@Wv4bI5os-`5p[g'c[8$1@ds#"]) 132 0x4c9de6622]⟩

theorem ok5 : b5.valid 5 = true := by decide +kernel

def p5 : Prices := ⟨rates 9 (number ["$V,_kZ<=LG'Q/x_AdIWhq.f6_Vhs","I#'wv5`nihde0smwUax1V9$ab_<(",
  "=ZddXSAavPgb<1w`&a@DU`ie$#`u","#BJ^q/Glbbe(LI`o&VDvc116h=EU","i<E]GfJ8B<lipZ6he,+%+mbDe*9&","go,mOmx;?Zd$eb4HSXv6?Xe/b.V-",
  "Tu3<NO^@nOw'EFKo9&c4j>DW03=/","#lCZP@gLT=x#E&E.e*iXQ/bQwLIM","$ln>s.51@:^LaR7F&j?jUg3/U.b?","Tg=_@PNQT/&I5:1h't)T9WZ($AbR",
  "DI_EVlku[TI^A/e(<Dn5O5K<QE92","&wq:c4lFj':a[CC;%"]),
  (number ["-Z_j=mt;$qXgbdX#G-<d-wDfV-nhh6^5Z9AOH@[w>EV,[(`V0p","u/*a;l_.rMSoRg*G$X0=%XKC:0P?+/8Hkb1?_AF`==t)&1e&iN",
    "[1hgt^ZnJUQZk&e%K]&G76DE87V1KW,cUJO$%A13%E.PxNpdo2","`0T;Jk+uXv?s)[ZqN&F];6a&I:3')*cXlo*5sZZ*:XeL#oN9u*",
    "3O/SF4u#^ncKceqcx(3?UKVC-+`DuHN6IhNnM@/tK>*%GM'3+s","Cm"])⟩

theorem valid5 : accepts 5 b5.first p5.cuts = true := by decide +kernel

open Ext

def group6 : List Action := Ext.actions 18 (number ["$/T[i#4$[va62k.6kFCCB7@Yxo:53K,-m0B+'X%U",
  ",GHSBX9K(g=suu7d?r^VOa;MwpT*ICv2E5mEahkV","BeSADO8d>%2$Cp<W2EUdc24tm`6CSn#kG>'J*nu7","%?`S^+e>30?va@X"])

def b6 : Batch := ⟨group6,
  [(2478,3),(923,3),(1399,3),(2094,2),(1523,3),(604,2),(2039,4),(853,2),(3007,4),(1459,3),(989,3),(435,2),(3070,4),(860,2),(2404,2)],
  cut 18 310 (number ["R5,+Gjm7gq^+_Ait$Qo6GomVh'']jJtSi,KsdsB;nr2o;]]p+(","h<PlAc*<]SX[ZFq[YeKe=KDt*nK6cGeKm@"]) 0 0,
  [cut 2 274 (number ["9<[[cO;$j)/bbqwE&&sn/^1s`sLA"]) 4 0xaa993300,
  cut 10 285 (number ["$3,.Qkh7N,CPYLNPVhWv4iFYfVmTARoV8V&,N6_%l9*t$:"]) 2 0x9944,
  cut 2 146 (number ["$7,ewv#_o@x_bN<O;jwM<nt0;?"]) 4 0xaa998855,
  cut 8 157 (number ["+vtbh2)*I]YBrVX_uUrv[lauepR)]9qTAa*PL)1:X"]) 2 0x9955,
  cut 8 156 (number ["$K>BD=BY-lmgYsF6U:bQnRMX(Ie9CV,$1/IEL_#>"]) 2 0xbb22,
  cut 5 287 (number ["kQhj@?hDmC8J(2MY=TkRCes]?+-=HZF4mhWR_Hv9%J(gDT0#"]) 5 0xbbaa997766,
  cut 9 296 (number ["%QXFXQ3TnIm.c+5Q*[X4EmKgKc@/qsQPP2-xSP]]k7NVa%RgKl","@rx<u,S_[WqiM"]) 261 0x2bb6a98859822,
  cut 14 420 (number ["%^wqTqE_YMo-5E/>'W)ZW<pHgV+eIl+Wt.]UYquQn+'$7eV>$S","XFOXJGvKCjO%"]) 389 0xbb754e2233211]⟩

theorem ok6 : b6.valid 6 = true := by decide +kernel

def p6 : Prices := ⟨rates 52 (number [".bPAZXSv%?77nl:ii&vF-6FxOv/0","i.D(lYOlx8@x/ARt$x@bsM,ni7PM",
  "`Bp(c.sa`1opW&C=MwN,cMf;Or3L","+YB8A7([xx<(kd#=;t(L`P_,nk8*","J:4h],-[1WLI@<[76.,?lwwJ^?.b","o6L,n=0oFZl?P<:U5=VRT=L2WaeU",
  "Snmu^([4W#9[Q2%fDU3?sZW=%=7t","q(2E>xfm`L-nsr$2.-^.W7&_;LSI","@R'i+dr.XGO*9GxLN0BYQj4U85h+","Vh7>SiV2eeZWNeO5;h+^8a+K6/p>",
  ":$8pww<QV4WU_o2+Hr28(cb(71Gc","4bjvbI0=.odqEQ>2S#F_>G+2Zk/b","Rm%cPuwqPETGvS6=HhQiAl-TGNg+","7L29T9X&J=(>@b$Bj=VHDpQswJVf",
  "'*j]@gEXa-))wgnS4w<<#:&qHw-j","Du0lZC@/92VW+i*8a-AB)[r?DZ*+","R1_4G1Y??Ab*Vn`Gt(6nm(=D/0;0","Qp^-+*gnH29c/&AKm2_H)iDMS)AW",
  "fNJ(qqh`w)MQ>c.X<ixgQKBbsrLU","oIuQd8bKVACDl0hRW%=7@P0JC%nN",".i]L04-CCHu$LEv7BtAS/]EO:c*P","Ol?J-cL$<k%Q>W^.0etPw8-hi,FT",
  "$kGu@snGq$8R4xd)J^(M[DHhJ5hG","%qThn,&lnvdQ67'S4ngj&,s3[/p-","5VY$Z?mZUO>mmmgV,:(gX;-5ZGCO",">)=lV%TM2@21_aF)7wiQN>(F21xY",
  "T5?a$/)8b>6xOQh7G`*%HU`wo9dw","7p=?aXBevMmn^aE-Y0T]l:K9OKH+","47#b)C)(-,Rj+V>u0,eR(n(`:_?J",",:tBNBaj(>?Md]t?:eAA2%Mesvx.",
  "LxTA[u+%:nHA6#/5vIl6+$ZF;jm=","=^9R(8NuJ@/a9GZ0&Y9Y8#kt)4xR","&>Ve`YwFG<5-8M>5YTD,,w=-lcn.","X4^*`jh3,>x)#7]-rOoT305S9:jY",
  ">#DeJxTOS#(cCv=`A'_WH**qqWB9",",a@,4I7iD95W[x$sLX#vAIj:;`VT","t1n#0sVtl8_05m@L`QJDQ>T:1R#i","jQ/qov@AGm-6&R0eS/hYfw.sMs>Z",
  "<%'s,LoSF?oXSKIQwR8AJ/mp<>w/","EpiE?gent>QWs?lWfX:OfoJBN:T+",">4]TnGkhl7a5^d2e@E38?6,e1e)n",":`+rpQ>eCd$epLRNbWi2DJUiM3sL",
  "^t9bwPZ@Z^&f[#kXSn#;)877G`*8","B&lQOJ-0&uqc6@HX[ke8pscgZ%Ks","lFI$eY=1(3X4BLt1AI4>rNavNM.7","OS81TB]CCwjYN-J7*Fl1,qCF0=b=",
  "FWB,[Jmm,KJ:dNOEFN7f]`7-_FqT","$53(USYCXWrG`'t5V8cT3#M=31d&","skd.=+/dfT3HalVBNdT)jFQ@02lJ","/ZnG(Q69nS_+ZE#ZZTtk2ObU`Le-",
  "mFEWT19Yf<]nb(']'gwLV;FB);cH","^Q,YmJWUJWi@sGFq,,&/YrZ/4'OZ","qxDR`ENf;d0^.O)82-Rf`G(I-xJS","9W]]`A9232Y,ursApkhIB*1*1p&3",
  "BT=xG<dr'YtB_,(r*bsZ-EPXdTi4","<SUDWe)4f>r^468,Gp'Hbu?v.ABD","%K8<Geqpvm&,7V:/?U3hlPAkaD>6","I-5I,s^H,6ID9C1c]FW@@$gWJ0lH",
  "VE9B<:ZEE4q?ef$,WhVMp(_`c$^3","tsbcm`gJPIYkerT)R9_p`rnv(CvN","luQllq/D($7<Va)La5UWH/9gr'>#",":vjCm?ClYXQ'S1.,?9(]5/'9K<_I",
  "4S<XmkTT`[R$ScZ]EO4/&lG<bj=W","-sL3<r0S^-.A;m/w,B;QtqISFU(p","E-&);B5$O2v?R3f.Z8l.Asd6*d9r","iS#;vpvwW*=#pQ*?M&7@1d/V<a/s",
  "D_N?vPB*F6-7Faeea&?3;[[:avJw","l%Lu#W?s/&`]V]N(VLEivpI_F$J&","&4[g-C$fEG$Ft>a(X1NNZG;OpV9`","3YIVgdD^SMPvHAASo.B`qxdrw'N&",
  "Rg)RdxR$Y0wO.MT,<*8)WFIMa28&","7,ts.D[$>u:R7?5k%U'DGvI<;J-U","AD9VpWIJARlvsGauc=(?,)+Hx?%5","5La?7YJq<DTU0-1W<Fh%#Fg&?^OS",
  "YiT)[QZmfCe5ws8sBIL>3:pWC*MU","=:F=eOnbj_hx:ie)J0VtMV;wEtu(","5b@WCc/w2MO#+%UaTW@Mx[a+d:YN","a^piaibLVLP4MfS0_V(OpIUd(9#B",
  "XHP=gcA3SjoB%/lY<%V7f^UV,5Bt","tid%&%R4-^<Lkl%qkog8h;]N@`Tf","A6i:(rK`&xst2i^0ukGg9Twkjv<>","@+_<-smQC%Zkq[)6i#Kc:srZnRHo",
  ");epbq39B-R0:d*`;a/VeMOD)Zfi","-:NH2Qrvl=7`JAa&;@vdsc%3U#=h","Oo$`ng@).L+K7.]w5va&PO:&4G%G","Vhk6UqR3.`VH_,99'iD(U,:98T]d",
  "S+2~wq%=K$@Bh;h4a4kB-%Zw+hFu","9*a&r%Y>%5Qa_N;IkRU'fl]rV^9W","UP=b:RL>[CWLn;PAwx/sQB?l?pUZ",";w6(`8(tt%?&D''0;Stlr^U1nNPe",
  "v/ucNx_vc..+UagmuBO]L6r<YPKa","_:6OXogBOQJqSS7rVa4(P_8;h(jb","Jvc0WViYRB(WT&u<X3Rj>jhEp@7B","W$UomZ?t^PSq"]),
  (number ["g^s1mR;5]2nea&ciw:W@_7Y<uQ8VV#ULn)81?mDvt]*S)27JIX","I,8n>EGi4UeZ0,Y7O:MQ5I1=PO&hWqI[:=<HUYk_etQ=$+liTP",
    ">'O_,kr$2t,6Ye^rbY2Fpt/^hx=XO9kIH&k@d($8-J@+q5#2Af","UbGCU7e%;c&p#U9Y?2^h1n,9qV?XXXSuXxQ$qfeNeFf=I%f0,;",
    "`UFvcic=;XODWIqO[bk+Pn5^G.A$Rl6s?E?E100>8@<Z32'=Fn","07?10i`5ao4wtj_%oo1i?@(rM$H>JWZV<E/^7H%^0q`*OcgImb",
    "^ukTH@WH(w7%fiL?2pM?xYDSl[._+_AeoY3bSb6c;q&]Dx7E2S","8Qa(HAg/TJX?"])⟩

theorem valid6 : accepts 6 b6.first p6.cuts = true := by decide +kernel
