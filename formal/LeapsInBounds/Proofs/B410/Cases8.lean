import LeapsInBounds.Proofs.B410.Lifts

namespace LeapsInBounds.Proofs.B410.Trace

open Balance

def ws8 : List Window := windowsOf 28 (number ["+r@'Jr/6UL&Gr^ptZAM<oPH1Ndf-PH_*>91_*e<o","S#gr3+,XB[(jm>@7i_I55;ZCS7Y/l#"])
def xs8 : List ℕ := masksOf 45 (number ["%4[t8>$D:`[LAdc:gtBJETK#aEjkU35GeeK*4Il;","o9IMA:VO(wdX/YJ.WZJ]E79j1wprLQ9`Y%(+ELB<","2g4Ui"])
theorem trim8 : screens 0x8688788a7787 ws8 xs8 (number ["$6Dhj-Osk3s=herqMZ]AT34J]UCHSpGJ_<v,SO,`O$H3S@nb",
  "L(&Oo%l5Ujx4ZL;v6>m`WrPckP9bfok5w$-',&/($W*R/HnF","_R80cxSVoG:OU`B7<,seoY^)kS2avuqk2EU_TjY;PDJ#qril",
  ">FjIh1_qp;Qh3:YmUIes1faFDlsOcUEKP8@@9X1R+huU`@_U","]s-r-jM2`ohW4,f:u8sTGw]DpjIJm0fi8u^4U#Dn>`K5o5fA",
  "A<:?qJ^:[2DYjI$wZ7(nx6F+v:a4(EIx#Iwi08TQbo%#h+=L","+(]CZ^x_tMqp++8]=p?D>sGE5Kt6k%nKH20<h/N,PwGA.Qa2",
  "f7_O@Uge1m*Y<S%FL>%#XIFL4&mH>L[UiM(6m`@Q%m9POX,p","$Ut3UdvC+BI1qJ4f&x7'R0hFDrNq[k-+Fk%lWl]CPip7,cak",
  "n90mOGgj(%9/`dA:Q@_#5m,tD`V(IVTUv6UIl&N`'L=1s@u2","O]:@qd.SVDn3ZK><T%]K*a:NR4XwpoL<V8t;54K?JJphD174",
  "`BtSa;1UBP?aqqStS:o4*jZ4$)6@_8h=Q__;1X`0N&8=T_LY","]nDckrT.0TQu>GK_it[h$fsfn1)fXVPrNSYg#N,jP:g&$?7+",
  "WCbIKIOqCxcvmN?T9.Bs<*_--U_R^5s.,?[1hJg%RbO_,rHv","&^xHfXlqFv$h6',uV7u;`jbB:)WfJdu;s*L+d(;7@bL$J'?p",
  ",wkwSCm2B,f:h=bVZZQnH<URt9Wr;u[NF]@bAMJ=Pi8fm6G#",
  ">rv0,o*-9&DF1a:c02d>.;jPs.3G<N]Z2hZ5Ck_%8^(*85"]) = true := by decide +kernel

theorem deny8 : Denied 5 0x8688788a7787 :=
  profileDenied (r:=number ["3WxcCA6Hg7uPgkFKJY05[=,7L6M?)Y]0CI0jL)EH","VPvf2#1$*9p-U%28g]6xAsGc9"]) trim8 (by decide +kernel)

def ws9 : List Window := windowsOf 31 (number ["r?H0@4`.W$<tTTdOD1K7D88Ym6<Px1e*<WDpS]G#","4EEJq;SW*G#HP:nOpAt2kHi1M.[Enl>tddF/F"])
def xs9 : List ℕ := masksOf 31 (number ["$-Vg'&A&k<L#52iqUT_PWlAXsKCP^?0MeBF))2C^","f:i:xx^Ddc:agLpQE*0"])
theorem trim9 : screens 0x8688788a7788 ws9 xs9 (number ["(c>79xEn?gI2$Wh*xT3bHX^Z.9R/'P8'smJ_KZQJR)+($tZq",
  "Sw<2m3RY*-[:[i%rMRAFeA1bDvQ.uR9u-@d,7`C,bm-kKak9","[Y]YR_Xqkihq>^p&[HcB9dENVpfKN6[Xll3>qpo(8KBjU9Xr",
  "c^iDn1#99il<0#QQMsHBsA=%Cr(0;pEB#5IsHY9hI=$B$Z5w","(&LJXxAdR4uKoq:`JqQw'+ovV;ML0[nbx=_r).0oXFlN9+9T",
  "W@1seWV05P;,g&ae$p>52:h050kurm^f,`X0oKtdDLSIm$&?","nl[x$EODW%Z9[H*36p/QGp+;xh.>DA1xx@>AN,$uGfo4IVw7",
  "rP>Fb[Y^ObaDO-[5ia5B+1FJFd*UV5-o@>cdI_rw_SLv1FMV",
  "oS#I7c4#i<jaQO.Noh('7,Bw+6BULTlgmp.s,t/@KK"]) = true := by decide +kernel

theorem deny9 : Denied 5 0x8688788a7788 :=
  profileDenied (r:=number ["pD<^onR&a*c@q'C@j^#pDx=i5&Rr.<rdD=TQClGq","x-U'q<?O@^/E"]) trim9 (by decide +kernel)

def ws10 : List Window := windowsOf 34 (number ["+*gh'DfGb2)337)<T;1'u;;0w*dvrEtfiOE,N5jd",
  "YRhP&jj8WD@)Z+Sc5U<Ri=717V=$&,U$2A5.d^re","+wXm#"])
def xs10 : List ℕ := masksOf 40 (number ["P'wk$;ggWmLQ:UJ6^W=oW7`AmgotH*a//qhedYUg","a52NG';S^la)@2-VX1+T/M`3^]pH?<Z-3?u"])
theorem trim10 : screens 0x8688888a7687 ws10 xs10 (number ["V@R9OLiSJ/jsrPQL_jj<LKbFYYrX$9pQ[5fr]FvKDl7n:Q[Q",
  "nGE<GsJ][@8w2$Mbr]=;ZMN[_d>[7b3>/J7E=b$;3Bb-T.-n","4#O1Pg.H$fU7BphD.R>5+$UZU-q?vM4]2##SH'4BJG(Z^-dp",
  "e$-Jx?lh#kOAd,<?-5wKp)+s`7;1[-MvED]b7B*@$fHie@th","b0nJ]<hH/]KCSuu7wcU4k,eLWJl>D31Fc-Gt972Y<Q4*=7tl",
  "JRS/c1kC7,.uj+tdO)neo#HxGYg-4c8S']L$@l:uqnPj=)_e","+]eQ-O.ewh(8#sKJEa<T@Qv5g1]BcJXN*R_ee@<f$Kw%uaC]",
  "3Wps5#rt]@fLjK(jJX(HU7u?@D5V%s.;(@JpggD(lmkEI/R&","91YRY%Jt4a?GZsPd7:BS^Ij-=kWMP$7<aA>VZu2.CGemxWu[",
  "C/$bmP@a[WWE&hgcBOl0_FFcc<g0=x%O2oi&s]p['RU'S:QT","f7')vgYF$?w-0Y1*er,,tInU]'u5Z(1ZYqKWN@JSp/,:;*SW",
  "qY+IFL86P5]=Nwj8&TFKu->H"]) = true := by decide +kernel

theorem deny10 : Denied 5 0x8688888a7687 :=
  profileDenied (r:=0x91392e) trim10 (by decide +kernel)

def ws12 : List Window := windowsOf 31 (number ["r?H0@4`.W$<tTTdOD1K7D88Ym6<Px1e*<WDpS]G#","3n$S<`./_,5U<XRW=1V.m]a+U#,<83Vq.=%<8"])
def xs12 : List ℕ := masksOf 55 (number ["m@L+pO9vVCgd5lS'H0+B%?9HkL4n=81<Yf8O7bM@","BYBam=;:Xck5E*5DNS-qQ'g`W*JjV#;0w/E-W5XR",
  "btOvl:kiq#02^Y%2ONjWi'R"])
theorem trim12 : screens 0x8688888a7787 ws12 xs12 (number ["&E>x*D38+t,JK1CRk5(623L`BvY`+$]QR=@iMZoh.e%1R.`K",
  "M-qsoAqhT]^U_Jx;99RpLu^l3^vK46Hj(%p0NO$jJO@KISOr","fPBJSx1jx]IJ]c.Qrf'tF%/R@EYRJ]Omu*js*S?hV8k'0S^C",
  "vMtN(W5Bm*o.JXLcn*['w*wZE4'1?H-P-Hd9_r0'rGns+34%","`mD:,t87Iq5s8fS)wWSjSPUm[<%m6;YQTebw<U#X';heZvC#",
  "?uH,pfm(LF3==G&LYm1BN,03(#;#DPRdXm756_5$Vc]IH$nl","h7KCn48#*oIUa4kDq(KGo22+d2Ng2@lLHS:jh_mtNu.1@o5'",
  "jKi3wOUIV0tDRp8L*5^^7#W#m3#f*1>*j1vmWidi5KiE+d>9","8]mM]T#efW>#KM'IRdFg#P>b*[Ne,R%v%a&@4Gq9R1i3.Xt)",
  "&dYV7V&RxNUN6C-FB.u[g3^;BH6qRSm5cP2M$0:BgIW?xTl=","HJaW?i`o0UB1jE42awZvO+JB/TZAZR(o#-g]*?@M*.ijq>Jk",
  "lstGIV*AaN7O^Eu;3Qlnul[^Qxu[ZkIK=h0i^)eD28M_cP(=","d@d'tNag8fG'6X5O_UmCd(#SmsxT,8/9uMFkMIr>h,^SO@i?",
  "xYmnXp0hO%$%C3LOBg[BJnu$QBlc+qbg[:o$J%XwXlMp'0(^","oL/47SLRP'pGe]BFMY"]) = true := by decide +kernel

theorem deny12 : Denied 5 0x8688888a7787 :=
  profileDenied (r:=0xa91c) trim12 (by decide +kernel)
