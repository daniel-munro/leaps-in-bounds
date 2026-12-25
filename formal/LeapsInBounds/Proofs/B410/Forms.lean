module
public import LeapsInBounds.Proofs.B410.Balance
public import LeapsInBounds.Proofs.B410.Slices

@[expose] public section

namespace LeapsInBounds.Proofs.B410

namespace Ext
open Generate

def sym1 : List Action := Ext.actions 12 (number [")LIv'Vh^RT?xk#hVxdG_DHs_[aYZv+V+6wgeX[NK",
  "@,_+Fk-^#of:(dW_-:1Yek^fY[m4BPx&CfFh9u&-","vT2+3TV[j9"])
def pent1 := (terms12 289 (number ["$H0E.d:Y4vEo^CCZmUhvMXZM4^/pn_J1G'?;$&uTrM=3nOBBi]","S-"]))
def set1a := face (graph12 1) 12 pent1
def list1_0 : List Step := [
  (1325,216,(terms12 954 (number ["'a;X`n?7w=cNE#xVc+H$Fl/Vx]>@JCkc>_CuY(f2cT%f2jNdfQ",
    "u-1ak.&['vV.GpW=/lWH/A(':8b#fDlHqfSr0<6McnR15+HMU;","C8H-Lw&SV-j$3Abo/7BdoP#XtuK972PON4uY"]))),
  (1452,476,(terms12 1079 (number ["XHW&mX4f(A4V/,eTVKoh]6$Xj#'63+/nvVv@tpv)jN7%BRUR`H",
    "[NL<I8'%^`^hFGv7fagC5GV6xm&CZ(9YrID%o^Tmo'wKZpVbA@","%+E>Lj'2Q3w%s$*`3Ht[K>C36+56_=>4hns6Q"]))),
  (245,80,(terms12 822 (number ["fuv8Sr[$s:rxt@JxI`.c`l-d[8OuKd>,*O>evbaV04&EJll^7[",
    "3w>J=gl_/UWj[>ri#jNRukSdn,eQsqBEORc/7qW_:^7ISDJC_v","4n])j0L#m$Y-Qgv)."]))),
  (1295,1005,(terms12 1204 (number [",%dd%xB=lM(8P6KvhD:AQ$?IQH2'7#E2$'CEFI'[_n#6FIfimF",
    "=Tfx:U=r-2fAh7EpCAOZKVW6+<uj(reXUaa-,vmVD+:_uU@ng4","Q+%d4w'`r)K1;W03x8&$FY[8?pjPKVO9_9F%K_"]))),
  (1468,675,(terms12 1204 (number ["%RE71:/kN0(4kS$8YM_WE?#mWI@db*Hr<wqM`iS8Ek+*N2ivtg",
    "xZtB-s(Ox)RJ<wgpFsGD&OA%i2>ZUno7idAjm1eccmq>p#wbGN","RsFS1x7sHg[@Js*S[Xor?<2SQtLVhV5WShHBep"]))),
  (711,506,(terms12 1075 (number ["e&ruK:e[6F<C1h[oH+ke5YfnFhJ_$NDA[WFujUjWdwT.>_;Q_n",
    "+hB0H7j.#vouWUoK_g2sjWe<s7NUp,V5Ag.bFgh9ekV^Lb+TfL","ksl>qX#/-t<p0NBLfWVTXx,p6NX"]))),
  (997,114,(terms12 817 (number ["4jY=b(35Rw;xWr6;ToKDFs3Vf$h8Ii$6?g$<?2OjSY,u:$a.bh",
    "G#MNcFj.YZ6aB$8'g+i,x;Z[&8s,+C@dA3&a672v+Zu`kH1S2>","1pMa)?*"]))),
  (1310,41,(terms12 685 (number ["V)o-ko,#<0sB7v`f.E$Z3m$I0PIl0/s1w7rXt)(YeB,B[>3Hcj","LcoN@nDB)@%+A<4jPRvqut.DSF&I:fd/v=X%TH9'W"]))),
  (365,16,(terms12 421 (number ["kL2Kcc1jL%Oe4Q=R5D2Hw-qsd*AM,`Al[82g=1C4QcA^AvfEYr","63&`m5I=(nGKt"])))]
def set1b := trim set1a sym1 list1_0
theorem cert1_0 : runs (graph12 1) set1a list1_0 = true := by decide +kernel

def list1_1 : List Step := [
  (1988,13,(terms12 417 (number ["&Y&fHS:&$shti'-LDGb0'+5amA-:JCj(9jAk*%_mpxv&YPMi#+","wR:@$Q'"]))),
  (1359,3,(terms12 142 (number [".l1bp_Ni5OvFQFt-:P~"]))),
  (1524,3,(terms12 142 (number [")`wq<0$>=uA9YeNB$E1`"]))),
  (500,3,(terms12 141 0xba5b2990c84322c94482b11095444)),
  (1500,3,(terms12 141 0xba5b2990c84322c94482b11095444)),
  (252,2,(terms12 139 0x2f0f83c5badb667331ac8c432)),
  (508,2,(terms12 139 0x2e16c86421cd6582391888432))]
def set1c := trim set1b sym1 list1_1
theorem cert1_1 : runs (graph12 1) set1b list1_1 = true := by decide +kernel

def list1_2 : List Step := [
  (504,220,(terms12 833 (number ["oT;k.Pvf+bvfn>?sgZgtCJ+S@7%mt0B3aPlC4t8>dck#OUaXPB",
    "lmj$kMn(gPR]`W6afgVk.Q+UMmib-olPcIUb2qHfJ>VcC&$%Ep","TqOvx;Nv5vs^:Bo1wSetUEJ<m,tU`SFP=DwFgU-Go"])))]
theorem cert1_2 : runs (graph12 1) set1c list1_2 = true := by decide +kernel

def final1 := (terms12 949 (number ["7,[grVtQQ3tLko)'Ecm[_C7j,uFnuPiif,IH/2Qj+uZQemM@EK",
  "jte/*vYeDl'b*O8YkDpYTE,GKj]h#88f=V?I5e'ddo;v%77f%w","Uh.RmU(Gd*^L&ZXKM=W&B2b]"]))

theorem no_triangle {A : M} {u} (t : Root A 12 u) (h : full t = graph12 1) : False := by
  have sym : sym1.all (legal (key12 1)) = true := by decide +kernel
  have h0 : Safe A u (key12 1) set1a := by
    intro a ha
    change full a = graph12 1 at ha
    unfold set1a
    rw [← ha]
    apply on_face
    · rw [ha]; decide +kernel
    · rw [ha]; decide +kernel
  have h1 := shrink h0 sym cert1_0
  have h2 := shrink h1 sym cert1_1
  have h3 := shrink h2 sym cert1_2
  apply finish t (y:=396) (ts:=final1) (h3 t h)
  · rw [h]; decide +kernel
  · rw [h]; decide +kernel

end Ext

namespace Balance
def cases2 : List Record := [
  ["%ww;],V7&P]OP%x]k46Vu6_MU0--1^lR#[]xgniW[.","aS-L/s;^xnD$K6cLkSvf"],
  ["*au</mK@#vdwQ)jRCUfB0G$D/'G=vDCc5/Ii_5X?>M","]$47OJ?V?;kDp1*raw^1&N7.5kHQsrf0wXrrP0x_[;",
    "CBU:'cE1=XF/vve]#W_Lr#Wir7Q+:;F=a/CAisH^92","6G@6KHnJ7>$=(m>0ZvQ=6=&mIv3[WL12GYA`I;-"],
  ["E_IOmL;Sa5k-pEwW>^Hnktg-2WH_4aOhL?eLRR>uN=","je^IKCAoEgf1l4$WYcF>IG$10/(7p/wLF;A^6gO?(<",
    "CO>fL.mb-'UFk%xW,5eH6AI,9uLgj-/i:kB2[Y6Kh#","x8i>]KQ'k9-5H#%/VQ^l]^Q'O'MBH0^mln04@i17m$",
    "19((RaaE+awC9Rt+Z1q'p8vhi/Z)TA`OWcL`H?Hi>]","Y/SgZH-x[8%/[1n9Z1mYZ/^]5&Gu2saRv1IuwkF>tm",
    "<`K=#$;ZkVDIEiIhNV7sQ%wLtJJ?]%@VFU+c8?1rV=","7&T#W8M:l=D/rCa8Lq=>UD?WmUacOWwDJfgtTii4_1",
    "#DB(-c]3^E4,u+.IR,BLI>mb.qS,m4XYYDH.hbC-)*","NvxGWT+bu)"],
  ["Z_FDBO13?@qFI'o]r:KJC8WsN2+>L^;]5Y<[['*I'&","BIF&SEYhton&7YwmVLO-1*t[#'r8Q>ZTKbTAj>>fC&",
    "*4&J(qAHU,.GU0UQb9;_kB2'0k-'vhRdkr3KEpG-6&","BKY*B15(+bw(rkJaqgf/U^l`Z4>/'gaFw<>[^$Tb66",
    "f<)kEH(Paq9*/eH_dsd];JsEg*Prqs@_446H?Nf>N3","SR90=H=Yvq8MQb7.K5Y]"],
  ["J]t)^>Dk_)Vs0`=P_<9C#ab(3;3&Kn/,h&3')<UV)C","ne<b&X;X1cuXPu_lFl^t3'-nTvd<h?j:Md)0s-xg0]","+r:"],
  ["&]BW1mJ>VQK0WNSH6tTZUg3wJ?JK=8J+7C[G%5^Kft","?ZbPh852T/#I$7rYV'7Jxl@<'H0^Q>qKautf>cnKm"]].map (fun r => recordOf (number r))

theorem no_shape2 {A : M} {u} (t : Root A 12 u) (h : Generate.full t = graph12 2) : False :=
  verify_sound t h (box2 t h) (gs:=Ext.actions 8 (number ["At;MP8qE.t1OZL-hCNxPJ40NKh9tXTBa:todBNDx","cgu,q.[5M#I'cIlZ07ph"]))
    (rs:=cases2) (by decide +kernel)

def cases4 : List Record := [
  ["j#jj?U9WRUCkbp/h`68m%C9S-HW7;m1SsuHMYjtxf]","8nmRBLi+?qM25fnTFHpX6M'D0+4Dpr23go?:)L%$'m",
    "IKiTl_/x<Zg0.n*W,nGpT7F7l:_AB66QHn3hCT7_2"],
  ["&h,Pa?<ve7[T`.6,9I%Ue,aYDt5,b@Nkwe=Xk1rv>N","BE]4=[Aun0_4s$R[o8l//1ok^[Jk+[Q1=l[q'FdUA5",
    "sD@=p9c/oNsqDkl6RmZG+Vo#Ym+%Vm.V>'N#x6f?*K","/xZ-/:nbTG6G=oObbm<sSX[.W.du(FDCXwMx,,nLD&",
    "'**AIA#M`'N<W:o)F<'i_L/cST#`;iv'd-'_2Ob@mh","Bx6hdAB`%Zfj*tAX=%Tf<vZ#V@$+VQv)M]KOs$38S<",
    "[gFJdgrhY#u4oOYS[kpQgWh>v8sNAwU6tEiNG4IQn2","=aA;DgL2w1fOcE2VPX3Qi&K*fPKc%Z&`Zam;*vRPXJ",
    "hU5XUvlZCM^<34#NK>5W=T7/]+%'<Ltw$uqa5b9GxL","[D>[TYXRVPr@%4^SiW6:x=AG&t<2-;tEnPJGXKX+;i",
    ")_3J,/MBx:o6;u4&joK&qkY1$EW9;[;6Yvds]wS+DV","_9?;wrK@;5VTV68D-"],
  ["$'JDBn4irAL&eH,5O(FW#hSk?MU'%j:(T^ILjp*=N]","D'VX-5.F7(*I;wg.[4P`,U@7q*[RSFBc0bn5/Xb=q/",
    "ok0BX`kS4N2PWT'vxHE;DNo%e7$1En/7glJ%R)_$[J","5pD)o6VS/mG?x1S(Pu$,XiN~dq&Vp(M5`wl::#_>1C",
    "k@5q$EL?Ux%lB6,siqv+&4q'1KHOJbZ&vY/<.%UmP&","a2Q/n+0l,j-28PFpBV(lSgR:hA95-p$K3V+[bXUTAs",
    "F$/K7cL;e;.pI]qi(7F];KB:>PK@pHj.M@PN:_t=^2","wk71M;R__i*x9_2tgmhV8g/P6]XZNimoV=DxES5H?"],
  [")vCta7AEwi`TT[Zc9E:_5SUHb)6'A0,Xid41S`hkqp","em$N'=5+IuL#&H9$ZwE:;)@9]2?4c0,2$/Z+lJe]&r",
    "aNB1kfSm_jGDKb,o^-O-^Pn=7;xEx);[S:q:Q9[49?","d&,vCm&*_r<$mR?SO[9]wA`_BgCH96ZXU;qN/32u8/",";C;`7L^,BC&-`p"],
  ["s&mh-3iwHwdcQB&G,snP^KU@fh-9+s%2%lcE3#R8UF",";XCml?cC2v0x4YM@MT-v$M)e_t.)8v6(J%e,OvUFpK",
    "S]23;Db&UaTH9n@DcR867:LR=],i)tFi3tR<O4B9pE","6KI*(r?0Xlwi`BLDS@*'@Kd<=u%n7H^`*%qP1Z.q_C",
    "LeJI-xt/=_`c<1,u^LvRbmYlYg%H.&H8;kWNY.sb,3",":;rZHpF6.b^6B48_9r2wK#pIlH=Z07bMkupJOg>^Ba",
    "Z[&BFxL2a8WBK4tup+S&GAh:N,(4Q,;@URi*-kqxMQ","3q&Xg$YmD1p.,p5$2N/c,>Z,>s3++3va?fG0Cg?[#d"],
  ["&C$@+8K6CDw)9#&D-27N)aCWkg=$T0MK._UbHP&eXI","JawCr1>_9[bHJEwFeWR_b?ox<=]drCgsw@S/D0Vo&W",
    "hrC>6`=2*e]L4.G*n@i;+Zi`9t:t`ATUO$.>vC,RSX",":@CRS3a*m1;$6trLANl@jf0G3JTH1dW;VLv*9B3qQa",
    "f+ND2xBH4Ig&O]Bl:a2ZhQLpjLw'Q$]0fEV_wvLk2A","_cn8O^mj.3xCf)E4wnL49WkCVBhHFhc;.Y[*'cZF<3",
    "?C^1;q*WH_A<*e)G*#Kv-5jS^w9e2>[O0Yu`[Dhs$b","$#>60klN7ZoTiWq(0`IL$xMfq,LEa7#`HCb/^?JWQi",
    "FHWarj,ivd37Wjpx6_7nC-,><4.U`UJg)_si5,6an/","w'NLQJ.i$;LLI^*ae*RHN_j"],
  ["'P,Xj4BmA,G>FMMG7aEO4'+SqPpXD-otcF/BD1,Rds","^$>FJHviI2c65Pks3BiTFa82mcn-$:Ca34*hq=1^3_",
    "aB#S];QfjR8b.vNa0kEd=ts6(0+Q/20h]j_+K#B/a@","4j(8$DRw88(deTR[5)&sd72ix<PD>Ffth5nlYuMPgK","=5_5TGL"],
  ["S6b&DjMD;aCWUl7S?&Hh&qgUG`WsuoXgZ@?]K7e6qD","okgbuJsE]3]q4`AWr/CPjJ+`]-NCr`jM,)TH0Q%FC[",
    "biNLUkLoPx=)rGw+_GLI^cBOA~f7AEI#PlL7>+G?J;","F1?m(-T6i-deX63/7tL8xxSVJ=c>&$M$VlYA6v)oFb",
    "1>Tc:goAL#TJZESTu90vnVOl#BDw`%)omj@Bui>$*@","tdgb.BmvOap6_fD1@2kK6_qflf;ju;aM]Pb5d_#32J",
    "R9q(uO.m_$:Q0LpfTs,hF-LTD=e-]t8t?0%7g@SBna","-*`'[XLTf?T$??$=VQ;Tuf90qE5bJ/#RW#^ZiX7gI=",
    "-RZSYdtYZM*2_c)*uJuMu,8hF$[:UUxL1O'Wr:t_9T","cMWRejC#<Uv^kKc?j4sEvbVrQ_OlI8xM@gQiOb2RLO",
    "C`a&H;okoT2?@%n-qKs+pE5DF]OctWp;LH@wMc8l02","xRFgjd@oJ1W2Bh$K3lgCYd/Q1su_S/LJt)]J)Z/HQE",
    "vj0#3wjw.`WQV+X0f.&S%%ONN&U`XQX]095G^AdrB'","F0Z"],
  ["$h>3r44s<GOvi+#YT>[kns8LQxHdfUEkcmjU:1jUIn","(DcZt1pAR3*wtLr-inV"],
  ["$fU6)gl0`s_1>Lh<L$jd1Lsc^DHh'qn%U%sgG,E2wx","G5fo:#sv<P<>3tl=HV+S&L<UOp37?bH?R0XjvcbpO&",
    "VQElqP-.SlNl=oPP@.XX-GH#m)>q]N^nT&D&SGv^2;","TX*eXG%0i`^V>655B:lj>n>%w^HHQNT+8q`sj>;Bl3",
    "<lqG?5E2l>8($Z/%Dah,e#]9?QtTX0:=ivpsi$t`8^","C8B)nrrs$fE^KcC_K`_8E5i(1CkU=]KIEaRD#=#*x8","Vufq+RuWA'$"],
  ["$%*G1oVe0eN4FjQo4,I2o_/ci/*xtZ2q)?M50<_`rh","P(so@ASJPnDvrR"],
  ["'x7?,C6Bn<-'C6%9,V5K=4:0EJo@e.+AI7d%`je2`4",".j`<DY2%i=9A=l-D)nUP+9?677rWk5l?8CRUIa']4g",
    "N`%VGNb7#lV3ngdL40KYRU#6/D4J)8]iO:7[(7.fh=","(w$&_(KVXF(s)LCnxPON<Ig75AE./>HBPu[l2c8IVE",
    "Ss1TjIgZ.'BYfTE.@i`EM7wr[4RWXwxW6T^(Q(SbUK","+Ya>eaSJa#]u2W;ceV4?nl]w8Q3,*rbjL%_@p5s2>7",">'#;g2L:->w-&=.V<6jZ"],
  ["/bvpvM682$j-Z*7;Ql6.NA0xNC[8-,NnCcH66YxVQK","O]OGP=dP#XM/Ad-IXFNAml2bl68ZX*EwkkhrE+85Jw","j9iTNa>=AL<&9qj"],
  ["+'#$OD[ZD-TqN(Y+'t7KUVDpGq;P#dmp/_>`/LKAk#","EXo8,CF'(iPw_V"],
  ["&o^.vrkV5Qu*j'jDR^U*%,MR5LTlgmW9>VHO_]fkN8","diNq+upC9O6u/7`/B6tA4rk]d/lRcV%Q9of%>e9vN<",
    "eJH(_6s,`80A@PC(RJM@_d;h@&J0WFrc*n&r^&?vVh","F6k;`>eE'g6KURJr*;2X5V.nZ,l5X(=4%kutYYH"],
  ["6]d0OQ,4j,fi+]/>&/:[9_GH_4HM2-<@$uVF]2kD`3","N$?=1;VD)^QlMen4,c8<NfprS8HKWu8.w:SZKa2_`G",
    "7%a3Wwv$n8J$-0[Y).gEQ1X.n1dY?hQo*7e>Sd@$jF","=_q[g].=j*4nV_sEr_?*U+$stlJ%$wkEW=%_n.[i&T",
    "_4L?SiYIcNsDvo%C+%%qAO/)vTZ:@8v,[]dbq^7U3X","M(]XB3URV>/l5EW-1r<_f>$K]+W8.5geM;:tT_#`4L",
    "G2U>Jqs0gi6&M]KVtp$#aHVo#QvJ97og2>AE?[E?nq",",(oRT).s?i2#N0;Gl]wP4_V[/X87kxS:bAfJ7E$7hh",
    "g`Z+@iHMBYpUoTO+7GCjOeW',~nJKB6c7<Ym^>:Tw(","LoTw/#[LSi509SEh,F)[7H-Jpwv0Ph0V)A%qtJlqN%",
    "7^frxE+cf>U0Nhq3NA&n-pqpYBXl8B:]`2KNgE`kp(","t?n?AKf`$8bk9<bw&tUT>at[[e_/1qhhL%ZD%ehHLr",
    "FXU.sYx-Cig`x8d81Zjh,Np^=v,tb-Na9XD;DLT^UD",",ha1/*TuE506pmI=+a(r7(+FutQq7P.+nR8<Xl%c<S"],
  ["'5ZG@Jn9U*T];oTN]Z9ECW)>8*YDE>39w0PXtQIbEp","urA':nfM-m$F/8]JJcOKSQW:W^r<9]kl.4H43`?2vD",
    "mV3Xu<+@>C.XX(nbe5Yd^_UqNn'pec-*N@K)f^OfJ@","s8nDJACA+#C/eQs,TG#Pk4k,DZtgt[N''LSiUmKf3B","3L>qtK"],
  ["%Qq@tGog^Cw4R5IHG,=4U7sspW+sMmSIPoG<@?,Ji?","HDaECn,doc8-;8p_&23cG&,5vXLg@P5wb_*mMP7SA_",
    "f*.YPZ?hb9?NC<Mhe[wW]]%P,rS@Rahj:gPqDIpwws","4/OW%ht#SC(>6_o[m':F39"],
  ["2xQN3wk,qUt$8=3FvW/p5D)/<m7'a0Rm?"],
  ["Qpd-$TaQ5h.V]bmWWc5(T&F(e$5h[1@Vn8iKc#`8PL","_m125#+4i2*b"],
  ["2xQN3wk,qUt$8=3FvW/p5D)/<m7'a0R</"],
  ["Sog0Mc-b'7&[%lR?=C0*n;'ZU.g0+E:*qP%#D+@8vS","_$9N9ujfvVHosP[SeFL/u6=7ssdVRBYZ-5?n%ap/]h",
    "ot+7:IS&^=3$N'+(jH:Wj6M17sh9C0O6QF-V;p4M[+"],
  ["*4Rdg^:n)j>h?[vhAJ:1Aw34f#W(q&RpTdPl-Ubhhk",">gZKOk%Ps0JuBqJub5Y"],
  ["$wUkOiSnmq;3;i*(C&dd]_&xo;S(_;X>pEeQpPT(j5","Z'*S=ExbRDt03D0eNTd"],
  ["*@O?w&g0Ph]K2+&HVvDD3.uIM1EVW.*.iWr-:wrUvc","L:p6Xx(:isv1mL"],
  ["<57&%#V5v.`=X`al6SBw`n$`Vll8RNk+jO>`x?eXE/","d@&3C['Ec/A44_%A1WeKh?`400s5m_Wi"],
  ["(bdXxsnw_+lQ9S*$$nZ3kuDo=tpp*>;5OFQZi*//pU","2Kjpd'>q:1i24Ufk]`F4AGO#9"],
  ["*@O?w&g0Ph]K2+&HVvDD3.uIM1EVW.*.iWr-:wrUvc","L:p6Xx(:inj)1<"],
  ["JQofBu</(wcIo9]c43),hFW*[p<XF$u^i?k)/h*k0L","5l*Ua,Arw<7[T"],
  ["&f8#.Z+X$u1c;=E.ih_s&r@DL=b#_s4Cg(Yi;R%qaC","E_8;aUtkQnJD'EHLFt@Z[:YWoF:_Y6'g<Z;6RgQ-3k",
    "-/dMIsp6u,k3@1mfjCMp+<#B.[Q%:ApEDx1%0T=F2w","<63T?`<d'otigsp?o)gHbXv8,]EFY-"],
  ["%:RgINWQx1qZLpGX'wv3-wG1H^UV.C>$@xaJ']2h87","*bVF#qEU**Mps1)cLMFHq#=+Hj:-v@b'gdK:`1[[=;",
    "alGVC#'6'0gdOT&:O^`7b)0W.U]A+%lWu:6qg^#tKb","t7"],
  ["&]^;-A`>A6N6oAl.dniGHps5f5+A+5,[,bbfFvOQFl","1.c#6h]Wk,wxT__$Wdbm2JNbYatI34d<VwdB"],
  [")bv5)d0YxE5>u?h<lpZF>NDoc+FYl);BO[d,;jSrCB","pHUpuvJ"],
  [")bv5)d0YxE5>u?h<lpZF>NDoc+FYl);BO[d,;jSrCB","pHUpusI"],
  [")bv5)d0YxE5>u?h<lpZF>NDoc+FYl);BO[d,;jSrCB","pHUpuE:"],
  ["o[gQsF;x?Rl>:].]uYBvq6*l7,Drd3=.`1FCT>A@S[","mJC)eVh&BRg`)6F%A43GX_CvNxKaOTxXr#[4cHL@"],
  ["%&6f^'Vas>C>i]GJ)Fv;:O>MpT__:(2J^LAn<U:h&9","ouDOuLTt[U=&,VXQcB5KM"],
  ["%/,Y8v[Mw(GhMIReVjHDI7(DJuo2(mdV_(j3>qo=x`","wjspnrOYL,v9/v(lWCl%[Tckx(O+@(]P4:neO7oAsj","dw(nW:8w7ifeluEMA2"],
  [",h_:i^65dtix%*pp]%YLl7b(s:a%^v5f_JCkL^ZbST","LMa[n1PnP=iEPZ;rdOuH=wQ51^ap"],
  ["'du<?1wM%B?RuSX^BZaj/05rd/7VKZMqV)/,evB7::","`c2c8vRmpsc"],
  ["'du<?1wM%B?RuSX^BZaj/05rd/7VKZMqV)/,evB7::","`c2c8vRmppb"],
  ["&HIe-v2BI)#ZZe44A>'K6U3;-5-?5bdpmV^pBG<Fp8","Ygdjr_Rw1K$@)rk3>E>]M2_oT=8,b7%.'f#e`WqhP.",
    "Tnr@T25^m8T,C9CCjbB"]].map (fun r => recordOf (number r))

theorem no_shape4 {A : M} {u} (t : Root A 12 u) (h : Generate.full t = graph12 4) : False :=
  verify_sound t h (box4 t h) (gs:=Ext.actions 8 (number ["At;b9=e#FA<9K2^i$PKK`fJ2:W;T[e<oCo5WImw3","xXKXflD9o(Uh(1r;+p:r"]))
    (rs:=cases4) (by decide +kernel)

end Balance

namespace Trace
open Finset Lanes Generate Balance

abbrev Window := ℕ × ℕ
def active (g : Rows) (m : ℕ) (l : List Window) :=
  l.filter fun z => z.2 ≤ 12 && gap g m z.1 z.2 == 0

def consistent (l : List Window) (i j : ℕ) :=
  i == j || l.any (fun z => z.1.testBit i && z.1.testBit j)

def polarity (b : Bool) (i : ℕ) :=
  let v := plane 8 12 i
  if b then v else units 8 12 ^^^ v

def limit (g : Rows) (m : ℕ) (l : List Window) (i j : ℕ) (b : Bool) : Cap :=
  let c := cap g m i j
  let bound := if b then c else 15 - wtAt m i - wtAt m j + c
  ⟨polarity b i &&& polarity b j,bound.toNat,consistent l i j⟩

theorem polarity_eq {y i : ℕ} (hy : y < 2^12) (hi : i < 12) (b) :
    (polarity b i).testBit (8*y) = (y.testBit i == b) := by
  have hr := Lanes.read (k := 8) (f := fun m => bit m i)
    (fun m _ => by have := bit_le m i; omega) hy (by decide : 0 < 8)
  rw [Nat.add_zero] at hr
  cases b <;> simp only [polarity,Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,
    test_units 7 12 y hy,plane_eq _ _ _ hi,hr] <;> unfold bit <;> cases y.testBit i <;> rfl

variable {A : M} {u : V} (t : Root A 12 u) {m : ℕ} (h : Weighted t m)
include h

theorem consistent_eq {i j} (hi : i < 12) (hj : j < 12) {l}
    (c : consistent (active (full t) m l) i j = true) :
    overlap t i j = cap (full t) m i j := by
  simp only [consistent,active,Bool.or_eq_true,List.any_eq_true,List.mem_filter,
    Bool.and_eq_true,beq_iff_eq] at c
  rcases c with rfl | ⟨z,⟨_,_,hz⟩,a,b⟩
  · rw [cap,ite_eq_left rfl,wtAt,← h _ hi]
    apply sum_congr rfl
    intro w _
    unfold bit
    cases (t.red.row A w).testBit i <;> decide
  exact ((moment t h _ _).2 hz).1 i (mem_filter.mpr ⟨mem_range.mpr hi,a⟩)
    j (mem_filter.mpr ⟨mem_range.mpr hj,b⟩)

theorem limit_holds {i j} (hi : i < 12) (hj : j < 12) (b l) :
    Holds (t.red.row A) (blueSet A u) (limit (full t) m (active (full t) m l) i j b) := by
  let B := blueSet A u
  let f (z) (w) : ℤ := bit (t.red.row A w) z
  let s := polarity b i &&& polarity b j
  have eq (w) : (if Has s (t.red.row A w) then (1 : ℤ) else 0) =
      if b then f i w * f j w else 1 - f i w - f j w + f i w * f j w := by
    have hm : t.red.row A w < 2^12 := mask_lt _ _
    simp only [Has,s,Nat.testBit_and,polarity_eq hm hi,polarity_eq hm hj,f,bit]
    cases b <;> cases (t.red.row A w).testBit i <;> cases (t.red.row A w).testBit j <;> decide
  have count : ((B.filter fun w => Has s (t.red.row A w)).card : ℤ) =
      if b then overlap t i j else 15 - wtAt m i - wtAt m j + overlap t i j := by
    rw [← sum_boole]
    simp_rw [eq]
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte,sum_add_distrib,sum_sub_distrib,
        sum_const,nsmul_eq_mul,show B.card = 15 from t.blueCard,wtAt,← h i hi,← h j hj]
      rfl
    rfl
  have le := overlap_le t h hi hj
  change (B.filter fun w => Has s (t.red.row A w)).card ≤ _ ∧ _
  simp only [limit]
  constructor
  · cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at count ⊢ <;> omega
  intro hc
  rw [← consistent_eq t h hi hj hc]
  exact (congrArg Int.toNat count.symm).trans_le (by rw [Int.toNat_natCast]; exact le_rfl)

def caps (g : Rows) (m : ℕ) (l : List Window) :=
  (List.range 12).flatMap fun i => (List.range (i+1)).flatMap fun j =>
    [limit g m l i j true,limit g m l i j false]

theorem caps_hold {l} : ∀ c ∈ caps (full t) m (active (full t) m l),
    Holds (t.red.row A) (blueSet A u) c := by
  intro c hc
  simp only [caps,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hc
  obtain ⟨i,hi,j,hj,rfl | rfl⟩ := hc <;> exact limit_holds t h hi (by omega) _ _

end Trace

namespace Trace
open Finset Lanes Generate Balance PairKernel

def stripe (s k : ℕ) :=
  let v := countWord 8 12 s
  ge 7 12 v (k * units 8 12) &&& ge 7 12 ((k+1) * units 8 12) v

def space : List Window → ℕ
  | [] => ge 7 12 (7 * units 8 12) (countWord 8 12 4095)
  | z::l => stripe z.1 z.2 &&& space l

theorem available {A : M} {u} (t : Root A 12 u) {m} (h : Weighted t m)
    (l : List Window) (w) (hw : w ∈ blueSet A u) :
    Has (space (active (full t) m l)) (t.red.row A w) := by
  let y := t.red.row A w
  have hm : y < 2^12 := mask_lt _ _
  have bound (s i) (_ : i < 2^12) : countBits 12 (s &&& i) < 2^7 :=
    (count_le _ _).trans_lt (by decide)
  induction l with
  | nil =>
    change Has (space []) y
    rw [Has,space,scalar,show 4095 = (1 <<< 12)-1 by decide,countWord_eq,
      test_ge hm (fun _ _ => by decide) (bound _),count_ones,decide_eq_true_eq]
    have hs : (countBits 12 y : ℤ) ≤ 7 := (t.red.size t.avoid w).trans_le (t.outside hw).1
    omega
  | cons z l ih =>
    rw [active,List.filter_cons]
    split
    next test =>
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
      have pv := ((moment t h _ _).2 test.2).2 w hw
      change Has (space (z::active (full t) m l)) y
      unfold Has at *
      rw [space,Nat.testBit_and,ih,Bool.and_true,stripe,Nat.testBit_and,countWord_eq,
        scalar,scalar,test_ge hm (bound _) (fun _ _ => by omega),
        test_ge hm (fun _ _ => by omega) (bound _),Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
      dsimp only [y] at *
      omega
    exact ih

def two (z : ℕ) := [Gram.pick z,Gram.pick (z &&& (z-1))]

def reject (g x : Rows) :=
  let p := (List.range 15).findIdx fun i => x i == 1964
  let q := (List.range 15).findIdx fun i => x i == 3591
  let a := instance12 g x 0 0 [] []
  single g x || pair g x p q (two (choices a p)) (two (choices a q))

theorem search_sound {n m l cs}
    (ok : ∀ {A : M} {u} (t : Root A 12 u), full t = graph12 n → Weighted t m →
      ∀ c ∈ cs, Holds (t.red.row A) (blueSet A u) c)
    (run : walk (reject (graph12 n)) 15 (fun _ => 0) cs (space (active (graph12 n) m l)) = true) :
    Denied n m := by
  intro A u t hg h
  have limits := ok t hg h
  rw [← hg] at run
  obtain ⟨e,x,fail,hx,_⟩ := walk_sound t.blueCard limits (available t h l) run
  unfold reject at fail
  rcases Bool.or_eq_true_iff.mp fail with bad | bad
  · exact single_false t rfl e hx bad
  exact pair_false t rfl e hx bad

end Trace

section
open Generate Catalog

def finalBox {A : M} {u} (t : Root A 12 u) (i : ℕ) :=
  if i = 5 then InBox t 0x646666695566 0x8688888a8888
  else InBox t 0x666666666666 0x888888888888

theorem last_three {A : M} {u} (t : Root A 12 u) {i : ℕ} (hi : i < 8)
    (nz : i ≠ 0) (h : full t = graph12 i) : 5 ≤ i ∧ finalBox t i := by
  have pos : 1 ≤ i := by omega
  interval_cases i
  · exact (Ext.no_triangle t h).elim
  · exact (Balance.no_shape2 t h).elim
  · exact (no_fork t h).elim
  · exact (Balance.no_shape4 t h).elim
  · exact ⟨le_rfl,box5 t h⟩
  · exact ⟨by decide,box6 t h⟩
  · exact ⟨by decide,box7 t h⟩

theorem remaining_three {A : M} (h : Avoid A) {u} (du : deg A u = 12) :
    ∃ i < 8, 5 ≤ i ∧ ∃ t : Root A 12 u, full t = graph12 i ∧ finalBox t i := by
  obtain ⟨i,hi,t,e⟩ := residual12 h du
  obtain ⟨lo,b⟩ := last_three t hi (fun z => no_leaf_pair t (z ▸ e)) e
  exact ⟨i,hi,lo,t,e,b⟩
