module
public import LeapsInBounds.Proofs.B410.Lifts

@[expose] public section

namespace LeapsInBounds.Proofs.B410.Balance

def liftRows58 : List (Lifted 5) := [
  ⟨[
    (26, [";Mq%_M**+dWMktZm7EF8;JqB>rMGGuZiI00;r1_sD8O_P-V(","'h-d#YwZVMK)fWeQ>5&/MUS<abp7Z7Nj3dGYv45x)V`+Gu>b",
      "A?QU@^<f;6uL[kVuq9<p=Y06.O:(XN%#GLc[gjk[NW,58"]),
    (27, ["T6f,v'M./HlF>`%jw`aN*`.G;EU0@D2x5l:u(V=v9KoW>s9U","ss`%tp]YW;POw?;NsdoL>6P@q8f,=cq;Au#F[Y*e/"]),
    (63, ["*n28;7O4Q%`/-qZCs/ei52ZAIAb8X^,)a8ao]p[+dCVfS*N%","O*Iw?`txZ/ne/MTjo`nWXo//811Aw#7lCQK/'^-,Mo`+hMCe",
      "fIR5;7YI:Muow:a2t^57J/TLLoiNiTR[Q"]),
    (97, ["-<q-SDBkipIej<X</A3;iaC>j>kJJXKP#N`wRMQDmx92XFsU","MLY2hOW@/lHn#Fx)4HWv#t^YC*V.9*H//hK/d7;u*2wXARPs",
      "6gV%@Uvnxc5oeJh]sWrrH6,$p#0NuDYEaKre2.63B@?"]),
    (106, ["]sn13R+(@OcPdPi;<3lPZh/Vks](.1']dnYfb(Sp^kG*2[EY","fl'pX4A>N-vD#*(5^:Ce)`mK%2d*n`hJj&1x0$AhdXtwJdR3",
      "D(M*L'<V[RQM.Gd382*(@iAIUCIGPETPtSZP"]),
    (113, ["[`c>(`b]<c8]WASEdfYOn]:K9Tc;T:0oGP$9:]^&h7eC=lQ.","Oj`oe+E*47pTqX=Z25pEH`r7BPci3r`pDv?#/'dE[D-rbx4[",
      ">:NO(pN=v$celI*R5xghR)'XZb'8v5k'katYxk=7,e_(HaMl","1mVu/Dv*CZWehI"]),
    (117, ["&QwD59x)Y4r_<lN>@,#bqWDGbEG8;^F4k@x=?sLLfoY4=.mJ","i@$4]5^LOAS+b-1"]),
    (133, ["8o[9dd5<enZg<q^S:#/ug2PchghJQo=Z@Mn1L2dL%]M839<b","a2vGDlP''sOi[gU[6L7oP/ED]WEn<ia+UL;`K/DGUP9`b+m.",
      "k#Y7BfG2/?0i=SDpNPE]vSRJPFEF0"]),
    (139, ["$:2e=Sf8%_<g`t5a2(]el3]UZ*eJs-r?&F&^;w:;.$?mfBw(","w]-W1]C,:uoOIgDq?svAD&Q'oGcX#WL68]8^bjQ"]),
    (12, ["*CSdi95te#hS4nWlbaL7&tP/<WR$_SvF*ppBv,;[i4t7'R(n","akorWWI%r@@eJejSHB%E7*Y^>gGI(AOouk6oV"]),
    (103, ["+UHa6pk[Yq>tC)JG^-8mPQhc'luuE<d=B;dVr?nx6M[31<vn",":FJT5JbX]WZu_r1$2JjA9nEt.;hKM:O4.PUcB[3'K`v82JOE","vq3.p/qFc`0diS"]),
    (134, ["WjZlex&7[A4Y^f$s7/5Og:Tbwu%x0Ld,3NAQ2+,TBkYGESKf","xq&3rSBnBuEP5Dq+hQ-NoDL8&6/M(+IG?-N.G9djrasqGHCT","1M.["])],
    by decide +kernel⟩,
  ⟨[
    (21, ["&$L@1b,pn6gT-_S:AxPbbom#oS`#Gx$8Xic[`MRl)dmL4xb5","-'rlhV;LO^vn(Y_1ZNbT=B"]),
    (67, [",FLmRU-LWsF,bMI?6X;WrjT.tcQ<9pqsa-rZW_fN$c?')7B?","[QKPLF1ta7=o$2Z)`J"]),
    (83, ["$1.8<kad0Oo:*/'/ZeQindP/NvIdEKBk)@n<*.P#XtJmi_+<","x/>k3Qo%^)9d0A-1c&jN]f@.&'uZ?6UL8Ak>+QwUaPD/R%#g",
      "DYL_X:Gc:l1LCkORGmW_g$K.^5+ce'J#P2JoVl8r&h96w7jV","Q<=SqqY"]),
    (86, ["=0Bmw+UV73ZW9b;=rl_lBLChZtUK5LN#k%'P>SCU4#XA5Fm-","Zr$MdW<T[NfBag(m53B,cqH%+fJIj3I>LiTA[_ni%>X2TOZ`",
      "ed[eF7tK>6mNb6qW57]u[Uw'(Giv#5/HZNRL>T1dF>IUB&:u","d292ld"]),
    (132, ["$BK`6Z9r9K/n=-o#Ds8H>UR+Ct6OXrOr]`0Qqu'@2832>Vv9","E^g+6i^7w`XTMe*aH:hr?e[Vp7_X_tFw4t%q9Xue[x,$_3La",
      "1=r'R7hh72Lc>m3,>@PsAIU/j&"]),
    (41, ["T>cSrE%+VeH1IO`f,nRYm(9=ihkH,LZ8bsv,[^#LP^@a?_lL","c%cW4:E9H#V8MiCc:Zf1UMRapssp@t5s"]),
    (76, ["2#To&tCjFKV8Hg=41ddn@_7njofNGG[IBCHtJ4Ajjv7$$@1Q","=HK6K%&w+-i0AR^Y0FlUFjSn.EDg5<F"]),
    (95, [".0Xt>W.tj?bK/$@`c[F[&g[:tuO;QU)FeUOP6bZmi[pG)>Nq","R(I2/tWn:2wUP#8wTLC9wrF>SCP=jVcxCkp>e0]J"]),
    (112, ["Zj-M^[wt<u2Dk#X07sT=*bNa$n`nJ26&1_;Iwg(HZHU<2dqA","Re&<unC4bpMVttak`dDj$@Tsks3ogsHdap%f1Pe<S(esa$8G",
      "j;#'OTS41g)*bG@AvG'u2_Aj^,;E1"]),
    (39, ["'6EW_-m%FkG(o8:eD=Fc5n<"]),
    (47, ["?SO@X4+g$a*WAg]oiU*B:(2Vj=#)/;)B^kqt5EYxM<Na*Z>]","D/P<4a.>V(f++dw6cpe*>]L&h/]Qr"]),
    (69, ["44c+C89%mggqt@Z-Hlwj"]),
    (91, ["xw:j'ZL`Dc@jx+BAKR%mpaE].i9)[N'S<&W5o:K,'G6McXOm","(xTFQZ8*`wvjUINb+U.-#)LO31b%+K"]),
    (93, ["'Z_=VKJjIJ_24j9w3]MQEoY':_@xlxP@[*%7Tu'2;Ql.e;*A","2e]pUV=&&db)[9b2GJ&7hTl*r>AEgG6s5<f5<"]),
    (66, ["$`Ih=s5eJgC<]1=fF^V4ive+Bb6.;2sISJLmp;'010<sEi"]),
    (90, ["$x,c;m4cjuDM8fK/q2,&2`A[Q(?8X,`AIO6,bcJBdET*=[90","X-O5[km"])],
    by decide +kernel⟩,
  ⟨[
    (96, ["7ZRh9W:gb/5HlD1Qc6[&[nVGk,@IRPZ$1beXsU@O?Ynna09*","^Iah9)QB0H#JtF9G=b7@'?qNepb+1M:/?"]),
    (110, ["lC<c_@U:bQ)I-'9lxaC@3Ap+7lSrk0`wD+'%9fAp-bl#_v=^","rI^6USDmHL?HokaY"]),
    (126, ["&.(.2IGY6J^mHX^^YSGsw2&nJYaL:sWA#KZs.]D[fWA](mZk","DN61hL>AU+;9%>`s]/S%AN'36bj"]),
    (127, ["9/p36:&G7)ub#D#nTINk>U=:=P17>*ZYlA[x.`W>-$"]),
    (135, ["'._<D@o-x-StF=L9cUmS8X=El.WpvjHn0[cG2EB=,"]),
    (128, ["%Qs9jm6w?$gg^m@"])],
    by decide +kernel⟩]
