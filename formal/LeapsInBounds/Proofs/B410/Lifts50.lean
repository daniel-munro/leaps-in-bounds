import LeapsInBounds.Proofs.B410.Lifts

namespace LeapsInBounds.Proofs.B410.Balance

def liftRows50 : List (Lifted 5) := [
  ⟨[
    (87, ["'=.(+>l2ru)c(kL:ZmRQ;nM6Ng9ajFI=-^9?q'^2&4u$JJfx","6<Rr8&$'a>x[d)(xoV<ti'*DPD(HGbYo.+fdPCBw8-[)&_EJ",
      "1n)5)Aq]Zd4TXajeH$qT-oQ?%NVF$Cr^d0kh<TI+mF5uEuw:","_t2V-LQrBZ^PR.Gr?I(Uo-`hpbqt`NnJ6]_1;?0tU$w2ZDWS",
      "^m4#Ms4B9H3N]n.c+og9W8r^-BZ78<f/RUUnxmPg>g*lP9P%","Hw4GI;wfZ3?x[^fbRNUW2>0OC/dj^,mF-Mcr(d0v[8x&]nxJ",
      "F4D(oX[iAS<px@(+HvEE1cL3w;@MM$KBX-r:%a<MNua%tC+i","o[7V]E#fYNg@TC-;HZKgr@t[QMlIdd/]QJUv6U<3OKGM:*A?",
      "%pN%=s/v:H>]uv'Y<`qFW.nDO3B52BBdd=KLuj,?L@s1(Upl","`9>So;I`w_UN5GZ-cn$;r'i(2h+Lo*Q9n#_<6xxP[7[PAQl*",
      "qi9Lob(09.NH,249p.#tWk]oPQ7kNN:AdlCukWSYcB]g@#vP","n*d5?@>m)J894#F2q`?jWLett)?tX)TgWpl&:5Z)tD]s8C6k",
      "pUJoh=wpRQ$&fSop6aYqPOT0d9kXDI1J=/PL@,<t&OBfG=l[","^F,RZIn;jsco.J+2'r6@5;UM%ZW)jI3mj]Dqhhv<?2N202[<",
      "dW.?DBY%^Xv,B#6OQujFfVXm=EBC]fj-`KPYx7Y(t&5@.J:6","B7P%0CwtY69<]&.dE*X-&TM4=DVd8'BZ;0PVBic''$UA'*r-",
      "54Kemw:gXv8aG6iMPh0b5LwbI5mZ@[>M0c1a8CgQR>]BS*,0","9'Dr%7//XChQ&ubeZ^2GhPeo_Yjk`0t:GqI>YB+R3oJdma[U",
      "vwaq$Fo*L5]ho`lA<dHjC.k:?b1R8j?@xD55tmB=:4F,vOq_","ic5%Os92VsfI&(fRr%n3i8c/E:H58'?WG6J;YIwRE)XaVTI-",
      "swF_J8p$H(F)GJ`c;t8hliM:cw9KY&V]:4'+]SR/H_?.;3SC",";MQt]Bih73DxNF#M#@w>(eK.;.q^VQ`XsSodSbWf8'n.0_];",
      "?X90K[k=2o;?#kbe4tvciXS+*'6%?0Q;_pOr^I<`r>9o($$8","fr0tAHmf-m`2'7,'UJ5,"]),
    (105, ["6p#un8B,BuY,8hG3AT]m8>0@]<I4Ebt%-4g#H@3)o,Sv-[69","c#PXZ7Dm(QU;k0ngje8lTwC/B.gF+DOKQB?+0dv-A1bhWt2a",
      "gd#=ND9(E=iJLPCKsjS'3-,^1Sx)<N:p0'.H`%PF';sxDhj$","q8*08uY&F.+):T79'g=@_9>9EDfo^Mwt5j:MP>nxdh>4SB'%",
      ")r8SDj/E9Uo'E$djY/&0CiQ8>[I5^gPL^[w[8@j%n/JakJwL","fbH/mdp#j*b.Fq8fKl-NGK:(?]s1:kf?5Xxl(;OSN?61c8=A",
      "^VbP>KlqPtDCTujotes*?Mp;:6#Rv';%F?Yd6M$26H>,;iU5","fZh:qclBqV_-hmm'gl-8sCUTO]X?<sW7k[<xwXh[n;D2d$MZ",
      "DM3rd`'8[B[g?c:a>WJ@DHc<>OIEZ<7(2`GagSM["])],
    by decide +kernel⟩,
  ⟨[
    (108, ["BVqwND2f43jM$C53pK.LQ)M]'xv*TE;EPl;%30nU0ViXt`Vr","'vEJdY=4k>DrW0'3;#oQ'D#0oIV4@rhv@@nu_%`ESSPV%VI]",
      ":Vcf(nV?ch,C50w1+Ya](FBp]K@K^jn-(j8jLZ4Mp@c`?VR0","oTlGiY8C@g&$mC*>vJ),JLx5=U*%Yfi.qS^G0R^EYioDk@KB",
      "+Z%Sq0rrP+6?)rM7mwBvbq#,G_);._VR@)^ir6vshTZxhtX?","*V8E?TOH^'iC2vgs9&3$w&6B^QvmENf3ELn^KHtL:^+T/,8o",
      "v]<X7'V&d1l+[^SZ8dX'fp)9J9.n8v+629atqMl3(L?m`BKL","EM4YT<l^>Xg/)VJ*$>fqjxLpmfcBq-*4bB0u<IuuU]pjRt1)",
      "7T$V?hJoCZ@aJC@2OA1IeOUm>L>)O:jd1:goZ@/4;46x=.@w","DWsf,Pq,ZkE-&2BJIAB0AVF7lpA_,7O%fD$FL%,'x(7QG%GL",
      "x+XtWXtbIj(;.Z7:?(jWvr7a`]w*Jkmc,gs%0w?Z$5KIm&K`","UNoeXPt_N2*Cg;kx&Os9qqMWtg"]),
    (55, ["&(BHtx>8#LO31_XDD.kkA.IA8csi'HwmTo8_8d919ovfLg9&","Or'bKL<?isekHWH/cJ;R)V:iltJ%HoFoKBevv<Dq:ACH6)eb",
      "MoRqGVPZ5Mj#ZT:j?j4kwd-DutFeqP];'^<>k)?AMB/#qh(S","dh%M>;<n>LMD%xkI#Jn::>r-IJnBA=eJUw6,:.V]JA1BxZ5N",
      "8F'B:F_k7<wcLIVrm06A6^hQKf32QtEUUWs6Ct=U:bOtHMCI","iY+JoMl*fL3J(ED.FKc6h?S:2]$14`uvrmXjh<oQVibdfqOR",
      "=0+K<dBG).F9#O@da2*b5AUaFVL;-vF/;r]sYO;`X/s):S6%","&t=GiOwuMl+P./DC&Pq63B(Q=edhZCQ_JmUnU18[s*3@X;]s",
      "nNZa4:fZo/KuEb[%Y9[MaDLk(-RhnnJ*B,Teu56S*BkBK(1k","k:Bhg&8UY27XjCv`+^q)tr[Yj)Jv,FZQpwj-dmk)GTE@UZd7",
      "0Jj5:w1DDI9BMDkeY*=Ov%480sFvN]h<HZTQ@vFPZi+8LB-)","fVL3UQJetx2%q#Nh,vhw-)aZ&h@UhA"]),
    (104, ["(fC]eH3k*%uZ1X.h`qC]IR>Hq//e/%[S$Zf&d=J)tbN4V_wS","&CCCingolaY+9>W]*Cr[^Rps=o.g4P`h%E0l.TQo$TM9/nT^",
      "+dX?7Q&3QGX7KXk@vOV/`Q/Z7%`w7LglPNlgf;P+)jxCv#pJ","K0*=]9<*ZB4K]-&Pa[obGkS]D1fPKYG@_ZZGi@AJTh4RN=Fq",
      "MOP7ex7>Bj]5-Zm%9^H<FZAaLC)it@ACvdt$N9c+.I=HfotR","4H.LX]_YS6xJ(snF_/IQ7MmaZbW^bb/J"])],
    by decide +kernel⟩]
