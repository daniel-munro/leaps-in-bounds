"""Emit integer witnesses for 8,176,554 distinct types of nine affine lines.

The first 3,111,341 arrangements come from the catalog's complete nine-line
general-position generator. Its search and coordinates are reproduced below.
The source is Daniel Munro's Leaps in Bounds, including the completion from
PR 171, upstream commit c200214d6a3450ea15ed583570a0fff9b4195e37.

The second part generates arrangements with parallel lines. Start with one
exact integer realization of each of the 4,381 uniform projective types on
nine elements in Fukuda, Miyata and Moriyama (arXiv:1204.0645). The point
coordinates were reconstructed by linear programming from the published
determinant signs. In the dual projective plane, mark an edge or a nonoriginal
vertex of the 36 lines through pairs of these points. Each choice gives an
affine chart in which at least one pair of the nine lines is parallel.
The routines for this part follow the general-position generator below.

OpenAI Codex with GPT-6.2 Astra researchers constructed the additional
witnesses and independently counted their types under the parent symmetries.
"""

# Method of the original general-position generator
# Print arrangements of N lines in general position, one per row as 3N
# integers a b c, one triple per line a x + b y = c.
#
# How: start from arrangements of 7 lines of all 922 types in general position
# (the witness of affine-line-arrangements-general-position-7-lower-922,
# embedded below), and add a line to each in every way that gives a different
# arrangement: the lines y = m x + k that miss every vertex and are parallel to
# none of the lines correspond to the points (m, k) off the dual lines
# k = y0 - m x0 of the vertices (x0, y0) and m = slope of each line, and lines in
# the same cell of that dual arrangement give arrangements of the same type. So
# taking one point in each cell gives every type that extends this realization.
# This finds 38551 of the 38609 types of 8 lines. The rest come from marking a
# different line as the line at infinity (see to_infinity): an arrangement of 8
# lines in general position is one of 9 lines in the projective plane, no three
# through a point, with one of them marked. Each arrangement of 8 lines found is
# replaced by one with small coefficients of the same type, by rounding.
#
# For 9 lines, each arrangement of 8 lines found this way gets a line added in
# each cell of its dual arrangement in the same way, computed with floating
# point, and the new line's coefficients rounded to integers (a power of 2 for
# b, as small as keeps it in the same cell). Exact integer arithmetic then checks
# that the arrangement is in general position before it is printed. Each one
# printed then has each of its other lines marked as the line at infinity, which
# finds far more types than extension alone (projective maps keep general
# position, and are computed exactly).
#
# Types are told apart by a canonical form: for 8 lines, general_arrangement_type
# from scripts/certificates/families/line_arrangement.py, copied below; for 9,
# the same form computed with floating point (see batch_forms), which is only
# used to skip repeats: the checker decides which arrangements are of different
# types.
#
# Deterministic: there are no random numbers, and nothing depends on the
# machine or the order of iteration over a set. Exact rational arithmetic decides
# everything except which candidate lines are tried for 9 lines.


import base64
import json
from itertools import combinations
from math import gcd
import lzma
import math
import sys
from fractions import Fraction

import numpy as np

N = 9

BASE7 = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;O-'
    'YP09^nZ2m)kE2dpcg;Rl$GzUHub$*LCfy@UYF#0IX=D;zzNI|m<O=_^n1kL2kev=;o>XM>B01Fg2'
    'W;6MZ|0oM)Bal#GRmRr*4Ek=vsBz1F)Qnj2i^&IO0eE0<>ZiJX%njTd~K%f5{{Jb{mcV{Pa$THKI'
    'Ffke1yE;4T_0gPq;z`Dw1;CoFh6PZPQ$H1iUo2gF>B)Mu%lLCeKe8g)hyeS3p=B&gA|pXuC@kUQI'
    'uZ}m^Jw`s<fv;?6Owk_^K$*Gr(0allG20e_A^L67CxIT0jO=e4TGgYhD)Ukw+~fzIzpMPDXij<1B'
    '<5Rc&dkW$UJP24nD(`hS+W85dH~JGoAW&9qLYZ%Rh0X2znp^(I#);WmM0=HK#%^&`_YsGwWe^LJO'
    'b4P(siuu1BK@Cj<BWX)tqW?apfG8J%a!D#UdBR_0I+hsCOn6)8){&5hApZ&UMx15xG$A5=|g<u23'
    'c9uMbH$?Puvd`@*s$3C%r!Q}A9pOaB|HcTUW-'
    'I?1QMs2_18QdBARtwB}%fU%?9q1Pc)Lc_>;ztWj@~vbsr${7DlHEw)0&ft5e7S@wJ&?$iD(qw3MA'
    'utw!e`*{BzDIE3TxiRsk0Mq-'
    '|Kq2v{+NMTi358Bsn@OA)ec3cf0{MNPG5o)rAQq{Mt}pWT$62R7e)UjRc}=-%2VW7mUjyDn-'
    'dr?(Gc=L>fw3vwMuB*```|#*uliku#c!(Q&FW9>Fbr3($Q%8};c_-E_jQc#FU|R7^h(co<2E4cl9'
    'S9OdcGN40KJ@@NtEf^XWpYh`kfUCB$jp%4puo*ZK>58IQ_3QqBPjOq=SZ8m%5lCzIv=AH!^<6q?7'
    '?&j~u_f&zqR{7fX;!krq2M-L+!f{sZ=c5g%##o;-26Q*Y@ll+0?m-P$eV~e-!@c$@`4F~yrY-OWe'
    '^f__vX}lRTN(pO!*J-'
    'iTPY0PfEfqR0ezZ=NZHrKjVO{iGD;Ll$SE*hTpk4RyWQY40Ayw#g5|k?$wV`WlKP_JYAqIXJ-'
    'i9FVkx=XGBofyjcU{)`B1Hb@Iv-nmmBu-_cQd=N%)(lg};_IOSG}@KO7cc1zaAU8aBEdgt%3$DC6'
    'vmT#6sVUZ_AJ$4)T;I?;27(F>86|4De|fc$Q%<WuNpb$TQMX4vE=tC)`FT|u=FQrgInqvDpH-WG;'
    '1F<g9;tzBF0wO`g`ZvgK0t7d&EQ_Hw_S{nQd3`}^PY4AIU7oeEW7l)+RI1r%dDGqwU<6oprS3QMa'
    'lW;SrM+y*Lq<@2}W`LGRnoW%`PqIl+1B}C_8I4e1et8R=yTy`_4fi7NXD+>5iFuL|xx`nLQzF2=a'
    '0AwJW+s5#yTd!aXah`Q`%aqm^@(=wYFbv#j;cT7miC2%p_>ijea5se1T{rJ16V!TCqK$uR?qtOf%'
    'zTkOTD#JAKzyqdMrV!w;UC4+gLEzz>Wzz7LUT3ilVM%J30>|_S<lWX;wZl@=1#Vu}ld5)jB)ghgb'
    'Rv#%&cO0zrmngU+d_fkKqIN1a`FkBf&ae_dCLJW##ID^^@i^mcI;SQxO3B&6lJkO>^=qpTu{407W'
    'sGE$FdgP*i1y`C1{ZnI)lSP^E##DxJKWtB;Piwc`Ts&a+;G6nhbQ|Ilwq7)GA$&%~L#MW}=38{&~'
    'C{YV=D$p4}cD|yJ@weV2*06ql{PgdIHp0(}xD`7Vo*0^B8{d3Mxh?0Ssyi<3N#2t7#el)u?lcukv'
    ';qKl4{^SEALMe<3OAl20qND^(vpSfq97gjE3CezV}c;hG%k$D?#)b@5^Yi%l;p0394cP~8j;f2`l'
    'V^2KV#r+d0f3YiA-2?4!i(-'
    'A@ESqf|D6%56d8N5duxS_L1~xLLp9|;p&bF>lV?ZnP^NYxL{}6K5LG}$AXjQ+c!(;m$l4m9Oc1(w'
    'qFIB6P$kfJYQl#;oSO-eUJP<XH0>_gz(%)oU<!9MIxw)MayAgb;SKd6FkPg?nT4dP|s^Pp{xT?YW'
    'UF8spqrw$ZV3}wK9#r@G!->f&BRZTW)p&8B26BMJ`hX#Z=0-'
    '{>|Hu+f9+fyuDlzmW1;&jgr4L(|~~l>X2g%(4HhhvHdP6>vBd|-'
    'Ci2;MMS+n=JX;;>7edWo<Ts#k{Jx5dCLx?i*}4<n+c3h9Y36bdlOpljyE2`tcgn`WE}6@&72-'
    '@haTOF(y(mpnBDz#0W+DWr5rsFglOd5MW{`oN?PSmZYp07{xk)3gWC*~NPHe$iA5A*dE}GwGOdao'
    'X~Z%mC0g|h5*o)JbYy0hlE-$Wo8Fj8bkl63cEB;?OYLY@g<Sp9*N9UByo#h{1XwP4p-'
    'JiCuNey!{cfzNr8{SG;FavWD#8S0)D|5x`U9!MOkrCcdHNd2GPdVO(+g0@yvcAzMX_^7g)a@P;8D'
    '(Z>+t8AEWlCNNWfU)zpLI?^<MVt82;<Ku?m^jGRIz!4mbEJi(r}LAq;b5D7l1C%MbAJ<Vg~6`z<o'
    'V#QYyGZ69g=*9i&@PIdiq?Zkwd9=Z0$2|SKaJf}w{zCWC)*d|xcz`Ci>7%&>&K!?8E1`^}AMvox;'
    'M}Q^n)q3+hmHV^=hqGo+Ag57QV%W^Cco0RX&M{{PyJ>Lv1Ol-'
    '1l|W7M&NjS0z@a6rhL{6Esde+nHH~|SH4(KNY|MgC90HE1>6D-'
    'iKF3And7J<1hM9Lcnroy2tnMk&ouHk7B9ptAxw=)8%<%}`s+A14vNP3j9=$K-'
    'V*Bj@?){dbG5cVi#V#YE13l0EUJ&ktU&HJu3}$^Ry?oVzD&D)kXu8xNn`|I>acL)GF%keps+ddS$'
    'U^8xR&PL<(Tai7XmqjGUMJsA6OR&msO|R{AHaZitH|15Ucl3zEywHH!5*dApKf0VQO~*Qh|E<Lhk'
    '96qKF$@H&2~91%fGz>tAPO^(EBTswf+JKk~q6$j$ki*GBVJ%7$;Zj@EScQ<J-'
    'D}zm$LkN+3m@Ug0==`z;Uw;GnYuJQ6}SY6FaanTi5+m2OQ6z>Zfj!{Hg9XnVBMOaF+LfKdkTzvG7'
    '&?0Z`5ei>1%M}@j#&0lHqHGq^lEarJ<a5b&!(rj<l$?`sX?lt00Y1-'
    'YxPJ@t>gZ7%;)ek#qEZW?b-'
    'fSqdA#(S}9ScvM&CgMvp=LkVO7Q8cQ~TT+wtQXaQp8|pOJUfd&x5HM*Dr}%IleVrPH3S1)=-'
    '8F$$hn3nRQBGhjdIchL1bTgDYwPcVG~D#aM_`@*}(k9VDs{4d^0Z_{qDdyfx9gG2rh0tQ-'
    '50h+c+bLpRSGzH?{~*gOQf{^8Ke?#3MZud{x1!nY=@wBm^mhQLE>8Ww`}j@f%Plr_424rD`##-'
    '3_}6k%tZMy9MRRtCcOz)>?vs02-U8k7gBcm$uLkAjyj9-'
    'Umy;oOjZPq_US{B^aD&pgUOgbB*wm0rB4p#!o(@OFO;xJx=6Woemikq>D%;D6!?k!m#;tI7=a$s='
    '0Q`OLU*klg;t$+HnM(-'
    'RsZDZ@y!N29}|C8AQgw&?&IevQ~dhJg=~^vm{<+WA1r`}z%>e>O3=8W@}9D(>ClOvyS&@obN~I!-'
    '_O!?@(0s`DGey$hQc3xg{%=Kf3GvILe*`&Z*H?I2#~!)sNXT!Mg<nS*}Mh())EjuZV*fQx+7xjdC'
    'i`|7QkHE>|km;z23Xy}^N<aQxIlyXfH&6MS35uC1^jxIwJQ{0VCr997|h<SeDVW*tA5(>xDhR)_?'
    '!Y-K^IW_$IGt{Gros+A}zFoo--ISdSP0A}7CT1uG#vjYoeb~QQc)tgxXxO5TsdU}h1_|&9@&UH*9'
    'ecB)G}V;z;OV<ZZJpp20ulY^2#jOQFW54k0+dlL`c9u@)C2zAdN0Ywi6`yg&u4W9mSif~^BSJBYr'
    'R|%qod1@6#^YG&TWy$A9WFQNUp#kjjVO!m26UcN?}HRqdPIEub-'
    't%8yvZgg({&Ly`j4OXocrAxn6}>-KLvtEVZBS@~Qja5eQZNH$?zt_p}reBcYzuKMRkav3-'
    'wv*HSTA%zm&F@AJdB*~VyWPIu%9&0nCo@@rSP&QBy<v3%+Ol9fm>cxoRS?_5=i{dy$k9Zj65GH$x'
    '26)N8Mk`^Wrp(M`G04PgW7zMC6@z*$SHkg~6x|^fn5vPGx|0FKkj$9nBZrN!#BE|Z=>2bKe`t{o4'
    'd3fjT9LaSCWi(JWp!a3$@_|g0HVcur4JY|{tpBj`@h3||N6Y;YzkPmf6USq(O&E=WykaU_pwwu*;'
    ';sV^3o1&6+}*R*pagcok35=UTOmz1h_qn*Ao{evbZtwoMHQ}TO`6>8{7lU1>LtE24-'
    '{ezrMu|h3zq!HDd@<l31osQ#cvhwPU^mOe{&qr#Y~%_e+%i8)-'
    'QS|4q7d5h%!J>rLTjSk4jwCw|9UQS8byf!v%04lzEvBUrSp*JOVr}mI>;2`lnL5;Uw=dKj3U@@@t'
    '9JmEv`y`OOw#GJK0(IAs4RO1o5KyLR6qP7ApdvB5y8Vt0G9#2|+ZfH#eYTrd$mi%VM&G|0#8@ThX'
    'Z`);1;c97s%aaG%;qit{q($rs$G5tL}XY<35RczU2!KFchPvM0oK}Jui2F3RxF=x?RUGzTNF3$`3'
    'KaEJ&Ang*7Ea>h7UZP$CsZRt)qsecZy=%!<#{v6Mu%Yu`iNvfB<P`$PZ@|m~K-Z`8{Bg-ISc+|uP'
    'W%M3-gJQGrWBdIU(<~nKufW338u|;FiH>8T`~tHvfsK4*?67YfLEZo1d)i6-'
    'l(=O%M%%p2Uu!)+F{xdoOXBPQMMQ^5HRu~-'
    'BBCZ(z9K$i}WfWaLxUvp4cNJv8ByWtFpZGud}t0{ZR1-'
    'xs*IZ)1sLq%6oYfQw!On387>dHCQWk!0T%1MYKoyweE05sV!;v1nxsAn#BFimH~z7RUU7Uy(&+Wu'
    'HB360;f-'
    'Z=V{(z`1yu20Z=t_%}v|I=JUJiP_j#8UuZm#82jm)LAPK{K^&N5nX|r~fhdL`FSG|0Hsdm&S;RwE'
    '??Otsp|8f3`JVz?2cB~>uNS#xb`#%xRZxCK;wBcuJ)`NpqU6Q5N;+B?dqp@9{4*G5ouPRs``@);h'
    'VKAsyJDA$+c|VZVHp2cn-cgITz$C)b}xN+?T~5=@i<glbPM&?%1sellbFdk+L}uh&%Dy<cC4ayhI'
    'OOogn{Gw<DfaPhC#w9Ukr)dOqFvaPZ#Ml>>QrPoJWUqk6W<ed*^^+>ELp7$CyOn(C3BEwi+=QtQN'
    'M-W(aGMef$`VlG^P_&kSW>5dj}~-ii7_lq)w?lqSkZcKdQVplmIk@RdbdsbE-hEC}5*2@UBz{Q80'
    '16p%!bMyGg!I)wgP!tqi*&T<eTL-E1mWS=;8;zhCL*$-'
    '3Vgk_|hhxfd~4WUpPC+jngc4lE%?~m4T(!9H+l(14B^#nrfWV@;BfHSN|yQJ>A5UY(;Gi_18tJQt'
    '>)Hy=!ROnoaV@XEox3fxIH>jpH{|GzKikK2c{!zJfavd{1By0H$Mrq)S9W4}eaP%6i3`97_y8z-'
    'YK&?9kx=U82Mzg`OV)a}~B)OSO`0;3CkPb(?#2FK+u+8^0i9l&bI2qrFvZ1^XSOQcMxl`ib#ghTr'
    'e9Apzjb-iL@pRg-vB<O$@s`tW5?+!GiET>W&jf97jdRT}88s?38I@?*Jh0Jz-'
    '>5+Igobv;!z?5Je2&az5E)gQm04|aqIt&xg7sk!8j^GGfpnF>ln_8yk=LmHQ3lD<mqr!`cmaYE)!'
    'H@2TmDDMZL{h<tf+-?rkUKB)vUnVl!4;YyxxNR@lc({+BV2~F=^grug;)y#Az4{)!VVd-'
    'd+}g<8oM+2Mc*ePE6lVLE@jRtJUvoCG$|?VhISUH&y60#q{he`Bl)Hz=M1k<j(7+z{%v-'
    'j;KWxB+p@qY>i0|Rk|{2fjL0?S7vG#&3%4uBUg8m+FqAy^_se)$L{18UvNnVJHpxylwe$>B%zld?'
    'DlFCHkir$KZvb)-oD}9c-'
    '0Jm<RLro;P@Qv;lFb|4d^QTAdc8{S6Jh7@qT>7O30Su&4)R52%mef5L_BWM(q@D7WHZu#L=vv?NL'
    'ANHsB>55^(`4?z@@D1ZlGiNJI5slwSs?GHocNqmIYuHr3IUzYn>98A9er<1&kbI8wbMu@wJu1kg)'
    '(vqRr_|HiAiU`ycp4Ts!_$p0U;iu*s!E-'
    'mI1dSV2h>L~l@oT~ynnMYgc&L+geRUZp1a{FsDjP2iErE)A)dpr_3*XXuWe-WpP6{h*jh21cCKf@'
    ';csZbB#DHv!j<B`GKXZhew9#0PE4yW5+u%k`pq~~vS+}_pf(vsyc8a0X@Xy)i0PH9nkirXIABnu3'
    '7reAk8z4YTW{)y6n{e#00<Q>UJsh!DB;24Q?54>~#?{a6+KW2u(vD}?!-'
    'R>3}fR}b1xg6>GCx5}f^uy={D~V$98_zi<drS44>aw|~nei`T%Cc@3u=}L13}i8CTMu$thCB{E@e'
    'Is&!)$TI2SBbB<@W^l2CAn@#Dzux+@tx3&VTSrKD(6m&A>kA#$O#r=#wjB?_QzRK5t2lfS1kF-'
    '5qcn)M;>%aWC=Gf@AJjzbXA(lJB0t4^<$X8fvp@zX)Uc{J`{y!xEp>?XT9R%D#k`l20VqcNGEARR'
    'A{B8lOg@t?kL!=+#{;3kSoJ82NVrgv!3x2A37hb1r*3-'
    'G5G%(U$EA!fArvR5(xz5Zz4}5;#N&tjT{Xad4y&(kO?b=Is68IVp`bBiXftYKPTj7Xi>U6ts-'
    'X6{4i)V!lTnURMjf{!d1NI+hfS(OdtzILuP1^dx3iK|r7Vr?)ziM3RK+NwlTK714jiNt`vFCXj^k'
    'CMYvQD4M5nCkji&fJR~7jHPYmZa?$~Ji0|)$^{pBYJ?8>b^$F}S07CxedPN{x?J}_HJi>~e`~x<D'
    'm>`SKQ;#Zl&X6bmww*f@_SnvOQH-_dwC9*6qB)koc`<G8(!ls(;{}{kZ;o9=EWdfYvC%p)z?{mfz'
    'XW6V@Q8+n^TNTiOJD}U>u?MxKaV({Lb_PRb?iyS3b=LDp1rW1#o7U5iC@O{{$mgl-'
    '%jRY<cz;cw=Qy&^HKv0smavzwp5*Yc`K#<AqDz657TI<8|h-'
    ')O_~DLLVc<*k_(YFJ?!|^%awggr2=aK)_tFq&(Aw6J8U>D$i{z^Uxxm%<xXDc5iS~F<$aRt!)!Us'
    'Q<^?!i!AawKZ9LpNuzE{{0i1$CWP^eNsPScabQ***tiGCM2Q>CcM^vto!7^8w?IwVV^F+Kl)XeYE'
    'gZ=IMhBVg5gp9;ADB!(MX0V%&?L$$@f%@Rn_jEHfZp;)?F+mZLcE9oR_X1Za|%Epm}+vryu6z^L9'
    'eGw~jpQR0~tb7g18Uxht5vvphTFWGOJkN#DONAL}J5EjEmY|D&yMo);<u58sm3+7aO3ihD0@I<k~'
    'L&(>y-V9zF6NcBH#%?gVb*^LJ0vaHk}0P|dNs?H0N&hD@;BBNt^LK_${8br-'
    '<e5F<EpDH^x_at5v;V)*pbW=?2gEN71*_Pl1H_8gnG$g`Z&7U~~k52E%;l?Z$!v&uQHV}DP(6)aQ'
    'FO00U0BWzF=3f#0=Abj!SG~}rPJ7f0ZVC%J_HQcC`5|}GaCOIlCWo$xVp(T`Fc5Cjl}goGb|f>EB'
    '@9&HE7xG{?uXHdN~;QWDE_Qd0Xe*ubyr!*3O?JU!Nnp320u9&QMfusBT(Z$P=kmw`svEwARIzc!j'
    'g{1;<{T&pL1PvC`dG-<@&acfvL!WgwE%MXJ!7eJM>m09+mq1c&nG>|3|&P5iqO-'
    'Fx(8pK`f5ECAeaV-IxG9a%Vo}eVE7ZyoVk(My|Hd7td+NU1QbQ`RjG6y}KHznpfQ0zJ^hT501_mX'
    'QaTwTxLp6?9u1^lF=ubkTUy+QaSEy$(Bbb?Gf6QMbowz--KnY`BAq4fzctvq?sgf3I^er0nrS~JC'
    'yzgtH_Sfv{bNO5A=eQ${~-h-'
    '02O_qxt2Qey2Cwq;4%dN7=5wS;H{n69#NmV9SQCh#_$@V${!NMc<;1_-'
    'VZ>D6TA@Z?B_t99Re^ftSKk7$0xVS`2Pc?-$kds4y8-'
    'gLia64Lp~<BcSU34aut@I0XURRAPqn{G=ihlo=*YU2QsdvZTTS+A8Mf<KH*4mHg=ORBhqo7m!_S$'
    '*_YVH6M6_l}l(7ODPLDot)m;M}o0&$I_E=g3iWq-&-^-'
    'U8u()P#1vo{H&ODV~Xt|vrmkEHbG;c<^`jhHTtjpt+v<TcB8oKs`6!WjgpKzW~UZqt*-'
    'deQrvM4w<Ci+UF!XS*Yp(mC7(DOrE)}D*J6G~IOY;-'
    'UeYvPlTLSf`GR`|2Pr+LQ~$fYEb3M5p+tg{0(Nb(oGm68y2s{DsRK2zfnoez8nofp?&-'
    'p_rhB&;rNFiSq&?Z?N!!c=7mz4*hD)D{GZZ#OlGS$d)A8QreEXejn^<YD$5EgnBIl4<PKgmg$7X@'
    's+-'
    '0zPh67yos*o}JEehFb)KU>Tq8mgPYk>;=B*y&_(f3_chX*o1Ni+WaYctwAwPbSq(P7bth0^{)wr}'
    'C6@^Cb!#?-'
    'G|NpxBN3)M6zPCc&oIFZoZvVRt4Ed8<k<6%}&2z8#x_zVv84Juq<kR|!{@i5GY+iS!6cXX~nw>w2'
    '=N2dAaFP6`bu7Vn*29O_sNGq4Qv;0BRy@}I=!woXYXMAoxd?X9+1;?}sl#my&Luq<A&cUQgexzGm'
    'M@c+eCxD+GR;C>_{}Q@XGk#YGnXEZs<KF+Ox1GqkbxWie&R^>AOxJ2Ir})4uW4$#seipg)@2>Egc'
    'lf`01bC22!qNgP$UoopK5iBh5PoiL#W(Ql4BNSMf`fs#NnrBI)<s5mc3#+NLAoQ$53qVHXmn(h%Z'
    'eg!IB6ZVXsgdFoeSM^3>hL2>5hu&y5J8xj}LAH7U}ydx^faYecqBtI(Z_=W+Czj;w?@!wn<s6F~%'
    'c1KkL^eGZgUM`bbQ3yP}7g*KYrO!@j*JOcGC;yzy1{%)a^L;}8zm4B{+l&{QfC_81#@;i!k@?4UO'
    '#EKr{T26!J@ajk8rrWAnR<mv)LoS@i|TIe>Te$bdK2Q}6h(&<Bb+fIXx_7M!_^%ORKGucD7J;&`h'
    '=$SgakRYTR7yOR?44!>c()#INs_Zs`PoU>qx<z<@adJq>&cXY1h240V`@i!R;GELuLTQtxhLLTN9'
    '3)NjLehEP5gAPV`27RjhXpciQcbz~NQy1h_21h#*2wqqW&E?l4cDh%`*0@9^ZQ^5O#Y0l6xv&0_@'
    'jhal=~+5B*S|UK%Z<hR6EvNr?M1yD<?p**qmN4@sQ`$S_=#M{xi^v=2f}vh`)4r=*2F7NTndzq@Y'
    'worc+EE)y44`+MiiqixkomUKHt2?jdt@mk-`{e*N2~1Gidjw&`Jdb7!_X+F4_ijo7vSi-'
    '8PpUN<7-'
    'UZ+V|=;KP{Jr69A$=z*{gkDC=1LSXE^U$%k_wHwOX1iAV5e`*d)Elz@so!l6rh$g7=*1k#pHacYV'
    'u@zFVo#LOh)4*D4;RZXh$8~kHD0p0p(ObI$#OzDubGLxK8kl2vvO+-'
    'jx8p(R$ogfua7S}SSAr^!kxdks>MVUMk_LTAB;s@Q|7uWQaijn=oJE+;vfCJU(09zl8T4@!v+Vc<'
    'Cg(k?y8{(`$MO6&-PEw+^}^Omn0kg{N2a$pcz;ZEs+|mtBp#@XAN^*jvU@b9wEu)k#lel!X0sg-'
    'U6Gu>UtPsuvdvUzGe+2VymuOvD*v}C0N&vjc+fhDTE$CdoNboYiQDd$g!kYYcwg4R`OfY(r$SvQx'
    '47=Olzz>fSZ35yG2{kTql@?ABPui(ELRuTP9$ooYJ$&M$%5rH3RF?MsP$|dU+LR27ca1;rsbBqaJ'
    'M-o;8P8EQe4wH_OFIk>aIFCLf1v@;@@kJuRnouHHZ3-'
    'hkgB4nlpcvNR$yi5qMz$rL|U1G+)2^@=z!#iaoP&VDsz;<dQMLMODDSH`%Bp{KU(-'
    'j$oQspys}<k&-4RzP48Lv^r-'
    'R+rVNGWCkb2L%J@Li2IAgVwJ&Jb!`~jg9WX_@b%IOsIhzu&5I|e&W+nEJlW+gw};xlCe}`oqg|?s'
    'Y{Bp_sZLlKe6#6(I-OK{Rk)Pdg>y;63u1M<YfW-'
    '&KR{>qmtWPA!WZmfaX`k44BO#d3YLTP}l9TT|u^^qy!r=m3!xCU7o`zC0dot!n40ZhHJ$K#t{AV*'
    ')IZnpw-'
    '8(EoSN%PRp&*!odq@!p8Kiwa0pShN*>CZ<wWrFzUxSOXSMuEyNeV@Xjikry*A9zvW0vYP6-'
    '*g3Y78=JqLePv@W9Iu6xUwz<<Q_y9%q>KjRK@q;Rw36hNbt+eFL8indzO{h`0Ra*IMp3aAE&JDz='
    'EJ`=#?(q<=E*VB~hL}WNP1WY_-'
    '=XOW51@)PtOrK@bm@eEG1nAEVWhv|>V)Ra4jp*uV#_=sL<@ooUP)9uQ167I0-'
    '`%eX9{gJu>wJX(ov+;rRS%Prr#1cvK>#A=}ws|p?ukduIBA|cp}h&ID%+#dysZiL=)Ikk+RA_OGm'
    'Q-CDle0O0WsKZE51}fNd?@IVWjigoV*eY(dGnuxwt;WLLfsi8YL$$s3iyB${-w^hyH^YxuN+-'
    '#mC|+1lZm127M+X}+F{zBq;(?$<4XQj1ikR3g9w6=CCxKI4o=V-'
    'T_r2KBN%yIdg&iQDBYN%ebR@=UbqtJ&iuvyAdX3*NjV-<d%(W)Y&3f4#z2e_><L(kk;wa0?JU-'
    '7bbvLHp^I-'
    '9hOkIOo+h!e0uOCk)As6^(Q`Vp?w724Q1p#qljZf0YCe<M!Q7bp#RTgxYO7<is#@x+`w>%-'
    'l;StRXX6k~v-aaD}TQi`cr_2)j_&VgrD(=zce54-'
    '*Ct`m$+_D9G+eN$oY6t0;`H_=|Kil7+V`lVbkX--7O}a!dg9P?Fncae`eCIGBPr7gXl<n8~(Q&&x'
    'Eot=^&alGMPvShsmhRvcp+(JPBx_K9+KNxrJP)MsFelQJTQ&cNjEa^2+{XSNe1h#!GUj<GXLh0wB'
    'S6}9jn)3Ky9mAg2!6gzdM%}#t@3*=ZF<)Ni}6qE9PKC}g5+<qjB-'
    ';wp0$TkDCRS(7236d)e*SXNeIzK%kbEQ}6!gn;KhT(@>D19$AuZBur*Mq#JC^z;IyeiOqAZH&QI('
    'YB9Fy%?7g7u}Whm512X*`m7jM$I5IHAk*c`E3aYT(nGCD{xLkj7cJG%expj&3&u{TA6R+P<&DUx7'
    '+9wK#e2|AMFLxLG(xa=mVWgHZ>%efxzxxVys8&eX+y^(cEIk^vg#gT@uYjqm)aprqf;?77!FDZq='
    'VXJna7JhVKH*1T|g@}>KAj?HeTnyJu(=-~DrNg=rpP4~hQM`ox0-'
    '!*ES|6}(1`uEIzIcW5~Gd4?1XJrq;=y+q)d%Z0fC={%U6T*}Y{Vs#8d}1yc(%EN5pRC?zS8G~n$v'
    'mRjsr$TAxFNH~gdZ!w`+7txzqKu7#L9AWmpQh>j6b3i`1Ju`Q6s(W&)YGy1=eju_@gwN^gI=ihTY'
    'kpjhm9gyCH?k(;aSnya}Q#=B_BP_(rglp#AOrAd2Fw(d8CRHeE_;7l<wn%qD;cxp2${=4uQ{!&Te'
    '5(TtGCQL~ht#cL-Vl|M^7e@vBv&UXhxO7C;2sz^1eivxTPr|t=z`RFzV5328ld047EV|?Vh;z<am'
    '4u)SEN_pg)cz5*VP9ok*zB}@`xh<Uem3;yFU|dA|{*ZoAS!QkfHR&f)3vXN1X9?4MWzt7IYRM3L%'
    'f0cSu1$eZt;^tGY^?zZCv_)PvZ{3363ZyfeX}!tWgI)*HOGX-'
    'T!epSsRVKst&ED$eDt7zrf(Xk?L6LdB;tVw4oeFr@3Aub_Eb_*qMV6F+JIR!Pbb%`RF~fS&%`VgE'
    'AMb-'
    'Y;N?_^y#>T*p6J?IfWTmEPW4?Y7)(R8}O&{t(i7OgS9=BFeCf(ydEf1&ogLd(DOK@Yo3;j8Tu-'
    'q<G82b&ZAh9;+2R7HK_YiK%XD)SbU#LoJkXgZFmn5Bl67@-J83QG@w-'
    'ytU8<^r`%L80Ehy`QVE;Ai?a$UHk}H0-P>F828=WIWpqDQle~X_XR|-'
    '<SuBu76n*!#x`8$!U#{Z*N!S7wN30_e7>UAlj|SfSNwKaF1PJ+e8tUO?fUKE!071BaE>q8+&x<ya'
    'EJPlRb4Yrem^rM|rPhOs=k{D%adkMoY3=T@wSqK0rv`*QOhE2=gBg786JcQ>%AhABmcxTsoNk$MX'
    'yS=}GoTuY^jEnT3YWc<-'
    'WTOcVo@I5nXE)wm%Bg)982i)I{opLs&^^NDB|^f$oB~cyGJ}=hroSa89ky$xd5iZJmWozz%a_&_b'
    '%d{_LL6kcV>trDW_5@T>T}`CG5SJK;@t=BP^mcESGrWEepGJEo)j27#v?debVs)<Bdy*<NuostOi'
    '~&!_kq@TfG1wcFPWfjN?%@ew)3oXyBO1kAD|2Ji>(rqdfr{0nCj*t7tgqgB+ylEIl%lJH<|V03ZT'
    '@X5J3~(tc4ia+v@%rfy=P5EXnZT>Hr9yx_PE2O<h;pad2T2wlODfw39CY*=M@GsvpQkJ~#IT5u)%'
    'Adh-uo16Ej=$g~m<%^8wtwreESY$G19K6QhW&Z=t5|Gek(E8I`Dm10=r6VTeQoMuu8Vb8fzXF>KQ'
    '?5V6l6of&94FM2c{0$(6qG@$jjRTHevgSO{34Ke8BQ4w_|KBBwch(~BAR!r1Fkz3eg?uLqfj3VxO'
    'l6nNjO%@Kz_s6l49On@}2?jWmT5Y0uE>(VNL^9paJ++V`l<i(U+c}@B3;Zp$)DlU(B_9-'
    '<RCN^uzhdb%MdQ>WD!8vUcfvRnF+2k6hG}a>ZJ6N$suz|4UvjaT!9nc@X^t1eiFmfw#?t`kX&6dE'
    '(2X;y;>O01(+2c{s;qv&SJx=jA_o_b-GOo><K%OO`#rbpD--8|Mcfs3Z>m{fCjy`(FsYN_mRwWy<'
    'P|j&nZ@$@ih88VGcdVO^5+uV)zqhM*4${eB2_EjULfBGyQ~#~|7&_~ZmoGf4j~?ge#>;N`9mIZ0q'
    'AT^_7o&<jhAm_I?h)xc-'
    '(>Gr9Dt=z_G%3me=?+Wm;c5yxK4t1lAcl{T7&0J7&t+|$vxH`qSn75<<OcWelAdQW^5A*;z)Ywxk'
    'IHYu?5kEOu^Bmw_k{JpSELH^=-'
    'q|J!$!r4v8F{gq#R#QMf?w|mzlDbd*&vaOt=NXVr2_UQE3EUIu4>$|hfRO{7{+k=Fzqz&F4egMZ1'
    'zHlTM`vunky*~??LmI4~sGA&PU536yt^WawkI+Jj^a-ikFeHRx+ZDV?MRMF_tQ{gjMj`5pyT-Bb0'
    'GVLT2<}^{Xwj<cyz}U<*QpaSf&Teu=nm2RscE&Ps-!2~DTu*5`&YxikHJ@FjdFhp7h-'
    'B{(35q8U&r781TuSOo>gUl$9rC^ewU%@utN_!W#~Mzh1sg&7aJ%{Btvnk@5r=|?gRPjf-'
    'tdMxcyrrGQ)FubQILQeuO=X`J@N(ZtHU<tB%l_JdWbgXPtEbV}mO&}f1GYznn_nh$>m(zT-'
    'pz=loQ!lag`Hm(>kt4F=(#})Rk5V&ti8s_%8)P*~Y)&(;1WZvvjy$~K(V{TzCa^`if-ZdT^T5quc'
    'lV|Pn(!Y1C~RBS!|ZzH%S}|RP9`>s=BXPcz%)i|pD$8)#^f2@$p;4Gi0xv*jZ%^EDcw$sjPuxnvK'
    '5<VfTTr@&Df}Sj)ugh3jVy)pt;HYfQRQl3!SG!(Cq1N%MGkX%=uuql)qtTGoI&eZ`P(CXS8jN>N*'
    'lG%^~<qF3Yrmj#KTghJ39+YT7<YcT>la;KJlL1E^IAS_?<F3m$J8_gLH6?b~@#HJv)~`qmo|$|@t'
    'XUeq@=Btrw|<w~MKvU)pOJ2T!UMNO)hqeii*nZ<{g9{V}{YG+PMe48`=cEp0r3(N?u(Y8+f9f4lr'
    '7|ce)Rq@PL;E&n&ti3J^D2+vV2$#*HE=e(iNRV&3aje8Hxi`!~S;X(BOQlVtn~*4Q>YPbz?NK(H+'
    'DVZ-ZG;j4S(r8vF_d<oM;8|^EL#u0Ui^(!{A`i$l+X;T>rVv+6q~B<TfhK55HK^SQl5Wqf;=2ztC'
    'MfOdQ#so(iFGg_Ok>K&WZ4236&&ff|*qiC4<a)(g0}GD_^yU^8fED($0;w=UT?moP4@nzqecW&;J'
    '*dAug%ajJ?%}V}aKTbR0Mh!!G-'
    'pqOc+oT<f?6HkDV?U|{0XS}*vl1Y&LA4oml|cJ?S(31oxaFkB*|Cyax$h|y8=#+*UDImbdg8$J?7'
    'W5AzY!&MJG2}aOWiFwlAo31VfiEkWgq*891wev4KN`ZWMX#M<!(BxhYsqZgLgZ#NLnMV#2gfl`!f'
    '8c|QcWY-vtm8OVxz;|m^}XX4`9rs5zfTL<pW^pw$-'
    'gN_?wQFoTU#qyc8@eS)j2;j1bi2ioa@vOPno^7F?QY{>!+Z7&kVtA6bK~c6a3MW;P!mZU?r-'
    '2HHN2Tl;|9fNgCi}jc<A~uB@ee78&8RA@Xz!#VtG!U7VzJW`yruV0PSmh-'
    'c7t;;#4@(N*d@B@L)Kb(;T4m_eBNH_Gro=G%B;0tT(E0e^qAOTKe8KZ&1VBn=MKccXf!^I6ouxwk'
    '6nK&U0Nq|nh<nr1$8&I}!GWz;kGiDl@{r53N=a(a5kE})Z#O4%?4$X*u!*JS2|bK1S~1r|A_&F$q'
    'w&jQ+$_IxVRx|fEES5IiSEnz4<WQ&d^!#&_f<655p&^W&}*8YY|o2n&&q+KVNaN6?zdB8;3o>jq8'
    'Hl)N9a;R)Sy18($GRQm~mFlMC+Cjp<ja$Vf``bqqQzM6u=WaKPF*uqO5MuRy$OYA=<*GGL6^#3;b'
    'UE0qvlq+XdJ5k&pU+xPNfglBK{bfdQu~#mf+7XvDc-'
    '0RJ<Kz^EOg)1B>(ES25%Nd=clF6n{?;i2`X_fhT&U!{hLV}r)=z@vE*8+lXWmGs7tUUKT}>LIybJ'
    '$FAqz`&2*5Gh(pQU8vsBdF3l88*m@L=A~O%lgOXikA2x`@(03E#V97(*o3^-'
    '6e}$;07;|6RdzgoEGo?H=MQIyud^$oHsUepzAmNquU}lI`k<=d@EV?E@Y5DTkKgY9oqOb8#BH_GM'
    'Vr&XS^<Jr>Yp>iS>=O(j5AgXb_zY0nG8DG2tIcE0eDxqbrIOxcqoy)3EV1>8d+Q0vgCXvb1`TV+#'
    '6dR(0whe!Mzk9fz$c|sg;XmUqpqLJPbv5t&v9#l8u><o2ILz(+!biYIb4Q_CIrcLp?0uHkRKq<BF'
    'yONg62#5R?yl9c|Ba_A;9r&zJ@;G|ApS0EIK(SRs)z07cdUl*KU0ily#?nO6WVgDt|1IKS5~CUE#'
    '=>uy7(p7LNdnkDwLkz3ki8_j!y)pjl26%g?ZYVxMuBv~9d#j)Tfy|Md@rbwl9es!ahCQ?})9{-'
    'SI(3(`$$^Mt?bnxlulOPG$!IRyXD9D>z#n7&P;Vxyaz(bWt_C^wlba*$$^#pa>mEB``lPaUu}tW)'
    '~e;*89=9;i_i7H^((YSRGytS*AjwO1>>_`}_$H)Wk)&|#)XT}qmN`}kt?M+iC8zwzMH!&N2YZP|J'
    'V$xp4FE(9!|b!pULp0I@q&E%bz%>5S?>XvgR8cr6|McTbq!#dJ8kh{a?_GQ(({7E2Hk-wp^;X)w}'
    'M&<FYGmr1Ao|mmipWVEfcZ!6)$iKLyii^u9P>^1k5qiEfJxFvA<7ksyt}X7`L-'
    'u@Z1+$v$PGKOXE9r0K0!;RidE!pNYp6u{(Hx*iVPhX=0U4hq5M@kCfd)pHgxo{p<38nqFg{N8Bo2'
    'o(XZ<FL{~P>NJQ_kgsUyfqHyr-'
    '@HLN?HG1X3l2EN32)}B=!Ob0T`YUqQ^>x5ww8XPE4pZEoy2^`57(-'
    'loW;4~Z%LJfYTDjPXfV{9~c-'
    'uM6SLAq$e>rKFcUCJkn0R!k)DyhSO4nv}G@XTW_x+Nr?JAO?qGoYP0qCsAF@B*vSfAAf7w+Mk?Hg'
    '|MI<AKSj+_3Pp0LMaDvBtmCdUIE6IMvEX@L+1!f=g|g!y8h)o<OhxC;U0=!7y}w7E&1knqS^X<&z'
    'q+7$1GfM_`(a%!m+}mLSe;d`WzIgEa|xzatKpo}NNPIhWoP93rZ99x$B@Cb2*l7Md;#{2W$qWQ~k'
    'B|EK4<$J}9#*8RE--RW)eE}jR^faBV1L(VwBK8*c~PT`bGWD|Q-ma*8L-'
    'GDZ>S4M;vz*x7|?MnTS3-'
    'UMd5i5*mGTDxvLQ@)!X;)8Fda#*CBP|S4qVoQ)Z4#?M4Bu$%h|hWAWXTmCAZ1}k0ox4eM<M&yOz1'
    'Ow#sFx;R^CE8!FvO`;CjQ<6*dN8%L^KuG8e#<BU0Oe>fH@xT9BqFRyb;CBQtbpiCK9o`K5Pdv+ZS'
    'Aq9=c(l1rh?5awma*dU=9i?R%C)*X}nZ}BOJ_)M7Zi0ebujP#8P&@KqxL)1QH0EAuF68p{WXD@%1'
    'Z0IQ%Gyid*T5)23t#O&316O$+XR5pNdHi&TK;*nXG)@|T2B@{O9l((ob>7En8Q-#?<6Wz-_IlAIY'
    '{@>@BhZ8d-'
    '1Y70qsDXSyYc~1|IvuC@2;b`r;w4_g**AV#WCQ^cuC@_9SfsKIo>kwz6~=C8oKa2h!FS)S%3LqZj'
    'vAXk-DaN_u}5L00Eq2nA`&Zw1o*0vBYQl0ssI200dcD'
)


# --- Exact canonical form, as in the checker ---------------------------------

def line_ends(lines):
    def key(end):
        i, (x, y) = end
        a, b, c = lines[i]
        g = math.gcd(x, y)
        x, y = x // g, y // g
        half = 0 if y > 0 or (y == 0 and x > 0) else 1
        angle = (0, 0) if y == 0 else (1, Fraction(-x, y))
        offset = Fraction(c * (-a * y + b * x), a * a + b * b)
        return half, angle, offset
    ends = [(i, u) for i, (a, b, _) in enumerate(lines) for u in ((-b, a), (b, -a))]
    return sorted(ends, key=key)


def general_line_ends(lines):
    ends = []
    for i, (a, b, _) in enumerate(lines):
        for x, y in ((-b, a), (b, -a)):
            if y > 0 or (y == 0 and x > 0):
                ends.append((0, math.atan2(y, x), i, (x, y)))
            else:
                ends.append((1, math.atan2(-y, -x), i, (x, y)))
    ends.sort()
    for (h1, _, _, (x1, y1)), (h2, _, _, (x2, y2)) in zip(ends, ends[1:]):
        if h1 == h2 and x1 * y2 - y1 * x2 <= 0:
            return line_ends(lines)
    return [(i, u) for _, _, i, u in ends]


def crossing_order(lines, i):
    a1, b1, c1 = lines[i]
    positions = []
    for j, (a2, b2, c2) in enumerate(lines):
        if j == i:
            continue
        det = a1 * b2 - a2 * b1
        if det == 0:
            return None
        num = -(c1 * b2 - c2 * b1) * b1 + (a1 * c2 - a2 * c1) * a1
        if det < 0:
            num, det = -num, -det
        positions.append((num / det, num, det, j))
    positions.sort()
    if any(n1 * d2 >= n2 * d1 for (_, n1, d1, _), (_, n2, d2, _) in zip(positions, positions[1:])):
        positions.sort(key=lambda p: Fraction(p[1], p[2]))
        if any(n1 * d2 == n2 * d1 for (_, n1, d1, _), (_, n2, d2, _) in zip(positions, positions[1:])):
            return None
    return [j for _, _, _, j in positions]


def general_arrangement_type(lines):
    """The canonical form of an arrangement in general position, or None if
    it isn't in general position."""
    n = len(lines)
    crossings = {}
    for i, (a, b, _) in enumerate(lines):
        order = crossing_order(lines, i)
        if order is None:
            return None
        crossings[(i, (b, -a))] = order
        crossings[(i, (-b, a))] = order[::-1]
    ends = general_line_ends(lines)
    cross = [(i, bytes(crossings[(i, u)])) for i, u in ends]
    cross = cross + cross
    best = None
    for start in range(2 * n):
        for walk in (cross[start:start + n], cross[start + n + 1:start + 2 * n + 1][::-1]):
            table = bytearray(256)
            for k, (i, _) in enumerate(walk):
                table[i] = k
            form = b"".join([order for _, order in walk]).translate(table)
            if best is None or form < best:
                best = form
    return best


# --- Exact search for 8 lines --------------------------------------------------

def norm(a, b, c):
    g = math.gcd(math.gcd(a, b), c)
    a, b, c = a // g, b // g, c // g
    if a < 0 or (a == 0 and b < 0):
        a, b, c = -a, -b, -c
    return (a, b, c)


def no_vertical(lines):
    """The image of the arrangement under a shear (x, y) -> (x + s y, y), of
    the same type, with no vertical line."""
    s = 0
    while any(b - a * s == 0 for a, b, _ in lines):
        s += 1
    return [norm(a, b - a * s, c) for a, b, c in lines]


def cell_lines(lines):
    """Lines y = m x + k, one for each cell of the dual arrangement of
    `lines` (which has no vertical line): points (m, k) on either side of a
    point inside each edge of the dual arrangement, closer to it than to any
    other dual line."""
    n = len(lines)
    dual = []  # p m + q k = r
    for i in range(n):
        for j in range(i + 1, n):
            a1, b1, c1 = lines[i]
            a2, b2, c2 = lines[j]
            det = a1 * b2 - a2 * b1
            dual.append((Fraction(c1 * b2 - c2 * b1, det), Fraction(1), Fraction(a1 * c2 - a2 * c1, det)))
    dual += [(Fraction(1), Fraction(0), Fraction(-a, b)) for a, b, _ in lines]
    count = len(dual)
    on = [[] for _ in range(count)]
    for i in range(count):
        p1, q1, r1 = dual[i]
        for j in range(i + 1, count):
            p2, q2, r2 = dual[j]
            det = p1 * q2 - p2 * q1
            if det:
                point = ((r1 * q2 - r2 * q1) / det, (p1 * r2 - p2 * r1) / det)
                on[i].append(point)
                on[j].append(point)
    result = []
    seen = set()
    for i in range(count):
        p, q, r = dual[i]
        points = sorted(set(on[i]), key=lambda P: -q * P[0] + p * P[1])
        edges = [(points[0][0] + q, points[0][1] - p), (points[-1][0] - q, points[-1][1] + p)]
        edges += [((P[0] + R[0]) / 2, (P[1] + R[1]) / 2) for P, R in zip(points, points[1:])]
        for em, ek in edges:
            nearest = None
            for j in range(count):
                if j != i:
                    p2, q2, r2 = dual[j]
                    den = p2 * p + q2 * q
                    if den:
                        t = abs((r2 - p2 * em - q2 * ek) / den)
                        if nearest is None or t < nearest:
                            nearest = t
            e = Fraction(1)
            while e * 2 >= nearest:
                e /= 2
            for s in (e, -e):
                m, k = em + s * p, ek + s * q
                if (m, k) not in seen:
                    seen.add((m, k))
                    d = math.lcm(m.denominator, k.denominator)
                    result.append(norm(-m.numerator * (d // m.denominator), d, k.numerator * (d // k.denominator)))
    return result


def simplify(lines, form):
    """An arrangement of the same type with smaller coefficients if rounding
    finds one: map the box around the vertices to the unit square, scale and
    round."""
    n = len(lines)
    xs, ys = [], []
    for i in range(n):
        for j in range(i + 1, n):
            a1, b1, c1 = lines[i]
            a2, b2, c2 = lines[j]
            det = a1 * b2 - a2 * b1
            xs.append(Fraction(c1 * b2 - c2 * b1, det))
            ys.append(Fraction(a1 * c2 - a2 * c1, det))
    x0, y0 = min(xs), min(ys)
    w, h = max(xs) - x0, max(ys) - y0
    scaled = []
    for a, b, c in lines:
        A, B, C = a * w, b * h, c - a * x0 - b * y0
        m = max(abs(A), abs(B))
        scaled.append((float(A / m), float(B / m), float(C / m)))
    s = 2.0
    while s < 1e12:
        rounded = [(round(A * s), round(B * s), round(C * s)) for A, B, C in scaled]
        if all(a or b for a, b, _ in rounded) and general_arrangement_type(rounded) == form:
            return [norm(*line) for line in rounded]
        s *= 1.25
    return lines


def to_infinity(lines, i):
    """The image of the arrangement under a projective map taking line i to
    the line at infinity, and the line at infinity to an ordinary line, which
    replaces line i. An arrangement in general position, of n lines in the
    plane, is one of n + 1 lines in the projective plane with one of them
    marked as the line at infinity; this marks another of them instead. No
    three of the n + 1 lines meet at a point, so the image is in general
    position too."""
    a, b, c = lines[i]
    # New coordinates (x', y', z') = M (x, y, z), where line i is
    # a x + b y - c z = 0, and line l (as a row vector) becomes l adj(M)
    rows = [(1, 0, 0), (0, 1, 0)] if c else [(1, 0, 0), (0, 0, 1)] if b else [(0, 1, 0), (0, 0, 1)]
    m = rows + [(a, b, -c)]
    adj = [[m[(s + 1) % 3][(r + 1) % 3] * m[(s + 2) % 3][(r + 2) % 3]
            - m[(s + 1) % 3][(r + 2) % 3] * m[(s + 2) % 3][(r + 1) % 3]
            for s in range(3)] for r in range(3)]
    result = []
    for line in [line for j, line in enumerate(lines) if j != i] + [None]:
        l = (0, 0, 1) if line is None else (line[0], line[1], -line[2])
        p, q, r = (sum(l[k] * adj[k][s] for k in range(3)) for s in range(3))
        result.append(norm(p, q, -r))
    return result


def extend(lines, found):
    """Add to found each new type of arrangement with one more line."""
    lines = no_vertical(lines)
    for line in cell_lines(lines):
        new = lines + [line]
        form = general_arrangement_type(new)
        if form is not None and form not in found:
            found[form] = simplify(new, form)


def search8():
    """Arrangements of 8 lines in general position, of different types."""
    rows = lzma.decompress(base64.b85decode("".join(BASE7))).decode().split("\n")
    base = [[tuple(v[3 * i:3 * i + 3]) for i in range(7)]
            for v in ([int(x) for x in row.split()] for row in rows) if v]
    found = {}
    for lines in base:
        extend(lines, found)
    # Then mark each other line as the line at infinity, in the types found
    # so far and those this finds
    forms = list(found)
    k = 0
    while k < len(forms):
        lines = found[forms[k]]
        for i in range(len(lines)):
            new = to_infinity(lines, i)
            form = general_arrangement_type(new)
            if form not in found:
                found[form] = simplify(new, form)
                forms.append(form)
        k += 1
    return list(found.values())


# --- Floating point search for 9 lines ---------------------------------------

def float_cells(lines):
    """Points (m, k), about one in each cell of the dual arrangement of
    `lines` (which has no vertical line), as in cell_lines but with floating
    point, and the dual lines, as arrays p, q, r for p m + q k = r."""
    n = len(lines)
    A = np.array(lines, dtype=float)
    a, b, c = A[:, 0], A[:, 1], A[:, 2]
    I, J = np.triu_indices(n, 1)
    det = a[I] * b[J] - a[J] * b[I]
    p = np.concatenate([(c[I] * b[J] - c[J] * b[I]) / det, np.ones(n)])
    q = np.concatenate([np.ones(len(I)), np.zeros(n)])
    r = np.concatenate([(a[I] * c[J] - a[J] * c[I]) / det, -a / b])
    count = len(p)
    D = p[:, None] * q[None, :] - p[None, :] * q[:, None]
    with np.errstate(divide="ignore", invalid="ignore"):
        pm = (r[:, None] * q[None, :] - r[None, :] * q[:, None]) / D
        pk = (p[:, None] * r[None, :] - p[None, :] * r[:, None]) / D
    # Position of each crossing along dual line i, in direction (-q, p)
    T = -q[:, None] * pm + p[:, None] * pk
    T[~np.isfinite(T)] = np.nan
    T = np.sort(T, axis=1)
    em, ek, nm, nk = [], [], [], []
    for i in range(count):
        t = T[i][~np.isnan(T[i])]
        mids = np.concatenate([[t[0] - 1.0], (t[1:] + t[:-1]) / 2, [t[-1] + 1.0]])
        nn = p[i] * p[i] + q[i] * q[i]
        em.append((p[i] * r[i] - q[i] * mids) / nn)
        ek.append((q[i] * r[i] + p[i] * mids) / nn)
        nm.append(np.full(len(mids), p[i]))
        nk.append(np.full(len(mids), q[i]))
    em, ek, nm, nk = (np.concatenate(v) for v in (em, ek, nm, nk))
    den = p[None, :] * nm[:, None] + q[None, :] * nk[:, None]
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.abs((r[None, :] - p[None, :] * em[:, None] - q[None, :] * ek[:, None]) / den)
    t[(t <= 1e-12 * (1 + np.abs(r[None, :]))) | ~np.isfinite(t)] = np.inf
    eps = np.min(t, axis=1) / 2
    eps[~np.isfinite(eps)] = 1.0
    m = np.concatenate([em + eps * nm, em - eps * nm])
    k = np.concatenate([ek + eps * nk, ek - eps * nk])
    signs = (p[None, :] * m[:, None] + q[None, :] * k[:, None] - r[None, :]) > 0
    _, first = np.unique(np.packbits(signs, axis=1), axis=0, return_index=True)
    first.sort()
    return m[first], k[first], signs[first], (p, q, r)


def integer_lines(m, k, signs, dual):
    """Lines a x + b y = c with b a power of 2, as small as rounding allows
    while keeping (-a / b, c / b) in the same cell as (m, k)."""
    p, q, r = dual
    a = np.zeros(len(m))
    b = np.zeros(len(m))
    c = np.zeros(len(m))
    todo = np.ones(len(m), dtype=bool)
    for e in range(4, 31, 2):
        s = float(2 ** e)
        ra, rc = np.round(-m * s), np.round(k * s)
        rs = (p[None, :] * (-ra / s)[:, None] + q[None, :] * (rc / s)[:, None] - r[None, :]) > 0
        ok = todo & np.all(rs == signs, axis=1)
        a[ok], b[ok], c[ok] = ra[ok], s, rc[ok]
        todo &= ~ok
    keep = ~todo
    return a[keep], b[keep], c[keep]


def batch_forms(L):
    """general_arrangement_type for each of a batch of arrangements, as an
    array L of shape (B, n, 3), computed with floating point and packed two
    numbers to a byte. Wrong only if floating point misorders crossings.
    Walks are first compared by the crossings of their first two lines, and
    only those that tie are compared in full."""
    B, n, _ = L.shape
    a, b, c = L[..., 0], L[..., 1], L[..., 2]
    ai, bi, ci = a[:, :, None], b[:, :, None], c[:, :, None]
    aj, bj, cj = a[:, None, :], b[:, None, :], c[:, None, :]
    with np.errstate(divide="ignore", invalid="ignore"):
        det = ai * bj - aj * bi
        pos = (-bi * (ci * bj - cj * bi) + ai * (ai * cj - aj * ci)) / det
    idx = np.arange(n)
    pos[:, idx, idx] = np.inf
    order = np.argsort(pos, axis=2, kind="stable")[:, :, :n - 1]
    crossings = np.stack([order[:, :, ::-1], order], axis=2).reshape(B, 2 * n, n - 1)
    dx = np.stack([-b, b], axis=2).reshape(B, 2 * n)
    dy = np.stack([a, -a], axis=2).reshape(B, 2 * n)
    ends = np.argsort(np.arctan2(dy, dx) % (2 * np.pi), axis=1, kind="stable")
    end_line = ends // 2
    end_crossings = np.take_along_axis(crossings, ends[:, :, None], axis=1)  # (B, 2n, n-1)
    # All 4n walks: start and direction
    W = np.array([(s + d * np.arange(n)) % (2 * n) for s in range(2 * n) for d in (1, -1)])  # (4n, n)
    nw = len(W)
    wl = end_line[:, W]  # (B, 4n, n)
    tables = np.empty((B, nw, n), dtype=np.int64)
    np.put_along_axis(tables, wl, np.broadcast_to(np.arange(n), (B, nw, n)), axis=2)
    # The first 2 (n - 1) numbers of each form: the crossings of the first
    # two lines of the walk, packed into a number, 4 bits each
    m = min(2, n)
    first = end_crossings[:, W[:, :m], :].reshape(B, nw, m * (n - 1))
    prefix = np.take_along_axis(tables, first, axis=2).astype(np.uint64)
    key = np.zeros((B, nw), dtype=np.uint64)
    for t in range(min(16, m * (n - 1))):
        key = key * np.uint64(16) + prefix[:, :, t]
    kmin = key.min(axis=1)
    ties = (key == kmin[:, None]).sum(axis=1)
    rows = np.arange(B)
    best = np.zeros((B, n * (n - 1)), dtype=np.int64)
    one = ties == 1
    if one.any():
        r = rows[one]
        w = np.argmin(key[one], axis=1)
        sel = W[w]  # (R, n)
        tab = tables[r, w]  # (R, n)
        cr = end_crossings[r[:, None], sel]  # (R, n, n-1)
        best[one] = np.take_along_axis(tab, cr.reshape(len(r), -1), axis=1)
    many = ~one
    if many.any():
        r = rows[many]
        res = None
        tied = key[r] == kmin[r][:, None]
        for wi in np.flatnonzero(tied.any(axis=0)):
            cand = tied[:, wi]
            sel = W[wi]
            f = np.take_along_axis(tables[r, wi], end_crossings[r][:, sel, :].reshape(len(r), -1), axis=1)
            f[~cand] = 1 << 40
            if res is None:
                res = f
            else:
                diff = f != res
                fi = np.argmax(diff, axis=1)
                ii = np.arange(len(r))
                less = diff[ii, fi] & (f[ii, fi] < res[ii, fi])
                res[less] = f[less]
        best[many] = res
    best = best.astype(np.uint8)
    if best.shape[1] % 2:
        best = np.concatenate([best, np.zeros((B, 1), dtype=np.uint8)], axis=1)
    return best[:, 0::2] * 16 + best[:, 1::2]


def batch_to_infinity(F):
    """to_infinity(lines, i) for each arrangement in the int64 array F, of
    shape (K, n, 3), and each i, exactly: coefficients below 2^30 keep every
    product below 2^62. Returns an array of shape (K * n, n, 3)."""
    K, n, _ = F.shape
    out = []
    for i in range(n):
        a, b, c = F[:, i, 0], F[:, i, 1], F[:, i, 2]
        one, zero = np.ones(K, dtype=np.int64), np.zeros(K, dtype=np.int64)
        # The rows of M, as in to_infinity
        r1 = np.where((c != 0)[:, None], [1, 0, 0], np.where((b != 0)[:, None], [1, 0, 0], [0, 1, 0]))
        r2 = np.where((c != 0)[:, None], [0, 1, 0], [0, 0, 1])
        m = np.stack([r1, r2, np.stack([a, b, -c], axis=1)], axis=1)  # (K, 3, 3)
        adj = np.empty((K, 3, 3), dtype=np.int64)
        for r in range(3):
            for s in range(3):
                adj[:, r, s] = (m[:, (s + 1) % 3, (r + 1) % 3] * m[:, (s + 2) % 3, (r + 2) % 3]
                                - m[:, (s + 1) % 3, (r + 2) % 3] * m[:, (s + 2) % 3, (r + 1) % 3])
        others = np.concatenate([F[:, :i], F[:, i + 1:]], axis=1)
        l = np.concatenate([others[:, :, :2], -others[:, :, 2:]], axis=2)
        l = np.concatenate([l, np.broadcast_to(np.array([0, 0, 1], dtype=np.int64), (K, 1, 3))], axis=1)
        p = np.einsum("kjr,krs->kjs", l, adj)
        p[:, :, 2] = -p[:, :, 2]
        g = np.gcd(np.gcd(p[:, :, 0], p[:, :, 1]), p[:, :, 2])
        p //= g[:, :, None]
        flip = (p[:, :, 0] < 0) | ((p[:, :, 0] == 0) & (p[:, :, 1] < 0))
        p[flip] = -p[flip]
        out.append(p)
    return np.stack(out, axis=1).reshape(K * n, n, 3)


def search9(parents, write):
    """Add a line to each arrangement of 8 lines in each cell, and write each
    arrangement in general position whose form is new. Then mark each other
    line of it as the line at infinity, and write those whose form is new."""
    seen = set()
    for lines in parents:
        lines = no_vertical(lines)
        m, k, signs, dual = float_cells(lines)
        a, b, c = integer_lines(m, k, signs, dual)
        arr = np.empty((len(a), 9, 3))
        arr[:, :8, :] = np.array(lines, dtype=float)
        arr[:, 8, 0], arr[:, 8, 1], arr[:, 8, 2] = a, b, c
        forms = batch_forms(arr)
        vertices = []
        for i in range(8):
            for j in range(i + 1, 8):
                a1, b1, c1 = lines[i]
                a2, b2, c2 = lines[j]
                vertices.append((c1 * b2 - c2 * b1, a1 * c2 - a2 * c1, a1 * b2 - a2 * b1))
        prefix = " ".join(str(x) for line in lines for x in line)
        fresh = []
        for t in range(len(a)):
            form = forms[t].tobytes()
            if form in seen:
                continue
            line = norm(int(a[t]), int(b[t]), int(c[t]))
            # Exactly: not parallel to any line, and through no vertex
            if any(line[0] * b2 == a2 * line[1] for a2, b2, _ in lines):
                continue
            if any(line[0] * x + line[1] * y == line[2] * d for x, y, d in vertices):
                continue
            seen.add(form)
            write(prefix + " %d %d %d\n" % line)
            fresh.append(lines + [line])
        if not fresh:
            continue
        # Projective images, exactly, so in general position too
        F = np.array(fresh, dtype=object)
        if np.abs(F).max() < 2 ** 30:
            images = batch_to_infinity(F.astype(np.int64))
        else:
            images = np.array([to_infinity(new, i) for new in fresh for i in range(9)], dtype=object)
        forms = batch_forms(images.astype(float))
        for t in range(len(images)):
            form = forms[t].tobytes()
            if form not in seen:
                seen.add(form)
                write(" ".join(map(str, images[t].ravel().tolist())) + "\n")



# Each entry represents one projective arrangement of ten lines. Mark each
# line in turn as infinity to recover its affine types. The integer seeds were
# realized from orientation signs in Tobias Christ's catalog by GPT-6.2 Astra.
# See https://geometry.inf.ethz.ch/christt/linearr/ . The original base search
# is the upstream generator for lower bound 3110345, by Claude Opus 5.5.
EXTRA_PROJECTIVE_SEEDS = """-6 -6 -1 -27 -6 -1 -95 0 -1 -66 771 -1 -112 1691 -1 -46 696 -1 -76 1225 -1 -18 478 -1 -134 3872 -1
-1 3 -1 -2 126 -1 1 255 -1 3 339 -1 4 174 -1 2 85 -1 6 191 -1 5 1 -1 10 0 -1
4 47 -1 15 170 -1 26 289 -1 24 0 -1 14 -1 -1 11 -5 -1 17 -61 -1 8 -144 -1 21 -539 -1
-1 -29 -1 -7 -197 -1 -9 -92 -1 -5 -14 -1 -8 0 -1 -6 4 -1 -4 4 -1 -2 135 -1 -3 207 -1
-1 15 -1 -2 258 -1 10 182 -1 9 18 -1 17 17 -1 12 4 -1 8 0 -1 14 -158 -1 33 -375 -1
3 1 -1 12 0 -1 11 -55 -1 7 -65 -1 9 -99 -1 6 -79 -1 5 -67 -1 1 -105 -1 2 -217 -1
3 -14 -1 9 -1789 -1 5 -1754 -1 -4 -956 -1 -9 -1624 -1 -5 -863 -1 -13 -381 -1 -18 -1 -1 -23 0 -1
-4 -2 -1 -13 0 -1 -12 539 -1 -3 838 -1 -2 1345 -1 -1 901 -1 4 1428 -1 12 1874 -1 20 3120 -1
1 -14 -1 -20 -296 -1 -37 -311 -1 -21 -132 -1 -31 -184 -1 -19 -112 -1 -22 0 -1 -16 137 -1 -29 250 -1
1 2 -1 17 25 -1 31 17 -1 22 0 -1 29 -1 -1 21 -1 -1 27 -23 -1 26 -38 -1 41 -61 -1
4 23 -1 71 371 -1 88 0 -1 26 -1 -1 45 -280 -1 28 -177 -1 53 -390 -1 20 -396 -1 30 -650 -1
1 1 -1 30 0 -1 42 -327 -1 21 -194 -1 22 -279 -1 29 -393 -1 20 -272 -1 17 -457 -1 28 -754 -1
-2 48 -1 39 1627 -1 176 0 -1 143 -516 -1 177 -1226 -1 435 -3069 -1 153 -1082 -1 66 -973 -1 179 -2655 -1
8 2 -1 68 0 -1 62 -361 -1 47 -279 -1 32 -387 -1 25 -306 -1 33 -459 -1 9 -544 -1 34 -2068 -1
-4 345 -1 -8 2953 -1 16 0 -1 15 -45 -1 11 -42 -1 21 -746 -1 27 -1615 -1 35 -2802 -1 46 -3686 -1
2 -7 -1 142 -752 -1 14 -286 -1 5 -127 -1 6 -210 -1 -13 -44 -1 -27 -70 -1 -29 0 -1 -66 4 -1
6 8 -1 46 59 -1 50 0 -1 22 -2 -1 41 -15 -1 26 -45 -1 36 -73 -1 31 -90 -1 66 -227 -1
-1 -11 -1 -26 -261 -1 -31 -33 -1 -9 -9 -1 -23 0 -1 -14 41 -1 -22 76 -1 -21 93 -1 -36 170 -1
1 369 -1 4 1346 -1 65 325 -1 259 191 -1 81 59 -1 83 0 -1 103 -342 -1 79 -425 -1 131 -859 -1
-3 -19 -1 -39 -200 -1 -52 -63 -1 -84 -87 -1 -57 0 -1 -30 2 -1 -66 35 -1 -6 160 -1 -11 415 -1
1 1996 -1 55 109676 -1 74 25028 -1 24 8116 -1 42 12896 -1 81 23261 -1 37 9240 -1 8 1 -1 88 0 -1
-5 -51 -1 -36 -361 -1 -91 -124 -1 -72 -93 -1 -92 -94 -1 -120 0 -1 -119 35 -1 -100 116 -1 -184 214 -1
2 62 -1 7 212 -1 6 90 -1 3 44 -1 5 0 -1 4 -222 -1 1 -420 -1 -1 -550 -1 -2 -1092 -1
-3 -34 -1 -9 -99 -1 -8 0 -1 -5 1 -1 -7 53 -1 -6 205 -1 -4 277 -1 -1 381 -1 -2 821 -1
-3 -974 -1 -41 -13307 -1 -42 -4479 -1 -44 0 -1 -38 1 -1 -43 141 -1 -40 596 -1 -35 13298 -1 -53 20138 -1
1 -21 -1 7 -713 -1 -3 -526 -1 -7 -264 -1 -6 -225 -1 -8 -233 -1 -11 0 -1 -12 1 -1 -20 407 -1
-1 -24 -1 -38 -879 -1 -45 0 -1 -15 305 -1 -22 547 -1 -13 324 -1 5 1190 -1 6 1397 -1 18 1763 -1
-4 1 -1 -9 2117 -1 10 3780 -1 5 1192 -1 13 2246 -1 16 723 -1 21 446 -1 22 465 -1 23 0 -1
1 -2 -1 3 -131 -1 -7 -475 -1 -2 -131 -1 -23 -1028 -1 -15 -124 -1 -13 -57 -1 -27 -115 -1 -21 0 -1
-5 1 -1 -17 92 -1 16 108 -1 10 53 -1 28 114 -1 32 49 -1 30 25 -1 45 37 -1 46 0 -1
-1 7 -1 6 2212 -1 21 464 -1 14 307 -1 5 101 -1 19 315 -1 15 1 -1 25 0 -1 31 -170 -1
12 -650 -1 13 -7241 -1 -52 0 -1 -51 16 -1 -32 544 -1 -64 1414 -1 -84 3761 -1 -87 3897 -1 -102 5510 -1
-11 1623 -1 -12 1774 -1 7 1560 -1 17 1068 -1 16 928 -1 18 875 -1 14 679 -1 28 88 -1 32 0 -1
1 -103 -1 -1 -132 -1 -2 -123 -1 -13 0 -1 -12 46 -1 -14 71 -1 -10 54 -1 -16 182 -1 -32 366 -1
17 9 -1 21 0 -1 22 -138 -1 11 -190 -1 10 -175 -1 7 -250 -1 5 -215 -1 -4 -334 -1 -10 -497 -1
-4 9636 -1 -5 12300 -1 34 12528 -1 216 10771 -1 110 5481 -1 153 3905 -1 207 0 -1 204 -3704 -1 344 -6251 -1
2 25 -1 7 84 -1 9 47 -1 8 0 -1 5 -1 -1 6 -12 -1 3 -90 -1 1 -47 -1 4 -198 -1
13 0 -1 17 -2 -1 21 -3743 -1 14 -5182 -1 10 -3704 -1 6 -6796 -1 3 -7410 -1 -4 -8830 -1 -7 -14823 -1
10 38 -1 17 23 -1 24 2 -1 16 0 -1 5 -166 -1 -4 -418 -1 -10 -405 -1 -15 -466 -1 -24 -717 -1
2 -993 -1 4 -1990 -1 5 -2492 -1 -6 -1049 -1 -5 -683 -1 -14 0 -1 -10 43 -1 -13 766 -1 -30 1768 -1
5 417 -1 11 911 -1 32 225 -1 24 117 -1 21 101 -1 26 0 -1 15 -1 -1 16 -381 -1 35 -835 -1
-26 80 -1 -42 155 -1 52 222 -1 31 93 -1 79 41 -1 137 18 -1 109 13 -1 113 1 -1 138 0 -1
1 -111 -1 -2 -228 -1 -10 -299 -1 -16 -47 -1 -15 -32 -1 -19 -11 -1 -17 0 -1 -23 113 -1 -87 431 -1
-7 -394 -1 -14 -787 -1 -15 -476 -1 -12 0 -1 -9 1 -1 -11 399 -1 -4 1266 -1 -2 2370 -1 -3 3559 -1
-20 -538 -1 -34 -908 -1 -95 -1556 -1 -38 -621 -1 -73 -775 -1 -53 -538 -1 -33 -308 -1 -31 -3 -1 -51 0 -1
-85 -237 -1 -177 -492 -1 -205 -223 -1 -126 -50 -1 -133 0 -1 -116 39 -1 -64 83 -1 1 413 -1 3 1111 -1
8 59 -1 16 82 -1 42 156 -1 19 70 -1 48 75 -1 31 43 -1 25 34 -1 28 1 -1 49 0 -1
51 277 -1 128 693 -1 192 309 -1 99 158 -1 160 4 -1 101 0 -1 54 -1 -1 27 -253 -1 80 -754 -1
5 148 -1 9 36 -1 10 0 -1 3 -339 -1 1 -730 -1 -1 -526 -1 -3 -719 -1 -5 -721 -1 -13 -1868 -1
2 150 -1 5 157 -1 9 164 -1 7 88 -1 14 0 -1 11 -11 -1 10 -11 -1 12 -88 -1 15 -111 -1
-129 -250 -1 -161 -311 -1 -291 -280 -1 -154 -148 -1 -189 0 -1 -162 1 -1 -163 184 -1 -128 312 -1 -188 499 -1
7 1 -1 25 0 -1 19 -120 -1 9 -59 -1 10 -137 -1 5 -112 -1 -3 -158 -1 -5 -108 -1 -21 -447 -1
7 -298 -1 10 -430 -1 9 -552 -1 5 -310 -1 -7 -68 -1 -11 0 -1 -10 34 -1 -24 357 -1 -40 596 -1
-8 -1074 -1 -15 -450 -1 -20 0 -1 -10 2 -1 -14 2206 -1 -17 3852 -1 -11 2990 -1 -13 8998 -1 -18 12461 -1
-22 462 -1 -26 552 -1 17 292 -1 83 0 -1 32 -157 -1 55 -423 -1 13 -102 -1 53 -776 -1 77 -1130 -1
-13 -18 -1 -40 -53 -1 -46 0 -1 -41 9 -1 -27 6 -1 -45 40 -1 -21 36 -1 -43 220 -1 -110 564 -1
3 -85 -1 5 -195 -1 2 -202 -1 1 -125 -1 -4 -220 -1 -2 -100 -1 -5 -22 -1 -6 0 -1 -8 1 -1
-47 139 -1 -122 364 -1 40 338 -1 80 429 -1 65 239 -1 159 321 -1 54 108 -1 128 0 -1 415 -1 -1
-24 -145 -1 -53 -320 -1 -46 -179 -1 -64 -132 -1 -36 -64 -1 -45 0 -1 -14 187 -1 -9 251 -1 -11 310 -1
-3 339 -1 -7 802 -1 -2 598 -1 -1 404 -1 3 493 -1 2 318 -1 4 186 -1 5 0 -1 13 -6 -1
13 149 -1 45 513 -1 39 237 -1 27 135 -1 34 1 -1 25 0 -1 3 -370 -1 1 -408 -1 -11 -2070 -1
7 88 -1 17 212 -1 9 7 -1 6 0 -1 4 -138 -1 3 -106 -1 1 -144 -1 -2 -153 -1 -7 -455 -1
15 1178 -1 39 3061 -1 23 872 -1 16 605 -1 17 0 -1 13 -2 -1 7 -516 -1 -2 -1315 -1 -5 -3062 -1
1 -70 -1 6 -553 -1 -25 -90 -1 -14 -44 -1 -31 -6 -1 -20 0 -1 -22 124 -1 -21 152 -1 -63 463 -1
-24 -81 -1 -47 -158 -1 -43 -98 -1 -33 -28 -1 -37 -1 -1 -32 0 -1 -16 146 -1 -7 210 -1 -12 410 -1
8 63 -1 25 194 -1 27 52 -1 18 33 -1 28 0 -1 21 -1 -1 16 -20 -1 13 -77 -1 34 -204 -1
-6 -1 -1 -13 0 -1 -11 288 -1 -12 347 -1 -8 304 -1 -9 579 -1 -4 258 -1 -1 343 -1 -2 1594 -1
6 402 -1 11 732 -1 5 0 -1 2 -808 -1 1 -420 -1 -4 -1111 -1 -3 -825 -1 -7 -1268 -1 -15 -2465 -1
-6 1385 -1 5 1804 -1 48 209 -1 53 88 -1 52 48 -1 54 0 -1 44 -118 -1 73 -1551 -1 137 -2912 -1
4 -1451 -1 12 -4779 -1 -13 -714 -1 -18 0 -1 -17 616 -1 -29 1803 -1 -16 1104 -1 -23 2579 -1 -61 6845 -1
6 4088 -1 17 11578 -1 9 3852 -1 7 0 -1 5 -5 -1 4 -2367 -1 -2 -6764 -1 -4 -8689 -1 -9 -18529 -1
-7 -55 -1 -17 -132 -1 -11 0 -1 -13 36 -1 -9 25 -1 -10 69 -1 -6 89 -1 -2 162 -1 -5 408 -1
-3 -802 -1 -16 -3818 -1 -9 -2007 -1 -8 -1782 -1 -11 -2368 -1 -7 -1506 -1 -4 -712 -1 -1 -1 -1 -12 0 -1
16 -5188 -1 9 -7100 -1 -2 -4388 -1 -22 -3492 -1 -12 -1899 -1 -25 0 -1 -20 38 -1 -27 1822 -1 -37 2502 -1
3 234 -1 9 699 -1 7 492 -1 8 463 -1 5 288 -1 6 0 -1 2 -30 -1 1 -114 -1 4 -487 -1
-2 -1 -1 -24 0 -1 -12 319 -1 -20 736 -1 -10 369 -1 -14 631 -1 -6 486 -1 -5 480 -1 -17 1637 -1
-20 -40 -1 -71 -141 -1 -45 -39 -1 -61 -37 -1 -33 -20 -1 -44 0 -1 -25 40 -1 -12 72 -1 -37 226 -1
34 621 -1 92 1676 -1 46 289 -1 55 0 -1 27 -2 -1 11 -1409 -1 3 -1006 -1 -65 -3845 -1 -193 -11297 -1
-32 -20 -1 -76 -47 -1 -60 -1 -1 -38 0 -1 -56 66 -1 -39 46 -1 -42 143 -1 -41 171 -1 -45 188 -1
-8 -176 -1 -22 -481 -1 -14 -224 -1 -26 -313 -1 -11 -131 -1 -19 0 -1 -17 58 -1 -18 187 -1 -25 262 -1
14 68 -1 128 611 -1 84 89 -1 130 0 -1 77 -1 -1 114 -64 -1 52 -303 -1 48 -335 -1 157 -1099 -1
-1 153 -1 3 765 -1 10 269 -1 24 88 -1 14 50 -1 21 0 -1 19 -232 -1 18 -302 -1 56 -941 -1
-1 33 -1 7 45 -1 9 12 -1 14 1 -1 10 0 -1 16 -19 -1 12 -15 -1 11 -26 -1 24 -58 -1
-49 -288 -1 -120 -703 -1 -104 -444 -1 -92 0 -1 -77 1 -1 -85 93 -1 -23 896 -1 2 1264 -1 4 2464 -1
4 181 -1 54 2410 -1 94 475 -1 98 486 -1 172 580 -1 99 333 -1 108 52 -1 102 1 -1 174 0 -1
-32 -275 -1 -91 -779 -1 -69 0 -1 -78 72 -1 -117 369 -1 -70 222 -1 -71 572 -1 -50 667 -1 -121 1617 -1
1 14 -1 10 132 -1 6 31 -1 12 4 -1 16 0 -1 8 -6 -1 4 -18 -1 15 -138 -1 19 -175 -1
-7 -12 -1 -14 -23 -1 -11 -4 -1 -12 0 -1 -8 1 -1 -10 35 -1 -5 78 -1 -2 152 -1 -3 233 -1
-29 -507 -1 -70 -1098 -1 -38 -509 -1 -33 -225 -1 -22 -149 -1 -19 0 -1 -8 168 -1 6 404 -1 15 909 -1
-35 -159 -1 -55 -227 -1 -44 -181 -1 -25 -17 -1 -24 -13 -1 -23 0 -1 -7 105 -1 7 213 -1 19 351 -1
-2 22 -1 -3 184 -1 6 256 -1 5 110 -1 10 171 -1 4 68 -1 7 92 -1 8 0 -1 18 -1 -1
-3 -164 -1 -9 -401 -1 -27 -126 -1 -57 0 -1 -28 11 -1 -25 11 -1 -29 115 -1 -48 192 -1 -33 727 -1
-9 2369 -1 -41 10795 -1 9 6773 -1 7 4541 -1 29 7525 -1 18 4670 -1 33 4843 -1 51 7483 -1 38 0 -1
16 155 -1 63 609 -1 39 155 -1 60 154 -1 35 87 -1 42 61 -1 31 4 -1 59 0 -1 56 -471 -1
-5 -10304 -1 -46 -33624 -1 -21 -5598 -1 -40 -7 -1 -22 0 -1 -14 1 -1 -18 11865 -1 -33 21754 -1 -31 50412 -1
-9 -11 -1 -55 0 -1 -24 92 -1 -47 252 -1 -27 149 -1 -19 106 -1 -21 182 -1 -40 347 -1 -36 602 -1
-32 -2141 -1 -100 -6686 -1 -76 -2567 -1 -121 -2178 -1 -87 -1565 -1 -79 0 -1 -61 2 -1 -80 1410 -1 -129 2275 -1
32 568 -1 86 1524 -1 75 916 -1 101 1123 -1 82 910 -1 78 265 -1 62 209 -1 79 1 -1 121 0 -1
-8 -35 -1 -30 -127 -1 -17 0 -1 -20 290 -1 -14 205 -1 -18 371 -1 -11 269 -1 -23 570 -1 -19 973 -1
2 59 -1 21 241 -1 10 81 -1 23 112 -1 9 43 -1 25 0 -1 14 -1 -1 31 -5 -1 35 -68 -1""".splitlines()

def completing_rows():
    for seed in EXTRA_PROJECTIVE_SEEDS:
        values = list(map(int, seed.split()))
        lines = [tuple(values[k:k+3]) for k in range(0, len(values), 3)]
        seen = set()
        for arrangement in [lines] + [to_infinity(lines, i) for i in range(9)]:
            form = general_arrangement_type(arrangement)
            if form not in seen:
                seen.add(form)
                yield " ".join(str(v) for line in arrangement for v in line) + "\n"


def emit_general_position():
    out = sys.stdout
    found = search8()
    if N == 8:
        for lines in found:
            out.write(" ".join(str(x) for line in lines for x in line) + "\n")
    else:
        search9(found, out.write)
        out.writelines(completing_rows())
    out.flush()



# Upstream generator license
# MIT License
#
# Copyright (c) 2025 Daniel Munro
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.


def cross(p, q):
    a, b, c = p
    d, e, f = q
    return b*f-c*e, c*d-a*f, a*e-b*d


def dot(p, q):
    return p[0]*q[0] + p[1]*q[1] + p[2]*q[2]


def primitive(vector):
    factor = gcd(*vector)
    if next(value for value in vector if value) < 0:
        factor = -factor
    return tuple(value // factor for value in vector)


def horizon_positions(points):
    pairs = list(combinations(points, 2))
    joins = [primitive(cross(p, q)) for p, q in pairs]
    original = {primitive(p) for p in points}
    vertices = set()
    for (p, q), join in zip(pairs, joins):
        # On this projective line, p + t*q runs through all points except q.
        # q is an old vertex at infinity in this parameter, so the two end
        # intervals are separate edges. The mediant lies in the open interval.
        cuts = set()
        for normal in joins:
            denominator = dot(normal, q)
            if denominator:
                cuts.add(Fraction(-dot(normal, p), denominator))
        ordered = sorted(cuts)
        edges = [ordered[0] - 1]
        for left, right in zip(ordered, ordered[1:]):
            edges.append(Fraction(left.numerator + right.numerator,
                                  left.denominator + right.denominator))
        edges.append(ordered[-1] + 1)

        def point(t):
            return primitive(tuple(t.denominator*a + t.numerator*b for a, b in zip(p, q)))

        for t in ordered:
            vertex = point(t)
            if vertex not in original and vertex not in vertices:
                vertices.add(vertex)
                yield vertex

        for t in edges:
            yield point(t)


def chart(points, mark):
    k = next(k for k in range(3) if mark[k])
    i, j = [axis for axis in range(3) if axis != k]
    for p in points:
        yield from primitive((p[i]*mark[k] - p[k]*mark[i],
                              p[j]*mark[k] - p[k]*mark[j], -p[k]))


PROJECTIVE_PARENTS = (
    b"{Wp48S^xk9=GL@E0stWa761SMbT8$j<=g+BbX@=~=m<rFIfD0IXjaqF;+I5*1tnl49KWo+>_9JJwB+s0W0A*FOA|msG>SW1MVJ3r"
    b"rDow9<GM6DhI5Qut#{&<0Hj5_#P3*MG!hl%ABVC0Hu*e~SF~yB?0+^Sqf8K)o{ceQ1(nsv)|;07zS8!nE^J}Y+jyW0ZG-PmCla;;"
    b"rh!}I-T+xP0>%fj>@M{s?(g2VPXu9b=ldL!>FnA~&Ci~(yVkdhYsrvMhEIn~)p_NB`?4>!N$;uI$)3Hnqb7+UWdg<oG_wgj@H&ym"
    b"GacmreT;Z)l6>Xc1zK&Mff|Tuz1pD0|1U~ZH7d*yqz9+_Dcn$sx!mZ`Ca6yIzJD=OB$?68&Y?5*C`Iz8oYThZ5VR@L!F)j0V+RKn"
    b"vP-WYrQ`cu&5MdUz^lT5#}<YfToucG>=>Sl(-b_C34WDNQnkVPs6LENsK>d>R7$=q{6$2#Ga9UHPgwnP{Pg8ddad;^$fmG6^dbVY"
    b"i$ZZn7!YvB`btWGFlP9nDl6baWlGI*b8ZU>cMRegt%|0w+uIbC>ylyX$oV%S+f`(=w6woRIs(S?Kd~6bp}be*L&3)GrT&QAmm!sU"
    b"x(B?rIE~R5Ga%B43*Y!XM|IgjPq=8PVXgUfcf9VX7j7}2+UuWfAR}~RKQ?cAhXnk#_;pk%QpVYZ=Lj(OF}7rl(=PLY81YmUAzD{m"
    b"1PkWGn~J?|F>YJ)b4H?^Wy>jKaNN#qd7O_l(5@enBEpk7k*gLtavubc%a)J1K8RZs-I01_Fv_i_Dri?Vi{J6i$=rMw;D`0T!avZ3"
    b"%PQASh7~{AdDM3A)M@aNIVwU_YVCrXf!nN~o*fs5l0}%!R&%H6iVoS_4$?jl7av-<Ub$G(l>-CX1|r$nA%2u6+j5v}NW4g!*cW%C"
    b"uaBjPmjH^{vd3po7+cc$ug2OLW3`^JgZm|9$Q_X06=iki{mcgV4sRyB=CHIT7U0p$@(C;tGJsd3lvGn4Q4qqidEuL#zD31n+Madv"
    b"?t_KdwzZ_l^a4B7x6mup)jSf=fo{KiN>qL{`gh%E@NN$OV<=>1TNktn_&gW&&l~;WKPl$lO$*qCxvk4A#lj8d+kgpZ!v-Xy?vN)j"
    b"nW-KMa5)QxqLX8iHB?Zv12Sguf~z+DaZ4u`f{Rnb^E>l#Zm5(n%T)34#-XqhiHty+o>X0D6o8t%+~pDTA-H`$dJ;cJb<C`Gkv5y{"
    b"v666Va%XhPU&gB?Yz!31Z-~^agvQbRUO0aZo4jv6OSSf7HTYv1>AiJ+H-6Nl{03bm&=n`%ZMy>NH6&%FBm%BdOnjY79m?4Umn%_S"
    b"v47l#G>UqucYGvOPoQWq{Q*7?hL!GY;;nfV>ScxdJ)%S3-!gpc$<qo$6FlI+2}HK2Rj&It<yU>0zaWM{j#G%UgVF-2dK{jnW|Nip"
    b"x@-!?^<S>Y<F=U5#smrDz^U0A7i2+DN9oLFt%}V|o7G-liTEmtvP5(|NjHJH&VIiNP3c#E^Fn1yLZR?GPNjrNbUXO^s`odC8Umnd"
    b"<Vf44T5SZ)r-&w;Scx%0H$Te(1)Oz01U@<e!I<H!2n?xeE8NtEb=0GqROIjy%R~hG<qf98pEqAoni9_WRiJBRc+7W)ip1YBw?(;`"
    b"ELXnio(`u1IyfX3f*mSu459DY;g+keQj`gee>gTdXdcxGuC)8{U>6rQ9bhJ@D5ExPf~wD&!gltuY)Mhb=W1WR1<K8Zdf!n)DEO?r"
    b"lE5H_Y5^^oF8iG7&daS@2f<rL`f-IJ_I4VmRs@YW`w4l!Q&#4xK&4g)0&9~qM`h6R9@?%s=*0FmiU*y2=+6L#q%zx~JnvIZuJR#A"
    b"q5^>|9Lo_=(|=Ux_k6M;6T<;AqGyyC3vQDnr^B0~#m9swG(h&jx24FW5yJ)A`&bU))aB4~W6nL!@wBl;bLM<LLhxAC29u?3!UEKC"
    b"e34r_t0SH^1~-rlSI6qAUjp?mq5=raid(25dC%c5n7jC)*YhR1ZnJCp2u18V@C0<d#zDC#Heqr#1M1dm1l!N!jnw!0GH*6LgJKiI"
    b"&A4kBrQtxtn~rS?wZX1`K5uCPC+iR1?kX{B70@fMYS;&a*Y=f+p^333I~e*DuRYzm4YIFYQkH%LA}2AFPj_A%*QVoJ3bCf8Z+UA_"
    b"vrVJxDROxr{gSG5R>cL3BulcGBH`0C$j+&;hF)(j88aFNJ{6i$l>l}{Gu-KK9B@{_6HHCn{G2c&_Kt>az7}*c$`mfr!yk&u+Mf?x"
    b"4;Pn@A99)BM<0K8p|2<&Mg&c~N?3%$Xq!7`OZC>rtCYQCP_<?UvV>SBKEQ(PV^B@)vsZTR)YxNL3VhBR^*^!=-5JKr`iq*aw~Y_-"
    b"1#`pX#kB7wQom7*zP^cwvR&3@u?c)Q|7_+n_Cx7Adlj{=+37jv*$42qC~@*FGf+~*P%yh+VnT2qqO5EcS9-k8XseM`QRd3FHxo6("
    b"v_xNeX>xuhQmF*#U}N%zdg3xtAFrp`!x8Y5oBfCxnAb(2$Rs5SQEBsb{_aB`rDT;+YFeN`n^m-1t~=%n+f#8X4b_~^fNR?22OW(!"
    b"LYG1Ct?E~RtX`fwi5OhBw&iM`iIcXwsV;HN-$;2ZwTUsJnu1+ICb>L1h<1}Mf*aw-#@@!ArZ<1kZP$iIbmpW2tQ7awjkmLUp+4FO"
    b"R$V2Er4otY2UsoD0*NlFW*Px+%LL<{vMoc@MsQQ<_bgV-kD-4LwUuiKP<jA=cY9&k3-!u$vLt7p&KhXYInfT*(I)wP&+BD&{Y2Dg"
    b"lzMw9hr6cGJSKCE2x6nes}{TQTB#?AU|0#;nUFMa?d*nw`J>15O5`Anr<3optU!}2Ly?iTb3YY`u^>%p+}`T39f1)>NA%!HEy#P|"
    b"$gfiP@hhTf!!_XU{@u6tY|W)G7G8CD-~jt2>d&LNoCVlnw2~SL3v{%W`YkdQ>+uKGdx_`VM}GN(T0xuP<X{+sJ~0a4!t7DrU==Q2"
    b"9IV~e{%^<1wAx{8dR=i$<DP|>ghi28IQ92_IFW{grPa`I`67SkP^Vbb{eKM~jW^8x^LnN?T&;BTje584f}c1o$PQCSRs+4u88zi<"
    b"-NP5%NFx!>f*`y0!rc_{H>>w!nCLg7C#<IRVO#JMeo}e6+^#TKBWqd~_Hv4Zj3R&Oo@25wT_sZU?v^iWfX@Y2E<&trgSXX?zzMgu"
    b"KMu-3UC46yCNT$czuoNavDPl^#^FXXT+g2ty!^Bn^FaD}4^xf)H^<eQ`av(NtHnCw=T>nmgIeTnd$$aZtBt-6Xvcjgxn9soKPxZv"
    b")zkm34U_N?$}Je&L_I=5Zmi3EAERfqMtTOFUD*732*eQ3^7fy--?eQa(WtWR$X>m?vO^ceWD4g|@aJyb?nEX>iOGSSH#ABbK<8F>"
    b"{91&Y%I87x9`Thq*>mjrZ#b^})?~YKvgTD^bYVk8ztl^#5dg;E+9Pv@Q;T<H_r7O+VRKtwhH7_(n8+Lmu!hldnB91kvtWfPQb)Mf"
    b"B?(IQ1hc{ez52r%HEL(AHdC>!*S5~&pYMdX4qnL_6OIk;?M}#2L+dLJioB~##@kH;m5(?$^(ppj$OLgLVr*+V?`3w3F9-T(R&T~l"
    b"Syt9;7z;k;31PtIei6|Jz%zq|TDELHsyc>f|D36Ta`+{FV*-V^^gUm#puK0!M(RWd(?3dS(f$7b2G~1W95M~6=*eWJy=&s`jgN36"
    b"%5Wj-cy1U&u?QCeCSkeXNj(oBALdrzZdR8PZXpQw*n)B(r?dtejt`1Z=uNJ(#ho6`^>U6};xQyZB&(|IK=GDBk2!HgkC@r+EVRth"
    b"3syhF85I-SQV*Yv9W{xr(f_oZhy5&%oS@H(GzfU+R?(`8CbHin51x{*;kE{pzvrin;5+H1THLuqD*CwFX8P64bAQ=z0)tSPuU$~m"
    b"jzT712Ws<9T4RSiU;*1>l*Ocya(2hnCTVm{tWvUk_%Eq8{Ki-Sh+Gu!-I){9K2=-Qs~mjcRccsdTjbd{H*jQ1WfV1D#pk)QV(O!{"
    b"vgP(F6=L7&0O!Rgx*08#gxyrEPR|%ec8H`9(#nHbGk@T%GNse}S}*>miJ#?cDEi>m8rG^Fc<l?rkO?v7owOQ7km(3rU(+J(!>l_E"
    b"4cT4;W_&)K`??3f&~Lf@AF1k02@7B^d4yxQma%yKOC@@pp3&)QvS(;7=;nMt5qOxeiC-x%oriRl{OB7`Xcye_oWgERGNX_TXEO;5"
    b"1(!38aJ01-L3aeL;LUO9BEFy~=C%HeY>b?x>4a{aBVLjUF2uJPCe|0C?^@(<FktG;p8F{}oRh;<x91fTC^lUrP7Jpl*OiHyJm<w#"
    b"J9qe8WMTu=G{>N9GO+K*gTH|9wpLtLqTv57J4v!p1dB>uv)E3PprfmWt6k)bi#}V`l0a>DZ%w{gl9CQ#zL`P?S4mdfFhF~)w@CMK"
    b"n$Z(&rM-blP_s9MX~rqG$08{+JJMtA=9*?)E~%EC@>jjvGQ3=as;(d<je|x$tQ4CZM}dh;Dvm{_icLl|D6eTP?tqPX8d%oGvORm0"
    b"wYqb5Ixe-mxurI5?gspj(3_O`yOcJLMf#1@+=Iw{#~>6n3IlYY4cRmxW1{434LuQx=WadzfbdDg^jVV{Z^=SlLFi#hs1>tz9wyYf"
    b"_Y!PmA0T@Rli1YDXpOYnfrUzlBfK;-wY;UrhmZ*&)!jZm$%)>PXD*`<LK^-|TYmO}#ndp$zjFf3SbpIr)F`Jm(nok(I$eJz)EdqH"
    b";wPh#dXM=lLSKEPOCbKdoKqJC$(hJFpUu3mv?NsN8~;ZaqOjPtuHe3ZMX-iEG3_EEZ2|)2tBlRi+P&9+POB-er&Xa6;7&Y1^JU8f"
    b"ttFM%(kEo}x1dd*pf+b1)X>F*WqF3$y?{|*tW`eV=hl%Fed)WvR-5olI*k;c=p^IRkg*Y;x=M1%-}om=ev(F#EA(RgVVR=iVvo}@"
    b"q%2B~8~O{0P7W-23+9!D=4B1@jngXCq&Dw5URfSKX|-*GMRIZgW*iz)5GgjtX!AePp5!WT?Dat5msOtduCb>_%_S&$S`}h#(4&Mj"
    b"4sNVJG<q2T_!6O1`ng*KKVeqUQnF}37Zqt*&YTN3wq0jnFX;g7L6%<g%yG?ZHAY&{bOVoq{4WJBoRXjmHB&RSZJgQ_+Y9qJN!MWN"
    b">>yESgB?NRYY%w3nFu!-ZIca(0<<60sLVil75yHFwPOV8rdi8oLb=mj{q{~axFBJyNJeNrmdwJ{T^fnCC?V@uWFUCSA~^d&Z9CA5"
    b"%WmcO9z)6kcj=P9{NXZu2tNxS$of^_iTji_0t|ulO%MD?i@GVV%t{e*snJY(Q`-zsj8G&rynL;bL%TTMl&Y=E@)zp9L6eY<Z*t!!"
    b"ifHN?+7n96zb1hSph(h3Ik1#Za^ixbS(YX@Hcf+%v^PL^hG90wdgviw7ijLsmr1|<a}(n+Ex!4+R-o=6UmQCK-EBy90|@P6;g09?"
    b"7r@Qx6x@VUa5@fb%lGgfcD(0gfI)~K*dRHX@`B(gYl9`K9H_%0LW#}5QK|gpeT@hFon<3#z5{*)nP@}|9(;0SejIqY|540=o##Oh"
    b"#@3g1x?gNrZag~l%P#@#R~CxWa-U+BKv#e;t#RZk2;BW+x*LE$@}<fq(2@jjLVLAS{P^*3)Y|ex9W(llsgmDod<$@0RJ1=0`;Vv|"
    b"Qt+Oyz5PG0dZD8&5BW%ycd<3PZf?!sn>aV2r<e;z0+Nl!6R5An%Sf8N*+9gbcPbKBx4E_GMt@%iC{)2mEUPLX&akP>`+C%s+mQ*}"
    b"n0Jvb`S--Hc3(Y4J+bYRdL0FEmdz5S!+M8$3>nmMfeI;mKmvD_(-!Z~*HLuWn*oX7u4IEsR3d!bx<`OR5W-(i9cunqPn0Phsp_B+"
    b"w9?%*Y#z0AfqA4{zD5OX|0Y4z4A<GN(=~nuF2sInCSsC7Za);si)y(81X**=N_>D(BF})<*Nt8Vb<M4bb65;s@hzCf(>URk%$u+f"
    b"uPa?UM8H_L`@NZtY}Gpm|3xioecU2wbZG|UQdgrL@~u+A#h(>Zrciwx|H+%v$$&di*fSEpJ6Wh0U6o*ywx4jQZEUuRqc_7kKg~8?"
    b"Y+;!to&`LfYV~#b=lf23JHTOg7&aaM8mh}Z{P0361M*1zv}i%+#VhXJOFb#XJe1ljy0jna`#!ORYrz+A$=s(NRn3_Lo)v`R9pIP!"
    b"=hnSPy61Px=`HG+p0}vEyvZ|N(}!6gb|SqzCOhkylN|<ZQ=5ZSV5#z7pee34V(Sviz51I8f)02W5F8wi&B#za>ReT@PN<4@cl{kT"
    b"qaJ|U@IvFf14v33ReXTCH~O9jK^9mzdkPsa^Z2jfS8`yr4{b>36hLx*MdZ%UcXeFF+;_x;kB7}Z?P&&zT-Wn{D`5MnrnP?BAe(mH"
    b"IlCH-Bc%0R!&TuVaUF_sDtGIbRoLGf4V*qGQ{7d)dHVOdr+kIz?Y?2;ZV-Q$#D-CvvN2GvE&w>*fb1)i?C>FT#HAWQT^#`kunUIC"
    b"FiD||a6{`I^vF!>nw+v{zqxZwqAsxl7|0&l-62hB6xytnA%B;aYN<c`GkoU-nP^H(PmPV#$N#;U0~^=Fwj>}?I#Uwy6A3>{Q9skp"
    b"gWaKWAkut>^C@W@LPn{%s6=f9@op{0<a`sG9Ae^$Zc*lGR<wC6&#-saXEt(#ik_?wfnh61;obtHf00_BLRU5-quKH3kK1>espcV="
    b"?YBn}zeARMM0!1;Y8SQ9CTH<-F*pT~6$N2h0QcBcREW!Z%!}R;g&DMJ+_or$s|{k(u=9#{8E^&r@V}nK&Cg%=t`J`zHO_hn$GubO"
    b"Pyi?lrqk6~p=haV>U5vNiz<}d^F!VY5DR-|y7*@s$-+T-0B;i-qi1=2AaI}#4B5zNi+n{;1PqSBFo>EU1KRW&%AMO?j^l6@sW<DO"
    b"A91@hafoetk+NFy`BCUSr>)}eD<@Baxr2;hYJrE#`rtx|dLC+l)CGcRNl<Mhtvm@H=UK+Bcti(d8+8+Q56<l*)0DVSnwOB;4F^R+"
    b"<Ip#`D&1U}CqZ;;u2LAq_U%@qBFy{V<&k7<_g0F{?9M<`>7kxWjW3M^I3h^7XU)Iz0xG|vN@N6Vro7OogNfF=-R;5i>M~W?jyFA+"
    b"9J*$wU9S59s|*QlFuT>unpn}2D8?Csub^q~7d^|AWCe#GOFN6^;_`g-0tNIcIp{o<;QLA}OB~@YQX!Ii>X(r;=b(<1I&pUINvL&^"
    b"Z_cSW>mido8sJK&16463;h<JfA?ab`e5k(gDtOCgUow<K>;m7vobLj+t-|keuTA;e-YvRps!V2-b;5d`<?U3X`?M(u<YwBV@}Q(V"
    b"w<m=D^QYO9uOs7lS8pa@gCCgjR3~S)uulW5K{W2IY08(`c2Nx8Vi`r<w3buM-C}{}Ba4&C+`p9#>eowYDwaWg{VWOy;@%UeHN3MS"
    b"5Krbl><Ckp!^toG_&p{I=p{!s($(iPIB>{R&_)zkW;iRnvY}46c>T5{wi_L{X~CT<K|VH{mOUq4>JN5SJQg1GRr-oQnD1&Ih8U}P"
    b"5ZWRENcQ;Bu+3REio;f16YgFth3?{O5l=}s^UNAN-GW(_CvO>=%_~L^k@)r#xv6aj2Pwlv2=`+v)Tjg(d>VMf0}w%e#*=$F`3%lp"
    b"1cjBYnja8s@PAWoWdov;XzcGQ{WuBlx!s1xx2*v|Y;G`ocm(gK<V<*oDCb1_jq?@%!V7T|4xTQX#+YMNnIZ<s?bSDgs|hz$Gh(JX"
    b"#&!H!xTH@A4l>keaz(2nl+|p=+})h0Xx4<<#HGH7pzc?blQ)L?YSrq$U~uGg#-YV0^<B(Wc|RTwc|7DIW^@~~i*PO%ZGUOALkU-U"
    b"{;-cOWf<2gs!ujQ>o;mqwf6^4-LxktCyk)bsuzRFV6>MRZjZKHZsO$eep{kI1I;dntElAP6Z}{^fL-3NtyK0Mxk<dqAzBcrL*)P@"
    b"v@(f-&iO-h=yN{2bDFv~g(CH~W5pqY)V^j{$NSe;Q75;Vdx>z1vv`+~KCpl4{gdKnj&`hLU?m|*`&6_1IXJR2G4%J%Z4b?cr@2#Q"
    b"uOb5}&&F%l@}q{_G!4WLU0I^>Z@Bbv!dNs^8ck1{*JFbh9H$>^41P~xUkvaM46aR2oU3iJTUyD)I8Ok0CU$x=*hZ!-iQLlyUvmdH"
    b"M9wAw@HsD`{&dY+?rlBI;}wD?!2~Ze6F9jd;}})i?)_iIM<RlPqb6-(OOH(r!)%%*2DW)3e_r8oHQEjlw5!q~?vzn8oh@IbBfO(9"
    b"bn;{%8x4Mc|L{X6by=VZX#?0IvNnG*dR>fZi<}hN(U{j~=RB;!y9m34#T*w5RoZ;Dj(0iU$SftH>7(SMMO{k5_Txh>sSpUm7C>A+"
    b"=u#oFeGFs}n2Qhbm*M?dlZXO+k&Vb@RL-DYoZyZBETHK6U5|v*W;~HHgEM5JL<8`(-OgLs%$fV0oj~xrk5*|XuF}3esKxZt?^do$"
    b"8Bd%X))jC`C_yLMo>yBfiXP_ESIv(1f*X(?LVFGA<}Ivu3RTp&(>)cB)x_J>33-*Zu6?b}H0E^FtPYW(TdyUBxSLn$@Vu#Ee}v4Q"
    b"5CQ^Rw?S1tpM-qOZ%StfYf`$W^*m`JYa<u&{gwGy<-Tu+jcRZZ%;&p?QNggZW8$6)5dJ5(_3@;HMv3++Q+H2KwUXV#It|ZW!h{A~"
    b"DBof%|Jg5f<2;@vCdTbzFlc_Z1~2P_7!T9-xY0LU0EUIcwAHtPeNb<?!}GSk&iF$sIa6kJaU1P|@f41l*tj^LsCJ+*P!JdChz5f;"
    b"l1GNIKv;iT--V40seHrmSPOrBPmA#^#{^U-9s>P<$fY%KxOX-wOrxtsu^{qn9Ai{wl@g)_nZncV!zR=%bSxDZ0Ea0(jtdj(_QQ;^"
    b"63rPLyYSsn?^C$}%62X!myP@|HTA)yYtf!83QwqLb46B<I`GZIXn#HYVulFwef%<-JMvYGd#w2HyKLgW)d6jNxO0S1Lg%Ay-k#h;"
    b"OHkz=#EHM0<=<6xamq%*o*{G$i>89HOFnn;6Y`8;`$^2EE9RS|TY4%sa!1yBA7fCiPEdhk#lN%|IP=6lDv_v-bh=A#qV)g+M*N}<"
    b"b#Xc$j|n{EX8tJt{68C;{fw|&t{cGJfmKk3@!V&Lr%lbR0fBj39+ak`x`<jxT9h}jvfI8cHa2G>%}E+U{%_Nc_@J@|p=3EgrI?&l"
    b"s{B0A#wnXVMK}^XFcDdVU5;3j|DJ`7_omDf4)C(Be$^^bDgDG##_(Fo6fc}DgJI?D$r?%9{5{lefRK|y{g;EuwxAecR@m5!_kIjQ"
    b"-y?LlT5gv^A51B|-m!*lzTd8ISYxPrfF-!52I91TS54|SiaTg_i=w>@Si%Dq;z1layazdQG@xJ4(kouckL$@suahluJ2it;?^AaZ"
    b"^1x-#>;q?`UD-i8$JK-)%UlLy-;Q)&y4G_6f-YhqH?erY?Pi}ocX4|y@x9Roid4!Y6p0GV^*g<8*V*hhUQFw94O~B&5Ban?@9lO2"
    b"^+~44MSnpXXu6}Vc@^9Int_{J-%##T!9&0z#I}^NMwzy;$PrMRuv%kj_JGtqg6+x`<!3vnf*$w=sI6M_stV=IZZ(C11nnt-fdhU5"
    b"8z>J(J!_;91mRg_>{~bfzoTtO47t6P0BtKTEEVk@I;eN!mw1g7#8c2$qUzX&A7x7Vk|q2jAE!;|sR~D5Nm3%;OE2gQ*&tX_Hc|kZ"
    b"eepnlUz~?LmiuER@{5fL9mf#I+Ox1gW?tOjwiiKeo9@N93H?+Qf=mMV#JE##*q^^<t>SnRpv225AI4fMkW3pd+%R?QQuuHFYOl8K"
    b"r!^M1O(S1e5*un9Ifkq+h`<VQBIK|8Faj}quocRX_|S49^fRgWmt|j!H9GkRX}J1q9_xDHg>6(NFaHcSwL#;&5hAjtxj<nR@Dno#"
    b"QH<?H#b#V=&Y+@e(V{-W+}A>mN(2rIy5i{IpGR`4dHE@s$QmqyQ}bil*sDjN(PG52!DV&-c&P=y^V98?YQ6HWHdR*9M7uf@-R3np"
    b"OYWy|*;@-kVc<#`m($v35o`<@RrS1oaez*R5TFN~J`9OT&%T)SCVW+s;2%~5{V9hsVJP^L{l^H@7X$j>joTnG_2E`98WtEb<)JRX"
    b"@UtM7c+NJTV|bG*R)>&O7Eh*p!qz&<u1*PT!m{`7baTr{Tk48QXrTOW*rE?jpCmo}W38QGuMDZw;RYRXR{f_3((ihWS$AWG-beOD"
    b"NuBUYqRL6!BaB(H18a5HLWG{i6Z~4;4MH~><$yXH*%<}z4J0Knz95BM0^`-Es_zfb;CNsoX_?H>o5N7QL8ZdBnXP@}d(Qk>t-}>("
    b"NVpVQ%3wN`eW3&5nl%8CPB_^ec+UsX(3H7=sY}RTb7cLYTCRYA1=<Q=on6?w52lflSr#*^WKoD;Q?f`Up$oT)Buh<P`{5AsnmUV="
    b"wZ-jwyK9#yRG%(IE>);?B=^2l5fUAetpjHnwLmv-?HxB^Ij<2k^M4o@-ixlWM?DS5@UK(xV=onurq-+Q{;~KlZPLjZT7F|0?h1xx"
    b";eU$dL@llI$RpE494KztI#^QTy2xWkCZ5Qz44?@ya?t)QJ>)oE_+Bb1*ilYNh_Pe)Hq@brYLcy3Hr!|*QVP$JKX&KUVS0kB^*j9#"
    b"c_vWRyM3w>Wb%5RR4(#KnB8Y`lS|1H68L<N<73c>L-lQ2hleY(>}Nld2)~$aw4z~fhFvTgdc;55p#vug$7uk+3_+5$6xj5QYlROt"
    b"g98^tG^PdCi{`y-2ZJOhbJ{ouBBj@2MU{BBsfK9^wAjP3lA{E+IS)Zl>Vi%;RXdB<^_{M$GXP95v#7VPM^EAI&|3lr<I*+`Qq<#z"
    b"GEL(1(149t+_qZl@pA_OSu~5g1tR|vR{br6yOBi^TRhN#4>@r#m+T&!f!BdeTowpBeIS%HlE?RM0UP}AGFDwXnJ79y>bI;A;z=xX"
    b"e)^;!-J^0081MgNSiTy_LN#9i4WaKG|3ACg_?M-O2+u?{*F2Y)D#RfKX<{#+(G@!C^PnN}UWuZ3DI7hh>F@-KE;Bd(F1ShI_Z8ma"
    b"^!?BG7AEC4-~s-e{A)7+gNH0&vGeXRHby{^R^*$~;9tNjsF0?bwUE}SdY&j189G06TLOw)ntZRx$}ha)uSF~kLbud*jw=tV)ELEp"
    b"XX^$5^W-kgHRqyuL(IJHMJ1hnzQkVUb06ntgVu*aQ%sTNlvb(;Zx~#*!d|d3W!qcyo_OWNT9CYUZ^fQoUHMoc9MQ<B*gVR+uK~Ay"
    b"=tZ6r64&dK(ehE%1Ia3v_P7Ao@dOz$BoJen`iR9dqP;wX;w?(+6A*_Qj{RqSxjD`#c~#V}nxcJoI`NA;HO%*wvjyiq(Yj@G8f~T#"
    b"LLZo*+?WOmTq=^Qnti;W^dhhDmia#IGrN-&4WT!tuQdKvL{){lJP=boV3I9S=^yWHj5JZ1T6G>gs(GgSH8t(FAA_7OO*}x8N<+id"
    b"qKlYuZoeIt^(_*Rqc~7tb%A^1B>f766G~3g8w2$?GuM-r;RPVf+_;Z}-X!uup)tj%1hy$n#e?bU%*sv?kihJgg_z*<7<N7;{{x)e"
    b"QGE=2qzvF#MVr`zDKfbTk}F25o!d<Cw0@TgRcc+Y&<8>6`d1wEePhnBTuIb%xmVyU1>noQRChDB^@)uT7Vbgl5#d80R_jqsihDX-"
    b"lNdJfUl`PY;$L53WUscZXD~JjxWLV?G1?9HSASMc$eJ+Fm5#mDEw$KOe9E`L<Z`t}b(W}*@~M$6BXA8s7F!Xy{p>&3vC~mEN9<q#"
    b"k$s)WCPY@L{cAxfp>nZ&qPr&IpFln35>d9z!uZokM26t9A59dUhJQ3c+?Rg{+0lBZ03swdaEUTH#NP<&(Pteh3I83#D-Kpub`Yg_"
    b"$0e$i`IJqVS?wb({geRt3sA2vywgDzU%kHgCU3-l|9}`zW4Np@W>I@z$NMZy-;S+gxuV|zqKH2fpoK(lWq)iSI}DXZRuFpRrCYy$"
    b"0`p674HnxRIg6PXCUWPiNS?Pu2aRI=FQfHBjP?|PqPsuJ<$_ljeg16%CH+=7@l$IX>%#vviy6H0w^PQT{s<pbx0ESDRHJ{$sRC}("
    b"wZ;;LhyX4K=&B`AQ~*8~$)%e;)?mHepMz6wsJPU~7tU?K{26!Dr@FjIr4si-r+ao^igee2p$&4*vAeMzmAJP^abQ{qDvtYfuCOc#"
    b"U;;M1;9zk#Bw|}V1ucaBwH&<_MQmI%W9yltwKomI4RMo2jVrmr?@5WvV>io^P~Gj3zBa?hqN|t2CO5^j2Z16?t<tFUNV`@of+_aB"
    b"Jb3kLH-vj$`Q0(l2b+G9cnu57m!OOOH|%j)0Lb;EHbHvBU5A>NX4$^>wg*-=@GdIlHkZcC9-yk^RPTjVUz3SH-wlK_;%FeZ_W{X3"
    b"w5GQr9j+eF3vvxPV%t^#kcWk55M1GitVUjXO3}DJOgS$6(09Xnaw^-|TEq|2D@j=%^ip<Nd}@F`0fO6c4Zr&*Z#mxSd^kSFu_d}%"
    b"%)~U}<0H@A53piuPVXwko@^V1U3E-Rb47O6layRyZSp2Pyw<jp;BI`txe$VZ@yeFz<#%#bw#<sST+P-ZT^xHppkPqwU|Ujpn=itR"
    b"bn{{MoP{k#5*(B3r>(1>DW~0K-}4=AXLEx9jUJKZt_RP$Wg_trz1(U}cA%=s+}CQi%QC|SiwqHT#I<~%s2$%8AF4+6Q_vNz7+EhQ"
    b"^~pxUKZu~oGWDltd3uYqU^{cvL%Dj>&cSES%yf5-x<!A9Dq#QNu-g!TMOXbSFzjy(c&wc-EbW6`OP}x3&USip5<fX)A~%4&TV#Jy"
    b"U}<QML8WJ>5=L!!awo*De5)^)A~ouZrS60d*@UZ>106Gpi|LFKX>mS%>Q>%3dgZt!U@U=6EO+P9!wp%5ZN@LI!3Op(XyUM+P^U96"
    b"vK1I}gm7{txIuuAQJ4k5^_NL|kY{im(;_)fsHesk-!31(RY0@<Fly_F7IXl6YOB(XvWHHCc#UEnO0fO3s`dxM3_3A4<SO3P(}R7`"
    b"_i3XwmuDN3w+GmIP&{1$^q%XRYlAyI>X`Mqa0Ea-EejclzLMZz1(zlgf@nDYi6#cgi~{5GWFArYWqg#$srD-37yF!;T<cr91^slB"
    b"d4Hg1jkCA3{yT9teR>;LFwQp_Upflb8099q;jm;By*QOUqALT=w}G#?YwHm`E=y?rA%86xKI3Ha`y(8q+}A4($zvFP-bLpED!6+a"
    b"DTi6yUGet@tUH3<iCJgIjzj!V5(bKY6xx>a#W}sgMKz6Oy^xnW8FzY$y)rq2f#@?mhIQ6wE*Jn$7KqRGjJ|!8YwEEF%?IDE^vUv;"
    b"k=Z3GGy-IQ?b5rOI<DU~o;!G_2Qm%HqbvP4xhiVE73oCfyC$cmll`tUKZV~ay8Sq=KkD_}!W-bcv@O5%{gh$qpTdcXIp7hWpyAkl"
    b"el%-*Uo6Rdt@o!j&u*yMpEC3pmbjI=E<m*-&H}Gl6sY$$K--g7*k+mkhWE)#)knA7z_U)Oe5+Q#SdVprRBty*ijkA#$HrBU=0jIN"
    b"!hF9e{3n>kHZ^|0T-hqE!?zQ6oH6H)eF%>;sLh(r``mw)vqwi1z(>llMtk{#ysjGo8!knlYsp<`<<!fkLTgfatcBO-U1};;Tg)n7"
    b"zcf5SUs`7ZG~PA>*D|lYU4|lUo$fRuEI(rG4??fD7?Nxnhr&aWZEETlSHf?A@J~37P%!clP{P9OV%GHYsqWo*M_Y(IsO|>}#*&pK"
    b"Suq?~BE8wF9EPJ{5lIClA+JVzk*i?bdiy0ccw$$obKD~IQgiL-vdF%=cKW$27bI{YD_ww^YjVj@YAOW}zz@f@+pEM>Y6WG>xef|p"
    b"BRk3{HJQc2vs*pc`>0fRE-{LK2Epb&Rmw0s^<W~PQuo?aF~dXD_K^ns8f>CU?wd*4o}j^?-R6@ueiNk*wYrgDcl=jaKo|bpEW_Vn"
    b"{K*45=c4!*EK3%Eg;;*a*fZ9e@u|VjoB^3Us9e)CKtQE%Vvw7yEI2wMjGE`BXHylSSPjvxq%dF<<wg_2IR$%sMx|^IIeZeasB+36"
    b"#Lx{O93ekD=KdW;rg3^}yhnp6ye}6Sbzo-%St}(0{X2{fxU9MdsPeX_%O7(x<%E?z&%(%Dc=Vc?)B+os5BtMlizFv=5A4J;l>US2"
    b"3vu2-5U$D;f6yLg=F1_;Qk)fZ@cUa6TQ;{c<I^>LF73y<t8{56)p;v1z@g@r@4f2ZLKC`$L)U$0RYXPc1<Mr@V24L}X|O!#wknX$"
    b"Z4!-%)}&V+=aNW*u$dHeDl*wVX(df?p^lhSYn-0Qa$q6Fqace0qS0U45y`ofPJNs;7~CWFs+JsE0~D86nguQ!EXk7;jQvlg!JvTa"
    b"&OK8$uQC8VlOsxNnD@_FUUi&dM3?x|Stv>ZhaunRM=p}KTYPhXTEQF{ges~?DU&8gspd-G{1L`g?Ly;e?5|!Fq_3L!{sKf}_9(q+"
    b"1RQ>kZquH=YG1W*&ZY$w+6`16{ivH1rA=Q>9T=MrK!nu%c!XI;2_wtDov1T5IpJq?Pc|!mCh!_VAMZUH6QlN(o|pySn64_)ym}xb"
    b"v$|B7zNCji5yYUGN+?TcZ{wt0oATc;$U?d1S6Du}AT%kK5oX5)$R)n(e&Rt3*Uzuj<kBfqjKo;*fAWLfhT|8oQ4jRy-U{qZzT(3="
    b"K`HgFS-9<>!g=q?nGr)8+>!J9X!B>uuNlWX7i~;|aBtQ^;<nvR*-Tfl_^h@}dN;wIb;%t~?c~idxm1>#gld<fV*@Hts}{RU)uw?_"
    b"4;^rgsF}=81zW;uRVyp4gc@*#3IodW-}1Zjch%*o0f}&nEKOClB-Rl_iNjv!w`6?I?pQvLVWBmYJxng0MGJ}>hZe2{6clN;6o7^$"
    b"U=kl9F`OtZBa*=5F(OYSS`;ZeOb#86T*qTpsJ)nWBz*e@B2A1Z>#;#eL>%NE!Jl%kmBI|^luIfY#jDp}lo1y9qZ110)kGpjmnGp{"
    b"OhYN%d9CeaEjD-@0Gb#|1Auh<KrA(R>-bh2{TSIs{q4P>?qV5xWBATntfHM8OqR|;RW1F}bdoi9ZYM|I@{>SEUPlv}h4S5Z4{dT+"
    b"k`@fn*P#~C`&iwDRxa?b9oIv!7_<<r0Gys*`Tkx@;ODVV3CiOQxo@b$;&HH5ZYrs|1S4cS&isZv+Z{;`(hx~Zz*N@`WNexTb3IK?"
    b"w+gEv$>LgGEgB+LoqS+M>Ym@|uBO7CoS*DJe)^lm9@1FBj;TRfz9t6BF--)KGdh)2V*c)3AnF0E^E_uwu8*%za~(Dz{1!lp_A$4r"
    b"m4h`&#M9alhy^qoLsU=oIQ(d*oZ+JGvX5dnlw(>f9rMOI5`{xe3YCi^!JUWf4WlwJ7QcU)_dahp4<r~VfUytupvl#dwAZqp^)c=X"
    b"r%Sx<B|xerY!&S9DZw8+URMrqsN4}G9Qqv}A^+C(pEnkM){r|^P6l-z`{u}lO5l{!!cVGbU<Dp4KwcOcJ=6Sg&?)XOhqLtP(4)G;"
    b"Yfm^qxaK{9RvS&nSosAPT)4du!1Z|3E2F2d0W1T(ZN#||L%kq4V#D^HTP+n}8bF_fuE^C9>Sb}h=Th96QM)sP>||!3MBY>sV3rO<"
    b"T>bZ+eo*OPC$=T^=oKL+*n^|f99DXfxT)e$Gn0ncns?8)+Q@OAjSsB^>9n3|c9DR}Fn{>VYOM@6Uc>6yhS<R>^0|mcBO&V1T|iUr"
    b"8<syxU}I^=UAni(e}j=N_AZ>FYGXfA`<DeI=^Tb4Kr^%6BLT8nC7egm`#HuNnkUb05&_p(QXjkGS}EW{s}!A%Dgk%TTy1bf6+Z;6"
    b"*K}<ad{+~cu<gt(L8rm&%_30^f6+WrGZwXeIKpb(U&d$v4LYP6FbK+XFA)wQ69BhfTHs1%koKujDh9IeSlF=W)AjPV!jUrUYRi#s"
    b"ae&J>lgd7UlFg4BFWN7X;UE=PA$ECL;p+#knUVNd7uT~9sr9dAlm#p0E*cI>V`iz9=CpvM8RHDMVPbM}8OF7)3F6KPTEI#df)`SA"
    b"w6~pfTiMc6N99~<4}rWE19;tla_r{;{2bg>C-6rjos(}tk6S~g%*n9m+;5G%I=`ue&eac5!^Uxm`DQA{kPMm~PTv6>Vsn90zwKN;"
    b"#wOc$#b~>Jel9^(XeVfb>kKI6EHTqlMYlzf9C0BV2_s~(l@>)!7V`w83w(ghQx6Wg`F`vv(PGJ{0uK4KiIVF7xuCDu6W#kEPdJu2"
    b"_I)hI2mpx%+d%8!a^0x?SKb~mcl)3Kb#ZiT*kbwwXCPiN!!Q}#7X0)EF}Q}HiVfzD@Sf&WD?j^ek<itV9E;Ih*A40x2N2Rh_1EhV"
    b")iy@~Ax00?x2^|eWF1Rmz^C+$C-IJqi??Z9@m1e3Ep+MmgaL#1B|eaM%yC_F`@zI~%vjxwWwO<*p#lJRSrYa^TRZCKcOUI$W@^~e"
    b"_@`EKh(IVa+owxsa)S=%YOitKd@X9OW5%Ezw1yTwni|D1=WCI@iH$n)K_+RGKh9;3(PMpeI4fa1-$+gd(Ke2ZD4!&Cf);<75IpL%"
    b"BjOesbGo`Ths^h}iK$nUL8TlxdGSUh{RjDBZ~Mj`#h0U7MGF&yi;`H-(9Sew^eQgh;Ekalj~5|<?=DRw>z1+4@2&Fbjpaeb%NMDT"
    b"M4L}ZE!+IKF=<ic`OA)pR!1^zDm&}#3?H8;Bmtk5pX3t=9qZI45<Hr0CBue!9}DODwdEg;JEVZt+wH&9lfT6LPx?1TL)3@?TnCim"
    b">oRCIz2mDZZdy)izuH*b(3<3UdFsiWVG0K>gLS`}k@4yXXAb|Kq>81L>zCsLL>JZcmX2g=N}>Eh_dSCEwF7CfaGaJ}M1+vfQ(8NP"
    b"yaOBkGC06NXJ^jHr7__l{fi{GH<T&BOln&+hA%p|L?o54Y%s}VB?4G5|5+uf22^LXfKv9gwa6Nrsb7WDu3=5vGINPHH?U?oADEbq"
    b"jJv5tEQK2`#j&${AI-gG@d{8bX<Ll4=aR@_hfZFH%`AG6rg0&sp_T8dQ9>cX1fjAa{SS%vako*!%At5N_X}H~r=SoHQ(}I7GTP`9"
    b"7Kw)}_icjVyP!HMK)Gs-YHQ7nzj<gp2lYz|{)n#RU`0)EW~^vnm%6a7)1IOfKx66l@+LKew!xm^-!67NJB?jk!XYFV6&*<n#4w;g"
    b"bu!UEqC4VIKq$<ml7{Ddhraf6L06Z+<%$-SBR<D-HWFf2Rq`$^zN!sS-=K1a#tjbByLvw9K${wI3-&m{+%Q`gF`UO1AdoEPJ^Lhi"
    b"%D5&gvsaP+l+tRvv3AI{e`_IC6*8a2bWO((yLvRuDdaHSEbZk}zN_DJJwbS~^VLXUVWf~7gJ6tbp2iQOa-9N%X;rz50vckMhfoGT"
    b"V{_5{)8n)fVFwT?&K|T*=0DR-OjBJR;Li;pCE-C2Oj{d@fT|r$aShsTCy=gOk}Y9t`x49PWQzCai9w1=fKhK(21D|0E&^BtemF(p"
    b"zurfs+8UwLizNrp$P>FQJyZ_Y&d<C|^HSbD0u1>>zIr3KM{!BfQNUE*boS?LCiMxsYGe$KEO>g6MQ(G>e;KVVa|D<vNWodU?pI=+"
    b"hgQYO^ef2?9d(W&&}&6-$OWARE3hsb-0p4Jra)6}WSZ*j4og6zl2G}A4mR1It5rGS(P-Yjt?a~YzlNAOKB@;o#LZm`nP<giC<z*y"
    b"RGr_J4k3P~Z}Y|Q5ldynIE-^-JX3L((DAY#Dg7l;uB@ULBRVpM3~MKG@Em?nkiR!5*uBQ3mTXq2pF`Z5yi{F&Ka&YsYhc}UB#fUc"
    b"iK&w}+UU^9X+y5pYht&!rjUIa-0~ZW8W!jamL>*o+a`ZBR<TOsXP0d9s8EUaro=uS&!j>5n0LupQZ|60u!Lkv=4FsFIpW6rMwVCU"
    b"=TdIdv3AvKKb8p)cRZx}LC`uF)|Jq*9=Z>WD<};w;5$Uz-4A|iNm{nHZ101fUZhG|J)sBgW-xUe-c!>!f6BACQ&6NHgtn}cFknKs"
    b"PXA5Iv(Mp+m^Sb4E3|VbT)tE~$3-19vL(jE{wy%?RF(Kcj^Z#lt7<>oW-R7$+|iq=&lPy1Xe%di^t@Ujj5N*yI{Jt^djsp{NG6gY"
    b"4c2sC=BauP6C|})Q$0!kDLld?b)q(54O@k_cYwFDqPdA2MjToTi511{>t-Gc>OujUCmAYh+a1T@teYNQ!8hV1d~GwVKOl(anC~}y"
    b"%Cj&bw@hQ~Je9epv)zfJEWed+p}Mwj+Sr%NUvFQc&!7qA*JEpWO+eKKw^yopTSK22DmzA{PrSZ%`HlzJU12an{O;*8fUZ11jnzgx"
    b"lBE%!p$k;AT8(DZKjm*v8-Lm8Nm*vOzRV+lay(mgWx=sbsY$#@<U9Zf%=&(?&M8R}vXElZKNGR&foEyG<V1c=WFo$5D@`bd!N@Rp"
    b"ttM9E1w4}j00yeYPfu&O=};Vrs8uIY^!d`dH;Yk6$%v0%tQQlV>;mi`P3VOujknng5|Z-7YO08L7Ol^bWt4Yo%HI`icJ6B>TbMnT"
    b"By)yZ!%NQZ$R_hb!#m~8?oE0mY#5`c<7lT(*n7<xI1t(VxOl<o6!s=!1MTrt7q4N^j}p}V8qiusuC9@5b0@4g_ldw^OGq0Bxl}qS"
    b"We1E*3C!h%uG86U@PT7&9C%|piT``CNCz>W^fsor0$8w&1!7SHDmY!MqXfERlf)<Tuj(8BvpK*mX%I_V97j7fKPe?yTRg$sB29C$"
    b"xsBF)ERY!NPX}UB+>UyPtfe#aS#|&>&O2)HC<E_^?p|(`JX1W@oPugmP;If8nimvf9{>5VD|9Iy$=yB5Bamm$V?#i;hB5;yzJO68"
    b"X<@3Of<~-iyA2Y3$D;~~ii@$-!VioFghDYnvXI4!#2CdQ_3j}MSNn7KLX)@#xABY^5@B3cGal5AoZOsUAoqO>h5!D+mCH7<fdxi!"
    b"HT@^zsw)bu2ls63J$!12d4QQ`)9qM9g!?>J&aPd8_&*me6@3{T37~&JiB>g0L?ChMpYa6gk4E&?&9(I~1E}vJ=Jton(BX9p-}E^i"
    b"2sRL?K~>THe?L#-UjMi~(XlVvuJh=c5Gv(6_xN3fqkYmzD{q!W*T#`F-Fk3I!!%;fb|<45Qt7x(9p@^$(8^Mt5k_+L@eL1RyFFDz"
    b"nAU5gHtyvi3XA(84s9$B7Xo|qzVtcIK<%@09r@LLy_OAUF@a9NB1pU8zEj1swQsheAt8<e%ZR4JZ5h<Ufa~*_lYBvL&^n^%R#j{d"
    b"=<)eHb6a#7ZmO=C1<W_Q=H-f{C@-ZT{>LEJc4G>^V!sRge*mYJ68>2U@9-Z}{xE*_ek$`ZauhKgX;qtcxsu61p)w4`Wn`7Fpeiek"
    b"fn}7bJqCGq=L@{DbNmLf%qr=$_c6t<xihn$nXuHkV&u18JY_i+4q{L5|HKf``jVx>Qb5qey`ad-h`)bB%|;!rZogADBKA82_Uq=2"
    b"d|V`jEnY+#K<RcE=(0QxW3=#|GNGjO8FgI#_zA%yXB3kpDLEWIK`Qz+wo_kC+tllzJ>&FB-9avUsa#+7J~Ca6v~~{ULqq^<S=NuW"
    b"`TrP=<md4{<a1(UKX}P@=t%gSE8)@9e8gO`XfW*@ddy2F^0BjVV-rou$S3Rb14hJQ@v|cyf)fiuCag5g6B0E)ptzh4kW{99jVgWN"
    b";$|Y?6mXTW<nw7Cr)j@jxU{1F$PzV-3emd;0`=K-!RmP}7NL9qK>^<$K08X1e%6KFrKN5>6>J#&j?;ws^`!y4_c00Rq9y_*kDvtx"
    b"&COvXgwdO$jTEk%lC;f6@oBd$28#yFn34~jjJiwKj{@GX%n?>}PmHSQ+?~=C3xKThVURX{b(Lgf3idX=Ry(tPD@XwLH!01q6ke=s"
    b"g)$PchUf+&P#znEDCPCWHHCTN?u;Au#-g01jX^(y1DH)<ULO-ut)rITZv6%J1`Y`*P=s;^5#Zq4wIkA6H6NHlveC$$(fA!Iq_HPN"
    b"PO}TiSAR^Ui$7abW*yCxTQSIcC$Spcx5KRw^y87z+HA;L#&-WKjRmug{9*$I%B0nZ=$s$)prYYV+iJeIc*R=uwc_T##$V$u29ssX"
    b"3Q143jo!0zbf)KyrS^Tg&-csRE(7aHPKnb^W%^<92C5Hp_U0Xx<_S~Tc=SDWe>wongkfj6yX~z%v4PZSx+G|G6C@*4zcyzCN(>1<"
    b"STI)JZ@)!lelpp~GPo>3IkrL60KVd4kl8hpNThR``vpj0!ELiI&0px)DuQTp4g@DY80$1H6Kq=jgo>!a7p*U_dW4rkRYSKpkH3T1"
    b"nyNXvKUtf1k~>z?w~S*O0nwqYPzDb0-xI&$Z#-`OtfO*{)7w;1(wA95jDhUS)OVUHXSc7m@e%jFcuPTE*U7y)-sK`FCXtcim!ID$"
    b"r&Ac>FXFT#{p@BR`-qYjn=()1{nj5AV|Jk2{@5{<o=)_+-!7Y!qS!dA7q)?v4&qgF=iTJGyhEkM`!m#3!pO9yeGLV5E4zC6b$riH"
    b"tm8PPryP%WRTjf91ys}Jg2I@rq@5}b4p+##Q;?ANOk|VD4L|7LIomQU;94lqlWMZjSZx_w<)JYvdd5G$AhUEGO8EPtOlcSGq#fO#"
    b"oL@tL&qJ9H@~T?M`XR5#A8kpRYt;%UJj*nc6ffnD@oan|+#puSZP=idLq#QwY@^Dp)yS+7NnXpvU$GJC9YofuF@#mudlahR>WLj`"
    b"y&|WGC4}}vqpdpz_{xGgX^k#6{>48o1bJ({g=mgn49^hUrde0hyh-qI`jX;_hH~=<sZkh`R$U=}3TLR>hQIBe@f7Me#vuaTGYA@n"
    b"Ow48{vi2OH#Os*1fGi@2Mm09)+gOe&bJ_<#oZb;yINj(vYTBG>jWkTZI%aybf)L^k-ri+&MFJ&)$G9R$K3Enk4LVJ$3*;@vmYxi#"
    b"rP0VZS`n{hP)f+Zy0_8_eRr<-!Bra1_m9HBXN4byVv(Gc>uA&+zco_DL~EnR)Dh?r)>}5B%*-c#Y*v)E?wSNJF`<;%)JbCndLO5r"
    b"DNw95woBtcb3b*+r9Omyg;lhX<nUVvU?p#HTl)ec->G*ORiYv{DpiUFcx9n*S;KX<<-8z0hzINksIrK80sBKHUm!EwkuW|$xI6PH"
    b"LpMRFe9#07_}`OIOO*7pX$JR#6;FDg3rBgc&>$xK8H6w%y=v9pAEgqePep`RxUcSKxdB%bwqBwA&ST~3JmrS<lDh_T`nl3$WG9an"
    b"maGl_%jKF#V;1mOCDc_zMm_hCzX2M=9doGOJDJFEpu!S-DtHz67~6RwIp48~bLT%UOvgDlo?se45u=!Lo5iXNsdaKETno0!sFVEE"
    b"AXDg_%#Mt(G{4P?A-bv{2vA%SdQYlS)}p8>1-)Qo;Im$Vt8M8JowgRNWb69}umtqrt^FYsnwCq6vC(;7_^;k*8YP44%0}#tPZZwX"
    b"4EDgz5`Kctjy#qQt~+-Ao<0ZxmHtn?*E&r*xaeQ46%oQ|+SA|uSrgIrw{xb6x3-KuRdUt*BdX!8S(I-$?6AOlwb)viKh0oAW**PL"
    b">}MNddd`qBDcRgZl&e}5>pGkW*uZeY5vp66)sNum-p(@7{gLE#R(AOpm|$fJvAK~oIqIaxpH8|CGq!R2E!_O&fLb)2o)vm1i5KER"
    b"YJCqAUM79+=!`zAdXTlSTor;i%&1^xE~a-KWMiYEl<wOC_MQc$nH}#Va9b1Ta1`<Y65*E;AU4nTSHXhx5k`@WDpZgK(O9<~Lb{q)"
    b"EJLI*xDzEXY*#IvolRFPKAt>vs%HrXU3HHXbYogM^QV&9_63|=4aPTZEHkyzinQ*gDSa`AetBM4q)SE}6>~ISb^@&&lDU5ta|XSN"
    b"m4^SdYb%|IMg!ItnD@#$%5i@jHz#w7oZa)(nMT}|h;?E>5+IOlGx?`~O3`VVsG8E{oOHiT;OIrMgRtz@d+7D*xcgV-+ujjP>yIAI"
    b"uM&wqQ!4x>e7capiKw(SqkvaOnz$1ESHns}m@nnsGj%G|$B{p`Lq9!*Zeamkx+}AdO_ol<uFW2TLQQ89i^?nyByN;3{51)7I>Hy3"
    b"{~$)<4YY^ezNUW1=eQf(%KBQW>a0QL>G!R8s~pufQ|-ZZA@doKeqpE@f;3>$fs}<e@oH2jPX4A<HFJ-;bTcEqC^cgHe;&rwj=HHY"
    b"oIY#5FudD9@M{aH(sCjU9N@cs9E5Lx@ErA`H(2Qbj+q;ut9rt8)8<*PiO3I;XOI*8@Gm-_o~*{&1yuWbp@YN((%njI!dV$MnYJ{s"
    b"-Jx0;$Q<PP=yu0<O=YjYZGS{mr`;AWw(HR5U}C*(=laQgpyS{GftYd9w-ry^aY0}0NuC6ni(j@TJrtJt{Fz_t``=&1u`-*2N${n_"
    b"{px0f?LUmmUx(SrsUsbuB~$YMy=CQCONMum13BM6LS6TmiY&}xMGlW1=5r%PHQNlq%|&D)*yg6Uzg6Vo96m1v*uB^&-}-Y<H+WE?"
    b"W-rwDl|c3QG8IS}a^9^=c&cH^J^KLdP|k#V)A?wWD<fMvxkY8e*O!vyyt4~pFhP-+ZG`4BO!W1G-J)}(8hs)+e|j|81&F~0j|>3j"
    b"G>~hw?M_y0T9@C$XvXO`6E<9^$&D7l3PH}l5g13XMO6z8AtNl?L_NVLN>GNSg|qS57t&zw<IGEB0l*OVU|xMeVq?^Gzk^O15XlZ<"
    b"tE(R7Q87uukE?RdB`Au^g1nDS!KUYsS`|P=Eh>NroG0p!E2{&~^Cv&<0y@X%hA~-lg=gn}gO5!z;*zU(<6fS&t`8V4SyU2`Cs~Y4"
    b"JKASj=3dEns;QKaifnliA^UCO%=q7igICn-NTp^Ute3x7!gZymKuQ}%&M7l|C)(c;N40sDJ8dztT*wr<De2)qxwVM}+Xl&~du_~*"
    b"Ds-jNFBMWVkKXu9S81>HEwy%90vJ4{zbiyPt$$=ky7-m7MaWrtpH5uqK3VN~f5K(Wx#=aKyTN|Vz3+;rJt>n~wjl6FI0#$Rva;c6"
    b"TRY@i*lTA`eV<@*BatOZf?uR<=<vQ}U^45Dtij<Sz_Lyn9z$uprUEl{^s}^OMSiImEQ?K2iKChP7kk>;ULbR07ANOCD){{MEm6Cn"
    b"y>08*5$YT)r!DDa=ErB=VEU(<x6iJZsr&gfMTY<SCL(Q{$&HyykLc*>QDb}FpWYubXNy~VUqP(j(bpXZ2epX_t+069L-T}H{TFcm"
    b")k#~BQA&e1Z)4LQ`$fxDW#-N|T`AphCC;G%iy>-I7K&@w<=x2lF1>ps!Ya{8bj+VA{C`S<U6oYIu0bUEAiJ@~TNz*4@|eb@(?`&k"
    b"ls*wE_|jE|Yi!Hd{}6A;Hw}huLZgOW|F-Pj!T$#@x=#H9l+1%<uS@B5z69{9f`ang#PtC`Q3U3II2Dn#Zp^(XeeP9bG%8)=MSD>="
    b"_trSx#Mzs~F9fNxDnWPzdaq+}_&SU1Au<by;YjhqMc(FL`mQ<3sHRq`YD+|HxVjzu9BP${XL52|<TXLd5~R`hdbRa~o}=t(gap+!"
    b"KB|Dj)g;NwA&lMB{dBhSn9}y54NYreMA4w*id1T%F*+8-T|z-ugau|1#>v~H5zs-5h#>?rh+j14d*o!;O{K#!DSdYXG3gshD=2Z1"
    b"_60INcKZbYToG7y251yT63uV(CjlT;S*GVXZ~dONfg}NRpT4)HF9%+8XsKqx0?+EL#N+AAsBf%&K&KQh+=XF5`N@H4Y8JG*lTQ|E"
    b"=nl4Fp=TVmY(xr*(c}oZkwqca4G1#ctD9fT9<CMor@Xlb(<iY^E$7jjM!HE(N|VCHYAjJb`>U<sIzMFV951r(QL=?GCRk`+&3{nj"
    b"dX5qzt1Sk-2bn+-SVMDwD8a6(h}X`~tVJ1R_(-bSoX6bdJRhSXhg_z!{o!F3xAC$_`<4OmbyeXcQy=b%-1rszO!%);$*PIN6f|AU"
    b"6uFrv8v+qN@~3Exn={;~if9GL6MM>L@oT<bH*qM0*Nvp+|4%1ijXxYIq|1!Ptbjf@;J_OO=eGANZ}Z2+s#E7&#a<q`)0y1K9WK|{"
    b"vgPnzS^PGjO4P@xnwc_V{?bcXu6vtL{y_~VdwKj|I%2H0d5ht@@FEQhyu!Xm5APW9kl4d>#U&*rY;Y0I=K1_xULQ(Cowxm)fnZhb"
    b"Xa=PwK-3h6dzUZYN09P^e8}uXQH@#ae}UL)q5JJOlMY9(U-QC;!Bs8ZM-mgJjchV%^xs^Qg>iA0;7SdRLlT!RRvI72fsboeodDlF"
    b"zV`8d8KL*Fw$SV+9g1)Z6?ht6HqL%<evF^2KPOeoR^GEJzYizt6nJ&!%b&qKEroV19PB>Ybz2|9Sk+ASp^~hAA*W>FuA`w+Tzde>"
    b"npEY4K@x$Suc+;}eq`<(T+y9YbnO^S>?gzcjJ5}st0%Y`ECw~kweM@a|A%pknCN}AYywFKcD?UHKV3AQ$VGPOymyU+9n`%+qq1{Q"
    b"@d`eBqUMI#ZuuR$lyk$~R|(Yy#d)Jx0m_A-<I>@6q(43s{z3W+X=z{QjtiU}dXTN2mlJ8*X)Lp89t_M>UVgNRY1V+>-S?oaGQwVf"
    b"^t95>Y_$6g5>~pbP;0*SsA(SXZF)k8vjfXK8yWD^cgu@ZU)|Yih@4!NOVNczVU>2JL=OhoPye9q7~7rqFx2TuS+*{3DsI|_hHG7T"
    b"FgiP_(nu30P0<E)=IHI2<KphiUh}!j5{`S_*qBFLd*2ZG@Y)Bozx>NR5GU2rdjDs_aN~Oqp}VimJ4dLM&R|F!7w`C2Aqk|)<sZMh"
    b"!vJ(|_@}RNjiN#%f7-}dyT9f9xutUCbM-vGbyGd$lN8&W4f4uEXpb_U9V|9s>dl`w<d?{Ocqd!~#Gkf_BbJ@@11}O{21^@vBU|4|"
    b"&AsJ6yALeYGq=Dq6&@06s1D=eVZ(+ME2m{dgzy;q4u53=9lhw19y#=Xhr_#=${z0B%6<53Dj!%jC8hDvnOY^I*>IcZ%Fz+v_^4N^"
    b"I;%g5aTDWND-YOpd1fp<rW<M1-U_*Uc7&}XAS?I*goWcwrch{W4brnF%%62Ia&!L~t8(oWJAa`w{03plhC0|5<g5}7LrM{*J^FpJ"
    b"<QxVvf^-C8D1DVnkU9NZ`-+(>xy26n1t{^8m~CSij?aF=+YjsdIFB>)pE$JcEgO^HM)!`VuSPN#FZjw$)++D7%N-&%y?U?Jm5kdf"
    b"M3hYw&QbL%HBk}uW-7GLGF7zoO*U?XKP0P~%WvDw56LCTTn=c~gM_GkN|-W_VyD1;b0ysri>0QVJto~;Z~X~>HwF(DY&Si{aiX^B"
    b"Vn}_Z|NP0CXKTTfR7p1Pno-diW~S7gy1%QuyKu1oOo}>?2mw1k{sW<Y<D7~VW}VhG;9cij_q$oHBdLXO-J`;j_RSFS^hQ64wVzaH"
    b"m#Mby*-nQ1@QvE381s7~T)Suk>`t1S;`OwqIC80(*kHTuM!!tKyFpQ+aYkfsgXmHeh=m1LB}XZ>4B9!TEUefT9D(qHGNy^&8tT&0"
    b"8Oze(?g%{ysKr3-P5Pf8`Ap6SCL=IF)><bLWasM)%G=F1C7O>rlCX-K$YMm;HESVwU1uv<RI8!R34b!oXdtffKJc=i^AV<&f1=H)"
    b"cIa9HocX^DbG;WEY}lFRa4PSZ>aWOt$NlrI>g5D6XVDNFWFtUs(uW73K_!y4XM;?>%UvqM;2p<v_M@-(x!k^i@jx+5ytn8BcIk1V"
    b"QGf)=CDTg%io!6fM{16$iLcbMhe+t7YW*b~)LvXk&i>prnTT^=m}Q{0Lp4eDqXju~qzH?!Q|rOY$kC4Q0B5yvM2SzOo|!UEk2s%f"
    b"$W~vR6F7zH*G;M;e7)W9ZEJAmT43s!<ZtJlJ*L)Oy`0+XFo=oaC8wqLBsG`(Y)*`YDsmS>rO>XdsU~aEPF-aLi)8Aqc*{t86dw9d"
    b"U`YbFp{e$S&bdlBM|oib6#Bmg4JQ}sW9@FS9C*ZR(aSJNV2CDw;W{L$v`taTq)#+qohJ$oQ|QN?BgCpu5Dgof+<6je$4qy1-3?Y+"
    b"oIY#l+OD!1d6p-yrI=#tUiAIT#$jH}mhit=I2|uAd)u3urOi28PhO?z9O-PO?igOVs>{GtILex6{B)fuXEMcX))AGMbOlAfc<kd0"
    b"!nTCy9rIJ0QtzIRRpG7c%~yOThfLALl2&$>ncRKz2;S7B>(Uywc(P&9+e9t*x#HBcOAutSRnrZsX&8E=y=&k!uCp|(EI35O*YX&t"
    b"OvZe>`*1|0l+hxrM9Da7KSMd4JT>?<I;PiyW@qj|xUicH2+nItbdb<`1)(RE5GUPe5W+Q%<&Fgzy2a@$z_m|WzN>%4KlXSxd0_&G"
    b"1iP9gKz1D9h9Bu*+ZzSH0%==IF>VH)Jm*B?$JjG(?ukhLv<Qo7Xn{!SsBonoa9)GOkE400EoDhmgw?pqkq4Yb%t=_2GWE9!&!{-A"
    b"2ATYkVo^gXA&~@;@C4QcpOE&9gYi{Sq~pSG9(AP9^9JNKjHcJ~`idB{H5XXe9GA7GmvrIU6b4e!>LNcxpiYp<K!k=D#RxkdZX8Vk"
    b"TkH}d8Q&k^iYI_`ewGO51cXk2re&38ZYgt%7HuJfvE=)RPo>?Fa&q$R3J|ve%93bV7Sa(&WH{vdGlTxC(#Anb6~ij?_6zUwfsKp#"
    b"V+cBc@_Q#C$L2VGhX^7NSaJ!k8YtrN2|6ZMcB7psMULaNtRTxO2Xo_TbnhtBh^mkm12Z|%Y;cw+f7AD0H$;SM$<9~3L{N2iNas&j"
    b"Sc2E8Mg47d0YVGhJ8M<Rl)y+{w|bK2A$S_5RV~P$xP4MN+?9;ZOqjT6AN{M}7`9(hW9YFaez%?En-C9`&=-{Go*<&$(UniJe=Yjp"
    b"LO{rU=Kq%$wK#Q(K24VP#=%KvY`r^NgIzTO@l6PHPRW3Fc>+~f$+Yi%XNp{pIN>|;*51xN>e$z;>pSd`<`=pl|7UYr+HOey8Zv*g"
    b"+w7p}-+Y@1%JdLvOa<y#mJ8*7`raU0Hx_{u`k~<G93=Pl&OiWMIplQ3K7C>VwyA>`a^i|_2OP<)I&pu(d7B}F#$0As8u>z#eBTlQ"
    b"6VYxs^_l(mNLRpW2SNpo$<;t}A3WRx<)Dic>h?7%{7q)7%kn2?<eVvFjz1yfh@o1E0Fcp=8*n=1iDg^<86YW?dR-Rz=&6FLUaL1v"
    b"g2)g<)4ZAaLqxv$ahXy+Om>3db=~HETj;Le{&=UBLWQ!;tRs1@bH03&1H>)H7U7Bp=7U*>R+!A9^fe9|o%fQkq&>}AuMgod-~+F+"
    b"*^nl(Q+%pf^}r57c@s@xp`HO$ayC6D6rPV!OoU|poFsB8apS6V3T^4r44_nwn4084bQ9r)32!&~<dM7br1)L15!iwzfh4>M>n+Ct"
    b"yfOyRCxwnl5pw(%KaKOB-sY`rQQTT}y-07Igv%-1>Riyv|1CKIv$C7&{)m#ZT3KdGo8JClur|_PY`VzBWs~p^KmBPi<f2POmRV`@"
    b"8dDb1lQE53?9+|KFg?~HyY9fE@bUnp#ZR_9*$|qP4-_J~4J2R;jfUX>7jW@fFKNBtvJmC)v@uywzhf)`W(^ULz;mfkAa<l;7}|5`"
    b"qkP}9oh$A*`2s_pygv-5HZ54oUq#eSfNfX+1^<oa6qpG2GoGZU{L0huj`rv|)(gN5PGTkny-)17_NH~n&r(>Sk4v465)cY#LyE<T"
    b"XIK|&8&ue72n&Vrf^ANB2mxNkyxTzNO;iS^2vm-oIkA?Zgh}!$-EDdNJuJ;WBxQ~Wu-YV46|o^d7p<w*e7@JH>{F@nY+)IEdY%EM"
    b"&KfCl4BUweqE!aSg8=k3JNPgAUrI)MI&f6cdtU2;16c)$kw@DeY}Vp{4mdrBsGn8O>mj|p>5{fGtY2AAoB`*pWwp4l&5cAjRQ6GU"
    b"mUPt&G$H;XtznMP0<x(!iJ03r4gN<buhU=TEc~5TkMkNw2|#=|p#8yx*kPwE<+UiN*O%Aps?NC})Yv!O7RyEOx!9C6-uR!oHZRCL"
    b"mbHO*J={Vt4cTi;Y4+bAByU&j(<SlhK2o4Ss8dGreu1m^tm;T|>-;kp6ik<;bFC8J$5`iMNc3veY@~#v3dN=iwVw{H;}b-uW_gyC"
    b"@nLSJBwg{{ZpLxQ%o#P-8MZ9(_}p~ym&nN)!u8_Iwz1Z$PDM*6xmlitNX=sYTL!^VI#T1<*$U%+agT6>KywZ=UiQ+MbI`?jHGI!n"
    b")q8NY=W^8=YM@e66Fh8kG4yp16(?@+JN(iUE<c5C#8)HVGC7y<tNpn1se3t?z0L7D>K1!iGVOzlmj&M}lYOzwc=|ycyBpq=ou(Bw"
    b"hEIv(KguuBhc#~EP@yOBU2U97M8FTRH=8uvz7ALt%?UkYHK_pIpg|q`mERNAh0!A`iynGE$u~#g1eMAO9LGw}a!9vICiU*!O^+H$"
    b"@tQV)|J(Dr^{D^1G+P1UM@q?>WyN>9SMlk`;qv`-D0HjRR?sZU2R5RcBbHkIXLX_lg2<2^#3|3R!xFn`#vP)y4BO2(V>D3|15rv1"
    b"3sIM$$+`@VmFQSuUc*M%Pko*S2ZR)SL-o4QGup$#&7{a!w?n~iHbf9w1<aj7z|5V*M`fxVu}2;dDO*FwO}^A$io$r@OTMQis>rX`"
    b"@FJEof?1f*g8l$7J?&<5LoFeKW*hx`aYHj1>j7nvh;R61tueb24@pIUOg|ritC>;xWmjAW|7~)lQVC?=_;CPp?FqAZ@8=$+_l{<I"
    b"1z{u#25V&jW>#Z^-V;Yo>C1j*bAOSLhOsh0ql4?htep-*v1fcf?Bc^YD_f!1NPswMq<JVm$Wm!UbB!@(y$4|Eay&^S-aipUII6W9"
    b"!V|yhB(lpRRJ#QL>vPqWsa9fIXpC4&yXBk$ZwG|cbJ$YvR4%U!yfvSB^JKYar%K-!oISM4t^Swp+h9L6adNsRe3VnAL||e}{u9!#"
    b"L78wvHq)<JdnF%^42z->q%ANLgAHs(l80Cl4_dzF!)3@0+c%#!vxUq~d(|yILW}<7HL0%3+UnCqB<wH{B^VE?QTc974XG~+4X3@4"
    b"#n=+))Tf@=#$SR@C&EISh|l}XTox-nqPu^y_spOf@Tlsd;7l!uq+J0Hvtd7b328ER0)cmDEhGZkpIDJJ9Bzpk@!Qm$L$19$Id6VO"
    b"nGTpiB+Bo?9tLIGrnAT9B-xla?Hvu<28@OP4+gF1+xiEN+`4=Dj!&i}s07eo*XLN;=g00-t@050oSo{U*msEv64dDg24?A<80QGu"
    b"p^-RP=_bjMDUPiRntonJ=CB(H*LF9yYZHx5lO(DqVVJrFmhik`q4jLW(B63i#Xo<egy+c}J#=q7H=Oeb7L4H+{?M)^5I=#i7vU?U"
    b"mS`IK&Z{Yzdrlsmf08ULp!zt%>AuG0GYK&1xcfOM7oh_Z?2auXK-A6v4%60N3Ty(WrU93p7MN1H$uluhHeccf8ben20AlWryUzP{"
    b"_isOu?fv_zNxHW4Xk|MYw=B(#q6gDR#1ib@_OgTa6GvA~OGALmMTnBmXRNFJpCRFIO;fDCaaIUCt-?E)^7iHCm{WI^NNRNNVnfU7"
    b"w<)W`$I~ln42GIgHlXh^Y`u9O`}JLh=dOv~#I+CaYo=E|r3PR8G6N(P=5s^^Ba^X3vI(#eV?hVB7z`&3K^ukW=QM>>bdgn!@qGvF"
    b"F&CZe1yik2VYsE;5Pkn-hX31+7-j}$s_cf!ks8G&GngeG{j(BAL}w`7&a1S(*m3v#Fo`rpPn3yfWzbPcb{QrZa1iT;hJ4SjRp*P2"
    b"D0oA+BZ$=7*T@(NjYq|K;vW!CdG3V~F{Pvgx2%@>BYZgJ|CEb!3DIlpC{DC(zt6ER?p}Sp!CbRf6DPzo$EHWP33`b09fe{J5vXZY"
    b"G}^(ySZY#x#9Bu#aC4s6dNe#S-Zt&Fv+QXD3$CWx%`o0&+ksF>8Vs~t{h@G0U$wWoN8FGeR=aIyFu5E@w0SSxf1gr6wiv;UPR9{u"
    b"#F~wmli@6O{c=N0FkZ#lmDDwSS%?6DI}LKRRI4cEMR4=JugOI{^c^7TCxr1&FW8ryoK><AD3T)<LKz^weB<6(y5}FB8&1G(0n4qx"
    b"o=cUR{ro3;)md3__tN4vwso7Jg73rmB-#a>$ac4#U7u@4UZg}s6_l@fH=J^pcwX!$ilo--=+4TS#$es7*c_Dz(<>^iW#PB`gNiDE"
    b"2E9pr^6mauzFDd`4d<0RdP5x^cDt?lTbD_7Sia>0^}sZt%#aJ3pkMGXdP^+xiV`foNU;zU2C?Uv6}>$JSV(bcOFEOSUmnk2;09bR"
    b"rR$H;nlv5+O}dt5M;w(`FStYvj1wvQYEOy>xJrmjOnzjkamer2I|TE)a<q_x$OL}XBS@UY6U|zCF=(JdOH+{<t|0cTR13@Rmx@I_"
    b"AJs#6U{&4bKSf7;MT~S|$_nFy?@QC%5~j+RrD@K_3}O32YUYC6Nk5-Sq1q#~c1g%^r@JM!AE#*n#t6=&m$vL!Ldw)=dH8Vfx1dJe"
    b"&&AWtJgxaCFe{38;_G*Rvrxr9Dyhyjo5GIB8J*_;4G$2kM1IOc?pzVTk%dtwlU<C_uDe~>3By#XQB2N|%b?nA<kGNU0c7q_?VYru"
    b"D!GNQ;$|yj)Mj(}T1D+EN3BUT>b_rEgMsVyx0ji=2q@272mk0%d7!6yVkEo@-XKodktOIA`r}ptRiPAE=CqVaJjX|j^Eo)X9-8c!"
    b"Eh2;vi%(0lqf|W8Dwh4qA_k;FRx()wf;dmGnJJlVmk0$MIaWX3zoYIxea9A~&l6+3Of|Wvvl2|#yU0)3{a=hLLC(vro)1<!T1nLp"
    b"xuiNOelx@Cg&fZm=mG%K?ySQLJq5YuFRF>GlfS*sAs?TIxSq^Ql1<}+gCa9!hH96PiSSOr)C)}h{1@352~@XmZ%T}5pgs5iM}Q!e"
    b"u$z1RcnA!*0AIH_zVj8p3Pzn3SFV1BqKdrPseAs?&jm&4))_UkMyn2Y`1LWEWA)U>&zL$-gXw=yGlU-^0r<pQrBfuy;=cdxy1-?K"
    b"N@d%C{N28@H(6#kQvcl^X6A$eLjV!7Sai&hXUmk8#{oi&!HGlVEz!88_wnu^#C+%)M<<pb=o8PwC%><iijTW?N@P7}<j|^Kz+DTA"
    b"F9>5q^B!+-f~2I@0YD5%LuUH=y9Mx_%W7LyAtACa%31yj0`zi)x-<QeF<uZ+<C}U@Nf@Z}99-f~7w!sPLv-(!-)b8+A698<hJV7`"
    b"7}N}!GOS*<@X(~eBwiOa2=kR^^pCBI+8Zt;TnWNdR=2ntyxFQ=CjlvxMi}b7pD}j7ma^-V$L%hvT?;sS)93Bcw`XU)x++>AFG^y&"
    b"Z>f{e7rZf}vWmtM^7t5>@7?P;B0W9{N&tZoDb$sA)N5)SqTDF=T6PhqO8+@LkkEYq+C#?YXyf!P1ErmO`?Pb$MIW+L2t?PCc?V~H"
    b"nx^$;(hf7fP7QP_Y(~G(J~P5bIkNBWV3HtyzkHf`x`~)F(X{3LSx>5win&LQan&*oQG9}jJ1WlG>+WbV#L3c+N^RKy=<(z|E6!{l"
    b"k&Og-ag(E-MYfH4c&z=0^G6QD@zf`@R*;~|#Gh??!!Apk@9Wocw5p6Kt)y@8HB@b8w&U))t6hqbQ`o}F9Q9oj*LB~?({xjS64Z@a"
    b"Uz!{;&=pH7*$V@ykUG)SSzPA54fQqxr_F={20~9H=Y@s_+{Jk)fOAmwuw!V}%oYqtHc7?<!cC<z1?_l@tbp`+T(Vi5^&?EMTaDUR"
    b"yMeG~eq(d8C$`H}wdvXTM%)AKBetXi?`SF*!hp91mHe`1hBf&)f43Z-dHL27b2(^CLhb8yx~>f!W)G6boHxLz9bO1Q+=2uZ(X>0u"
    b"BPbzX&FG(Ta;X!268gN?o6pv)N3iZ?Cn!xSzFaX7Y!WECTmZfnwOV7bkR_r6Q>3TWjjptbr~`yzw+NN+&&|2K7&u6@6vbssI9ye`"
    b"YW!)b%;^KavAsH{pnnWO(ZWni8RchbMX^gAdq8zNEC45vu>`I!NaIev*kJtr>Hz(5<LqdtvY@Rry5biWKltsWPX64H!SEVWzKQ?3"
    b"N;u4c`y{&*&v^RlJq++e*8t+@NLWE1`thN`W{aY{-U}=kt|@)4UvB0#Q3tg#guDo`v{wvf(Ga|LvpfMhMQ=zgePmDFu3BcVkp9xK"
    b">}s*Rr@v-khP72-v;xP6E~PtZu*bg3*Z5evjpi+2OUk@WjA6I+co5<i`0)&}8jUww4U?HW8m`{|veK|ic>Qj)_9dY!6udYh3gd<<"
    b"&SY(kG=Jf@wXCa%b)h{A3H77%%4j6Cx#o>IRO@9#*+JKZjF?nd2G8$6_+4ohC6gYs^U*2Y%X$CWf!3qTumL!716rH_P>2P;en@h~"
    b"l;F@NL(3d7QZXjPl%K4Jk3~LflRn?4pIET!QFgp=P}-I3aMYFH@!92KO|j=OrS3IsSXHgS_fwbh`0Yk>z~l!CIjdcby^vU&{=`v-"
    b"UDOa0K=<y+YMx6yCdRX#fXAY~<=yXUIhw~yQNT=3xcfK7%`A}a>K~^{TOJ;f2gN8m3sh+@Ph`7NXYH{2x^75Iyr~)yZU_ipA*fLw"
    b"abbbsTwC5b$D1x6D374ElyJwsA2w^#WYRx?5smnBbiM`LD9B+L+C}hy(+S9&WtY?pBhK>KjOkS2cSdu5G=GG>itFIdVkpBV@-vWW"
    b"9M-qcwrz5}b!i4G)9GQ4tvN!LgYCHdn?x7$L_KxUcRVxPKCK(hd5wXcQ$qIWzo})MItk%;zoz7N^3wVrs4OQG4>$sk9IwnXmj4qg"
    b"hr<~I=Z>pCeJo*@BVX%xaXUbV)D{Cf2ZD!Vgh3`b8}#ya_BW-75_rMkHlBf&%FoY>tSAZ2c+6!Ch2>wI#UPEu$=#?2rUQ(@F-uqT"
    b"Mk8Eu``~VVZWGMfhY8q}>1;zn*#L{e@t*&?XnqnOEd}fEj9d1*#_2Wc5peYd^B7n5B2eRekZ8oFj=%HwAknoX8^<L^s`2(T<c@ui"
    b"u52kw7lLWWK6Go529U7apz!95pRYSlK7_W`Bo`r%n-~Z?0s|w?4Xf1+NX%7Q#OGZNMGRmfZxBcwe?lDN_FA(5v?+vqk>Z|(^kInR"
    b"RNv_a&gpmPq##^PI;Xo!pP`&JU*2AJYOmwWh|AhSmgL*3oBs-nmM-tGsWBzyE4_%qDmBKW?myT(+I|3AT+nlcsb0GaZ&-|FC7S2b"
    b"XK4|9y^M`uapb4Y`ctEq6)SsYaKuk?_786A^LVE*=d$H_|9W+^02EiyB6W7)UgF35x(vZk65$WEXF1#Gq{xr()Sd$<!MaOw#U3-W"
    b"ymPtGlK2?;JT7nXJ;h}MCU%OyZ4L3o+`As{re%3~p>>4w+_2Dz$}5Fy{ly=Sp30pKVqM7ckq9PYVL8WW`YD<+IV%!@=YCtl&+yMv"
    b"A9p9<V{~9<{>jt7w2o|8siIOt-j50PiM|g2=FMv<A-kyLQ>_KHSRI%Cl$g6$xqMrn>r9y>k@0>u+|acf%>!v<JQgb;N7$dH^1$z*"
    b"eovNl{7^9TT9{c}0hNst&TC%qh6jZCrUF^2gjn63KqfsN`dP-vj~OszQ-Fh(3n-SsBa-UlBS|pdk$0mA6I}k??~^;DUyfMm_+loN"
    b"^MSS>TA98s++ep{s-uidf=eztr6RT3sXgOWSkpae^lkD<cC)JJ6X^^!q5{A{rk<lMGLy-DD{DxQ2^R9a76=oQW>YM3)t%i`y3!Pq"
    b"|G98nn(K*a7g^?qh7W0J%7UI87^{X&v~OVO$X|fLVmrFy-td=psCD5F1H<&Fo4Kr@3^A4C#KEtihp1ntJz~#6n1-peF&|qY`=}ir"
    b"<g5#2co8E7wXUBxXpj5{K&He(fJ>uTns?lluxzWljC%|iNRE%LC^=Z)AR-@%X721Fd@9#wq)bi+8$PBBm=<Ivt;JRSzg`QuazHs^"
    b"H2<8Fs(53@D{<0U$Hn<Ky_efB1XhsUf6V~EcONsZaLH;XO56s1vv_!caR5c_esV=CetvLhrZoqP;)q|~zlKlh1&`BJ_sTAsfnE|P"
    b"+mSg7C*hJyEA|dKaq!mc`#Fdlz!~8s%269pcJpmMAZZV2Kalfv9bnd79VaQeh#kJ0Oc-JBF17o=#IKnJYx(7m8uUv3Eiy7}$qbu^"
    b"QAp|fMsEH<T~#C#ojUT)<JSxSaqFgaf)V7C&TQwhhT>HTMy0B=TTHw4coMV&Gho5tOtuEoe1W_w8!qA(O@^9HFJ(~Omv?A&f=n}4"
    b"p~U|X3KohtUo`=`X4Jj~Y07dZU5&#El1sYTZ0m~aq=priII{<IPLEkv9>S0SmRqaI<l767anP)m!5kVPGQP3=-)bjmMt~*^SN+W&"
    b"3I>aZWD!SwfD7oDeE?X;oz2-=40@6uj7G%H@IjBdZNHMJaoVR?jY2^7$T!ZuxjOJ!ya@!yD&0=jff2LFxyqo^!Pr?!aXSl7BDL5u"
    b"yIBj5Tb7Z#Mb;2tNZjr>mu9?tl7={iC114ruqD(IrS`(mmg`OzXfg05jey>VmKF!(ZTdkiDn#su(M-GlzM!^M*U(-XlC%Uf?oo0("
    b"kd|Dh<vm74`O;E+IZJCtgPg1mrh2<=g=D3+sh4axn!0|VR)$|xn^AXpCjgDmr-uzxvJ!PEXlrp=iOS^7yBYhV!Qcbp-b053j^j~Q"
    b"EEH<ko6ETM{-969QF1&$gjv$lvo95tUfzY}=RB|lQx*_+c3G_K^Q&c|$4Ah0lz`clJ<emi6$Mt+7TiiDGS|HyF&XLy%X*5Lj18Um"
    b"afRB~7q*e_V`mw;?sd%n1bP-#S-mK<1}>4*)9Th>>j2FM4f>kNkg!`JtP2I^-$+As7WPHx5xwctVz~-c{{6g}SC^;|ahvy400<w?"
    b"6z5{uSGGsjKr#m_KLFk?L7VMp?p0OH;Z_ak=VF()v!|u3tI_i9{L2b<+5K_K?S-@uLkQ+UW|h{cep^pNzrtk)YNmJdxM`;kW3A!="
    b"s|*A*k7Gw;3l5N2cQVnK%Q~!TvK-^<fHVV2@axcDq;J2gf;~Sa?3GyVyAR})Bt+HV32HlDV@_n2%3<H4eoN%hfT511QE7SFA{e5Y"
    b"G;l(_zLwvh7ztzrvehN#P{nZGK^gU3hwoyp$59S#A+LvZF>#9^0~wNHycLxRrgZEWjR(Qi=XE{37Nd7?3L)eOY19hhzp`3RE(HD4"
    b"l~`3(RGf``EcrUq03NU^3~RBOj_;Xe9tUM5T0EYopj}J!G);SiSC%SxfO&QU>+NZT#;kx+g=277Q$?$rnlCDGT~a_!_c-|re<AEM"
    b"&H2y>k&&j-aW^N<5O5E;k*K%wu2d!BUO9FN^u$#|J;MBgnDCc-H1CMG7owp1wRyxZ@*8YzD0?7?jk*OawRHBlm<=H2&gl%iR!H$X"
    b"K&h$IzKse!6-sV~L#tzCgrk(Tq6~yJQz_tV_C;>Y(1VL3?`dW3j_<wIh15<Au(5acI#mTx{P9z4a<?Oiw+fMmnv&K9ZeMNiwA9W?"
    b"=!P(0O!uETaEPUz&Y5v<97dVExkiI@@kJ0TZmf`vTOuhET_hIUXXjy^yS`y56dDT#BqV4zqGK;^LV;@t>;RauTG5UMg2Zuh>Wu6o"
    b"x_gSWIEq<`HMki%r(qM*g6Chp>%7a7I%zrWA(^M76q1)7%l$cRjl8t~^&V!+i#EFguMIIa3PX)ZHhZW0-5Vu%Z4o~@ec{*P;giSy"
    b"VX-TtBE<j&@|By>M;IJSRk(N+7e)jE%T`2qq#_papGv?1Sj5IXi7ZAgF`#?gKP(PFtA7OdqjV5-tD-Of!Wv!59Qzp4EpBrhYU}fg"
    b"6q0~?iyY~S>}o%-sls<nadejyzrVG;-Sk4Z>ZCGn?yd(=H22G6o2}g3>5+I-opUuxqzpr|;Te{z-a%1hFcZkv!>&({o{%LYJ7m~|"
    b"xwT)qYZpphApc(J1aM&7$*JMf8a)8*9OL5maJ#!e87CcSrXraW4|^|UOf7La39^9ks6*T)XQ|oBMjow5PQY<bRzIQLv13+5(pmQ^"
    b"7#3|`wl)g;qsn78rh5=NlgS2Wo&NDyfp4B9FGjJdyvKcNv)pMbl<RIfdI<vj>o2I{cNMzN%M^|grqBnD$X2egksO?l6JicQm73{h"
    b"*mz75X+U1(rM2HvCBJdWAWe%bA(w=@m+*29^Z@aCVvO!=(QoE9Ga}RKXgqUy@i%ta`nTgq#$tJfCFkSll#~S+T&<`Kt4AA9ZF?`A"
    b"!DvzePE^iTRxyc72q&Em13hCrgT(v~H<bcx2oqM%gDlDKw!H{qS~$wJ!ZG8QHsX8+L60tek<!{Wjes!;!K^gJirX>vNy<&tsaKP#"
    b"7Ph~P;d}AG`~}tXEEHz*7qSp_tT0J<IwYGnOTSS=XAETZn@M(wJocHHy|QQsZ--K-1P*=J)KOEWfM8g%UN@#|7wGb*R3%;W>5z#D"
    b"8lDIt67-iwmlnZ1xEY{6-TV6B+c9xy6w>ZI*jYk@?i{HMvpf>=pG`=sQHwP^baEC|H^m-oKin{A{_&ed-X6kNoK^a#OvK3Ccn5x*"
    b"BaM-mZGZ{Bt;xbXd%Lf3#${{P@p}Nk6yOdygRSDbes>Cte3<UMhY-|wd+EM7nV9qrCYkEH%;u}LVnGX|^a-grQM&2h*6h&=tEoN<"
    b"(%VCX&Sn(&n4Z(}Z>lI)^=lX*ke4$o86LP{w3{I$MT2b}cU391FFK*D9Q2o0DShv$etI#Gb5BCI7(Hp3(s;SW<$~+7jZS&F_g0(l"
    b"sP;ZA5`|@G6wAeE6wLmgMf4_>jwSrDg0(n0<_DZ9vz(1?TD&`UvSyC8fb1>{?4;}HfI!vzb^-Z7;r?b6RW%Ju@z+FRfFLiLjJr-2"
    b"6UFhvIXrLKCZsfxFSSNAEhfyKVS`)Gm}Q#WtYkqs2nQk%pJ0JUO@O%#+B2)hX%uY*0H>9;nNpp<7I&DYybuWh-lH3SD_Xl#;P>&9"
    b"ZFnAdNE-uivJrA$6-_{nLQz+$A>tq}n!wRlt%~IfHL_{b!GLA}N;v(M)c^1GEu<i%6_p{O5=syQo8>8GTImPJB-<MSkR$hgo8qwt"
    b"N|paA3IGp`^Vy+ILT%eHTZ->fBN@L^dnHKyS9Fj2r6OJ|Tv|I}P|-d+qQxi~-BaA5SPT95E)y_k>ZWl<`QP-Z%75xqIk5=K56;CS"
    b"2T-NuL#3t^jr=<RANCPvsa&{mtHveH^;-E?E_Ef?Em~?=&_J0;MJNp}AW?<WQ%4gKnl~?H40@IPsHlmTm#kTY1L@qbNHQ2x`8GHK"
    b"5kMa5BT(ceX$uQj9q*3}4n}CVqxohXm?@T29dt+raiQ!`JFY8jMMe~$Bp`?=)9f4>5e!h;lX3TrIrz@{JJD`KcGRyh+)%p6c0=Y2"
    b"OCRGcKTni{LU+Nyj<9IqVeA&SAGa$G_uLys(Uq20r{euw^5WRQ1CZQ-fi{Pn4fK&tu&|Zi9(<t6H%?qo%2<(6U1ud^cgWw8j=c-$"
    b"9-iUstf0GxpD%W3ru76L-c&j5G01M*@G)4BqVqn*LE4P#u&L3S@NrWfIBXoWG!>!qBZUJWp>m3k+*=&1H}oBU3zGfPp?dQ{goGMQ"
    b"ik6ktiC@>hz#OBib0FAv5-4|rwNl=<yufSNCxOfNi9t=_b!NHIhS9VhXkw0j=mHAN5qFHNF{4rVh_(U;u7dSfW(a;_^=NC0EUx&G"
    b"MNzGCMnc!4;br>X&gUBVJ)D})T6SC!b)&xwdTt@V+Cc|&P<1-x4~3IlQ7jJRtZ$3&sS8gB9xykHsv+9yo(}!WUEpjxfZ9c!=KM5<"
    b"O^&iN5g4(cWo*2mvlK-e-NttHn8vO0{oduakl+kijLu^BcFu(zyU`3I!>B+$k~p3=Ho<q8l1uS@Nr)(bNGkI1S@S@FX$GSk@OIpW"
    b"(a!qKpBz{Z0;eMPc&iIMI=4(i*?x*?cnch?iCC1E`IdD{BH*X&shG$6JVVAz6jmKT_D)pG@ezqz@Hs|bK(LFRqAwh@$?|jL8O`gi"
    b"T4JrT_*-}y5OWv(%-$G2Z{^dosQK&OJ3&BA5HiQZ?Bz5W9hSgzygGLsm(Iw`)Hgf5l0H!@8D-Kz7|&zCMnhlb{Kd_dN7b0rbgZZ4"
    b"pi}xq;8@|>qxc?Q78Mp@IO+EmO><(PAKfCD4f$Q%gi^%~ZbtO0oB%tCM@>J5H@=9Mtv~!T1c|`9fFo+{;GwEnjHakio0t?NGLBaD"
    b"0$!(?NHJ+6sT<ik0^sG49ZBH=Cd$!dkhEo;+HD-{2_TTsiL2lUj$45*I`yKqJb>MH=!yD)2!208y=c#=Bj>DK!1kkZMzHxK+DEzN"
    b"?PlQePs4DESr|yS@n`&!lFgs<r{RFGHS#>SiKI7^io;ZWy+XHm3wU~)`P~?@iY?S56K`#6*!9{XuXk4-A*p(U9gZkTlNto}<3tdu"
    b"G*w|JleJWi8%;MI4ZTKB+Vo7&8Nw3FN59ysa<2x&R#R$=-E@RsUb%N?gPs0@*%3T2XJ52E9?3Wla$v<Co;>4LD|<tIBHc-I;16f("
    b"%m1Zc^iF2BEI1=>=Og;g;d&%CeCq6g9CqbeLSUOB>sKrPpPshN*M`Q<wz*1krAV72*SX)L5V6Hu+0nI6UB(M)|HBqTswB6T58{I*"
    b"KP+L1{$qW43!&sT{nyi%D%_tGOyk`>96T9DsR&lLa(Z6v{fFzwL!`zTMox%ST4-U@RKhlCB*U}PkK|fd5E3C%Y%=>%A86l@qeHpg"
    b"FabnZS#-h}q^mi6<XfR#D=NlEW-l-HIX%+ELu?is5pf**IuEpk*yZESaAv7Ip_cTIgM)5s$>>+C+I8b;jt+YMF<9@@N8_pM@bN>w"
    b"W@P5&wP9TZR{M1;)Fu-w7xj-6vl9RJ?lw3`fgZmXIYtk2VO;{ShU3!M7WT)H!-KG}UM`pS+AdLvjmE~?t!tdjlJz*fc|uBcMvO~3"
    b"6C)j4kzdg6(mAb+U^IiXcIx06H*aVX16s9Jzciu%NoO21gx|~jLJ%DJ5|d}3d?#BiNJ4mAL^!1gSz~RS!J_qJUaBU=;Hm?3gXRBQ"
    b"7?l2|$!y<~RmBp;>D*7KAxwhWi%aShv#}KSt7kFm;B7WyCoQ$EXlG}8@|)DTc}7hB7=YaizgSj3OkkVGmp>l@-9`pT7?(1=?Gbg-"
    b"d%4w-E`?w6#}g#1z<eH-5c2cF4~Nt%qx7qI0~itE-&fiahm0?+2HS6kkeY9K6a@G40mg8X0*zYFtSI2&rIz*Zg_7QlHzvd^XIiFT"
    b"qyYl<%7%#>hjgDJOu-aM)`&exEiUM4_yagLOPSfg30VW@@W1R7i1Ckw;7{y}pyn)^qS-h74X-o(5~)IYwqZ6}R?uY*o<jk6sY-D>"
    b"cg|s?h~$H(pp-r@$5TtX>`;9=4eGCtwhkYE=$_o!wL@T{OF}(|;Zah<#LZ`i0~U!m58zU_5fFXj@Zr(s*HGnQxSGD7cGlH$ikrHR"
    b"`TW5H924;IKL@Xml~QW#K}!~)LnBDO1C%tKj0~*wi9_~T%$r&s?n|Zp+&e-Ed<LYDN8XF!vf#;kKdIMx>i0RO=Lx1Zf5YiwXk|C1"
    b"KGbUqKna#SjARFGsEUdG7qNDk&)!21!|1g`pIN5=fmIa&WneuI#<1SLNVtdwtHEd@qnub~OuDUkJeG2-+*r&8)HK7ztmwqVU(%I4"
    b"|0qr{6Hu0c-Q&mQ8E{B$M!M*D-WVNjg_ewbv+Zi+3M!FSp{m4-LKUrRId<=xhwv$%OnLN4tpzK^IHFIKZ%%E3U9ck5At8v!RD4qi"
    b"--|OR_|g278{#JVmKQr87@wkRdvdBA<IVJ&s*`50w1n8ZN`B@w|1CAB)cQ6V5hx2tQGhB_T1b<>-(<{tYxB|2M@JAMb&7+%=5mEl"
    b"Hh&AuQ*Atgx9dn@VZ{y27)DhDb{CnqM7Cj`Gae(&f@cU4{1egwa4I>Zk!VzBgVvtx()9lO{;$5Xdsh>7BOEv0e<5}6Z9?9g<ie0+"
    b"->NviMcgVJ$m_D;yI^I5N+{pDI}eN@S9pA2kAZ+NCTk6f*xAw)7KMH3r3j=W2ms34yZMj9Sq$7x3Sq=M1=#)p;i%FM(0+#|kEAEI"
    b"PVexy^%!hGj*r2g2AV1lJ25-wTOq@Xhp6@UJ)&1RgJvgC{O~8Q6SyJxV($x3ha8m!^)-1HTLRKDu)2n2<3>~%2A#Y_b$2?6+W#k%"
    b">&{to)YQ)6;9z+1<%49HhFR|ryy=Uva90_S$0GJK!ABXSBLo~^=nJ0J5lIf0nw4ln#!PL6i8kM=X3ro)+pfZqt|%k%oDzKonx;lf"
    b"M4<)I891-B^}`&j&UG6+n3zb$o9NxdP`Z2=1&F#r<7xk1=|l<BVfY=&d(G)gvsja)3v%m2UYt(vaPG7W&_~HCFuL#hLIYWwV6SI("
    b"i5nAK>CM|r)mKBl&k&5zL`h76TF(qls1uRdJC*+~Fl-x+*1`wZ9+{GYYF8Y}R2jPhjTx^F?py+!_nVZK9PPQqv)eC&_5A>9zgmL!"
    b"t(m=kv(?KL9>1`!u649Es+2{2)BLQS)h*PnkNN|#7t`IBu2)B^odW7R)+p8=CV6rb)o!0<70diTk8(gK)M*%U*(z_(<(X@Pr}oBM"
    b"B<kp72k&ouCW=G<ejxn7$~}4KygZiNz@S<<8PHQx;{IG`4Ts(k_?S|};!A_!$)v9&0dpTmzRt)((QT)A4lrcs5JQJY4mf?@1U&^c"
    b"L{5F`adL_OQwNOij(J^rg@ejd)853#lp6hZ%IYQzyD(rbXMU#Ti{Mr2?Ts^q71}1_Z~G!L1J<*<<Tmym5qWvv`Z1O9efQQdgWV<m"
    b"%KZ9^`qEprL81b>ZLg_C>ih*cgQc&JDXhY=redTe?8v0bAD%|jQj>MF+7%{sh(R=AHVmAbO$V_CQozPeT-n_8JK+SdgMhmTa%fbJ"
    b"p1;tuTP$3>>k73$BopGche)Bb({dFrmawkcsAi%qw?JJYai`-e{!lM^q&9f@lB~409e0HPwVy-h-SwtMtwXBocrBvW8=G)Z%<0Dt"
    b"BN4!p`OwaQAjK3y*LBUQlE@+l3hN>UUJGU?56_4x8@nE7;<vVf9^XeFE_F5-W|%-#c5Q6jeA?B-F8}a;9B-3Q>7yL~4{(1QaZQI="
    b"VCz+o^)h0$I$Q_fT}`s%2gs&P?ye<o?M+*qKCP#qAS`h~)@mlRc_#E&TMH{0DDf3&xA?A-tIDG*$DQG@n}X@TkOM^gihf8G23sgA"
    b"0$B}M3O^4Aosng*!;ToXcNI-Cdyl2@1ngnUO$v|)(H6hXN)e#HCTBg|(nj~Uau-+W?6B-pBM@d3PoD)q+{tdfS7H5DFm(z3pIFe^"
    b"D|YCbzPDl~)}Lzfkp&IN>{-0!W1Qn#Jux^2Wi0UaO`}hJel4b>VU;?V*mM>`?Pbg^qLXEpW|X*^1-~|l9wEX!!SnhObmWZ{V%*--"
    b"uY^8R=Dy^a`_Rv$h#XQ`4$KVO(Ul-IhzdzirIhJHbYg-FyiRE`ke{CSh%0}mwuGPqpsmnH`_y<~_|z1kK)mW{G#r@o#BV#QHNK%$"
    b")uvPf5grNVyUV0<siRJ{4=o1uQ)M<ET)?!$d?liQ>iVBuhu-1)0pSBcA$#~w*(r|v5PTn@H$g}Oa7`0ztfmHB>5F$R`qV>xXv}I<"
    b"C&_@roM2WlH-Se)*9z&NA+xtjG{R`az3xjumLU-iTnID!zbIr-`?hjnHa<&^@8>9DK>d6bM^oq+yIt>#?>jOoxn+3=qqgk~C0-H="
    b"7SXyS@-y?H=YiI%O?uDxrC<76KkU_`xyLnJp`Yen@+c-ScJO;qxu~J1IJ?QEa!v+3jicr?i;B9N=_)l;a4~us8GCQsx(!Z*+*PsA"
    b"ROg_BWs}pyR>=qOhd7c%37MlYpN$ARU7x1YW`I&ao*jYql3gI_aDCFr*xFvQl%>_jZs<$<UjU!I@cF)X?HGUk2)Ksg+ZkZQaLz<M"
    b"Rm!YoiS62z+llerak+REQz8PjeD|Mm4n5XOFIpqrGqJ`Qe8~^V7wYj}{HDXVm$BbiyT&4-+^IYH3X|OC7SK753^$T)vc2+Vr7{2O"
    b"Jy2Vy{5$X|6GSQ;?k2A$TS2wRrVuzXCahPI>x#K)^7?*)1mTDmGsso3k?e9hg9I(EIa;8`soNnl96t7Y?2s+hq@F7uq$-FdmPBa("
    b"dkUDO7a-81>}NK2w!E_kJ6n1q=TE4L2%`Zd0PyB6MT7(9eok*y*O65UE9twz_0>qP4ys9n2L8R<qKU&LbN0wfHSPlXPBmTR5N#{d"
    b"DcMa?4i!hRAh~ON4y^%s(r3UJ_{yRq$EE(k14nEWa=6C*?<&jCDx-&GYb2T8Uflz7uf=WoxQF09<KqziZ#yyMY~8H)h6ho@;Fidh"
    b"<_TbyIvKA>*Bb74?yCi~J?u5xX~xNIQEKTZf$ji(rZV@F?DNEbIqBK&Eg(#vi;hqnp50VEJ$A8yqgz7Z$#c-Olv@ai{fY-}eBgUE"
    b"0hOnWhqwV2WAs=f)|*)EHf@6*gxqHH#@(bK($~Fn3Kauk*RDd2n-Y&{XHn0Qr+avP87aGFW(w)F9Awf0<RuoYWyz<JeouzfF!~0X"
    b"I+vR8V;Cgpkb-6?>wu@~m@y0aLE?_>7(6@&aPqVP%ut;~lgX*AKyjMn#$<%`{RG|h>+f+J%Ig*yF(X<J`DufAdv`+AJ@(j5u5r7S"
    b"0m#ky-_oA-KeS-3gu@ri`}E4Zas^b{J&q&pByQHrCldh&mQB%J!H>Y}z^mJ5M>f&3>QhICL3`a%bpqT8bGV}dO?JYHcOoO7C?Z}$"
    b"Y~F8|Q!Y2+wlrz;XLVD;*LRLMArS@H;yvqv8qtQ*{U6d`D?|So_<3q@SXHV#Wf5i2&7&#QnL4dOh>0@Y)-U_8r7F@=)ovc*1zUGB"
    b"Zt#*P1y09r8M`_?7Un>u-0frGNV+Yz3ZtP#Tzc!iy$F%LND_Sfre|$9N~UvvFCbWW=&k+tuA&H$)RrtW`E*HkjfiQ!dGi)qYK{F1"
    b"3ws5KFfi{lXHZWHT{3&cB8!QK+<qc49cK;<)agNQYBxYxTw*cxREDEv2WPMcTJ+U{Ol*AFBc8t-6#&uHNdB7bj5i^zW)QM>Q<CXZ"
    b"94mK~$iWqb;2=JoIUoT)&tYI_U$cVy-%_B@!|UM#EYS!X1^UWQ8Z<||Z>_H(j2I?#c%Hr>5ESLpI_W~E4ajqMJU*lg)D+r^let+*"
    b"m)9l_<@-bXQJ^QLQ23aC(^tNCq{ydS^0`j4$a!~DCBLI|<g<s;<#00GEvS)c&r2o-U;cTzefxm$H~i7XtdE^#2kF~ERV1T3Ov+)y"
    b"g4!AVXcp$+2H88<x?L=_PDAm-lG_Bw5BN)5wM~=qAHR7Tkn?zKNTxDtpGp7V+JSkyn%#|v;w9--io!oO2F3use;$=ZijaLWN;fbI"
    b"Y>ps%^<n~F>Z6dB4M&~&_?{Z{8hZe7F16pn)4+8Hu<4*k4_xzqf#93!Q^{~_1O6g!v5+yu&9fxg63@QH*CcT@eR=Nl%{My(p|G=x"
    b"?TM;zu2J*^fkFD+tJ3zLjm7H&!1xy}^mDY{sYf|e<{RP(+8^(dXKWzYw%hvzpkym=l!^$TC7tsBUIc~~8=E$E3e`b;V}e1!QLo)X"
    b"mOkR_XCIIem@#4Bp_5Ou22H*~gYFJnY(8ir8NZ_oXK$#w++xTOB!<*HFyf{TC;h{)+iG-8E$)kH$DXS{n;3+!xCvn-Xs)*`K5O@l"
    b"Xjys9(cUAS9ixm+0#?@#G(%h9UB?iIUMYsQTXWY&^t89WE<~NJM?Le_p;Fu_C<}0Mm+BU~O2|+<>^4j_AoOiOJh*@=1WWwRp<QpD"
    b"6*vy?-R3n{$+{4o&Nq8<j3b1?0P)LkV|Y~ww-chLh(c$nWT^BSP~Nx^T)$va=a^kT7_+3xB0ffapVqBPq-gU{swgs+Nb}3G<)<`T"
    b"zg&-QZ^~Ov%7(-)1%mKXuefAIQd=h!MC)XV(=(MDJF}Y0l44|1opsVcv)EPlx@u;8Z|t%IZq74xqKMH~PG>?cU$&hbKA`IBs9668"
    b"n}HK_>QG#!8ng5yaWve+c*v6x*YV?w70}Y@#>%Wzvk<H)cdSOD?~MSKyOSzHt@ZnLl<$&f1sfr;7DLd?Vzn8e3Jt|rRlfDA2{xQI"
    b"$KrvVNbK}m%7qu_poB~DeAa)bq?;uLlSFV*uDf3QDyBKczy^URejJ}50%uN_UZ4qi4!$z5JSX|pvZ%GG!XkL|CaUcCxh(kj_J(y;"
    b"aw?iqA!ZFzrskFCCb_&#G*gpwlqKiGrY1NM^&D*V#X7JL`C8sT!t(*d&in&6UVf@<Pp`>aR4+U)!}tgnsTu%mU^=41jSTBtlWj3@"
    b"$3QPdrXj(?9Id&2$CM(_7}?}SZME<Wl;2swmX5#h0Tph~Gvc;bYZ0C&BIA<J9BM$RYZ5`D8CCUCniutzAa&x`zC}{3yTP9R8<6E7"
    b"2Orx_XzpgJPbx?_FbNTMi;t_~Yp^5P=LY=L#uj_H`3>mscB#NNZ(q%7&lpSUyepw>vd&(9q48v<j-}LPwmGBpBj4LXzp=+cm}O;F"
    b"bG^8{s}+457;u$H@lDb~mKKfvbA{Oxm_J%H6v=Up$@blw^C=_7Z735u94MQiINqcAO35mVyQ?CnU6C>qeubY>XI~Pm!xV-PeKyZH"
    b"vv%y9n-b477X5zPP)z*^ER4bKG{(@up7Wi)MsuTqpB$4;ajT&bl`9BY{VGC%Yi<~t{f@SMFJEY2G^gIBx78*~$f|~p8Oj2zQkh|L"
    b"f0QU@GNS4D>$f$rnZVE@AA4YqSVC|1-OjJ;GWgG4227b{(qZM>(MPax{N;}zV|B>Xyy6Vmw%KjM3IQO)y<r(DwF9dMFt%ASLadNF"
    b"$C|EC(T7+OGqOkZ;Dn@l`+FqO=<E`*t-g*OE6hWbr+iaWUCb|IGn!stffo-`n>3vzL6-DE8ory10Ryw(>p0lU&X@98Y1pr{DyQRc"
    b"NUOx}-?%L0t<;e_qCQ5nV08iwk_BD?G7|U_gL_lh%z`$^)KYk7L&BPr+;*{)NJc;D7;CxO#80;r!60w;8-v$dK@5}5YoIp3@0riD"
    b"=O$IdM@JD5A!~Fr&BxdD*D6TR<Qu0}(fo;L+={qhTUCT!EVF+Frt(g6GC!00VRXbSot+OoT1ZeksBQAVlC!lsI%lelG`e!`C4kl)"
    b"wnjR-P;+D2g}H47m3I!h$&fI&dO}>;FnT|mXQ}DMb8*>HZXN9$A84P)`?L{<AB18DoeaSKlRM42EQw9Kn~O+B5?U$m;c75UE?4%k"
    b"X92ar3+lT-Dx<=Ua-;pFtp85fcWC0#?A~qpPFKtvF*_wabS<Av0D5=Y_Kp!n0)TzR1Ls2WOj|)~yHBdRR)&EfRGt=+m+gV60I<0J"
    b"K1YyN!~}C2y!pdb5;J+UVa-Lx=S_~`Ns?@OmX-I0{MO3W4lUMz*UO_aYg#~~>`P-lRHf>rvjB)F>WP5RCn-y%)G|@n;avnZH@9U0"
    b"nP&}F-#)Vx%-F5d2oBq)23+m#W|H?Fz756aavk|iHO(ch4*tm%w!b=sDX;&CQNY=x0pDIR@ndo;;DeUY<)glz;RB4R(!|>Nj#rg@"
    b"+2acBQe#qT%-0^BSa{kbqp?$iX#<I1>HPH6;!XAX`@C9TPmu^h3HmXNK*IxEwiG&O#&;53Oco|Hru7a=nht+MrQ=YN_Qd!@&wG^q"
    b"k7Q=>x3JhgEdoG`mu$-J*i1F+wFI#NbVn|%{yWszCScbv4&$&X>3q`LIh7f5OGkY1+t?m<)WDv;(3{ReuW8_ChMhd=*P;<0%j9us"
    b"kXy{*rVw1k#-Xm+OUA1M1H0qo>s|8$0rjBwa*`_LTEZLX=Z<3G3&KKj?K~pDuqdje;pJ882Bw%z&cf(=hkNV+IW70OL_Y5<wE{E#"
    b"@fz|IyLT6~K#u)`GvvwPXy`dT{uUtKEqaT9H1?J!+6jW$Bd;lbd}TwrCWX^$R+!UME^}%N<v97V!r5TfU>?Lt`raNGHzV<WFeM6z"
    b"9l7DI#tzgnqDrRh^IvR>EXll@x<L1n=>HGSLOaB{u9c<OASpZr&2SUnYb=I9e~VRQhLn29(pLtK8(aklON*^tTX1TyG}xNVJms`>"
    b"E&r{5sFT(1a1cJWrIbo=*E8bj_BeSgYaCbn{eui~HLuzI?W&b924$JZS+h}Fd&mt+-Mp-}4Tda>#_CABFSF{v*n;}gMy=_!_<Oeq"
    b"qZ0{j%Tb(zOxbCWwJa~fdgsXksF_t-6*6f2{9uWpzoA5WbZ!b<>^CH;Q59;vPtYKbm5CidpDiaI5IHK4?WjjNi9qQ1fEspJgc8c>"
    b"uo7B~26V|Fg(l%!qI<Azh*THX^_t_w)(cA*BxgV9RI%kf%(1V1$hb+N8EGFwCwyu%6yjMfbjR2Sc7PQRJY+)enEY>(9Y;?&=JTU5"
    b"CsZGhNtWgLbVYhIkA;X1I{-jKw-<!d?=>sD4o&(ojYo+Q-w}g5D_Kg;-=Y5a8j6SY7P-b9KI#l>+U`=p1jd-VVB_2Xcid}9?^Tw!"
    b"0geZw_SX9mC8~c)S1qDSerxq)SIIBg>x@*+b@5jyAHz3vjMlEzn*48d&sc?<+C9(oreulCrW~mD_#c$a1L4H}<Jy$(&VQD~!zE$D"
    b"O-M4xU-?&)iUQzx2>liJ+u!t$J5x2NBrahe*geOyw7L(7TmnW1#Y(#y<To;9*s^|KCL{y7v9}6C)o;s<9x47q_b8uhWzRIYxwkZJ"
    b"Lj)}xt=Zr+yHq7D?*93;pAV@sx7Y!ly%UMdP$)_@rh5|1Srdt-<@NO>HqD)eyAL;I;L3G6!6A;}P&XI1x(Ij)e`7iZXy2aG5+FQm"
    b"<teaNh+gzas*UZS+@kE(oPx}jfXg4~DsmQc=u9PBO(j99CBluK_CA4)rXaY0i+UkT%k3=Vs$Vh}@H6Gk3TvM&nYJBtnVw7nDkg7+"
    b"hD@R_X---YzEKcnq~-Hk)3ndzze->wKJ{!ugeA;Z%cq%Y%I^f2knUq|JmLHr&59AwCIb+VJQ&+Efy0xb@0|CiN>-afuT8<~9&&_9"
    b"@f3fB<ajlbe)+Ek!}c(GWlArWW?VY03tWah6Iv&$)gBHzTjlP$e2+k&#A+MggSt*s-hG({z0T%oBvxCl3`H_DowXT-@FW=0+-bo$"
    b"_PW>kARlrO(oGrTVB~t{-)5Bx6Qoj9^%(9qzii<m6l5bw9-_`XafuY^kKk)FXC-ASd8Yd5k%k@~xf6=`)J@u*WC-54l@ek)J~QbI"
    b"u=ZdpUH>@*#|Ey03mrSGrWv7Vy3?qHXT}AAZAPr@;=5iSoA>o`7qp&&x>{7oyfG<~n+++70o<qfqXHOe!=m8j)jE$Wn_6V2-I_O)"
    b"R(Y93Q9@tQuJV$4{69~M{ph%zyJ2<_2257xgUrAElB^EtqbW{9sL*!6i6<yjzWRr8hbokO*g&(D&y_LaOWPu=+(~mC-R}P(OrQo0"
    b"p{=1HLxsledJALV^!~fN^_X|6L|-y_f<I2>_p&^acGBko*i8ItP|oV=>NQumKl{=GefJHH{`y0DkFNZ~Yb+!DCE1R~A-JP-(Cf;D"
    b"ib4?cD{vxWR#7dt50m)ZxI2`2C`%}n*X?!Vxk2o!!m8s9UT|j2@GmYyo{F0{^%(a#!z{KEkXRWHaiG%uRkZX>oM}Z|&-!gB9l4kt"
    b"*}q^<#hVejq#T^VG2tCU)4n>7m}A3O3sfBaRG;AqEPWR3b0q%hE%4+0NF0WK;)AmuO?eD66(Cb4MzrXx2xBKJ49s2K1tiQig-0`T"
    b"ylhW~Ds<@W5FCldStJEkz(R_v1o<L|ABFZr;@dV~6ncHg{|OByaj5k7f^tI-+dfV_b5|1>^Wj+h^_vat<8M1AHc|l7<{l(m2qfAU"
    b"!r0+bjI~#8rgYvv5yuDzVzb6u#w{8{*H$6hGRn{V<=6pn0ysy(E)LO#`Mksva1l+^Yo556)5`986i!1keAer!l86Bci!o3PA=z5Y"
    b"T_9_%+Xh~7k~zba-1oe;QP3$U!6a4Qls3O$Vc8y-__=4gT1M9&mx0!LD0-C@U^__u>2WSF*uDHWkA((Qbdj!#RQ)>bFY3v-E4d_z"
    b"2#^XIlTpYYGofhH>_OOEWxzM0`ukpIz^ZK0cqV|`x_NtLfh8eAFI-3<q5E?UD&Y8m2&5vOFa*RZ-)4Qs8yNRdAAPgHzBz@XMf>ng"
    b"dFX<xJQhER(X|@BgT@<KxJpNo+rK7`j*Kd+>cdP1tP)aZ=(eDC*%!~_y@rWC6#zC@86!kTX?=bB<V}%|q0imL{asjVPLJ~a%wWyy"
    b"jCc#%?DEX_XYSRa^&DT6o=P{yIuOFD_9$6UlpZW)tKTLph0zK$N`o2m8~0#xlABmnNH#@JTwJ-_OhFn^ob`i*ReGc9<sVMPj{TUv"
    b"YG08qsJ?QpXK$Ps3gbrc>dlsJ8xYFRQ>~1zG?@4yr4z@v4lpm>R}WopRzth&rL&pY6H~k7x!Ep<A(Vm2k6$tH)zx(cmd>l?Er69k"
    b"6s8P(8x#y{WM0IjJ(Oy7HdgGV)R*>Xbuy?(*MqBtbaQS-YFCzz{Xww|hg060R>y-2KZwa?D9qVTNzpL=htWv+M*ao^<V0MWjXl~U"
    b"2|ZlBSpep}+Bh5i@%-AeTD)4ucryx|NGvEJye1^@H*n;o#d+45`KG`B%ubvM8hEgkK{{so&f)FP`i5&3nolKLA0Dm3x!}_`6QC8m"
    b"i;r<r3&p&R@jw-LKau#yJ08mxM=N_HHLHeE<x}zT(+q$Pp7;@Vy(%S)IMe$PE7#$gp`$XDWnih=hTIq&sBsc0T^E7rzg8%WS4~Nj"
    b"BwNl{8YRMUSPv<<abKVh$WBO;JPiMnabVpyk))Ps9ak>8nP%DlXd+kqY}zCc(O`;Q6ruyi5BG>jVl1tUG{~!OReUqgG&P8^=yV*V"
    b"JKL(9mD#^fWok5ml;Lam7`My%^jjMdo)-zTY|%R}+A8L12g@76P3>XVr0#X4{*5?K53>k16Uc4}Plxu&i!Myutk8AVIy2DhnwAHo"
    b"i=VDY1Mn0yJeT11;NvV$cMs-j^2=mab~cvVp%Bsv@@N4z0J?kWj<ZN~nS8Jelv(`PDOEH_$Nq85A|;Hs*OwBAAQ!An^$=H)x<G<y"
    b"jBaatlpqHd`EBfg67yjtT(Dc{Gn0(lPLmxG9eN++VS+;TK#;OZZ1Ol>0~O9<{DX*;9N3vkyk+?5K0LmR=!Vf{Vha_nPcymB_@o^{"
    b"Z;RZGLO&zRHabA;*H^%^%>L8;gEt%?nRW-X7G(W)4`R3qP~Cu2q{}hWz&i1A#~CI!6w`bG(_Q{Onac^EW`T?vbXCgxmP3QSK#EeP"
    b"BR2gfCmV=?EF2rhb^g)G+Dc}}rGD3VwFTSq8KOy9x4p2q|DB~gmRyXd_rm1GDm2%be(+vWSK8aK1h%U8>J5FZhzgfYcsao)Vml-+"
    b"_@jWr<HoS>%FX1IW<8nM%^^8fE>nON33s?bxK4<g@BjOSg*tmAH{$>XlX03Q84uf9^H^jRgD?r}!to}tS5G*jc8)fEu}$D;0L+O;"
    b"GoI0pt$95DJibD7ZOhFx=PX5cJJDXkThGwihMQ_^)o8#Tf9REA#K1rKo7xi7!6)j{{i9Qg06tT*A#<?uOEJwvbj|`Za}*#mLTT}("
    b"p6T4c>f~iH)&wtL*Y&}sURvrAYj4^}L<yGPG7HJgV|@PPyCgvP{`=KE?DrKiP1w*euXe-LA5km*K;TgYaEY}{!EFW+79Eqs81knz"
    b"6u?!3)^eQhJY?nqNu#MfX0t$zw2uqPI|X(Ftp1)W3`G-vKK|n2lZOxL&qeMAYxf~)G*}ZiAO9Hf?VRs+AzCLkSM5~RA!j^c4(X#q"
    b"$!>pfwb{d!ja;VK0F*RBHs=I{7PBl}`|0r$Ny5b@j#6i^%)x#uS`#J#TxuF3q?FM@SV@$QxKz>}W`mn;il@TbVAz}?52QF**!3lN"
    b"VG2`9+^@{&KNLHc^a<|OzJI}0nCI?gqkYOoUA1?jmsy5MwBe0c9grA3+PuCz%1AX)M}@f~T4Ii6g(EG1uxa2RE)0pa$uyKc7T?T`"
    b"1O`Uth-PGv|E8hl5lrFt??=ZW6$iFhGzbZycDAQmB4!=93zr&`qePU*(+eTJ1^q-R(3gwvvFhX8eLD|=p?dy>s1e;;5K3<X|AIO7"
    b">^7aS+((Hdsl8YzuIQA)jYU#Q1b^Wa1L!BTg;a1ON=^yfLpt9N+^9a>3w>?h;+1zaVL(`sbWOno>i3%_GC#vFnN;GIr?Ng#BVh}="
    b"{Kysu*)jqBF#VgCRtRp~e3|wyu+~IaRQ&g|FG8~NI#Ug!mc~CU+vOW&2g>e@Nr=)0C*iN;Q03@e)JmQUKwdZ4Fb)~6!q0iMEbDoP"
    b"$tf~2Eucc|3gCLxh>#w;OYzx`<*e9&4}YGXPsX#&Ihh9yj~soq>*p*^vKE@gYSQq7rD=4=rVFp>G%csMtGxQX<C<RH<*ts?0#-m}"
    b"2)D6*dHz#XSwlR!qqgct3_y%#&K!b-P{&kLKld!p?q}5qS&fZcLzp?Fsf}M*6^MmXJ!QNNT>q%}$2`&$xQfQqEWW?t@pLbQmMUg1"
    b"$<{n$hXn5WU4u&mwJIoYF|+WKUUEJc2z;G+a=8q2Vu~nk6BzI9C_x#fGyC7|p#5E#KT`KTNolcV?SxXM1)D`XWek9QZL$1Q_kGB@"
    b"s0S9TrW$~@xZ$^<jBSiK2on$n6L|Z<#wUuPN8e+6@w>>_#$#uI_<$2MI0a5pk!La(gzK9X{9W@dw6H!c_0KneD`SdPc82lvVAd(&"
    b"5M&%r7u%Fb`{O5&Lep%5&`l8GqAocTF~3Pe_ygd~E(pL>sp2_JMZ~w)L+6nR{X-dnP<NUlOXAL?rDVIqRPD0rK2Vw#F;6zzOhlz>"
    b"zO)Dn(QQtV)*oyjW<$FL3?&>$2{x6u%<}*Ry+j``aDTITTKpryVMk=VmHqq|u)s;pht@ltNV%YPyV9iuQUOwFZ6nemJ7>=)XcIp;"
    b"lcmB<2oE2?>?mk~FpQ*(6UT}p>3xT+vvWJb!TH7_>mCh5m0X-OJ?a710W)63onJETmZ-S%KjaAKhsR#*6qNIdeb#2JUu|k`j>sKM"
    b"ti_g`>(v@|fZx(D`hLKqel&+5E{AjiuzrDY+aZvwe|bk_Y`2I0QrJ1b%qLUBPHrTxGpa{`_B^`%<<(9gs&60J8pHktN&^et2dLiJ"
    b"SfEN4r&pLrDm026HMeW_lL4sf0hz(At7&J>ufqP`Z*6md8_n5F$G1dXzM>33;}-c*wX~1-HR^~NaLzmr9`izkt0bVe4jc6~Fr9UT"
    b"Wr`K37l7Xi0xp-Q7Cr_O$tKbH(miE<UC$Ta&OW0b&*L|=a$2+c1|W0pS|rErTSK>!Lbf+)f55G&<@e0{X4&}m?BLI$UV~a9@~zoI"
    b"E>)-3Q*N7fU22S=iieeT%(hfvLljni2XtP$Mz<%&SqpzQr>_AQ3%G?%Zh{)0`Zc*|V)ipBZj(CVH4-Q<*n5tB4F7s+A~E(Zg;JtE"
    b"2nVb^r!qAWsO3R@KLr`vUeZ5`sxXH19%ONj&h9?dJnQ|<^&c*RL3Q<$cnwD_bx{Q%4-3uh+NQg0p~*Xt6JPxxxysnxJer^zdhXfR"
    b"cU}z{{=dUiC=RB(xwdP?fzg~3nS&k@J0!=*20GVdd4Txj)T+`Z1DI#HS>=pP$mp4(Bp5b2qC`X1YU=;Mkuj*j6Trk>gv>3GDpS7("
    b"Bu~z%ia7hlKwH}+w$&Xn^uoXnp2iFG8P)KY;>`UqfVA9qul!iE|72{QS(tk23uQ<_%IHQ3i2dG<g%S#{D!XGZM7pZSHGX74XY_c1"
    b"+es}$#-jpYQ=&#_eDxcxqD8d@vzHPNYuRp%ru5h#>D_{6)OW3A_w)U>koE+`bZ@I9^eonr)WL6!!nMoNBZnltiQ8;PdiYs~ZbX@Y"
    b"yaG>e8g59VOuvDfF;{BtIed{{l}^^WQma*lrDRC1{muPO<(Z08Kj*Acvk~tL9;!8ENkqhGKF82ui{g!PPN$3H?mM1a{Wh584a1qB"
    b"@`L&?J`sxP|2G=&W?4I``X!g*T+@B`WeY!r`cQ9<@r2iNJvcZj;sZtd1e~RvKnL3Qy}af=(k2<|7D<mnn;-YgJAs1IB+<5NUuIi~"
    b"Ww6-Osw1F1urA6h`(L>K^PNs%{!lRQXug!RnHI#8afquHx`R{xvv*8~Gx_khdSv^tKNp6U+@s<WVK~QSo<$q{m()~`oL*2xx)M21"
    b"9%)P}6LaHvg0{la&(y!WT@<U$#D^BWcz0!Q!TG9k3ai1l(QCVj_{BfqUh-D486>lB_>ONrG*%KZE0b*jLi`cI??m2^p86RbA+l&A"
    b"J?ndKoZBy^H~MBQ4mCHw_`#ta%Gfyl<@6L5FujFRo=Pu185z5HE3Oc21;WVS(lK0**&+CgN?6e<dcJ*P6%bLJ5kp`+(aTn$h8et%"
    b">eQ!Hq0)ZLK?{|V=J{C5`+eoKUOKTSLH2^6Cu_nO0_A^SWkZF2Wb0T~joI%*L@JU~{O3ji&jqR0ST~u8YR)8vTCWn?7#sCKLyx0O"
    b"v^Dd|77f*5iI3Tuc+s@bv$d@7B_KklfT2gDp+I)Ylfm6u8lrZFxqW@ze5%4Vc0o;aU1z)`r3#>8Zs+odr82^E4Jw(Y(`XYpZob2_"
    b"f(ldmd=Yl^0yTzX9O4czY38G6H4l-YlWqBlUDRs_P5=M^n%oJBLN9ii00EG_0)V&|M|_vkvBYQl0ssI200dcD"
)


def emit_parallel_arrangements():
    parents = json.loads(lzma.decompress(base64.b85decode(PROJECTIVE_PARENTS)))
    for points in parents:
        rows = [" ".join(map(str, chart(points, mark))) for mark in horizon_positions(points)]
        sys.stdout.buffer.write(("\n".join(rows) + "\n").encode("ascii"))


if __name__ == "__main__":
    sys.stdout.reconfigure(newline="\n")
    emit_general_position()
    emit_parallel_arrangements()
