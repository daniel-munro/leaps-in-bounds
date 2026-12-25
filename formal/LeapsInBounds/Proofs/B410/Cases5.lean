import LeapsInBounds.Proofs.B410.Lifts

namespace LeapsInBounds.Proofs.B410.Trace

open Balance

def ws5 : List Window := windowsOf 28 (number ["+r@'Jr/6UL&Gr^ptZAM<oPH1Ndf-PH_*>91_*e<o","S(v<g97Qlqf8J2J5S+PkhVJS7N@c2j"])
def xs5 : List ℕ := masksOf 74 (number ["+p2@A(v4mj%(h40LDYuJTjQagog$)K(lb7?d3e:t","vYYW8x?>+#+_uTd(L.V#.]gUb2mLp?C?AG[=%-G4",
  "GBW>juG_8+r5c'IRni'ajIO1#Sx:^p2,Y'T,,Uv`","@[.wsf0;e07MnkcYF`e"])
theorem trim5 : screens 0x8687788a7788 ws5 xs5 (number ["k3F'CrIcEUk%^W;k>,rGmRi9AZTJb4r@0.]PF5$+IA&x&+Vg",
  "8UX16GJQ>.Vo#cw'A8-=@RPSC:l0Q;,veu(_BTh3QueC(La6","Q0A%]k#.n9PiG>v#X`3HG9/LeMN6GwJZH`hDWTG+XDtvJE[(",
  "1T5.F</6fQCG8IbIf7e2uo:$h$fRb&fnD[D>Xx5OV2o_YVU=","Zd2HRdE*]Vsx<'%Fmjk+CuB4G;qpS3ndO.LJswfA6(_dlX2E",
  "b>7JXf+XEt#I^4Q^*r%[</q)[)Pq9$E'cJoM?QM(]nYFL-[u","#d^<p?LPQFN/ex@K3F:-X>o#?R#>KkE8$,V3S%3UqM7-%@Qc",
  "P4nAw?1b7?u:(w/Lcs5*vE%S)ATlk?*[b+C/(D[pPf5?K0)<","8T_mf,:D5WZhqr=u4s[[XM'^Xx^ph[a2N80h8<sthQ8h.R,M",
  ",A;An'XG&*bH8MEAp8lp+iDe)Er`=dnEX5BYZ6q@Mv<=HFTg","M2UE+&((j)bR8ksx5I1tDX5.Gw6mR3+9NL@,@D/,4U^B*fl0",
  "^3Y,<49IV7nmtRwZO]ACl>/u#<J*VHYUHk_P`?Bw3xrO:tpH","0]$$Eb-fF_XXs83?r(pr`bc;M@4.L1COpE8$u^+#%FpC[%i%",
  ";qkwN99^eW6ON*ig.eG9LfeMv:Qo*Y#s'a8^.]7?tRB$ii8x","gUCq)u$+=]8xaf%oR?)?sd@YYf/PKxSxsh@*xAP*nPDo.^Ba",
  "-4G4gkF+*Pq7.L,,w@SDG0IDjHp:FZ2RhluLaT+jDg5k`vh#","m)r8-lwF)7h6bR'O`PSxM*jr'eI>';$moUmkavfOFla['cf*",
  "79-]&XAK7_DkruTB^u8c[u]c=`MDqPYYGZZA`l/ctnS+3?g'",":D-I66mjYJ1Rx(`+@XD'jp>oRa'.o.$fsr]cO+H<v=_@a@L6",
  "Fh+ZPH5K+0LeS;LF.%.^f4p8ox^EaI'ma4O1n:<HQk?Y31td","toN10+LH?YHid#w/<8wT*#lBKQdo+Fr4a``^lFljG$G4F'9;",
  "N%'#AufW%6_5FExjm`3KGog4Ou_FDJ,'h;N8=+/Z:17=^#ui","9$.E]PRFX$b8Q-0+dE&ObfUEW>%KA'13loZv6]g9-D$woQ+x",
  "Jn?KXV;uP3$C35;<3]bP#;G4c<YK>$P,0>53eDtQ`F*tKP&8","K=3k0-imRkEp9oTRT^G%H"]) = true := by decide +kernel

theorem deny5 : Denied 5 0x8687788a7788 :=
  profileDenied (r:=number ["&8r$K`&'3w`CI:7WTeZblcJN=)p.k#jg8=BHmI"]) trim5 (by decide +kernel)

def ws6 : List Window := windowsOf 32 (number ["+AQmBK*u^%tIC7`rkED]1Gk2Tnls>CK)sHetBOo&","M]l/]xR0f9-Y:MG_E4_KBE6ADx(Z-k3VpcR<m5@]"])
def xs6 : List ℕ := masksOf 17 (number ["H@l=<#Z-)RC%QJ+p=,<?84>+Wp9s]^eN"])
theorem trim6 : screens 0x8688788a6788 ws6 xs6 (number ["&LCU4>f.030wYNQ=YOkG%$Zst9';HZ>@t20i5vVncjKdG]Bs",
  "Q[>w9K1A=&@5KG2hw+K@vE:h8If92-4YX&T=((1;jd<p@98t","[1>W%s?ArKcE%4Hpx4+k-j)4pa.*d%@S4JKQqZeJqxE_^]k]",
  "RIWWj]Vvt1i<iL:Q^iR@8:Rj124IQU?%AM=j/3.?TDn[@A=V","8E_MA8Y(g^T&Vt:XX6'q762QfdPkLJCe790AaE11XMJp<a4R",
  "Ce%l+,DZw'fY.,5#an`DcD<%%;9%OjfM&T?"]) = true := by decide +kernel

theorem deny6 : Denied 5 0x8688788a6788 :=
  profileDenied (r:=number ["$ia<PtGTeBB<fpQA83f?CRee4YWTSFvohj<VT@fn","=8"]) trim6 (by decide +kernel)

def ws11 : List Window := windowsOf 34 (number ["+*gh'DfGb2%pi_L6`6H#-Kr:Es+?XUZrAOiJTNC(",
  "6e.]fOj8uq`BaVU/lPtJ7+pLP_diw;MiHuZ@XLO2","vm9#["])
def xs11 : List ℕ := masksOf 15 (number ["$Ex@_/H04k?QSKBUW0Ew;WsuQ,kEX"])
theorem trim11 : screens 0x8688888a7688 ws11 xs11 (number ["/E;vnN#H<9NXP<@Jgr_ggOk;&RmM_,k;uB#:q5)0V*vMdC_x",
  "tG&g&l:7m&4ka#Ndu3PsTN^/&E80:?=MaVK"]) = true := by decide +kernel

theorem deny11 : Denied 5 0x8688888a7688 :=
  profileDenied (r:=number ["'*^sxq$bI-@FRup%U;t9aE<)%ACl0J]V+8-0n3xx","fclNP$<)I["]) trim11 (by decide +kernel)

def ws13 : List Window := windowsOf 34 (number ["+*gh'DfGb2%pi_L6`6H#-Kr:Es+?XUZrAOiJTNC(",
  "6e.]fOj8uq`BaVU/lPtJ7+pLP_diw;MiHuZ@XLO2","vm9#["])
def xs13 : List ℕ := masksOf 19 (number ["DjofH7mWGw'jP7o)3Q,6Dsg=6OxH%6?ql1&"])
theorem trim13 : screens 0x8688888a7788 ws13 xs13 (number ["u;S[xT;'.-Nq,%siJcVe-#;Ui;PBcij]P@<VW%CoCj&baQlG",
  "wdmj<*4E'gG+I<Ui`sl)<[o&X(cZPD&i4Ox,@>+e7FVBt>7(","nh$X+h]-o=C(Yffl(WU/A"]) = true := by decide +kernel

theorem deny13 : Denied 5 0x8688888a7788 :=
  profileDenied (r:=number ["-(QMt*Ot=f6gNQij3QmR0cY-(Lu&8aH@qq)fpw8*","HdM&r`f2e"]) trim13 (by decide +kernel)
