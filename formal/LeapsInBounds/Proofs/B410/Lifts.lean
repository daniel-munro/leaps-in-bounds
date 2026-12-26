module
public import LeapsInBounds.Proofs.B410.Profiles

@[expose] public section

namespace LeapsInBounds.Proofs.B410

namespace Trace
open Balance Finset Generate Lanes

def windows5 : List Window := windowsOf 41 (number ["O#^6JP83I0Y*?+FhATH@k[*5?%HW5LHmk%_,`sg9",
  "xdIdq2/v6&oM%3w0,cnQ2YE;0%da`?>ikq%r'Iw)","e@liC_l;0l^AMH+75sXC@'"])
def windows6 : List Window := windowsOf 45 (number ["LDXZD?Z%Vou;SYJ+dr>Sodob]g)j0<?Y_4bA4v&d",
  "fA0Hom[$GWY)2n[xWLi;D=kd?L#8R$Mm]EOT-b/e","2@K&6V#5AJ%m,avGamwVbuWfoDt2F)C="])
def windows7 : List Window := windowsOf 44 (number ["'RqE:QA*T`_ESDCUsmoA>Q@8Z'^Gu,X.L_JPSn7e",
  "a2r,/ZaXXrR+NN<Lm,^APvGU(t<t1l,o)i'>;'S8","BFe:Bgn6?umn-w^*,X9>GmF<vHlJ?)"])

def extra (g : Rows) (m : ℕ) :=
  let r := List.range 12
  let h := r.filter fun i => ambient g m i == 12
  h.flatMap fun i => h.flatMap fun j =>
    if i < j && (g i).testBit j then
      (r.filter fun k => !((g i ||| g j).testBit k)).map fun k =>
        Cap.mk (polarity true i &&& polarity true j &&& polarity false k) 1 false
    else []

theorem extra_sound {A : M} {u} (t : Root A 12 u) {m} (h : Weighted t m) :
    ∀ c ∈ extra (full t) m, Holds (t.red.row A) (blueSet A u) c := by
  intro c hc
  simp only [extra,List.mem_flatMap,List.mem_filter,List.mem_range,beq_iff_eq] at hc
  obtain ⟨i,⟨hi,di⟩,j,⟨hj,dj⟩,hc⟩ := hc
  split at hc
  case isFalse => contradiction
  rename_i e
  simp only [List.mem_map,List.mem_filter,List.mem_range,Bool.not_eq_true',Nat.testBit_or,
    Bool.or_eq_false_iff] at hc
  obtain ⟨k,⟨hk,ik,jk⟩,rfl⟩ := hc
  let v := t.red.atV
  have d (a) (ha : a < 12) : deg A (v a) = ambient (full t) m a := by
    rw [weight_degree t rfl ha,h _ ha]; rfl
  have f (a b) (ha : a < 12) (hb : b < 12) :
      (full t a).testBit b = decide (A (v a) (v b) = 1) := by
    rw [full,ite_eq_left ha,Root.graph,t.red.test _ hb]
  have ij := (Bool.and_eq_true_iff.mp e).2
  rw [f _ _ hi hj,decide_eq_true_eq] at ij
  rw [f _ _ hi hk,decide_eq_false_iff_not] at ik
  rw [f _ _ hj hk,decide_eq_false_iff_not] at jk
  have g : A (v i) (v k) = 0 := (t.avoid.binary _ _).resolve_right ik
  have l : A (v j) (v k) = 0 := (t.avoid.binary _ _).resolve_right jk
  refine ⟨card_le_one.mpr ?_,by simp⟩
  intro a ha b hb
  have get (w) (memb : w ∈ blueSet A u ∧ Has (polarity true i &&& polarity true j &&&
      polarity false k) (t.red.row A w)) :
      w ∈ redCommon A (v i) (v j) ∧ A w (v k) = 0 := by
    have := memb.2
    have lim : t.red.row A w < 2^12 := mask_lt _ _
    simp only [Has,Nat.testBit_and,polarity_eq lim hi,polarity_eq lim hj,polarity_eq lim hk,
      Bool.and_eq_true,beq_iff_eq,t.red.test _ hi,t.red.test _ hj,t.red.test _ hk,
      decide_eq_true_eq,decide_eq_false_iff_not] at this
    exact ⟨mem_redCommon.mpr ⟨(t.avoid.symm _ _).trans this.1.1,
      (t.avoid.symm _ _).trans this.1.2⟩,(t.avoid.binary _ _).resolve_right this.2⟩
  obtain ⟨ma,ak⟩ := get a (mem_filter.mp ha)
  obtain ⟨mb,bk⟩ := get b (mem_filter.mp hb)
  have au := (mem_filter.mp (mem_filter.mp ha).1).2
  have mu : u ∈ redCommon A (v i) (v j) := mem_redCommon.mpr
    ⟨(t.avoid.symm _ _).trans (t.hit hi),(t.avoid.symm _ _).trans (t.hit hj)⟩
  have dm {r s} := diamond12 t.avoid (a:=r) (b:=s) ((d i hi).trans di) ((d j hj).trans dj) ij
  by_contra ne
  have ab := (dm mu ma au.1.symm au.2).2.2.2.2 b
    (red_ne t.avoid (mem_redCommon.mp mb).1).symm (red_ne t.avoid (mem_redCommon.mp mb).2).symm
  rw [(mem_redCommon.mp mb).1,(mem_redCommon.mp mb).2,(mem_filter.mp (mem_filter.mp hb).1).2.2] at ab
  have := t.avoid.binary a b
  have := (dm ma mb ne (by omega)).2.2.2.2 (v k)
    (fun z => jk ((congrArg (A (v j)) z).trans ((t.avoid.symm _ _).trans ij)))
    (fun z => ik ((congrArg (A (v i)) z).trans ij))
  omega

-- Each byte selects a constraint by its one-based index. Omitting a
-- constraint only enlarges the search. Every retained bound holds separately.
def selectedCaps (g : Rows) (m : ℕ) (l : List Window) (order : ℕ) :=
  let cs := caps g m (active g m l) ++ extra g m
  (List.range (order.log2 / 8 + 1)).filterMap fun i => cs[field 8 order i - 1]?

theorem selectedCaps_hold {A : M} {u} (t : Root A 12 u) {m} (h : Weighted t m) (l r) :
    ∀ c ∈ selectedCaps (full t) m l r, Holds (t.red.row A) (blueSet A u) c := by
  intro c hc
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hc
  exact (List.mem_append.mp (List.mem_of_getElem? hi)).elim (caps_hold t h c) (extra_sound t h c)

def win5 : List Window := windowsOf 45 (number ["$CTD)Wa$ueAP1?=6&Nkg6weA54_DYuj@4;Zk1>6^",
  ",4J6T)40ecGw,]Jlc[BVZI=4At'<qJ8FY^eTDHwe","eiKEQP^M;$JKW75R^rnU`c8bLCqO0<?je"]) ++ windows5
def win6 : List Window := windowsOf 7 (number ["$q/QIuVb+w1N(^r?$P"]) ++ windows6
def win7 : List Window := windowsOf 9 (number ["$jW(s92#Z_So<gs2CV[K]Ea"]) ++
  [(590,2),(598,2),(602,2),(604,2),(1441,2),(2465,2),(3233,2),(3361,2)] ++ windows7

def probeWindows (n : ℕ) := if n = 5 then win5 else if n = 6 then win6 else win7

def probe (n : ℕ) (r : ℕ × ℕ) :=
  let g := graph12 n
  let l := probeWindows n
  walk (reject g) 15 (fun _ => 0) (selectedCaps g r.1 l r.2) (space (active g r.1 l))

theorem probe_sound {n r} (run : probe n r = true) : Denied n r.1 := by
  refine search_sound (l:=probeWindows n) ?_ run
  intro A u t hg h
  rw [← hg]
  exact selectedCaps_hold t h _ _

abbrev Tested (n : ℕ) := {l : List (ℕ × ℕ) // l.all (probe n) = true}

end Trace

namespace Balance
open Finset Lanes Generate Catalog Ext Trace LeapsInBounds.Proofs.B410.Dual

-- Only windows of zero gap contribute. Each graph shares a candidate list.
def liftWindows (n : ℕ) :=
  if n = 5 then windows5 ++ windowsOf 44 (number ["/h8'oA>tuY[_@Qi;qwZ8qHhRj^4vP$tCxM*6;im)",
    "q`)*AN.U9E7w$8#c*G.uH'R-c5T]@?]QFk(xfK4t","6pTA,)%=OFA5KEP^^MAEa4rriqov97"])
  else if n = 6 then windows6 ++ windowsOf 14 (number [",?](LD[3:V#l_5Ih$Lmt+u1>F*Mimxp`Y]n"])
  else windows7 ++ windowsOf 20 (number ["1]PYmF_ZM9H-P9$E3+jY2KQbb?RDs=%xwncJ#GIK",":3-14g'Zq@"])

-- A zero gap puts each outside column in one of two consecutive layers.
def layers : List Window → ℕ
  | [] => small
  | (s,k)::l =>
    let c := countWord 32 12 s
    ge 31 12 c (k * units 32 12) &&& ge 31 12 ((k+1) * units 32 12) c &&& layers l

theorem layers_in {A : M} {u} (t : Root A 12 u) {m} (h : Weighted t m) (l : List Window) :
    Inside t (layers (active (full t) m l)) := by
  intro w hw
  have hm : t.red.row A w < 2^12 := mask_lt _ _
  have bound (s i) (_ : i < 2^12) : countBits 12 (s &&& i) < 2^31 :=
    (count_le _ _).trans_lt (by decide)
  induction l with
  | nil => exact small_in t w hw
  | cons z l ih =>
    rw [active,List.filter_cons]
    split
    next test =>
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
      have pv := ((moment t h _ _).2 test.2).2 w hw
      unfold active at ih
      rw [layers,Nat.testBit_and,ih,Bool.and_true,Nat.testBit_and,countWord_eq,
        scalar,scalar,test_ge hm (bound _) (fun _ _ => by omega),
        test_ge hm (fun _ _ => by omega) (bound _),Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
      omega
    exact ih

-- Each positive integer starts with the number of zero bits before its leading one.
def positive (x : ℕ) :=
  let k := Nat.log2 (x ^^^ (x-1))
  ((1 <<< k) + unpack k (x >>> (k+1)) 0, x >>> (2*k+1))

def slots := ((List.range 12).flatMap fun j => (List.range j).map fun i => (i,j)) ++
  (List.range 12).map (fun i => (12,i)) ++ (List.range 13).map (fun i => (i,i))

-- Store a sparse cut as a term count, threshold plus one, then pairs of
-- positive integers giving the distance to the next slot and its weight.
-- Slots 91 to 103 subtract a diagonal term.
def coefficients : ℕ → ℕ → ℕ → Cut → Cut × ℕ
  | 0, _, x, c => (c,x)
  | k+1, start, x, c =>
    let gap := positive x
    let i := start + gap.1 - 1
    let w := positive gap.2
    let p := slots[i]?.getD (i-91,i-91)
    let d : Term := ⟨p.1,p.2,w.1⟩
    coefficients k (i+1) w.2
      (if i < 91 then {c with plus := d::c.plus} else {c with minus := d::c.minus})

def literalCut (z : ℕ) :=
  let v := positive (z >>> 6)
  coefficients (z % 64) 0 v.2 ⟨v.1-1,[],[]⟩

def commonCuts := [
  "rulK/?&oNKd","'JcM&Nf>Ch,","&ArdkJ]gB?SW",".1NN0,E@XfU`?@n",
  "'sF+DtIa&(U","$]eAes'-a`","-SB5nOkL:@f-l@=","+Rp1:RUx0Y",
  "$$kGRqlL","$x+K5s9ctGEXoa>B","$c)^t+gvUe","$)T[CgqDg,J",
  "R%^<;gL1YCbkC","=p>4C_,FIhB>[WW","(5##Fhd","0.;=3AQ1-",
  ">n9)TTo)(R","$9M,-8NIILV","Rf5@CG)M-*Y.f","$-oX^2xA0)hw+,=du9",
  "$)TWQ_iJ#r$","$7'&X3:LrHC","&i>E'0ZqgNY8jE$qi","&V$4kb@?jB>f4:=x,",
  "'?3L9tE5X8L6MM8*","$mPNU?h'QUTVFFm","'SL7B;W","d%ON%^O;K@U",
  "$=M$,d#GPGl","&9DfJ.$04Uh+eK+R]Q]#FYl1rPD","$*+kC#?#KJJFxw%aC6n`VHaf3?","p<q/4gq/MUTV$-'G.4",
  ")a(pIo':Qb","&McI-VlqO'[Bev","(t:jC^.Ol$","((bu)lV.$J_@>PqG",
  "pMh4sA>h<:TEh4EY","%1f0co%,+2-t-J-f",".Q,IuF$KRLVaK>a","$CN3L+J",
  ".NX*i`o.ZZ-N2OrbHh","&>t^^cMRmeaXt","0(Mfoc=p98d#","%lrZF?H`9,9'V",
  "-Bd&$d*4vKvJR","%qn-N)i.","HYe&xMO^AlNec%[T.0bbb^BvG[mNx:RIQA/:H'","3B%r,.4>",
  "%W-+]MO:%NIr?k","*tuDY0D.x4VB['#h","&l;>d>B%bZd4e1","$]EK$f;_iZ[T8C5k",
  "GjN@9d]B$>","&tgI_rZ:)QY9+l",":quj39:9VX%","%?O;t<aoN+R==m90Qf2",
  "%n0Q6?s_or5o*CuHq6","d*0EAXQ.","$Y-iA+L#@S.i)Psv/","',#mAcWj#%1",
  "8'/04*i'<#=`","G4(Ke[0Vt[","KGk4cl-axjl,HH","%@)l(vR&",
  "$&Kl?l+f","$W%XEQ-#wf$",")%clVCl>l<oZ[*;p",")9LxX90]8xFr",
  "rx?1^/#p`hf","8N,jfS9r%k*E",":PdQehR`#Sn","$4*knotiZmLw'JgU*v18=npJjM9BYG",
  "X<#a7rccW`t%M","j2,INK&WP","APaj1>10t","M>Lm(x-Pt`p#mD",
  "&92pPV*:Fm-1","'V/Tg[X","SV%EKfg:(","/5#7uV%",
  "/VNv^rV525//r[g'aZ","4?]:_-_9@b^wf8fnqIa[=Xf4-l","eamk6j/Q.D<H^L?b9@l","4>VC-h%/$w[aiG2?gL)043ZQ;$",
  "$JiowkW*K4q","$R:0*sEJbP;Yqcd","(C2ZX:@",".,el?K<I",
  ")v`UI8Q-Z7","%qoi@xD*","3G`uRIfo;+>VrAi5fj.","&NgmxcC)f3Q>H"]

-- A one bit introduces a seven-bit table index, a zero a literal.
def unpackCut (z : ℕ) :=
  if z % 2 = 0 then literalCut (z >>> 1)
  else ((literalCut (keyAt commonCuts ((z >>> 1) % 128))).1,z >>> 8)

def decodeSteps : List ℕ → ℕ → List (List (ℕ × Cut)) × Cut
  | [], z => ([],(unpackCut z).1)
  | m::ms, z =>
    let c := unpackCut z
    let r := decodeSteps ms c.2
    ([(m,c.1)]::r.1,r.2)

-- Consecutive profiles share their high nibbles. The low nibble gives
-- the number of differing nibbles to read, starting at the low end.
def rowChanges : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, prev, x =>
    let w := 4 * (x % 16)
    let next := prev ^^^ field w (x >>> 4) 0
    next :: rowChanges n next (x >>> (4+w))

def all5 := rowChanges 147 0 (number ["$)b=`J7c4kIkc^erBp1.iIC<2Al&+PF-FX3rfsv'","e2h?&VlR@V]<]Q8a@P-wV):Q,+bh3h_AN50a,[5h",
  "J`KI/t3@qQUrc8`vVKCW^UOn=A:X1j`[2[o^HtRi","WR)-Z`dp(LLToB(<>0nH]`GLO'r6^bT2lJ;7%3jr",
  "qbcXDxurQ233pSZPiM`GerdQ.HRC<Mr$+5i2dN';","NM]0IFi-3[1>F^5&lg,hhkLA3B;HpF'noTkDco6h",
  "OMW^`dh13e]kGnO<-C^[m;(DHBIKta0h?7<_0>l2","+E;HA1`Sljj^w0^Vx5C?V@grF1V0X*x#QQ6xVsIs",
  "GniFs=T.I[559Y,u0s42nWT.N>`65<f2/:o:=xao","_?P?7-oM^g`Q&o5%>=dd+#Rf%Z)R[:FF6c2>D*UE","5SqB[="])
def before6 := rowChanges 52 0 (number ["$VVCj&5moRLZ5kVC3U6aq2S7<RM1&n^dVfOE(5R]","_D:VOh[Brx61$M5_KS73]HYC9wNAMS:&&s(cGN*:",
  "T$nI@/.YoJ_]-gi=8_V[nH2gjZh7MoOTRV3QPXSU","s`u$aDa*JvbC$.5[B7kMs6B;e/5x?6Y6H^r-mKt%",").kK=HiEOt*%(55"])
def last6 := rowChanges 159 0 (number ["1Vec$1W0@2d<nSV-d^A5.GM<`2x^Z'FN>/<ZF;DA","KNI'$$6w)&Eg,3PV0dPdvGn/5(B;>$[lU[f3ZgI3",
  "WX$pIK@+DJW+3c):'h,?XbZlE2iVWIEpN+^boniP","&C7w$7?a`B0RKsUA<3_3Zn]#@8N$#SPm.KU4<;Iq",
  "HDF-#*G0+UIe<mn+lj?Bti<TX'Tn8X(akXt%BYM8","7@/Siu>Pmtf3Z/vF7W^DYJ.Zm(TW&l<GbOKqNav[",
  "ii2&m]AC4bKEYv60JBSsqo8NK255e(0@_CCZNX);","]OJsfX[#hZ4Nlf*<C4.7Kt?->`Lh&wFP2/=mBTb1",
  "j49']`Fle=ekb*t>v:A+fk:[_OURaK>k5S5x2vOT","LPt8%vvFSgSVRxiUwkdw9ebFb,#WQ39@kv9U(D]F",":vwd-$7e=@Y,%wE6<4bO&ZmIj;>HBb_"])
def before7 := rowChanges 152 0 (number ["$$OPu7=w7wT#cC&k`%1?Qbd4:j``BbG-G)x$+/-_","nt/a=ut[5HoQ1F[F.qkw*X*gdc9&bE8/dr@0e6Rn",
  "b3`o$;@elK&%,t/Gu).8oeqSp&0_X4Y'Z$F&(=JR","iZP:Z8Za$bBbUQSbJXI^()wJ?OjP3P)2QMOAxVq6",
  "rrtE=Ylr]%Bs;qkDb?=pu5@Qqee+>6xW;?p-;fL&",",J*PP-w=^%W0mShvc[RxN:+8+N'1mUGIZr_7Cl0q",
  "EZ0U6J0iZl-EbL&2(upVL9v<)k=3]JcVNsVpRD`E","@BXh`,hU*bq$'=OVo*B$l8ejPY5W.8gB(TaDdE65",
  "9vwElD(;TqQrS.+xS2;Mw*FY;C]KT)+6BLAWJ8;6",".Tg*m=FHSX:.O.p2[@H2t>cIPX[&8wV>V/;]x@Z(","N=cXk;`SP%XVWxF_WYTYjo67R*"])
def last7 := rowChanges 145 0 (number ["EPjW(Vq#0R?So8+R$6`fAsiZ0X-;oQGhK/ir.lau","u>PVK8@lf5(-%h:k`e1KBp%tgW_DHP3Ha&=QCl$#",
  "qw*7l&Dj:d8I1Wf0]C%ouj4,ML1H6Rhqbg,#<uH=","H+V%M9aMr^gCX6,ft'Eiq[#TmimC_&#0FY.&6;au",
  "b]AF]j9.[F6'c6Rx;AH4]V-g>7F.hH?G0005,SmR","@[H?2TSVYCs*4drW-:K<0hvR&2s6CSS6:(F:,1>v",
  "dgRIKX.f*lR@t`89;RqIrED8o0>I2GZA@.lTFp>u","gD[P5--Q4@gdoQYL0i:h`8SuAc2'&Snrovj5+r)V",
  "s8kNu`3eKc.dDt?#^ia']I0f,]r,H78gqVncMgv/","BOHl;a0&p(?d>j^pP:ES?^sa"])

def liftProfile (n : ℕ) (r : ℕ × List String) :=
  let ps := if n = 5 then all5 else if n = 6 then before6 ++ last6 else before7 ++ last7
  ps[r.1]!

-- Each row indexes a profile and gives a count, that many 12-bit masks,
-- one cut per mask and a final cut for the surviving columns.
def liftCheck (n : ℕ) (r : ℕ × List String) :=
  let m := liftProfile n r
  let g := graph12 n
  let z := number r.2
  let k := z % 64
  let a := decodeSteps (masksOf k (z >>> 6)) (z >>> (6+12*k))
  run g m a.2 a.1 (layers (active g m (liftWindows n)))

theorem lifted {n r} (ok : liftCheck n r = true) : Denied n (liftProfile n r) := by
  intro A u t hg h
  have aux {l D last} (a : Inside t D)
      (v : run (full t) (liftProfile n r) last l D = true) : False := by
    induction l generalizing D with
    | nil =>
      simp only [run,budget,Bool.and_eq_true,decide_eq_true_eq,sub_neg] at v
      exact v.2.not_ge (global t h a v.1 v.2.le).1
    | cons l ls ih =>
      rw [run,Bool.and_eq_true] at v
      exact ih (shrink_sound t a h v.1) v.2
  unfold liftCheck at ok
  rw [← hg] at ok
  exact aux (layers_in t h _) ok

abbrev Lifted (n : ℕ) := {l : List (ℕ × List String) // l.all (liftCheck n) = true}

open Catalog

def prefix2 (n) (l : List Rule) (d e : ℕ) :=
  let v := low n 11 + d
  let a := combine (start n) l + combine (inc n 11 v) l
  let mask := (combine (fun _ => 2^41) l).toNat
  let w := low n 10 + e
  let b := a + combine (inc n 10 w) l
  if a < 0 || (a.toNat &&& mask != 0) then []
  else if b < 0 || (b.toNat &&& mask != 0) then []
  else sweep n l 10 (16*(16*0+v)+w) b

def early (b : Batch) (n) :=
  let p := prefix2 n (b.rules n)
  [p 0 0,p 0 1,p 0 2,p 1 0,p 1 1,p 1 2,p 2 0,p 2 1].flatten

theorem rows_split (b : Batch) (n) (x : width n 11 = 3) (y : width n 10 = 3) :
    b.rows n = early b n ++ prefix2 n (b.rules n) 2 2 := by
  let l := b.rules n
  have f : b.rows n = (List.range 3).flatMap (fun d =>
      (List.range 3).flatMap (prefix2 n l d)) := by
    rw [Batch.rows,scanWeights,sweep,x]
    apply congrArg (fun f => (List.range 3).flatMap f)
    funext d
    unfold prefix2
    dsimp only [l]
    split
    · simp
    · rw [sweep,y]
  rw [f]
  simp [show List.range 3 = [0,1,2] by decide,early,l,List.append_assoc]

theorem fromLifts {n} (ls : List (Lifted n)) {m}
    (h : m ∈ (ls.flatMap Subtype.val).map (liftProfile n)) : Denied n m := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hz
  exact lifted (List.all_eq_true.mp l.property _ hl)

end Balance

namespace Trace
open Finset Lanes Generate Catalog Ext Balance

structure Job where
  n : ℕ
  g : Rows
  cs : List Cap
  s : ℕ
  x : ℕ
  fuel : ℕ

def job (n : ℕ) (g : Rows) (cs : List Cap) (s : ℕ) : Job :=
  let d := narrow cs s
  ⟨n,g,cs,d,select d cs d,128⟩

def win (t : Job) := branches (fun m a => walk (single (graph12 5)) t.n
  (fun i => if i = t.n then m else t.g i) (t.cs.map (debit m)) a) t.fuel t.s t.x

def takeRow (t : Job) :=
  let m := Gram.pick t.x
  if t.n = 0 then t else job (t.n-1) (fun i => if i = t.n then m else t.g i)
    (t.cs.map (debit m)) t.s

def skipRow (t : Job) :=
  let b := 1 <<< (8*Gram.pick t.x)
  if t.fuel = 0 then t else {t with fuel := t.fuel-1, s := remove t.s b, x := t.x ^^^ b}

theorem joinRows {t} (a : win (takeRow t) = true) (b : win (skipRow t) = true) : win t = true := by
  obtain ⟨n,g,cs,s,x,f⟩ := t
  cases n with
  | zero => exact a
  | succ n =>
    cases f with
    | zero => exact b
    | succ f =>
      rw [win,branches,Bool.or_eq_true]
      exact .inr (Bool.and_eq_true_iff.mpr ⟨a,b⟩)

def allowed : ℕ → List ℕ → ℕ
  | s, [] => s
  | s, i::is => allowed (remove s (1 <<< (8*i))) is

def screened (g : Rows) (m : ℕ) : ℕ → List (List (ℕ × Cut)) → Bool
  | _, [] => true
  | d, l::ls => l.all (fun p => block g m d p.1 p.2) && screened g m (Balance.shrink d l) ls

theorem allowed_sound {A : M} {u} (t : Root A 12 u) {m} (h : Weighted t m) {l d s}
    (a : Inside t d) (ok : screened (full t) m d l = true)
    (av : ∀ w ∈ blueSet A u, Has s (t.red.row A w)) :
    ∀ w ∈ blueSet A u, Has (allowed s (l.flatMap (List.map Prod.fst))) (t.red.row A w) := by
  induction l generalizing d s with
  | nil => exact av
  | cons p l ih =>
    rw [screened,Bool.and_eq_true] at ok
    have eq (s) (x y : List ℕ) : allowed s (x ++ y) = allowed (allowed s x) y := by
      induction x generalizing s with
      | nil => rfl
      | cons _ _ ih => exact ih _
    rw [List.flatMap_cons,eq]
    apply ih (shrink_sound t a h ok.1) ok.2
    clear ih
    intro w hw
    have v := av w hw
    have hn (i) (hi : i ∈ p.map Prod.fst) : i ≠ t.red.row A w := by
      obtain ⟨⟨j,c⟩,hc,rfl⟩ := List.mem_map.mp hi
      intro e
      have bad := List.all_eq_true.mp ok.1 _ hc
      change block _ _ _ j c = true at bad
      change j = _ at e
      rw [e] at bad
      exact block_false t a hw h bad
    generalize p.map Prod.fst = xs at hn ⊢
    clear av
    induction xs generalizing s with
    | nil => exact v
    | cons i xs ih =>
      refine ih (s:=remove s (1 <<< (8*i))) ?_ (fun j hj => hn j (List.mem_cons_of_mem _ hj))
      exact has_remove.mpr ⟨v,by
        have := hn i (by simp)
        simp only [Has,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
        omega⟩

def profileJob (m : ℕ) (ws : List Window) (xs : List ℕ) (r : ℕ) :=
  let g := graph12 5
  let l := active g m ws
  job 14 (fun _ => 0) (selectedCaps g m ws r) (allowed (space l) xs)

def screens (m : ℕ) (ws : List Window) (xs : List ℕ) (z : ℕ) :=
  let g := graph12 5
  let l := (decodeSteps xs z).1
  xs == l.flatMap (List.map Prod.fst) && screened g m (layers (active g m ws)) l

theorem profileDenied {m ws xs z r} (ok : screens m ws xs z = true)
    (done : win (profileJob m ws xs r) = true) : Denied 5 m := by
  intro A u t hg h
  unfold screens at ok
  unfold profileJob at done
  rw [← hg] at ok done
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.1] at done
  have av := allowed_sound t h (layers_in t h ws) ok.2 (available t h ws)
  have cs := selectedCaps_hold t h ws r
  obtain ⟨e,x,bad,hx,_⟩ := walk_sound (done:=single (graph12 5)) (g:=fun _ => 0)
    t.blueCard cs av done
  exact single_false t hg e hx bad
