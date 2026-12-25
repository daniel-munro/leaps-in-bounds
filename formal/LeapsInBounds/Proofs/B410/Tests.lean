import LeapsInBounds.Proofs.B410.Weights
import LeapsInBounds.Proofs.B410.Prices
import LeapsInBounds.Proofs.B410.Tests50
import LeapsInBounds.Proofs.B410.Tests52
import LeapsInBounds.Proofs.B410.Tests60
import LeapsInBounds.Proofs.B410.Tests61
import LeapsInBounds.Proofs.B410.Tests70
import LeapsInBounds.Proofs.B410.Tests71

namespace LeapsInBounds.Proofs.B410.Balance

open Trace Generate

theorem hard5 : Denied 5 0x8688787a7787 :=
  chain_sound (first:=cut 28 561 (number ["%oMe.@A['Jnoh@=YTuAam@65[fYXpdtBtSNxmUE_:gSWKCF1FD",
    "9b.,8)f*G(O=i<j<e<<VX>I%`KP261v=5KA)I:JI/t"]) 262 0xaedaaa668819811)
    (steps:=[[(2956,cut 2 143 (number ["L?%hJHHaf4u[;`D&2_>FX"]) 258 0xb3011),
      (2961,cut 13 422 (number ["OiluFSr39p[NW&d&2Qni/KofhZLL'8),?q2C,][?*@ZBdgB3HY","ZZ+O5Ai`&F@Pm+>"]) 258 0x73200),
      (2992,cut 483 1187 (number [",Hs,ejl)v:AB(u?F@bRAbFx5#pr,3s#8q#j^`UD%>ZcS@w&uPk",
      "-o0j4k=pbU4IN:&n0qVwSTET5;vE.8gccG.C;e]`C6M"]) 1028 0x91cc12993d66a455),
      (3969,cut 8 281 (number ["F$WkiH[C3DvciZ@JcM>2O-o$O,rP81>;>fl`Y(r"]) 130 0x19900),(3985,cut 1 3 0x5c0c55 0 0),
      (4000,cut 7 148 (number ["PA&``mRNMtsjI[dp]770`v^<Ok+t"]) 0 0),(4016,cut 1 3 0x5c0c00 0 0)]])
    (last:=cut 14 411 (number ["Ep2sd?D6;iwh*XGZ;d)k;G(iXnUsJ_un*I5qXY`i(1*H:t"]) 0 0) (by decide +kernel)

theorem hard6 : Denied 6 0x787877777777 :=
  chain_sound (first:=cut 18 310 (number ["R5,+Gjm7gq^+_Aj&v'NQ[Pb<ajZj)u,_(:.5(Dd]O(9^7l3[&9",
    "MtR+%u,4ZH9b4BJphqUO]$R$:nFH`STB#`"]) 258 0xaaa88)
    (steps:=[[(1484,cut 0 6 0x8c6c2c868262 2 0xcc22),(1834,cut 0 6 0x8c5c1c858151 2 0xcc11),
      (1848,cut 0 6 0x9c8c4c989484 2 0xcc44),(1866,cut 0 6 0xac9c6ca9a696 2 0xcc66),(3341,cut 0 6 0xbc3c2cb3b232 2 0xccbb),
      (3353,cut 0 6 0x8c4c0c848040 2 0xcc44),(3384,cut 0 6 0xbc5c3cb5b353 2 0xccbb)]])
    (last:=cut 484 953 (number ["$qE8.-[Ca[&=hUrCY1XU)ewIOZ,NT<>OG:$`:A$nj/MowHGCVs",
      "h.t6^q[(P%UvIhWV^T6f$Hlu*N+8[o>uMtRE0&QAZ']p/EfXdC","5(AKmMusi^$sq/''l@xAenoTi/$vs5jM[A"]) 0 0) (by decide +kernel)

theorem hard7 : Denied 7 0x887777777778 :=
  chain_sound (first:=cut 30 446 (number ["Qa6+c^1p(e3F[KOSIlYvdLXE`]bKIWPmt.G=xL^BrxuoM4CERi",
    "a^9hA-K9PoB@>titxP.FSH9RrGi(sr>o&obhvTrigif9.37>G?","Wn2Mc9"]) 259 0x2bbaaa00)
    (steps:=[[(1430,cut 0 6 0x8c4c2c848242 2 0xcc88),(1434,cut 0 6 0x7c3c1c737131 2 0xcc77),
      (2205,cut 5 142 (number [",&pk>bLxx8Fw@cN<@$~"]) 2 0xcc77),(2319,cut 5 142 (number ["<JcfaG^67w*RrAmn6r~"]) 2 0xcc88),
      (2446,cut 0 6 0x7c3c1c737131 2 0xcc77),(2460,cut 0 6 0x8c4c2c848242 2 0xcc88)]])
    (last:=cut 32 416 (number [",PSo+Qv;DhM;p=1`)B4/q7wK1lVt/xd_qVk[kYv*dru9KiS0&>","w*-~"]) 1 0x55) (by decide +kernel)

def checked (n) (xs : List (Tested n)) :
    {l : List ℕ // ∀ m ∈ l, Denied n m} :=
  ⟨(xs.flatMap Subtype.val).map Prod.fst,by
    intro m h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hr
    exact probe_sound (List.all_eq_true.mp x.property _ hx)⟩

def more5 := checked 5 (checked50 ++ checked51 ++ checked52)
def more6 := checked 6 (checked60 ++ checked61 ++ checked62)
def more7 := checked 7 (checked70 ++ checked71 ++ checked72)

def more (n : ℕ) := if n = 5 then more5.val else if n = 6 then more6.val else more7.val
def solved (n : ℕ) := (if n = 5 then 0x8688787a7787 else
  if n = 6 then 0x787877777777 else 0x887777777778) :: more n
def batchOf (n : ℕ) := if n = 5 then b5 else if n = 6 then b6 else b7
def pricesOf (n : ℕ) := if n = 5 then p5 else if n = 6 then p6 else p7
def pending (n : ℕ) :=
  ((pricesOf n).rows (batchOf n) n).filter fun m => decide (m ∉ solved n)

theorem deny_ready (deny : ∀ n < 8, 5 ≤ n → ∀ m ∈ pending n, Denied n m) :
    ∀ n < 8, 5 ≤ n → ∀ m, Ready n m → Denied n m := by
  intro n hn lo m r A u t hg h
  have ok : (batchOf n).valid n = true := by
    interval_cases n
    · exact ok5
    · exact ok6
    exact ok7
  have cert : accepts n (batchOf n).first (pricesOf n).cuts = true := by
    interval_cases n
    · exact valid5
    · exact valid6
    exact valid7
  have mem := priced (p:=pricesOf n) hn lo ok cert r t hg h
  refine deny n hn lo m (List.mem_filter.mpr ⟨mem,?_⟩) t hg h
  apply decide_eq_true
  intro e
  suffices Denied n m from this t hg h
  rcases List.mem_cons.mp e with rfl | v
  · interval_cases n
    · exact hard5
    · exact hard6
    exact hard7
  interval_cases n
  · exact more5.property m v
  · exact more6.property m v
  exact more7.property m v
