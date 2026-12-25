module
public import LeapsInBounds.Proofs.B410.Design

@[expose] public section

namespace LeapsInBounds.Proofs.B410

namespace Gram
open Finset Lanes Generate PairKernel

def sweep (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, w => w == 0
  | n+1, w => w == 0 || (let j := pick w; f j && sweep f n (w ^^^ (1 <<< (8*j))))

theorem sweep_hit {f n w j} (h : sweep f n w = true) (b : Nat.testBit w (8*j) = true) :
    f j = true := by
  induction n generalizing w with
  | zero => simp [sweep] at h; simp [h] at b
  | succ n ih =>
    have ne : w ≠ 0 := by intro e; simp [e] at b
    simp only [sweep, beq_eq_false_iff_ne.mpr ne, Bool.false_or, Bool.and_eq_true] at h
    by_cases e : pick w = j
    · exact e ▸ h.1
    apply ih h.2
    simp [Nat.shiftLeft_eq, b, e]

def baseCounts : Rows
  | 0 => 65535
  | _+1 => 0

def update (c : Rows) (y : ℕ) : Rows
  | 0 => 65535
  | k+1 => c (k+1) ||| (c k &&& y)

def tied (t y : ℕ) := t &&& (32767 ^^^ (y ^^^ (y >>> 1)))

def force (i : ℕ) (c : Rows) := if i < 5 then 65535 ^^^ c (5-i) else 0

def restrict (t a b : ℕ) : ℕ → ℕ
  | 0 => units 8 16
  | j+1 =>
    let v := restrict t a b j
    if a.testBit j then v &&& plane 8 16 j
    else if b.testBit j then v &&& (units 8 16 ^^^ plane 8 16 j)
    else if j < 15 && t.testBit j then
      v &&& (plane 8 16 j ||| (units 8 16 ^^^ plane 8 16 (j+1)))
    else v

theorem restrict_hit {t a b y : ℕ} (hy : y < 2^16)
    (ht : ∀ j < 15, t.testBit j = true → y.testBit (j+1) = true → y.testBit j = true)
    (ha : ∀ j < 16, a.testBit j = true → y.testBit j = true)
    (hb : ∀ j < 16, b.testBit j = true → y.testBit j = false)
    (n) (hn : n ≤ 16) : (restrict t a b n).testBit (8*y) = true := by
  have hu := test_units 7 16 _ hy
  induction n with
  | zero => exact hu
  | succ j ih =>
    specialize ih (by omega)
    rw [restrict]
    split
    next h => simp [ih, test_plane hy hn, ha j hn h]
    split
    next h => simp [ih, hu, test_plane hy hn, hb j hn h]
    split
    next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, test_plane hy hn,
        test_plane hy (Nat.succ_lt_succ h.1), ih, hu]
      cases e : y.testBit (j+1)
      · simp
      · simp [ht j h.1 h.2 e]
    exact ih

def perm (p : Rows) :=
  Catalog.every (fun i => p i < 11 && Catalog.every (fun j => p j != p i) i) 11

theorem perm_spec {p} (hp : perm p = true) :
    (∀ i < 11, p i < 11) ∧ Set.InjOn p ↑(range 11) ∧ (range 11).image p = range 11 := by
  simp only [perm, Catalog.every_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
  have inj : Set.InjOn p ↑(range 11) := by
    intro i hi j hj h
    rcases lt_trichotomy i j with e | e | e
    · exact False.elim ((hp j (mem_range.mp hj)).2 i e h)
    · exact e
    · exact False.elim ((hp i (mem_range.mp hi)).2 j e h.symm)
  refine ⟨fun i hi => (hp i hi).1, inj, eq_of_subset_of_card_le ?_ ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hp i (mem_range.mp hi)).1
  rw [card_image_of_injOn inj]

def search (g : Rows) (l : Matching) (p : Rows) (endTest : Rows → Bool) :
    ℕ → Rows → Rows → ℕ → Rows → Bool
  | 0, z, _, _, _ => endTest z
  | i+1, z, c, t, avail =>
    sweep (fun y => search g l p endTest i (fun j => if j = p i then y else z j)
      (update c y) (tied t y) (fun j => avail j &&& exactWord y (target g l (p i) j)))
      128 (avail (p i) &&& restrict t (force i c) (c 5) 16)

def start (g : Rows) (l : Matching) (p : Rows) (endTest : Rows → Bool) :=
  perm p && search g l p endTest 11 (fun _ => 0) baseCounts 32767
    (fun j => exactWord 65535 (target g l j j))

theorem search_sound {g l p x} (d : Design g l x) (o : Ordered p x)
    {endTest} (hc : start g l p endTest = true) :
    ∃ z, endTest z = true ∧ ∀ j < 11, z j = x j := by
  obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb,inj,onto⟩ := perm_spec hp
  let s (n w) := total (fun k => bit (x (p k)) w) n
  have ss (n w) : s n w ≤ n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Nat.add_le_add ih (bit_le _ _)
  have st (w) (hw : w < 16) : s 11 w = 5 := by
    unfold s
    rw [← d.columns w hw, total_eq, total_eq]
    exact (sum_image (f := fun i => bit (x i) w) inj).symm.trans (by rw [onto])
  have work (n) (hn : n ≤ 11) (z c : Rows) (t : ℕ) (v : Rows)
      (hz : ∀ k < 11, n ≤ k → z (p k) = x (p k))
      (hw : ∀ w < 16, ∀ k, (c k).testBit w = true ↔ k + s n w ≤ 5)
      (ht : ∀ j < 15, t.testBit j = true → ∀ k < 11, n ≤ k →
        (x (p k)).testBit j = (x (p k)).testBit (j+1))
      (hv : ∀ j < 11, (v j).testBit (8*x j) = true)
      (he : search g l p endTest n z c t v = true) :
      ∃ z, endTest z = true ∧ ∀ j < 11, z j = x j := by
    induction n generalizing z c t v with
    | zero =>
      refine ⟨z, he, ?_⟩
      intro j hj
      have mj := mem_range.mpr hj
      rw [← onto] at mj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp mj
      exact hz k (mem_range.mp hk) (by omega)
    | succ i ih =>
      have hi := hb i hn
      let y := x (p i)
      have sy (w) : s (i+1) w = s i w + bit y w := rfl
      have mask16 (w) (h : w < 16) : (65535 : ℕ).testBit w = true := by
        exact (Nat.testBit_two_pow_sub_one 16 w).trans (decide_eq_true h)
      have ha (j) (hj : j < 16) (e : (force i c).testBit j = true) : y.testBit j = true := by
        unfold force at e
        split at e
        next h =>
          rw [Nat.testBit_xor, mask16 j hj] at e
          by_contra hno
          have := ss i j
          have h0 := (hw j hj (5-i)).mpr (by rw [sy, bit]; simp [hno]; omega)
          simp [h0] at e
        next => simp at e
      have hd (j) (hj : j < 16) (e : (c 5).testBit j = true) : y.testBit j = false := by
        have h0 := (hw j hj 5).mp e
        rw [sy, bit] at h0
        cases hy : y.testBit j <;> simp [hy] at h0 ⊢
      rw [search] at he
      have hnext := sweep_hit he (j := y) (by
        rw [Nat.testBit_and, hv _ hi, Bool.true_and]
        exact restrict_hit (d.bound _ hi) (fun j hj h => o i hn j hj (ht j hj h)) ha hd 16 le_rfl)
      refine ih (by omega) _ _ _ _ ?_ ?_ ?_ ?_ hnext
      · intro k hk hik
        split
        next e => rw [e]
        next ne => exact hz k hk (by by_contra! h; exact ne (congrArg p (by omega)))
      · intro w hw' k
        have h0 := hw w hw'
        have h5 : s (i+1) w ≤ 5 := by
          have mono (n) (hn : n ≤ 11) : s n w ≤ 5 := by
            have hh : s n w ≤ s 11 w := by
              unfold s; rw [total_eq,total_eq]
              exact sum_le_sum_of_subset (range_mono hn)
            rwa [st w hw'] at hh
          exact mono _ hn
        cases k with
        | zero => simp [update, mask16 w hw']; rw [sy] at h5; omega
        | succ k =>
          rw [update, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, h0, h0, sy, bit]
          cases hy : y.testBit w <;> simp; omega
      · intro j hj e k hk hik
        rw [tied, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, Nat.testBit_xor,
          Nat.testBit_shiftRight, add_comm 1] at e
        by_cases f : k = i
        · subst k
          have h15 := (Nat.testBit_two_pow_sub_one 15 j).trans (decide_eq_true hj)
          change (32767 : ℕ).testBit j = true at h15
          change y.testBit j = y.testBit (j+1)
          rw [h15] at e
          cases a : y.testBit j <;> cases b : y.testBit (j+1) <;> simp_all only [Bool.xor_true,
            Bool.xor_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, and_false]
        exact ht j hj e.1 k hk (by omega)
      · intro j hj
        rw [Nat.testBit_and, hv j hj, Bool.true_and]
        exact exact_hit (d.bound _ hj) (d.dot _ hi _ hj)
  refine work 11 le_rfl _ _ _ _ (by intros; omega) ?_ (by intros; omega) ?_ hs
  · intro w hw k
    rw [st w hw]
    cases k with
    | zero => exact iff_of_true ((Nat.testBit_two_pow_sub_one 16 w).trans (decide_eq_true hw)) le_rfl
    | succ k => simp [baseCounts]
  · intro j hj
    apply exact_hit (d.bound j hj)
    have h := d.dot j hj j hj
    rw [Nat.and_self] at h
    exact (count_ones 16 _).trans h

theorem live {g l x} (d : Design g l x) (w) (hw : w < 16) :
    ∃ y < 2^16, legal (record g x) w y := by
  let a := record g x
  let i := (choices a w).log2
  have hh : (choices a w).testBit i = true := Nat.testBit_log2 (d.alive w hw)
  have he : (units 8 16).testBit i = true := by
    have hc := hh
    simp only [choices, merge_test, Nat.testBit_and, Bool.and_eq_true] at hc
    exact (Bool.and_eq_true_iff.mp ((Nat.testBit_and _ _ _).symm.trans hc.1.1.1)).2
  let y := i / 8
  let j := i % 8
  have hij : 8*y+j = i := Nat.div_add_mod _ _
  have hj : j < 8 := Nat.mod_lt _ (by decide)
  rw [units_eq, ← hij] at he
  have h1 (t : ℕ) (_ : t < 2^16) : 1 < 2^8 := by decide
  have hy : y < 2^16 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow ((Lanes.bound (f := fun _ => 1) h1).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))] at he
    contradiction
  rw [Lanes.read (f := fun _ => 1) h1 hy hj] at he
  have h0 : j = 0 := by
    by_contra h
    rw [Nat.testBit_lt_two_pow (by exact Nat.one_lt_two_pow h)] at he
    contradiction
  rw [h0, Nat.add_zero] at hij
  refine ⟨y,hy,(choices_iff (a := a) (w := w) (y := y) hy (le_refl _)
    (by simp [a,record,Instance.r]) (by change 11 ≤ 12; decide) ?_).mp (by rwa [hij])⟩
  intro k hk
  simp [a, record, Instance.r] at hk
  change (List.replicate 11 (11 : ℕ))[k]! ≤ 12
  rw [getElem!_pos _ _ (by simpa using hk), List.getElem_replicate]
  decide

def limit (m c : ℕ) := ge 7 16 (c * units 8 16) (countWord 8 16 m)

def screen (g x : Rows) (w : ℕ) :=
  let m := mask (fun i => (x i).testBit w) 11
  let b := exactWord 65535 6 &&& (units 8 16 ^^^ plane 8 16 w)
  merge (fun i => limit (x i)
    ((if m.testBit i then 3 else 5) - countBits 11 (g i &&& m))) b 11

theorem screen_live {g l x} (d : Design g l x) (w) (hw : w < 16) : screen g x w ≠ 0 := by
  obtain ⟨y,hy,h⟩ := live d w hw
  let m := mask (fun i => (x i).testBit w) 11
  have hm : traceAt (record g x) w = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 11 <;> simp [traceAt, m, test_mask, record, Instance.r, hi]
  have h5 : countBits 11 m = 5 := by
    rw [← d.columns w hw, countBits, total_eq, total_eq]
    exact sum_congr rfl fun i hi => by simp [m, bit, test_mask, mem_range.mp hi]
  simp only [legal, hm, show (record g x).b = 16 from rfl, show (record g x).r = 11 from rfl,
    h5, show (record g x).d = 11 from rfl, show (record g x).n = 28 from rfl] at h
  have h6 : countBits 16 y = 6 := by omega
  have hz : y.testBit w = false := by
    have e := h.1.2
    rw [countBits, total_eq] at e
    have b := (single_le_sum (f := bit (blocked (record g x) w &&& y))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hw)).trans e
    cases t : y.testBit w
    · rfl
    simp [bit, t, blocked, test_mask, record, Instance.b, Instance.r, hw] at b
  suffices (screen g x w).testBit (8*y) = true by intro he; simp [he] at this
  rw [screen, merge_test, Nat.testBit_and, exact_hit (m := 65535) hy ((count_ones 16 y).trans h6),
    Nat.testBit_xor, test_units 7 16 _ hy, test_plane hy hw, hz]
  refine ⟨rfl, ?_⟩
  intro i hi
  have hc := h.2 i hi
  have hdeg : (record g x).deg[i]! = 11 := by
    change (List.replicate 11 (11 : ℕ))[i]! = 11
    rw [getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]
  rw [hdeg] at hc
  simp [record, hi, h6] at hc
  let c := (if m.testBit i then 3 else 5) - countBits 11 (g i &&& m)
  have hle : countBits 16 (x i &&& y) ≤ c := by unfold c; split <;> split at hc <;> omega
  change (limit (x i) c).testBit _ = true
  rw [limit, scalar, countWord_eq, test_ge (p := 7) hy (fun _ _ => by unfold c; split <;> omega)
    (fun j _ => by have := count_le 16 (x i &&& j); omega), decide_eq_true_eq]
  exact hle

def reject (g x : Rows) :=
  !(Catalog.every (fun w => screen g x w != 0) 16)

theorem reject_sound {g l p x} (d : Design g l x) (o : Ordered p x)
    (hc : start g l p (reject g) = true) : False := by
  obtain ⟨z,hz,he⟩ := search_sound d o hc
  have hz' : Design g l z := by
    have same : record g z = record g x := by
      unfold record
      rw [List.map_congr_left (show ∀ j ∈ List.range 11, z j = x j from
        fun _ hj => he _ (List.mem_range.mp hj))]
    refine ⟨fun i hi => he i hi ▸ d.bound i hi, fun i hi j hj => ?_, fun w hw => ?_, ?_, ?_⟩
    · rw [he i hi, he j hj]; exact d.dot i hi j hj
    · rw [← d.columns w hw, total_eq, total_eq]
      exact sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]
    · rw [same]; exact d.alive
    · rw [same]; exact d.safe
  have he' := (Catalog.every_eq (f := fun w => screen g z w != 0) (n := 16)).mpr
    (fun w hw => bne_iff_ne.mpr (screen_live hz' w hw))
  simp [reject, he'] at hz

open Generate Catalog

-- A 48-bit entry is a row permutation or eleven coefficients and a positive threshold.
def plans : ℕ → ℕ
  | 0 => 0x0
  | 1 => 0x26a54901837
  | 2 => (number ["3+k=Q%ZSjTE#X?f;.8`T/X"])
  | 3 => (number ["R+o(<Js2[+AZ9E=oDu+>?e[2j3dU6GAgxibil7e%HC-)8^^ZuE","*P&RBY_A'vGkcdws*UFH2gKuWoG=GdjD41sS:)/X2O&)g1oL?b",
    "g&NHdv>Ri4d/"])
  | 4 => 0x359a0746812
  | 5 => 0x34795810a62
  | 6 => 0x0
  | 7 => 0x1782649a35
  | 8 => (number ["$stVPPqAnV6xujDFQ5HLtMA_g:MvqMxa?G;iAhMgNN.d,DALVU","(414cEp2]i$>THuVWDXO*wI?G#2o?@i8ONh94tFuLf'lK0?FvZ",
    "'>fLc?EcC%gw."])
  | 9 => 0x34792186a05
  | 10 => 0x0
  | 11 => (number ["K/gQalhuAOsL/Sr8?/x*uWhv[12&/8+ACM:6_)QJU#nkV"])
  | 12 => (number ["$?vPnn-)fBR_vNWuFC-EtD66l>/dbsadgTH?7tB/K<qq8"])
  | 13 => (number ["$EE2sJXxdtRpJ9;nbV?6Hr_R_Bu#IRADt-E)ouV0g&<PDgdO^q","dQD.fwafP/Dqn)gdi4(OHk$tU<EuCh3f?w4mKL-)Qq07-$RQq`",
    "?-RNI$=iVhEAA"])
  | 14 => (number ["8q5h%+UYaUl@9*]KA;Rqdw"])
  | 15 => (number ["&CJ[@vm.)Mw6i[2]hmhVZlhgdor&C,kXSPDXjqC(:aVAdj(LN8","'e%R)aMj<RC+Rub]CLA^bItBrdlmDO>VTkaDkZc0CZHgsB_A%.",
    ":>;@#LMGPt$n:"])
  | 16 => (number ["6*YYVXxI'of=SHdg6v)[)D"])
  | 17 => (number ["%$F_Fo<eT%vkP+N(BQ5G@iE1#d>4=bFhlNRY[G-YNCq1`"])
  | 18 => 0x26a54918037
  | 19 => (number ["%7<=Mtk)G2Hn('giaWjv6C>QwwZu'#`1?[k]^LSwh_c/O27;rB","EC)?<?.&QtJEa7YaMs6?[StEv7<0i_*=^>hELFQTh%tEmi=3,$",
    "O>;%vC=G:#Ps"])
  | 20 => (number ["X#A2C1g2Xl):G2g+.Rhi/wCZ0Y9GcX(60l%PHuNJi1hH"])
  | 21 => 0x127834056a9
  | 22 => 0x3784951a26
  | 23 => 0x158a7230496
  | 24 => 0x37015a48926
  | 25 => (number ["$-eXZ8uOprAK=G`i>[3#W+bWQ=S`X9OGL2q<MW_rd1[_41)CrQ","n=iP-=SG8h[,D1,XpAJ]TwPC.*,MI/TX+OboS($8EB6WOB)e0*",
    "Q%BffOw?sr1e+"])
  | 26 => (number ["T/X8Q68*PjjXNke43.TFBb8U`>4@2/2Le)LuQUM^s`X:7GHc8`","_S+@3?/CEX>5e;,3eGhbxvLcv'k]Ol:F(,>p>ipC<%41Mu6j'3",
    ")/j%%+IMMDu"])
  | 27 => (number ["jbpG^tTQU#7bx1_8Dd0(7KN:i]rA2h`G7xZiRt1KeeSU_+(Mj'",":Wa;,7WR8COlwv+nJUReIEs'))p-hr3Oo,'NWl`9(`LX@>)A[b",
    "&w<raE#n<L+="])
  | 28 => (number ["$%9_ef7ap)5^676MI8R`1?^"])
  | 29 => (number ["%QBwea_v#hP)=05DStlxB_:BCsOi60$H?44oO8xDcK^SK$d%;o","g,un'Uv:k8I8V?`t*uG9&<Jpv7Ee,W,Du]0K?,TduEp4iLei8T",
    ":k`*>`pv4+qs("])
  | 30 => (number ["+1tcN7j&RY/hn%_lJCIkNnd?Cdu2sB[AEbZ[7<d0_V('["])
  | 31 => 0x158a2730469
  | 32 => (number ["/;Goe^[b8KjvW*`HK:0e:2;'/v6FQDnwtq6Lh$<D^A^K"])
  | 33 => (number ["$-]A8/Dfjl4ij+LQfKWfQJ<#X.7</u#ixLo#j[w=YmKID[8mJ0","6tw92dc+tPM[Yu2F72d[%&m,+:RQJ[)wn0x1ba=&GZ,P1fvXgE",
    "0;?*LDUYM@1;#"])
  | 34 => (number ["$,4b^Zg*wZ>cM+xHjqOexuENH)-?hl.eIUw/x`_k3TQrwpPhu4","I>OKkQ@-$4#u9nsH`W7M=PaEt427SL1/o&H$dxYZFfHSIWu%Qp",
    "*>[[Wir@8%B$p"])
  | 35 => (number ["Ue0@1:dF.PR0+)He7u<.AC_bY;36aMUtZjvc,[?H(S$&"])
  | 36 => (number ["VVHtIx._tTU`6^IDm,?'C;Zl+W.Db`MU'%81=$;gLRxT"])
  | 37 => (number ["&VVaD^f/9jQ/JJen;i'sF>puM;%,cU:^2*<dv:Pe.G;XG:n)'@","[?dC>?p(*se.gdBXvJ(TS;B'X=TFP#K<][Rs98go:$M'a7+5&:",
    "W$sLw[U'b&%-"])
  | 38 => (number ["lM%v/X)TGA)FY.fAauc=BKObZT<s%ZV(1enfABB<;tvoX<@l23","9%Ki?tOIpNoj=]p-pEdKHZ%Y3=)Ai(rg%74Y8U_PcvODhtslFo",
    "j93Nr8^2ap@"])
  | 39 => (number ["$u>H('w+>jp)R%XU`@._*cc8H,>UQ7*[HbEE@c;Sq8*?2>/n6h","tq,FIY,:-7sMi8.ehBeE.9N]2`L6u^`&<rnd]=NM)7V,$o%B><",
    "TvD+6CLUl9%?0"])
  | 40 => 0x1963a582407
  | _ => 0

def hintA (i j : ℕ) := unpack 48 (plans i) j
def orderA (i j : ℕ) := unpack 4 (hintA i j)

def byCut (i j : ℕ) := (hintA i j >>> 44) != 0

def goodCuts (i : ℕ) :=
  every (fun j => !byCut i j || cutAt i j (hintA i j)) (matrices (graph11 i)).length

theorem cutsChecked : every goodCuts 41 = true := by decide +kernel

theorem cuts_sound {i j} (hi : i < 41) (hj : j < (matrices (graph11 i)).length)
    {x} (d : Design (graph11 i) (atMatch i j) x) : byCut i j = false := by
  have hh := every_eq.mp (every_eq.mp cutsChecked _ hi) _ hj
  simp only [Bool.or_eq_true, Bool.not_eq_true', cutAt, decide_eq_true_eq] at hh
  exact hh.resolve_right (cut_sound d _ _)

def testA (ij : ℕ) :=
  let i := ij / 16
  let j := ij % 16
  start (graph11 i) (atMatch i j) (orderA i j) (reject (graph11 i))

theorem testA_sound {i j} (hj : j < 16) {x} (d : Design (graph11 i) (atMatch i j) x)
    (o : Ordered (orderA i j) x) (h : testA (i*16+j) = true) : False := by
  unfold testA at h
  rw [show (i*16+j)/16 = i by omega, show (i*16+j)%16 = j by omega] at h
  exact reject_sound d o h

open Generate

def bin (p z : Rows) (k b : ℕ) :=
  ((z (p 7) + z (p 6) * 65536 + z (p 5) * 4294967296) * k % 1000000007) % b

def splitSearch (g : Rows) (l : Matching) (p : Rows) (k b a : ℕ) :
    ℕ → Rows → Rows → ℕ → Rows → Bool
  | 0, z, _, _, _ => reject g z
  | i+1, z, c, t, v =>
    if i == 4 then bin p z k b != a || search g l p (reject g) (i+1) z c t v else
    sweep (fun y => splitSearch g l p k b a i (fun j => if j = p i then y else z j)
      (update c y) (tied t y) (fun j => v j &&& exactWord y (target g l (p i) j)))
      128 (v (p i) &&& restrict t (force i c) (c 5) 16)

theorem collect {b : ℕ} (hb : 0 < b) (f : ℕ → ℕ → Bool) (g : ℕ → Bool)
    (imp : ∀ y, (∀ a < b, f a y = true) → g y = true)
    (n w) (h : ∀ a < b, sweep (f a) n w = true) : sweep g n w = true := by
  induction n generalizing w with
  | zero => exact h 0 hb
  | succ n ih =>
    by_cases hw : w = 0
    · simp [sweep, hw]
    simp only [sweep, beq_eq_false_iff_ne.mpr hw, Bool.false_or, Bool.and_eq_true] at h ⊢
    exact ⟨imp _ fun a ha => (h a ha).1, ih _ fun a ha => (h a ha).2⟩

theorem reunite {b : ℕ} (hb : 0 < b) (g l p k n z c t v)
    (h : ∀ a < b, splitSearch g l p k b a n z c t v = true) :
    search g l p (reject g) n z c t v = true := by
  induction n generalizing z c t v with
  | zero => exact h 0 hb
  | succ i ih =>
    by_cases hi : i = 4
    · specialize h (bin p z k b) (Nat.mod_lt _ hb)
      simpa only [splitSearch, hi, beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_or] using h
    simp only [splitSearch, beq_eq_false_iff_ne.mpr hi, Bool.false_eq_true, ↓reduceIte] at h
    rw [search]
    exact collect hb _ _ (fun y => ih _ _ _ _) _ _ h

def segment (ij k b a : ℕ) :=
  let i := ij / 16
  let j := ij % 16
  let g := graph11 i
  let l := atMatch i j
  let p := orderA i j
  perm p && splitSearch g l p k b a 11 (fun _ => 0) baseCounts 32767
    (fun s => exactWord 65535 (target g l s s))

theorem segments {ij k b} (hb : 0 < b) (h : ∀ a < b, segment ij k b a = true) :
    testA ij = true := by
  simp only [segment, Bool.and_eq_true] at h
  exact Bool.and_eq_true_iff.mpr ⟨(h 0 hb).1,reunite hb _ _ _ k _ _ _ _ _ (fun a ha => (h a ha).2)⟩
