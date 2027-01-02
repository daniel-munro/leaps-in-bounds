module

public import LeapsInBounds.Proofs.BookRamsey518.Core

@[expose] public section

/-!
# Suppressing an exceptional vertex creates no triangles or squares
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


theorem core_red {o i : V} (hi : i ∈ core A o) : A o i = 1 := (core_iff.mp hi).1
theorem rare_ne_core {o t i : V} (ht : t ∈ Rare A o) (hi : i ∈ core A o) : t ≠ i :=
  fun e => (mem_sdiff.mp hi).2 (e ▸ ht)

theorem chord {o a b c : V} (cl : clear A o) (oa : A o a = 1) (ob : A o b = 1)
    (oc : A o c = 1) (ab : A a b = 1) (ac : A a c = 1) : A b c = 0 :=
  cl _ oa b (mem_redCommon.mpr ⟨ob,ab⟩) c (mem_redCommon.mpr ⟨oc,ac⟩)

variable (h : Avoiding 4 17 A) {o : V} (hk : deg A o = 18)
    (hm : ∀ i, deg A i ≤ deg A o) (cl : clear A o)
include h hk hm cl

theorem must_old {a b i j : V} (ha : a ∈ core A o) (hb : b ∈ core A o)
    (ab : shortcut A o a b) (hi : i ∈ core A o) (ia : i ≠ a) (ib : i ≠ b)
    (ij : joined A o i j) : A i j = 1 := by
  rcases ij with e|⟨_,t,ht,ti,_⟩
  · exact e
  obtain ⟨u,_,one,eq,_⟩ := ends h hk hm cl ha hb ab
  rw [one,mem_singleton] at ht
  subst t
  have im := mem_redCommon.mpr ⟨core_red hi,ti⟩
  simp [eq,ia,ib] at im

theorem short3 {a b c : V} (ha : a ∈ core A o) (hb : b ∈ core A o)
    (hc : c ∈ core A o) (ab : shortcut A o a b) (bc : joined A o b c)
    (ca : joined A o c a) : False := by
  have k := join_ne h ca
  have l := (join_ne h bc).symm
  have ca' := must_old h hk hm cl ha hb ab hc k l ca
  have cb := must_old h hk hm cl ha hb ab hc k l (flip_join h bc)
  obtain ⟨t,ht,_,_,ta,tb,_⟩ := ends h hk hm cl ha hb ab
  have ot := (rare_iff.mp ht).1
  have oa := core_red ha
  have ob := core_red hb
  have oc := core_red hc
  exact no4 h hk.ge ot oa oc ob ta tb (rev h ca') cb
    (chord cl oa ot oc (rev h ta) (rev h ca')) (chord cl ot oa ob ta tb)
    (rare_ne_core ht hc) ab.1

theorem no_new_tri {a b c : V} (ha : a ∈ core A o) (hb : b ∈ core A o)
    (hc : c ∈ core A o) (ab : joined A o a b) (bc : joined A o b c)
    (ca : joined A o c a) : False := by
  rcases ab with ab|s
  · rcases bc with bc|s
    · rcases ca with ca|s
      · have z := chord cl (core_red ha) (core_red hb) (core_red hc) ab (rev h ca)
        omega
      · exact short3 h hk hm cl hc ha hb s (Or.inl ab) (Or.inl bc)
    · exact short3 h hk hm cl hb hc ha s ca (Or.inl ab)
  · exact short3 h hk hm cl ha hb hc s bc ca

theorem short4 {a b c d : V} (ha : a ∈ core A o) (hb : b ∈ core A o)
    (hc : c ∈ core A o) (hd : d ∈ core A o) (ac : a ≠ c) (bd : b ≠ d)
    (ab : shortcut A o a b) (bc : joined A o b c) (cd : joined A o c d)
    (da : joined A o d a) : False := by
  have k := (join_ne h bc).symm
  have l := join_ne h da
  have cb := must_old h hk hm cl ha hb ab hc ac.symm k (flip_join h bc)
  have dc := must_old h hk hm cl ha hb ab hd l bd.symm (flip_join h cd)
  have da' := must_old h hk hm cl ha hb ab hd l bd.symm da
  obtain ⟨t,ht,_,_,ta,tb,rt⟩ := ends h hk hm cl ha hb ab
  have ot := (rare_iff.mp ht).1
  have oa := core_red ha
  have ob := core_red hb
  have oc := core_red hc
  have od := core_red hd
  exact no5 h hk.ge rt ot oa od oc ob ta tb (rev h da') dc cb
    (chord cl oa ot od (rev h ta) (rev h da'))
    (chord cl ob ot oc (rev h tb) (rev h cb))
    (chord cl od oa oc da' dc) (chord cl ot oa ob ta tb)
    (chord cl oc od ob (rev h dc) cb)
    (rare_ne_core ht hd) (rare_ne_core ht hc) ac ab.1 bd.symm

theorem no_new_sq {a b c d : V} (ha : a ∈ core A o) (hb : b ∈ core A o)
    (hc : c ∈ core A o) (hd : d ∈ core A o) (ac : a ≠ c) (bd : b ≠ d)
    (ab : joined A o a b) (bc : joined A o b c) (cd : joined A o c d)
    (da : joined A o d a) : False := by
  rcases ab with ab|s
  · rcases bc with bc|s
    · rcases cd with cd|s
      · rcases da with da|s
        · have oa := core_red ha
          have ob := core_red hb
          have oc := core_red hc
          have od := core_red hd
          exact no4 h hk.ge oa ob oc od ab (rev h da) bc cd
            (chord cl ob oa oc (rev h ab) bc)
            (chord cl oa ob od ab (rev h da)) ac bd
        · exact short4 h hk hm cl hd ha hb hc bd.symm ac s (Or.inl ab) (Or.inl bc) (Or.inl cd)
      · exact short4 h hk hm cl hc hd ha hb ac.symm bd.symm s da (Or.inl ab) (Or.inl bc)
    · exact short4 h hk hm cl hb hc hd ha bd ac.symm s cd da (Or.inl ab)
  · exact short4 h hk hm cl ha hb hc hd ac bd s bc cd da

end LeapsInBounds.Proofs.BookRamsey518
