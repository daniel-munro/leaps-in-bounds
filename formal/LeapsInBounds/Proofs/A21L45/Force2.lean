import LeapsInBounds.Proofs.A21L45.Spec
namespace A21L45
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
/-- Equality in an odd norm inequality forces every unmarked distance. -/
theorem force2 {x : Code} {i j : R} (g : Good x) (ej : D x i j = 16)
    (hi : deg x 16 i = 3) (hj : deg x 16 j = 2)
    (ca : deg x 14 i = 2) (cb : 6 ≤ deg x 14 j) : Pattern2 := by
  obtain ⟨k,l,jk,jl,kl,ek,el⟩ := otherArms x ej hi
  obtain ⟨u,ui,eu⟩ := extraArm (i := i) hj
  obtain ⟨fa,ia,ha⟩ := pick14 i 2 (by omega : (2:ℤ) ≤ deg x 14 i)
  obtain ⟨fb,ib,hb⟩ := pick14 j 6 (by omega : (6:ℤ) ≤ deg x 14 j)
  have ji := (Dsymm x j i).trans ej
  let a0 := fa 0
  have ea0 : D x i a0 = 14 := ha _
  let a1 := fa 1
  have ea1 : D x i a1 = 14 := ha _
  let b0 := fb 0
  have eb0 : D x j b0 = 14 := hb _
  let b1 := fb 1
  have eb1 : D x j b1 = 14 := hb _
  let b2 := fb 2
  have eb2 : D x j b2 = 14 := hb _
  let b3 := fb 3
  have eb3 : D x j b3 = 14 := hb _
  let b4 := fb 4
  have eb4 : D x j b4 = 14 := hb _
  let b5 := fb 5
  have eb5 : D x j b5 = 14 := hb _
  have diu := (g i u ui.symm).1
  have dib0 := (g i b0 (sep ji eb0 (by decide))).1
  have dib1 := (g i b1 (sep ji eb1 (by decide))).1
  have dib2 := (g i b2 (sep ji eb2 (by decide))).1
  have dib3 := (g i b3 (sep ji eb3 (by decide))).1
  have dib4 := (g i b4 (sep ji eb4 (by decide))).1
  have dib5 := (g i b5 (sep ji eb5 (by decide))).1
  have djk := (g j k jk).1
  have djl := (g j l jl).1
  have dja0 := (g j a0 (sep ej ea0 (by decide))).1
  have dja1 := (g j a1 (sep ej ea1 (by decide))).1
  have dkl := (g k l kl).1
  have dku := (g k u (sepAcross ej ek eu (by decide))).1
  have dka0 := (g k a0 (sep ek ea0 (by decide))).1
  have dka1 := (g k a1 (sep ek ea1 (by decide))).1
  have dkb0 := (g k b0 (sepAcross ej ek eb0 (by decide))).1
  have dkb1 := (g k b1 (sepAcross ej ek eb1 (by decide))).1
  have dkb2 := (g k b2 (sepAcross ej ek eb2 (by decide))).1
  have dkb3 := (g k b3 (sepAcross ej ek eb3 (by decide))).1
  have dkb4 := (g k b4 (sepAcross ej ek eb4 (by decide))).1
  have dkb5 := (g k b5 (sepAcross ej ek eb5 (by decide))).1
  have dlu := (g l u (sepAcross ej el eu (by decide))).1
  have dla0 := (g l a0 (sep el ea0 (by decide))).1
  have dla1 := (g l a1 (sep el ea1 (by decide))).1
  have dlb0 := (g l b0 (sepAcross ej el eb0 (by decide))).1
  have dlb1 := (g l b1 (sepAcross ej el eb1 (by decide))).1
  have dlb2 := (g l b2 (sepAcross ej el eb2 (by decide))).1
  have dlb3 := (g l b3 (sepAcross ej el eb3 (by decide))).1
  have dlb4 := (g l b4 (sepAcross ej el eb4 (by decide))).1
  have dlb5 := (g l b5 (sepAcross ej el eb5 (by decide))).1
  have dua0 := (g u a0 (sepAcross ej ea0 eu (by decide)).symm).1
  have dua1 := (g u a1 (sepAcross ej ea1 eu (by decide)).symm).1
  have dub0 := (g u b0 (sep eu eb0 (by decide))).1
  have dub1 := (g u b1 (sep eu eb1 (by decide))).1
  have dub2 := (g u b2 (sep eu eb2 (by decide))).1
  have dub3 := (g u b3 (sep eu eb3 (by decide))).1
  have dub4 := (g u b4 (sep eu eb4 (by decide))).1
  have dub5 := (g u b5 (sep eu eb5 (by decide))).1
  have da0a1 := (g a0 a1 (fun eq => (by decide : (0 : Fin 2) ≠ 1) (ia eq))).1
  have da0b0 := (g a0 b0 (sepAcross ej ea0 eb0 (by decide))).1
  have da0b1 := (g a0 b1 (sepAcross ej ea0 eb1 (by decide))).1
  have da0b2 := (g a0 b2 (sepAcross ej ea0 eb2 (by decide))).1
  have da0b3 := (g a0 b3 (sepAcross ej ea0 eb3 (by decide))).1
  have da0b4 := (g a0 b4 (sepAcross ej ea0 eb4 (by decide))).1
  have da0b5 := (g a0 b5 (sepAcross ej ea0 eb5 (by decide))).1
  have da1b0 := (g a1 b0 (sepAcross ej ea1 eb0 (by decide))).1
  have da1b1 := (g a1 b1 (sepAcross ej ea1 eb1 (by decide))).1
  have da1b2 := (g a1 b2 (sepAcross ej ea1 eb2 (by decide))).1
  have da1b3 := (g a1 b3 (sepAcross ej ea1 eb3 (by decide))).1
  have da1b4 := (g a1 b4 (sepAcross ej ea1 eb4 (by decide))).1
  have da1b5 := (g a1 b5 (sepAcross ej ea1 eb5 (by decide))).1
  have db0b1 := (g b0 b1 (fun eq => (by decide : (0 : Fin 6) ≠ 1) (ib eq))).1
  have db0b2 := (g b0 b2 (fun eq => (by decide : (0 : Fin 6) ≠ 2) (ib eq))).1
  have db0b3 := (g b0 b3 (fun eq => (by decide : (0 : Fin 6) ≠ 3) (ib eq))).1
  have db0b4 := (g b0 b4 (fun eq => (by decide : (0 : Fin 6) ≠ 4) (ib eq))).1
  have db0b5 := (g b0 b5 (fun eq => (by decide : (0 : Fin 6) ≠ 5) (ib eq))).1
  have db1b2 := (g b1 b2 (fun eq => (by decide : (1 : Fin 6) ≠ 2) (ib eq))).1
  have db1b3 := (g b1 b3 (fun eq => (by decide : (1 : Fin 6) ≠ 3) (ib eq))).1
  have db1b4 := (g b1 b4 (fun eq => (by decide : (1 : Fin 6) ≠ 4) (ib eq))).1
  have db1b5 := (g b1 b5 (fun eq => (by decide : (1 : Fin 6) ≠ 5) (ib eq))).1
  have db2b3 := (g b2 b3 (fun eq => (by decide : (2 : Fin 6) ≠ 3) (ib eq))).1
  have db2b4 := (g b2 b4 (fun eq => (by decide : (2 : Fin 6) ≠ 4) (ib eq))).1
  have db2b5 := (g b2 b5 (fun eq => (by decide : (2 : Fin 6) ≠ 5) (ib eq))).1
  have db3b4 := (g b3 b4 (fun eq => (by decide : (3 : Fin 6) ≠ 4) (ib eq))).1
  have db3b5 := (g b3 b5 (fun eq => (by decide : (3 : Fin 6) ≠ 5) (ib eq))).1
  have db4b5 := (g b4 b5 (fun eq => (by decide : (4 : Fin 6) ≠ 5) (ib eq))).1
  have bound := oddBound x [(i,4),(j,5),(k,1),(l,1),(u,2),(a0,1),(a1,1),(b0,1),(b1,1),(b2,1),(b3,1),(b4,1),(b5,1)] (by norm_num [mass])
  simp only [gram,against,dot_dist,ej,ek,el,eu,ea0,ea1,eb0,eb1,eb2,eb3,eb4,eb5] at bound
  have t0 := emptyTail
  have t1 := force10 4 (by decide) db4b5 t0
  have t2 := force10 4 (by decide) db3b5 t1
  have t3 := force10 4 (by decide) db3b4 t2
  have t4 := force10 4 (by decide) db2b5 t3
  have t5 := force10 4 (by decide) db2b4 t4
  have t6 := force10 4 (by decide) db2b3 t5
  have t7 := force10 4 (by decide) db1b5 t6
  have t8 := force10 4 (by decide) db1b4 t7
  have t9 := force10 4 (by decide) db1b3 t8
  have t10 := force10 4 (by decide) db1b2 t9
  have t11 := force10 4 (by decide) db0b5 t10
  have t12 := force10 4 (by decide) db0b4 t11
  have t13 := force10 4 (by decide) db0b3 t12
  have t14 := force10 4 (by decide) db0b2 t13
  have t15 := force10 4 (by decide) db0b1 t14
  have t16 := force10 4 (by decide) da1b5 t15
  have t17 := force10 4 (by decide) da1b4 t16
  have t18 := force10 4 (by decide) da1b3 t17
  have t19 := force10 4 (by decide) da1b2 t18
  have t20 := force10 4 (by decide) da1b1 t19
  have t21 := force10 4 (by decide) da1b0 t20
  have t22 := force10 4 (by decide) da0b5 t21
  have t23 := force10 4 (by decide) da0b4 t22
  have t24 := force10 4 (by decide) da0b3 t23
  have t25 := force10 4 (by decide) da0b2 t24
  have t26 := force10 4 (by decide) da0b1 t25
  have t27 := force10 4 (by decide) da0b0 t26
  have t28 := force10 4 (by decide) da0a1 t27
  have t29 := force10 8 (by decide) dub5 t28
  have t30 := force10 8 (by decide) dub4 t29
  have t31 := force10 8 (by decide) dub3 t30
  have t32 := force10 8 (by decide) dub2 t31
  have t33 := force10 8 (by decide) dub1 t32
  have t34 := force10 8 (by decide) dub0 t33
  have t35 := force10 8 (by decide) dua1 t34
  have t36 := force10 8 (by decide) dua0 t35
  have t37 := force10 4 (by decide) dlb5 t36
  have t38 := force10 4 (by decide) dlb4 t37
  have t39 := force10 4 (by decide) dlb3 t38
  have t40 := force10 4 (by decide) dlb2 t39
  have t41 := force10 4 (by decide) dlb1 t40
  have t42 := force10 4 (by decide) dlb0 t41
  have t43 := force10 4 (by decide) dla1 t42
  have t44 := force10 4 (by decide) dla0 t43
  have t45 := force10 8 (by decide) dlu t44
  have t46 := force10 4 (by decide) dkb5 t45
  have t47 := force10 4 (by decide) dkb4 t46
  have t48 := force10 4 (by decide) dkb3 t47
  have t49 := force10 4 (by decide) dkb2 t48
  have t50 := force10 4 (by decide) dkb1 t49
  have t51 := force10 4 (by decide) dkb0 t50
  have t52 := force10 4 (by decide) dka1 t51
  have t53 := force10 4 (by decide) dka0 t52
  have t54 := force10 8 (by decide) dku t53
  have t55 := force10 4 (by decide) dkl t54
  have t56 := force10 20 (by decide) dja1 t55
  have t57 := force10 20 (by decide) dja0 t56
  have t58 := force10 20 (by decide) djl t57
  have t59 := force10 20 (by decide) djk t58
  have t60 := force10 16 (by decide) dib5 t59
  have t61 := force10 16 (by decide) dib4 t60
  have t62 := force10 16 (by decide) dib3 t61
  have t63 := force10 16 (by decide) dib2 t62
  have t64 := force10 16 (by decide) dib1 t63
  have t65 := force10 16 (by decide) dib0 t64
  have t66 := force10 32 (by decide) diu t65
  refine ⟨x i, x j, x k, x l, x u, x a0, x a1, x b0, x b1, x b2, x b3, x b4, x b5,
    ej, ek, el, eu, ea0, ea1, eb0, eb1, eb2, eb3, eb4, eb5, ?_⟩
  apply t66.2
  omega
end A21L45
