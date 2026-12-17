import LeapsInBounds.Proofs.A21L45.Choice20
import LeapsInBounds.Proofs.A21L45.Pop20
import LeapsInBounds.Proofs.A21L45.Realize2

namespace A21L45.Energy.C20
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem excluded : ¬ Lift2 0 := by
  intro h
  obtain ⟨i,c,K,A,B,hist,hk,ha,hb,hka,hkb,hab⟩ := realize2 h
  have hm := mult hist
  rcases chooseKA (pop K (profileOf c vs i) kQ0) (pop K (profileOf c vs i) kQ1) (pop K (profileOf c vs i) kQ2) (pop K (profileOf c vs i) kQ3) (pop A (profileOf c vs i) aQ0) (pop A (profileOf c vs i) aQ1) (kpop hk hm) (apop ha hm) with ⟨zkQ0,zaQ0⟩|⟨zkQ1,zaQ0⟩
  · obtain ⟨wkQ0,hkQ0,pkQ0⟩ := pick zkQ0
    obtain ⟨waQ0,haQ0,paQ0⟩ := pick zaQ0
    rcases chooseB0 (pop B (profileOf c vs i) bQ0) (pop B (profileOf c vs i) bQ1) (pop B (profileOf c vs i) bQ2) (pop B (profileOf c vs i) bQ3) (pop B (profileOf c vs i) bQ4) (pop B (profileOf c vs i) bQ5) (pop B (profileOf c vs i) bQ6) (pop B (profileOf c vs i) bQ7) (pop B (profileOf c vs i) bQ8) (pop B (profileOf c vs i) bQ9) (pop B (profileOf c vs i) bQ10) (pop B (profileOf c vs i) bQ11) (pop B (profileOf c vs i) bQ12) (pop B (profileOf c vs i) bQ13) (pop B (profileOf c vs i) bQ14) (pop B (profileOf c vs i) bQ15) (pop B (profileOf c vs i) bQ16) (bpop hb hm) with zbQ8|zbQ3|zbQ9|zbQ13|zbQ12|⟨zbQ6,zbQ14⟩|⟨zbQ11,zbQ16⟩|⟨zbQ1,zbQ7⟩|zbQ2|⟨zbQ2,zbQ4⟩
    · obtain ⟨wbQ8,hbQ8,pbQ8⟩ := pick zbQ8
      exact cut0 hm (hk.anchor _ hkQ0) (hb.anchor _ hbQ8) (hkb _ hkQ0 _ hbQ8) pkQ0 pbQ8
    · obtain ⟨wbQ3,hbQ3,pbQ3⟩ := pick zbQ3
      exact cut1 hm (hk.anchor _ hkQ0) (hb.anchor _ hbQ3) (hkb _ hkQ0 _ hbQ3) pkQ0 pbQ3
    · obtain ⟨wbQ9,hbQ9,pbQ9⟩ := pick zbQ9
      exact cut2 hm (hk.anchor _ hkQ0) (hb.anchor _ hbQ9) (hkb _ hkQ0 _ hbQ9) pkQ0 pbQ9
    · obtain ⟨wbQ13,hbQ13,pbQ13⟩ := pick zbQ13
      exact cut3 hm (hk.anchor _ hkQ0) (hb.anchor _ hbQ13) (hkb _ hkQ0 _ hbQ13) pkQ0 pbQ13
    · obtain ⟨wbQ12,hbQ12,pbQ12⟩ := pick zbQ12
      exact cut4 hm (hk.anchor _ hkQ0) (hb.anchor _ hbQ12) (hkb _ hkQ0 _ hbQ12) pkQ0 pbQ12
    · obtain ⟨wbQ6,hbQ6,pbQ6⟩ := pick zbQ6
      obtain ⟨wbQ14,hbQ14,pbQ14⟩ := pick zbQ14
      exact cut5 hm (hk.anchor _ hkQ0) (ha.anchor _ haQ0) (hb.anchor _ hbQ6) (hb.anchor _ hbQ14) (hka _ hkQ0 _ haQ0) (hkb _ hkQ0 _ hbQ6) (hkb _ hkQ0 _ hbQ14) (hab _ haQ0 _ hbQ6) (hab _ haQ0 _ hbQ14) (hb.apart _ hbQ6 _ hbQ14 (diff pbQ6 pbQ14 (by decide +kernel))) pkQ0 paQ0 pbQ6 pbQ14
    · obtain ⟨wbQ11,hbQ11,pbQ11⟩ := pick zbQ11
      obtain ⟨wbQ16,hbQ16,pbQ16⟩ := pick zbQ16
      exact cut6 hm (hk.anchor _ hkQ0) (ha.anchor _ haQ0) (hb.anchor _ hbQ11) (hb.anchor _ hbQ16) (hka _ hkQ0 _ haQ0) (hkb _ hkQ0 _ hbQ11) (hkb _ hkQ0 _ hbQ16) (hab _ haQ0 _ hbQ11) (hab _ haQ0 _ hbQ16) (hb.apart _ hbQ11 _ hbQ16 (diff pbQ11 pbQ16 (by decide +kernel))) pkQ0 paQ0 pbQ11 pbQ16
    · obtain ⟨wbQ1,hbQ1,pbQ1⟩ := pick zbQ1
      obtain ⟨wbQ7,hbQ7,pbQ7⟩ := pick zbQ7
      exact cut7 hm (ha.anchor _ haQ0) (hb.anchor _ hbQ1) (hb.anchor _ hbQ7) (hab _ haQ0 _ hbQ1) (hab _ haQ0 _ hbQ7) (hb.apart _ hbQ1 _ hbQ7 (diff pbQ1 pbQ7 (by decide +kernel))) paQ0 pbQ1 pbQ7
    · obtain ⟨wbQ2,hbQ2,pbQ2,wbQ2x,hbQ2x,pbQ2x,dbQ2⟩ := pickTwo zbQ2
      exact cut8 hm (hb.anchor _ hbQ2) (hb.anchor _ hbQ2x) (hb.apart _ hbQ2 _ hbQ2x dbQ2) pbQ2 pbQ2x
    · obtain ⟨wbQ2,hbQ2,pbQ2⟩ := pick zbQ2
      obtain ⟨wbQ4,hbQ4,pbQ4⟩ := pick zbQ4
      exact cut9 hm (hb.anchor _ hbQ2) (hb.anchor _ hbQ4) (hb.apart _ hbQ2 _ hbQ4 (diff pbQ2 pbQ4 (by decide +kernel))) pbQ2 pbQ4
  · obtain ⟨wkQ1,hkQ1,pkQ1⟩ := pick zkQ1
    obtain ⟨waQ0,haQ0,paQ0⟩ := pick zaQ0
    rcases chooseB1 (pop B (profileOf c vs i) bQ0) (pop B (profileOf c vs i) bQ1) (pop B (profileOf c vs i) bQ2) (pop B (profileOf c vs i) bQ3) (pop B (profileOf c vs i) bQ4) (pop B (profileOf c vs i) bQ5) (pop B (profileOf c vs i) bQ6) (pop B (profileOf c vs i) bQ7) (pop B (profileOf c vs i) bQ8) (pop B (profileOf c vs i) bQ9) (pop B (profileOf c vs i) bQ10) (pop B (profileOf c vs i) bQ11) (pop B (profileOf c vs i) bQ12) (pop B (profileOf c vs i) bQ13) (pop B (profileOf c vs i) bQ14) (pop B (profileOf c vs i) bQ15) (pop B (profileOf c vs i) bQ16) (bpop hb hm) with zbQ11|zbQ10|zbQ9
    · obtain ⟨wbQ11,hbQ11,pbQ11⟩ := pick zbQ11
      exact cut10 hm (hk.anchor _ hkQ1) (ha.anchor _ haQ0) (hb.anchor _ hbQ11) (hka _ hkQ1 _ haQ0) (hkb _ hkQ1 _ hbQ11) (hab _ haQ0 _ hbQ11) pkQ1 paQ0 pbQ11
    · obtain ⟨wbQ10,hbQ10,pbQ10⟩ := pick zbQ10
      exact cut11 hm (hk.anchor _ hkQ1) (ha.anchor _ haQ0) (hb.anchor _ hbQ10) (hka _ hkQ1 _ haQ0) (hkb _ hkQ1 _ hbQ10) (hab _ haQ0 _ hbQ10) pkQ1 paQ0 pbQ10
    · obtain ⟨wbQ9,hbQ9,pbQ9⟩ := pick zbQ9
      exact cut12 hm (hk.anchor _ hkQ1) (ha.anchor _ haQ0) (hb.anchor _ hbQ9) (hka _ hkQ1 _ haQ0) (hkb _ hkQ1 _ hbQ9) (hab _ haQ0 _ hbQ9) pkQ1 paQ0 pbQ9
end A21L45.Energy.C20
