import LeapsInBounds.Proofs.A21L45.Choice21
import LeapsInBounds.Proofs.A21L45.Pop21
import LeapsInBounds.Proofs.A21L45.Realize2

namespace A21L45.Energy.C21
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem excluded : ¬ Lift2 1 := by
  intro h
  obtain ⟨i,c,K,A,B,hist,hk,ha,hb,hka,hkb,hab⟩ := realize2 h
  have hm := mult hist
  rcases chooseKA (pop K (profileOf c vs i) kQ0) (pop K (profileOf c vs i) kQ1) (pop A (profileOf c vs i) aQ0) (pop A (profileOf c vs i) aQ1) (kpop hk hm) (apop ha hm) with ⟨zkQ0,zaQ0⟩
  · obtain ⟨wkQ0,hkQ0,pkQ0⟩ := pick zkQ0
    obtain ⟨waQ0,haQ0,paQ0⟩ := pick zaQ0
    rcases chooseB0 (pop B (profileOf c vs i) bQ0) (pop B (profileOf c vs i) bQ1) (pop B (profileOf c vs i) bQ2) (pop B (profileOf c vs i) bQ3) (pop B (profileOf c vs i) bQ4) (pop B (profileOf c vs i) bQ5) (pop B (profileOf c vs i) bQ6) (pop B (profileOf c vs i) bQ7) (bpop hb hm) with zbQ3|⟨zbQ0,zbQ2⟩|⟨zbQ1,zbQ3⟩|⟨zbQ1,zbQ2⟩|⟨zbQ2,zbQ3⟩
    · obtain ⟨wbQ3,hbQ3,pbQ3,wbQ3x,hbQ3x,pbQ3x,dbQ3⟩ := pickTwo zbQ3
      exact cut0 hm (hb.anchor _ hbQ3) (hb.anchor _ hbQ3x) (hb.apart _ hbQ3 _ hbQ3x dbQ3) pbQ3 pbQ3x
    · obtain ⟨wbQ0,hbQ0,pbQ0⟩ := pick zbQ0
      obtain ⟨wbQ2,hbQ2,pbQ2⟩ := pick zbQ2
      exact cut1 hm (hk.anchor _ hkQ0) (ha.anchor _ haQ0) (hb.anchor _ hbQ0) (hb.anchor _ hbQ2) (hka _ hkQ0 _ haQ0) (hkb _ hkQ0 _ hbQ0) (hkb _ hkQ0 _ hbQ2) (hab _ haQ0 _ hbQ0) (hab _ haQ0 _ hbQ2) (hb.apart _ hbQ0 _ hbQ2 (diff pbQ0 pbQ2 (by decide +kernel))) pkQ0 paQ0 pbQ0 pbQ2
    · obtain ⟨wbQ1,hbQ1,pbQ1⟩ := pick zbQ1
      obtain ⟨wbQ3,hbQ3,pbQ3⟩ := pick zbQ3
      exact cut2 hm (hk.anchor _ hkQ0) (ha.anchor _ haQ0) (hb.anchor _ hbQ1) (hb.anchor _ hbQ3) (hka _ hkQ0 _ haQ0) (hkb _ hkQ0 _ hbQ1) (hkb _ hkQ0 _ hbQ3) (hab _ haQ0 _ hbQ1) (hab _ haQ0 _ hbQ3) (hb.apart _ hbQ1 _ hbQ3 (diff pbQ1 pbQ3 (by decide +kernel))) pkQ0 paQ0 pbQ1 pbQ3
    · obtain ⟨wbQ1,hbQ1,pbQ1⟩ := pick zbQ1
      obtain ⟨wbQ2,hbQ2,pbQ2,wbQ2x,hbQ2x,pbQ2x,dbQ2⟩ := pickTwo zbQ2
      exact cut3 hm (hk.anchor _ hkQ0) (ha.anchor _ haQ0) (hb.anchor _ hbQ1) (hb.anchor _ hbQ2) (hb.anchor _ hbQ2x) (hka _ hkQ0 _ haQ0) (hkb _ hkQ0 _ hbQ1) (hkb _ hkQ0 _ hbQ2) (hkb _ hkQ0 _ hbQ2x) (hab _ haQ0 _ hbQ1) (hab _ haQ0 _ hbQ2) (hab _ haQ0 _ hbQ2x) (hb.apart _ hbQ1 _ hbQ2 (diff pbQ1 pbQ2 (by decide +kernel))) (hb.apart _ hbQ1 _ hbQ2x (diff pbQ1 pbQ2x (by decide +kernel))) (hb.apart _ hbQ2 _ hbQ2x dbQ2) pkQ0 paQ0 pbQ1 pbQ2 pbQ2x
    · obtain ⟨wbQ2,hbQ2,pbQ2,wbQ2x,hbQ2x,pbQ2x,dbQ2⟩ := pickTwo zbQ2
      obtain ⟨wbQ3,hbQ3,pbQ3⟩ := pick zbQ3
      exact cut4 hm (hk.anchor _ hkQ0) (ha.anchor _ haQ0) (hb.anchor _ hbQ2) (hb.anchor _ hbQ2x) (hb.anchor _ hbQ3) (hka _ hkQ0 _ haQ0) (hkb _ hkQ0 _ hbQ2) (hkb _ hkQ0 _ hbQ2x) (hkb _ hkQ0 _ hbQ3) (hab _ haQ0 _ hbQ2) (hab _ haQ0 _ hbQ2x) (hab _ haQ0 _ hbQ3) (hb.apart _ hbQ2 _ hbQ2x dbQ2) (hb.apart _ hbQ2 _ hbQ3 (diff pbQ2 pbQ3 (by decide +kernel))) (hb.apart _ hbQ2x _ hbQ3 (diff pbQ2x pbQ3 (by decide +kernel))) pkQ0 paQ0 pbQ2 pbQ2x pbQ3
end A21L45.Energy.C21
