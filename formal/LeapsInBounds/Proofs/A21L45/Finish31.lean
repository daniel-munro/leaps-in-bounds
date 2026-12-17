import LeapsInBounds.Proofs.A21L45.Choice31
import LeapsInBounds.Proofs.A21L45.Pop31
import LeapsInBounds.Proofs.A21L45.Realize3

namespace A21L45.Energy.C31
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem excluded : ¬ Lift3 1 := by
  intro h
  obtain ⟨i,c,K,A,B,hist,hk,ha,hb,hka,hkb,hab⟩ := realize3 h
  have hm := mult hist
  rcases chooseKA (pop K (profileOf c vs i) kQ0) (pop K (profileOf c vs i) kQ1) (pop A (profileOf c vs i) aQ0) (pop A (profileOf c vs i) aQ1) (pop A (profileOf c vs i) aQ2) (pop A (profileOf c vs i) aQ3) (pop A (profileOf c vs i) aQ4) (kpop hk hm) (apop ha hm) with ⟨zkQ0,zaQ2,zaQ4⟩|⟨zkQ0,zaQ1⟩
  · obtain ⟨wkQ0,hkQ0,pkQ0⟩ := pick zkQ0
    obtain ⟨waQ2,haQ2,paQ2⟩ := pick zaQ2
    obtain ⟨waQ4,haQ4,paQ4⟩ := pick zaQ4
    exact cut0 hm (hk.anchor _ hkQ0) (ha.anchor _ haQ2) (ha.anchor _ haQ4) (hka _ hkQ0 _ haQ2) (hka _ hkQ0 _ haQ4) (ha.apart _ haQ2 _ haQ4 (diff paQ2 paQ4 (by decide +kernel))) pkQ0 paQ2 paQ4
  · obtain ⟨wkQ0,hkQ0,pkQ0⟩ := pick zkQ0
    obtain ⟨waQ1,haQ1,paQ1⟩ := pick zaQ1
    rcases chooseB1 (pop B (profileOf c vs i) bQ0) (pop B (profileOf c vs i) bQ1) (pop B (profileOf c vs i) bQ2) (pop B (profileOf c vs i) bQ3) (bpop hb hm) with ⟨zbQ2,zbQ3⟩
    · obtain ⟨wbQ2,hbQ2,pbQ2⟩ := pick zbQ2
      obtain ⟨wbQ3,hbQ3,pbQ3⟩ := pick zbQ3
      exact cut1 hm (hk.anchor _ hkQ0) (ha.anchor _ haQ1) (hb.anchor _ hbQ2) (hb.anchor _ hbQ3) (hka _ hkQ0 _ haQ1) (hkb _ hkQ0 _ hbQ2) (hkb _ hkQ0 _ hbQ3) (hab _ haQ1 _ hbQ2) (hab _ haQ1 _ hbQ3) (hb.apart _ hbQ2 _ hbQ3 (diff pbQ2 pbQ3 (by decide +kernel))) pkQ0 paQ1 pbQ2 pbQ3
end A21L45.Energy.C31
