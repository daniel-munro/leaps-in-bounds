import LeapsInBounds.Proofs.A21L45.Choice30
import LeapsInBounds.Proofs.A21L45.Pop30
import LeapsInBounds.Proofs.A21L45.Realize3

namespace A21L45.Energy.C30
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem excluded : ¬ Lift3 0 := by
  intro h
  obtain ⟨i,c,K,A,B,hist,hk,ha,hb,hka,hkb,hab⟩ := realize3 h
  have hm := mult hist
  rcases chooseKA (pop K (profileOf c vs i) kQ0) (pop K (profileOf c vs i) kQ1) (pop A (profileOf c vs i) aQ0) (pop A (profileOf c vs i) aQ1) (pop A (profileOf c vs i) aQ2) (pop A (profileOf c vs i) aQ3) (kpop hk hm) (apop ha hm) with ⟨zkQ0,zaQ3⟩|⟨zkQ0,zaQ2⟩
  · obtain ⟨wkQ0,hkQ0,pkQ0⟩ := pick zkQ0
    obtain ⟨waQ3,haQ3,paQ3⟩ := pick zaQ3
    rcases chooseB0 (pop B (profileOf c vs i) bQ0) (pop B (profileOf c vs i) bQ1) (pop B (profileOf c vs i) bQ2) (pop B (profileOf c vs i) bQ3) (bpop hb hm) with ⟨zbQ1,zbQ3⟩|⟨zbQ0,zbQ2⟩
    · obtain ⟨wbQ1,hbQ1,pbQ1⟩ := pick zbQ1
      obtain ⟨wbQ3,hbQ3,pbQ3⟩ := pick zbQ3
      exact cut0 hm (hk.anchor _ hkQ0) (hb.anchor _ hbQ1) (hb.anchor _ hbQ3) (hkb _ hkQ0 _ hbQ1) (hkb _ hkQ0 _ hbQ3) (hb.apart _ hbQ1 _ hbQ3 (diff pbQ1 pbQ3 (by decide +kernel))) pkQ0 pbQ1 pbQ3
    · obtain ⟨wbQ0,hbQ0,pbQ0⟩ := pick zbQ0
      obtain ⟨wbQ2,hbQ2,pbQ2⟩ := pick zbQ2
      exact cut1 hm (hk.anchor _ hkQ0) (ha.anchor _ haQ3) (hb.anchor _ hbQ0) (hb.anchor _ hbQ2) (hka _ hkQ0 _ haQ3) (hkb _ hkQ0 _ hbQ0) (hkb _ hkQ0 _ hbQ2) (hab _ haQ3 _ hbQ0) (hab _ haQ3 _ hbQ2) (hb.apart _ hbQ0 _ hbQ2 (diff pbQ0 pbQ2 (by decide +kernel))) pkQ0 paQ3 pbQ0 pbQ2
  · obtain ⟨wkQ0,hkQ0,pkQ0⟩ := pick zkQ0
    obtain ⟨waQ2,haQ2,paQ2⟩ := pick zaQ2
    rcases chooseB1 (pop B (profileOf c vs i) bQ0) (pop B (profileOf c vs i) bQ1) (pop B (profileOf c vs i) bQ2) (pop B (profileOf c vs i) bQ3) (bpop hb hm) with zbQ2|⟨zbQ1,zbQ3⟩
    · obtain ⟨wbQ2,hbQ2,pbQ2⟩ := pick zbQ2
      exact cut2 hm (hk.anchor _ hkQ0) (ha.anchor _ haQ2) (hb.anchor _ hbQ2) (hka _ hkQ0 _ haQ2) (hkb _ hkQ0 _ hbQ2) (hab _ haQ2 _ hbQ2) pkQ0 paQ2 pbQ2
    · obtain ⟨wbQ1,hbQ1,pbQ1⟩ := pick zbQ1
      obtain ⟨wbQ3,hbQ3,pbQ3⟩ := pick zbQ3
      exact cut3 hm (hk.anchor _ hkQ0) (hb.anchor _ hbQ1) (hb.anchor _ hbQ3) (hkb _ hkQ0 _ hbQ1) (hkb _ hkQ0 _ hbQ3) (hb.apart _ hbQ1 _ hbQ3 (diff pbQ1 pbQ3 (by decide +kernel))) pkQ0 pbQ1 pbQ3
end A21L45.Energy.C30
