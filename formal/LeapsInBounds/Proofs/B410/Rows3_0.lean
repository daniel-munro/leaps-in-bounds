import LeapsInBounds.Proofs.B410.Lifts

namespace LeapsInBounds.Proofs.B410.Trace

open Balance

def ws3 : List Window := windowsOf 28 (number ["+r@'Jr/6UL&Gr^ptZAM<oPH1Ndf-PH_*>91_*e<o","S(v<b0gjtphF/tdkoo/?F+'/NuP)ca"])
def xs3 : List ℕ := masksOf 28 (number [")BaV'oQPSShGLtvl]#OI/)^wjd,jq9R>tjhrb21@",">BD>97W'o%jc6"])
theorem trim3 : screens 0x8677888a6788 ws3 xs3 (number ["$pU<d'-8OnvAHo?N@%im=;cu+w&@Nmh%^F;6O$;ufj$?uWjF",
  "8B:g31n8vPZ7[`9EFhN0gt2krKua_V3IPq<TnLk*#AP%4A2*","5EamdDn/8*v4E1THlDZuW[=#(HH-2<N'G-S-_Y6@XVH.RL_G",
  "2FCg?13>u36a,)lt0&Vn,mq%EEh)vkuX(GQB8C/:<w01"]) = true := by decide +kernel

def order3 := number ["'1HWbYv<)Y[[@$^1DO:#0j,=(MB:l&eTD4jFDVUr","vh@`ls7<OicxQ?3IU?gE^wloUKqV"]
def root3 := profileJob 0x8677888a6788 ws3 xs3 order3

lemma win3_0 : win (takeRow (skipRow root3)) = true := by
  refine joinRows ?_ (joinRows ?_ (joinRows (joinRows ?_ (joinRows ?_ ?_)) ?_))
  all_goals decide +kernel
