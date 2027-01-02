module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set111 : List Job :=
  [⟨[0,5,26,106],0,[],[]⟩]
theorem done111 : set111.all runJob = true := by decide +kernel

def set112 : List Job :=
  [⟨[0,5,26,107],0,[],[]⟩]
theorem done112 : set112.all runJob = true := by decide +kernel

def set113 : List Job :=
  [⟨[0,5,26,111],0,[],[]⟩,
   ⟨[0,5,80,85],0,[],[]⟩,
   ⟨[0,5,80,86],0,[],[]⟩,
   ⟨[0,5,80,90],0,[],[]⟩,
   ⟨[0,5,80,97],983092552014,[80,0,97,5],[]⟩,
   ⟨[0,5,80,98],983041626738,[80,98,0,5],[]⟩,
   ⟨[0,5,80,101],983092749390,[0,80,5,101],[]⟩]
theorem done113 : set113.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
