module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set120 : List Job :=
  [⟨[0,5,82,91],0,[],[]⟩,
   ⟨[0,5,82,96],983041623666,[96,82,0,5],[]⟩,
   ⟨[0,5,82,97],983041230450,[97,82,0,5],[]⟩,
   ⟨[0,5,82,99],983041199736,[82,99,0,5],[]⟩,
   ⟨[0,5,82,100],982891225572,[5,0,100,82],[]⟩,
   ⟨[0,5,82,101],982891225572,[5,0,101,82],[]⟩,
   ⟨[0,5,82,102],0,[],[]⟩]
theorem done120 : set120.all runJob = true := by decide +kernel

def set121 : List Job :=
  [⟨[0,5,82,103],0,[],[]⟩]
theorem done121 : set121.all runJob = true := by decide +kernel

def set122 : List Job :=
  [⟨[0,5,82,104],0,[],[]⟩]
theorem done122 : set122.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
