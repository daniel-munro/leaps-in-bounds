module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set93 : List Job :=
  [⟨[0,5,18,90],0,[],[]⟩]
theorem done93 : set93.all runJob = true := by decide +kernel

def set94 : List Job :=
  [⟨[0,5,18,91],0,[],[]⟩,
   ⟨[0,5,18,96],983092746456,[0,18,5,96],[]⟩,
   ⟨[0,5,18,97],983092746456,[0,18,5,97],[]⟩,
   ⟨[0,5,18,98],983092746456,[0,18,5,98],[]⟩,
   ⟨[0,5,18,99],983092746456,[0,18,5,99],[]⟩,
   ⟨[0,5,18,100],983092746456,[0,18,5,100],[]⟩,
   ⟨[0,5,18,101],983092746456,[0,18,5,101],[]⟩,
   ⟨[0,5,18,102],983092746456,[0,18,5,102],[]⟩,
   ⟨[0,5,18,103],983092746456,[0,18,5,103],[]⟩]
theorem done94 : set94.all runJob = true := by decide +kernel

def set95 : List Job :=
  [⟨[0,5,18,104],0,[],[]⟩]
theorem done95 : set95.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
