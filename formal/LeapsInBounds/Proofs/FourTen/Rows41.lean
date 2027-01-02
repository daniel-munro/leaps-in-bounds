module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set123 : List Job :=
  [⟨[0,5,82,105],0,[],[]⟩]
theorem done123 : set123.all runJob = true := by decide +kernel

def set124 : List Job :=
  [⟨[0,5,82,106],0,[],[[0,5,82,106,132,255],[0,5,82,106,154,255],[0,5,82,106,191,196],[0,5,82,106,191,218]]⟩]
theorem done124 : set124.all runJob = true := by decide +kernel

def set125 : List Job :=
  [⟨[0,5,82,107],0,[],[[0,5,82,107,155,254],[0,5,82,107,190,219]]⟩,
   ⟨[0,5,82,160],982890633294,[0,160,82,5],[]⟩,
   ⟨[0,5,82,161],931351815396,[0,5,161,82],[]⟩,
   ⟨[0,5,82,162],982638580302,[82,162,0,5],[]⟩]
theorem done125 : set125.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
