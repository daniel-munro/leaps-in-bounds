module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set132 : List Job :=
  [⟨[0,21,106,127],0,[],[]⟩,
   ⟨[0,21,106,134],983040641436,[134,0,21,106],[]⟩,
   ⟨[0,21,106,135],931553129700,[0,21,135,106],[]⟩,
   ⟨[0,21,106,139],982890608820,[0,139,21,106],[]⟩,
   ⟨[0,21,106,143],931549983972,[0,21,143,106],[]⟩,
   ⟨[0,21,106,155],970005312180,[21,155,0,106],[]⟩,
   ⟨[0,21,106,159],931499454948,[21,0,159,106],[]⟩,
   ⟨[0,21,106,175],0,[],[]⟩,
   ⟨[0,21,106,191],0,[],[]⟩,
   ⟨[0,85,170,255],0,[],[]⟩]
theorem done132 : set132.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
