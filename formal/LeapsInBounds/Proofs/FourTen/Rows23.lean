module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set69 : List Job :=
  [⟨[0,5,17,20],0,[],[[0,5,17,20,106,191]]⟩,
   ⟨[0,5,17,22],0,[],[]⟩,
   ⟨[0,5,17,24],983092552161,[5,0,17,24],[]⟩]
theorem done69 : set69.all runJob = true := by decide +kernel

def set70 : List Job :=
  [⟨[0,5,17,26],0,[],[]⟩,
   ⟨[0,5,17,34],983092749528,[0,17,34,5],[]⟩,
   ⟨[0,5,17,36],983092552146,[17,0,5,36],[]⟩,
   ⟨[0,5,17,38],983092749528,[0,17,5,38],[]⟩,
   ⟨[0,5,17,40],983042417097,[5,17,0,40],[]⟩,
   ⟨[0,5,17,41],983042417097,[5,17,41,0],[]⟩]
theorem done70 : set70.all runJob = true := by decide +kernel

def set71 : List Job :=
  [⟨[0,5,17,42],0,[],[]⟩]
theorem done71 : set71.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
