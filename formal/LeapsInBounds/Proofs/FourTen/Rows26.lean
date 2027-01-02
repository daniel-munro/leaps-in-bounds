module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set78 : List Job :=
  [⟨[0,5,18,23],0,[],[]⟩,
   ⟨[0,5,18,24],983041624548,[18,24,0,5],[]⟩,
   ⟨[0,5,18,25],0,[],[]⟩]
theorem done78 : set78.all runJob = true := by decide +kernel

def set79 : List Job :=
  [⟨[0,5,18,27],0,[],[]⟩,
   ⟨[0,5,18,33],983091963096,[0,33,18,5],[]⟩,
   ⟨[0,5,18,35],983092731096,[0,18,35,5],[]⟩,
   ⟨[0,5,18,36],983041630680,[5,36,0,18],[]⟩,
   ⟨[0,5,18,38],983092746456,[0,18,5,38],[]⟩,
   ⟨[0,5,18,39],983092746456,[0,18,5,39],[]⟩]
theorem done79 : set79.all runJob = true := by decide +kernel

def set80 : List Job :=
  [⟨[0,5,18,40],0,[],[]⟩]
theorem done80 : set80.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
