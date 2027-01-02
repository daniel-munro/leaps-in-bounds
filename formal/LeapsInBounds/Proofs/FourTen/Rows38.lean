module
public import LeapsInBounds.Proofs.FourTen.Work

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def set114 : List Job :=
  [⟨[0,5,80,102],0,[],[]⟩]
theorem done114 : set114.all runJob = true := by decide +kernel

def set115 : List Job :=
  [⟨[0,5,80,106],0,[],[[0,5,80,106,154,255],[0,5,80,106,191,218]]⟩,
   ⟨[0,5,80,160],983092749390,[0,80,160,5],[]⟩,
   ⟨[0,5,80,161],983092749390,[0,80,161,5],[]⟩,
   ⟨[0,5,80,162],982891422798,[0,80,162,5],[]⟩,
   ⟨[0,5,80,165],983092749390,[0,80,5,165],[]⟩,
   ⟨[0,5,80,166],983092749390,[0,80,5,166],[]⟩,
   ⟨[0,5,80,170],0,[],[[0,5,80,170,247,253]]⟩,
   ⟨[0,5,81,84],0,[],[[0,5,81,84,170,255]]⟩,
   ⟨[0,5,81,86],0,[],[]⟩,
   ⟨[0,5,81,88],983092552161,[5,0,81,88],[]⟩]
theorem done115 : set115.all runJob = true := by decide +kernel

def set116 : List Job :=
  [⟨[0,5,81,90],0,[],[[0,5,81,90,170,255],[0,5,81,90,175,250]]⟩,
   ⟨[0,5,81,96],983092545870,[96,0,81,5],[]⟩,
   ⟨[0,5,81,98],983041233522,[81,98,0,5],[]⟩,
   ⟨[0,5,81,100],0,[],[]⟩,
   ⟨[0,5,81,101],970157312286,[101,5,81,0],[]⟩]
theorem done116 : set116.all runJob = true := by decide +kernel


end LeapsInBounds.Proofs.FourTen
