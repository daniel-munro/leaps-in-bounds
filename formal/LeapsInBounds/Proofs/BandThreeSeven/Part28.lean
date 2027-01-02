module
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def u196 : List ℕ := [671092670948210122944,597341996129274568896,523590767156478615744]
theorem v196 : (u196.map calcOne).sum = 2316 := by decide +kernel
def u197 : List ℕ := [525896047215738888384,80886932514422927616,376034837692685230272]
theorem v197 : (u197.map calcOne).sum = 2398 := by decide +kernel
def u198 : List ℕ := [596242559199569780928,743798497322017235136,528201890087513628864,675757828209961083072]
theorem v198 : (u198.map calcOne).sum = 2201 := by decide +kernel
def u199 : List ℕ := [813983442740116209984,818667186350400479424,744916511531464925376]
theorem v199 : (u199.map calcOne).sum = 2542 := by decide +kernel
def u200 : List ℕ := [817568303574556090560,747222354403239665856,155825418677352939840]
theorem v200 : (u200.map calcOne).sum = 538 := by decide +kernel
def u201 : List ℕ := [228477210720444105024,303399934216982765760]
theorem v201 : (u201.map calcOne).sum = 2518 := by decide +kernel
def u202 : List ℕ := [523607655723867316416,373746446200813658304,376051726260073930944,156959784757123367232]
theorem v202 : (u202.map calcOne).sum = 2326 := by decide +kernel

end LeapsInBounds.Proofs.BandThreeSeven
