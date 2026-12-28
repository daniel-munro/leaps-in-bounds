import LeapsInBounds.Proofs.Geo.CatalogTest
import LeapsInBounds.Proofs.Geo.Produce
import LeapsInBounds.Proofs.Geo.Equality
import LeapsInBounds.Proofs.C1584.Align

namespace C1584.StarTable.ClassOne
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536

def reps : List (Fin 13) := [0,2,4,6,10,11,12]
def cap (z : Fin 13) : Nat := if z < 11 then 3 else if z = 11 then 2 else 1

def FromCatalog := CatalogTest.Expands catalog

def data (z : Fin 13) := Produce.encode (Packed.representatives 0) z catalog

def width : Fin 13 → Nat
  | 0 => 1968
  | 2 => 1968
  | 4 => 1680
  | 6 => 912
  | 10 => 1584
  | 11 => 2352
  | 12 => 1584
  | _ => 0

def e0 := ties 1968 8 [(15,329),(16,329),(20,83),(20,324),(20,327),(20,329),(162,476),(163,476),(167,230),(167,471),(167,474),(167,476)]
def e2 := ties 1968 4 [(8,1767),(8,1769),(12,1258),(15,1767),(43,1767),(43,1769),(57,1718),(57,1720),(61,731),(78,1720),(92,1718),(92,1720),(107,1914),(107,1916),(111,1405),(114,1914),(142,1914),(142,1916),(156,1865),(156,1867),(160,878),(177,1867),(191,1865),(191,1867),(206,1422),(206,1424),(206,1767),(206,1769),(207,1766),(209,1766),(213,1422),(241,465),(241,1732),(241,1734),(242,894),(242,1731),(244,894),(244,915),(244,1731),(255,881),(255,883),(276,883),(290,1928),(291,1337),(291,1344),(293,1337),(305,1913),(318,388),(353,1914),(353,1916),(354,1913),(356,1913),(388,1879),(388,1881),(389,1878),(391,1878)]
def e4 := ties 1680 16 [(0,298),(1,298),(4,88),(4,295),(4,298),(4,300)]
def e10 := ties 1584 16 [(21,63),(21,261),(21,262),(21,263),(22,261),(25,261)]

theorem matchesShared (z : Fin 13) (hz : z ∈ reps) (p : Nat) (hp : p < width z) (i : Fin 7) :
    Matches (data z) p z (fun j => (Packed.representatives 0)[j.val]?.getD 0) i.val := by
  have h : ∀ z ∈ reps, ∀ i : Fin 7,
      ((Packed.representatives 0)[z.val]?.getD 0).testBit i.val = true →
      ∃ r ∈ data z, ∀ j : Fin 12,
        ((Packed.representatives 0)[(z.succAbove j).val]?.getD 0).testBit i.val = true →
          col r j = ones (width z) := by decide +kernel
  intro m
  obtain ⟨r,hr,w⟩ := h z hz i m
  refine ⟨r,hr,fun j hj => ?_⟩
  rw [w j hj,ones,Nat.testBit_two_pow_sub_one,decide_eq_true hp]

end C1584.StarTable.ClassOne
