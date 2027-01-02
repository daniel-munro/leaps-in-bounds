module
public import LeapsInBounds.Proofs.TripleSix.Fast

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0


/-! Bit v represents the set of the neighbors with degree nine. -/
def dense : ℕ := 0xfffefee8fee8e880fee8e880e8808000fee8e880e8808000e880800080000000fee8e880e8808000e880800080000000e8808000800000008000000000000000fee8e880e8808000e880800080000000e8808000800000008000000000000000e880800080000000800000000000000080000000000000000000000000000000fee8e880e8808000e880800080000000e8808000800000008000000000000000e880800080000000800000000000000080000000000000000000000000000000e8808000800000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000fee8e880e8808000e880800080000000e8808000800000008000000000000000e880800080000000800000000000000080000000000000000000000000000000e8808000800000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000e880800080000000800000000000000080000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def columnMask (j : ℕ) : ℕ :=
  (if j < 6 then (if j < 3 then (if j < 1 then 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
    else (if j < 2 then 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
    else 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0))
    else (if j < 4 then 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
    else (if j < 5 then 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
    else 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000)))
    else (if j < 9 then (if j < 7 then 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
    else (if j < 8 then 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
    else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000))
    else (if j < 10 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    else (if j < 11 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))

def testBitsAt (v : ℕ) :=
  (dense.testBit v == decide (9 ≤ countTo v 12)) &&
    allTo (fun j => (columnMask j).testBit v == v.testBit j) 12

theorem nineCheck0 : allTo (fun j => testBitsAt (0 + j)) 128 = true := by decide +kernel
theorem nineCheck128 : allTo (fun j => testBitsAt (128 + j)) 128 = true := by decide +kernel
theorem nineCheck256 : allTo (fun j => testBitsAt (256 + j)) 128 = true := by decide +kernel
theorem nineCheck384 : allTo (fun j => testBitsAt (384 + j)) 128 = true := by decide +kernel
theorem nineCheck512 : allTo (fun j => testBitsAt (512 + j)) 128 = true := by decide +kernel
theorem nineCheck640 : allTo (fun j => testBitsAt (640 + j)) 128 = true := by decide +kernel
theorem nineCheck768 : allTo (fun j => testBitsAt (768 + j)) 128 = true := by decide +kernel
theorem nineCheck896 : allTo (fun j => testBitsAt (896 + j)) 128 = true := by decide +kernel
theorem nineCheck1024 : allTo (fun j => testBitsAt (1024 + j)) 128 = true := by decide +kernel
theorem nineCheck1152 : allTo (fun j => testBitsAt (1152 + j)) 128 = true := by decide +kernel
theorem nineCheck1280 : allTo (fun j => testBitsAt (1280 + j)) 128 = true := by decide +kernel
theorem nineCheck1408 : allTo (fun j => testBitsAt (1408 + j)) 128 = true := by decide +kernel
theorem nineCheck1536 : allTo (fun j => testBitsAt (1536 + j)) 128 = true := by decide +kernel
theorem nineCheck1664 : allTo (fun j => testBitsAt (1664 + j)) 128 = true := by decide +kernel
theorem nineCheck1792 : allTo (fun j => testBitsAt (1792 + j)) 128 = true := by decide +kernel
theorem nineCheck1920 : allTo (fun j => testBitsAt (1920 + j)) 128 = true := by decide +kernel
theorem nineCheck2048 : allTo (fun j => testBitsAt (2048 + j)) 128 = true := by decide +kernel
theorem nineCheck2176 : allTo (fun j => testBitsAt (2176 + j)) 128 = true := by decide +kernel
theorem nineCheck2304 : allTo (fun j => testBitsAt (2304 + j)) 128 = true := by decide +kernel
theorem nineCheck2432 : allTo (fun j => testBitsAt (2432 + j)) 128 = true := by decide +kernel
theorem nineCheck2560 : allTo (fun j => testBitsAt (2560 + j)) 128 = true := by decide +kernel
theorem nineCheck2688 : allTo (fun j => testBitsAt (2688 + j)) 128 = true := by decide +kernel
theorem nineCheck2816 : allTo (fun j => testBitsAt (2816 + j)) 128 = true := by decide +kernel
theorem nineCheck2944 : allTo (fun j => testBitsAt (2944 + j)) 128 = true := by decide +kernel
theorem nineCheck3072 : allTo (fun j => testBitsAt (3072 + j)) 128 = true := by decide +kernel
theorem nineCheck3200 : allTo (fun j => testBitsAt (3200 + j)) 128 = true := by decide +kernel
theorem nineCheck3328 : allTo (fun j => testBitsAt (3328 + j)) 128 = true := by decide +kernel
theorem nineCheck3456 : allTo (fun j => testBitsAt (3456 + j)) 128 = true := by decide +kernel
theorem nineCheck3584 : allTo (fun j => testBitsAt (3584 + j)) 128 = true := by decide +kernel
theorem nineCheck3712 : allTo (fun j => testBitsAt (3712 + j)) 128 = true := by decide +kernel
theorem nineCheck3840 : allTo (fun j => testBitsAt (3840 + j)) 128 = true := by decide +kernel
theorem nineCheck3968 : allTo (fun j => testBitsAt (3968 + j)) 128 = true := by decide +kernel

theorem checkedBits {v : ℕ} (h : v < 4096) : testBitsAt v = true := by
  by_cases h0 : v < 128
  · have e := allTo_ok nineCheck0 (show v - 0 < 128 by omega)
    rw [show 0 + (v - 0) = v by omega] at e
    exact e
  by_cases h128 : v < 256
  · have e := allTo_ok nineCheck128 (show v - 128 < 128 by omega)
    rw [show 128 + (v - 128) = v by omega] at e
    exact e
  by_cases h256 : v < 384
  · have e := allTo_ok nineCheck256 (show v - 256 < 128 by omega)
    rw [show 256 + (v - 256) = v by omega] at e
    exact e
  by_cases h384 : v < 512
  · have e := allTo_ok nineCheck384 (show v - 384 < 128 by omega)
    rw [show 384 + (v - 384) = v by omega] at e
    exact e
  by_cases h512 : v < 640
  · have e := allTo_ok nineCheck512 (show v - 512 < 128 by omega)
    rw [show 512 + (v - 512) = v by omega] at e
    exact e
  by_cases h640 : v < 768
  · have e := allTo_ok nineCheck640 (show v - 640 < 128 by omega)
    rw [show 640 + (v - 640) = v by omega] at e
    exact e
  by_cases h768 : v < 896
  · have e := allTo_ok nineCheck768 (show v - 768 < 128 by omega)
    rw [show 768 + (v - 768) = v by omega] at e
    exact e
  by_cases h896 : v < 1024
  · have e := allTo_ok nineCheck896 (show v - 896 < 128 by omega)
    rw [show 896 + (v - 896) = v by omega] at e
    exact e
  by_cases h1024 : v < 1152
  · have e := allTo_ok nineCheck1024 (show v - 1024 < 128 by omega)
    rw [show 1024 + (v - 1024) = v by omega] at e
    exact e
  by_cases h1152 : v < 1280
  · have e := allTo_ok nineCheck1152 (show v - 1152 < 128 by omega)
    rw [show 1152 + (v - 1152) = v by omega] at e
    exact e
  by_cases h1280 : v < 1408
  · have e := allTo_ok nineCheck1280 (show v - 1280 < 128 by omega)
    rw [show 1280 + (v - 1280) = v by omega] at e
    exact e
  by_cases h1408 : v < 1536
  · have e := allTo_ok nineCheck1408 (show v - 1408 < 128 by omega)
    rw [show 1408 + (v - 1408) = v by omega] at e
    exact e
  by_cases h1536 : v < 1664
  · have e := allTo_ok nineCheck1536 (show v - 1536 < 128 by omega)
    rw [show 1536 + (v - 1536) = v by omega] at e
    exact e
  by_cases h1664 : v < 1792
  · have e := allTo_ok nineCheck1664 (show v - 1664 < 128 by omega)
    rw [show 1664 + (v - 1664) = v by omega] at e
    exact e
  by_cases h1792 : v < 1920
  · have e := allTo_ok nineCheck1792 (show v - 1792 < 128 by omega)
    rw [show 1792 + (v - 1792) = v by omega] at e
    exact e
  by_cases h1920 : v < 2048
  · have e := allTo_ok nineCheck1920 (show v - 1920 < 128 by omega)
    rw [show 1920 + (v - 1920) = v by omega] at e
    exact e
  by_cases h2048 : v < 2176
  · have e := allTo_ok nineCheck2048 (show v - 2048 < 128 by omega)
    rw [show 2048 + (v - 2048) = v by omega] at e
    exact e
  by_cases h2176 : v < 2304
  · have e := allTo_ok nineCheck2176 (show v - 2176 < 128 by omega)
    rw [show 2176 + (v - 2176) = v by omega] at e
    exact e
  by_cases h2304 : v < 2432
  · have e := allTo_ok nineCheck2304 (show v - 2304 < 128 by omega)
    rw [show 2304 + (v - 2304) = v by omega] at e
    exact e
  by_cases h2432 : v < 2560
  · have e := allTo_ok nineCheck2432 (show v - 2432 < 128 by omega)
    rw [show 2432 + (v - 2432) = v by omega] at e
    exact e
  by_cases h2560 : v < 2688
  · have e := allTo_ok nineCheck2560 (show v - 2560 < 128 by omega)
    rw [show 2560 + (v - 2560) = v by omega] at e
    exact e
  by_cases h2688 : v < 2816
  · have e := allTo_ok nineCheck2688 (show v - 2688 < 128 by omega)
    rw [show 2688 + (v - 2688) = v by omega] at e
    exact e
  by_cases h2816 : v < 2944
  · have e := allTo_ok nineCheck2816 (show v - 2816 < 128 by omega)
    rw [show 2816 + (v - 2816) = v by omega] at e
    exact e
  by_cases h2944 : v < 3072
  · have e := allTo_ok nineCheck2944 (show v - 2944 < 128 by omega)
    rw [show 2944 + (v - 2944) = v by omega] at e
    exact e
  by_cases h3072 : v < 3200
  · have e := allTo_ok nineCheck3072 (show v - 3072 < 128 by omega)
    rw [show 3072 + (v - 3072) = v by omega] at e
    exact e
  by_cases h3200 : v < 3328
  · have e := allTo_ok nineCheck3200 (show v - 3200 < 128 by omega)
    rw [show 3200 + (v - 3200) = v by omega] at e
    exact e
  by_cases h3328 : v < 3456
  · have e := allTo_ok nineCheck3328 (show v - 3328 < 128 by omega)
    rw [show 3328 + (v - 3328) = v by omega] at e
    exact e
  by_cases h3456 : v < 3584
  · have e := allTo_ok nineCheck3456 (show v - 3456 < 128 by omega)
    rw [show 3456 + (v - 3456) = v by omega] at e
    exact e
  by_cases h3584 : v < 3712
  · have e := allTo_ok nineCheck3584 (show v - 3584 < 128 by omega)
    rw [show 3584 + (v - 3584) = v by omega] at e
    exact e
  by_cases h3712 : v < 3840
  · have e := allTo_ok nineCheck3712 (show v - 3712 < 128 by omega)
    rw [show 3712 + (v - 3712) = v by omega] at e
    exact e
  by_cases h3840 : v < 3968
  · have e := allTo_ok nineCheck3840 (show v - 3840 < 128 by omega)
    rw [show 3840 + (v - 3840) = v by omega] at e
    exact e
  have e := allTo_ok nineCheck3968 (show v - 3968 < 128 by omega)
  rw [show 3968 + (v - 3968) = v by omega] at e
  exact e

end LeapsInBounds.Proofs.TripleSix
