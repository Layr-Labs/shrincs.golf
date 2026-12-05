import ShrincsGolfCandidate.Bgs4.WotsCntTab
import ShrincsGolf.Parameters

/-!
# Direct-rank image data (M1MAX, generated layout; iface v2)

Appended to `d180SelData` in the sign and verify images (`data = d180SelData ++ drData`, at `SEL_BASE = 0xf66070`):
- `DR_CONST = SEL_BASE + 10704`: 2 × 16 dwords (`t = [l ≥ 2]`): `M0 M1 N0 N1 TM0 TM1 TM2 D0 D1 D2 E0 E1 ROW0 STRIDE V w|L<<32`
  (`M = 489·N_HTX`, `TM = T·M`, `D = M <<< 15`, `E = N <<< 8`, `ROW0 = CNTBASE + (L-1)·STRIDE`, `STRIDE = 32·(V+1)`);
- `CNTBASE_0 = DR_CONST + 256`: 20 rows of `16800` B (`wotsCntRow01 k`); `CNTBASE_1 = CNTBASE_0 + 336000`: 22 rows of
  `12896` B (`wotsCntRow23 k`). The blob ends at `2^24`.
-/

namespace ShrincsGolfCandidate.Bgs4.DrData

open ShrincsGolf ShrincsGolfCandidate.Bgs4.WotsCntTab

/-- Little-endian low `len` bytes of `n`. -/
def natLEBytes (n len : Nat) : List Byte := (List.range len).map fun i => BitVec.ofNat 8 (n >>> (8 * i))

theorem natLEBytes_length (n len : Nat) : (natLEBytes n len).length = len := by simp [natLEBytes]

/-- The two constant blocks (256 B). -/
def drConstNat : Nat := 0x160000002b000000000000019200000000000032600000000000ffcda00000000000000000000000000000000000000000000000a5c0de49c8e365c613e9d11e1a380000000000000000000000000000000000000000000000018b61450000a5c0de49c8e365c613e9d11e1a38013c9d689af0ba5d675c09a0728014f80000001400000041000000000000020c00000000000041a00000000000fb6a200000000000000000000000000000000000000000000000a3d22117de6fc778ec2185b46d17000000000000000000000000000000000000000000000001900b1e0000a3d22117de6fc778ec2185b46d170138ec613697e38405fb0c0865a460ef

def drRows01 : List Byte := (List.range 20).flatMap fun k => natLEBytes (wotsCntRow01 k) 16800
def drRows23 : List Byte := (List.range 22).flatMap fun k => natLEBytes (wotsCntRow23 k) 12896

/-- Direct-rank data blob (`619968` B). -/
def drData : List Byte := natLEBytes drConstNat 256 ++ drRows01 ++ drRows23

theorem drRows01_length : drRows01.length = 336000 := by
  simp [drRows01, List.length_flatMap, natLEBytes_length]

theorem drRows23_length : drRows23.length = 283712 := by
  simp [drRows23, List.length_flatMap, natLEBytes_length]

theorem drData_length : drData.length = 619968 := by
  simp [drData, natLEBytes_length, drRows01_length, drRows23_length]

end ShrincsGolfCandidate.Bgs4.DrData
