import ShrincsGolfCandidate.Match.Machine.S54BootNtt
import ShrincsGolfCandidate.Match.Machine.Img

/-! # Sign boot: run-length expansion of the verify tail tables (`S54BootRle`)

The sign image no longer embeds the `11,840 B` tail (`F` tables, rank tables, suffix divisors and
metadata).  It carries a `5,344 B` run-length stream instead: `1,067` one-byte counts (padded to
`1,072`) followed by `1,067` four-byte words.  After the stream has been staged at `0x100000`, the
nine-instruction loop `rleCode` writes each word `count` times with `sw`, rebuilding the tail at
`0xffcf70` word for word.
-/

namespace ShrincsGolfCandidate.S2769.Machine.BootRle

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- `x5 = 0x100000` (counts), `x6 = 0x100430` (words), `x28 = 0x10042b` (count end), `x7 = 0xffcf70`. -/
def rleInitCode : List (BitVec 32) :=
  [0x001002b7, 0x43028313, 0x42b28e13, 0x00ffd3b7, 0xf7038393]

def rleCode : List (BitVec 32) :=
  [0x0002ce83, 0x00036f03, 0x00128293, 0x00430313,
   0x01e3a023, 0x00438393, 0xfffe8e93, 0xfe0e9ae3, 0xffc290e3]

def rleExpand (es : List (Nat × BitVec 32)) : List (BitVec 32) :=
  es.flatMap fun e => List.replicate e.1 e.2

def rleTotal (es : List (Nat × BitVec 32)) : Nat := (es.map Prod.fst).sum

/-! ### Run-length data -/

def rleEntries : List (Nat × BitVec 32) := [
  (1, 0x3fd77f00#32), (2, 0x3f17ffff#32), (1, 0x0000ffff#32), (4, 0x00060300#32), (4, 0x00050400#32), (4, 0x00040500#32),
  (5, 0x00030600#32), (6, 0x00020700#32), (8, 0x00010800#32), (7, 0x00060201#32), (5, 0x00050301#32), (5, 0x00040401#32),
  (5, 0x00030501#32), (6, 0x00020601#32), (7, 0x00010701#32), (9, 0x00000801#32), (7, 0x00060102#32), (6, 0x00050202#32),
  (5, 0x00040302#32), (5, 0x00030402#32), (5, 0x00020502#32), (5, 0x00010602#32), (7, 0x00000702#32), (7, 0x00060003#32),
  (6, 0x00050103#32), (5, 0x00040203#32), (4, 0x00030303#32), (4, 0x00020403#32), (5, 0x00010503#32), (5, 0x00000603#32),
  (6, 0x00050004#32), (5, 0x00040104#32), (4, 0x00030204#32), (4, 0x00020304#32), (4, 0x00010404#32), (5, 0x00000504#32),
  (5, 0x00040005#32), (5, 0x00030105#32), (5, 0x00020205#32), (4, 0x00010305#32), (5, 0x00000405#32), (5, 0x00030006#32),
  (5, 0x00020106#32), (5, 0x00010206#32), (5, 0x00000306#32), (6, 0x00020007#32), (6, 0x00010107#32), (6, 0x00000207#32),
  (7, 0x00010008#32), (7, 0x00000108#32), (1, 0x00000000#32), (4, 0x00110000#32), (3, 0x00100100#32), (3, 0x000f0200#32),
  (3, 0x000e0300#32), (2, 0x000d0400#32), (2, 0x000c0500#32), (2, 0x000b0600#32), (2, 0x000a0700#32), (2, 0x00090800#32),
  (2, 0x00080900#32), (2, 0x00070a00#32), (2, 0x00060b00#32), (1, 0x00050c00#32), (4, 0x00100001#32), (3, 0x000f0101#32),
  (3, 0x000e0201#32), (3, 0x000d0301#32), (3, 0x000c0401#32), (2, 0x000b0501#32), (2, 0x000a0601#32), (2, 0x00090701#32),
  (2, 0x00080801#32), (2, 0x00070901#32), (2, 0x00060a01#32), (2, 0x00050b01#32), (2, 0x00040c01#32), (3, 0x000f0002#32),
  (3, 0x000e0102#32), (3, 0x000d0202#32), (3, 0x000c0302#32), (3, 0x000b0402#32), (2, 0x000a0502#32), (2, 0x00090602#32),
  (2, 0x00080702#32), (2, 0x00070802#32), (2, 0x00060902#32), (2, 0x00050a02#32), (2, 0x00040b02#32), (2, 0x00030c02#32),
  (3, 0x000e0003#32), (3, 0x000d0103#32), (3, 0x000c0203#32), (3, 0x000b0303#32), (3, 0x000a0403#32), (2, 0x00090503#32),
  (2, 0x00080603#32), (2, 0x00070703#32), (2, 0x00060803#32), (2, 0x00050903#32), (2, 0x00040a03#32), (2, 0x00030b03#32),
  (2, 0x00020c03#32), (3, 0x000d0004#32), (3, 0x000c0104#32), (3, 0x000b0204#32), (2, 0x000a0304#32), (2, 0x00090404#32),
  (2, 0x00080504#32), (2, 0x00070604#32), (2, 0x00060704#32), (2, 0x00050804#32), (2, 0x00040904#32), (2, 0x00030a04#32),
  (3, 0x00020b04#32), (2, 0x00010c04#32), (2, 0x000c0005#32), (2, 0x000b0105#32), (2, 0x000a0205#32), (2, 0x00090305#32),
  (2, 0x00080405#32), (2, 0x00070505#32), (2, 0x00060605#32), (2, 0x00050705#32), (2, 0x00040805#32), (2, 0x00030905#32),
  (2, 0x00020a05#32), (3, 0x00010b05#32), (1, 0x00000c05#32), (2, 0x000b0006#32), (2, 0x000a0106#32), (2, 0x00090206#32),
  (2, 0x00080306#32), (2, 0x00070406#32), (2, 0x00060506#32), (2, 0x00050606#32), (2, 0x00040706#32), (2, 0x00030806#32),
  (2, 0x00020906#32), (2, 0x00010a06#32), (3, 0x00000b06#32), (1, 0x000a0007#32), (1, 0x00090107#32), (2, 0x00080207#32),
  (2, 0x00070307#32), (2, 0x00060407#32), (2, 0x00050507#32), (2, 0x00040607#32), (2, 0x00030707#32), (2, 0x00020807#32),
  (2, 0x00010907#32), (2, 0x00000a07#32), (1, 0x00090008#32), (1, 0x00080108#32), (1, 0x00070208#32), (2, 0x00060308#32),
  (2, 0x00050408#32), (2, 0x00040508#32), (2, 0x00030608#32), (2, 0x00020708#32), (2, 0x00010808#32), (2, 0x00000908#32),
  (1, 0x00070109#32), (1, 0x00060209#32), (1, 0x00050309#32), (2, 0x00040409#32), (2, 0x00030509#32), (2, 0x00020609#32),
  (2, 0x00010709#32), (2, 0x00000809#32), (1, 0x00000000#32), (1, 0x03060707#32), (1, 0x05000904#32), (2, 0x00000000#32),
  (4, 0x03060000#32), (3, 0x03050100#32), (4, 0x02060100#32), (2, 0x03040200#32), (3, 0x02050200#32), (4, 0x01060200#32),
  (2, 0x03030300#32), (2, 0x02040300#32), (3, 0x01050300#32), (5, 0x00060300#32), (2, 0x03020400#32), (2, 0x02030400#32),
  (3, 0x01040400#32), (5, 0x00050400#32), (3, 0x03010500#32), (3, 0x02020500#32), (4, 0x01030500#32), (5, 0x00040500#32),
  (4, 0x03000600#32), (4, 0x02010600#32), (4, 0x01020600#32), (5, 0x00030600#32), (5, 0x02000700#32), (5, 0x01010700#32),
  (5, 0x00020700#32), (4, 0x03050001#32), (5, 0x02060001#32), (3, 0x03040101#32), (3, 0x02050101#32), (5, 0x01060101#32),
  (3, 0x03030201#32), (3, 0x02040201#32), (4, 0x01050201#32), (5, 0x00060201#32), (3, 0x03020301#32), (3, 0x02030301#32),
  (3, 0x01040301#32), (4, 0x00050301#32), (4, 0x03010401#32), (3, 0x02020401#32), (3, 0x01030401#32), (4, 0x00040401#32),
  (4, 0x03000501#32), (4, 0x02010501#32), (3, 0x01020501#32), (4, 0x00030501#32), (4, 0x02000601#32), (4, 0x01010601#32),
  (4, 0x00020601#32), (5, 0x01000701#32), (5, 0x00010701#32), (4, 0x03040002#32), (4, 0x02050002#32), (5, 0x01060002#32),
  (4, 0x03030102#32), (3, 0x02040102#32), (4, 0x01050102#32), (5, 0x00060102#32), (4, 0x03020202#32), (3, 0x02030202#32),
  (3, 0x01040202#32), (4, 0x00050202#32), (4, 0x03010302#32), (3, 0x02020302#32), (3, 0x01030302#32), (4, 0x00040302#32),
  (5, 0x03000402#32), (3, 0x02010402#32), (3, 0x01020402#32), (3, 0x00030402#32), (4, 0x02000502#32), (3, 0x01010502#32),
  (3, 0x00020502#32), (4, 0x01000602#32), (3, 0x00010602#32), (4, 0x00000702#32), (3, 0x03030003#32), (4, 0x02040003#32),
  (4, 0x01050003#32), (5, 0x00060003#32), (4, 0x03020103#32), (3, 0x02030103#32), (3, 0x01040103#32), (4, 0x00050103#32),
  (4, 0x03010203#32), (3, 0x02020203#32), (3, 0x01030203#32), (3, 0x00040203#32), (4, 0x03000303#32), (3, 0x02010303#32),
  (3, 0x01020303#32), (3, 0x00030303#32), (4, 0x02000403#32), (3, 0x01010403#32), (3, 0x00020403#32), (3, 0x01000503#32),
  (3, 0x00010503#32), (3, 0x00000603#32), (3, 0x03020004#32), (3, 0x02030004#32), (4, 0x01040004#32), (4, 0x00050004#32),
  (4, 0x03010104#32), (3, 0x02020104#32), (3, 0x01030104#32), (3, 0x00040104#32), (4, 0x03000204#32), (3, 0x02010204#32),
  (3, 0x01020204#32), (3, 0x00030204#32), (4, 0x02000304#32), (3, 0x01010304#32), (3, 0x00020304#32), (3, 0x01000404#32),
  (3, 0x00010404#32), (3, 0x00000504#32), (4, 0x03010005#32), (3, 0x02020005#32), (3, 0x01030005#32), (4, 0x00040005#32),
  (4, 0x03000105#32), (3, 0x02010105#32), (3, 0x01020105#32), (3, 0x00030105#32), (4, 0x02000205#32), (3, 0x01010205#32),
  (3, 0x00020205#32), (3, 0x01000305#32), (2, 0x00010305#32), (3, 0x00000405#32), (4, 0x03000006#32), (3, 0x02010006#32),
  (3, 0x01020006#32), (3, 0x00030006#32), (4, 0x02000106#32), (3, 0x01010106#32), (3, 0x00020106#32), (3, 0x01000206#32),
  (3, 0x00010206#32), (3, 0x00000306#32), (4, 0x02000007#32), (3, 0x01010007#32), (3, 0x00020007#32), (3, 0x01000107#32),
  (3, 0x00010107#32), (3, 0x00000207#32), (1, 0x05070605#32), (1, 0x05000904#32), (2, 0x00000000#32), (3, 0x05040000#32),
  (3, 0x04050000#32), (4, 0x03060000#32), (5, 0x02070000#32), (2, 0x05030100#32), (2, 0x04040100#32), (3, 0x03050100#32),
  (4, 0x02060100#32), (5, 0x01070100#32), (3, 0x05020200#32), (2, 0x04030200#32), (2, 0x03040200#32), (3, 0x02050200#32),
  (4, 0x01060200#32), (6, 0x00070200#32), (3, 0x05010300#32), (3, 0x04020300#32), (2, 0x03030300#32), (3, 0x02040300#32),
  (3, 0x01050300#32), (5, 0x00060300#32), (4, 0x05000400#32), (3, 0x04010400#32), (3, 0x03020400#32), (3, 0x02030400#32),
  (3, 0x01040400#32), (4, 0x00050400#32), (4, 0x04000500#32), (3, 0x03010500#32), (3, 0x02020500#32), (4, 0x01030500#32),
  (4, 0x00040500#32), (5, 0x03000600#32), (4, 0x02010600#32), (4, 0x01020600#32), (5, 0x00030600#32), (3, 0x05030001#32),
  (3, 0x04040001#32), (4, 0x03050001#32), (4, 0x02060001#32), (6, 0x01070001#32), (3, 0x05020101#32), (3, 0x04030101#32),
  (3, 0x03040101#32), (3, 0x02050101#32), (4, 0x01060101#32), (5, 0x00070101#32), (4, 0x05010201#32), (3, 0x04020201#32),
  (2, 0x03030201#32), (2, 0x02040201#32), (3, 0x01050201#32), (4, 0x00060201#32), (4, 0x05000301#32), (3, 0x04010301#32),
  (2, 0x03020301#32), (2, 0x02030301#32), (3, 0x01040301#32), (3, 0x00050301#32), (4, 0x04000401#32), (3, 0x03010401#32),
  (2, 0x02020401#32), (3, 0x01030401#32), (3, 0x00040401#32), (4, 0x03000501#32), (3, 0x02010501#32), (3, 0x01020501#32),
  (3, 0x00030501#32), (4, 0x02000601#32), (4, 0x01010601#32), (4, 0x00020601#32), (4, 0x05020002#32), (3, 0x04030002#32),
  (3, 0x03040002#32), (3, 0x02050002#32), (4, 0x01060002#32), (5, 0x00070002#32), (4, 0x05010102#32), (3, 0x04020102#32),
  (3, 0x03030102#32), (3, 0x02040102#32), (3, 0x01050102#32), (3, 0x00060102#32), (4, 0x05000202#32), (3, 0x04010202#32),
  (2, 0x03020202#32), (2, 0x02030202#32), (2, 0x01040202#32), (3, 0x00050202#32), (3, 0x04000302#32), (2, 0x03010302#32),
  (2, 0x02020302#32), (2, 0x01030302#32), (3, 0x00040302#32), (3, 0x03000402#32), (2, 0x02010402#32), (2, 0x01020402#32),
  (2, 0x00030402#32), (3, 0x02000502#32), (3, 0x01010502#32), (3, 0x00020502#32), (3, 0x01000602#32), (3, 0x00010602#32),
  (4, 0x05010003#32), (3, 0x04020003#32), (3, 0x03030003#32), (3, 0x02040003#32), (3, 0x01050003#32), (4, 0x00060003#32),
  (4, 0x05000103#32), (3, 0x04010103#32), (3, 0x03020103#32), (3, 0x02030103#32), (2, 0x01040103#32), (3, 0x00050103#32),
  (3, 0x04000203#32), (3, 0x03010203#32), (2, 0x02020203#32), (2, 0x01030203#32), (2, 0x00040203#32), (3, 0x03000303#32),
  (2, 0x02010303#32), (2, 0x01020303#32), (2, 0x00030303#32), (3, 0x02000403#32), (2, 0x01010403#32), (2, 0x00020403#32),
  (3, 0x01000503#32), (2, 0x00010503#32), (3, 0x00000603#32), (4, 0x05000004#32), (3, 0x04010004#32), (3, 0x03020004#32),
  (3, 0x02030004#32), (3, 0x01040004#32), (3, 0x00050004#32), (3, 0x04000104#32), (3, 0x03010104#32), (3, 0x02020104#32),
  (3, 0x01030104#32), (3, 0x00040104#32), (3, 0x03000204#32), (3, 0x02010204#32), (2, 0x01020204#32), (2, 0x00030204#32),
  (3, 0x02000304#32), (3, 0x01010304#32), (2, 0x00020304#32), (3, 0x01000404#32), (2, 0x00010404#32), (3, 0x00000504#32),
  (3, 0x04000005#32), (3, 0x03010005#32), (3, 0x02020005#32), (3, 0x01030005#32), (2, 0x00040005#32), (3, 0x03000105#32),
  (3, 0x02010105#32), (3, 0x01020105#32), (3, 0x00030105#32), (3, 0x02000205#32), (3, 0x01010205#32), (3, 0x00020205#32),
  (3, 0x01000305#32), (3, 0x00010305#32), (2, 0x00000405#32), (1, 0x05070606#32), (1, 0x05000904#32), (2, 0x00000000#32),
  (3, 0x05040000#32), (3, 0x04050000#32), (4, 0x03060000#32), (5, 0x02070000#32), (2, 0x05030100#32), (2, 0x04040100#32),
  (3, 0x03050100#32), (3, 0x02060100#32), (5, 0x01070100#32), (2, 0x05020200#32), (2, 0x04030200#32), (2, 0x03040200#32),
  (3, 0x02050200#32), (4, 0x01060200#32), (5, 0x00070200#32), (3, 0x05010300#32), (2, 0x04020300#32), (2, 0x03030300#32),
  (2, 0x02040300#32), (3, 0x01050300#32), (5, 0x00060300#32), (4, 0x05000400#32), (3, 0x04010400#32), (2, 0x03020400#32),
  (3, 0x02030400#32), (3, 0x01040400#32), (4, 0x00050400#32), (4, 0x04000500#32), (3, 0x03010500#32), (3, 0x02020500#32),
  (3, 0x01030500#32), (4, 0x00040500#32), (4, 0x03000600#32), (4, 0x02010600#32), (4, 0x01020600#32), (5, 0x00030600#32),
  (3, 0x05030001#32), (3, 0x04040001#32), (3, 0x03050001#32), (4, 0x02060001#32), (5, 0x01070001#32), (3, 0x05020101#32),
  (3, 0x04030101#32), (3, 0x03040101#32), (3, 0x02050101#32), (3, 0x01060101#32), (5, 0x00070101#32), (4, 0x05010201#32),
  (3, 0x04020201#32), (2, 0x03030201#32), (2, 0x02040201#32), (3, 0x01050201#32), (4, 0x00060201#32), (4, 0x05000301#32),
  (3, 0x04010301#32), (2, 0x03020301#32), (2, 0x02030301#32), (3, 0x01040301#32), (3, 0x00050301#32), (4, 0x04000401#32),
  (3, 0x03010401#32), (2, 0x02020401#32), (2, 0x01030401#32), (3, 0x00040401#32), (4, 0x03000501#32), (3, 0x02010501#32),
  (3, 0x01020501#32), (3, 0x00030501#32), (4, 0x02000601#32), (4, 0x01010601#32), (4, 0x00020601#32), (3, 0x05020002#32),
  (3, 0x04030002#32), (3, 0x03040002#32), (3, 0x02050002#32), (4, 0x01060002#32), (5, 0x00070002#32), (4, 0x05010102#32),
  (3, 0x04020102#32), (2, 0x03030102#32), (2, 0x02040102#32), (3, 0x01050102#32), (4, 0x00060102#32), (4, 0x05000202#32),
  (3, 0x04010202#32), (2, 0x03020202#32), (2, 0x02030202#32), (2, 0x01040202#32), (3, 0x00050202#32), (3, 0x04000302#32),
  (2, 0x03010302#32), (2, 0x02020302#32), (2, 0x01030302#32), (3, 0x00040302#32), (3, 0x03000402#32), (2, 0x02010402#32),
  (2, 0x01020402#32), (3, 0x00030402#32), (3, 0x02000502#32), (3, 0x01010502#32), (3, 0x00020502#32), (3, 0x01000602#32),
  (3, 0x00010602#32), (3, 0x05010003#32), (3, 0x04020003#32), (3, 0x03030003#32), (3, 0x02040003#32), (3, 0x01050003#32),
  (4, 0x00060003#32), (4, 0x05000103#32), (3, 0x04010103#32), (2, 0x03020103#32), (2, 0x02030103#32), (2, 0x01040103#32),
  (3, 0x00050103#32), (3, 0x04000203#32), (2, 0x03010203#32), (2, 0x02020203#32), (2, 0x01030203#32), (3, 0x00040203#32),
  (3, 0x03000303#32), (2, 0x02010303#32), (2, 0x01020303#32), (2, 0x00030303#32), (3, 0x02000403#32), (2, 0x01010403#32),
  (2, 0x00020403#32), (3, 0x01000503#32), (2, 0x00010503#32), (3, 0x00000603#32), (4, 0x05000004#32), (3, 0x04010004#32),
  (3, 0x03020004#32), (3, 0x02030004#32), (3, 0x01040004#32), (3, 0x00050004#32), (3, 0x04000104#32), (3, 0x03010104#32),
  (3, 0x02020104#32), (2, 0x01030104#32), (2, 0x00040104#32), (3, 0x03000204#32), (2, 0x02010204#32), (2, 0x01020204#32),
  (2, 0x00030204#32), (2, 0x02000304#32), (2, 0x01010304#32), (2, 0x00020304#32), (2, 0x01000404#32), (2, 0x00010404#32),
  (3, 0x00000504#32), (3, 0x04000005#32), (3, 0x03010005#32), (3, 0x02020005#32), (3, 0x01030005#32), (2, 0x00040005#32),
  (3, 0x03000105#32), (3, 0x02010105#32), (3, 0x01020105#32), (2, 0x00030105#32), (3, 0x02000205#32), (3, 0x01010205#32),
  (2, 0x00020205#32), (2, 0x01000305#32), (2, 0x00010305#32), (2, 0x00000405#32), (3, 0x03000006#32), (3, 0x02010006#32),
  (3, 0x01020006#32), (2, 0x00030006#32), (3, 0x02000106#32), (3, 0x01010106#32), (2, 0x00020106#32), (3, 0x01000206#32),
  (2, 0x00010206#32), (2, 0x00000306#32), (24, 0x08000000#32), (10, 0x07010000#32), (6, 0x06020000#32), (3, 0x05030000#32),
  (3, 0x04040000#32), (3, 0x03050000#32), (5, 0x02060000#32), (10, 0x01070000#32), (20, 0x00080000#32), (10, 0x07000100#32),
  (5, 0x06010100#32), (3, 0x05020100#32), (2, 0x04030100#32), (3, 0x03040100#32), (4, 0x02050100#32), (5, 0x01060100#32),
  (9, 0x00070100#32), (7, 0x06000200#32), (5, 0x05010200#32), (4, 0x04020200#32), (4, 0x03030200#32), (3, 0x02040200#32),
  (5, 0x01050200#32), (6, 0x00060200#32), (5, 0x05000300#32), (4, 0x04010300#32), (4, 0x03020300#32), (4, 0x02030300#32),
  (4, 0x01040300#32), (4, 0x00050300#32), (5, 0x04000400#32), (4, 0x03010400#32), (4, 0x02020400#32), (4, 0x01030400#32),
  (5, 0x00040400#32), (5, 0x03000500#32), (5, 0x02010500#32), (4, 0x01020500#32), (5, 0x00030500#32), (6, 0x02000600#32),
  (5, 0x01010600#32), (7, 0x00020600#32), (9, 0x07000001#32), (5, 0x06010001#32), (4, 0x05020001#32), (3, 0x04030001#32),
  (3, 0x03040001#32), (4, 0x02050001#32), (6, 0x01060001#32), (8, 0x00070001#32), (6, 0x06000101#32), (3, 0x05010101#32),
  (2, 0x04020101#32), (2, 0x03030101#32), (2, 0x02040101#32), (1, 0x01050101#32), (4, 0x00060101#32), (4, 0x05000201#32),
  (2, 0x04010201#32), (1, 0x03020201#32), (1, 0x02030201#32), (1, 0x01040201#32), (3, 0x00050201#32), (3, 0x04000301#32),
  (1, 0x03010301#32), (1, 0x02020301#32), (1, 0x01030301#32), (3, 0x00040301#32), (2, 0x03000401#32), (1, 0x02010401#32),
  (1, 0x01020401#32), (2, 0x00030401#32), (2, 0x02000501#32), (2, 0x01010501#32), (3, 0x00020501#32), (5, 0x01000601#32),
  (4, 0x00010601#32), (4, 0x06000002#32), (4, 0x05010002#32), (5, 0x04020002#32), (4, 0x03030002#32), (4, 0x02040002#32),
  (5, 0x01050002#32), (4, 0x00060002#32), (4, 0x05000102#32), (3, 0x04010102#32), (2, 0x03020102#32), (1, 0x02030102#32),
  (2, 0x01040102#32), (2, 0x00050102#32), (3, 0x04000202#32), (1, 0x03010202#32), (1, 0x02020202#32), (1, 0x01030202#32),
  (2, 0x00040202#32), (2, 0x03000302#32), (1, 0x02010302#32), (2, 0x00030302#32), (2, 0x02000402#32), (1, 0x01010402#32),
  (2, 0x00020402#32), (3, 0x01000502#32), (3, 0x00010502#32), (4, 0x00000602#32), (1, 0x05000003#32), (3, 0x04010003#32),
  (4, 0x03020003#32), (4, 0x02030003#32), (3, 0x01040003#32), (3, 0x00050003#32), (2, 0x04000103#32), (2, 0x03010103#32),
  (1, 0x02020103#32), (2, 0x01030103#32), (3, 0x00040103#32), (2, 0x03000203#32), (1, 0x02010203#32), (1, 0x01020203#32),
  (2, 0x00030203#32), (3, 0x02000303#32), (2, 0x01010303#32), (2, 0x00020303#32), (3, 0x01000403#32), (3, 0x00010403#32),
  (4, 0x00000503#32), (3, 0x03010004#32), (3, 0x02020004#32), (3, 0x01030004#32), (1, 0x00040004#32), (2, 0x03000104#32),
  (3, 0x02010104#32), (3, 0x01020104#32), (3, 0x00030104#32), (3, 0x02000204#32), (3, 0x01010204#32), (3, 0x00020204#32),
  (3, 0x01000304#32), (4, 0x00010304#32), (4, 0x00000404#32), (1, 0x00000000#32), (1, 0x00000360#32), (2, 0x00000000#32),
  (1, 0x00042bdf#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x03f5a4ad#32), (3, 0x00000000#32),
  (1, 0x03f5a4ad#32), (3, 0x00000000#32), (1, 0x62fd14e5#32), (3, 0x00000000#32), (1, 0x02332299#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x6ae85e3f#32), (3, 0x00000000#32), (1, 0x62fd14e5#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32),
  (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x13cc3761#32), (3, 0x00000000#32), (1, 0x050fe05c#32), (3, 0x00000000#32),
  (1, 0x083abd00#32), (3, 0x00000000#32), (1, 0x00000009#32), (1, 0x00000000#32), (1, 0x00000200#32), (3, 0x00000000#32),
  (1, 0x00000015#32), (1, 0x00000000#32), (1, 0x00000036#32), (1, 0x00000000#32), (1, 0x000001bb#32), (1, 0x00000000#32),
  (1, 0x0000b7e0#32), (1, 0x00000000#32), (1, 0x00000001#32), (1, 0x00000000#32), (1, 0x5cadf9a0#32), (1, 0x00000001#32),
  (1, 0x0d669c3d#32), (1, 0x05a7cf98#32), (1, 0x1bdf0826#32), (1, 0x0000bbf4#32), (1, 0x1abe9a96#32), (1, 0xae574852#32),
  (1, 0x00ff0f70#32), (1, 0x00000000#32), (1, 0x00000200#32), (1, 0x00000000#32), (1, 0x000025e0#32), (1, 0x00000000#32),
  (1, 0x00feff70#32), (1, 0x00000000#32), (1, 0x0000000a#32), (1, 0x00000000#32), (1, 0x000003e0#32), (1, 0x00000000#32),
  (1, 0x00000009#32), (1, 0x00000000#32), (1, 0x00000016#32), (1, 0x00000000#32), (1, 0x0000002b#32), (1, 0x00000000#32),
  (1, 0x0000018e#32), (1, 0x00000000#32), (1, 0x0000ddb7#32), (1, 0x00000000#32), (1, 0x00000002#32), (1, 0x00000000#32),
  (1, 0xa46f4c35#32), (1, 0x00000001#32), (1, 0xfd0e4007#32), (1, 0xb94bacf7#32), (1, 0x1d11e644#32), (1, 0x00009be0#32),
  (1, 0xb39fdef4#32), (1, 0xd23818d8#32), (1, 0x00fd9f70#32), (1, 0x00000000#32), (1, 0x000003c0#32), (1, 0x00000000#32),
  (1, 0x00002880#32), (1, 0x00000000#32), (1, 0x00fd8f70#32), (1, 0x00000000#32), (1, 0x00000009#32), (1, 0x00000000#32),
  (1, 0x00000200#32), (1, 0x00000000#32), (1, 0x00000013#32), (1, 0x00000000#32), (1, 0x00000015#32), (1, 0x00000000#32),
  (1, 0x00000036#32), (1, 0x00000000#32), (1, 0x000001bb#32), (1, 0x00000000#32), (1, 0x0000b7e0#32), (1, 0x00000000#32),
  (1, 0x00000001#32), (1, 0x00000000#32), (1, 0x5cadf9a0#32), (1, 0x00000001#32), (1, 0x0d669c3d#32), (1, 0x05a7cf98#32),
  (1, 0x1bdf0826#32), (1, 0x0000bbf4#32), (1, 0x1abe9a96#32), (1, 0xae574852#32), (1, 0x00ff0f70#32), (1, 0x00000000#32),
  (1, 0x00000200#32), (1, 0x00000000#32), (1, 0x00002b40#32), (1, 0x00000000#32), (1, 0x00feff70#32), (1, 0x00000000#32),
  (1, 0x00000009#32), (1, 0x00000000#32), (1, 0x0000019c#32), (1, 0x00000000#32), (1, 0x0000001c#32), (1, 0x00000000#32),
  (1, 0x00000016#32), (1, 0x00000000#32), (1, 0x0000002b#32), (1, 0x00000000#32), (1, 0x0000018e#32), (1, 0x00000000#32),
  (1, 0x0000d763#32), (3, 0x00000000#32), (1, 0x986f5079#32), (1, 0x00000001#32), (1, 0x825df491#32), (1, 0xbb4d0189#32),
  (1, 0x6084304f#32), (1, 0x0000a074#32), (1, 0xc456c06c#32), (1, 0xcc38426b#32), (1, 0x00fcdf70#32), (1, 0x00000000#32),
  (1, 0x00000138#32), (1, 0x00000000#32), (1, 0x00002de0#32), (1, 0x00000000#32), (1, 0x00fd8f70#32), (1, 0x00000000#32),
  (1, 0xfff9398d#32), (1, 0x0000003f#32), (1, 0xcba9ee83#32), (1, 0x007ff5a2#32), (1, 0x00147c6f#32), (1, 0x00000000#32),
  (1, 0xec0efa01#32), (1, 0x0000fa0e#32), (1, 0x00010615#32), (1, 0x00000000#32), (1, 0x32c30e65#32), (1, 0x00000003#32),
  (1, 0x0001b285#32), (1, 0x00000000#32), (1, 0xb1178815#32), (1, 0xffffc8d0#32), (34, 0x00000000#32), (1, 0x08080604#32),
  (1, 0x01000004#32), (1, 0x05070606#32), (1, 0x05000004#32), (1, 0x00060808#32), (1, 0x09000003#32), (1, 0x00060808#32),
  (1, 0x0c000003#32), (1, 0x00060808#32), (1, 0x0f000003#32), (1, 0x00060808#32), (1, 0x12000003#32), (1, 0x00060808#32),
  (1, 0x15000003#32), (1, 0x00060808#32), (1, 0x18000003#32), (1, 0x00060808#32), (1, 0x1b000003#32), (1, 0x00060808#32),
  (1, 0x1e000003#32), (1, 0x00060808#32), (1, 0x21000003#32), (1, 0x00060808#32), (1, 0x24000003#32), (1, 0x00060808#32),
  (1, 0x27000003#32), (1, 0x00060808#32), (1, 0x2a000003#32), (1, 0x00110c09#32), (1, 0x2d000003#32)]


def u32le (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- Counts (padded to `1,072` bytes), then words, then four zero bytes. -/
def rleStream : List (BitVec 8) :=
  rleEntries.map (fun e => BitVec.ofNat 8 e.1) ++ List.replicate 5 0 ++
    rleEntries.flatMap (fun e => u32le e.2) ++ List.replicate 4 0

theorem rleEntries_length : rleEntries.length = 1067 := rfl

theorem u32le_length (w : BitVec 32) : (u32le w).length = 4 := rfl

theorem flatMap_u32le_length (L : List (Nat × BitVec 32)) :
    (L.flatMap (fun e => u32le e.2)).length = 4 * L.length := by
  induction L with
  | nil => rfl
  | cons e L ih => rw [List.flatMap_cons, List.length_append, ih, u32le_length, List.length_cons]; ring

theorem rleStream_length : rleStream.length = 5344 := by
  simp only [rleStream, List.length_append, List.length_map, List.length_replicate,
    flatMap_u32le_length, rleEntries_length]

theorem rle_cnt_ok : (rleEntries.all fun e => decide (1 ≤ e.1 ∧ e.1 < 256)) = true := by decide +kernel

theorem rle_tail_beq : (Survive.vfTail.take 11840 == (rleExpand rleEntries).flatMap u32le) = true := by
  decide +kernel

theorem rleTotal_eq : rleTotal rleEntries = 2960 := by decide +kernel

theorem rle_tail_eq : Survive.vfTail.take 11840 = (rleExpand rleEntries).flatMap u32le :=
  beq_iff_eq.mp rle_tail_beq

theorem rleExpand_length (es : List (Nat × BitVec 32)) : (rleExpand es).length = rleTotal es := by
  simp [rleExpand, rleTotal, List.length_flatMap]

variable {im : Image}

theorem step_lbu (s : MachineState) (hf : fetch im s = some (.base (.LBU .x29 .x5 0)))
    {p : Nat} (hx : s.getReg .x5 = BitVec.ofNat 64 p) (hz : p + 1 ≤ MEMORY_BYTES) :
    Steps im s 1 1 (((s.setReg .x29 ((s.getByte (BitVec.ofNat 64 p)).zeroExtend 64)).setPC (s.pc + 4))) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have acc : accessValid (BitVec.ofNat 64 p) 1 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have addr : s.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 p := by
    rw [hx]; exact BitVec.add_zero _
  have step : ordinaryStep s (.base (.LBU .x29 .x5 0)) =
      some ((s.setReg .x29 ((s.getByte (BitVec.ofNat 64 p)).zeroExtend 64)).setPC (s.pc + 4)) := by
    have hse : signExtend12 (0#12) = 0#64 := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hx, hse, acc]
  exact Steps.step hf step (Steps.refl _)

theorem step_lwu (s : MachineState) (hf : fetch im s = some (.base (.LWU .x30 .x6 0)))
    {p : Nat} (hx : s.getReg .x6 = BitVec.ofNat 64 p) (ha : p % 4 = 0) (hz : p + 4 ≤ MEMORY_BYTES) :
    Steps im s 1 1 (((s.setReg .x30 ((s.getWord32 (BitVec.ofNat 64 p)).zeroExtend 64)).setPC (s.pc + 4))) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have acc : accessValid (BitVec.ofNat 64 p) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have addr : s.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 p := by
    rw [hx]; exact BitVec.add_zero _
  have step : ordinaryStep s (.base (.LWU .x30 .x6 0)) =
      some ((s.setReg .x30 ((s.getWord32 (BitVec.ofNat 64 p)).zeroExtend 64)).setPC (s.pc + 4)) := by
    have hse : signExtend12 (0#12) = 0#64 := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hx, hse, acc]
  exact Steps.step hf step (Steps.refl _)

theorem step_sw (s : MachineState) (hf : fetch im s = some (.base (.SW .x7 .x30 0)))
    {p : Nat} (hx : s.getReg .x7 = BitVec.ofNat 64 p) (ha : p % 4 = 0) (hz : p + 4 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setWord32 (BitVec.ofNat 64 p) ((s.getReg .x30).truncate 32)).setPC (s.pc + 4)) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have acc : accessValid (BitVec.ofNat 64 p) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have addr : s.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 p := by
    rw [hx]; exact BitVec.add_zero _
  have step : ordinaryStep s (.base (.SW .x7 .x30 0)) =
      some ((s.setWord32 (BitVec.ofNat 64 p) ((s.getReg .x30).truncate 32)).setPC (s.pc + 4)) := by
    have hse : signExtend12 (0#12) = 0#64 := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hx, hse, acc]
  exact Steps.step hf step (Steps.refl _)


theorem align_ofNat (a : Nat) (h : a < 2^64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a - a % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega)]

theorem w32_set (s : MachineState) (p a : Nat) (v : BitVec 32) (hp : p % 4 = 0) (ha : a % 4 = 0)
    (hpz : p < 2^24) (haz : a < 2^24) :
    (s.setWord32 (BitVec.ofNat 64 p) v).getWord32 (BitVec.ofNat 64 a) =
      if a = p then v else s.getWord32 (BitVec.ofNat 64 a) := by
  unfold MachineState.getWord32 MachineState.setWord32
  simp only [byteOffset_eq, bv_ofNat_toNat_of_lt (show p < 2^64 by omega),
    bv_ofNat_toNat_of_lt (show a < 2^64 by omega), align_ofNat p (by omega), align_ofNat a (by omega)]
  by_cases hd : a - a % 8 = p - p % 8
  · rw [hd, MachineState.getMem_setMem_eq]
    generalize s.getMem (BitVec.ofNat 64 (p - p % 8)) = w
    have hp' : p % 8 = 0 ∨ p % 8 = 4 := by omega
    have ha' : a % 8 = 0 ∨ a % 8 = 4 := by omega
    rcases hp' with hp' | hp' <;> rcases ha' with ha' | ha'
    · rw [if_pos (by omega), hp', ha']
      simp only [extractWord32, replaceWord32]
      ext i hi; simp <;> interval_cases i <;> simp [BitVec.getLsbD_ofNat]
    · rw [if_neg (by omega), hp', ha']
      simp only [extractWord32, replaceWord32]
      ext i hi; simp <;> interval_cases i <;> simp [BitVec.getLsbD_ofNat]
    · rw [if_neg (by omega), hp', ha']
      simp only [extractWord32, replaceWord32]
      ext i hi; simp <;> interval_cases i <;> simp [BitVec.getLsbD_ofNat]
    · rw [if_pos (by omega), hp', ha']
      simp only [extractWord32, replaceWord32]
      ext i hi; simp <;> interval_cases i <;> simp [BitVec.getLsbD_ofNat]
  · rw [if_neg (by omega), MachineState.getMem_setMem_ne]
    intro e; have := congrArg BitVec.toNat e
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hd this

theorem mem_set_ne (s : MachineState) (p : Nat) (q : Word) (v : BitVec 32) (hpz : p < 2^24)
    (hq' : q.toNat ≠ p - p % 8) :
    (s.setWord32 (BitVec.ofNat 64 p) v).getMem q = s.getMem q := by
  unfold MachineState.setWord32
  simp only [align_ofNat p (by omega)]
  rw [MachineState.getMem_setMem_ne]
  intro e; rw [e, bv_ofNat_toNat_of_lt (by omega)] at hq'; exact hq' rfl

theorem mem_split (s : MachineState) (q : Nat) (hq : q % 8 = 0) (hz : q + 8 ≤ 2^24) :
    s.getMem (BitVec.ofNat 64 q) = s.getWord32 (BitVec.ofNat 64 (q + 4)) ++ s.getWord32 (BitVec.ofNat 64 q) := by
  unfold MachineState.getWord32
  simp only [byteOffset_eq, bv_ofNat_toNat_of_lt (show q < 2^64 by omega),
    bv_ofNat_toNat_of_lt (show q + 4 < 2^64 by omega), align_ofNat q (by omega), align_ofNat (q+4) (by omega)]
  rw [show q + 4 - (q + 4) % 8 = q by omega, show q - q % 8 = q by omega, show (q + 4) % 8 / 4 = 1 by omega,
    show q % 8 / 4 = 0 by omega]
  generalize s.getMem (BitVec.ofNat 64 q) = w
  simp only [extractWord32]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  interval_cases i <;> simp


theorem dec1 (c : Nat) :
    BitVec.ofNat 64 (c + 1) + 18446744073709551615#64 = BitVec.ofNat 64 c := by
  rw [show (18446744073709551615#64 : BitVec 64) = -1#64 from rfl, ← BitVec.sub_eq_add_neg,
    ← bv_ofNat_add, BitVec.add_sub_cancel]

abbrev rleBCode : List (BitVec 32) := (rleCode.drop 5).take 3
shrincs_block rleBBlock := symRun {} rleBCode 0x1000#64 3

theorem rle_inner (pc0 : Word) (hc : CodeAt im pc0 rleCode) (hpc0 : pc0.toNat + 64 < 2^64) :
    ∀ (c o : Nat) (s : MachineState), 1 ≤ c → c < 2^20 → s.pc = pc0 + 16 →
      s.getReg .x7 = BitVec.ofNat 64 o → s.getReg .x29 = BitVec.ofNat 64 c → o % 4 = 0 → o + 4 * c ≤ 2^24 →
      ∃ t, Steps im s (4 * c) (4 * c) t ∧ t.pc = pc0 + 32 ∧ t.getReg .x7 = BitVec.ofNat 64 (o + 4 * c) ∧
        (∀ r, r ≠ .x7 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
        (∀ a, a % 4 = 0 → a < 2^24 → t.getWord32 (BitVec.ofNat 64 a) =
          if o ≤ a ∧ a < o + 4 * c then (s.getReg .x30).truncate 32 else s.getWord32 (BitVec.ofNat 64 a)) ∧
        (∀ q : Word, q.toNat + 8 ≤ o ∨ o + 4 * c ≤ q.toNat → t.getMem q = s.getMem q) := by
  intro c
  induction c with
  | zero => intro o s h; omega
  | succ c ih =>
    intro o s _ hclt hp h7 h29 ho hoz
    have hm : MEMORY_BYTES = 2^24 := rfl
    have hfsw : fetch im s = some (.base (.SW .x7 .x30 0)) := by
      rw [CodeAt.fetch_at hc 4 _ rfl s (by rw [hp]; rfl)]; rfl
    have hsw := step_sw s hfsw h7 ho (by rw [hm]; omega)
    generalize hs1 : (s.setWord32 (BitVec.ofNat 64 o) ((s.getReg .x30).truncate 32)).setPC (s.pc + 4) = s1 at hsw
    have hs1pc : s1.pc = pc0 + 20 := by
      rw [← hs1]; show s.pc + 4 = _; rw [hp]; bv_omega
    have hs1reg : ∀ r, s1.getReg r = s.getReg r := by
      intro r; rw [← hs1, MachineState.getReg_setPC]; unfold MachineState.setWord32; cases r <;> rfl
    have hcB : CodeAt im (pc0 + 20) rleBCode := by
      have := CodeAt.sub hc 5 3 (by decide)
      rwa [show pc0 + BitVec.ofNat 64 (4 * 5) = pc0 + 20 from rfl] at this
    let u := rleBBlock.res.st.toState s1 (rleBBlock.res.pc.eval s1 + (pc0 + 20 - 0x1000#64))
    have hrunB : Steps im s1 3 3 u :=
      symRun_reloc rleBBlock (by decide) hcB s1 hs1pc (by simp [Result.obligs, rleBBlock.res, Oblig.all])
    have hu7 : u.getReg .x7 = BitVec.ofNat 64 (o + 4) := by
      simp only [u, SymState.toState_getReg, rleBBlock.res, RegFile.get, E.eval, BinOp.eval, hs1reg, h7]
      rw [bv_ofNat_add]
    have hu29 : u.getReg .x29 = BitVec.ofNat 64 c := by
      simp only [u, SymState.toState_getReg, rleBBlock.res, RegFile.get, E.eval, BinOp.eval, hs1reg, h29]
      exact dec1 c
    have hureg : ∀ r, r ≠ .x7 → r ≠ .x29 → u.getReg r = s.getReg r := by
      intro r h1 h2
      rw [← hs1reg r]
      cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
    have humem : ∀ q, u.getMem q = s1.getMem q := SymState.memEq_of_nil rfl s1 _
    have hev : rleBBlock.res.pc.eval s1 =
        if (BitVec.ofNat 64 c != 0#64) = true then 4092#64 else 4108#64 := by
      have e : s1.getReg .x29 + 18446744073709551615#64 = BitVec.ofNat 64 c := by
        rw [hs1reg, h29]; exact dec1 c
      simp only [rleBBlock.res, E.eval, CmpOp.eval, BinOp.eval, e]
    -- memory facts of s1
    have hs1w : ∀ a, a % 4 = 0 → a < 2^24 → s1.getWord32 (BitVec.ofNat 64 a) =
        if a = o then (s.getReg .x30).truncate 32 else s.getWord32 (BitVec.ofNat 64 a) := by
      intro a ha haz
      rw [← hs1]; unfold MachineState.getWord32; rw [MachineState.getMem_setPC]
      exact w32_set s o a _ ho ha (by omega) haz
    have hs1m : ∀ q : Word, q.toNat + 8 ≤ o ∨ o + 4 ≤ q.toNat → s1.getMem q = s.getMem q := by
      intro q hq
      rw [← hs1, MachineState.getMem_setPC]
      exact mem_set_ne s o q _ (by omega) (by omega)
    cases c with
    | zero =>
      have hupc : u.pc = pc0 + 32 := by
        simp only [u, SymState.toState_pc]
        rw [hev]; simp only [show (BitVec.ofNat 64 0 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        bv_omega
      refine ⟨u, by simpa using hsw.trans hrunB, hupc, by rw [hu7], hureg, ?_, ?_⟩
      · intro a ha haz
        rw [show u.getWord32 (BitVec.ofNat 64 a) = s1.getWord32 (BitVec.ofNat 64 a) by
          unfold MachineState.getWord32; rw [humem], hs1w a ha haz]
        by_cases h : a = o
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · intro q hq; rw [humem, hs1m q (by omega)]
    | succ c' =>
      have hupc : u.pc = pc0 + 16 := by
        simp only [u, SymState.toState_pc]
        rw [hev, if_pos (by
          rw [bne_iff_ne]; intro e; have := congrArg BitVec.toNat e
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this)]
        bv_omega
      obtain ⟨t, hrun, htpc, ht7, htreg, htw, htm⟩ :=
        ih (o + 4) u (by omega) (by omega) hupc hu7 hu29 (by omega) (by omega)
      refine ⟨t, Steps.of_eq ((hsw.trans hrunB).trans hrun) (by omega) (by omega), htpc,
        by rw [ht7, show o + 4 + 4 * (c' + 1) = o + 4 * (c' + 1 + 1) by omega], ?_, ?_, ?_⟩
      · intro r h1 h2
        rw [htreg r h1 h2, hureg r h1 h2]
      · intro a ha haz
        have hu30 : u.getReg .x30 = s.getReg .x30 := hureg .x30 (by decide) (by decide)
        rw [htw a ha haz, hu30]
        have huw : u.getWord32 (BitVec.ofNat 64 a) = s1.getWord32 (BitVec.ofNat 64 a) := by
          unfold MachineState.getWord32; rw [humem]
        rw [huw, hs1w a ha haz]
        by_cases h1 : o + 4 ≤ a ∧ a < o + 4 + 4 * (c' + 1)
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1]
          by_cases h2 : a = o
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
      · intro q hq
        rw [htm q (by omega), humem, hs1m q (by omega)]



theorem getD_rep_append (c : Nat) (w : BitVec 32) (L : List (BitVec 32)) (i : Nat) :
    (List.replicate c w ++ L).getD i 0 = if i < c then w else L.getD (i - c) 0 := by
  by_cases h : i < c
  · rw [if_pos h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [if_neg h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp [List.getD_eq_getElem?_getD]

abbrev rleACode : List (BitVec 32) := (rleCode.drop 2).take 2
shrincs_block rleABlock := symRun {} rleACode 0x1000#64 2
abbrev rleCCode : List (BitVec 32) := (rleCode.drop 8).take 1
shrincs_block rleCBlock := symRun {} rleCCode 0x1000#64 1

theorem getByte_frame (s t : MachineState) (a : Nat) (ha : a < 2^64)
    (h : t.getMem (BitVec.ofNat 64 (a - a % 8)) = s.getMem (BitVec.ofNat 64 (a - a % 8))) :
    t.getByte (BitVec.ofNat 64 a) = s.getByte (BitVec.ofNat 64 a) := by
  unfold MachineState.getByte; rw [align_ofNat a ha, h]

theorem getWord32_frame (s t : MachineState) (a : Nat) (ha : a < 2^64)
    (h : t.getMem (BitVec.ofNat 64 (a - a % 8)) = s.getMem (BitVec.ofNat 64 (a - a % 8))) :
    t.getWord32 (BitVec.ofNat 64 a) = s.getWord32 (BitVec.ofNat 64 a) := by
  unfold MachineState.getWord32; rw [align_ofNat a ha, h]

theorem rle_outer (pc0 : Word) (hc : CodeAt im pc0 rleCode) (hpc0 : pc0.toNat + 64 < 2^64) :
    ∀ (es : List (Nat × BitVec 32)) (cp wp op : Nat) (s : MachineState), es ≠ [] →
      s.pc = pc0 → s.getReg .x5 = BitVec.ofNat 64 cp → s.getReg .x6 = BitVec.ofNat 64 wp →
      s.getReg .x7 = BitVec.ofNat 64 op → s.getReg .x28 = BitVec.ofNat 64 (cp + es.length) →
      wp % 4 = 0 → op % 4 = 0 → cp + es.length + 8 ≤ op → wp + 4 * es.length + 8 ≤ op →
      op + 4 * rleTotal es ≤ 2^24 →
      (∀ k (h : k < es.length), 1 ≤ es[k].1 ∧ es[k].1 < 256) →
      (∀ k (h : k < es.length), (s.getByte (BitVec.ofNat 64 (cp + k))).toNat = es[k].1) →
      (∀ k (h : k < es.length), s.getWord32 (BitVec.ofNat 64 (wp + 4 * k)) = es[k].2) →
      ∃ t, Steps im s (5 * es.length + 4 * rleTotal es) (5 * es.length + 4 * rleTotal es) t ∧
        t.pc = pc0 + 36 ∧
        (∀ a, a % 4 = 0 → a < 2^24 → t.getWord32 (BitVec.ofNat 64 a) =
          if op ≤ a ∧ a < op + 4 * rleTotal es then (rleExpand es).getD ((a - op) / 4) 0
          else s.getWord32 (BitVec.ofNat 64 a)) ∧
        (∀ q : Word, q.toNat + 8 ≤ op ∨ op + 4 * rleTotal es ≤ q.toNat → t.getMem q = s.getMem q) := by
  intro es
  induction es with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons e es ih =>
    intro cp wp op s _ hp h5 h6 h7 h28 hw4 ho4 hcpo hwpo hoz hcnt hbyte hword
    have hm : MEMORY_BYTES = 2^24 := rfl
    have hT : rleTotal (e :: es) = e.1 + rleTotal es := by simp [rleTotal]
    have hX : rleExpand (e :: es) = List.replicate e.1 e.2 ++ rleExpand es := by simp [rleExpand]
    have hlen : (e :: es).length = es.length + 1 := rfl
    obtain ⟨hc1, hc2⟩ := hcnt 0 (by simp)
    have hb0 := hbyte 0 (by simp)
    have hw0 := hword 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero, Nat.mul_zero] at hc1 hc2 hb0 hw0
    -- lbu
    have hf0 : fetch im s = some (.base (.LBU .x29 .x5 0)) := by
      rw [CodeAt.fetch_at hc 0 _ rfl s (by rw [hp]; exact (BitVec.add_zero _).symm)]; rfl
    have hr0 := step_lbu s hf0 h5 (by rw [hm]; omega)
    generalize hs1 : (s.setReg .x29 ((s.getByte (BitVec.ofNat 64 cp)).zeroExtend 64)).setPC (s.pc + 4) = s1 at hr0
    have hs1pc : s1.pc = pc0 + 4 := by rw [← hs1]; show s.pc + 4 = _; rw [hp]
    have hs1mem : ∀ q, s1.getMem q = s.getMem q := by intro q; rw [← hs1]; simp
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 e.1 := by
      rw [← hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]
      have hlt := (s.getByte (BitVec.ofNat 64 cp)).isLt
      simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (by omega)]; exact hb0
    have hs1reg : ∀ r, r ≠ .x29 → s1.getReg r = s.getReg r := by
      intro r hr; rw [← hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    -- lwu
    have hf1 : fetch im s1 = some (.base (.LWU .x30 .x6 0)) := by
      rw [CodeAt.fetch_at hc 1 _ rfl s1 (by rw [hs1pc]; rfl)]; rfl
    have hr1 := step_lwu s1 hf1 (by rw [hs1reg _ (by decide), h6]) hw4 (by rw [hm]; omega)
    generalize hs2 : (s1.setReg .x30 ((s1.getWord32 (BitVec.ofNat 64 wp)).zeroExtend 64)).setPC (s1.pc + 4) = s2 at hr1
    have hs2pc : s2.pc = pc0 + 8 := by rw [← hs2]; show s1.pc + 4 = _; rw [hs1pc]; bv_omega
    have hs2mem : ∀ q, s2.getMem q = s.getMem q := by intro q; rw [← hs2]; simp [hs1mem]
    have hs2_30 : (s2.getReg .x30).truncate 32 = e.2 := by
      rw [← hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      have : s1.getWord32 (BitVec.ofNat 64 wp) = s.getWord32 (BitVec.ofNat 64 wp) := by
        unfold MachineState.getWord32; rw [hs1mem]
      rw [this, hw0]; apply BitVec.eq_of_toNat_eq; simp
    have hs2reg : ∀ r, r ≠ .x29 → r ≠ .x30 → s2.getReg r = s.getReg r := by
      intro r h1 h2; rw [← hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2), hs1reg r h1]
    have hs2_29 : s2.getReg .x29 = BitVec.ofNat 64 e.1 := by
      rw [← hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_29]
    -- block A
    have hcA : CodeAt im (pc0 + 8) rleACode := by
      have := CodeAt.sub hc 2 2 (by decide)
      rwa [show pc0 + BitVec.ofNat 64 (4 * 2) = pc0 + 8 from rfl] at this
    let u := rleABlock.res.st.toState s2 (rleABlock.res.pc.eval s2 + (pc0 + 8 - 0x1000#64))
    have hrA : Steps im s2 2 2 u :=
      symRun_reloc rleABlock (by decide) hcA s2 hs2pc (by simp [Result.obligs, rleABlock.res, Oblig.all])
    have hupc : u.pc = pc0 + 16 := by
      have h : u.pc = (pc0 + 8) + 4 * 2 := by
        simp only [u, SymState.toState_pc, rleABlock.res, E.eval]
        exact bv_reloc_eq (pc0 + 8) _ _ rfl
      rw [h]; bv_omega
    have hu5 : u.getReg .x5 = BitVec.ofNat 64 (cp + 1) := by
      simp only [u, SymState.toState_getReg, rleABlock.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs2reg _ (by decide) (by decide), h5, bv_ofNat_add]
    have hu6 : u.getReg .x6 = BitVec.ofNat 64 (wp + 4) := by
      simp only [u, SymState.toState_getReg, rleABlock.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs2reg _ (by decide) (by decide), h6, bv_ofNat_add]
    have hureg : ∀ r, r ≠ .x5 → r ≠ .x6 → u.getReg r = s2.getReg r := by
      intro r h1 h2
      simp only [u, SymState.toState_getReg]
      cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
    have humem : ∀ q, u.getMem q = s.getMem q := fun q => (SymState.memEq_of_nil rfl s2 _ q).trans (hs2mem q)
    -- inner
    obtain ⟨v, hrI, hvpc, hv7, hvreg, hvw, hvm⟩ := rle_inner pc0 hc hpc0 e.1 op u hc1 (by omega) hupc
      (by rw [hureg _ (by decide) (by decide), hs2reg _ (by decide) (by decide), h7])
      (by rw [hureg _ (by decide) (by decide), hs2_29]) ho4 (by rw [hT] at hoz; omega)
    have hv30 : (v.getReg .x30).truncate 32 = e.2 := by
      rw [hvreg _ (by decide) (by decide), hureg _ (by decide) (by decide), hs2_30]
    have hvmem : ∀ q : Word, q.toNat + 8 ≤ op → v.getMem q = s.getMem q := by
      intro q hq; rw [hvm q (.inl hq), humem]
    -- block C
    have hcC : CodeAt im (pc0 + 32) rleCCode := by
      have := CodeAt.sub hc 8 1 (by decide)
      rwa [show pc0 + BitVec.ofNat 64 (4 * 8) = pc0 + 32 from rfl] at this
    let w := rleCBlock.res.st.toState v (rleCBlock.res.pc.eval v + (pc0 + 32 - 0x1000#64))
    have hrC : Steps im v 1 1 w :=
      symRun_reloc rleCBlock (by decide) hcC v hvpc (by simp [Result.obligs, rleCBlock.res, Oblig.all])
    have hv5 : v.getReg .x5 = BitVec.ofNat 64 (cp + 1) := by
      rw [hvreg _ (by decide) (by decide), hu5]
    have hv28 : v.getReg .x28 = BitVec.ofNat 64 (cp + (es.length + 1)) := by
      rw [hvreg _ (by decide) (by decide), hureg _ (by decide) (by decide), hs2reg _ (by decide) (by decide), h28]; rfl
    have hwreg : ∀ r, w.getReg r = v.getReg r := by
      intro r; simp only [w, SymState.toState_getReg]
      cases r <;> rfl
    have hwmem : ∀ q, w.getMem q = v.getMem q := SymState.memEq_of_nil rfl v _
    have hev : rleCBlock.res.pc.eval v =
        if (BitVec.ofNat 64 (cp + 1) != BitVec.ofNat 64 (cp + (es.length + 1))) = true then 4064#64 else 4100#64 := by
      simp only [rleCBlock.res, E.eval, CmpOp.eval, hv5, hv28]
    have hwv : ∀ a, a % 4 = 0 → a < 2^24 → w.getWord32 (BitVec.ofNat 64 a) =
        if op ≤ a ∧ a < op + 4 * e.1 then e.2 else s.getWord32 (BitVec.ofNat 64 a) := by
      intro a ha haz
      have : w.getWord32 (BitVec.ofNat 64 a) = v.getWord32 (BitVec.ofNat 64 a) := by
        unfold MachineState.getWord32; rw [hwmem]
      have hu30 : (u.getReg .x30).truncate 32 = e.2 := by
        rw [hureg _ (by decide) (by decide), hs2_30]
      rw [this, hvw a ha haz, hu30]
      have : u.getWord32 (BitVec.ofNat 64 a) = s.getWord32 (BitVec.ofNat 64 a) := by
        unfold MachineState.getWord32; rw [humem]
      rw [this]
    cases es with
    | nil =>
      have hwpc : w.pc = pc0 + 36 := by
        simp only [w, SymState.toState_pc]; rw [hev]
        simp only [List.length_nil, Nat.zero_add, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        bv_omega
      have hT0 : rleTotal [e] = e.1 := by simp [rleTotal]
      refine ⟨w, Steps.of_eq (((hr0.trans hr1).trans hrA).trans hrI |>.trans hrC) (by simp [hT0]; omega)
        (by simp [hT0]; omega), hwpc, ?_, ?_⟩
      · intro a ha haz
        rw [hwv a ha haz, hT0]
        by_cases h : op ≤ a ∧ a < op + 4 * e.1
        · rw [if_pos h, if_pos h, hX]; simp [rleExpand, getD_rep_append, show (a - op) / 4 < e.1 by omega]
        · rw [if_neg h, if_neg h]
      · intro q hq; rw [hwmem, hvm q (by rw [hT0] at hq; exact hq), humem]
    | cons e2 es2 =>
      have hwpc : w.pc = pc0 := by
        simp only [w, SymState.toState_pc]; rw [hev, if_pos (by
          rw [bne_iff_ne]; intro hh; have := congrArg BitVec.toNat hh
          rw [bv_ofNat_toNat_of_lt (by simp at hcpo; omega), bv_ofNat_toNat_of_lt (by simp at hcpo; omega)] at this
          simp at this)]
        bv_omega
      have hlen2 : (e :: e2 :: es2).length = (e2 :: es2).length + 1 := rfl
      obtain ⟨t, hrT, htpc, htw, htm⟩ := ih (cp + 1) (wp + 4) (op + 4 * e.1) w (by simp) hwpc
        (by rw [hwreg, hv5]) (by rw [hwreg, hvreg _ (by decide) (by decide), hu6])
        (by rw [hwreg, hv7]) (by rw [hwreg, hv28]; first | rfl | (congr 1; simp; omega))
        (by omega) (by omega) (by rw [hlen2] at hcpo; omega) (by rw [hlen2] at hwpo; omega)
        (by rw [hT] at hoz; omega)
        (fun k hk => hcnt (k + 1) (by simp at hk ⊢; omega))
        (fun k hk => by
          have hb := hbyte (k + 1) (by simp at hk ⊢; omega)
          rw [show cp + (k + 1) = cp + 1 + k by omega] at hb
          rw [getByte_frame s w _ (by omega) (by
            rw [hwmem]; apply hvmem; rw [bv_ofNat_toNat_of_lt (by omega)]; simp at hk hcpo; omega)]
          exact hb)
        (fun k hk => by
          have hb := hword (k + 1) (by simp at hk ⊢; omega)
          rw [show wp + 4 * (k + 1) = wp + 4 + 4 * k by omega] at hb
          rw [getWord32_frame s w _ (by omega) (by
            rw [hwmem]; apply hvmem; rw [bv_ofNat_toNat_of_lt (by omega)]; simp at hk hwpo; omega)]
          exact hb)
      refine ⟨t, Steps.of_eq ((((hr0.trans hr1).trans hrA).trans hrI |>.trans hrC).trans hrT)
        (by rw [hT, hlen2]; ring_nf) (by rw [hT, hlen2]; ring_nf), htpc, ?_, ?_⟩
      · intro a ha haz
        rw [htw a ha haz, hwv a ha haz, hT, hX, getD_rep_append]
        by_cases h1 : op + 4 * e.1 ≤ a ∧ a < op + 4 * e.1 + 4 * rleTotal (e2 :: es2)
        · rw [if_pos h1, if_pos (by omega), if_neg (by omega)]
          congr 1; omega
        · rw [if_neg h1]
          by_cases h2 : op ≤ a ∧ a < op + 4 * e.1
          · rw [if_pos h2, if_pos (by omega), if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
      · intro q hq
        rw [htm q (by rw [hT] at hq; omega), hwmem, hvm q (by rw [hT] at hq; omega), humem]


/-! ### Reading the staged stream -/

theorem flatMap_u32le_drop (L : List (Nat × BitVec 32)) :
    ∀ k, (L.flatMap (fun e => u32le e.2)).drop (4 * k) = (L.drop k).flatMap (fun e => u32le e.2) := by
  induction L with
  | nil => intro k; simp
  | cons e L ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.flatMap_cons, show 4 * (k + 1) = (u32le e.2).length + 4 * k by rw [u32le_length]; ring,
        ← List.drop_drop, List.drop_left, ih k, List.drop_succ_cons]

theorem flatMap_u32le_get (L : List (Nat × BitVec 32)) (k i : Nat) (hk : k < L.length) (hi : i < 4) :
    (L.flatMap (fun e => u32le e.2))[4 * k + i]? = (u32le L[k].2)[i]? := by
  rw [← List.getElem?_drop, flatMap_u32le_drop, List.drop_eq_getElem_cons hk, List.flatMap_cons,
    List.getElem?_append_left (by rw [u32le_length]; exact hi)]

theorem stream_count (k : Nat) (hk : k < 1067) :
    rleStream[k]? = some (BitVec.ofNat 8 (rleEntries[k]'(by rw [rleEntries_length]; exact hk)).1) := by
  unfold rleStream
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by simp [rleEntries_length, hk]),
    List.getElem?_map, List.getElem?_eq_getElem (by rw [rleEntries_length]; exact hk)]
  rfl

theorem stream_word (k i : Nat) (hk : k < 1067) (hi : i < 4) :
    rleStream[1072 + 4 * k + i]? = (u32le (rleEntries[k]'(by rw [rleEntries_length]; exact hk)).2)[i]? := by
  unfold rleStream
  have h1 : (rleEntries.map (fun e => BitVec.ofNat 8 e.1) ++ List.replicate 5 (0 : BitVec 8)).length = 1072 := by
    simp [rleEntries_length]
  rw [List.getElem?_append_left (by
      rw [List.length_append, h1, flatMap_u32le_length, rleEntries_length]; omega),
    List.getElem?_append_right (by rw [h1]; omega), h1,
    show 1072 + 4 * k + i - 1072 = 4 * k + i by omega,
    flatMap_u32le_get _ _ _ (by rw [rleEntries_length]; exact hk) hi]

theorem extractWord32_bytes (w : Word) (h : Nat) (hh : h < 2) :
    extractWord32 w h = extractByte w (4 * h + 3) ++ extractByte w (4 * h + 2) ++
      extractByte w (4 * h + 1) ++ extractByte w (4 * h) := by
  have : h = 0 ∨ h = 1 := by omega
  rcases this with rfl | rfl <;> simp only [extractWord32, extractByte] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft] <;> interval_cases i <;> simp

theorem u32le_join (w : BitVec 32) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]; interval_cases i <;> simp

theorem bytesToWordLE_u32le (a b : BitVec 32) : bytesToWordLE (u32le a ++ u32le b) = b ++ a := by
  simp only [bytesToWordLE, u32le, List.cons_append, List.nil_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]; interval_cases i <;> simp

theorem staged_byte (s : MachineState) (X : Nat) (hX : X % 8 = 0) (hXz : X + 5344 ≤ 2 ^ 24)
    (hst : ∀ i < 668, s.getMem (BitVec.ofNat 64 (X + 8 * i)) = bytesToWordLE ((rleStream.drop (8 * i)).take 8))
    (k : Nat) (hk : k < 1067) :
    (s.getByte (BitVec.ofNat 64 (X + k))).toNat = (rleEntries[k]'(by rw [rleEntries_length]; exact hk)).1 := by
  unfold MachineState.getByte
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega), align_ofNat _ (by omega),
    show X + k - (X + k) % 8 = X + 8 * (k / 8) by omega, hst (k / 8) (by omega),
    extractByte_bytesToWordLE _ _ (by omega), List.getElem?_take, if_pos (by omega),
    List.getElem?_drop, show 8 * (k / 8) + (X + k) % 8 = k by omega, stream_count k hk]
  have hc := List.all_eq_true.mp rle_cnt_ok _ (List.getElem_mem (h := by rw [rleEntries_length]; exact hk))
  simp only [decide_eq_true_eq] at hc
  simp only [Option.getD_some, BitVec.toNat_ofNat]
  omega

theorem staged_word (s : MachineState) (X : Nat) (hX : X % 8 = 0) (hXz : X + 5344 ≤ 2 ^ 24)
    (hst : ∀ i < 668, s.getMem (BitVec.ofNat 64 (X + 8 * i)) = bytesToWordLE ((rleStream.drop (8 * i)).take 8))
    (k : Nat) (hk : k < 1067) :
    s.getWord32 (BitVec.ofNat 64 (X + 1072 + 4 * k)) = (rleEntries[k]'(by rw [rleEntries_length]; exact hk)).2 := by
  unfold MachineState.getWord32
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega), align_ofNat _ (by omega),
    show X + 1072 + 4 * k - (X + 1072 + 4 * k) % 8 = X + 8 * ((1072 + 4 * k) / 8) by omega,
    hst _ (by omega), extractWord32_bytes _ _ (by omega)]
  have hb : ∀ i < 4, extractByte (bytesToWordLE ((rleStream.drop (8 * ((1072 + 4 * k) / 8))).take 8))
      (4 * ((X + 1072 + 4 * k) % 8 / 4) + i) =
      ((u32le (rleEntries[k]'(by rw [rleEntries_length]; exact hk)).2)[i]?).getD 0 := by
    intro i hi
    rw [extractByte_bytesToWordLE _ _ (by omega), List.getElem?_take, if_pos (by omega),
      List.getElem?_drop, show 8 * ((1072 + 4 * k) / 8) + (4 * ((X + 1072 + 4 * k) % 8 / 4) + i) =
        1072 + 4 * k + i by omega, stream_word k i hk hi]
  rw [hb 3 (by omega), hb 2 (by omega), hb 1 (by omega), show 4 * ((X + 1072 + 4 * k) % 8 / 4) =
    4 * ((X + 1072 + 4 * k) % 8 / 4) + 0 from rfl, hb 0 (by omega)]
  exact u32le_join _

theorem tail_dword (j : Nat) (hj : j < 1480) :
    bytesToWordLE ((Survive.vfTail.drop (8 * j)).take 8) =
      (rleExpand rleEntries).getD (2 * j + 1) 0 ++ (rleExpand rleEntries).getD (2 * j) 0 := by
  have hlen : (rleExpand rleEntries).length = 2960 := by rw [rleExpand_length, rleTotal_eq]
  have h1 : (Survive.vfTail.drop (8 * j)).take 8 = ((Survive.vfTail.take 11840).drop (8 * j)).take 8 := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hg : ∀ L : List (BitVec 32), ∀ m, (L.flatMap u32le).drop (4 * m) = (L.drop m).flatMap u32le := by
    intro L; induction L with
    | nil => intro m; simp
    | cons e L ih =>
      intro m; cases m with
      | zero => rfl
      | succ m =>
        rw [List.flatMap_cons, show 4 * (m + 1) = (u32le e).length + 4 * m by rw [u32le_length]; ring,
          ← List.drop_drop, List.drop_left, ih m, List.drop_succ_cons]
  rw [h1, rle_tail_eq, show 8 * j = 4 * (2 * j) by ring, hg,
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by simp [hlen]; omega),
    List.flatMap_cons, List.flatMap_cons, ← List.append_assoc,
    List.take_append_of_le_length (by simp [u32le_length]), List.take_of_length_le (by simp [u32le_length]),
    bytesToWordLE_u32le, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  rfl


shrincs_block rleInitBlock := symRun {} rleInitCode 0x1000#64 5

/-- The expander: from a stream staged at `0x100000`, rebuild the `11,840 B` tail at `0xffcf70`. -/
theorem rle_run {im : Image} {base : Word} (hc : CodeAt im base (rleInitCode ++ rleCode))
    (hb : base.toNat + 100 < 2 ^ 64) {s : MachineState} (hp : s.pc = base)
    (hst : ∀ i < 668, s.getMem (BitVec.ofNat 64 (0x100000 + 8 * i)) =
      bytesToWordLE ((rleStream.drop (8 * i)).take 8)) :
    ∃ t, Steps im s 17180 17180 t ∧ t.pc = base + 56 ∧
      (∀ j < 1480, t.getMem (BitVec.ofNat 64 (0xffcf70 + 8 * j)) =
        bytesToWordLE ((Survive.vfTail.drop (8 * j)).take 8)) ∧
      (∀ q : Word, q.toNat + 8 ≤ 0xffcf70 ∨ 0xfffdb0 ≤ q.toNat → t.getMem q = s.getMem q) := by
  have hcI : CodeAt im base rleInitCode := by
    have h := CodeAt.sub hc 0 5 (by decide)
    rwa [show ((rleInitCode ++ rleCode).drop 0).take 5 = rleInitCode from rfl, BitVec.add_zero] at h
  have hcR : CodeAt im (base + 20) rleCode := by
    have h := CodeAt.sub hc 5 9 (by decide)
    rwa [show ((rleInitCode ++ rleCode).drop 5).take 9 = rleCode from rfl] at h
  let u := rleInitBlock.res.st.toState s (rleInitBlock.res.pc.eval s + (base - 0x1000#64))
  have hrunI : Steps im s 5 5 u :=
    symRun_reloc rleInitBlock (by decide) hcI s hp (by simp [Result.obligs, rleInitBlock.res, Oblig.all])
  have hupc : u.pc = base + 20 := by
    have h : u.pc = base + 4 * 5 := by
      simp only [u, SymState.toState_pc, rleInitBlock.res, E.eval]
      exact bv_reloc_eq base _ _ rfl
    rw [h]; rfl
  have hu5 : u.getReg .x5 = BitVec.ofNat 64 0x100000 := by
    simp only [u, SymState.toState_getReg, rleInitBlock.res, RegFile.get, E.eval]
  have hu6 : u.getReg .x6 = BitVec.ofNat 64 (0x100000 + 1072) := by
    simp only [u, SymState.toState_getReg, rleInitBlock.res, RegFile.get, E.eval]
  have hu7 : u.getReg .x7 = BitVec.ofNat 64 0xffcf70 := by
    simp only [u, SymState.toState_getReg, rleInitBlock.res, RegFile.get, E.eval]
  have hu28 : u.getReg .x28 = BitVec.ofNat 64 (0x100000 + rleEntries.length) := by
    simp only [u, SymState.toState_getReg, rleInitBlock.res, RegFile.get, E.eval, rleEntries_length]
  have humem : ∀ q, u.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have hhst : ∀ i < 668, u.getMem (BitVec.ofNat 64 (0x100000 + 8 * i)) =
      bytesToWordLE ((rleStream.drop (8 * i)).take 8) := fun i hi => (humem _).trans (hst i hi)
  have hne : rleEntries ≠ [] := by
    intro h; have := congrArg List.length h; rw [rleEntries_length] at this; simp at this
  obtain ⟨t, hrun, htpc, htw, htm⟩ := rle_outer (base + 20) hcR (by bv_omega) rleEntries 0x100000
    (0x100000 + 1072) 0xffcf70 u hne hupc hu5 hu6 hu7 hu28 (by decide) (by decide)
    (by rw [rleEntries_length]; decide) (by rw [rleEntries_length]; decide) (by rw [rleTotal_eq]; decide)
    (fun k hk => by
      have hc := List.all_eq_true.mp rle_cnt_ok _ (List.getElem_mem hk)
      simpa using hc)
    (fun k hk => staged_byte u 0x100000 (by decide) (by decide) hhst k (by rwa [rleEntries_length] at hk))
    (fun k hk => staged_word u 0x100000 (by decide) (by decide) hhst k (by rwa [rleEntries_length] at hk))
  rw [rleEntries_length, rleTotal_eq] at hrun
  rw [rleTotal_eq] at htw htm
  refine ⟨t, Steps.of_eq (hrunI.trans hrun) (by norm_num) (by norm_num), by rw [htpc]; bv_omega, ?_, ?_⟩
  · intro j hj
    rw [mem_split t _ (by omega) (by omega), htw _ (by omega) (by omega), htw _ (by omega) (by omega),
      if_pos (by omega), if_pos (by omega), tail_dword j hj,
      show (0xffcf70 + 8 * j + 4 - 0xffcf70) / 4 = 2 * j + 1 by omega,
      show (0xffcf70 + 8 * j - 0xffcf70) / 4 = 2 * j by omega]
  · intro q hq
    rw [htm q (by omega), humem]

end ShrincsGolfCandidate.S2769.Machine.BootRle
