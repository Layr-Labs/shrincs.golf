import ShrincsGolfCandidate.M167_2832.Machine.Base
import ShrincsGolfCandidate.M167_2832.Scheme

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832 ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Scheme

/-!
# Compact keygen v2 (PIS-2)

 Ideal side delegates to the scheme's `htLeafM`/`htPadLeafM` (PIS-2 seed derivation:
 2 PRF calls + cubic Horner starts). The guest program embeds the proven
 `CODE_pis_starts` block verbatim and runs a table-driven chain loop; the pad path
 keeps the single-PRF pack. No intermediate-node saving (keygen never saves).
-/

/-- DFS Merkle treehash. The `targetLeaf`/`saveV` arguments are retained for interface
compatibility with the refinement framework but ignored (keygen saves nothing). -/
def treehashM (skSeed : BitVec 128) (layer tree : Nat)
    (_targetLeaf : Option Nat) (_saveV : Option (Nat → Nat)) :
    Nat → Nat → OracleComp HashSpec (BitVec 256 × List Node × List Node)
  | 0, base => do
      if base < htN layer then
        let (nd, saved) ← htLeafM skSeed layer tree base none
        pure (nd, [], saved)
      else
        let nd ← htPadLeafM skSeed layer tree base
        pure (nd, [], [])
  | h + 1, base => do
      let (left, _, _) ← treehashM skSeed layer tree none none h (2 * base)
      let (right, _, _) ← treehashM skSeed layer tree none none h (2 * base + 1)
      let ans ← hQuery (wireH layer tree base h (merkleNodeOf left) (merkleNodeOf right))
      pure (ans, [], [])

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let (root, _, _) ← treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0
  pure (some (pkRootOf root))

def compactCode : List (BitVec 32) := [
  0x000031b7#32, 0x00900913#32, 0x00003423#32, 0x20018613#32, 0x04000593#32, 0x014000ef#32,
  0x02e03023#32, 0x03c03423#32, 0x00100293#32, 0x0e40006f#32, 0x06090463#32, 0xfe810113#32,
  0x00113023#32, 0xfff90913#32, 0xff1ff0ef#32, 0x00e13423#32, 0x00f13823#32, 0x00198993#32,
  0xfe1ff0ef#32, 0x00013083#32, 0x01c91393#32, 0x00190913#32, 0x0129d333#32, 0x01031313#32,
  0x00c36333#32, 0x00736333#32, 0x00813e83#32, 0x01013f03#32, 0x6061b023#32, 0x61d1b823#32,
  0x61e1bc23#32, 0x62e1b023#32, 0x62f1b423#32, 0x60018513#32, 0x01810113#32, 0x1a40006f#32,
  0x01099c13#32, 0x003c6c33#32, 0x00000b13#32, 0x100c6c93#32, 0x1a600313#32, 0x0469fa63#32,
  0x00300513#32, 0x00000593#32, 0x00098613#32, 0x01600693#32, 0x00001737#32, 0x40070713#32,
  0x00400793#32, 0x00070a93#32, 0x00008493#32, 0x048000ef#32, 0x00048093#32, 0x00000293#32,
  0x04000593#32, 0x20018613#32, 0x000ab703#32, 0x008ab783#32, 0x1740046f#32, 0x010a8a93#32,
  0xfe6b18e3#32, 0x1340006f#32, 0x01bb1313#32, 0x01836333#32, 0x00136313#32, 0x00603023#32,
  0x00000513#32, 0x00000073#32, 0x1440006f#32, 0x00001837#32, 0x00c51313#32, 0x01061393#32,
  0x00736333#32, 0x00136313#32, 0x00683023#32, 0x00b83423#32, 0x01003383#32, 0x00783823#32,
  0x01803383#32, 0x00783c23#32, 0x02083023#32, 0x02083423#32, 0x02083823#32, 0x02083c23#32,
  0x00000293#32, 0x00080513#32, 0x04000593#32, 0x04080613#32, 0x00000073#32, 0x100003b7#32,
  0x00736333#32, 0x00683023#32, 0x02080613#32, 0x00000073#32, 0x04083303#32, 0x00683023#32,
  0x04883303#32, 0x00683423#32, 0x05083303#32, 0x00683823#32, 0x05883303#32, 0x00683c23#32,
  0x00000893#32, 0x03083503#32, 0x03883583#32, 0x02080f13#32, 0x00000313#32, 0x00000393#32,
  0x00088e13#32, 0x00500e93#32, 0x001e7293#32, 0x00028663#32, 0x00a34333#32, 0x00b3c3b3#32,
  0x03f5d293#32, 0x00159593#32, 0x03f55f93#32, 0x01f5e5b3#32, 0x00151513#32, 0x405002b3#32,
  0x0872f293#32, 0x00554533#32, 0x001e5e13#32, 0xfffe8e93#32, 0xfc0e94e3#32, 0x000f3283#32,
  0x00534533#32, 0x008f3283#32, 0x0053c5b3#32, 0xff0f0f13#32, 0xfb0f70e3#32, 0x00f892b3#32,
  0x00e282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00188893#32, 0xf6d8eee3#32, 0x00008067#32,
  0x01953023#32, 0x18000593#32, 0x00000073#32, 0x00063703#32, 0x00863e03#32, 0x01063303#32,
  0x03f37333#32, 0x006607a3#32, 0x00863783#32, 0x04000593#32, 0x00008067#32, 0xff060513#32,
  0xfd1ff06f#32, 0x01cb1e13#32, 0x018e6e33#32, 0x00000813#32, 0x00000e93#32, 0x00018513#32,
  0x02a00f13#32, 0x09b00f93#32, 0x021e9313#32, 0x01c36333#32, 0x02881393#32, 0x00736333#32,
  0x0061b023#32, 0x00e1b823#32, 0x00f1bc23#32, 0x00000073#32, 0x00063703#32, 0x00863783#32,
  0x01063803#32, 0x03f87833#32, 0x00779793#32, 0x0077d793#32, 0x03981313#32, 0x0067e7b3#32,
  0x00785813#32, 0x08c00f93#32, 0x001e8e93#32, 0xfbee9ae3#32, 0x028b0313#32, 0x00681333#32,
  0x006cecb3#32, 0x004b1313#32, 0x40e33823#32, 0x40f33c23#32, 0x40000513#32, 0x001b0b13#32,
  0x01600313#32, 0x00040067#32
]

def compactImage : Image := ⟨compactCode, []⟩
def compactImages : Program → Image
  | .keygen => compactImage
  | .sign => Machine.Images.signImage
  | .verify => Machine.Images.verifyImage

def compactSubmission : Submission := ⟨m167Sizes, Machine.Images.m167Layout, compactImages⟩

/-- The embedded PIS-2 starts block (word index 69), for the refinement's `pisStarts_spec`. -/
def pisBlk : List (BitVec 32) := (compactCode.drop 69).take 69

abbrev PIS_PC : Word := 0x1114#64

end ShrincsGolfCandidate.M167_2832.SmallKeygen
