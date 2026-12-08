import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# Compact PIS-2 Depth-First Keygen Model (`SmallKeygen/Model.lean`)

Defines the 133-instruction (`532 B`) RV64IM key generator (`compactCode` / `compactImage`)
for `M167_2832` (`S = 2812 B`, PIS-2, `htN 3 = 422`, `HI_A = 148`, `HI_1 = 176`), and its
depth-first ideal treehash model `treehashM` / `keygenIdeal`.
-/

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832 ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Scheme (hQuery htChainM htLeafChainsM htLeafM htPadLeafM)

def treehashM (skSeed : BitVec 128) : Nat → Nat → OracleComp HashSpec (BitVec 256)
  | 0, base => do
      if base < htN 3 then do
        let (raw, _) ← htLeafM skSeed 3 0 base none
        pure raw
      else
        htPadLeafM skSeed 3 0 base
  | h + 1, base => do
      let left ← treehashM skSeed h (2 * base)
      let right ← treehashM skSeed h (2 * base + 1)
      hQuery (wireH 3 0 base h (merkleNodeOf left) (merkleNodeOf right))

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let root ← treehashM (skSeedOf sk) (htHeight 3) 0
  pure (some (pkRootOf root))

/-- 133-instruction (`532 B`) depth-first PIS-2 RV64IM keygen program. -/
def compactCode : List (BitVec 32) := [
  0x000031b7#32, 0x00900913#32, 0x00003423#32, 0x20018613#32, 0x04000593#32, 0x014000ef#32, 0x02e03023#32, 0x03c03423#32,
  0x00100293#32, 0x1e00006f#32, 0x06090463#32, 0xfe810113#32, 0x00113023#32, 0xfff90913#32, 0xff1ff0ef#32, 0x00e13423#32,
  0x00f13823#32, 0x00198993#32, 0xfe1ff0ef#32, 0x00013083#32, 0x01c91393#32, 0x00190913#32, 0x0129d333#32, 0x01031313#32,
  0x00c36333#32, 0x00736333#32, 0x00813e83#32, 0x01013f03#32, 0x6061b023#32, 0x61d1b823#32, 0x61e1bc23#32, 0x62e1b023#32,
  0x62f1b423#32, 0x60018513#32, 0x01810113#32, 0x1540006f#32, 0x01099c13#32, 0x003c6c33#32, 0x100c6c93#32, 0x001c6313#32,
  0x00603023#32, 0x1a600393#32, 0x1479fe63#32, 0x04018613#32, 0x00000513#32, 0x00000073#32, 0x100003b7#32, 0x00736333#32,
  0x00603023#32, 0x06018613#32, 0x00000073#32, 0x20018613#32, 0x00000b13#32, 0x0701b703#32, 0x0781b783#32, 0x06018e13#32,
  0x00000313#32, 0x00000393#32, 0x000b0e93#32, 0x00500893#32, 0x001eff13#32, 0x000f0663#32, 0x00e34333#32, 0x00f3c3b3#32,
  0x43f7df13#32, 0x087f7f13#32, 0x00179793#32, 0x03f75f93#32, 0x01f7e7b3#32, 0x00171713#32, 0x01e74733#32, 0x001ede93#32,
  0xfff88893#32, 0xfc0896e3#32, 0x000e3703#32, 0x008e3783#32, 0x00674733#32, 0x0077c7b3#32, 0xff0e0e13#32, 0x03018f13#32,
  0xfbee10e3#32, 0x01cb1e13#32, 0x018e6e33#32, 0x00000813#32, 0x00000e93#32, 0x00018513#32, 0x02a00f13#32, 0x0b000f93#32,
  0x021e9313#32, 0x01c36333#32, 0x02881393#32, 0x00736333#32, 0x0061b023#32, 0x00e1b823#32, 0x00f1bc23#32, 0x00000073#32,
  0x00063703#32, 0x00863783#32, 0x01063803#32, 0x03f87833#32, 0x00779793#32, 0x0077d793#32, 0x03981313#32, 0x0067e7b3#32,
  0x00785813#32, 0x09400f93#32, 0x001e8e93#32, 0xfbee9ae3#32, 0x028b0313#32, 0x00681333#32, 0x006cecb3#32, 0x004b1313#32,
  0x40e33823#32, 0x40f33c23#32, 0x001b0b13#32, 0x01600313#32, 0xf06b12e3#32, 0x40000513#32, 0x01953023#32, 0x18000593#32,
  0x00000073#32, 0x00063703#32, 0x00863e03#32, 0x01063303#32, 0x03f37333#32, 0x006607a3#32, 0x00863783#32, 0x04000593#32,
  0x00008067#32, 0x00000513#32, 0x00000073#32, 0xff060513#32, 0xfc9ff06f#32
]

def compactImage : Image := ⟨compactCode, []⟩

def compactImages : Program → Image
  | .keygen => compactImage
  | .sign => Machine.Images.signImage
  | .verify => Machine.Images.verifyImage

def compactSubmission : Submission := ⟨m167Sizes, Machine.Images.m167Layout, compactImages⟩

theorem compactImage_byteSize : compactImage.byteSize = 532 := by decide +kernel

end ShrincsGolfCandidate.M167_2832.SmallKeygen
