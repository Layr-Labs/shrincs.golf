import ShrincsGolf

/-!
# `M167_2832` Compact Recursive Keygen Image (`CompactKeygen.lean`)

Port of the 109-instruction (`436 B`, `0 B` rodata) recursive post-order L3 keygen image
(`-1,332 B` vs the `1,768 B` heap-based `keygenImage`), updated for `M167_2832` constants:
- `htN 3 = 416` (`0x1a000313` at `0x10b0`, index 44)
- `HI_1 = 146` (`0x09200f93` at `0x1138`, index 78)
- `HI_A = 136` (`0x08800f93` at `0x1180`, index 96)
- `htHeight 3 = 9`, `htL 3 = 22`, `htW 3 - 1 = 42`, `WOTS_LEAF_BLOCKS = 6`,
  `layout = { secretKey := 0, publicKey := 32, message := 48, signature := 80 }`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.CompactKeygen

open ShrincsGolf ShrincsGolf.Riscv

def compactKeygenCode : List (BitVec 32) := [
  0x000031b7#32, 0x00900913#32, 0x00003423#32, 0x20018613#32, 0x04000593#32, 0x014000ef#32,
  0x02e03023#32, 0x03c03423#32, 0x00100293#32, 0x0900006f#32, 0x06090463#32, 0xfe810113#32,
  0x00113023#32, 0xfff90913#32, 0xff1ff0ef#32, 0x00e13423#32, 0x00f13823#32, 0x00198993#32,
  0xfe1ff0ef#32, 0x00013083#32, 0x01c91393#32, 0x00190913#32, 0x0129d333#32, 0x01031313#32,
  0x00c36333#32, 0x00736333#32, 0x00813e83#32, 0x01013f03#32, 0x6061b023#32, 0x61d1b823#32,
  0x61e1bc23#32, 0x62e1b023#32, 0x62f1b423#32, 0x60018513#32, 0x01810113#32, 0x0600006f#32,
  0x01099c13#32, 0x003c6c33#32, 0x00000b13#32, 0x100c6c93#32, 0x01bb1313#32, 0x01836333#32,
  0x00136313#32, 0x00603023#32, 0x1a000313#32, 0x00000513#32, 0x00000073#32, 0x0469fe63#32,
  0x00063703#32, 0x00863783#32, 0x01063a03#32, 0x01863a83#32, 0x0500046f#32, 0x000a0713#32,
  0x000a8793#32, 0x0440046f#32, 0xfc6b10e3#32, 0x01953023#32, 0x18000593#32, 0x00000073#32,
  0x00063703#32, 0x00863e03#32, 0x01063303#32, 0x03f37333#32, 0x008e1793#32, 0x0087d793#32,
  0x03831313#32, 0x0067e7b3#32, 0x04000593#32, 0x00008067#32, 0xff060513#32, 0xfc9ff06f#32,
  0x01cb1e13#32, 0x018e6e33#32, 0x00000813#32, 0x00000e93#32, 0x00018513#32, 0x02a00f13#32,
  0x09200f93#32, 0x021e9313#32, 0x01c36333#32, 0x02881393#32, 0x00736333#32, 0x0061b023#32,
  0x00e1b823#32, 0x00f1bc23#32, 0x00000073#32, 0x00063703#32, 0x00863783#32, 0x01063803#32,
  0x03f87833#32, 0x00779793#32, 0x0077d793#32, 0x03981313#32, 0x0067e7b3#32, 0x00785813#32,
  0x08800f93#32, 0x001e8e93#32, 0xfbee9ae3#32, 0x028b0313#32, 0x00681333#32, 0x006cecb3#32,
  0x004b1313#32, 0x40e33823#32, 0x40f33c23#32, 0x40000513#32, 0x001b0b13#32, 0x01600313#32,
  0x00040067#32
]

def compactKeygenImage : Image := ⟨compactKeygenCode, []⟩

theorem compactKeygen_len : compactKeygenCode.length = 109 := rfl

theorem compactKeygen_byteSize : compactKeygenImage.byteSize = 436 := by decide +kernel

theorem compactKeygen_dataBase : Riscv.dataBase compactKeygenImage = 0x1000000 := by decide +kernel

theorem compactKeygen_valid :
    compactKeygenImage.Valid ⟨2825⟩
      { secretKey := 0, publicKey := 32, message := 48, signature := 80 } := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.CompactKeygen
