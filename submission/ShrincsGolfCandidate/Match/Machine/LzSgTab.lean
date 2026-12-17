-- Modified 2026-12-17 (Yukon, two unpack passes on PR 993): brought over unchanged from the PR 989 line for the signer data stage.
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSg
-- Added 2026-12-16 (Yukon, packed data): the signer's unpacked region is compared with the stored tables by kernel evaluation; base PiHiker PR 984.

-- Modified 2026-12-16 (Yukon, two unpack passes): the two unpacked regions are compared with the table words and with the rank stream.

/-! # The two unpacked regions of the signer (`LzSgTab`)

The first pass of the signer's stage leaves `Lz.sgMid` in memory; its first 8,400 bytes are
compared in the kernel with the 1,050 table words the prefix step used to rebuild. The second
pass leaves `Lz.sgCompNat` (2,784 bytes), compared piece by piece with the rank stream: the
masks, the rank pairs and the packed tail.
-/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv

-- One kernel evaluation at a time (keeps the peak memory of this file at that of one piece).
set_option Elab.async false

/-- The first unpacked region is the 4,896-byte leading table prefix. -/
theorem dst_match : Lz.bytesMatch (SigWindow.dst.take 4896) Lz.sgMid 0 = true := by decide +kernel

/-- The 40-byte fold descriptor header sits untouched at `0xfff140` (`0xff2970 + 51152`). -/
theorem desc_match : Lz.bytesMatch sgFoldDesc (Lz.sgMid >>> (8 * 51152)) 0 = true := by
  decide +kernel

theorem masks_ok : Lz.bytesMatch RankBoot.masks Lz.sgCompNat 0 = true := by decide +kernel

theorem packet_ok : Lz.bytesMatch RankBoot.Pairs.packet Lz.sgCompNat (0 + 16) = true := by
  decide +kernel

theorem packed_ok : Lz.bytesMatch RankBoot.Tail.packed Lz.sgCompNat (0 + (16 + 1888)) = true := by
  decide +kernel

/-- The second unpacked region is the rank stream. -/
theorem comp_match : Lz.bytesMatch RankBoot.compact Lz.sgCompNat 0 = true := by
  rw [RankBoot.compact, Lz.bytesMatch_append, Lz.bytesMatch_append,
    RankBoot.masks_len, RankBoot.Pairs.size,
    masks_ok, packet_ok, packed_ok]
  rfl

end ShrincsGolfCandidate.S2769.Machine.DpBoot
