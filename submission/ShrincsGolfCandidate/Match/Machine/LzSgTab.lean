-- Modified 2026-12-18 (Yukon, R1: packer route table): the table prefix is compared with the buffer after the third pass (`Lz.sgEnd2`).
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): as in our level l: the table words are compared with the buffer after the second pass (`Lz.sgEnd`) and the rank part with the masks, the packet of PR 996's generator and the packed tail (`RankBoot.sgCompact`).
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSg
-- Added 2026-12-16 (Yukon, packed data): the signer's unpacked region is compared with the stored tables by kernel evaluation; base PiHiker PR 984.

-- Modified 2026-12-16 (Yukon, two unpack passes): the two unpacked regions are compared with the table words and with the rank stream.

/-! # The two unpacked regions of the signer (`LzSgTab`)

The first pass of the signer's stage writes the first 8,400 bytes of the buffer and the second
pass keeps them (`Lz.sgEnd`); they are compared in the kernel with the 1,050 table words the
prefix step used to rebuild. The second pass leaves `Lz.sgCompNat` (1,248 bytes), compared piece
by piece with the rank part: the masks, the packet of the rank generator and the packed tail.
-/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv

-- One kernel evaluation at a time (keeps the peak memory of this file at that of one piece).
set_option Elab.async false

/-- The first unpacked region is the table prefix. -/
theorem dst_match : Lz.bytesMatch SigWindow.dst Lz.sgEnd2 0 = true := by decide +kernel

theorem masks_ok : Lz.bytesMatch RankBoot.masks Lz.sgCompNat 0 = true := by decide +kernel

theorem packet_ok : Lz.bytesMatch RankBoot.CwGen.packet Lz.sgCompNat (0 + 16) = true := by
  decide +kernel

theorem packed_ok : Lz.bytesMatch RankBoot.Tail.packed Lz.sgCompNat (0 + (16 + 352)) = true := by
  decide +kernel

/-- The second unpacked region is the signer's rank part. -/
theorem comp_match : Lz.bytesMatch RankBoot.sgCompact Lz.sgCompNat 0 = true := by
  rw [RankBoot.sgCompact, Lz.bytesMatch_append, Lz.bytesMatch_append,
    RankBoot.masks_len, RankBoot.CwGen.packet_len,
    masks_ok, packet_ok, packed_ok]
  rfl

end ShrincsGolfCandidate.S2769.Machine.DpBoot
