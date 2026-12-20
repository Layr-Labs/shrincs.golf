-- Modified 2026-12-18 (Yukon, R1: packer route table): the table prefix is compared with the buffer after the third pass (`Lz.sgEnd2`).
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): as in our level l: the table words are compared with the buffer after the second pass (`Lz.sgEnd`) and the rank part with the masks, the packet of PR 996's generator and the packed tail (`RankBoot.sgCompact`).
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSg
-- Added 2026-12-16 (Yukon, packed data): the signer's unpacked region is compared with the stored tables by kernel evaluation; base PiHiker PR 984.

-- Modified 2026-12-16 (Yukon, two unpack passes): the two unpacked regions are compared with the table words and with the rank stream.


namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv

set_option Elab.async false

theorem dst_match : Lz.bytesMatch SigWindow.dst Lz.sgEnd2 0 = true := by decide +kernel

theorem masks_ok : Lz.bytesMatch RankBoot.masks Lz.sgCompNat 0 = true := by decide +kernel

theorem packet_ok : Lz.bytesMatch RankBoot.CwGen.packet Lz.sgCompNat (0 + 16) = true := by
  decide +kernel

theorem packed_ok : Lz.bytesMatch RankBoot.Tail.packed Lz.sgCompNat (0 + (16 + 352)) = true := by
  decide +kernel

theorem comp_match : Lz.bytesMatch RankBoot.sgCompact Lz.sgCompNat 0 = true := by
  rw [RankBoot.sgCompact, Lz.bytesMatch_append, Lz.bytesMatch_append,
    RankBoot.masks_len, RankBoot.CwGen.packet_len,
    masks_ok, packet_ok, packed_ok]
  rfl

end ShrincsGolfCandidate.S2769.Machine.DpBoot
