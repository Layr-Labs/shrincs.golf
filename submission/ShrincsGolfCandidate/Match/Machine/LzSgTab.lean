import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSg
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
