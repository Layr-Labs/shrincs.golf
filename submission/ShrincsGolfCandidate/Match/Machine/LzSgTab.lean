-- Modified 2026-12-17 (Yukon, signer tail as a third unpack pass): only the table words are compared here (`dst_match`, on the new `Lz.sgEnd`); the masks and the packet are part of `LzSg.top`.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): the second unpacked region is the 1,248-byte rank part (masks, the packet of PR 996's generator, packed tail); the table words are read from the buffer after the second pass (`Lz.sgEnd`).
-- Modified 2026-12-17 (Yukon, two unpack passes on PR 993): brought over unchanged from the PR 989 line for the signer data stage.
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSg
-- Added 2026-12-16 (Yukon, packed data): the signer's unpacked region is compared with the stored tables by kernel evaluation; base PiHiker PR 984.

-- Modified 2026-12-16 (Yukon, two unpack passes): the two unpacked regions are compared with the table words and with the rank stream.

/-! # The unpacked table words of the signer (`LzSgTab`)

The first pass of the signer's stage writes the first 8,400 bytes of the buffer and the second
pass keeps them (`Lz.sgEnd`); they are compared in the kernel with the 1,050 table words the
prefix step used to rebuild. (The masks and the generator packet are checked in `RankCwInstall`
as part of `LzSg.top`.)
-/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv

-- One kernel evaluation at a time (keeps the peak memory of this file at that of one piece).
set_option Elab.async false

/-- The first unpacked region is the table prefix. -/
theorem dst_match : Lz.bytesMatch SigWindow.dst Lz.sgEnd 0 = true := by decide +kernel


end ShrincsGolfCandidate.S2769.Machine.DpBoot
