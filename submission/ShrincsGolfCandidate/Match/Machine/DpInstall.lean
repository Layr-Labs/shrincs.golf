-- Modified 2026-12-17 (Yukon, two unpack passes on PR 993): restore starts at 0x7884 after the two unpack passes, from the table words at 0xff2970 and the rank stream at 0xfff520; 9,454 fewer steps without the window decoder.
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
import ShrincsGolfCandidate.Match.Machine.DpJoin

/-! # Restore the signer suffix before installing the transform tables -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


variable {im : Image} {s t : MachineState} {pre : List Byte}

/-- The 40-byte fold descriptor table unpacked to `0xfff140`: `descOdd` (18 B) +
`descEven` (18 B) + 4 zero bytes. -/
def sgFoldDesc : List Byte :=
  [0x00, 0x00, 0x02, 0x00, 0x04, 0x00, 0x05, 0x00,
   0x77, 0x0f, 0x58, 0x02, 0x49, 0xe7, 0x59, 0x25,
   0x49, 0x47,
   0x00, 0x00, 0x02, 0x00, 0x03, 0x00, 0x05, 0x00,
   0x66, 0x0f, 0x47, 0x03, 0x38, 0xe6, 0x48, 0x14,
   0x38, 0x26,
   0x00, 0x00, 0x00, 0x00]

theorem sgFoldDesc_length : sgFoldDesc.length = 40 := by decide

end ShrincsGolfCandidate.S2769.Machine.DpBoot
