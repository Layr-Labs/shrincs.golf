-- Modified 2026-12-17 (Yukon, link R4 = our P7 ported): packer emit64 helper moved into the dead hole at 0x2440; base Yukon link R3 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R3 = our P6 ported): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link R2 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link R1 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R1 = our P1 ported): never-executed sign nops filled with relocated code; base PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
-- PiHiker, 2026-12-16. Expand the signer prefix in place before the existing data loader.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Restore compressed rank tables before entering the unchanged readers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Both programs use the 136-word NTT generator by @prasincs, PR 978, commit 839555e232ea.
-- The signer computes its reflected WOTS tables before generating the transform tables.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.J9Sec

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.S2769

def submission : ShrincsGolf.Submission := Machine.Survive.submission69

theorem signature_bytes : submission.sizes.signature = 2754 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 58552 :=
  Draft.scheduled_bytes submission rfl

theorem certificate : ShrincsGolf.Certificate submission 550800 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
