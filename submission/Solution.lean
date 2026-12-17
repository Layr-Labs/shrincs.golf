-- Modified 2026-12-17 (Yukon, link Q6 = our P3+P4 ported): verifier row-call block as counted loops; base Yukon link Q5 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link Q5 = our P2+P4 ported): signer row-call block as counted loops; base Yukon link Q4 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q4 = our P7 ported): packer emit64 helper moved into the dead hole at 0x2440; base Yukon link Q3 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q3 = our P6 ported): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link Q2 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link Q1 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q1 = our P1 ported): never-executed sign nops filled with relocated code; base Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier is 122 words shorter (17,784 bytes); total 63,225 bytes.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier is 210 words shorter (18,272 bytes); total 63,713 bytes.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier is 250 words shorter (19,112 bytes); total 64,553 bytes.
-- Modified 2026-12-16 (Yukon, group loop): the verifier is 580 words shorter (20,112 bytes); total 65,553 bytes.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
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
-- Modified 2026-12-16 (Yukon, packed data): the key generator's and the signer's data segments are stored packed and unpacked in place by a 32-word stage at startup; base PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.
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
    (submission.image .verify).byteSize = 62325 :=
  Draft.scheduled_bytes submission rfl

theorem certificate : ShrincsGolf.Certificate submission 550800 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
