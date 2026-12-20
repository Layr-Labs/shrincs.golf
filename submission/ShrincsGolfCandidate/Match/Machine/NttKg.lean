-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43); RKursatV's keygen u18 cut from PR 1029 (b9562a43); RKursatV's keygen sch cut from PR 1029 (b9562a43); RKursatV's keygen ord cut from PR 1029 (b9562a43); RKursatV's keygen dfr cut from PR 1029 (b9562a43)): the keygen tree image is 1,533 words (fold set-up 21 words at 0x15a8, schedule tail 1,075 words), the NTT driver at 0x27f4; with M7's 23-word stage and 41-word glue the boot tree is 3,005 + 4 * tail bytes. RKursatV's header lines of the five cuts follow M7's.
-- Modified 2026-12-18 (Yukon, short keygen decoder in the fall-through stage): YBHM056's 19-word one-byte-distance decoder and packed stream (PR 1024, 4c9c375c; shared limit setup after mdvillagra fb3613be) replace the 26-word loop of the stage at 0x2a34, which keeps its four setup words and still falls through into the glue, now at 0x2a90; keygen 7,337 bytes, total 45,001 bytes.
-- Modified 2026-12-18 (Yukon, keygen inline): the unpacking stage now sits at 0x2a34 and falls through into the glue; the glue runs the table generator body inline and resets sp itself (no jal/ret); keygen 7,365 bytes, total 47,901 bytes.
-- Modified 2026-12-18 (Yukon, keygen setup): the unpacking stage derives a1 and sp from a2 = 2^24; four setup words, keygen 7,377 bytes, total 47,913 bytes.
-- Modified 2026-12-18 (Yukon, keygen dfr): the keygen ascent sets the default prefix counts before its parent test, so its jump over them is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Modified 2026-12-18 (Yukon, keygen ord): the keygen order subroutine moves after upCodeK, so arrangeCodeK's jump over it is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen u18): the keygen schedule's ascent (upCodeK) drops its two `lui x18,0x40`; x18 already holds the node table base there (-8 B).
-- Modified 2026-12-18 (Yukon, keygen sch): two branch-over-jump pairs of the keygen schedule glue become single branches (bgeu to upCodeK, beq to the root input) (-8 B).
-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
-- Key generation shares one pair of chain walks, layer 3 only.
-- Modified 2026-12-17 (Yukon): key generation replaced by RKursatV's PR 998 version (61aa268a); PR 998 already shares the sorter, so the sorter change above is superseded.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 (Yukon, packed data): the key generator starts from the packed data segment (373 bytes at 0xfffe80); the book is compared with the unpacked region by a kernel evaluation.
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.KgLoad

/-! # Key generation from a compact book and fold table -/
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Keygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.TreeT (cost_steps cost_add steps_run)
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.RodInit (dataSt load_ne load_word load_bytes seed_lo seed_hi len_bytes)
open Ntt.Pass (w)
open Fold91
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def bootTree (tail : List (BitVec 32)) (extra : List Byte) : Image :=
  KgLoad.program (treeImage tail extra) extra

variable (tail : List (BitVec 32)) (extra : List Byte)

theorem kg_code_words : (treeImage tail extra).code.length = 458+tail.length := by
  simp only [treeImage,image,List.length_append,List.length_cons,Ntt.code_length,
    leaf_length6,
    show startCode.length = 115 by rfl,show foldSetup.length = 21 by rfl,
    show foldHeader.length = 2 by rfl,show foldNext.length = 2 by rfl,
    show kgMid.length = 35 by rfl]
  omega

theorem kg_boot_size : (bootTree tail extra).byteSize = 3005 + 4*tail.length := by
  have h : (bootTree tail extra).code.length = 458+tail.length+136+23+41 := by
    simp only [bootTree,KgLoad.program,List.length_cons,List.length_append,List.length_drop,
      kg_code_words,NttBoot.driver_length,FoldGen.kgGenCode_length,LzKg.stage_length]
    omega
  have n : (bootTree tail extra).data.length = 373 := LzKg.data_length
  rw [Image.byteSize,h,n]
  omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
