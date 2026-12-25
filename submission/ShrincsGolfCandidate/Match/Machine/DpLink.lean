-- Modified 2026-12-25. The embedded start-up calls the relocated S1 slot at 0x7544 and the start-up extension at 0x6d78.
-- Modified 2026-12-25. The embedded start-up loads the address of the re-encoded first LZ stream.
-- Modified 2026-12-18 by Kasimir. Only the embedded words and conservative setup allowance
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the entry jump reaches the fold glue at 0x52a0 first; `FoldGen.sg_fold_run` (new): the glue and two runs of RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a), appended at 0x7930 (`genCode`, 100 words), write the two fold tables (3,504 bytes at 0xff3c90, `sg_fold_bytes`) from the descriptors at the start of the data, then the unpacking stage runs as before; the signer image is 6,760 words and the stored segment 2,400 bytes at 0xfff6a0; set-up +12,169 steps and +17,299 cycles for the tables.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the 71 loop words of PR 996's rank generator and a jump back (`genCode`, 72 words) are appended after the last runtime word at 0x7810 (`gen_at`); the signer image is 6,732 words; the stored segment is 3,024 bytes at 0xfff430.
-- Modified 2026-12-16. Move the transform driver into the space recovered by sharing the conversion loop.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16 (Yukon, packed data): the data segment is stored packed; the entry word jumps to an unpacking stage appended to the code, which rebuilds the old segment and continues at the first initializer.
-- Modified 2026-12-16 (Yukon, two unpack passes): the stage unpacks the 1050 table words and the rank stream separately and continues after the prefix step's slot.
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSg
import ShrincsGolfCandidate.Match.Machine.FoldGen
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.DpBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
def entry := 0x2a00406f#32
def rear := 0xcf1ff06f#32
def s2Slot : List (BitVec 32) := [
  0x01000537#32, 0x9f050513#32, 0x00fea5b7#32, 0x4c058593#32, 0x00400613#32, 0x3ec020ef#32, 0x00ff25b7#32, 0x56858593#32, 0x00600613#32, 0x3dc020ef#32,
  0x01000537#32, 0xa6450513#32, 0x00fea5b7#32, 0xcc058593#32, 0x0b250613#32, 0x3f9010ef#32, 0x588020ef#32, 0x01000437#32, 0xb2040413#32, 0x00ffd4b7#32,
  0xf8048493#32, 0x00043283#32, 0x00843303#32, 0xfe54b823#32, 0xfe64bc23#32, 0x01040413#32, 0x03040513#32, 0x03040593#32, 0x00000693#32, 0xff010fb7#32,
  0x00044703#32, 0x00144783#32, 0x00244803#32, 0x00344883#32, 0x00444903#32, 0x00544983#32, 0x00644a03#32, 0x00744b03#32, 0x00100293#32, 0x01429ab3#32,
  0xfffa8a93#32, 0x001b7293#32, 0x02028263#32, 0x00046283#32, 0x0054a023#32, 0x050012b7#32, 0x90428293#32, 0x0054a223#32, 0x0004a423#32, 0x0004a623#32,
  0x01048493#32, 0x00070d13#32, 0x01274463#32, 0x00090d13#32, 0x00000b93#32, 0x41790e33#32, 0x00078d93#32, 0x01c7c463#32, 0x000e0d93#32, 0x00000c13#32,
  0x418e0eb3#32, 0x411e8cb3#32, 0x000cd463#32, 0x00000c93#32, 0x00080393#32, 0x01d84463#32, 0x000e8393#32, 0x0793c063#32, 0x008c1293#32, 0x005bef33#32,
  0x010c9293#32, 0x005f6f33#32, 0x419e82b3#32, 0x01829293#32, 0x005f6f33#32, 0x0146d863#32, 0x0005b603#32, 0x00858593#32, 0x04000693#32, 0x015672b3#32,
  0x013282b3#32, 0x01465633#32, 0x414686b3#32, 0x00028a63#32, 0x01e4a023#32, 0x00448493#32, 0xfff28293#32, 0xfe029ae3#32, 0x01ff0f33#32, 0x001c8c93#32,
  0xfd93d2e3#32, 0x001c0c13#32, 0xf98dd0e3#32, 0x001b8b93#32, 0xf77d52e3#32, 0x002b7293#32, 0x00028663#32, 0x0004a023#32, 0x00448493#32, 0x00840413#32,
  0xeea414e3#32, 0x00058413#32, 0x00043283#32, 0x0054b023#32, 0x0004b423#32, 0x01048493#32, 0x2b048513#32, 0x00846283#32, 0x0054b023#32, 0x0004b423#32,
  0x00440413#32, 0x01048493#32, 0xfea496e3#32, 0x00c40413#32, 0x24048513#32, 0x00043283#32, 0x0054b023#32, 0x00840413#32, 0x00848493#32, 0xfea498e3#32,
  0x08848513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32, 0x07848513#32, 0x00043283#32, 0x0054b023#32, 0x00840413#32, 0x00848493#32, 0xfea498e3#32,
  0x25048513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32, 0x00fea137#32, 0xcc010113#32, 0xaa0fc06f#32, 0x01000537#32, 0x9c550513#32, 0x00ff35b7#32,
  0x97058593#32, 0x00ff4637#32, 0xc9060613#32, 0x00c0016f#32, 0x2390106f#32, 0x00000013#32]
theorem s2Slot_length : s2Slot.length = 146 := by rfl
def embedded := s2Slot ++ (Lz.lzLoopCode ++ LzSg.retCode)
theorem embedded_length : embedded.length = 173 := by
  rw [embedded,List.length_append,s2Slot_length]; rfl
abbrev setupSteps := NttBoot.bootSteps + synthSteps + LzSg.stageSteps + 12169
abbrev setupCycles := NttBoot.bootCycles + synthSteps + LzSg.stageSteps + 17299
end ShrincsGolfCandidate.S2769.Machine.DpBoot
