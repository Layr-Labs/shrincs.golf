import ShrincsGolfCandidate.Bgs4.CarryMachine.BgsTree
import ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,892 B` `unpack_sig` ↔ `Scheme.decodeSig` (`SigUnpack.lean`)

`unpackSig_spec`: verify's `unpack_sig` (`159` insns at `VR_PC_unpack_sig`) copies `SMALL` (`1,184` bits = `37`
full `u32` words + zero limb `37`, `0` pad bits) into the `38` limbs, peels the `4` counters (`divmod_limbs` by
`htMaxCtr l`, stored at `CTRS[1 + l]`), peels the single carried-`sq` chunk (`8,940,100 = 46² · 65²`) into
`ADDR_CARRY_SQ[0..4)`, peels `3` chunks of `141⁴` and `41` chunks of `67⁴` (`176` non-carried hi digits into
`HIDIG`), rejects a nonzero final quotient, and walks the `181` wire nodes into `NARR` (`NarrSigAtVer`: full
`NarrAt` on non-carried slots, `(lo0, lo1_part, sq)` on carried `auth[l][0]` slots `144, 153, 162, 172`, `94b`
`R` at slot `12`). Exact cost on the accept path: `31,916` steps / `44,162` cycles (reject: `18,922 / 31,168`).
-/

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.SigUnpack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.CarryMachine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Security.WaveD

open ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 10000

/-! ### Code slices and symbolic blocks -/

def usLit : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x05000293#32, 0x00005337#32, 0x80030313#32,
  0x02500393#32, 0x0002ee03#32, 0x01c32023#32, 0x00428293#32, 0x00430313#32,
  0xfff38393#32, 0xfe0396e3#32, 0x00032023#32, 0x00000493#32, 0x00749293#32,
  0x00003337#32, 0xc0030313#32, 0x006282b3#32, 0x0402b503#32, 0xf79ff0ef#32,
  0x00349293#32, 0x00001337#32, 0x35830313#32, 0x006282b3#32, 0x00a2b023#32,
  0x00148493#32, 0x00400293#32, 0xfc54c6e3#32, 0x00887537#32, 0xa4450513#32,
  0xf4dff0ef#32, 0x000054b7#32, 0x9c048493#32, 0x02e00293#32, 0x02557333#32,
  0x00648023#32, 0x02555533#32, 0x02557333#32, 0x006480a3#32, 0x02555533#32,
  0x04100293#32, 0x02557333#32, 0x00648123#32, 0x02555533#32, 0x00a481a3#32,
  0x000054b7#32, 0x90048493#32, 0x00300913#32, 0x178f2537#32, 0x99150513#32,
  0xefdff0ef#32, 0x08d00293#32, 0x00400393#32, 0x02557333#32, 0x00648023#32,
  0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32,
  0xfc0918e3#32, 0x02900913#32, 0x01338537#32, 0xb5150513#32, 0xec5ff0ef#32,
  0x04300293#32, 0x00400393#32, 0x02557333#32, 0x00648023#32, 0x02555533#32,
  0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32, 0xfc0918e3#32,
  0x000052b7#32, 0x80028293#32, 0x02600313#32, 0x00000393#32, 0x0002ee03#32,
  0x01c3e3b3#32, 0x00428293#32, 0xfff30313#32, 0xfe0318e3#32, 0x10039e63#32,
  0x00000493#32, 0x4a000913#32, 0x000059b7#32, 0x90098993#32, 0x0b500a13#32,
  0x00090513#32, 0x04000593#32, 0xe19ff0ef#32, 0x00060713#32, 0x00c00293#32,
  0x0c548063#32, 0x09000293#32, 0x06548063#32, 0x09900293#32, 0x06548263#32,
  0x0a200293#32, 0x06548463#32, 0x0ac00293#32, 0x06548663#32, 0x08d4b293#32,
  0x00d4b313#32, 0x03928a93#32, 0x406a8ab3#32, 0x04090513#32, 0x000a8593#32,
  0xdd1ff0ef#32, 0x0009c283#32, 0x00198993#32, 0x01529333#32, 0x006667b3#32,
  0x04000393#32, 0x415383b3#32, 0x0072d833#32, 0x01590933#32, 0x04090913#32,
  0x0740006f#32, 0x00000293#32, 0x02d00a93#32, 0x0240006f#32, 0x00100293#32,
  0x02d00a93#32, 0x0180006f#32, 0x00200293#32, 0x02c00a93#32, 0x00c0006f#32,
  0x00300293#32, 0x02c00a93#32, 0x00005337#32, 0x9c030313#32, 0x00530333#32,
  0x00034803#32, 0x04090513#32, 0x000a8593#32, 0xd61ff0ef#32, 0x00060793#32,
  0x01590933#32, 0x04090913#32, 0x01c0006f#32, 0x04090513#32, 0x01e00593#32,
  0xd45ff0ef#32, 0x00060793#32, 0x00000813#32, 0x05e90913#32, 0x00048513#32,
  0xaa9ff0ef#32, 0x00148493#32, 0xf144c4e3#32, 0x00000513#32, 0x0080006f#32,
  0x00100513#32, 0x00013083#32, 0x01010113#32, 0x00008067#32]

def usB0 : List (BitVec 32) := (usLit.drop 0).take 6
shrincs_block usS0 := symRun {} usB0 0x1000#64 10
theorem usI0 : allPcIndep usB0 = true := rfl
theorem usP0 : regFilePreserved [.x2, .x5, .x6, .x7] usS0.res.st.regs = true := rfl
def usB8 : List (BitVec 32) := (usLit.drop 8).take 4
shrincs_block usS8 := symRun {} usB8 0x1000#64 8
theorem usI8 : allPcIndep usB8 = true := rfl
theorem usP8 : regFilePreserved [.x5, .x6, .x7] usS8.res.st.regs = true := rfl
theorem usM8 : usS8.res.st.mem = [] := rfl
def usB13 : List (BitVec 32) := (usLit.drop 13).take 1
shrincs_block usS13 := symRun {} usB13 0x1000#64 5
theorem usI13 : allPcIndep usB13 = true := rfl
theorem usP13 : regFilePreserved [.x9] usS13.res.st.regs = true := rfl
theorem usM13 : usS13.res.st.mem = [] := rfl
def usB14 : List (BitVec 32) := (usLit.drop 14).take 5
shrincs_block usS14 := symRun {} usB14 0x1000#64 9
theorem usI14 : allPcIndep usB14 = true := rfl
theorem usP14 : regFilePreserved [.x5, .x6, .x10] usS14.res.st.regs = true := rfl
theorem usM14 : usS14.res.st.mem = [] := rfl
def usB20 : List (BitVec 32) := (usLit.drop 20).take 8
shrincs_block usS20 := symRun {} usB20 0x1000#64 12
theorem usI20 : allPcIndep usB20 = true := rfl
theorem usP20 : regFilePreserved [.x5, .x6, .x9] usS20.res.st.regs = true := rfl
def usB28 : List (BitVec 32) := (usLit.drop 28).take 2
shrincs_block usS28 := symRun {} usB28 0x1000#64 6
theorem usI28 : allPcIndep usB28 = true := rfl
theorem usP28 : regFilePreserved [.x10] usS28.res.st.regs = true := rfl
theorem usM28 : usS28.res.st.mem = [] := rfl
def usB31 : List (BitVec 32) := (usLit.drop 31).take 4
shrincs_block usS31 := symRun {} usB31 0x1000#64 8
theorem usI31 : allPcIndep usB31 = true := rfl
theorem usP31 : regFilePreserved [.x5, .x6, .x9] usS31.res.st.regs = true := rfl
theorem usM31 : usS31.res.st.mem = [] := rfl
def usB36 : List (BitVec 32) := (usLit.drop 36).take 2
shrincs_block usS36 := symRun {} usB36 0x1000#64 6
theorem usI36 : allPcIndep usB36 = true := rfl
theorem usP36 : regFilePreserved [.x6, .x10] usS36.res.st.regs = true := rfl
theorem usM36 : usS36.res.st.mem = [] := rfl
def usB39 : List (BitVec 32) := (usLit.drop 39).take 3
shrincs_block usS39 := symRun {} usB39 0x1000#64 7
theorem usI39 : allPcIndep usB39 = true := rfl
theorem usP39 : regFilePreserved [.x5, .x6, .x10] usS39.res.st.regs = true := rfl
theorem usM39 : usS39.res.st.mem = [] := rfl
def usB43 : List (BitVec 32) := (usLit.drop 43).take 1
shrincs_block usS43 := symRun {} usB43 0x1000#64 5
theorem usI43 : allPcIndep usB43 = true := rfl
theorem usP43 : regFilePreserved [.x10] usS43.res.st.regs = true := rfl
theorem usM43 : usS43.res.st.mem = [] := rfl
def usB45 : List (BitVec 32) := (usLit.drop 45).take 3
shrincs_block usS45 := symRun {} usB45 0x1000#64 7
theorem usI45 : allPcIndep usB45 = true := rfl
theorem usP45 : regFilePreserved [.x9, .x18] usS45.res.st.regs = true := rfl
theorem usM45 : usS45.res.st.mem = [] := rfl
def usB48 : List (BitVec 32) := (usLit.drop 48).take 2
shrincs_block usS48 := symRun {} usB48 0x1000#64 6
theorem usI48 : allPcIndep usB48 = true := rfl
theorem usP48 : regFilePreserved [.x10] usS48.res.st.regs = true := rfl
theorem usM48 : usS48.res.st.mem = [] := rfl
def usB51 : List (BitVec 32) := (usLit.drop 51).take 2
shrincs_block usS51 := symRun {} usB51 0x1000#64 6
theorem usI51 : allPcIndep usB51 = true := rfl
theorem usP51 : regFilePreserved [.x5, .x7] usS51.res.st.regs = true := rfl
theorem usM51 : usS51.res.st.mem = [] := rfl
def usB53 : List (BitVec 32) := (usLit.drop 53).take 1
shrincs_block usS53 := symRun {} usB53 0x1000#64 5
theorem usI53 : allPcIndep usB53 = true := rfl
theorem usP53 : regFilePreserved [.x6] usS53.res.st.regs = true := rfl
theorem usM53 : usS53.res.st.mem = [] := rfl
def usB55 : List (BitVec 32) := (usLit.drop 55).take 4
shrincs_block usS55 := symRun {} usB55 0x1000#64 8
theorem usI55 : allPcIndep usB55 = true := rfl
theorem usP55 : regFilePreserved [.x7, .x9, .x10] usS55.res.st.regs = true := rfl
theorem usM55 : usS55.res.st.mem = [] := rfl
def usB59 : List (BitVec 32) := (usLit.drop 59).take 2
shrincs_block usS59 := symRun {} usB59 0x1000#64 6
theorem usI59 : allPcIndep usB59 = true := rfl
theorem usP59 : regFilePreserved [.x18] usS59.res.st.regs = true := rfl
theorem usM59 : usS59.res.st.mem = [] := rfl
def usB61 : List (BitVec 32) := (usLit.drop 61).take 1
shrincs_block usS61 := symRun {} usB61 0x1000#64 5
theorem usI61 : allPcIndep usB61 = true := rfl
theorem usP61 : regFilePreserved [.x18] usS61.res.st.regs = true := rfl
theorem usM61 : usS61.res.st.mem = [] := rfl
def usB62 : List (BitVec 32) := (usLit.drop 62).take 2
shrincs_block usS62 := symRun {} usB62 0x1000#64 6
theorem usI62 : allPcIndep usB62 = true := rfl
theorem usP62 : regFilePreserved [.x10] usS62.res.st.regs = true := rfl
theorem usM62 : usS62.res.st.mem = [] := rfl
def usB65 : List (BitVec 32) := (usLit.drop 65).take 2
shrincs_block usS65 := symRun {} usB65 0x1000#64 6
theorem usI65 : allPcIndep usB65 = true := rfl
theorem usP65 : regFilePreserved [.x5, .x7] usS65.res.st.regs = true := rfl
theorem usM65 : usS65.res.st.mem = [] := rfl
def usB67 : List (BitVec 32) := (usLit.drop 67).take 1
shrincs_block usS67 := symRun {} usB67 0x1000#64 5
theorem usI67 : allPcIndep usB67 = true := rfl
theorem usP67 : regFilePreserved [.x6] usS67.res.st.regs = true := rfl
theorem usM67 : usS67.res.st.mem = [] := rfl
def usB69 : List (BitVec 32) := (usLit.drop 69).take 4
shrincs_block usS69 := symRun {} usB69 0x1000#64 8
theorem usI69 : allPcIndep usB69 = true := rfl
theorem usP69 : regFilePreserved [.x7, .x9, .x10] usS69.res.st.regs = true := rfl
theorem usM69 : usS69.res.st.mem = [] := rfl
def usB73 : List (BitVec 32) := (usLit.drop 73).take 2
shrincs_block usS73 := symRun {} usB73 0x1000#64 6
theorem usI73 : allPcIndep usB73 = true := rfl
theorem usP73 : regFilePreserved [.x18] usS73.res.st.regs = true := rfl
theorem usM73 : usS73.res.st.mem = [] := rfl
def usB75 : List (BitVec 32) := (usLit.drop 75).take 4
shrincs_block usS75 := symRun {} usB75 0x1000#64 8
theorem usI75 : allPcIndep usB75 = true := rfl
theorem usP75 : regFilePreserved [.x5, .x6, .x7] usS75.res.st.regs = true := rfl
theorem usM75 : usS75.res.st.mem = [] := rfl
def usB80 : List (BitVec 32) := (usLit.drop 80).take 4
shrincs_block usS80 := symRun {} usB80 0x1000#64 8
theorem usI80 : allPcIndep usB80 = true := rfl
theorem usP80 : regFilePreserved [.x5, .x6, .x7] usS80.res.st.regs = true := rfl
theorem usM80 : usS80.res.st.mem = [] := rfl
def usB84 : List (BitVec 32) := (usLit.drop 84).take 1
shrincs_block usS84 := symRun {} usB84 0x1000#64 5
theorem usI84 : allPcIndep usB84 = true := rfl
theorem usP84 : regFilePreserved [] usS84.res.st.regs = true := rfl
theorem usM84 : usS84.res.st.mem = [] := rfl
def usB85 : List (BitVec 32) := (usLit.drop 85).take 5
shrincs_block usS85 := symRun {} usB85 0x1000#64 9
theorem usI85 : allPcIndep usB85 = true := rfl
theorem usP85 : regFilePreserved [.x9, .x18, .x19, .x20] usS85.res.st.regs = true := rfl
theorem usM85 : usS85.res.st.mem = [] := rfl
def usB90 : List (BitVec 32) := (usLit.drop 90).take 2
shrincs_block usS90 := symRun {} usB90 0x1000#64 6
theorem usI90 : allPcIndep usB90 = true := rfl
theorem usP90 : regFilePreserved [.x10, .x11] usS90.res.st.regs = true := rfl
theorem usM90 : usS90.res.st.mem = [] := rfl
def usB93 : List (BitVec 32) := (usLit.drop 93).take 1
shrincs_block usS93 := symRun {} usB93 0x1000#64 5
theorem usI93 : allPcIndep usB93 = true := rfl
theorem usP93 : regFilePreserved [.x14] usS93.res.st.regs = true := rfl
theorem usM93 : usS93.res.st.mem = [] := rfl
def usB94 : List (BitVec 32) := (usLit.drop 94).take 2
shrincs_block usS94 := symRun {} usB94 0x1000#64 6
theorem usI94 : allPcIndep usB94 = true := rfl
theorem usP94 : regFilePreserved [.x5] usS94.res.st.regs = true := rfl
theorem usM94 : usS94.res.st.mem = [] := rfl
def usB96 : List (BitVec 32) := (usLit.drop 96).take 2
shrincs_block usS96 := symRun {} usB96 0x1000#64 6
theorem usI96 : allPcIndep usB96 = true := rfl
theorem usP96 : regFilePreserved [.x5] usS96.res.st.regs = true := rfl
theorem usM96 : usS96.res.st.mem = [] := rfl
def usB98 : List (BitVec 32) := (usLit.drop 98).take 2
shrincs_block usS98 := symRun {} usB98 0x1000#64 6
theorem usI98 : allPcIndep usB98 = true := rfl
theorem usP98 : regFilePreserved [.x5] usS98.res.st.regs = true := rfl
theorem usM98 : usS98.res.st.mem = [] := rfl
def usB100 : List (BitVec 32) := (usLit.drop 100).take 2
shrincs_block usS100 := symRun {} usB100 0x1000#64 6
theorem usI100 : allPcIndep usB100 = true := rfl
theorem usP100 : regFilePreserved [.x5] usS100.res.st.regs = true := rfl
theorem usM100 : usS100.res.st.mem = [] := rfl
def usB102 : List (BitVec 32) := (usLit.drop 102).take 2
shrincs_block usS102 := symRun {} usB102 0x1000#64 6
theorem usI102 : allPcIndep usB102 = true := rfl
theorem usP102 : regFilePreserved [.x5] usS102.res.st.regs = true := rfl
theorem usM102 : usS102.res.st.mem = [] := rfl
def usB104 : List (BitVec 32) := (usLit.drop 104).take 6
shrincs_block usS104 := symRun {} usB104 0x1000#64 10
theorem usI104 : allPcIndep usB104 = true := rfl
theorem usP104 : regFilePreserved [.x5, .x6, .x10, .x11, .x21] usS104.res.st.regs = true := rfl
theorem usM104 : usS104.res.st.mem = [] := rfl
def usB112 : List (BitVec 32) := (usLit.drop 112).take 9
shrincs_block usS112 := symRun {} usB112 0x1000#64 13
theorem usI112 : allPcIndep usB112 = true := rfl
theorem usP112 : regFilePreserved [.x6, .x7, .x15, .x16, .x18, .x19] usS112.res.st.regs = true := rfl
theorem usM112 : usS112.res.st.mem = [] := rfl
def usB121 : List (BitVec 32) := (usLit.drop 121).take 3
shrincs_block usS121 := symRun {} usB121 0x1000#64 7
theorem usI121 : allPcIndep usB121 = true := rfl
theorem usP121 : regFilePreserved [.x5, .x21] usS121.res.st.regs = true := rfl
theorem usM121 : usS121.res.st.mem = [] := rfl
def usB124 : List (BitVec 32) := (usLit.drop 124).take 3
shrincs_block usS124 := symRun {} usB124 0x1000#64 7
theorem usI124 : allPcIndep usB124 = true := rfl
theorem usP124 : regFilePreserved [.x5, .x21] usS124.res.st.regs = true := rfl
theorem usM124 : usS124.res.st.mem = [] := rfl
def usB127 : List (BitVec 32) := (usLit.drop 127).take 3
shrincs_block usS127 := symRun {} usB127 0x1000#64 7
theorem usI127 : allPcIndep usB127 = true := rfl
theorem usP127 : regFilePreserved [.x5, .x21] usS127.res.st.regs = true := rfl
theorem usM127 : usS127.res.st.mem = [] := rfl
def usB130 : List (BitVec 32) := (usLit.drop 130).take 2
shrincs_block usS130 := symRun {} usB130 0x1000#64 6
theorem usI130 : allPcIndep usB130 = true := rfl
theorem usP130 : regFilePreserved [.x5, .x21] usS130.res.st.regs = true := rfl
theorem usM130 : usS130.res.st.mem = [] := rfl
def usB132 : List (BitVec 32) := (usLit.drop 132).take 3
shrincs_block usS132 := symRun {} usB132 0x1000#64 7
theorem usI132 : allPcIndep usB132 = true := rfl
theorem usP132 : regFilePreserved [.x6] usS132.res.st.regs = true := rfl
theorem usM132 : usS132.res.st.mem = [] := rfl
def usB136 : List (BitVec 32) := (usLit.drop 136).take 2
shrincs_block usS136 := symRun {} usB136 0x1000#64 6
theorem usI136 : allPcIndep usB136 = true := rfl
theorem usP136 : regFilePreserved [.x10, .x11] usS136.res.st.regs = true := rfl
theorem usM136 : usS136.res.st.mem = [] := rfl
def usB139 : List (BitVec 32) := (usLit.drop 139).take 4
shrincs_block usS139 := symRun {} usB139 0x1000#64 8
theorem usI139 : allPcIndep usB139 = true := rfl
theorem usP139 : regFilePreserved [.x15, .x18] usS139.res.st.regs = true := rfl
theorem usM139 : usS139.res.st.mem = [] := rfl
def usB143 : List (BitVec 32) := (usLit.drop 143).take 2
shrincs_block usS143 := symRun {} usB143 0x1000#64 6
theorem usI143 : allPcIndep usB143 = true := rfl
theorem usP143 : regFilePreserved [.x10, .x11] usS143.res.st.regs = true := rfl
theorem usM143 : usS143.res.st.mem = [] := rfl
def usB146 : List (BitVec 32) := (usLit.drop 146).take 3
shrincs_block usS146 := symRun {} usB146 0x1000#64 7
theorem usI146 : allPcIndep usB146 = true := rfl
theorem usP146 : regFilePreserved [.x15, .x16, .x18] usS146.res.st.regs = true := rfl
theorem usM146 : usS146.res.st.mem = [] := rfl
def usB149 : List (BitVec 32) := (usLit.drop 149).take 1
shrincs_block usS149 := symRun {} usB149 0x1000#64 5
theorem usI149 : allPcIndep usB149 = true := rfl
theorem usP149 : regFilePreserved [.x10] usS149.res.st.regs = true := rfl
theorem usM149 : usS149.res.st.mem = [] := rfl
def usB151 : List (BitVec 32) := (usLit.drop 151).take 2
shrincs_block usS151 := symRun {} usB151 0x1000#64 6
theorem usI151 : allPcIndep usB151 = true := rfl
theorem usP151 : regFilePreserved [.x9] usS151.res.st.regs = true := rfl
theorem usM151 : usS151.res.st.mem = [] := rfl
def usB153 : List (BitVec 32) := (usLit.drop 153).take 2
shrincs_block usS153 := symRun {} usB153 0x1000#64 6
theorem usI153 : allPcIndep usB153 = true := rfl
theorem usP153 : regFilePreserved [.x10] usS153.res.st.regs = true := rfl
theorem usM153 : usS153.res.st.mem = [] := rfl
def usB155 : List (BitVec 32) := (usLit.drop 155).take 1
shrincs_block usS155 := symRun {} usB155 0x1000#64 5
theorem usI155 : allPcIndep usB155 = true := rfl
theorem usP155 : regFilePreserved [.x10] usS155.res.st.regs = true := rfl
theorem usM155 : usS155.res.st.mem = [] := rfl
def usB156 : List (BitVec 32) := (usLit.drop 156).take 2
shrincs_block usS156 := symRun {} usB156 0x1000#64 6
theorem usI156 : allPcIndep usB156 = true := rfl
theorem usP156 : regFilePreserved [.x1, .x2] usS156.res.st.regs = true := rfl
theorem usM156 : usS156.res.st.mem = [] := rfl

set_option maxRecDepth 100000 in
theorem usCode_eq : unpackSigCode = usLit := rfl

abbrev US : Word := Machine.AutoLayout.VR_PC_unpack_sig
abbrev pcU (k : Nat) : Word := US + BitVec.ofNat 64 (4 * k)

theorem codeAt_us : CodeAt verifyImage US usLit := usCode_eq ▸ CarryMachine.CodeAt.codeAt_unpackSig_verify

/-! ### Stack and frame invariant -/

def spU (s0 : MachineState) : Word := s0.getReg .x2 + 0xfffffffffffffff0#64

theorem spU_toNat {s0 : MachineState} (h : SpOK (s0.getReg .x2)) :
    (spU s0).toNat = (s0.getReg .x2).toNat - 16 := by
  obtain ⟨_, hlo, _⟩ := h
  unfold spU
  have hc : (0xfffffffffffffff0#64 : Word).toNat = 18446744073709551600 := rfl
  rw [BitVec.toNat_add, hc]; have := (s0.getReg .x2).isLt; omega

/-- Registers `unpack_sig` may change inside its body (`ra`, `sp` are restored on return). -/
def usClob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

/-- Scratch written by `unpack_sig`: `CTRS[1..4]`, `NARR` (`181 × 32` B), `LIMBS` + `HIDIG` + `CARRY_SQ`. -/
def usRegions : List (Nat × Nat) := [(0x1358, 0x1378), (0x3000, 0x46a0), (0x4800, 0x49c8)]

/-- All memory `unpack_sig` may write: `usRegions` and its stack slot. -/
def usMem (sp : Word) : List (Nat × Nat) := usRegions ++ [(sp.toNat - 16, sp.toNat)]

/-- Frame invariant of the `unpack_sig` body relative to the entry state `s0`. -/
structure UsFrame (s0 u : MachineState) : Prop where
  sp : u.getReg .x2 = spU s0
  ra : u.getMem (spU s0) = s0.getReg .x1
  regs : RegsPreserved usClob s0 u
  mem : MemEqOutside (usMem (s0.getReg .x2)) s0 u

theorem outside_usRegions {a : Word} (h : 0x49c8 ≤ a.toNat ∨ a.toNat < 0x1358) :
    ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr; simp only [usRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega

theorem outside_usMem {sp : Word} (hsp : SpOK sp) {a : Word} (h : 0x49c8 ≤ a.toNat ∧ a.toNat + 16 < sp.toNat ∨
    a.toNat < 0x1358) : ∀ rng ∈ usMem sp, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr; simp only [usMem, usRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  have := hsp.2.1
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem UsFrame.step {s0 u v : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : UsFrame s0 u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ usClob) (hx2 : Reg.x2 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → v.getMem a = u.getMem a) :
    UsFrame s0 v where
  sp := (hr .x2 hx2).trans h.sp
  ra := by
    have h16 := spU_toNat hsp
    have := hsp.2.1
    rw [hm _ (outside_usRegions (Or.inl (by omega))), h.ra]
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a ha => (hm a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans (h.mem a ha)

theorem UsFrame.sigBits {s0 u : MachineState} {sig : Bytes S_BYTES} (hsp : SpOK (s0.getReg .x2))
    (h : UsFrame s0 u) (hs : SigBitsAt s0 sig) : SigBitsAt u sig :=
  SigBitsAt.of_getMem hs (fun a h1 h2 => h.mem a (outside_usMem hsp (Or.inr (by omega))))

theorem UsFrame.htParams {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : UsFrame s0 u)
    (ht : HtParamsTableAt s0) : HtParamsTableAt u :=
  htParams_of_getMem ht (fun a h1 h2 => h.mem a (by
    intro rng hr; simp only [usMem, usRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have := hsp.2.1
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega))

/-! ### Call helpers -/

theorem pcU_toNat {k : Nat} (hk : k < 1000) : (pcU k).toNat = 0x2140 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (US : Word).toNat = 0x2140 from rfl]; omega

theorem pcU_even {k : Nat} (hk : k < 1000) : pcU k &&& ~~~1#64 = pcU k :=
  and_not1_of_even (by rw [pcU_toNat hk]; omega)

theorem us_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : usLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = Machine.AutoLayout.VR_PC_get_bits) (hidx : idx < 159)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 23136) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ v, Steps verifyImage u 16 16 v ∧ v.pc = pcU (idx + 1) ∧ v.getReg .x12 = BitVec.ofNat 64 (sigWin sig pos n) ∧
      RegsPreserved (.x1 :: getBitsClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hx12, hr1, hm1⟩ := getBits_spec CarryMachine.CodeAt.codeAt_getBits_verify v0 hpc0 pos n (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1])
  rw [getBits_sigWin (hfr0.sigBits hsp hsig) hn (by unfold S_BYTES; omega)] at hx12
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hx12,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := getBitsClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem us_call_divmod (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = Machine.AutoLayout.VR_PC_divmod_limbs) (hidx : idx < 159)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ v, Steps verifyImage u 349 577 v ∧ v.pc = pcU (idx + 1) ∧ LimbsAt v (FracCodec.divModLimbs32 D ls).1 ∧
      v.getReg .x10 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D ls).2 ∧
      RegsPreserved (.x1 :: divModLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, ha1, hr1, hm1⟩ := divModLimbs_spec CarryMachine.CodeAt.codeAt_divModLimbs_verify v0 hpc0 D hD0 hD ls hlen
    hok (fun i hi => by rw [getWord32_congr hm0]; exact hl i hi) (by rw [hr0 .x10 (by decide), ha0])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hl1, ha1,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step hsp (c := divModLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x4800, 0x49c8) (by simp [usRegions]); dsimp only at this; omega))

/-- Raw `write_sig_node` call writing arbitrary `(v14, v15, v16)` to `NARR[i]`. -/
theorem us_call_wsn_raw (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = Machine.AutoLayout.VR_PC_write_sig_node) (hidx : idx < 159)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (v14 v15 v16 : Word)
    (h14 : u.getReg .x14 = v14) (h15 : u.getReg .x15 = v15) (h16 : u.getReg .x16 = v16) :
    ∃ v, Steps verifyImage u 8 8 v ∧ v.pc = pcU (idx + 1) ∧
      v.getMem (narrW i 0) = v14 ∧ v.getMem (narrW i 8) = v15 ∧ v.getMem (narrW i 16) = v16 ∧
      RegsPreserved (.x1 :: writeSigNodeClob) u v ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, m0, m8, m16, hother, hr1⟩ := writeSigNode_spec CarryMachine.CodeAt.codeAt_writeSigNode_verify v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0])
  have hfar : ∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) →
      v.getMem a = u.getMem a := fun a ha => by
    have h0 : a ≠ narrW i 0 := fun h => by rw [h, narrW_toNat hi (by norm_num)] at ha; omega
    have h8 : a ≠ narrW i 8 := fun h => by rw [h, narrW_toNat hi (by norm_num)] at ha; omega
    have h16' : a ≠ narrW i 16 := fun h => by rw [h, narrW_toNat hi (by norm_num)] at ha; omega
    exact (hother a h0 h8 h16').trans (hm0 a)
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)],
    by rw [m0, hr0 .x14 (by decide), h14], by rw [m8, hr0 .x15 (by decide), h15],
    by rw [m16, hr0 .x16 (by decide), h16], RegsPreserved.sigCat hr0 hr1, hfar, ?_⟩
  exact hfr0.step hsp (c := writeSigNodeClob) (by decide) (by decide) hr1 (fun a ha => by
    have h0 : a ≠ narrW i 0 := fun h => by
      have := ha (0x3000, 0x46a0) (by simp [usRegions]); dsimp only at this
      rw [h, narrW_toNat hi (by norm_num)] at this; unfold N_NARR at hi; omega
    have h8 : a ≠ narrW i 8 := fun h => by
      have := ha (0x3000, 0x46a0) (by simp [usRegions]); dsimp only at this
      rw [h, narrW_toNat hi (by norm_num)] at this; unfold N_NARR at hi; omega
    have h16' : a ≠ narrW i 16 := fun h => by
      have := ha (0x3000, 0x46a0) (by simp [usRegions]); dsimp only at this
      rw [h, narrW_toNat hi (by norm_num)] at this; unfold N_NARR at hi; omega
    exact hother a h0 h8 h16')

/-! ### Phase 1: prologue and loading `SMALL` into `LIMBS[0..37]` (`230` steps) -/

def LcpInv (s0 : MachineState) (sig : Bytes S_BYTES) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (37 - k) ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = (sig.toNat / 2 ^ (32 * i)) % 2 ^ 32) ∧ UsFrame s0 u

theorem limbsAt_of_range {u v : MachineState} {ls : List Nat} (h : LimbsAt u ls)
    (hm : ∀ a : Word, 0x4800 ≤ a.toNat → a.toNat < 0x4900 → v.getMem a = u.getMem a) :
    LimbsAt v ls := by
  intro i hi
  rw [← h i hi]
  unfold MachineState.getWord32
  unfold N_LIMBS at hi
  have ha := limbA_toNat (i := i) (by omega)
  have hal := alignToDword_add_byteOffset (limbA i)
  have hbe := byteOffset_eq (limbA i)
  rw [hm (alignToDword (limbA i)) (by omega) (by omega)]

theorem limbA_align {i j : Nat} (hi : i < 38) (hj : j < 38) (h : i ≠ j) :
    (limbA i : Word) ≠ limbA j := by
  intro he; have := congrArg BitVec.toNat he
  rw [limbA_toNat (by omega), limbA_toNat (by omega)] at this; omega

theorem us_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcU 6) (hinv : LcpInv s0 sig k u) :
    ∃ v, Steps verifyImage u 6 6 v ∧ v.pc = (if k + 1 = 37 then pcU 12 else pcU 6) ∧ LcpInv s0 sig (k + 1) v := by
  obtain ⟨h5, h6, h7, hw, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (80 + 4 * k)).toNat = 80 + 4 * k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 6 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact accessValid_of_nat _ 4 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega))
  have hu1x6 : u1.getReg .x6 = limbA k := by rw [hr1 .x6 (by decide), h6]; rfl
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_us 7 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) rfl rfl u1 hpc1
    (by rw [hu1x6]; exact limbA_valid (by omega))
  have hst3 := symRun_reloc usS8 usI8 (CodeAt.sub codeAt_us 8 4 (by decide)) u2 hpc2 trivial
  set v := usS8.res.st.toState u2 (usS8.res.pc.eval u2 + (pcU 8 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved usP8 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM8 u2 _
  have hk1bv : BitVec.ofNat 64 (37 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (37 - (k + 1)) := by
    rw [show 37 - k = (37 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hword : (u1.getReg .x28).truncate 32 = u.getWord32 (BitVec.ofNat 64 (80 + 4 * k)) := by
    rw [hx28, trunc32_zext32, h5]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS8.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 37 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (37 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS8.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by simp),
      hr1 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 80 + 4 * k + 4 = 80 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS8.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by simp),
      hr1 .x6 (by decide), h6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS8.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
  · intro i hi
    rw [getWord32_congr hm3, getWord32_congr hm2, hu1x6]
    by_cases hik : i = k
    · subst hik
      rw [getWord32_setWord32_eq, hword]
      exact sig_word32 (hfr.sigBits hsp hsig) (by omega)
    · rw [getWord32_setWord32_ne _ _ _ _ (by rw [limbA_toNat (by omega)]; omega) (by rw [limbA_toNat (by omega)]; omega) (limbA_align (by omega) (by omega) hik), getWord32_congr hm1]
      exact hw i (by omega)
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hu1x6]
      exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49c8) (by rw [limbA_toNat (by omega)]; omega)
        (by rw [limbA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a (by
          have := ha (0x4800, 0x49c8) (by simp [usRegions]); simpa using this))
    exact hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

theorem us_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig) :
    ∀ m k, k + m = 37 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 6 → LcpInv s0 sig k u →
      ∃ v, Steps verifyImage u (6 * m) (6 * m) v ∧ v.pc = pcU 12 ∧ LcpInv s0 sig 37 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_lcp_iter s0 hsp sig hsig k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 37 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_p1 (s : MachineState) (hpc : s.pc = pcU 0) (sig : Bytes S_BYTES) (hsig : SigBitsAt s sig)
    (hsp : SpOK (s.getReg .x2)) :
    ∃ v, Steps verifyImage s 230 230 v ∧ v.pc = pcU 14 ∧ v.getReg .x9 = 0#64 ∧
      LimbsAt v (limbsOfNat 38 (sig.toNat % 2 ^ 1184)) ∧ UsFrame s v := by
  have h16 := spU_toNat hsp
  have ⟨hal, hlo, hhi⟩ := hsp
  have hobl : usS0.res.obligs s := by
    simp only [Result.obligs, usS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    unfold spU at h16
    exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc usS0 usI0 (CodeAt.sub codeAt_us 0 6 (by decide)) s hpc hobl
  set u0 := usS0.res.st.toState s (usS0.res.pc.eval s + (pcU 0 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcU 6 := by simp only [hu0, SymState.toState_pc, usS0.res, E.eval]; decide
  have hu0r : RegsPreserved [.x2, .x5, .x6, .x7] s u0 := SymState.regsPreserved usP0 s _
  have hu0m : ∀ a, u0.getMem a = if a = spU s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, usS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  have hfr0 : UsFrame s u0 := by
    refine ⟨by simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl,
      by rw [hu0m, if_pos rfl], hu0r.mono (by decide), fun a ha => ?_⟩
    rw [hu0m, if_neg]; intro he; rw [he] at ha
    have := ha ((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat) (by simp [usMem])
    rw [h16] at this; omega
  have hinv0 : LcpInv s sig 0 u0 := by
    refine ⟨?_, ?_, ?_, fun i hi => by omega, hfr0⟩
    · simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, h5, h6, h7, hw, hfr1⟩ := us_lcp_loop s hsp sig hsig 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hu1x6 : u1.getReg .x6 = limbA 37 := by rw [h6]; rfl
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_us 12 0x00032023#32 (rs1 := .x6) (rs2 := .x0) rfl rfl u1 hpc1
    (by rw [hu1x6]; exact limbA_valid (by omega))
  have hst3 := symRun_reloc usS13 usI13 (CodeAt.sub codeAt_us 13 1 (by decide)) u2 hpc2 trivial
  set v := usS13.res.st.toState u2 (usS13.res.pc.eval u2 + (pcU 13 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x9] u2 v := SymState.regsPreserved usP13 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM13 u2 _
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst3) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS13.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval] <;> try rfl, ?_, ?_⟩
  · intro i hi
    unfold N_LIMBS at hi
    rw [getWord32_congr hm3, getWord32_congr hm2, hu1x6, limbsOfNat_getD _ _ _ hi]
    by_cases hik : i = 37
    · subst hik
      rw [getWord32_setWord32_eq, smallLimb_37]; simp [MachineState.getReg, RegFile.get]
    · rw [getWord32_setWord32_ne _ _ _ _ (by have := limbA_toNat (i := 37) (by omega); omega) (by rw [limbA_toNat (by omega)]; omega) (limbA_align (by omega) (by omega) hik), hw i (by omega),
        smallLimb_lo _ (by omega)]
  · have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hu1x6]
      exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49c8) (by rw [limbA_toNat (by omega)]; omega)
        (by rw [limbA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a (by
          have := ha (0x4800, 0x49c8) (by simp [usRegions]); simpa using this))
    exact hfr2.step hsp (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

/-! ### Phase 2: peeling the four counters (`4 × 362 = 1,448` steps) -/

def CtrsAt (u : MachineState) (V : Nat) : Prop :=
  ∀ l < 4, u.getMem (ctrW l) = BitVec.ofNat 64 ((V / ctrProd l) % htMaxCtr l)

def CtrInv (s0 : MachineState) (V l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / ctrProd l) ∧
  (∀ k < l, u.getMem (ctrW k) = BitVec.ofNat 64 ((V / ctrProd k) % htMaxCtr k)) ∧ UsFrame s0 u

theorem hp_radix_addr (l : Nat) :
    (BitVec.ofNat 64 l <<< 7) + 11328#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 := by
  rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add,
    show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add,
    show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  rw [show l * 2 ^ 7 + 11328 = 0x2c00 + 128 * l + 64 by omega]

theorem ctr_addr (l : Nat) : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
  rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
  rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]

theorem us_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V l : Nat)
    (hl : l < 4) (u : MachineState) (hpc : u.pc = pcU 14) (hinv : CtrInv s0 V l u) :
    ∃ v, Steps verifyImage u 362 590 v ∧ v.pc = (if l + 1 < 4 then pcU 14 else pcU 28) ∧
      CtrInv s0 V (l + 1) v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hct, hfr⟩ := hinv
  have hp6 := HtParamsTableAt.radix (hfr.htParams hsp ht) hl
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hA7 : (BitVec.ofNat 64 l <<< 7) + 11328#64 = BitVec.ofNat 64 (11328 + 128 * l) := by
    rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add]
    rw [show l * 2 ^ 7 + 11328 = 11328 + 128 * l by omega]
  have hobl0 : usS14.res.obligs u := by
    simp only [Result.obligs, usS14.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
    rw [hA7]
    exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hst0 := symRun_reloc usS14 usI14 (CodeAt.sub codeAt_us 14 5 (by decide)) u hpc hobl0
  set u0 := usS14.res.st.toState u (usS14.res.pc.eval u + (pcU 14 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10] u u0 := SymState.regsPreserved usP14 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM14 u _
  have hu0pc : u0.pc = pcU 19 := by simp only [hu0, SymState.toState_pc, usS14.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) := by
    simp only [hu0, SymState.toState_getReg, usS14.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr l, hp6]
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hD0 := htMaxCtr_pos l
  have hDle : htMaxCtr l ≤ 2 ^ 32 := le_trans (htMaxCtr_le l) (by norm_num)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 19 0xf79ff0ef#32 0x1fff78#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (htMaxCtr l) hD0 hDle ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hobl2 : usS20.res.obligs u1 := by
    simp only [Result.obligs, usS20.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1x9, h3, BitVec.add_zero]
    rw [ctr_addr l]
    exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega)
  have hst2 := symRun_reloc usS20 usI20 (CodeAt.sub codeAt_us 20 8 (by decide)) u1 hpc1 hobl2
  set v := usS20.res.st.toState u1 (usS20.res.pc.eval u1 + (pcU 20 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x6, .x9] u1 v := SymState.regsPreserved usP20 u1 _
  have hm2 : ∀ a, v.getMem a = if a = ctrW l then u1.getReg .x10 else u1.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, usS20.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1x9, h3,
      BitVec.add_zero, ctr_addr]
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS20.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : l + 1 < 4
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS20.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen], (FracCodec.divModLimbs32_ok hD0 hDle hok).1, ?_, ?_⟩
    · exact limbsAt_of_range hla1 (fun a ha1' _ => by
        rw [hm2, if_neg]; intro he; rw [he, ctrW_toNat hl] at ha1'; omega)
    · rw [hq, hval, Nat.div_div_eq_div_mul]; rfl
  · intro k hk
    rw [hm2]
    by_cases hkl : k = l
    · subst hkl; rw [if_pos rfl, ha1, hrm, hval]
    · rw [if_neg (fun h => hkl (by have := congrArg BitVec.toNat h; rw [ctrW_toNat (by omega), ctrW_toNat hl] at this; omega))]
      rw [hm1 _ (Or.inl (by rw [ctrW_toNat (by omega)]; omega)), hm0]
      exact hct k (by omega)
  · exact hfr1.step hsp (c := [.x5, .x6, .x9]) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, if_neg]; intro he; rw [he] at ha
      have := ha (0x1358, 0x1378) (by simp [usRegions]); dsimp only at this; rw [ctrW_toNat hl] at this; omega)

theorem us_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V : Nat) :
    ∀ m l, l + m = 4 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 14 → CtrInv s0 V l u →
      ∃ v, Steps verifyImage u (362 * m) (590 * m) v ∧ v.pc = pcU 28 ∧ CtrInv s0 V 4 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro l hlm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_ctr_iter s0 hsp ht V l (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hl : l + 1 = 4 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hl] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (l + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-! ### Phase 2b: peeling the 4 carried `sq` digits (`365` steps / `611` cycles) -/

def sqA (l : Nat) : Word := BitVec.ofNat 64 (0x49c0 + l)

theorem sqA_toNat {l : Nat} (hl : l < 4) : (sqA l).toNat = 0x49c0 + l :=
  bv_ofNat_toNat_of_lt (by omega)

theorem sqA_ne {i j : Nat} (hi : i < 4) (hj : j < 4) (h : i ≠ j) : sqA i ≠ sqA j := by
  intro he; have := congrArg BitVec.toNat he; rw [sqA_toNat hi, sqA_toNat hj] at this; omega

def SqAt (u : MachineState) (V : Nat) : Prop :=
  ∀ l < 4, (u.getByte (sqA l)).toNat = sqdig V l

theorem trunc8_ofNat_toNat {n : Nat} (hn : n < 256) : ((BitVec.ofNat 64 n).truncate 8).toNat = n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hn]

theorem us_sq (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 28) (hinv : CtrInv s0 V 4 u) :
    ∃ v, Steps verifyImage u 365 611 v ∧ v.pc = pcU 45 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / (CTRP * SQP)) ∧
      SqAt v V ∧ CtrsAt v V ∧ UsFrame s0 v := by
  obtain ⟨_, ⟨ls, hlen, hok, hla, hval⟩, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS28 usI28 (CodeAt.sub codeAt_us 28 2 (by decide)) u hpc trivial
  set u0 := usS28.res.st.toState u (usS28.res.pc.eval u + (pcU 28 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP28 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM28 u _
  have hu0pc : u0.pc = pcU 30 := by simp only [hu0, SymState.toState_pc, usS28.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 8940100 := by
    simp only [hu0, SymState.toState_getReg, usS28.res, RegFile.get, E.eval] <;> decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 30 0xf4dff0ef#32 0x1fff4c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 8940100 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec (by norm_num : 0 < 8940100) ls
  set rem := (V / CTRP) % SQP with hrem_def
  have hrem_eq : (FracCodec.divModLimbs32 8940100 ls).2 = rem := by rw [hrm, hval, hrem_def, SQP_val, show ctrProd 4 = CTRP by decide]
  have hrem_lt : rem < 8940100 := by rw [hrem_def, SQP_val]; exact Nat.mod_lt _ (by norm_num)
  have hu1a0 : u1.getReg .x10 = BitVec.ofNat 64 rem := by rw [ha1, hrem_eq]
  have hsqc := sqdig_of_chunk V
  dsimp only at hsqc
  -- w31..34: s1 = 0x49c0, t0 = 46, t1 = rem % 46
  have hst2 := symRun_reloc usS31 usI31 (CodeAt.sub codeAt_us 31 4 (by decide)) u1 hpc1 trivial
  set u2 := usS31.res.st.toState u1 (usS31.res.pc.eval u1 + (pcU 31 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x6, .x9] u1 u2 := SymState.regsPreserved usP31 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM31 u1 _
  have hu2pc : u2.pc = pcU 35 := by simp only [hu2, SymState.toState_pc, usS31.res, E.eval]; decide
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 0x49c0 := by
    simp only [hu2, SymState.toState_getReg, usS31.res, RegFile.get, E.eval] <;> decide
  have hu2x5 : u2.getReg .x5 = BitVec.ofNat 64 46 := by
    simp only [hu2, SymState.toState_getReg, usS31.res, RegFile.get, E.eval] <;> decide
  have hu2x6 : u2.getReg .x6 = BitVec.ofNat 64 (rem % 46) := by
    simp only [hu2, SymState.toState_getReg, usS31.res, RegFile.get, E.eval, BinOp.eval, hu1a0]
    exact rv64_remu_ofNat' rem 46 (by omega) (by norm_num) (by norm_num)
  have hu2x10 : u2.getReg .x10 = BitVec.ofNat 64 rem := (hr2 .x10 (by decide)).trans hu1a0
  have hfr2 := hfr1.step hsp (c := [.x5, .x6, .x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  -- w35: sb t1, 0(s1)
  have hse0 : u2.getReg .x9 + signExtend12 0#12 = sqA 0 := by rw [hu2x9]; decide
  obtain ⟨u3, hs3, hpc3, hm3, hr3⟩ := step_sb codeAt_us 35 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u2 hu2pc (by rw [hse0]; exact accessValid_of_nat _ 1 (by rw [sqA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr3 := hfr2.step hsp (c := []) (by decide) (by decide) hr3 (fun a ha => by
    rw [hm3, hse0]; exact setByte_frame _ _ _ (lo := 0x4800) (hi := 0x49c8) (by rw [sqA_toNat (by norm_num)]; omega)
      (by rw [sqA_toNat (by norm_num)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49c8) (by simp [usRegions]); simpa using this))
  -- w36..37: a0 = rem / 46; t1 = (rem / 46) % 46
  have hst4 := symRun_reloc usS36 usI36 (CodeAt.sub codeAt_us 36 2 (by decide)) u3 hpc3 trivial
  set u4 := usS36.res.st.toState u3 (usS36.res.pc.eval u3 + (pcU 36 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x6, .x10] u3 u4 := SymState.regsPreserved usP36 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM36 u3 _
  have hu4pc : u4.pc = pcU 38 := by simp only [hu4, SymState.toState_pc, usS36.res, E.eval]; decide
  have hu3x5 : u3.getReg .x5 = BitVec.ofNat 64 46 := (hr3 .x5 (by simp)).trans hu2x5
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 0x49c0 := (hr3 .x9 (by simp)).trans hu2x9
  have hu3x10 : u3.getReg .x10 = BitVec.ofNat 64 rem := (hr3 .x10 (by simp)).trans hu2x10
  have hdiv1 : rv64_divu (BitVec.ofNat 64 rem) (BitVec.ofNat 64 46) = BitVec.ofNat 64 (rem / 46) :=
    rv64_divu_ofNat' rem 46 (by omega) (by norm_num) (by norm_num)
  have hu4x10 : u4.getReg .x10 = BitVec.ofNat 64 (rem / 46) := by
    simp only [hu4, SymState.toState_getReg, usS36.res, RegFile.get, E.eval, BinOp.eval, hu3x10, hu3x5, hdiv1]
  have hu4x6 : u4.getReg .x6 = BitVec.ofNat 64 ((rem / 46) % 46) := by
    simp only [hu4, SymState.toState_getReg, usS36.res, RegFile.get, E.eval, BinOp.eval, hu3x10, hu3x5, hdiv1]
    exact rv64_remu_ofNat' (rem / 46) 46 (by omega) (by norm_num) (by norm_num)
  have hu4x5 : u4.getReg .x5 = BitVec.ofNat 64 46 := (hr4 .x5 (by decide)).trans hu3x5
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 0x49c0 := (hr4 .x9 (by decide)).trans hu3x9
  have hfr4 := hfr3.step hsp (c := [.x6, .x10]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  -- w38: sb t1, 1(s1)
  have hse1 : u4.getReg .x9 + signExtend12 1#12 = sqA 1 := by rw [hu4x9]; decide
  obtain ⟨u5, hs5, hpc5, hm5, hr5⟩ := step_sb codeAt_us 38 0x006480a3#32 (rs1 := .x9) (rs2 := .x6) (off := 1#12)
    rfl rfl u4 hu4pc (by rw [hse1]; exact accessValid_of_nat _ 1 (by rw [sqA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr5 := hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a ha => by
    rw [hm5, hse1]; exact setByte_frame _ _ _ (lo := 0x4800) (hi := 0x49c8) (by rw [sqA_toNat (by norm_num)]; omega)
      (by rw [sqA_toNat (by norm_num)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49c8) (by simp [usRegions]); simpa using this))
  -- w39..41: a0 = rem / 2116; t0 = 65; t1 = (rem / 2116) % 65
  have hst6 := symRun_reloc usS39 usI39 (CodeAt.sub codeAt_us 39 3 (by decide)) u5 hpc5 trivial
  set u6 := usS39.res.st.toState u5 (usS39.res.pc.eval u5 + (pcU 39 - 0x1000#64)) with hu6
  have hr6 : RegsPreserved [.x5, .x6, .x10] u5 u6 := SymState.regsPreserved usP39 u5 _
  have hm6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil usM39 u5 _
  have hu6pc : u6.pc = pcU 42 := by simp only [hu6, SymState.toState_pc, usS39.res, E.eval]; decide
  have hu5x5 : u5.getReg .x5 = BitVec.ofNat 64 46 := (hr5 .x5 (by simp)).trans hu4x5
  have hu5x9 : u5.getReg .x9 = BitVec.ofNat 64 0x49c0 := (hr5 .x9 (by simp)).trans hu4x9
  have hu5x10 : u5.getReg .x10 = BitVec.ofNat 64 (rem / 46) := (hr5 .x10 (by simp)).trans hu4x10
  have hdiv2 : rv64_divu (BitVec.ofNat 64 (rem / 46)) (BitVec.ofNat 64 46) = BitVec.ofNat 64 (rem / 2116) := by
    rw [rv64_divu_ofNat' (rem / 46) 46 (by omega) (by norm_num) (by norm_num), Nat.div_div_eq_div_mul]
  have hu6x10 : u6.getReg .x10 = BitVec.ofNat 64 (rem / 2116) := by
    simp only [hu6, SymState.toState_getReg, usS39.res, RegFile.get, E.eval, BinOp.eval, hu5x10, hu5x5, hdiv2]
  have hu6x5 : u6.getReg .x5 = BitVec.ofNat 64 65 := by
    simp only [hu6, SymState.toState_getReg, usS39.res, RegFile.get, E.eval] <;> decide
  have hu6x6 : u6.getReg .x6 = BitVec.ofNat 64 ((rem / 2116) % 65) := by
    simp only [hu6, SymState.toState_getReg, usS39.res, RegFile.get, E.eval, BinOp.eval, hu5x10, hu5x5, hdiv2]
    exact rv64_remu_ofNat' (rem / 2116) 65 (by omega) (by norm_num) (by norm_num)
  have hu6x9 : u6.getReg .x9 = BitVec.ofNat 64 0x49c0 := (hr6 .x9 (by decide)).trans hu5x9
  have hfr6 := hfr5.step hsp (c := [.x5, .x6, .x10]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  -- w42: sb t1, 2(s1)
  have hse2 : u6.getReg .x9 + signExtend12 2#12 = sqA 2 := by rw [hu6x9]; decide
  obtain ⟨u7, hs7, hpc7, hm7, hr7⟩ := step_sb codeAt_us 42 0x00648123#32 (rs1 := .x9) (rs2 := .x6) (off := 2#12)
    rfl rfl u6 hu6pc (by rw [hse2]; exact accessValid_of_nat _ 1 (by rw [sqA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr7 := hfr6.step hsp (c := []) (by decide) (by decide) hr7 (fun a ha => by
    rw [hm7, hse2]; exact setByte_frame _ _ _ (lo := 0x4800) (hi := 0x49c8) (by rw [sqA_toNat (by norm_num)]; omega)
      (by rw [sqA_toNat (by norm_num)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49c8) (by simp [usRegions]); simpa using this))
  -- w43: a0 = rem / 137540
  have hst8 := symRun_reloc usS43 usI43 (CodeAt.sub codeAt_us 43 1 (by decide)) u7 hpc7 trivial
  set u8 := usS43.res.st.toState u7 (usS43.res.pc.eval u7 + (pcU 43 - 0x1000#64)) with hu8
  have hr8 : RegsPreserved [.x10] u7 u8 := SymState.regsPreserved usP43 u7 _
  have hm8 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil usM43 u7 _
  have hu8pc : u8.pc = pcU 44 := by simp only [hu8, SymState.toState_pc, usS43.res, E.eval]; decide
  have hu7x5 : u7.getReg .x5 = BitVec.ofNat 64 65 := (hr7 .x5 (by simp)).trans hu6x5
  have hu7x9 : u7.getReg .x9 = BitVec.ofNat 64 0x49c0 := (hr7 .x9 (by simp)).trans hu6x9
  have hu7x10 : u7.getReg .x10 = BitVec.ofNat 64 (rem / 2116) := (hr7 .x10 (by simp)).trans hu6x10
  have hu8x10 : u8.getReg .x10 = BitVec.ofNat 64 (rem / 137540) := by
    simp only [hu8, SymState.toState_getReg, usS43.res, RegFile.get, E.eval, BinOp.eval, hu7x10, hu7x5]
    rw [rv64_divu_ofNat' (rem / 2116) 65 (by omega) (by norm_num) (by norm_num), Nat.div_div_eq_div_mul]
  have hu8x9 : u8.getReg .x9 = BitVec.ofNat 64 0x49c0 := (hr8 .x9 (by decide)).trans hu7x9
  have hfr8 := hfr7.step hsp (c := [.x10]) (by decide) (by decide) hr8 (fun a _ => hm8 a)
  -- w44: sb a0, 3(s1)
  have hse3 : u8.getReg .x9 + signExtend12 3#12 = sqA 3 := by rw [hu8x9]; decide
  obtain ⟨v, hs9, hpc9, hm9, hr9⟩ := step_sb codeAt_us 44 0x00a481a3#32 (rs1 := .x9) (rs2 := .x10) (off := 3#12)
    rfl rfl u8 hu8pc (by rw [hse3]; exact accessValid_of_nat _ 1 (by rw [sqA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr9 := hfr8.step hsp (c := []) (by decide) (by decide) hr9 (fun a ha => by
    rw [hm9, hse3]; exact setByte_frame _ _ _ (lo := 0x4800) (hi := 0x49c8) (by rw [sqA_toNat (by norm_num)]; omega)
      (by rw [sqA_toNat (by norm_num)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49c8) (by simp [usRegions]); simpa using this))
  have hfar_sb : ∀ a : Word, (a.toNat < 0x49c0 ∨ 0x49c8 ≤ a.toNat) → v.getMem a = u1.getMem a := fun a ha => by
    have hsb := fun (st : MachineState) (j : Nat) (hj : j < 4) (b : BitVec 8) =>
      setByte_frame st (sqA j) b (lo := 0x49c0) (hi := 0x49c8) (by rw [sqA_toNat hj]; omega)
        (by rw [sqA_toNat hj]; omega) (by norm_num) (by norm_num) a ha
    rw [hm9, hse3, hsb _ 3 (by norm_num), hm8, hm7, hse2, hsb _ 2 (by norm_num), hm6,
        hm5, hse1, hsb _ 1 (by norm_num), hm4, hm3, hse0, hsb _ 0 (by norm_num), hm2]
  refine ⟨v, Steps.of_eq (((((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hst6).trans hs7).trans hst8).trans hs9) rfl rfl,
    hpc9, ?_, ?_, ?_, hfr9⟩
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok (D := 8940100) (by norm_num) (by norm_num) hok).1,
      limbsAt_of_range hla1 (fun a _ ha2 => hfar_sb a (Or.inl (by omega))), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul, SQP_val]; rfl
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [getByte_congr hm9, hse3, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm8, getByte_congr hm7, hse2, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm6, getByte_congr hm5, hse1, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm4, getByte_congr hm3, hse0, getByte_setByte_eq, hu2x6,
          trunc8_ofNat_toNat (by omega), hsqc.1]
    · rw [getByte_congr hm9, hse3, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm8, getByte_congr hm7, hse2, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm6, getByte_congr hm5, hse1, getByte_setByte_eq, hu4x6,
          trunc8_ofNat_toNat (by omega), hsqc.2.1]
    · rw [getByte_congr hm9, hse3, getByte_setByte_ne _ _ _ _ (sqA_ne (by norm_num) (by norm_num) (by norm_num)),
          getByte_congr hm8, getByte_congr hm7, hse2, getByte_setByte_eq, hu6x6,
          trunc8_ofNat_toNat (by omega), hsqc.2.2.1]
    · rw [getByte_congr hm9, hse3, getByte_setByte_eq, hu8x10,
          trunc8_ofNat_toNat (by omega), hsqc.2.2.2]
  · intro l hl
    rw [hfar_sb _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]
    exact hct l hl

/-! ### Phase 3: peeling the `176` non-carried hi digits (`3 × 141⁴` + `41 × 67⁴`, `16,680` steps) -/

def hidigA (j : Nat) : Word := BitVec.ofNat 64 (0x4900 + j)

theorem hidigA_toNat {j : Nat} (hj : j < 180) : (hidigA j).toNat = 0x4900 + j :=
  bv_ofNat_toNat_of_lt (by omega)

theorem hidigA_ne {i j : Nat} (hi : i < 180) (hj : j < 180) (h : i ≠ j) : hidigA i ≠ hidigA j := by
  intro he; have := congrArg BitVec.toNat he; rw [hidigA_toNat hi, hidigA_toNat hj] at this; omega

def HidigAt (u : MachineState) (V n : Nat) : Prop :=
  ∀ j < n, (u.getByte (hidigA j)).toNat = hdig V j

def SplitInv (s0 : MachineState) (V B base N k c m : Nat) (ls : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 B ∧ u.getReg .x7 = BitVec.ofNat 64 (4 - m) ∧
  u.getReg .x10 = BitVec.ofNat 64 (c / B ^ m) ∧
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + base + 4 * k + m) ∧
  u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧ LimbsAt u ls ∧
  HidigAt u V (base + 4 * k + m) ∧ SqAt u V ∧ CtrsAt u V ∧ UsFrame s0 u

def ChunkInv (s0 : MachineState) (V B base N D0 k : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + base + 4 * k) ∧
  u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / (D0 * B ^ (4 * k))) ∧
  HidigAt u V (base + 4 * k) ∧ SqAt u V ∧ CtrsAt u V ∧ UsFrame s0 u

theorem chunkD_val0 : (395254161 : Nat) = 141 ^ 4 := by norm_num
theorem chunkD_val1 : (20151121 : Nat) = 67 ^ 4 := by norm_num

theorem us_split_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c m : Nat) (ls : List Nat)
    (hk : k < 3) (hm : m < 4) (hc : c = (V / (CTRP * SQP * 141 ^ (4 * k))) % 141 ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 53) (hinv : SplitInv s0 V 141 0 3 k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 59 else pcU 53) ∧
      SplitInv s0 V 141 0 3 k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hsq, hct, hfr⟩ := hinv
  have hclt : c < 141 ^ 4 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hclt' : c / 141 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS53 usI53 (CodeAt.sub codeAt_us 53 1 (by decide)) u hpc trivial
  set u0 := usS53.res.st.toState u (usS53.res.pc.eval u + (pcU 53 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP53 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM53 u _
  have hu0pc : u0.pc = pcU 54 := by simp only [hu0, SymState.toState_pc, usS53.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 141 ^ m) % 141) := by
    simp only [hu0, SymState.toState_getReg, usS53.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ 141 hclt' (by norm_num) (by norm_num)
  have hse : u0.getReg .x9 + signExtend12 0#12 = hidigA (4 * k + m) := by
    rw [hr0 .x9 (by decide), h9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 54 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by rw [hse]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hst2 := symRun_reloc usS55 usI55 (CodeAt.sub codeAt_us 55 4 (by decide)) u1 hpc1 trivial
  set v := usS55.res.st.toState u1 (usS55.res.pc.eval u1 + (pcU 55 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP55 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM55 u1 _
  have hm1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hfar : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → v.getMem a = u.getMem a := fun a ha => by
    rw [hm2, hm1, hse, setByte_frame _ _ _ (lo := 0x4900) (hi := 0x49b8) (by rw [hidigA_toNat (by omega)]; omega)
      (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a ha, hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_,
    (hr2 .x5 (by decide)).trans ((hr1 .x5 (by simp)).trans ((hr0 .x5 (by decide)).trans h5)), ?_, ?_, ?_,
    (hr2 .x18 (by decide)).trans ((hr1 .x18 (by simp)).trans ((hr0 .x18 (by decide)).trans h18)),
    limbsAt_of_range hla (fun a _ ha2 => hfar a (Or.inl (by omega))), ?_,
    fun l hl => by unfold MachineState.getByte; rw [hfar _ (Or.inr (by rw [alignToDword_toNat, sqA_toNat hl]; omega))]; exact hsq l hl,
    fun l hl => by rw [hfar _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl, ?_⟩
  · simp only [hv, SymState.toState_pc, usS55.res, E.eval, CmpOp.eval, BinOp.eval, hr1 .x7 (by simp),
      hr0 .x7 (by decide), h7, hm1bv]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 4 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (4 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS55.res, RegFile.get, E.eval, BinOp.eval, hr1 .x7 (by simp),
      hr0 .x7 (by decide), h7, hm1bv]
  · simp only [hv, SymState.toState_getReg, usS55.res, RegFile.get, E.eval, BinOp.eval, hr1 .x10 (by simp),
      hr0 .x10 (by decide), h10, hr1 .x5 (by simp), hr0 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ 141 hclt' (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS55.res, RegFile.get, E.eval, BinOp.eval, hr1 .x9 (by simp),
      hr0 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse]
    by_cases hjm : j = 4 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, trunc8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)),
        hc, chunkDigit 141 _ m hm, hdig_g0 V (by omega), Nat.div_div_eq_div_mul,
        Nat.mul_assoc (CTRP * SQP) (141 ^ (4 * k)) (141 ^ m), ← pow_add]
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse]
      exact setByte_frame _ _ _ (lo := 0x4800) (hi := 0x49c8) (by rw [hidigA_toNat (by omega)]; omega)
        (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a (by
          have := ha (0x4800, 0x49c8) (by simp [usRegions]); simpa using this))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c : Nat) (ls : List Nat)
    (hk : k < 3) (hc : c = (V / (CTRP * SQP * 141 ^ (4 * k))) % 141 ^ 4) :
    ∀ n m, m + n = 4 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 53 → SplitInv s0 V 141 0 3 k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 59 ∧ SplitInv s0 V 141 0 3 k c 4 ls v := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter0 s0 hsp V k c m ls hk (by omega) hc u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hm : m + 1 = 4 := by omega
      rw [if_pos hm] at hpc1; rw [hm] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k : Nat) (hk : k < 3)
    (u : MachineState) (hpc : u.pc = pcU 48) (hinv : ChunkInv s0 V 141 0 3 (CTRP * SQP) k u) :
    ∃ v, Steps verifyImage u 379 631 v ∧ v.pc = (if k + 1 = 3 then pcU 61 else pcU 48) ∧
      ChunkInv s0 V 141 0 3 (CTRP * SQP) (k + 1) v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hsq, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS48 usI48 (CodeAt.sub codeAt_us 48 2 (by decide)) u hpc trivial
  set u0 := usS48.res.st.toState u (usS48.res.pc.eval u + (pcU 48 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP48 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM48 u _
  have hu0pc : u0.pc = pcU 50 := by simp only [hu0, SymState.toState_pc, usS48.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 395254161 := by
    simp only [hu0, SymState.toState_getReg, usS48.res, RegFile.get, E.eval] <;> decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 50 0xefdff0ef#32 0x1ffefc#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 395254161 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS51 usI51 (CodeAt.sub codeAt_us 51 2 (by decide)) u1 hpc1 trivial
  set u2 := usS51.res.st.toState u1 (usS51.res.pc.eval u1 + (pcU 51 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP51 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM51 u1 _
  have hu2pc : u2.pc = pcU 53 := by simp only [hu2, SymState.toState_pc, usS51.res, E.eval]; decide
  have hD0 : 0 < 395254161 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / (CTRP * SQP * 141 ^ (4 * k))) % 141 ^ 4 with hc
  have hsplit : SplitInv s0 V 141 0 3 k c 0 (FracCodec.divModLimbs32 395254161 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS51.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS51.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, chunkD_val0, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact limbsAt_of_range hla1 (fun a _ _ => hm2 a)
    · intro j hj
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, sqA_toNat hl]; omega))]
      have := hsq l hl; unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, _, _, _, h39, h318, hla3, hhd3, hsq3, hct3, hfr3⟩ :=
    us_split_loop0 s0 hsp V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS59 usI59 (CodeAt.sub codeAt_us 59 2 (by decide)) u3 hpc3 trivial
  set v := usS59.res.st.toState u3 (usS59.res.pc.eval u3 + (pcU 59 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP59 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM59 u3 _
  have hk1bv : BitVec.ofNat 64 (3 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (3 - (k + 1)) := by
    rw [show 3 - k = (3 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS59.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = 3
    · rw [if_pos h0, show 3 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (3 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + 0 + 4 * k + 4 = 0x4900 + 0 + 4 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS59.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1, limbsAt_of_range hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, chunkD_val0, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * SQP) (141 ^ (4 * k)) (141 ^ 4),
      ← pow_add, show 4 * k + 4 = 4 * (k + 1) by ring]
  · intro j hj; rw [getByte_congr hm4]; exact hhd3 j (by omega)
  · intro l hl; rw [getByte_congr hm4]; exact hsq3 l hl
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) :
    ∀ m k, k + m = 3 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 48 → ChunkInv s0 V 141 0 3 (CTRP * SQP) k u →
      ∃ v, Steps verifyImage u (379 * m) (631 * m) v ∧ v.pc = pcU 61 ∧ ChunkInv s0 V 141 0 3 (CTRP * SQP) 3 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_chunk_iter0 s0 hsp V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 3 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_split_iter1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c m : Nat) (ls : List Nat)
    (hk : k < 41) (hm : m < 4) (hc : c = (V / (CTRP * SQP * 141 ^ 12 * 67 ^ (4 * k))) % 67 ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 67) (hinv : SplitInv s0 V 67 12 41 k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 73 else pcU 67) ∧
      SplitInv s0 V 67 12 41 k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hsq, hct, hfr⟩ := hinv
  have hclt : c < 67 ^ 4 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hclt' : c / 67 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS67 usI67 (CodeAt.sub codeAt_us 67 1 (by decide)) u hpc trivial
  set u0 := usS67.res.st.toState u (usS67.res.pc.eval u + (pcU 67 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP67 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM67 u _
  have hu0pc : u0.pc = pcU 68 := by simp only [hu0, SymState.toState_pc, usS67.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 67 ^ m) % 67) := by
    simp only [hu0, SymState.toState_getReg, usS67.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ 67 hclt' (by norm_num) (by norm_num)
  have hse : u0.getReg .x9 + signExtend12 0#12 = hidigA (12 + 4 * k + m) := by
    rw [hr0 .x9 (by decide), h9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 68 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by rw [hse]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hst2 := symRun_reloc usS69 usI69 (CodeAt.sub codeAt_us 69 4 (by decide)) u1 hpc1 trivial
  set v := usS69.res.st.toState u1 (usS69.res.pc.eval u1 + (pcU 69 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP69 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM69 u1 _
  have hm1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hfar : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → v.getMem a = u.getMem a := fun a ha => by
    rw [hm2, hm1, hse, setByte_frame _ _ _ (lo := 0x4900) (hi := 0x49b8) (by rw [hidigA_toNat (by omega)]; omega)
      (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a ha, hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_,
    (hr2 .x5 (by decide)).trans ((hr1 .x5 (by simp)).trans ((hr0 .x5 (by decide)).trans h5)), ?_, ?_, ?_,
    (hr2 .x18 (by decide)).trans ((hr1 .x18 (by simp)).trans ((hr0 .x18 (by decide)).trans h18)),
    limbsAt_of_range hla (fun a _ ha2 => hfar a (Or.inl (by omega))), ?_,
    fun l hl => by unfold MachineState.getByte; rw [hfar _ (Or.inr (by rw [alignToDword_toNat, sqA_toNat hl]; omega))]; exact hsq l hl,
    fun l hl => by rw [hfar _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl, ?_⟩
  · simp only [hv, SymState.toState_pc, usS69.res, E.eval, CmpOp.eval, BinOp.eval, hr1 .x7 (by simp),
      hr0 .x7 (by decide), h7, hm1bv]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 4 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (4 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS69.res, RegFile.get, E.eval, BinOp.eval, hr1 .x7 (by simp),
      hr0 .x7 (by decide), h7, hm1bv]
  · simp only [hv, SymState.toState_getReg, usS69.res, RegFile.get, E.eval, BinOp.eval, hr1 .x10 (by simp),
      hr0 .x10 (by decide), h10, hr1 .x5 (by simp), hr0 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ 67 hclt' (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS69.res, RegFile.get, E.eval, BinOp.eval, hr1 .x9 (by simp),
      hr0 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse]
    by_cases hjm : j = 12 + 4 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, trunc8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)),
        hc, chunkDigit 67 _ m hm, hdig_g1 V (by omega), Nat.div_div_eq_div_mul,
        Nat.mul_assoc (CTRP * SQP * 141 ^ 12) (67 ^ (4 * k)) (67 ^ m), ← pow_add,
        show 12 + 4 * k + m - 12 = 4 * k + m by omega]
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse]
      exact setByte_frame _ _ _ (lo := 0x4800) (hi := 0x49c8) (by rw [hidigA_toNat (by omega)]; omega)
        (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a (by
          have := ha (0x4800, 0x49c8) (by simp [usRegions]); simpa using this))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c : Nat) (ls : List Nat)
    (hk : k < 41) (hc : c = (V / (CTRP * SQP * 141 ^ 12 * 67 ^ (4 * k))) % 67 ^ 4) :
    ∀ n m, m + n = 4 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 67 → SplitInv s0 V 67 12 41 k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 73 ∧ SplitInv s0 V 67 12 41 k c 4 ls v := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter1 s0 hsp V k c m ls hk (by omega) hc u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hm : m + 1 = 4 := by omega
      rw [if_pos hm] at hpc1; rw [hm] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k : Nat) (hk : k < 41)
    (u : MachineState) (hpc : u.pc = pcU 62) (hinv : ChunkInv s0 V 67 12 41 (CTRP * SQP * 141 ^ 12) k u) :
    ∃ v, Steps verifyImage u 379 631 v ∧ v.pc = (if k + 1 = 41 then pcU 75 else pcU 62) ∧
      ChunkInv s0 V 67 12 41 (CTRP * SQP * 141 ^ 12) (k + 1) v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hsq, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS62 usI62 (CodeAt.sub codeAt_us 62 2 (by decide)) u hpc trivial
  set u0 := usS62.res.st.toState u (usS62.res.pc.eval u + (pcU 62 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP62 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM62 u _
  have hu0pc : u0.pc = pcU 64 := by simp only [hu0, SymState.toState_pc, usS62.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 20151121 := by
    simp only [hu0, SymState.toState_getReg, usS62.res, RegFile.get, E.eval] <;> decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 64 0xec5ff0ef#32 0x1ffec4#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 20151121 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS65 usI65 (CodeAt.sub codeAt_us 65 2 (by decide)) u1 hpc1 trivial
  set u2 := usS65.res.st.toState u1 (usS65.res.pc.eval u1 + (pcU 65 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP65 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM65 u1 _
  have hu2pc : u2.pc = pcU 67 := by simp only [hu2, SymState.toState_pc, usS65.res, E.eval]; decide
  have hD0 : 0 < 20151121 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / (CTRP * SQP * 141 ^ 12 * 67 ^ (4 * k))) % 67 ^ 4 with hc
  have hsplit : SplitInv s0 V 67 12 41 k c 0 (FracCodec.divModLimbs32 20151121 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS65.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS65.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, chunkD_val1, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact limbsAt_of_range hla1 (fun a _ _ => hm2 a)
    · intro j hj
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, sqA_toNat hl]; omega))]
      have := hsq l hl; unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, _, _, _, h39, h318, hla3, hhd3, hsq3, hct3, hfr3⟩ :=
    us_split_loop1 s0 hsp V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS73 usI73 (CodeAt.sub codeAt_us 73 2 (by decide)) u3 hpc3 trivial
  set v := usS73.res.st.toState u3 (usS73.res.pc.eval u3 + (pcU 73 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP73 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM73 u3 _
  have hk1bv : BitVec.ofNat 64 (41 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (41 - (k + 1)) := by
    rw [show 41 - k = (41 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS73.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = 41
    · rw [if_pos h0, show 41 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (41 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + 12 + 4 * k + 4 = 0x4900 + 12 + 4 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS73.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1, limbsAt_of_range hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, chunkD_val1, Nat.div_div_eq_div_mul,
      Nat.mul_assoc (CTRP * SQP * 141 ^ 12) (67 ^ (4 * k)) (67 ^ 4), ← pow_add,
      show 4 * k + 4 = 4 * (k + 1) by ring]
  · intro j hj; rw [getByte_congr hm4]; exact hhd3 j (by omega)
  · intro l hl; rw [getByte_congr hm4]; exact hsq3 l hl
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) :
    ∀ m k, k + m = 41 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 62 →
      ChunkInv s0 V 67 12 41 (CTRP * SQP * 141 ^ 12) k u →
      ∃ v, Steps verifyImage u (379 * m) (631 * m) v ∧ v.pc = pcU 75 ∧
        ChunkInv s0 V 67 12 41 (CTRP * SQP * 141 ^ 12) 41 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_chunk_iter1 s0 hsp V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 41 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem hiProd_176 : hiProd 176 = 141 ^ 12 * 67 ^ 164 := by unfold hiProd; rw [if_neg (by norm_num)]

theorem us_chunks (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 45)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
      FracCodec.ofLimbs ls = V / (CTRP * SQP))
    (hsq : SqAt u V) (hct : CtrsAt u V) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 16680 27768 v ∧ v.pc = pcU 75 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / smallRadices.prod) ∧
      HidigAt v V 176 ∧ SqAt v V ∧ CtrsAt v V ∧ UsFrame s0 v := by
  obtain ⟨ls, hlen, hok, hla, hval⟩ := hls
  have hst0 := symRun_reloc usS45 usI45 (CodeAt.sub codeAt_us 45 3 (by decide)) u hpc trivial
  set u0 := usS45.res.st.toState u (usS45.res.pc.eval u + (pcU 45 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18] u u0 := SymState.regsPreserved usP45 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM45 u _
  have hu0pc : u0.pc = pcU 48 := by simp only [hu0, SymState.toState_pc, usS45.res, E.eval]; decide
  have hinv0 : ChunkInv s0 V 141 0 3 (CTRP * SQP) 0 u0 := by
    refine ⟨?_, ?_, ⟨ls, hlen, hok, LimbsAt.of_getMem' hla hm0, by rw [hval]; simp⟩,
      fun j hj => by omega, fun l hl => by rw [getByte_congr hm0]; exact hsq l hl,
      fun l hl => by rw [hm0]; exact hct l hl,
      hfr.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS45.res, RegFile.get, E.eval] <;> decide
    · simp only [hu0, SymState.toState_getReg, usS45.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, h9_1, _, ⟨ls1, hlen1, hok1, hla1, hval1⟩, hhd1, hsq1, hct1, hfr1⟩ :=
    us_chunk_loop0 s0 hsp V 3 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS61 usI61 (CodeAt.sub codeAt_us 61 1 (by decide)) u1 hpc1 trivial
  set u2 := usS61.res.st.toState u1 (usS61.res.pc.eval u1 + (pcU 61 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x18] u1 u2 := SymState.regsPreserved usP61 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM61 u1 _
  have hu2pc : u2.pc = pcU 62 := by simp only [hu2, SymState.toState_pc, usS61.res, E.eval]; decide
  have hinv1 : ChunkInv s0 V 67 12 41 (CTRP * SQP * 141 ^ 12) 0 u2 := by
    refine ⟨by rw [hr2 .x9 (by decide), h9_1], ?_,
      ⟨ls1, hlen1, hok1, LimbsAt.of_getMem' hla1 hm2, by rw [hval1]; simp⟩,
      fun j hj => by rw [getByte_congr hm2]; exact hhd1 j (by omega),
      fun l hl => by rw [getByte_congr hm2]; exact hsq1 l hl,
      fun l hl => by rw [hm2]; exact hct1 l hl,
      hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
    simp only [hu2, SymState.toState_getReg, usS61.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs3, hpc3, _, _, ⟨lsv, hlenv, hokv, hlav, hvalv⟩, hhdv, hsqv, hctv, hfrv⟩ :=
    us_chunk_loop1 s0 hsp V 41 0 rfl (by norm_num) u2 hu2pc hinv1
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hst2).trans hs3) rfl rfl, hpc3,
    ⟨lsv, hlenv, hokv, hlav, ?_⟩, hhdv, hsqv, hctv, hfrv⟩
  rw [hvalv, smallRadices_prod, hiProd_176, show 4 * 41 = 164 by norm_num, Nat.mul_assoc]

/-! ### Phase 4: zero-quotient check (`195` steps) -/

def ZqInv (s0 base : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (38 - k) ∧
  (u.getReg .x7 = 0#64 ↔ ∀ i < k, ls.getD i 0 = 0) ∧ (∀ a, u.getMem a = base.getMem a) ∧ UsFrame s0 u

theorem us_zq_iter (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hla : LimbsAt base ls)
    (k : Nat) (hk : k < 38) (u : MachineState) (hpc : u.pc = pcU 79) (hinv : ZqInv s0 base ls k u) :
    ∃ v, Steps verifyImage u 5 5 v ∧ v.pc = (if k + 1 = 38 then pcU 84 else pcU 79) ∧
      ZqInv s0 base ls (k + 1) v ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  obtain ⟨h5, h6, h7, hmb, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 79 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact limbA_valid (i := k) (by omega))
  have hst2 := symRun_reloc usS80 usI80 (CodeAt.sub codeAt_us 80 4 (by decide)) u1 hpc1 trivial
  set v := usS80.res.st.toState u1 (usS80.res.pc.eval u1 + (pcU 80 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x6, .x7] u1 v := SymState.regsPreserved usP80 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM80 u1 _
  have hk1bv : BitVec.ofNat 64 (38 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (38 - (k + 1)) := by
    rw [show 38 - k = (38 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have h28 : u1.getReg .x28 = 0#64 ↔ ls.getD k 0 = 0 := by
    rw [hx28, h5, show (BitVec.ofNat 64 (0x4800 + 4 * k) : Word) = limbA k from rfl, getWord32_congr hmb]
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      change (BitVec.setWidth 64 (base.getWord32 (limbA k))).toNat = 0 at h'
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (base.getWord32 (limbA k)).isLt (by norm_num))] at h'
      rw [← hla k (by unfold N_LIMBS; omega)]; exact h'
    · intro h
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 64 (base.getWord32 (limbA k))).toNat = 0
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (base.getWord32 (limbA k)).isLt (by norm_num)),
        hla k (by unfold N_LIMBS; omega), h]
  refine ⟨v, Steps.of_eq (hs1.trans hst2) rfl rfl, ?_, ⟨?_, ?_, ?_, fun a => (hm2 a).trans ((hm1 a).trans (hmb a)),
    (hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)).step hsp (c := [.x5, .x6, .x7])
      (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩, (RegsPreserved.sigCat hr1 hr2).mono (by decide)⟩
  · simp only [hv, SymState.toState_pc, usS80.res, E.eval, CmpOp.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
    by_cases h0 : k + 1 = 38
    · rw [if_pos h0, show 38 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (38 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS80.res, RegFile.get, E.eval, BinOp.eval, hr1 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS80.res, RegFile.get, E.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS80.res, RegFile.get, E.eval, BinOp.eval, hr1 .x7 (by decide)]
    rw [BitVec.or_eq_zero_iff, h7, h28]
    exact ⟨fun ⟨hA, hB⟩ i hi => if hik : i = k then hik ▸ hB else hA i (by omega),
      fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩⟩

theorem us_zq_loop (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hla : LimbsAt base ls) :
    ∀ m k, k + m = 38 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 79 → ZqInv s0 base ls k u →
      ∃ v, Steps verifyImage u (5 * m) (5 * m) v ∧ v.pc = pcU 84 ∧ ZqInv s0 base ls 38 v ∧
        RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1, hr1⟩ := us_zq_iter s0 base hsp ls hla k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 38 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1, hr1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2, hr2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2,
        (RegsPreserved.sigCat hr1 hr2).mono (by decide)⟩

theorem us_zq (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (u : MachineState) (hpc : u.pc = pcU 75) (hla : LimbsAt u ls) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 195 195 v ∧ v.pc = (if FracCodec.ofLimbs ls = 0 then pcU 85 else pcU 155) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS75 usI75 (CodeAt.sub codeAt_us 75 4 (by decide)) u hpc trivial
  set u0 := usS75.res.st.toState u (usS75.res.pc.eval u + (pcU 75 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP75 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM75 u _
  have hu0pc : u0.pc = pcU 79 := by simp only [hu0, SymState.toState_pc, usS75.res, E.eval]; decide
  have hinv0 : ZqInv s0 u ls 0 u0 := by
    refine ⟨?_, ?_, ?_, hm0, hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS75.res, RegFile.get, E.eval] <;> decide
    · simp only [hu0, SymState.toState_getReg, usS75.res, RegFile.get, E.eval] <;> try rfl
    · have hx7 : u0.getReg .x7 = 0#64 := by simp only [hu0, SymState.toState_getReg, usS75.res, RegFile.get, E.eval] <;> try rfl
      rw [hx7]; exact ⟨fun _ i hi => by omega, fun _ => rfl⟩
  obtain ⟨u1, hs1, hpc1, ⟨_, _, h7, hmb, hfr1⟩, hr1⟩ := us_zq_loop s0 u hsp ls hla 38 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS84 usI84 (CodeAt.sub codeAt_us 84 1 (by decide)) u1 hpc1 trivial
  set v := usS84.res.st.toState u1 (usS84.res.pc.eval u1 + (pcU 84 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [] u1 v := SymState.regsPreserved usP84 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM84 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, fun a => (hm2 a).trans (hmb a),
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide),
    hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  have hz : FracCodec.ofLimbs ls = 0 ↔ u1.getReg .x7 = 0#64 := by
    rw [ofLimbs_eq_zero_iff, h7, hlen]; rfl
  by_cases h0 : FracCodec.ofLimbs ls = 0
  · have hx : u1.getReg .x7 = 0#64 := hz.mp h0
    simp only [hv, SymState.toState_pc, usS84.res, E.eval, CmpOp.eval, hx, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, if_pos h0]; decide
  · have hne : u1.getReg .x7 ≠ 0#64 := fun h => h0 (hz.mpr h)
    simp only [hv, SymState.toState_pc, usS84.res, E.eval, CmpOp.eval, bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
    decide

/-! ### Phase 5: the `181`-node wire walk (`5 + 12,988 = 12,993` steps) -/

/-- Wire node `i` rebuilt from signature bits and decoded `SMALL` digits (`R` = node `12`, carried `auth[l][0]`
    at `144, 153, 162, 172`, non-carried slots via `hdig`). -/
def wireNode (sig : Bytes S_BYTES) (V i : Nat) : Node :=
  if i < 12 then slotOfParts (sig.extractLsb' (wirePos i) 121) (hdig V i)
  else if i = 12 then (sig.extractLsb' 2636 94).setWidth 129
  else if i < 141 then chainOfParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1))
  else match narrCarryLayer i with
  | some l => ofParts (sig.extractLsb' (wirePos i) (htCarryRawBits l)) (sqdig V l)
  | none => merkleOfParts (sig.extractLsb' (wirePos i) 121) (hdig V (hcount i))

def WalkInv (s0 : MachineState) (sig : Bytes S_BYTES) (V i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) ∧ u.getReg .x20 = BitVec.ofNat 64 181 ∧
  HidigAt u V 176 ∧ SqAt u V ∧ CtrsAt u V ∧ (∀ k < i, NarrAtVer u k (wireNode sig V k)) ∧ UsFrame s0 u

private theorem bv_beq_ofNat_eq' {i c : Nat} (hi : i < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 i == BitVec.ofNat 64 c) = decide (i = c) := by
  by_cases h : i = c
  · subst h; simp
  · have hne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 c := by
      intro he; apply h; have := congrArg BitVec.toNat he
      rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hc] at this
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]

def wchkCost (i : Nat) : Nat :=
  if i = 12 then 2 else if i = 144 then 4 else if i = 153 then 6
  else if i = 162 then 8 else 10

def wcost (i : Nat) : Nat :=
  if i = 12 then 53 else if i = 144 then 63 else if i = 153 then 65
  else if i = 162 then 67 else if i = 172 then 68 else 72

/-- Registers clobbered during the branch between `w94` and `w149`. -/
def walkClobMid : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x19, .x21, .x28, .x29]

theorem us_walk_disp (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (i : Nat) (hi : i < 181)
    (u : MachineState) (hpc : u.pc = pcU 94) (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u (wchkCost i) (wchkCost i) v ∧
      v.pc = (if i = 12 then pcU 143 else if i = 144 then pcU 121 else if i = 153 then pcU 124
              else if i = 162 then pcU 127 else if i = 172 then pcU 130 else pcU 104) ∧
      RegsPreserved [.x5] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS94 usI94 (CodeAt.sub codeAt_us 94 2 (by decide)) u hpc trivial
  set u0 := usS94.res.st.toState u (usS94.res.pc.eval u + (pcU 94 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved usP94 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM94 u _
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := (hr0 .x9 (by decide)).trans h9
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  by_cases h12 : i = 12
  · subst h12
    refine ⟨u0, Steps.of_eq hst0 rfl rfl, ?_, hr0, hm0, hfr0⟩
    simp only [hu0, SymState.toState_pc, usS94.res, E.eval, CmpOp.eval, h9]; decide
  have hu0pc : u0.pc = pcU 96 := by
    simp only [hu0, SymState.toState_pc, usS94.res, E.eval, CmpOp.eval, h9,
      show (12#64 : Word) = BitVec.ofNat 64 12 from rfl, @bv_beq_ofNat_eq' i 12 (by omega) (by norm_num),
      h12, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst1 := symRun_reloc usS96 usI96 (CodeAt.sub codeAt_us 96 2 (by decide)) u0 hu0pc trivial
  set u1 := usS96.res.st.toState u0 (usS96.res.pc.eval u0 + (pcU 96 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] u u1 := (RegsPreserved.sigCat hr0 (SymState.regsPreserved usP96 u0 _)).mono (by decide)
  have hm1 : ∀ a, u1.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM96 u0 _ a).trans (hm0 a)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans h9
  have hfr1 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  by_cases h144 : i = 144
  · subst h144
    refine ⟨u1, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, hr1, hm1, hfr1⟩
    simp only [hu1, SymState.toState_pc, usS96.res, E.eval, CmpOp.eval, hu0x9]; decide
  have hu1pc : u1.pc = pcU 98 := by
    simp only [hu1, SymState.toState_pc, usS96.res, E.eval, CmpOp.eval, hu0x9,
      show (144#64 : Word) = BitVec.ofNat 64 144 from rfl, @bv_beq_ofNat_eq' i 144 (by omega) (by norm_num),
      h144, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst2 := symRun_reloc usS98 usI98 (CodeAt.sub codeAt_us 98 2 (by decide)) u1 hu1pc trivial
  set u2 := usS98.res.st.toState u1 (usS98.res.pc.eval u1 + (pcU 98 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5] u u2 := (RegsPreserved.sigCat hr1 (SymState.regsPreserved usP98 u1 _)).mono (by decide)
  have hm2 : ∀ a, u2.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM98 u1 _ a).trans (hm1 a)
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := (hr2 .x9 (by decide)).trans h9
  have hfr2 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  by_cases h153 : i = 153
  · subst h153
    refine ⟨u2, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl, ?_, hr2, hm2, hfr2⟩
    simp only [hu2, SymState.toState_pc, usS98.res, E.eval, CmpOp.eval, hu1x9]; decide
  have hu2pc : u2.pc = pcU 100 := by
    simp only [hu2, SymState.toState_pc, usS98.res, E.eval, CmpOp.eval, hu1x9,
      show (153#64 : Word) = BitVec.ofNat 64 153 from rfl, @bv_beq_ofNat_eq' i 153 (by omega) (by norm_num),
      h153, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst3 := symRun_reloc usS100 usI100 (CodeAt.sub codeAt_us 100 2 (by decide)) u2 hu2pc trivial
  set u3 := usS100.res.st.toState u2 (usS100.res.pc.eval u2 + (pcU 100 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x5] u u3 := (RegsPreserved.sigCat hr2 (SymState.regsPreserved usP100 u2 _)).mono (by decide)
  have hm3 : ∀ a, u3.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM100 u2 _ a).trans (hm2 a)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans h9
  have hfr3 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  by_cases h162 : i = 162
  · subst h162
    refine ⟨u3, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, ?_, hr3, hm3, hfr3⟩
    simp only [hu3, SymState.toState_pc, usS100.res, E.eval, CmpOp.eval, hu2x9]; decide
  have hu3pc : u3.pc = pcU 102 := by
    simp only [hu3, SymState.toState_pc, usS100.res, E.eval, CmpOp.eval, hu2x9,
      show (162#64 : Word) = BitVec.ofNat 64 162 from rfl, @bv_beq_ofNat_eq' i 162 (by omega) (by norm_num),
      h162, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst4 := symRun_reloc usS102 usI102 (CodeAt.sub codeAt_us 102 2 (by decide)) u3 hu3pc trivial
  set u4 := usS102.res.st.toState u3 (usS102.res.pc.eval u3 + (pcU 102 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x5] u u4 := (RegsPreserved.sigCat hr3 (SymState.regsPreserved usP102 u3 _)).mono (by decide)
  have hm4 : ∀ a, u4.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM102 u3 _ a).trans (hm3 a)
  have hfr4 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  by_cases h172 : i = 172
  · subst h172
    refine ⟨u4, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) rfl rfl, ?_, hr4, hm4, hfr4⟩
    simp only [hu4, SymState.toState_pc, usS102.res, E.eval, CmpOp.eval, hu3x9]; decide
  have hu4pc : u4.pc = pcU 104 := by
    simp only [hu4, SymState.toState_pc, usS102.res, E.eval, CmpOp.eval, hu3x9,
      show (172#64 : Word) = BitVec.ofNat 64 172 from rfl, @bv_beq_ofNat_eq' i 172 (by omega) (by norm_num),
      h172, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  refine ⟨u4, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4)
    (by simp [usS94.res, usS96.res, usS98.res, usS100.res, usS102.res, wchkCost, h12, h144, h153, h162])
    (by simp [usS94.res, usS96.res, usS98.res, usS100.res, usS102.res, wchkCost, h12, h144, h153, h162]),
    by simp only [h12, h144, h153, h162, h172, ↓reduceIte]; exact hu4pc, hr4, hm4, hfr4⟩

/-- Shared carried-slot body (`w132..w142` → `w149`) for layer `l < 4` (`i = 141 + htAuthBase l`). -/
theorem us_walk_carry (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V l i : Nat) (hl : l < 4) (hi : i = 141 + htAuthBase l)
    (u : MachineState) (hpc : u.pc = pcU 132)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 l)
    (h21 : u.getReg .x21 = BitVec.ofNat 64 (htCarryRawBits l - 64))
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hsq : SqAt u V) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 26 26 v ∧ v.pc = pcU 149 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (htCarryRawBits l - 64)) ∧
      v.getReg .x16 = BitVec.ofNat 64 (sqdig V l) ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x28, .x29] u v ∧
      (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hi_lt : i < 181 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> (rw [hi]; decide)
  have hnb_eq : wireNb i = htCarryRawBits l - 64 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> (rw [hi]; decide)
  have hnb_b : 1 ≤ htCarryRawBits l - 64 ∧ htCarryRawBits l - 64 ≤ 64 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hp1 := wirePos_succ hi_lt
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hw_eq : wirePos i + 64 + (htCarryRawBits l - 64) = wirePos (i + 1) := by
    rw [hp1]; unfold wireW; rw [hnb_eq]; omega
  -- w132..134: t1 = 0x49c0 + l = sqA l
  have hst0 := symRun_reloc usS132 usI132 (CodeAt.sub codeAt_us 132 3 (by decide)) u hpc trivial
  set u0 := usS132.res.st.toState u (usS132.res.pc.eval u + (pcU 132 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP132 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM132 u _
  have hu0pc : u0.pc = pcU 135 := by simp only [hu0, SymState.toState_pc, usS132.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = sqA l := by
    simp only [hu0, SymState.toState_getReg, usS132.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [show (18880#64 : Word) = BitVec.ofNat 64 0x49c0 from rfl, bv_ofNat_add, Nat.add_comm]; rfl
  -- w135: lbu a6, 0(t1)
  obtain ⟨u1, hs1, hpc1, hx16, hr1, hm1⟩ := step_lbu codeAt_us 135 0x00034803#32 (rd := .x16) (rs := .x6) rfl rfl
    (by decide) u0 hu0pc (by rw [hu0x6]; exact accessValid_of_nat _ 1 (by rw [sqA_toNat hl]; unfold MEMORY_BYTES; omega) (by omega))
  have hu1x16 : u1.getReg .x16 = BitVec.ofNat 64 (sqdig V l) := by
    rw [hx16, hu0x6]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    have hlt256 : sqdig V l < 256 := lt_trans (sqdig_lt V l) (by
      have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
        bv_ofNat_toNat_of_lt (by omega), getByte_congr hm0]
    exact hsq l hl
  -- w136..137: a0 = s2 + 64; a1 = s5
  have hst2 := symRun_reloc usS136 usI136 (CodeAt.sub codeAt_us 136 2 (by decide)) u1 hpc1 trivial
  set u2 := usS136.res.st.toState u1 (usS136.res.pc.eval u1 + (pcU 136 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved usP136 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM136 u1 _
  have hu2pc : u2.pc = pcU 138 := by simp only [hu2, SymState.toState_pc, usS136.res, E.eval]; decide
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr1 .x18 (by decide)).trans ((hr0 .x18 (by decide)).trans h18)
  have hu1x21 : u1.getReg .x21 = BitVec.ofNat 64 (htCarryRawBits l - 64) :=
    (hr1 .x21 (by decide)).trans ((hr0 .x21 (by decide)).trans h21)
  have hfr2 := ((hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)).step hsp
    (c := [.x16]) (by decide) (by decide) hr1 (fun a _ => hm1 a)).step hsp
    (c := [.x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  -- w138: get_bits(wirePos i + 64, htCarryRawBits l - 64)
  obtain ⟨u3, hs3, hpc3, hx12, hr3, hm3, hfr3⟩ := us_call_getbits s0 hsp sig hsig 138 0xd61ff0ef#32 0x1ffd60#21
    rfl rfl (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i + 64) (htCarryRawBits l - 64) hnb_b.1 hnb_b.2
    (by omega)
    (by simp only [hu2, SymState.toState_getReg, usS136.res, RegFile.get, E.eval, BinOp.eval, hu1x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu2, SymState.toState_getReg, usS136.res, RegFile.get, E.eval, hu1x21])
  -- w139..142: a5 = a2; s2 += s5 + 64; j w149
  have hst4 := symRun_reloc usS139 usI139 (CodeAt.sub codeAt_us 139 4 (by decide)) u3 hpc3 trivial
  set v := usS139.res.st.toState u3 (usS139.res.pc.eval u3 + (pcU 139 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x15, .x18] u3 v := SymState.regsPreserved usP139 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM139 u3 _
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS139.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, usS139.res, RegFile.get, E.eval, hx12],
    (hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans hu1x16)),
    by simp only [hv, SymState.toState_getReg, usS139.res, RegFile.get, E.eval, BinOp.eval]
       rw [hr3 .x18 (by decide), hr2 .x18 (by decide), hu1x18, hr3 .x21 (by decide), hr2 .x21 (by decide), hu1x21,
           bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add,
           show wirePos i + (htCarryRawBits l - 64) + 64 = wirePos (i + 1) by omega],
    ((((RegsPreserved.sigCat hr0 hr1).sigCat hr2).sigCat hr3).sigCat hr4).mono (by decide),
    fun a => (hm4 a).trans ((hm3 a).trans ((hm2 a).trans ((hm1 a).trans (hm0 a)))),
    hfr3.step hsp (c := [.x15, .x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩

theorem us_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcU 90)
    (hinv : WalkInv s0 sig V i u) :
    ∃ v, Steps verifyImage u (wcost i) (wcost i) v ∧ v.pc = (if i + 1 < 181 then pcU 90 else pcU 153) ∧
      WalkInv s0 sig V (i + 1) v := by
  obtain ⟨h9, h18, h19, h20, hhd, hsq, hct, hn, hfr⟩ := hinv
  have hp1 := wirePos_succ hi
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hw_ge : 64 ≤ wireW i := by unfold wireW; omega
  -- w90..91: a0 = s2, a1 = 64
  have hst0 := symRun_reloc usS90 usI90 (CodeAt.sub codeAt_us 90 2 (by decide)) u hpc trivial
  set u0 := usS90.res.st.toState u (usS90.res.pc.eval u + (pcU 90 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP90 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM90 u _
  have hu0pc : u0.pc = pcU 92 := by simp only [hu0, SymState.toState_pc, usS90.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- w92: get_bits(wirePos i, 64)
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 92 0xe19ff0ef#32 0x1ffe18#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i) 64 (by norm_num) le_rfl (by omega)
    (by simp only [hu0, SymState.toState_getReg, usS90.res, RegFile.get, E.eval, h18])
    (by simp only [hu0, SymState.toState_getReg, usS90.res, RegFile.get, E.eval] <;> try rfl)
  -- w93: a4 = a2
  have hst2 := symRun_reloc usS93 usI93 (CodeAt.sub codeAt_us 93 1 (by decide)) u1 hpc1 trivial
  set u2 := usS93.res.st.toState u1 (usS93.res.pc.eval u1 + (pcU 93 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x14] u1 u2 := SymState.regsPreserved usP93 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM93 u1 _
  have hu2pc : u2.pc = pcU 94 := by simp only [hu2, SymState.toState_pc, usS93.res, E.eval]; decide
  have hu2x14 : u2.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) := by
    simp only [hu2, SymState.toState_getReg, usS93.res, RegFile.get, E.eval, hx12]
  have hr02 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29] u u2 :=
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide)
  have hm02 : ∀ a, u2.getMem a = u.getMem a := fun a => (hm2 a).trans ((hm1 a).trans (hm0 a))
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := (hr02 .x9 (by decide)).trans h9
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr02 .x18 (by decide)).trans h18
  have hu2x19 : u2.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) := (hr02 .x19 (by decide)).trans h19
  have hu2x20 : u2.getReg .x20 = BitVec.ofNat 64 181 := (hr02 .x20 (by decide)).trans h20
  have hfr2 := hfr1.step hsp (c := [.x14]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  -- w94..103 dispatch
  obtain ⟨u3, hs3, hpc3, hr3, hm3, hfr3⟩ := us_walk_disp s0 hsp i hi u2 hu2pc hu2x9 hfr2
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans hu2x9
  have hu3x14 : u3.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) := (hr3 .x14 (by decide)).trans hu2x14
  have hu3x18 : u3.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr3 .x18 (by decide)).trans hu2x18
  have hu3x19 : u3.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) := (hr3 .x19 (by decide)).trans hu2x19
  have hu3x20 : u3.getReg .x20 = BitVec.ofNat 64 181 := (hr3 .x20 (by decide)).trans hu2x20
  have hm03 : ∀ a, u3.getMem a = u.getMem a := fun a => (hm3 a).trans (hm02 a)
  -- Branch to w149 with exact (v14, v15, v16) matching NarrAtVer for `wireNode sig V i`
  have hmid : ∃ u4 k v14 v15 v16, Steps verifyImage u3 k k u4 ∧ 19 + wchkCost i + k + 11 = wcost i ∧
      u4.pc = pcU 149 ∧
      u4.getReg .x9 = BitVec.ofNat 64 i ∧
      u4.getReg .x14 = v14 ∧ u4.getReg .x15 = v15 ∧ u4.getReg .x16 = v16 ∧
      u4.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      u4.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) ∧
      u4.getReg .x20 = BitVec.ofNat 64 181 ∧
      (∀ st : MachineState, st.getMem (narrW i 0) = v14 → st.getMem (narrW i 8) = v15 →
        st.getMem (narrW i 16) = v16 → NarrAtVer st i (wireNode sig V i)) ∧
      (∀ a, u4.getMem a = u3.getMem a) ∧ UsFrame s0 u4 := by
    by_cases h12 : i = 12
    · subst h12
      rw [if_pos rfl] at hpc3
      have hstA := symRun_reloc usS143 usI143 (CodeAt.sub codeAt_us 143 2 (by decide)) u3 hpc3 trivial
      set m0 := usS143.res.st.toState u3 (usS143.res.pc.eval u3 + (pcU 143 - 0x1000#64)) with hm0'
      have hrm0 : RegsPreserved [.x10, .x11] u3 m0 := SymState.regsPreserved usP143 u3 _
      have hmm0 : ∀ a, m0.getMem a = u3.getMem a := SymState.memEq_of_nil usM143 u3 _
      have hm0pc : m0.pc = pcU 145 := by simp only [hm0', SymState.toState_pc, usS143.res, E.eval]; decide
      obtain ⟨m1, hsB, hpcB, hx12B, hrm1, hmm1, hfrm1⟩ := us_call_getbits s0 hsp sig hsig 145 0xd45ff0ef#32
        0x1ffd44#21 rfl rfl (by decide) (by norm_num) m0 hm0pc
        (hfr3.step hsp (c := [.x10, .x11]) (by decide) (by decide) hrm0 (fun a _ => hmm0 a))
        (wirePos 12 + 64) 30 (by norm_num) (by norm_num) (by decide)
        (by simp only [hm0', SymState.toState_getReg, usS143.res, RegFile.get, E.eval, BinOp.eval, hu3x18]
            rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
        (by simp only [hm0', SymState.toState_getReg, usS143.res, RegFile.get, E.eval] <;> try rfl)
      have hstC := symRun_reloc usS146 usI146 (CodeAt.sub codeAt_us 146 3 (by decide)) m1 hpcB trivial
      set u4 := usS146.res.st.toState m1 (usS146.res.pc.eval m1 + (pcU 146 - 0x1000#64)) with hu4
      have hrm2 : RegsPreserved [.x15, .x16, .x18] m1 u4 := SymState.regsPreserved usP146 m1 _
      have hmm2 : ∀ a, u4.getMem a = m1.getMem a := SymState.memEq_of_nil usM146 m1 _
      have hrr := rNode_regs sig 2636
      refine ⟨u4, 21, BitVec.ofNat 64 (sigWin sig (wirePos 12) 64), BitVec.ofNat 64 (sigWin sig (wirePos 12 + 64) 30), 0#64,
        Steps.of_eq ((hstA.trans hsB).trans hstC) rfl rfl, by decide,
        by simp only [hu4, SymState.toState_pc, usS146.res, E.eval]; decide,
        (hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans ((hrm0 .x9 (by decide)).trans hu3x9)),
        (hrm2 .x14 (by decide)).trans ((hrm1 .x14 (by decide)).trans ((hrm0 .x14 (by decide)).trans hu3x14)),
        by simp only [hu4, SymState.toState_getReg, usS146.res, RegFile.get, E.eval, hx12B],
        by simp only [hu4, SymState.toState_getReg, usS146.res, RegFile.get, E.eval],
        by simp only [hu4, SymState.toState_getReg, usS146.res, RegFile.get, E.eval, BinOp.eval]
           rw [hrm1 .x18 (by decide), hrm0 .x18 (by decide), hu3x18,
               show (94#64 : Word) = BitVec.ofNat 64 94 from rfl, bv_ofNat_add]; decide,
        (hrm2 .x19 (by decide)).trans ((hrm1 .x19 (by decide)).trans ((hrm0 .x19 (by decide)).trans hu3x19)),
        (hrm2 .x20 (by decide)).trans ((hrm1 .x20 (by decide)).trans ((hrm0 .x20 (by decide)).trans hu3x20)),
        ?_, fun a => (hmm2 a).trans ((hmm1 a).trans (hmm0 a)),
        hfrm1.step hsp (c := [.x15, .x16, .x18]) (by decide) (by decide) hrm2 (fun a _ => hmm2 a)⟩
      intro st e0 e8 e16
      unfold NarrAtVer wireNode
      simp only [show narrCarryLayer 12 = none by decide, show ¬ 12 < 12 by decide, ↓reduceIte]
      rw [show wirePos 12 = 2636 by decide] at e0 e8
      exact ⟨by rw [e0, ← hrr.1], by rw [e8, ← hrr.2.1], by rw [e16, ← hrr.2.2]⟩
    · by_cases h144 : i = 144
      · subst h144; rw [if_neg (by norm_num), if_pos rfl] at hpc3
        have hstA := symRun_reloc usS121 usI121 (CodeAt.sub codeAt_us 121 3 (by decide)) u3 hpc3 trivial
        set m0 := usS121.res.st.toState u3 (usS121.res.pc.eval u3 + (pcU 121 - 0x1000#64)) with hm0'
        have hrm0 : RegsPreserved [.x5, .x21] u3 m0 := SymState.regsPreserved usP121 u3 _
        have hmm0 : ∀ a, m0.getMem a = u3.getMem a := SymState.memEq_of_nil usM121 u3 _
        obtain ⟨u4, hsC, hpcC, hx15, hx16, hx18, hrC, hmC, hfrC⟩ :=
          us_walk_carry s0 hsp sig hsig V 0 144 (by norm_num) rfl m0
            (by simp only [hm0', SymState.toState_pc, usS121.res, E.eval]; decide)
            (by simp only [hm0', SymState.toState_getReg, usS121.res, RegFile.get, E.eval] <;> decide)
            (by simp only [hm0', SymState.toState_getReg, usS121.res, RegFile.get, E.eval] <;> decide)
            ((hrm0 .x18 (by decide)).trans hu3x18)
            (fun l hl => by rw [getByte_congr hmm0, getByte_congr hm03]; exact hsq l hl)
            (hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hrm0 (fun a _ => hmm0 a))
        have hcr := carriedNode_regs sig 0 (wirePos 144) (sqdig V 0) (sqdig_lt V 0)
        refine ⟨u4, 29, _, _, _, Steps.of_eq (hstA.trans hsC) rfl rfl, by decide, hpcC,
          (hrC .x9 (by decide)).trans ((hrm0 .x9 (by decide)).trans hu3x9),
          (hrC .x14 (by decide)).trans ((hrm0 .x14 (by decide)).trans hu3x14), hx15, hx16, hx18,
          (hrC .x19 (by decide)).trans ((hrm0 .x19 (by decide)).trans hu3x19),
          (hrC .x20 (by decide)).trans ((hrm0 .x20 (by decide)).trans hu3x20),
          ?_, fun a => (hmC a).trans (hmm0 a), hfrC⟩
        intro st e0 e8 e16
        unfold NarrAtVer wireNode
        simp only [show narrCarryLayer 144 = some 0 by decide, show ¬ 144 < 12 by decide, show (144 : Nat) ≠ 12 by decide, show ¬ 144 < 141 by decide, ↓reduceIte]
        exact ⟨by rw [e0, ← hcr.1], by rw [e8, ← hcr.2.1], by rw [e16, ← hcr.2.2]⟩
      · by_cases h153 : i = 153
        · subst h153; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl] at hpc3
          have hstA := symRun_reloc usS124 usI124 (CodeAt.sub codeAt_us 124 3 (by decide)) u3 hpc3 trivial
          set m0 := usS124.res.st.toState u3 (usS124.res.pc.eval u3 + (pcU 124 - 0x1000#64)) with hm0'
          have hrm0 : RegsPreserved [.x5, .x21] u3 m0 := SymState.regsPreserved usP124 u3 _
          have hmm0 : ∀ a, m0.getMem a = u3.getMem a := SymState.memEq_of_nil usM124 u3 _
          obtain ⟨u4, hsC, hpcC, hx15, hx16, hx18, hrC, hmC, hfrC⟩ :=
            us_walk_carry s0 hsp sig hsig V 1 153 (by norm_num) rfl m0
              (by simp only [hm0', SymState.toState_pc, usS124.res, E.eval]; decide)
              (by simp only [hm0', SymState.toState_getReg, usS124.res, RegFile.get, E.eval] <;> decide)
              (by simp only [hm0', SymState.toState_getReg, usS124.res, RegFile.get, E.eval] <;> decide)
              ((hrm0 .x18 (by decide)).trans hu3x18)
              (fun l hl => by rw [getByte_congr hmm0, getByte_congr hm03]; exact hsq l hl)
              (hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hrm0 (fun a _ => hmm0 a))
          have hcr := carriedNode_regs sig 1 (wirePos 153) (sqdig V 1) (sqdig_lt V 1)
          refine ⟨u4, 29, _, _, _, Steps.of_eq (hstA.trans hsC) rfl rfl, by decide, hpcC,
            (hrC .x9 (by decide)).trans ((hrm0 .x9 (by decide)).trans hu3x9),
            (hrC .x14 (by decide)).trans ((hrm0 .x14 (by decide)).trans hu3x14), hx15, hx16, hx18,
            (hrC .x19 (by decide)).trans ((hrm0 .x19 (by decide)).trans hu3x19),
            (hrC .x20 (by decide)).trans ((hrm0 .x20 (by decide)).trans hu3x20),
            ?_, fun a => (hmC a).trans (hmm0 a), hfrC⟩
          intro st e0 e8 e16
          unfold NarrAtVer wireNode
          simp only [show narrCarryLayer 153 = some 1 by decide, show ¬ 153 < 12 by decide, show (153 : Nat) ≠ 12 by decide, show ¬ 153 < 141 by decide, ↓reduceIte]
          exact ⟨by rw [e0, ← hcr.1], by rw [e8, ← hcr.2.1], by rw [e16, ← hcr.2.2]⟩
        · by_cases h162 : i = 162
          · subst h162; rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos rfl] at hpc3
            have hstA := symRun_reloc usS127 usI127 (CodeAt.sub codeAt_us 127 3 (by decide)) u3 hpc3 trivial
            set m0 := usS127.res.st.toState u3 (usS127.res.pc.eval u3 + (pcU 127 - 0x1000#64)) with hm0'
            have hrm0 : RegsPreserved [.x5, .x21] u3 m0 := SymState.regsPreserved usP127 u3 _
            have hmm0 : ∀ a, m0.getMem a = u3.getMem a := SymState.memEq_of_nil usM127 u3 _
            obtain ⟨u4, hsC, hpcC, hx15, hx16, hx18, hrC, hmC, hfrC⟩ :=
              us_walk_carry s0 hsp sig hsig V 2 162 (by norm_num) rfl m0
                (by simp only [hm0', SymState.toState_pc, usS127.res, E.eval]; decide)
                (by simp only [hm0', SymState.toState_getReg, usS127.res, RegFile.get, E.eval] <;> decide)
                (by simp only [hm0', SymState.toState_getReg, usS127.res, RegFile.get, E.eval] <;> decide)
                ((hrm0 .x18 (by decide)).trans hu3x18)
                (fun l hl => by rw [getByte_congr hmm0, getByte_congr hm03]; exact hsq l hl)
                (hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hrm0 (fun a _ => hmm0 a))
            have hcr := carriedNode_regs sig 2 (wirePos 162) (sqdig V 2) (sqdig_lt V 2)
            refine ⟨u4, 29, _, _, _, Steps.of_eq (hstA.trans hsC) rfl rfl, by decide, hpcC,
              (hrC .x9 (by decide)).trans ((hrm0 .x9 (by decide)).trans hu3x9),
              (hrC .x14 (by decide)).trans ((hrm0 .x14 (by decide)).trans hu3x14), hx15, hx16, hx18,
              (hrC .x19 (by decide)).trans ((hrm0 .x19 (by decide)).trans hu3x19),
              (hrC .x20 (by decide)).trans ((hrm0 .x20 (by decide)).trans hu3x20),
              ?_, fun a => (hmC a).trans (hmm0 a), hfrC⟩
            intro st e0 e8 e16
            unfold NarrAtVer wireNode
            simp only [show narrCarryLayer 162 = some 2 by decide, show ¬ 162 < 12 by decide, show (162 : Nat) ≠ 12 by decide, show ¬ 162 < 141 by decide, ↓reduceIte]
            exact ⟨by rw [e0, ← hcr.1], by rw [e8, ← hcr.2.1], by rw [e16, ← hcr.2.2]⟩
          · by_cases h172 : i = 172
            · subst h172; rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos rfl] at hpc3
              have hstA := symRun_reloc usS130 usI130 (CodeAt.sub codeAt_us 130 2 (by decide)) u3 hpc3 trivial
              set m0 := usS130.res.st.toState u3 (usS130.res.pc.eval u3 + (pcU 130 - 0x1000#64)) with hm0'
              have hrm0 : RegsPreserved [.x5, .x21] u3 m0 := SymState.regsPreserved usP130 u3 _
              have hmm0 : ∀ a, m0.getMem a = u3.getMem a := SymState.memEq_of_nil usM130 u3 _
              obtain ⟨u4, hsC, hpcC, hx15, hx16, hx18, hrC, hmC, hfrC⟩ :=
                us_walk_carry s0 hsp sig hsig V 3 172 (by norm_num) rfl m0
                  (by simp only [hm0', SymState.toState_pc, usS130.res, E.eval]; decide)
                  (by simp only [hm0', SymState.toState_getReg, usS130.res, RegFile.get, E.eval] <;> decide)
                  (by simp only [hm0', SymState.toState_getReg, usS130.res, RegFile.get, E.eval] <;> decide)
                  ((hrm0 .x18 (by decide)).trans hu3x18)
                  (fun l hl => by rw [getByte_congr hmm0, getByte_congr hm03]; exact hsq l hl)
                  (hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hrm0 (fun a _ => hmm0 a))
              have hcr := carriedNode_regs sig 3 (wirePos 172) (sqdig V 3) (sqdig_lt V 3)
              refine ⟨u4, 28, _, _, _, Steps.of_eq (hstA.trans hsC) rfl rfl, by decide, hpcC,
                (hrC .x9 (by decide)).trans ((hrm0 .x9 (by decide)).trans hu3x9),
                (hrC .x14 (by decide)).trans ((hrm0 .x14 (by decide)).trans hu3x14), hx15, hx16, hx18,
                (hrC .x19 (by decide)).trans ((hrm0 .x19 (by decide)).trans hu3x19),
                (hrC .x20 (by decide)).trans ((hrm0 .x20 (by decide)).trans hu3x20),
                ?_, fun a => (hmC a).trans (hmm0 a), hfrC⟩
              intro st e0 e8 e16
              unfold NarrAtVer wireNode
              simp only [show narrCarryLayer 172 = some 3 by decide, show ¬ 172 < 12 by decide, show (172 : Nat) ≠ 12 by decide, show ¬ 172 < 141 by decide, ↓reduceIte]
              exact ⟨by rw [e0, ← hcr.1], by rw [e8, ← hcr.2.1], by rw [e16, ← hcr.2.2]⟩
            · -- Non-carried node (`w104..w120`)
              rw [if_neg h12, if_neg h144, if_neg h153, if_neg h162, if_neg h172] at hpc3
              have hnc : narrCarryLayer i = none := by
                unfold narrCarryLayer; split_ifs with h141
                · rfl
                · unfold merkleCarryLayer; split <;> first | rfl | omega
              have hhc : hcount i < 176 := by unfold hcount; split_ifs <;> omega
              have hnb_cases : wireNb i = 57 ∨ wireNb i = 58 := by
                by_cases h12' : i < 12
                · left; unfold wireNb; rw [if_pos h12']
                · by_cases h141 : i < 141
                  · right; unfold wireNb; rw [if_neg h12', if_neg h12, if_pos h141]
                  · left; unfold wireNb; rw [if_neg h12', if_neg h12, if_neg h141]
                    have hmc : merkleCarryLayer (i - 141) = none := by
                      unfold narrCarryLayer at hnc; rw [if_neg (by omega)] at hnc; exact hnc
                    unfold merkleRawBits; rw [hmc]; rfl
              have hstA := symRun_reloc usS104 usI104 (CodeAt.sub codeAt_us 104 6 (by decide)) u3 hpc3 trivial
              set m0 := usS104.res.st.toState u3 (usS104.res.pc.eval u3 + (pcU 104 - 0x1000#64)) with hm0'
              have hrm0 : RegsPreserved [.x5, .x6, .x10, .x11, .x21] u3 m0 := SymState.regsPreserved usP104 u3 _
              have hmm0 : ∀ a, m0.getMem a = u3.getMem a := SymState.memEq_of_nil usM104 u3 _
              have hm0pc : m0.pc = pcU 110 := by simp only [hm0', SymState.toState_pc, usS104.res, E.eval]; decide
              have hm0x21 : m0.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
                simp only [hm0', SymState.toState_getReg, usS104.res, RegFile.get, E.eval, hu3x9]
                exact kindNb_eval i (by omega) h12 hnc
              have hm0x11 : m0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
                simp only [hm0', SymState.toState_getReg, usS104.res, RegFile.get, E.eval, hu3x9]
                exact kindNb_eval i (by omega) h12 hnc
              have hm0x10 : m0.getReg .x10 = BitVec.ofNat 64 (wirePos i + 64) := by
                simp only [hm0', SymState.toState_getReg, usS104.res, RegFile.get, E.eval, BinOp.eval, hu3x18]
                rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
              obtain ⟨m1, hsB, hpcB, hx12B, hrm1, hmm1, hfrm1⟩ := us_call_getbits s0 hsp sig hsig 110 0xdd1ff0ef#32
                0x1ffdd0#21 rfl rfl (by decide) (by norm_num) m0 hm0pc
                (hfr3.step hsp (c := [.x5, .x6, .x10, .x11, .x21]) (by decide) (by decide) hrm0 (fun a _ => hmm0 a))
                (wirePos i + 64) (wireNb i) (by omega) (by omega) (by rw [Nat.add_assoc, show 64 + wireNb i = wireW i from rfl, ← hp1]; exact hp2) hm0x10 hm0x11
              have hm1x19 : m1.getReg .x19 = hidigA (hcount i) := by
                rw [hrm1 .x19 (by decide), hrm0 .x19 (by decide), hu3x19]; rfl
              obtain ⟨m2, hsC, hpcC, hx5C, hrm2, hmm2⟩ := step_lbu codeAt_us 111 0x0009c283#32 (rd := .x5) (rs := .x19)
                rfl rfl (by decide) m1 hpcB (by rw [hm1x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
              have hd : m2.getReg .x5 = BitVec.ofNat 64 (hdig V (hcount i)) := by
                rw [hx5C, hm1x19]
                apply BitVec.eq_of_toNat_eq
                change (BitVec.setWidth 64 _).toNat = _
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
                    bv_ofNat_toNat_of_lt (lt_trans (hdig_lt141 _ _) (by norm_num)),
                    getByte_congr hmm1, getByte_congr hmm0, getByte_congr hm03]
                exact hhd (hcount i) hhc
              have hstD := symRun_reloc usS112 usI112 (CodeAt.sub codeAt_us 112 9 (by decide)) m2 hpcC trivial
              set u4 := usS112.res.st.toState m2 (usS112.res.pc.eval m2 + (pcU 112 - 0x1000#64)) with hu4
              have hrm3 : RegsPreserved [.x6, .x7, .x15, .x16, .x18, .x19] m2 u4 := SymState.regsPreserved usP112 m2 _
              have hmm3 : ∀ a, u4.getMem a = m2.getMem a := SymState.memEq_of_nil usM112 m2 _
              have hm2x21 : m2.getReg .x21 = BitVec.ofNat 64 (wireNb i) := (hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans hm0x21)
              have hm2x12 : m2.getReg .x12 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) := (hrm2 .x12 (by decide)).trans hx12B
              have hsh : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
              have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
                rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
              have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
                rw [bv_ofNat_toNat_of_lt (by omega)]; omega
              refine ⟨u4, 32, BitVec.ofNat 64 (sigWin sig (wirePos i) 64),
                BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) ||| BitVec.ofNat 64 (hdig V (hcount i)) <<< wireNb i,
                BitVec.ofNat 64 (hdig V (hcount i)) >>> (64 - wireNb i),
                Steps.of_eq (((hstA.trans hsB).trans hsC).trans hstD) rfl rfl,
                by simp [wchkCost, wcost, h12, h144, h153, h162, h172],
                by simp only [hu4, SymState.toState_pc, usS112.res, E.eval]; decide,
                (hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans ((hrm0 .x9 (by decide)).trans hu3x9))),
                (hrm3 .x14 (by decide)).trans ((hrm2 .x14 (by decide)).trans ((hrm1 .x14 (by decide)).trans ((hrm0 .x14 (by decide)).trans hu3x14))),
                by simp only [hu4, SymState.toState_getReg, usS112.res, RegFile.get, E.eval, BinOp.eval, hm2x12, hd, hm2x21, hsh],
                by simp only [hu4, SymState.toState_getReg, usS112.res, RegFile.get, E.eval, BinOp.eval, hd, hm2x21, hsub, hsh2],
                by simp only [hu4, SymState.toState_getReg, usS112.res, RegFile.get, E.eval, BinOp.eval, hm2x21]
                   rw [hrm2 .x18 (by decide), hrm1 .x18 (by decide), hrm0 .x18 (by decide), hu3x18, bv_ofNat_add,
                       show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add,
                       show wirePos i + wireNb i + 64 = wirePos (i + 1) by rw [hp1]; unfold wireW; omega],
                by simp only [hu4, SymState.toState_getReg, usS112.res, RegFile.get, E.eval, BinOp.eval]
                   rw [hrm2 .x19 (by decide), hrm1 .x19 (by decide), hrm0 .x19 (by decide), hu3x19,
                       show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
                       hcount_succ_nonCarried h12 hnc, Nat.add_assoc],
                (hrm3 .x20 (by decide)).trans ((hrm2 .x20 (by decide)).trans ((hrm1 .x20 (by decide)).trans ((hrm0 .x20 (by decide)).trans hu3x20))),
                ?_, fun a => (hmm3 a).trans ((hmm2 a).trans ((hmm1 a).trans (hmm0 a))),
                (hfrm1.step hsp (c := [.x5]) (by decide) (by decide) hrm2 (fun a _ => hmm2 a)).step hsp
                  (c := [.x6, .x7, .x15, .x16, .x18, .x19]) (by decide) (by decide) hrm3 (fun a _ => hmm3 a)⟩
              intro st e0 e8 e16
              unfold NarrAtVer; rw [hnc]
              unfold wireNode
              by_cases h12' : i < 12
              · have hc : hcount i = i := by unfold hcount; split_ifs <;> omega
                have hnb : wireNb i = 57 := by unfold wireNb; rw [if_pos h12']
                have hr := node121_regs sig (wirePos i) (hdig V i) (lt_trans (hdig_lt141 V i) (by norm_num))
                rw [if_pos h12']; rw [hnb, hc] at e8 e16
                exact ⟨e0.trans hr.1.symm, e8.trans hr.2.1.symm, e16.trans hr.2.2.symm⟩
              · by_cases h141 : i < 141
                · have hc : hcount i = i - 1 := by unfold hcount; split_ifs <;> omega
                  have hnb : wireNb i = 58 := by unfold wireNb; rw [if_neg h12', if_neg h12, if_pos h141]
                  have hd128 : hdig V (i - 1) < 128 := by
                    have := hdig_lt V (i - 1); unfold hiRad at this; rw [if_neg (by omega)] at this; omega
                  have hr := node122_regs sig (wirePos i) (hdig V (i - 1)) hd128
                  rw [if_neg h12', if_neg h12, if_pos h141]; rw [hnb, hc] at e8 e16
                  exact ⟨e0.trans hr.1.symm, e8.trans hr.2.1.symm, e16.trans hr.2.2.symm⟩
                · have hnb : wireNb i = 57 := by
                    unfold wireNb; rw [if_neg h12', if_neg h12, if_neg h141]
                    have hmc : merkleCarryLayer (i - 141) = none := by
                      unfold narrCarryLayer at hnc; rw [if_neg (by omega)] at hnc; exact hnc
                    unfold merkleRawBits; rw [hmc]; rfl
                  have hr := node121_regs sig (wirePos i) (hdig V (hcount i)) (lt_trans (hdig_lt141 V _) (by norm_num))
                  rw [if_neg h12', if_neg h12, if_neg h141, hnc]; rw [hnb] at e8 e16
                  exact ⟨e0.trans hr.1.symm, e8.trans hr.2.1.symm, e16.trans hr.2.2.symm⟩
  -- Join at w149..152 (`us_put`)
  obtain ⟨u4, kmid, v14, v15, v16, hs4, hkmid, hpc4, hu4x9, hu4x14, hu4x15, hu4x16, hu4x18, hu4x19, hu4x20,
          hver_mk, hm4, hfr4⟩ := hmid
  have hst5 := symRun_reloc usS149 usI149 (CodeAt.sub codeAt_us 149 1 (by decide)) u4 hpc4 trivial
  set u5 := usS149.res.st.toState u4 (usS149.res.pc.eval u4 + (pcU 149 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x10] u4 u5 := SymState.regsPreserved usP149 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil usM149 u4 _
  have hu5pc : u5.pc = pcU 150 := by simp only [hu5, SymState.toState_pc, usS149.res, E.eval]; decide
  have hfr5 := hfr4.step hsp (c := [.x10]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  obtain ⟨u6, hs6, hpc6, m0, m8, m16, hr6, hm6, hfr6⟩ := us_call_wsn_raw s0 hsp 150 0xaa9ff0ef#32 0x1ffaa8#21
    rfl rfl (by decide) (by norm_num) u5 hu5pc hfr5 i (by unfold N_NARR; omega)
    (by simp only [hu5, SymState.toState_getReg, usS149.res, RegFile.get, E.eval, hu4x9]) v14 v15 v16
    ((hr5 .x14 (by decide)).trans hu4x14) ((hr5 .x15 (by decide)).trans hu4x15) ((hr5 .x16 (by decide)).trans hu4x16)
  have hst7 := symRun_reloc usS151 usI151 (CodeAt.sub codeAt_us 151 2 (by decide)) u6 hpc6 trivial
  set v := usS151.res.st.toState u6 (usS151.res.pc.eval u6 + (pcU 151 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x9] u6 v := SymState.regsPreserved usP151 u6 _
  have hm7 : ∀ a, v.getMem a = u6.getMem a := SymState.memEq_of_nil usM151 u6 _
  have hu6x9 : u6.getReg .x9 = BitVec.ofNat 64 i := (hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans hu4x9)
  have hu6x20 : u6.getReg .x20 = BitVec.ofNat 64 181 := (hr6 .x20 (by decide)).trans ((hr5 .x20 (by decide)).trans hu4x20)
  have hfar_v : ∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a :=
    fun a ha => by rw [hm7, hm6 a ha, hm5, hm4, hm03]
  refine ⟨v, Steps.of_eq (((((((hst0.trans hs1).trans hst2).trans hs3).trans hs4).trans hst5).trans hs6).trans hst7)
    (by simp only [usS90.res, usS93.res, usS149.res, usS151.res]; omega)
    (by simp only [usS90.res, usS93.res, usS149.res, usS151.res]; omega),
    ?_, ?_,
    (hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans hu4x18)),
    (hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans hu4x19)),
    (hr7 .x20 (by decide)).trans hu6x20,
    fun j hj => by unfold MachineState.getByte; rw [hfar_v _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]; exact hhd j hj,
    fun l hl => by unfold MachineState.getByte; rw [hfar_v _ (Or.inr (by rw [alignToDword_toNat, sqA_toNat hl]; omega))]; exact hsq l hl,
    fun l hl => by rw [hfar_v _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl,
    ?_, hfr6.step hsp (c := [.x9]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩
  · simp only [hv, SymState.toState_pc, usS151.res, E.eval, CmpOp.eval, BinOp.eval, hu6x9, hu6x20]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 181
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS151.res, RegFile.get, E.eval, BinOp.eval, hu6x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · intro k hk
    by_cases hki : k = i
    · subst hki; exact hver_mk v (by rw [hm7, m0]) (by rw [hm7, m8]) (by rw [hm7, m16])
    · have hklt : k < i := by omega
      have hsame : ∀ off < 24, v.getMem (narrW k off) = u.getMem (narrW k off) := fun off hoff =>
        hfar_v _ (by rw [narrW_toNat (by unfold N_NARR; omega) (by omega)]; omega)
      have hprev := hn k hklt
      unfold NarrAtVer at hprev ⊢
      cases hcl : narrCarryLayer k with
      | some l => rw [hcl] at hprev; exact ⟨(hsame 0 (by norm_num)).trans hprev.1, (hsame 8 (by norm_num)).trans hprev.2.1,
                         (hsame 16 (by norm_num)).trans hprev.2.2⟩
      | none => rw [hcl] at hprev; exact ⟨(hsame 0 (by norm_num)).trans hprev.1, (hsame 8 (by norm_num)).trans hprev.2.1,
                       (hsame 16 (by norm_num)).trans hprev.2.2⟩

def wsum : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => wcost k + wsum (k + 1) m

theorem us_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) :
    ∀ m k, k + m = 181 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 90 → WalkInv s0 sig V k u →
      ∃ v, Steps verifyImage u (wsum k m) (wsum k m) v ∧ v.pc = pcU 153 ∧ WalkInv s0 sig V 181 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_walk_iter s0 hsp sig hsig V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 181 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, Steps.of_eq hs1 (by simp [wsum]) (by simp [wsum]), hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by simp [wsum]) (by simp [wsum]), hpc2, hinv2⟩

theorem wsum_walk : wsum 0 181 = 12988 := by decide +kernel

theorem us_walk (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (V : Nat) (u : MachineState) (hpc : u.pc = pcU 85) (hhd : HidigAt u V 176) (hsq : SqAt u V)
    (hct : CtrsAt u V) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 12993 12993 v ∧ v.pc = pcU 153 ∧
      (∀ k < 181, NarrAtVer v k (wireNode sig V k)) ∧ CtrsAt v V ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS85 usI85 (CodeAt.sub codeAt_us 85 5 (by decide)) u hpc trivial
  set u0 := usS85.res.st.toState u (usS85.res.pc.eval u + (pcU 85 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18, .x19, .x20] u u0 := SymState.regsPreserved usP85 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM85 u _
  have hu0pc : u0.pc = pcU 90 := by simp only [hu0, SymState.toState_pc, usS85.res, E.eval]; decide
  have hinv0 : WalkInv s0 sig V 0 u0 := by
    refine ⟨?_, ?_, ?_, ?_, fun j hj => by rw [getByte_congr hm0]; exact hhd j hj,
      fun l hl => by rw [getByte_congr hm0]; exact hsq l hl,
      fun l hl => by rw [hm0]; exact hct l hl, fun k hk => by omega,
      hfr.step hsp (c := [.x9, .x18, .x19, .x20]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS85.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS85.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS85.res, RegFile.get, E.eval] <;> decide
    · simp only [hu0, SymState.toState_getReg, usS85.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, _, _, _, _, _, _, hct1, hn1, hfr1⟩ :=
    us_walk_loop s0 hsp sig hsig V 181 0 rfl (by norm_num) u0 hu0pc hinv0
  rw [wsum_walk] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hn1, hct1, hfr1⟩

/-! ### Epilogue (`a0 = 0` or `1`, restore `ra` / `sp`, `ret`) -/

theorem spU_add16 (s0 : MachineState) : spU s0 + 16#64 = s0.getReg .x2 := by
  unfold spU; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `unpack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def unpackSigClob : List Reg :=
  [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

theorem us_epi (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hfr : UsFrame s0 u)
    (hpc : u.pc = pcU 156) :
    ∃ t, Steps verifyImage u 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = u.getReg .x10 ∧ t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧
      RegsPreserved usClob s0 t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have h16 := spU_toNat hsp
  have ⟨hal, hlo, hhi⟩ := hsp
  have hobl : usS156.res.obligs u := by
    simp only [Result.obligs, usS156.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc usS156 usI156 (CodeAt.sub codeAt_us 156 2 (by decide)) u hpc hobl
  set w := usS156.res.st.toState u (usS156.res.pc.eval u + (pcU 156 - 0x1000#64)) with hw
  have hr0 : RegsPreserved [.x1, .x2] u w := SymState.regsPreserved usP156 u _
  have hm0 : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil usM156 u _
  have hwpc : w.pc = pcU 158 := by simp only [hw, SymState.toState_pc, usS156.res, E.eval]; decide
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, usS156.res, RegFile.get, E.eval]; rw [hfr.sp, hfr.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by
    simp only [hw, SymState.toState_getReg, usS156.res, RegFile.get, E.eval, BinOp.eval]; rw [hfr.sp, spU_add16]
  have hret := Steps.of_ret codeAt_us 158 rfl w hwpc
  refine ⟨_, Steps.of_eq (hst0.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, fun a => by rw [MachineState.getMem_setPC, hm0]⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]
  · rw [MachineState.getReg_setPC, hr0 .x10 (by decide)]
  · rw [MachineState.getReg_setPC, hw1]
  · rw [MachineState.getReg_setPC, hw2]
  · intro r hr; rw [MachineState.getReg_setPC, hr0 r (by
      intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact hr (by decide))]
    exact hfr.regs r hr

theorem us_ret_ok (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 153)
    (hfr : UsFrame s0 u) :
    ∃ t, Steps verifyImage u 5 5 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧
      RegsPreserved usClob s0 t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst0 := symRun_reloc usS153 usI153 (CodeAt.sub codeAt_us 153 2 (by decide)) u hpc trivial
  set u0 := usS153.res.st.toState u (usS153.res.pc.eval u + (pcU 153 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP153 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM153 u _
  have hu0pc : u0.pc = pcU 156 := by simp only [hu0, SymState.toState_pc, usS153.res, E.eval]; decide
  obtain ⟨t, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u0
    (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) hu0pc
  refine ⟨t, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, ?_, hx1, hx2, hr1, fun a => (hm1 a).trans (hm0 a)⟩
  rw [hx10]; simp only [hu0, SymState.toState_getReg, usS153.res, RegFile.get, E.eval] <;> try rfl

theorem us_ret_fail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 155)
    (hfr : UsFrame s0 u) :
    ∃ t, Steps verifyImage u 4 4 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
      t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧
      RegsPreserved usClob s0 t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst0 := symRun_reloc usS155 usI155 (CodeAt.sub codeAt_us 155 1 (by decide)) u hpc trivial
  set u0 := usS155.res.st.toState u (usS155.res.pc.eval u + (pcU 155 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP155 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM155 u _
  have hu0pc : u0.pc = pcU 156 := by simp only [hu0, SymState.toState_pc, usS155.res, E.eval]; decide
  obtain ⟨t, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u0
    (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) hu0pc
  refine ⟨t, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, ?_, hx1, hx2, hr1, fun a => (hm1 a).trans (hm0 a)⟩
  rw [hx10]; simp only [hu0, SymState.toState_getReg, usS155.res, RegFile.get, E.eval] <;> try rfl

/-! ### `decodeSig` bridge -/

theorem extract0_toNat (sig : Bytes S_BYTES) : (sig.extractLsb' 0 1184).toNat = sig.toNat % 2 ^ 1184 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem decodeSig_big {sig : Bytes S_BYTES} (h : smallRadices.prod ≤ sig.toNat % 2 ^ 1184) : decodeSig sig = none := by
  unfold decodeSig; rw [extract0_toNat, FracCodec.decodeChecked_eq_none.mpr h]

theorem merkleSmallIdx_eq {i : Nat} (hi1 : 141 ≤ i) (hi2 : i < 181) :
    merkleSmallIdx (i - 141) = match narrCarryLayer i with | some l => 4 + l | none => 8 + hcount i := by
  have hall : (List.range 40).all (fun k =>
      decide (merkleSmallIdx k = match narrCarryLayer (141 + k) with | some l => 4 + l | none => 8 + hcount (141 + k))) = true := by
    decide +kernel
  have hk := of_decide_eq_true (List.all_eq_true.mp hall (i - 141) (List.mem_range.mpr (by omega)))
  simpa [show 141 + (i - 141) = i by omega] using hk

/-- A successful decode is exactly what `unpack_sig` computes: `SMALL` canonical, `NARR` holds `wireNode`
    in verify's `NarrSigAtVer` layout, and the counters are the low `SMALL` digits. -/
theorem decodeSig_wire {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.toNat % 2 ^ 1184 < smallRadices.prod ∧
    (∀ i < 181, narrNodeOf p i = wireNode sig (sig.toNat % 2 ^ 1184) i) ∧
    (∀ l : Fin D_LAYERS, p.ctrsHt l = ((sig.toNat % 2 ^ 1184) / ctrProd l.val) % htMaxCtr l.val) := by
  obtain ⟨ds, hds, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  rw [extract0_toNat] at hds
  set V := sig.toNat % 2 ^ 1184 with hV
  have hlt : V < smallRadices.prod := by
    by_contra hge
    rw [FracCodec.decodeChecked_eq_none.mpr (by omega)] at hds; cases hds
  have hdsE : ds = FracCodec.decode smallRadices V := by
    unfold FracCodec.decodeChecked at hds; rw [if_pos hlt] at hds; exact (Option.some.inj hds).symm
  subst hdsE
  refine ⟨hlt, ?_, ?_⟩
  · intro i hi
    unfold wireNode
    by_cases h12 : i < 12
    · rw [if_pos h12]
      have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by unfold narrNodeOf; rw [dif_pos h12]
      rw [e, hs1]
      show slotOfParts (sig.extractLsb' (1184 + 121 * i) 121) ((FracCodec.decode smallRadices V).getD (8 + i) 0) = _
      rw [decode_small_hi V (by omega)]
      unfold wirePos; rw [if_pos (by omega)]
    · by_cases hR : i = 12
      · subst hR
        rw [if_neg h12, if_pos rfl, show narrNodeOf p 12 = p.r.setWidth 129 from narrNodeOf_R p, hr]
      · rw [if_neg h12, if_neg hR]
        by_cases h141 : i < 141
        · rw [if_pos h141]
          have hw : wirePos i = 2730 + 122 * (i - 13) := by unfold wirePos; rw [if_neg (by omega), if_pos h141]
          have e : narrNodeOf p i = p.chains ⟨i - 13, by unfold CHAIN_SLOTS; omega⟩ := by
            unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_pos h141]
          rw [e, hch]
          show chainOfParts (sig.extractLsb' (2730 + 122 * (i - 13)) 122)
            ((FracCodec.decode smallRadices V).getD (20 + (i - 13)) 0) = _
          rw [show 20 + (i - 13) = 8 + (i - 1) by omega, decode_small_hi V (by omega), hw]
        · rw [if_neg h141]
          have hw : wirePos i = merkleBitOff (i - 141) := by unfold wirePos; rw [if_neg (by omega), if_neg h141]
          have e : narrNodeOf p i = p.merkle ⟨i - 141, by unfold MERKLE_SLOTS; omega⟩ := by
            unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_neg h141, dif_pos hi]
          have hidx := merkleSmallIdx_eq (by omega) hi
          rw [e, hmk, hidx]
          cases hcL : narrCarryLayer i with
          | some l =>
            have hl : l < 4 := by
              unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL
              unfold merkleCarryLayer at hcL; split at hcL <;> (try cases hcL) <;> omega
            have hmc : merkleCarryLayer (i - 141) = some l := by
              unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL; exact hcL
            have hrb : merkleRawBits (i - 141) = htCarryRawBits l := by unfold merkleRawBits; rw [hmc]
            dsimp only
            rw [decode_small_sq V hl, hw, hrb]
          | none =>
            have hmc : merkleCarryLayer (i - 141) = none := by
              unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL; exact hcL
            have hrb : merkleRawBits (i - 141) = 121 := by unfold merkleRawBits; rw [hmc]; rfl
            have hhc : hcount i < 176 := by
              have h144 : i ≠ 144 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
              have h153 : i ≠ 153 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
              have h162 : i ≠ 162 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
              have h172 : i ≠ 172 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
              unfold hcount; split_ifs <;> omega
            dsimp only
            rw [decode_small_hi V hhc, hw, hrb]
  · intro l
    rw [hc l, decode_small_lo V (by have := l.isLt; unfold D_LAYERS at this; omega)]

/-! ### `unpack_sig` ↔ `decodeSig` -/

/-- Steps / cycles of `unpack_sig` on the accept path (reject path `SMALL ≥ ∏`: `18,922 / 31,168`). -/
def US_STEPS : Nat := 31916
def US_CYCLES : Nat := 44162

set_option maxHeartbeats 400000 in
/-- **`unpack_sig` spec** (verify image, called with `ra` and an `SpOK` stack): with the signature bits at
    `SIG = 80` and `HT_PARAMS` initialised, `unpack_sig` returns to `ra` with `a0 = 1` iff `decodeSig sig = none`;
    on `decodeSig sig = some p` it returns `a0 = 0`, `NarrSigAtVer t p` and `CTRS[1 + l] = p.ctrsHt l`, in
    exactly `31,916` steps / `44,162` cycles (always `≤`). -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = Machine.AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧ NarrSigAtVer t p ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) := by
  set V := sig.toNat % 2 ^ 1184 with hV
  have hregs : ∀ t : MachineState, t.getReg .x1 = s.getReg .x1 → t.getReg .x2 = s.getReg .x2 →
      RegsPreserved usClob s t → RegsPreserved unpackSigClob s t := by
    intro t h1 h2 hr r hr'
    by_cases e1 : r = .x1
    · subst e1; exact h1
    · by_cases e2 : r = .x2
      · subst e2; exact h2
      · exact hr r (by simp only [usClob, unpackSigClob, List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
                       tauto)
  have hmemF : ∀ u v : MachineState, UsFrame s u → (∀ a, v.getMem a = u.getMem a) →
      MemEqOutside (usMem (s.getReg .x2)) s v := fun u v hf hm a ha => (hm a).trans (hf.mem a ha)
  obtain ⟨t1, hs1, hpc1, h9, hl1, hfr1⟩ := us_p1 s (by rw [hpc]; decide) sig hsig hsp
  have hV1184 : V < 2 ^ 1184 := Nat.mod_lt _ (by positivity)
  have hinv2 : CtrInv s V 0 t1 := by
    refine ⟨h9, ⟨limbsOfNat 38 V, limbsOfNat_length 38 V, limbsOfNat_ok 38 V, hl1, ?_⟩, fun k hk => by omega, hfr1⟩
    rw [limbsOfNat_ofLimbs, Nat.mod_eq_of_lt (lt_trans hV1184 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]
    simp [ctrProd]
  obtain ⟨t2, hs2, hpc2, hinv2'⟩ := us_ctr_loop s hsp ht V 4 0 rfl (by norm_num) t1 hpc1 hinv2
  obtain ⟨t2b, hs2b, hpc2b, hls2b, hsq2b, hct2b, hfr2b⟩ := us_sq s hsp V t2 hpc2 hinv2'
  obtain ⟨t5, hs5, hpc5, ⟨ls5, hlen5, hok5, hla5, hval5⟩, hhd5, hsq5, hct5, hfr5⟩ :=
    us_chunks s hsp V t2b hpc2b hls2b hsq2b hct2b hfr2b
  obtain ⟨t6, hs6, hpc6, hm6, hr6, hfr6⟩ := us_zq s hsp ls5 hlen5 t5 hpc5 hla5 hfr5
  have hzero : FracCodec.ofLimbs ls5 = 0 ↔ V < smallRadices.prod := by
    rw [hval5, Nat.div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exfalso; have := FracCodec.prod_pos smallRadices_pos; omega
      · exact h
    · intro h; exact Or.inr h
  by_cases hz : FracCodec.ofLimbs ls5 = 0
  · rw [if_pos hz] at hpc6
    obtain ⟨t7, hs7, hpc7, hn7, hct7, hfr7⟩ := us_walk s hsp sig hsig V t6 hpc6
      (fun j hj => by rw [getByte_congr hm6]; exact hhd5 j hj)
      (fun l hl => by rw [getByte_congr hm6]; exact hsq5 l hl)
      (fun l hl => by rw [hm6]; exact hct5 l hl) hfr6
    obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_ok s hsp t7 hpc7 hfr7
    have hlt := hzero.mp hz
    have hall := (((((hs1.trans hs2).trans hs2b).trans hs5).trans hs6).trans hs7).trans hs8
    refine ⟨t, US_STEPS, US_CYCLES, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hpc8, hregs t hx1 hx2 hr8,
      hmemF t7 t hfr7 hm8, ?_, ?_⟩
    · intro hnone
      exfalso
      unfold decodeSig at hnone
      rw [extract0_toNat, ← hV] at hnone
      cases hd : FracCodec.decodeChecked smallRadices V with
      | none => have := FracCodec.decodeChecked_eq_none.mp hd; omega
      | some ds => rw [hd] at hnone; simp at hnone
    · intro p hp
      obtain ⟨_, hwire, hctrs⟩ := decodeSig_wire hp
      refine ⟨rfl, rfl, hx10, fun i hi => ?_, fun l => ?_⟩
      · rw [hwire i (by unfold N_NARR at hi; omega)]
        have hnv := hn7 i (by unfold N_NARR at hi; omega)
        unfold NarrAtVer at hnv ⊢
        cases hcl : narrCarryLayer i with
        | some l => rw [hcl] at hnv; exact ⟨by rw [hm8, hnv.1], by rw [hm8, hnv.2.1], by rw [hm8, hnv.2.2]⟩
        | none => rw [hcl] at hnv; exact ⟨by rw [hm8, hnv.1], by rw [hm8, hnv.2.1], by rw [hm8, hnv.2.2]⟩
      · rw [hm8, hct7 l.val (by have := l.isLt; unfold D_LAYERS at this; omega), hctrs l]
  · rw [if_neg hz] at hpc6
    obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_fail s hsp t6 hpc6 hfr6
    have hnone : decodeSig sig = none := decodeSig_big (by have := mt hzero.mpr hz; omega)
    have hall := ((((hs1.trans hs2).trans hs2b).trans hs5).trans hs6).trans hs8
    refine ⟨t, 18922, 31168, Steps.of_eq hall rfl rfl, by unfold US_STEPS; norm_num, by unfold US_CYCLES; norm_num,
      hpc8, hregs t hx1 hx2 hr8, hmemF t6 t hfr6 hm8, fun _ => hx10, ?_⟩
    intro p hp; rw [hnone] at hp; cases hp

/-- `unpackSig_spec` from the loader's byte view of the signature (`SigBytesAt`). -/
theorem unpackSig_spec_bytes (s : MachineState) (hpc : s.pc = Machine.AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBytesAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧ NarrSigAtVer t p ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) :=
  unpackSig_spec s hpc sig (SigBitsAt.of_bytes hsig) ht hsp

end ShrincsGolfCandidate.Bgs4.CarryMachine.SigUnpack
