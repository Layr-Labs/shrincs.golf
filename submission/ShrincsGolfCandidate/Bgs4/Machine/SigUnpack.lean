import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,888 B` (`Wave 9B Tier 1B`) `unpack_sig` ↔ `Scheme.decodeSig` (`SigUnpack.lean`)

`unpackSig_spec` / `unpackSig_spec_bytes`: verify's `unpack_sig` (`187` insns at `VR_PC_unpack_sig`):
0. Checks pad bit `23103 == 0` (MSB of `SIG + 2887 = 2967`), rejecting nonzero pad bit in `11` steps/cycles.
1. Copies `37` `UInt32` limbs from `SIG = 80` into `LIMBS = 0x4800` and zeroes limb `37`.
2. Unpacks `4` HT counters (`divmod_limbs` with `n = 37`) into `CTRS[1..4]`.
3. Unpacks `sq0, sq1` (`1396*1396`) and `sq2, sq3, sq38` (`22*22*27`) as `5 × u16` (`sh`) at `CARRY_SQ = 0x49c0`.
4. Unpacks `12` step-1 hi digits (`3 × 137^4`, `n = 37`) into `HIDIG[0..11]`.
5. Shrinks limbs `37 → 31 → 22 → 12` via `check_zero_limbs` + `unpack_66_5_stage` (`10 + 10 + 12` chunks of `66^5`
   = `160` base-66 digits), unpacks final `3` base-66 digits (`66^3`, `n = 12`), and checks final quotient `= 0`
   via `check_zero_limbs(0, 12)` — rejecting nonzero dropped limbs or nonzero final quotient (`V ≥ ∏ radices`).
6. Walks all `181` wire nodes from bit `1184`, writing `NarrSigAtVer` into `NARR` (reading `u16` `sq` via `lhu`
   for the `5` carried slots `144, 153, 162, 172, 180`).
Accept path: `US_STEPS = 24,771`, `US_CYCLES = 31,953` (`≤ 34,000`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigUnpack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 10000

def usLit : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x000012b7#32, 0xb9728293#32, 0x0002c303#32,
  0x00735313#32, 0x2c031263#32, 0x05000293#32, 0x00005337#32, 0x80030313#32,
  0x02500393#32, 0x0002ee03#32, 0x01c32023#32, 0x00428293#32, 0x00430313#32,
  0xfff38393#32, 0xfe0396e3#32, 0x00032023#32, 0x02500593#32, 0x00000493#32,
  0x00749293#32, 0x00003337#32, 0xc0030313#32, 0x006282b3#32, 0x0402b503#32,
  0xed5ff0ef#32, 0x00349293#32, 0x00001337#32, 0x35830313#32, 0x006282b3#32,
  0x00a2b023#32, 0x00148493#32, 0x00400293#32, 0xfc54c6e3#32, 0x001dc537#32,
  0xc9050513#32, 0xea9ff0ef#32, 0x000054b7#32, 0x9c048493#32, 0x57400293#32,
  0x02557333#32, 0x00649023#32, 0x02555533#32, 0x00a49123#32, 0x00003537#32,
  0x30c50513#32, 0xe81ff0ef#32, 0x01600293#32, 0x02557333#32, 0x00649223#32,
  0x02555533#32, 0x02557333#32, 0x00649323#32, 0x02555533#32, 0x00a49423#32,
  0x000054b7#32, 0x90048493#32, 0x00300913#32, 0x14ff5537#32, 0xba150513#32,
  0xe49ff0ef#32, 0x08900293#32, 0x00400393#32, 0x02557333#32, 0x00648023#32,
  0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32,
  0xfc0918e3#32, 0x01f00513#32, 0x00600593#32, 0xe5dff0ef#32, 0x1a051a63#32,
  0x00a00513#32, 0x01f00593#32, 0xe79ff0ef#32, 0x01600513#32, 0x00900593#32,
  0xe41ff0ef#32, 0x18051c63#32, 0x00a00513#32, 0x01600593#32, 0xe5dff0ef#32,
  0x00c00513#32, 0x00a00593#32, 0xe25ff0ef#32, 0x16051e63#32, 0x00c00513#32,
  0x00c00593#32, 0xe41ff0ef#32, 0x00046537#32, 0x30850513#32, 0x00c00593#32,
  0xdbdff0ef#32, 0x04200293#32, 0x00300393#32, 0x02557333#32, 0x00648023#32,
  0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0x00000513#32,
  0x00c00593#32, 0xdd9ff0ef#32, 0x12051863#32, 0x00000493#32, 0x4a000913#32,
  0x000059b7#32, 0x90098993#32, 0x0b500a13#32, 0x00090513#32, 0x04000593#32,
  0xd31ff0ef#32, 0x00060713#32, 0x00c00293#32, 0x0c548a63#32, 0x09000293#32,
  0x06548463#32, 0x09900293#32, 0x06548663#32, 0x0a200293#32, 0x06548863#32,
  0x0ac00293#32, 0x06548a63#32, 0x0b400293#32, 0x06548c63#32, 0x08d4b293#32,
  0x00d4b313#32, 0x03928a93#32, 0x406a8ab3#32, 0x04090513#32, 0x000a8593#32,
  0xce1ff0ef#32, 0x0009c283#32, 0x00198993#32, 0x01529333#32, 0x006667b3#32,
  0x04000393#32, 0x415383b3#32, 0x0072d833#32, 0x01590933#32, 0x04090913#32,
  0x0800006f#32, 0x00000293#32, 0x02500a93#32, 0x0300006f#32, 0x00200293#32,
  0x02500a93#32, 0x0240006f#32, 0x00400293#32, 0x02b00a93#32, 0x0180006f#32,
  0x00600293#32, 0x02b00a93#32, 0x00c0006f#32, 0x00800293#32, 0x02a00a93#32,
  0x00005337#32, 0x9c030313#32, 0x00530333#32, 0x00035803#32, 0x04090513#32,
  0x000a8593#32, 0xc65ff0ef#32, 0x00060793#32, 0x01590933#32, 0x04090913#32,
  0x01c0006f#32, 0x04090513#32, 0x01e00593#32, 0xc49ff0ef#32, 0x00060793#32,
  0x00000813#32, 0x05e90913#32, 0x00048513#32, 0x9b5ff0ef#32, 0x00148493#32,
  0xef44cae3#32, 0x00000513#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32,
  0x01010113#32, 0x00008067#32]

def usB0 : List (BitVec 32) := (usLit.drop 0).take 4
shrincs_block usS0 := symRun {} usB0 0x1000#64 8
theorem usI0 : allPcIndep usB0 = true := rfl
theorem usP0 : regFilePreserved [.x2, .x5] usS0.res.st.regs = true := rfl
def usB5 : List (BitVec 32) := (usLit.drop 5).take 2
shrincs_block usS5 := symRun {} usB5 0x1000#64 6
theorem usI5 : allPcIndep usB5 = true := rfl
theorem usP5 : regFilePreserved [.x6] usS5.res.st.regs = true := rfl
theorem usM5 : usS5.res.st.mem = [] := rfl
def usB7 : List (BitVec 32) := (usLit.drop 7).take 4
shrincs_block usS7 := symRun {} usB7 0x1000#64 8
theorem usI7 : allPcIndep usB7 = true := rfl
theorem usP7 : regFilePreserved [.x5, .x6, .x7] usS7.res.st.regs = true := rfl
theorem usM7 : usS7.res.st.mem = [] := rfl
def usB13 : List (BitVec 32) := (usLit.drop 13).take 4
shrincs_block usS13 := symRun {} usB13 0x1000#64 8
theorem usI13 : allPcIndep usB13 = true := rfl
theorem usP13 : regFilePreserved [.x5, .x6, .x7] usS13.res.st.regs = true := rfl
theorem usM13 : usS13.res.st.mem = [] := rfl
def usB18 : List (BitVec 32) := (usLit.drop 18).take 2
shrincs_block usS18 := symRun {} usB18 0x1000#64 6
theorem usI18 : allPcIndep usB18 = true := rfl
theorem usP18 : regFilePreserved [.x9, .x11] usS18.res.st.regs = true := rfl
theorem usM18 : usS18.res.st.mem = [] := rfl
def usB20 : List (BitVec 32) := (usLit.drop 20).take 5
shrincs_block usS20 := symRun {} usB20 0x1000#64 9
theorem usI20 : allPcIndep usB20 = true := rfl
theorem usP20 : regFilePreserved [.x5, .x6, .x10] usS20.res.st.regs = true := rfl
theorem usM20 : usS20.res.st.mem = [] := rfl
def usB26 : List (BitVec 32) := (usLit.drop 26).take 8
shrincs_block usS26 := symRun {} usB26 0x1000#64 12
theorem usI26 : allPcIndep usB26 = true := rfl
theorem usP26 : regFilePreserved [.x5, .x6, .x9] usS26.res.st.regs = true := rfl
def usB34 : List (BitVec 32) := (usLit.drop 34).take 2
shrincs_block usS34 := symRun {} usB34 0x1000#64 6
theorem usI34 : allPcIndep usB34 = true := rfl
theorem usP34 : regFilePreserved [.x10] usS34.res.st.regs = true := rfl
theorem usM34 : usS34.res.st.mem = [] := rfl
def usB37 : List (BitVec 32) := (usLit.drop 37).take 4
shrincs_block usS37 := symRun {} usB37 0x1000#64 8
theorem usI37 : allPcIndep usB37 = true := rfl
theorem usP37 : regFilePreserved [.x5, .x6, .x9] usS37.res.st.regs = true := rfl
theorem usM37 : usS37.res.st.mem = [] := rfl
def usB42 : List (BitVec 32) := (usLit.drop 42).take 1
shrincs_block usS42 := symRun {} usB42 0x1000#64 5
theorem usI42 : allPcIndep usB42 = true := rfl
theorem usP42 : regFilePreserved [.x10] usS42.res.st.regs = true := rfl
theorem usM42 : usS42.res.st.mem = [] := rfl
def usB44 : List (BitVec 32) := (usLit.drop 44).take 2
shrincs_block usS44 := symRun {} usB44 0x1000#64 6
theorem usI44 : allPcIndep usB44 = true := rfl
theorem usP44 : regFilePreserved [.x10] usS44.res.st.regs = true := rfl
theorem usM44 : usS44.res.st.mem = [] := rfl
def usB47 : List (BitVec 32) := (usLit.drop 47).take 2
shrincs_block usS47 := symRun {} usB47 0x1000#64 6
theorem usI47 : allPcIndep usB47 = true := rfl
theorem usP47 : regFilePreserved [.x5, .x6] usS47.res.st.regs = true := rfl
theorem usM47 : usS47.res.st.mem = [] := rfl
def usB50 : List (BitVec 32) := (usLit.drop 50).take 2
shrincs_block usS50 := symRun {} usB50 0x1000#64 6
theorem usI50 : allPcIndep usB50 = true := rfl
theorem usP50 : regFilePreserved [.x6, .x10] usS50.res.st.regs = true := rfl
theorem usM50 : usS50.res.st.mem = [] := rfl
def usB53 : List (BitVec 32) := (usLit.drop 53).take 1
shrincs_block usS53 := symRun {} usB53 0x1000#64 5
theorem usI53 : allPcIndep usB53 = true := rfl
theorem usP53 : regFilePreserved [.x10] usS53.res.st.regs = true := rfl
theorem usM53 : usS53.res.st.mem = [] := rfl
def usB55 : List (BitVec 32) := (usLit.drop 55).take 3
shrincs_block usS55 := symRun {} usB55 0x1000#64 7
theorem usI55 : allPcIndep usB55 = true := rfl
theorem usP55 : regFilePreserved [.x9, .x18] usS55.res.st.regs = true := rfl
theorem usM55 : usS55.res.st.mem = [] := rfl
def usB58 : List (BitVec 32) := (usLit.drop 58).take 2
shrincs_block usS58 := symRun {} usB58 0x1000#64 6
theorem usI58 : allPcIndep usB58 = true := rfl
theorem usP58 : regFilePreserved [.x10] usS58.res.st.regs = true := rfl
theorem usM58 : usS58.res.st.mem = [] := rfl
def usB61 : List (BitVec 32) := (usLit.drop 61).take 2
shrincs_block usS61 := symRun {} usB61 0x1000#64 6
theorem usI61 : allPcIndep usB61 = true := rfl
theorem usP61 : regFilePreserved [.x5, .x7] usS61.res.st.regs = true := rfl
theorem usM61 : usS61.res.st.mem = [] := rfl
def usB63 : List (BitVec 32) := (usLit.drop 63).take 1
shrincs_block usS63 := symRun {} usB63 0x1000#64 5
theorem usI63 : allPcIndep usB63 = true := rfl
theorem usP63 : regFilePreserved [.x6] usS63.res.st.regs = true := rfl
theorem usM63 : usS63.res.st.mem = [] := rfl
def usB65 : List (BitVec 32) := (usLit.drop 65).take 4
shrincs_block usS65 := symRun {} usB65 0x1000#64 8
theorem usI65 : allPcIndep usB65 = true := rfl
theorem usP65 : regFilePreserved [.x7, .x9, .x10] usS65.res.st.regs = true := rfl
theorem usM65 : usS65.res.st.mem = [] := rfl
def usB69 : List (BitVec 32) := (usLit.drop 69).take 2
shrincs_block usS69 := symRun {} usB69 0x1000#64 6
theorem usI69 : allPcIndep usB69 = true := rfl
theorem usP69 : regFilePreserved [.x18] usS69.res.st.regs = true := rfl
theorem usM69 : usS69.res.st.mem = [] := rfl
def usB71 : List (BitVec 32) := (usLit.drop 71).take 2
shrincs_block usS71 := symRun {} usB71 0x1000#64 6
theorem usI71 : allPcIndep usB71 = true := rfl
theorem usP71 : regFilePreserved [.x10, .x11] usS71.res.st.regs = true := rfl
theorem usM71 : usS71.res.st.mem = [] := rfl
def usB74 : List (BitVec 32) := (usLit.drop 74).take 1
shrincs_block usS74 := symRun {} usB74 0x1000#64 5
theorem usI74 : allPcIndep usB74 = true := rfl
theorem usP74 : regFilePreserved [] usS74.res.st.regs = true := rfl
theorem usM74 : usS74.res.st.mem = [] := rfl
def usB75 : List (BitVec 32) := (usLit.drop 75).take 2
shrincs_block usS75 := symRun {} usB75 0x1000#64 6
theorem usI75 : allPcIndep usB75 = true := rfl
theorem usP75 : regFilePreserved [.x10, .x11] usS75.res.st.regs = true := rfl
theorem usM75 : usS75.res.st.mem = [] := rfl
def usB78 : List (BitVec 32) := (usLit.drop 78).take 2
shrincs_block usS78 := symRun {} usB78 0x1000#64 6
theorem usI78 : allPcIndep usB78 = true := rfl
theorem usP78 : regFilePreserved [.x10, .x11] usS78.res.st.regs = true := rfl
theorem usM78 : usS78.res.st.mem = [] := rfl
def usB81 : List (BitVec 32) := (usLit.drop 81).take 1
shrincs_block usS81 := symRun {} usB81 0x1000#64 5
theorem usI81 : allPcIndep usB81 = true := rfl
theorem usP81 : regFilePreserved [] usS81.res.st.regs = true := rfl
theorem usM81 : usS81.res.st.mem = [] := rfl
def usB82 : List (BitVec 32) := (usLit.drop 82).take 2
shrincs_block usS82 := symRun {} usB82 0x1000#64 6
theorem usI82 : allPcIndep usB82 = true := rfl
theorem usP82 : regFilePreserved [.x10, .x11] usS82.res.st.regs = true := rfl
theorem usM82 : usS82.res.st.mem = [] := rfl
def usB85 : List (BitVec 32) := (usLit.drop 85).take 2
shrincs_block usS85 := symRun {} usB85 0x1000#64 6
theorem usI85 : allPcIndep usB85 = true := rfl
theorem usP85 : regFilePreserved [.x10, .x11] usS85.res.st.regs = true := rfl
theorem usM85 : usS85.res.st.mem = [] := rfl
def usB88 : List (BitVec 32) := (usLit.drop 88).take 1
shrincs_block usS88 := symRun {} usB88 0x1000#64 5
theorem usI88 : allPcIndep usB88 = true := rfl
theorem usP88 : regFilePreserved [] usS88.res.st.regs = true := rfl
theorem usM88 : usS88.res.st.mem = [] := rfl
def usB89 : List (BitVec 32) := (usLit.drop 89).take 2
shrincs_block usS89 := symRun {} usB89 0x1000#64 6
theorem usI89 : allPcIndep usB89 = true := rfl
theorem usP89 : regFilePreserved [.x10, .x11] usS89.res.st.regs = true := rfl
theorem usM89 : usS89.res.st.mem = [] := rfl
def usB92 : List (BitVec 32) := (usLit.drop 92).take 3
shrincs_block usS92 := symRun {} usB92 0x1000#64 7
theorem usI92 : allPcIndep usB92 = true := rfl
theorem usP92 : regFilePreserved [.x10, .x11] usS92.res.st.regs = true := rfl
theorem usM92 : usS92.res.st.mem = [] := rfl
def usB96 : List (BitVec 32) := (usLit.drop 96).take 2
shrincs_block usS96 := symRun {} usB96 0x1000#64 6
theorem usI96 : allPcIndep usB96 = true := rfl
theorem usP96 : regFilePreserved [.x5, .x7] usS96.res.st.regs = true := rfl
theorem usM96 : usS96.res.st.mem = [] := rfl
def usB98 : List (BitVec 32) := (usLit.drop 98).take 1
shrincs_block usS98 := symRun {} usB98 0x1000#64 5
theorem usI98 : allPcIndep usB98 = true := rfl
theorem usP98 : regFilePreserved [.x6] usS98.res.st.regs = true := rfl
theorem usM98 : usS98.res.st.mem = [] := rfl
def usB100 : List (BitVec 32) := (usLit.drop 100).take 4
shrincs_block usS100 := symRun {} usB100 0x1000#64 8
theorem usI100 : allPcIndep usB100 = true := rfl
theorem usP100 : regFilePreserved [.x7, .x9, .x10] usS100.res.st.regs = true := rfl
theorem usM100 : usS100.res.st.mem = [] := rfl
def usB104 : List (BitVec 32) := (usLit.drop 104).take 2
shrincs_block usS104 := symRun {} usB104 0x1000#64 6
theorem usI104 : allPcIndep usB104 = true := rfl
theorem usP104 : regFilePreserved [.x10, .x11] usS104.res.st.regs = true := rfl
theorem usM104 : usS104.res.st.mem = [] := rfl
def usB107 : List (BitVec 32) := (usLit.drop 107).take 1
shrincs_block usS107 := symRun {} usB107 0x1000#64 5
theorem usI107 : allPcIndep usB107 = true := rfl
theorem usP107 : regFilePreserved [] usS107.res.st.regs = true := rfl
theorem usM107 : usS107.res.st.mem = [] := rfl
def usB108 : List (BitVec 32) := (usLit.drop 108).take 5
shrincs_block usS108 := symRun {} usB108 0x1000#64 9
theorem usI108 : allPcIndep usB108 = true := rfl
theorem usP108 : regFilePreserved [.x9, .x18, .x19, .x20] usS108.res.st.regs = true := rfl
theorem usM108 : usS108.res.st.mem = [] := rfl
def usB113 : List (BitVec 32) := (usLit.drop 113).take 2
shrincs_block usS113 := symRun {} usB113 0x1000#64 6
theorem usI113 : allPcIndep usB113 = true := rfl
theorem usP113 : regFilePreserved [.x10, .x11] usS113.res.st.regs = true := rfl
theorem usM113 : usS113.res.st.mem = [] := rfl
def usB116 : List (BitVec 32) := (usLit.drop 116).take 1
shrincs_block usS116 := symRun {} usB116 0x1000#64 5
theorem usI116 : allPcIndep usB116 = true := rfl
theorem usP116 : regFilePreserved [.x14] usS116.res.st.regs = true := rfl
theorem usM116 : usS116.res.st.mem = [] := rfl
def usB117 : List (BitVec 32) := (usLit.drop 117).take 2
shrincs_block usS117 := symRun {} usB117 0x1000#64 6
theorem usI117 : allPcIndep usB117 = true := rfl
theorem usP117 : regFilePreserved [.x5] usS117.res.st.regs = true := rfl
theorem usM117 : usS117.res.st.mem = [] := rfl
def usB119 : List (BitVec 32) := (usLit.drop 119).take 2
shrincs_block usS119 := symRun {} usB119 0x1000#64 6
theorem usI119 : allPcIndep usB119 = true := rfl
theorem usP119 : regFilePreserved [.x5] usS119.res.st.regs = true := rfl
theorem usM119 : usS119.res.st.mem = [] := rfl
def usB121 : List (BitVec 32) := (usLit.drop 121).take 2
shrincs_block usS121 := symRun {} usB121 0x1000#64 6
theorem usI121 : allPcIndep usB121 = true := rfl
theorem usP121 : regFilePreserved [.x5] usS121.res.st.regs = true := rfl
theorem usM121 : usS121.res.st.mem = [] := rfl
def usB123 : List (BitVec 32) := (usLit.drop 123).take 2
shrincs_block usS123 := symRun {} usB123 0x1000#64 6
theorem usI123 : allPcIndep usB123 = true := rfl
theorem usP123 : regFilePreserved [.x5] usS123.res.st.regs = true := rfl
theorem usM123 : usS123.res.st.mem = [] := rfl
def usB125 : List (BitVec 32) := (usLit.drop 125).take 2
shrincs_block usS125 := symRun {} usB125 0x1000#64 6
theorem usI125 : allPcIndep usB125 = true := rfl
theorem usP125 : regFilePreserved [.x5] usS125.res.st.regs = true := rfl
theorem usM125 : usS125.res.st.mem = [] := rfl
def usB127 : List (BitVec 32) := (usLit.drop 127).take 2
shrincs_block usS127 := symRun {} usB127 0x1000#64 6
theorem usI127 : allPcIndep usB127 = true := rfl
theorem usP127 : regFilePreserved [.x5] usS127.res.st.regs = true := rfl
theorem usM127 : usS127.res.st.mem = [] := rfl
def usB129 : List (BitVec 32) := (usLit.drop 129).take 6
shrincs_block usS129 := symRun {} usB129 0x1000#64 10
theorem usI129 : allPcIndep usB129 = true := rfl
theorem usP129 : regFilePreserved [.x5, .x6, .x10, .x11, .x21] usS129.res.st.regs = true := rfl
theorem usM129 : usS129.res.st.mem = [] := rfl
def usB137 : List (BitVec 32) := (usLit.drop 137).take 9
shrincs_block usS137 := symRun {} usB137 0x1000#64 13
theorem usI137 : allPcIndep usB137 = true := rfl
theorem usP137 : regFilePreserved [.x6, .x7, .x15, .x16, .x18, .x19] usS137.res.st.regs = true := rfl
theorem usM137 : usS137.res.st.mem = [] := rfl
def usB146 : List (BitVec 32) := (usLit.drop 146).take 3
shrincs_block usS146 := symRun {} usB146 0x1000#64 7
theorem usI146 : allPcIndep usB146 = true := rfl
theorem usP146 : regFilePreserved [.x5, .x21] usS146.res.st.regs = true := rfl
theorem usM146 : usS146.res.st.mem = [] := rfl
def usB149 : List (BitVec 32) := (usLit.drop 149).take 3
shrincs_block usS149 := symRun {} usB149 0x1000#64 7
theorem usI149 : allPcIndep usB149 = true := rfl
theorem usP149 : regFilePreserved [.x5, .x21] usS149.res.st.regs = true := rfl
theorem usM149 : usS149.res.st.mem = [] := rfl
def usB152 : List (BitVec 32) := (usLit.drop 152).take 3
shrincs_block usS152 := symRun {} usB152 0x1000#64 7
theorem usI152 : allPcIndep usB152 = true := rfl
theorem usP152 : regFilePreserved [.x5, .x21] usS152.res.st.regs = true := rfl
theorem usM152 : usS152.res.st.mem = [] := rfl
def usB155 : List (BitVec 32) := (usLit.drop 155).take 3
shrincs_block usS155 := symRun {} usB155 0x1000#64 7
theorem usI155 : allPcIndep usB155 = true := rfl
theorem usP155 : regFilePreserved [.x5, .x21] usS155.res.st.regs = true := rfl
theorem usM155 : usS155.res.st.mem = [] := rfl
def usB158 : List (BitVec 32) := (usLit.drop 158).take 2
shrincs_block usS158 := symRun {} usB158 0x1000#64 6
theorem usI158 : allPcIndep usB158 = true := rfl
theorem usP158 : regFilePreserved [.x5, .x21] usS158.res.st.regs = true := rfl
theorem usM158 : usS158.res.st.mem = [] := rfl
def usB160 : List (BitVec 32) := (usLit.drop 160).take 3
shrincs_block usS160 := symRun {} usB160 0x1000#64 7
theorem usI160 : allPcIndep usB160 = true := rfl
theorem usP160 : regFilePreserved [.x6] usS160.res.st.regs = true := rfl
theorem usM160 : usS160.res.st.mem = [] := rfl
def usB164 : List (BitVec 32) := (usLit.drop 164).take 2
shrincs_block usS164 := symRun {} usB164 0x1000#64 6
theorem usI164 : allPcIndep usB164 = true := rfl
theorem usP164 : regFilePreserved [.x10, .x11] usS164.res.st.regs = true := rfl
theorem usM164 : usS164.res.st.mem = [] := rfl
def usB167 : List (BitVec 32) := (usLit.drop 167).take 4
shrincs_block usS167 := symRun {} usB167 0x1000#64 8
theorem usI167 : allPcIndep usB167 = true := rfl
theorem usP167 : regFilePreserved [.x15, .x18] usS167.res.st.regs = true := rfl
theorem usM167 : usS167.res.st.mem = [] := rfl
def usB171 : List (BitVec 32) := (usLit.drop 171).take 2
shrincs_block usS171 := symRun {} usB171 0x1000#64 6
theorem usI171 : allPcIndep usB171 = true := rfl
theorem usP171 : regFilePreserved [.x10, .x11] usS171.res.st.regs = true := rfl
theorem usM171 : usS171.res.st.mem = [] := rfl
def usB174 : List (BitVec 32) := (usLit.drop 174).take 3
shrincs_block usS174 := symRun {} usB174 0x1000#64 7
theorem usI174 : allPcIndep usB174 = true := rfl
theorem usP174 : regFilePreserved [.x15, .x16, .x18] usS174.res.st.regs = true := rfl
theorem usM174 : usS174.res.st.mem = [] := rfl
def usB177 : List (BitVec 32) := (usLit.drop 177).take 1
shrincs_block usS177 := symRun {} usB177 0x1000#64 5
theorem usI177 : allPcIndep usB177 = true := rfl
theorem usP177 : regFilePreserved [.x10] usS177.res.st.regs = true := rfl
theorem usM177 : usS177.res.st.mem = [] := rfl
def usB179 : List (BitVec 32) := (usLit.drop 179).take 2
shrincs_block usS179 := symRun {} usB179 0x1000#64 6
theorem usI179 : allPcIndep usB179 = true := rfl
theorem usP179 : regFilePreserved [.x9] usS179.res.st.regs = true := rfl
theorem usM179 : usS179.res.st.mem = [] := rfl
def usB181 : List (BitVec 32) := (usLit.drop 181).take 2
shrincs_block usS181 := symRun {} usB181 0x1000#64 6
theorem usI181 : allPcIndep usB181 = true := rfl
theorem usP181 : regFilePreserved [.x10] usS181.res.st.regs = true := rfl
theorem usM181 : usS181.res.st.mem = [] := rfl
def usB183 : List (BitVec 32) := (usLit.drop 183).take 1
shrincs_block usS183 := symRun {} usB183 0x1000#64 5
theorem usI183 : allPcIndep usB183 = true := rfl
theorem usP183 : regFilePreserved [.x10] usS183.res.st.regs = true := rfl
theorem usM183 : usS183.res.st.mem = [] := rfl
def usB184 : List (BitVec 32) := (usLit.drop 184).take 2
shrincs_block usS184 := symRun {} usB184 0x1000#64 6
theorem usI184 : allPcIndep usB184 = true := rfl
theorem usP184 : regFilePreserved [.x1, .x2] usS184.res.st.regs = true := rfl
theorem usM184 : usS184.res.st.mem = [] := rfl

set_option maxRecDepth 100000 in
theorem usCode_eq : unpackSigCode = usLit := rfl

abbrev US : Word := AutoLayout.VR_PC_unpack_sig
abbrev pcU (k : Nat) : Word := US + BitVec.ofNat 64 (4 * k)

theorem codeAt_us : CodeAt verifyImage US usLit := usCode_eq ▸ codeAt_unpackSig_verify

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

/-- Scratch written by `unpack_sig`: `CTRS[1..4]`, `NARR` (`181 × 32` B), `LIMBS` + `HIDIG` + `CARRY_SQ` (`5 × u16`). -/
def usRegions : List (Nat × Nat) := [(0x1358, 0x1378), (0x3000, 0x46a0), (0x4800, 0x49d0)]

/-- Stack (`32` B for `unpack_sig` + nested `unpack_66_5_stage`) plus scratch regions. -/
def usMem (sp : Word) : List (Nat × Nat) := usRegions ++ [(sp.toNat - 32, sp.toNat)]

structure UsFrame (s0 u : MachineState) : Prop where
  sp : u.getReg .x2 = spU s0
  ra : u.getMem (spU s0) = s0.getReg .x1
  regs : RegsPreserved usClob s0 u
  mem : MemEqOutside (usMem (s0.getReg .x2)) s0 u

theorem UsFrame.step {s0 u v : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : UsFrame s0 u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ usClob) (hx2 : Reg.x2 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → v.getMem a = u.getMem a) :
    UsFrame s0 v where
  sp := (hr .x2 hx2).trans h.sp
  ra := by
    have h16 := spU_toNat hsp
    have := hsp.2.1
    rw [hm _ (by
      intro rng hrng; simp only [usRegions, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> dsimp only <;> omega), h.ra]
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a ha => (hm a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans (h.mem a ha)

theorem UsFrame.sigBits {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : UsFrame s0 u)
    {sig : Bytes S_BYTES} (hsig : SigBitsAt s0 sig) : SigBitsAt u sig :=
  hsig.of_getMem (fun a h1 h2 => h.mem a (by
    intro rng hr; simp only [usMem, usRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have := hsp.2.1
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega))

theorem UsFrame.htParams {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : UsFrame s0 u)
    (ht : HtParamsTableAt s0) : HtParamsTableAt u :=
  htParams_of_getMem ht (fun a h1 h2 => h.mem a (by
    intro rng hr; simp only [usMem, usRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have := hsp.2.1
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega))

/-! ### Call helpers -/

theorem pcU_toNat {k : Nat} (hk : k < 1000) : (pcU k).toNat = 0x2398 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (US : Word).toNat = 0x2398 from rfl]; omega

theorem pcU_even {k : Nat} (hk : k < 1000) : pcU k &&& ~~~1#64 = pcU k :=
  and_not1_of_even (by rw [pcU_toNat hk]; omega)

theorem us_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : usLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 187)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 23104) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ v, Steps verifyImage u 16 16 v ∧ v.pc = pcU (idx + 1) ∧ v.getReg .x12 = BitVec.ofNat 64 (sigWin sig pos n) ∧
      RegsPreserved (.x1 :: getBitsClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hx12, hr1, hm1⟩ := getBits_spec codeAt_getBits_verify v0 hpc0 pos n (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1])
  rw [getBits_sigWin (hfr0.sigBits hsp hsig) hn (by unfold S_BYTES; omega)] at hx12
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hx12,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := getBitsClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem us_call_divmod (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_divmod_limbs) (hidx : idx < 187)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u)
    (D n : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ls : List Nat) (hlen : ls.length = n) (hok : FracCodec.LimbsOK ls) (hl : LimbsAtN u n ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ v, Steps verifyImage u (9 * n + 10) (15 * n + 10) v ∧ v.pc = pcU (idx + 1) ∧
      LimbsAtN v n (FracCodec.divModLimbs32 D ls).1 ∧
      v.getReg .x10 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D ls).2 ∧
      RegsPreserved (.x1 :: divModLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, hx10, hr1, _, hm1⟩ := divModLimbs_spec codeAt_divModLimbs_verify v0 hpc0 D n hD0 hD hn1 hn
    ls hlen hok (LimbsAtN.of_getMem hn hl fun a _ _ => hm0 a)
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) (by ring) (by ring), by rw [hpc1, hra0, pcU_even (by omega)], hl1, hx10,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step hsp (c := divModLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x4800, 0x49d0) (by simp [usRegions]); dsimp only at this; omega))

theorem us_call_czl (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_check_zero_limbs) (hidx : idx < 187)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u)
    (lo count : Nat) (hc1 : 1 ≤ count) (hb : lo + count ≤ 64)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 lo) (ha1 : u.getReg .x11 = BitVec.ofNat 64 count) :
    ∃ v, Steps verifyImage u (5 * count + 7) (5 * count + 7) v ∧ v.pc = pcU (idx + 1) ∧
      (v.getReg .x10 = 0#64 ↔ ∀ i, lo ≤ i → i < lo + count → u.getWord32 (limbA i) = 0#32) ∧
      RegsPreserved (.x1 :: checkZeroLimbsClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hz, hr1, hm1⟩ := checkZeroLimbs_spec codeAt_checkZeroLimbs_verify v0 hpc0 lo count hc1 hb
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1])
  have hz' : v.getReg .x10 = 0#64 ↔ ∀ i, lo ≤ i → i < lo + count → u.getWord32 (limbA i) = 0#32 := by
    rw [hz]; constructor
    · intro h i h1 h2; rw [← getWord32_congr hm0]; exact h i h1 h2
    · intro h i h1 h2; rw [getWord32_congr hm0]; exact h i h1 h2
  exact ⟨v, Steps.of_eq (hs0.trans hs1) (by ring) (by ring), by rw [hpc1, hra0, pcU_even (by omega)], hz',
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := checkZeroLimbsClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem us_call_u66 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_unpack_66_5_stage) (hidx : idx < 187)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u)
    (n_chunks n_limbs ptr : Nat)
    (hc1 : 1 ≤ n_chunks) (hc_lt : n_chunks < 2 ^ 32) (hn1 : 1 ≤ n_limbs) (hn : n_limbs ≤ 64)
    (hptr_lo : 0x4900 ≤ ptr) (hptr_hi : ptr + 5 * n_chunks ≤ 0x49c0)
    (ls : List Nat) (hlen : ls.length = n_limbs) (hok : FracCodec.LimbsOK ls)
    (hl : LimbsAtN u n_limbs ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 n_chunks)
    (ha1 : u.getReg .x11 = BitVec.ofNat 64 n_limbs)
    (hs1 : u.getReg .x9 = BitVec.ofNat 64 ptr) :
    ∃ (v : MachineState) (ls' : List Nat),
      Steps verifyImage u (n_chunks * (9 * n_limbs + 46) + 9) (n_chunks * (15 * n_limbs + 76) + 9) v ∧
      v.pc = pcU (idx + 1) ∧
      ls'.length = n_limbs ∧ FracCodec.LimbsOK ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls / 66 ^ (5 * n_chunks) ∧
      LimbsAtN v n_limbs ls' ∧
      v.getReg .x9 = BitVec.ofNat 64 (ptr + 5 * n_chunks) ∧
      (∀ j < 5 * n_chunks, (v.getByte (BitVec.ofNat 64 (ptr + j))).toNat =
        (FracCodec.ofLimbs ls / 66 ^ j) % 66) ∧
      (∀ a : Word, (0x4900 ≤ a.toNat ∧ a.toNat < 0x49c0) →
        (∀ j < 5 * n_chunks, a ≠ BitVec.ofNat 64 (ptr + j)) → v.getByte a = u.getByte a) ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x49c0 ≤ wa.toNat) →
        (wa.toNat < (s0.getReg .x2).toNat - 32 ∨ (s0.getReg .x2).toNat - 16 ≤ wa.toNat) →
        v.getMem wa = u.getMem wa) ∧
      RegsPreserved (.x1 :: unpack665StageClob) u v ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hsp16 := spU_toNat hsp
  have hsp_v0 : v0.getReg .x2 = spU s0 := hfr0.sp
  obtain ⟨hsp_al, hsp_lo, hsp_hi⟩ := hsp
  obtain ⟨v, ls', hs1_st, hpc1, hlen', hok', hval', hl', hv9, hbd, hne, _, hfr1, hr1⟩ :=
    unpack665Stage_spec v0 hpc0 (by rw [hsp_v0, hsp16]; omega) (by rw [hsp_v0, hsp16]; omega)
      (by rw [hsp_v0, hsp16]; omega) n_chunks n_limbs ptr hc1 hc_lt hn1 hn hptr_lo hptr_hi
      ls hlen hok (LimbsAtN.of_getMem hn hl fun a _ _ => hm0 a)
      (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1]) (by rw [hr0 .x9 (by decide), hs1])
  have hmem_v : ∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x49c0 ≤ wa.toNat) →
      (wa.toNat < (s0.getReg .x2).toNat - 32 ∨ (s0.getReg .x2).toNat - 16 ≤ wa.toNat) →
      v.getMem wa = u.getMem wa := fun wa h1 h2 => by
    rw [hfr1 wa h1 (by rw [hsp_v0, hsp16]; omega), hm0]
  have hfr_v : UsFrame s0 v := by
    refine ⟨(hr1 .x2 (by decide)).trans hfr0.sp, ?_,
      hfr0.regs.trans hr1 (fun _ h => h) (by decide), fun a ha => ?_⟩
    · rw [hmem_v (spU s0) (Or.inr (by rw [hsp16]; omega)) (Or.inr (by rw [hsp16])), hfr.ra]
    · have h1 : a.toNat < 0x4800 ∨ 0x49d0 ≤ a.toNat := ha (0x4800, 0x49d0) (by simp [usMem, usRegions])
      have h2 : a.toNat < (s0.getReg .x2).toNat - 32 ∨ (s0.getReg .x2).toNat ≤ a.toNat :=
        ha ((s0.getReg .x2).toNat - 32, (s0.getReg .x2).toNat) (by simp [usMem])
      rw [hmem_v a (by omega) (by omega), hfr.mem a ha]
  refine ⟨v, ls', Steps.of_eq (hs0.trans hs1_st) (by ring) (by ring),
    by rw [hpc1, hra0, pcU_even (by omega)], hlen', hok', hval', hl', hv9, hbd,
    fun a ha hne_a => (hne a ha hne_a).trans (getByte_congr hm0 a), hmem_v,
    RegsPreserved.sigCat hr0 hr1, hfr_v⟩

/-- Raw `write_sig_node` call writing arbitrary `(v14, v15, v16)` to `NARR[i]`. -/
theorem us_call_wsn_raw (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 187)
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
  obtain ⟨v, hs1, hpc1, hw0, hw8, hw16, hother, hr1⟩ := writeSigNode_spec codeAt_writeSigNode_verify v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0])
  have hm1 : ∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = v0.getMem a := by
    intro a ha
    refine hother a ?_ ?_ ?_
    · intro h; have := congrArg BitVec.toNat h; rw [narrW_toNat hi (k := 0) (by decide)] at this; omega
    · intro h; have := congrArg BitVec.toNat h; rw [narrW_toNat hi (k := 8) (by decide)] at this; omega
    · intro h; have := congrArg BitVec.toNat h; rw [narrW_toNat hi (k := 16) (by decide)] at this; omega
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)],
    hw0.trans ((hr0 .x14 (by decide)).trans h14), hw8.trans ((hr0 .x15 (by decide)).trans h15),
    hw16.trans ((hr0 .x16 (by decide)).trans h16),
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step hsp (c := writeSigNodeClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x3000, 0x46a0) (by simp [usRegions]); dsimp only at this; unfold N_NARR at hi; omega))

/-! ### Phase 0: prologue + pad bit 23103 check (`7` steps / cycles) -/

theorem us_p0 (s : MachineState) (hpc : s.pc = pcU 0) (sig : Bytes S_BYTES) (hsig : SigBitsAt s sig)
    (hsp : SpOK (s.getReg .x2)) :
    ∃ v, Steps verifyImage s 7 7 v ∧
      v.pc = (if sig.getLsbD 23103 = false then pcU 7 else pcU 183) ∧ UsFrame s v := by
  have h16 := spU_toNat hsp
  have hobl : usS0.res.obligs s := by
    simp only [Result.obligs, usS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    exact accessValid_of_nat _ 8 (by rw [show s.getReg .x2 + 0xfffffffffffffff0#64 = spU s from rfl, h16]; have := hsp.2.2; unfold MEMORY_BYTES at this ⊢; omega)
      (by rw [show s.getReg .x2 + 0xfffffffffffffff0#64 = spU s from rfl, h16]; have := hsp.1; omega)
  have hst0 := symRun_reloc usS0 usI0 (CodeAt.sub codeAt_us 0 4 (by decide)) s hpc hobl
  set u0 := usS0.res.st.toState s (usS0.res.pc.eval s + (pcU 0 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcU 4 := by simp only [hu0, SymState.toState_pc, usS0.res, E.eval]; decide
  have hr0 : RegsPreserved [.x2, .x5] s u0 := SymState.regsPreserved usP0 s _
  have hm0 : ∀ a, u0.getMem a = if a = spU s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, usS0.res, memEval, Addr.eval, E.eval, BinOp.eval]; rfl
  have hu0x5 : u0.getReg .x5 = BitVec.ofNat 64 (80 + S_BYTES - 1) := by
    simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hfr0 : UsFrame s u0 := by
    refine ⟨by simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval, BinOp.eval]; rfl,
      by rw [hm0, if_pos rfl], hr0.mono (by decide), fun a ha => ?_⟩
    rw [hm0, if_neg]; intro he; rw [he] at ha
    have h1 := ha ((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat) (by simp [usMem])
    have h2 := hsp.2.1; rw [h16] at h1; dsimp only at h1; omega
  -- [4] lbu x6, 0(x5)
  obtain ⟨u1, hs1, hpc1, hx6, hr1, hm1⟩ := step_lbu codeAt_us 4 0x0002c303#32 (rd := .x6) (rs := .x5) rfl rfl
    (by decide) u0 hu0pc (by rw [hu0x5]; unfold S_BYTES; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by norm_num)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr1 := hfr0.step hsp (c := [.x6]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  -- [5..6] srli x6, x6, 7; bne x6, zero, 183
  have hst2 := symRun_reloc usS5 usI5 (CodeAt.sub codeAt_us 5 2 (by decide)) u1 hpc1 trivial
  set v := usS5.res.st.toState u1 (usS5.res.pc.eval u1 + (pcU 5 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x6] u1 v := SymState.regsPreserved usP5 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM5 u1 _
  have hfr2 := hfr1.step hsp (c := [.x6]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hbyte_eq : u0.getByte (BitVec.ofNat 64 (80 + S_BYTES - 1)) = s.getByte (BitVec.ofNat 64 (80 + S_BYTES - 1)) := by
    unfold MachineState.getByte
    rw [hm0, if_neg]; intro he
    have hto := congrArg BitVec.toNat he
    rw [alignToDword_toNat, h16] at hto
    have hlo := hsp.2.1
    have hlt : (BitVec.ofNat 64 (80 + S_BYTES - 1)).toNat = 2967 := by unfold S_BYTES; exact bv_ofNat_toNat_of_lt (by norm_num)
    rw [hlt] at hto; omega
  have hpad := sig_pad_bit hsig
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, hfr2⟩
  simp only [hv, SymState.toState_pc, usS5.res, E.eval, CmpOp.eval, BinOp.eval, hx6, hu0x5, hbyte_eq, h7]
  by_cases hp : sig.getLsbD 23103 = false
  · rw [if_pos hp, hpad.mpr hp]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
  · have hne : (s.getByte (BitVec.ofNat 64 (80 + S_BYTES - 1))).zeroExtend 64 >>> 7 ≠ 0#64 := fun h => hp (hpad.mp h)
    rw [if_neg hp, bne_iff_ne.mpr hne]; simp only [↓reduceIte]; decide

/-! ### Phase 1: copy 37 limbs `SIG → LIMBS`, zero limb 37, set `a1 = 37, s1 = 0` (`229` steps / cycles) -/

def LcpInv (s0 : MachineState) (sig : Bytes S_BYTES) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) ∧
  u.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (37 - k) ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = (sig.toNat / 2 ^ (32 * i)) % 2 ^ 32) ∧
  UsFrame s0 u

theorem us_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcU 11) (hinv : LcpInv s0 sig k u) :
    ∃ v, Steps verifyImage u 6 6 v ∧ v.pc = (if k + 1 = 37 then pcU 17 else pcU 11) ∧ LcpInv s0 sig (k + 1) v := by
  obtain ⟨h5, h6, h7, hw, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (80 + 4 * k)).toNat = 80 + 4 * k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 11 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact accessValid_of_nat _ 4 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega))
  have hu1x6 : u1.getReg .x6 = limbA k := by rw [hr1 .x6 (by decide), h6]; rfl
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_us 12 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) rfl rfl u1 hpc1
    (by rw [hu1x6]; exact limbA_valid (by omega))
  have hst3 := symRun_reloc usS13 usI13 (CodeAt.sub codeAt_us 13 4 (by decide)) u2 hpc2 trivial
  set v := usS13.res.st.toState u2 (usS13.res.pc.eval u2 + (pcU 13 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved usP13 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM13 u2 _
  have hk1bv : BitVec.ofNat 64 (37 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (37 - (k + 1)) := by
    rw [show 37 - k = (37 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hword : (u1.getReg .x28).truncate 32 = u.getWord32 (BitVec.ofNat 64 (80 + 4 * k)) := by
    rw [hx28, trunc32_zext32, h5]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS13.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 37 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (37 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by simp),
      hr1 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 80 + 4 * k + 4 = 80 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by simp),
      hr1 .x6 (by decide), h6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
  · intro i hi
    rw [getWord32_congr hm3, getWord32_congr hm2, hu1x6]
    by_cases hik : i = k
    · subst hik
      rw [getWord32_setWord32_eq, hword]
      exact sig_word32 (hfr.sigBits hsp hsig) (by omega)
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega))
        (limbA_ne (by omega) (by omega) hik), getWord32_congr hm1]
      exact hw i (by omega)
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hu1x6]
      exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [limbA_toNat (by omega)]; omega)
        (by rw [limbA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a (by
          have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
    exact hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

theorem us_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig) :
    ∀ m k, k + m = 37 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 11 → LcpInv s0 sig k u →
      ∃ v, Steps verifyImage u (6 * m) (6 * m) v ∧ v.pc = pcU 17 ∧ LcpInv s0 sig 37 v := by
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

theorem us_p1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (u : MachineState) (hpc : u.pc = pcU 7) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 229 229 v ∧ v.pc = pcU 20 ∧
      v.getReg .x11 = 37#64 ∧ v.getReg .x9 = 0#64 ∧
      LimbsAtN v 37 (limbsOfNat 37 (sig.toNat % 2 ^ 1184)) ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS7 usI7 (CodeAt.sub codeAt_us 7 4 (by decide)) u hpc trivial
  set u0 := usS7.res.st.toState u (usS7.res.pc.eval u + (pcU 7 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcU 11 := by simp only [hu0, SymState.toState_pc, usS7.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP7 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM7 u _
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hinv0 : LcpInv s0 sig 0 u0 := ⟨
    by simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval],
    by simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval],
    by simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval],
    fun i hi => by omega, hfr0⟩
  obtain ⟨u1, hs1, hpc1, ⟨_, h6, _, hw1, hfr1⟩⟩ := us_lcp_loop s0 hsp sig hsig 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hu1x6 : u1.getReg .x6 = limbA 37 := by rw [h6]; rfl
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_us 17 0x00032023#32 (rs1 := .x6) (rs2 := .x0) rfl rfl u1 hpc1
    (by rw [hu1x6]; exact limbA_valid (by norm_num))
  have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
    rw [hm2, hu1x6]
    exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [limbA_toNat (by norm_num)]; omega)
      (by rw [limbA_toNat (by norm_num)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  have hst3 := symRun_reloc usS18 usI18 (CodeAt.sub codeAt_us 18 2 (by decide)) u2 hpc2 trivial
  set v := usS18.res.st.toState u2 (usS18.res.pc.eval u2 + (pcU 18 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x9, .x11] u2 v := SymState.regsPreserved usP18 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM18 u2 _
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst3) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS18.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, usS18.res, RegFile.get, E.eval],
    by simp only [hv, SymState.toState_getReg, usS18.res, RegFile.get, E.eval],
    ?_, hfr2.step hsp (c := [.x9, .x11]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  intro i hi
  rw [getWord32_congr hm3, getWord32_congr hm2, hu1x6,
    getWord32_setWord32_ne _ _ _ _ (limbA_align (by norm_num)) (limbA_align (by omega))
      (limbA_ne (by omega) (by norm_num) (by omega)),
    limbsOfNat_getD 37 _ i hi, smallLimb_lo sig.toNat (by omega), hw1 i hi]

/-! ### Phase 2: unpack 4 HT counters (`n = 37`, `1,424` steps / `2,312` cycles) -/

def CtrsAt (u : MachineState) (V l : Nat) : Prop :=
  ∀ k < l, u.getMem (ctrW k) = BitVec.ofNat 64 ((V / ctrProd k) % htMaxCtr k)

def CtrInv (s0 : MachineState) (V l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  u.getReg .x11 = 37#64 ∧
  (∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN u 37 ls ∧
    FracCodec.ofLimbs ls = V / ctrProd l) ∧
  CtrsAt u V l ∧ UsFrame s0 u

theorem hp_radix_addr (l : Nat) :
    (BitVec.ofNat 64 l <<< 7) + 11328#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 := by
  rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add,
    show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add,
    show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  rw [show l * 2 ^ 7 + 11328 = 0x2c00 + 128 * l + 64 by omega]

theorem us_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V l : Nat)
    (hl : l < 4) (u : MachineState) (hpc : u.pc = pcU 20) (hinv : CtrInv s0 V l u) :
    ∃ v, Steps verifyImage u 356 578 v ∧ v.pc = (if l + 1 < 4 then pcU 20 else pcU 34) ∧
      CtrInv s0 V (l + 1) v := by
  obtain ⟨h9, h11, ⟨ls, hlen, hok, hla, hval⟩, hct, hfr⟩ := hinv
  have hp6 := HtParamsTableAt.radix (hfr.htParams hsp ht) hl
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hA7 : (BitVec.ofNat 64 l <<< 7) + 11328#64 = BitVec.ofNat 64 (11328 + 128 * l) := by
    rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add]
    rw [show l * 2 ^ 7 + 11328 = 11328 + 128 * l by omega]
  have hobl0 : usS20.res.obligs u := by
    simp only [Result.obligs, usS20.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
    rw [hA7]
    exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hst0 := symRun_reloc usS20 usI20 (CodeAt.sub codeAt_us 20 5 (by decide)) u hpc hobl0
  set u0 := usS20.res.st.toState u (usS20.res.pc.eval u + (pcU 20 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10] u u0 := SymState.regsPreserved usP20 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM20 u _
  have hu0pc : u0.pc = pcU 25 := by simp only [hu0, SymState.toState_pc, usS20.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) := by
    simp only [hu0, SymState.toState_getReg, usS20.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr]; exact hp6
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hu1a0, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 25 0xed5ff0ef#32 0x1ffed4#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (htMaxCtr l) 37 (htMaxCtr_pos l)
    (le_trans (htMaxCtr_le l) (by norm_num)) (by norm_num) (by norm_num)
    ls hlen hok (LimbsAtN.of_getMem (by norm_num) hla fun a _ _ => hm0 a) hu0a0
    (by rw [hr0 .x11 (by decide), h11])
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1x11 : u1.getReg .x11 = 37#64 := by rw [hr1 .x11 (by decide), hr0 .x11 (by decide), h11]
  have hA3 : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
    rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
    rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]
  have hobl2 : usS26.res.obligs u1 := by
    simp only [Result.obligs, usS26.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1x9, h3, BitVec.add_zero]
    rw [hA3]
    exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega)
  have hst2 := symRun_reloc usS26 usI26 (CodeAt.sub codeAt_us 26 8 (by decide)) u1 hpc1 hobl2
  set v := usS26.res.st.toState u1 (usS26.res.pc.eval u1 + (pcU 26 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x6, .x9] u1 v := SymState.regsPreserved usP26 u1 _
  have hm2 : ∀ a, v.getMem a = if a = ctrW l then u1.getReg .x10 else u1.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, usS26.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu1x9, h3, hA3, BitVec.add_zero]
  have hl1bv : BitVec.ofNat 64 l + 1#64 = BitVec.ofNat 64 (l + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hspec := FracCodec.divModLimbs32_spec (htMaxCtr_pos l) ls
  have hok' := (FracCodec.divModLimbs32_ok (htMaxCtr_pos l) (le_trans (htMaxCtr_le l) (by norm_num)) hok).1
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, (hr2 .x11 (by decide)).trans hu1x11,
    ⟨(FracCodec.divModLimbs32 (htMaxCtr l) ls).1, by rw [FracCodec.length_divModLimbs32, hlen], hok', ?_, ?_⟩, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS26.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hl1bv,
      bv_ofNat_slt (show l + 1 < 2 ^ 63 by omega) (show 4 < 2 ^ 63 by norm_num)]
    by_cases hlt : l + 1 < 4
    · simp only [hlt, decide_true, ↓reduceIte]; decide
    · simp only [hlt, decide_false, ↓reduceIte, Bool.false_eq_true]; decide
  · simp only [hv, SymState.toState_getReg, usS26.res, RegFile.get, E.eval, BinOp.eval, hu1x9, hl1bv]
  · exact LimbsAtN.of_getMem (by norm_num) hla1 fun a ha1 _ => by
      rw [hm2, if_neg (fun he => by rw [he, ctrW_toNat hl] at ha1; omega)]
  · rw [hspec.1, hval, Nat.div_div_eq_div_mul]; rfl
  · intro k hk
    rw [hm2]
    by_cases hkl : k = l
    · subst hkl; rw [if_pos rfl, hu1a0, hspec.2, hval]
    · rw [if_neg (fun he => hkl (by have := congrArg BitVec.toNat he; rw [ctrW_toNat (by omega), ctrW_toNat hl] at this; omega)),
        hm1 _ (Or.inl (by rw [ctrW_toNat (by omega)]; omega)), hm0]
      exact hct k (by omega)
  · exact hfr1.step hsp (c := [.x5, .x6, .x9]) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, if_neg]; intro he; rw [he] at ha
      have := ha (0x1358, 0x1378) (by simp [usRegions]); dsimp only at this; rw [ctrW_toNat hl] at this; omega)

theorem us_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V : Nat) :
    ∀ m l, l + m = 4 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 20 → CtrInv s0 V l u →
      ∃ v, Steps verifyImage u (356 * m) (578 * m) v ∧ v.pc = pcU 34 ∧ CtrInv s0 V 4 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro l hlm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_ctr_iter s0 hsp ht V l (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hl4 : l + 1 = 4 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hl4] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (l + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-! ### Phase 3: unpack 5 carried `sq` digits (`5 × u16` at `0x49c0`, `705` steps / `1,167` cycles) -/

def SqAt (u : MachineState) (V : Nat) : Prop :=
  ∀ k < 5, (u.getHalfword (carrySqA k)).toNat = sqdig V k

theorem us_sq (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 34) (hinv : CtrInv s0 V 4 u) :
    ∃ v, Steps verifyImage u 705 1167 v ∧ v.pc = pcU 55 ∧
      v.getReg .x11 = 37#64 ∧
      (∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN v 37 ls ∧
        FracCodec.ofLimbs ls = V / (CTRP * SQP)) ∧
      SqAt v V ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  obtain ⟨_, h11, ⟨ls, hlen, hok, hla, hval⟩, hct, hfr⟩ := hinv
  have hchunk := sqdig_of_chunks V
  -- [34..35] a0 = SQ01_PROD = 1948816
  have hst0 := symRun_reloc usS34 usI34 (CodeAt.sub codeAt_us 34 2 (by decide)) u hpc trivial
  set u0 := usS34.res.st.toState u (usS34.res.pc.eval u + (pcU 34 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP34 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM34 u _
  have hu0pc : u0.pc = pcU 36 := by simp only [hu0, SymState.toState_pc, usS34.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 SQ01_PROD := by
    simp only [hu0, SymState.toState_getReg, usS34.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- [36] call divmod_limbs(SQ01_PROD, 37)
  obtain ⟨u1, hs1, hpc1, hla1, hu1a0, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 36 0xea9ff0ef#32 0x1ffea8#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 SQ01_PROD 37 (by decide) (by decide) (by norm_num) (by norm_num)
    ls hlen hok (LimbsAtN.of_getMem (by norm_num) hla fun a _ _ => hm0 a) hu0a0
    (by rw [hr0 .x11 (by decide), h11])
  set ls1 := (FracCodec.divModLimbs32 SQ01_PROD ls).1
  have hsp1 := FracCodec.divModLimbs32_spec (D := SQ01_PROD) (by decide) ls
  have hok1 := (FracCodec.divModLimbs32_ok (D := SQ01_PROD) (by decide) (by decide) hok).1
  have hlen1 : ls1.length = 37 := by rw [FracCodec.length_divModLimbs32, hlen]
  have hval1 : FracCodec.ofLimbs ls1 = V / (CTRP * SQ01_PROD) := by
    rw [hsp1.1, hval, Nat.div_div_eq_div_mul]; rfl
  set rem01 := (V / CTRP) % SQ01_PROD
  have hrem01_eq : (FracCodec.divModLimbs32 SQ01_PROD ls).2 = rem01 := by rw [hsp1.2, hval]; rfl
  have hrem01_lt : rem01 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [hrem01_eq] at hu1a0
  -- [37..40] s1 = 0x49c0; t0 = 1396; remu t1, a0, t0
  have hst2 := symRun_reloc usS37 usI37 (CodeAt.sub codeAt_us 37 4 (by decide)) u1 hpc1 trivial
  set u2 := usS37.res.st.toState u1 (usS37.res.pc.eval u1 + (pcU 37 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x6, .x9] u1 u2 := SymState.regsPreserved usP37 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM37 u1 _
  have hu2pc : u2.pc = pcU 41 := by simp only [hu2, SymState.toState_pc, usS37.res, E.eval]; decide
  have hu2x9 : u2.getReg .x9 = 0x49c0#64 := by
    simp only [hu2, SymState.toState_getReg, usS37.res, RegFile.get, E.eval, BinOp.eval]
  have hu2x5 : u2.getReg .x5 = 1396#64 := by
    simp only [hu2, SymState.toState_getReg, usS37.res, RegFile.get, E.eval]
  have hu2x6 : u2.getReg .x6 = BitVec.ofNat 64 (rem01 % 1396) := by
    simp only [hu2, SymState.toState_getReg, usS37.res, RegFile.get, E.eval, BinOp.eval, hu1a0]
    exact rv64_remu_ofNat' rem01 1396 hrem01_lt (by decide) (by decide)
  have hu2x10 : u2.getReg .x10 = BitVec.ofNat 64 rem01 := (hr2 .x10 (by decide)).trans hu1a0
  have hfr2 := hfr1.step hsp (c := [.x5, .x6, .x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  -- [41] sh x6, 0(x9) -> carrySqA 0
  have hA0 : u2.getReg .x9 + signExtend12 0#12 = carrySqA 0 := by rw [hu2x9]; decide
  obtain ⟨u3, hs3, hpc3, hm3, hr3⟩ := step_sh codeAt_us 41 0x00649023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12) rfl rfl
    u2 hu2pc (by rw [hA0]; exact carrySqA_valid (by decide))
  have hfr3 := hfr2.step hsp (c := []) (by decide) (by decide) hr3 (fun a ha => by
    rw [hm3, hA0]
    exact setHalfword_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)]; omega)
      (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  -- [42] divu a0, a0, t0
  have hst4 := symRun_reloc usS42 usI42 (CodeAt.sub codeAt_us 42 1 (by decide)) u3 hpc3 trivial
  set u4 := usS42.res.st.toState u3 (usS42.res.pc.eval u3 + (pcU 42 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x10] u3 u4 := SymState.regsPreserved usP42 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM42 u3 _
  have hu4pc : u4.pc = pcU 43 := by simp only [hu4, SymState.toState_pc, usS42.res, E.eval]; decide
  have hu4x9 : u4.getReg .x9 = 0x49c0#64 := (hr4 .x9 (by decide)).trans ((hr3 .x9 (by simp)).trans hu2x9)
  have hu4x10 : u4.getReg .x10 = BitVec.ofNat 64 (rem01 / 1396) := by
    simp only [hu4, SymState.toState_getReg, usS42.res, RegFile.get, E.eval, BinOp.eval,
      hr3 .x10 (by simp), hr3 .x5 (by simp), hu2x10, hu2x5]
    exact rv64_divu_ofNat' rem01 1396 hrem01_lt (by decide) (by decide)
  have hfr4 := hfr3.step hsp (c := [.x10]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  -- [43] sh x10, 2(x9) -> carrySqA 1
  have hA1 : u4.getReg .x9 + signExtend12 2#12 = carrySqA 1 := by rw [hu4x9]; decide
  obtain ⟨u5, hs5, hpc5, hm5, hr5⟩ := step_sh codeAt_us 43 0x00a49123#32 (rs1 := .x9) (rs2 := .x10) (off := 2#12) rfl rfl
    u4 hu4pc (by rw [hA1]; exact carrySqA_valid (by decide))
  have hfr5 := hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a ha => by
    rw [hm5, hA1]
    exact setHalfword_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)]; omega)
      (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  -- [44..45] a0 = SQ238_PROD = 13068
  have hst6 := symRun_reloc usS44 usI44 (CodeAt.sub codeAt_us 44 2 (by decide)) u5 hpc5 trivial
  set u6 := usS44.res.st.toState u5 (usS44.res.pc.eval u5 + (pcU 44 - 0x1000#64)) with hu6
  have hr6 : RegsPreserved [.x10] u5 u6 := SymState.regsPreserved usP44 u5 _
  have hm6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil usM44 u5 _
  have hu6pc : u6.pc = pcU 46 := by simp only [hu6, SymState.toState_pc, usS44.res, E.eval]; decide
  have hu6a0 : u6.getReg .x10 = BitVec.ofNat 64 SQ238_PROD := by
    simp only [hu6, SymState.toState_getReg, usS44.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hfr6 := hfr5.step hsp (c := [.x10]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  have hu6x11 : u6.getReg .x11 = 37#64 := by
    rw [hr6 .x11 (by decide), hr5 .x11 (by simp), hr4 .x11 (by decide), hr3 .x11 (by simp),
        hr2 .x11 (by decide), hr1 .x11 (by decide), hr0 .x11 (by decide), h11]
  have hu6x9 : u6.getReg .x9 = 0x49c0#64 := (hr6 .x9 (by decide)).trans ((hr5 .x9 (by simp)).trans hu4x9)
  have hla6 : LimbsAtN u6 37 ls1 := LimbsAtN.of_getMem (by norm_num) hla1 fun a _ ha2 => by
    rw [hm6, hm5, hA1, setHalfword_frame _ _ _ (lo := 0x49c0) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)]; omega)
      (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) a (Or.inl (by omega)),
      hm4, hm3, hA0, setHalfword_frame _ _ _ (lo := 0x49c0) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)])
      (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) a (Or.inl (by omega)), hm2]
  -- [46] call divmod_limbs(SQ238_PROD, 37)
  obtain ⟨u7, hs7, hpc7, hla7, hu7a0, hr7, hm7, hfr7⟩ := us_call_divmod s0 hsp 46 0xe81ff0ef#32 0x1ffe80#21 rfl rfl
    (by decide) (by norm_num) u6 hu6pc hfr6 SQ238_PROD 37 (by decide) (by decide) (by norm_num) (by norm_num)
    ls1 hlen1 hok1 hla6 hu6a0 hu6x11
  set ls2 := (FracCodec.divModLimbs32 SQ238_PROD ls1).1
  have hsp2 := FracCodec.divModLimbs32_spec (D := SQ238_PROD) (by decide) ls1
  have hok2 := (FracCodec.divModLimbs32_ok (D := SQ238_PROD) (by decide) (by decide) hok1).1
  have hlen2 : ls2.length = 37 := by rw [FracCodec.length_divModLimbs32, hlen1]
  have hval2 : FracCodec.ofLimbs ls2 = V / (CTRP * SQP) := by
    rw [hsp2.1, hval1, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← SQP_val]
  set rem238 := (V / (CTRP * SQ01_PROD)) % SQ238_PROD
  have hrem238_eq : (FracCodec.divModLimbs32 SQ238_PROD ls1).2 = rem238 := by rw [hsp2.2, hval1]
  have hrem238_lt : rem238 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [hrem238_eq] at hu7a0
  have hu7x9 : u7.getReg .x9 = 0x49c0#64 := (hr7 .x9 (by decide)).trans hu6x9
  -- [47..48] t0 = 22; remu t1, a0, t0
  have hst8 := symRun_reloc usS47 usI47 (CodeAt.sub codeAt_us 47 2 (by decide)) u7 hpc7 trivial
  set u8 := usS47.res.st.toState u7 (usS47.res.pc.eval u7 + (pcU 47 - 0x1000#64)) with hu8
  have hr8 : RegsPreserved [.x5, .x6] u7 u8 := SymState.regsPreserved usP47 u7 _
  have hm8 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil usM47 u7 _
  have hu8pc : u8.pc = pcU 49 := by simp only [hu8, SymState.toState_pc, usS47.res, E.eval]; decide
  have hu8x9 : u8.getReg .x9 = 0x49c0#64 := (hr8 .x9 (by decide)).trans hu7x9
  have hu8x5 : u8.getReg .x5 = 22#64 := by simp only [hu8, SymState.toState_getReg, usS47.res, RegFile.get, E.eval]
  have hu8x6 : u8.getReg .x6 = BitVec.ofNat 64 (rem238 % 22) := by
    simp only [hu8, SymState.toState_getReg, usS47.res, RegFile.get, E.eval, BinOp.eval, hu7a0]
    exact rv64_remu_ofNat' rem238 22 hrem238_lt (by decide) (by decide)
  have hu8x10 : u8.getReg .x10 = BitVec.ofNat 64 rem238 := (hr8 .x10 (by decide)).trans hu7a0
  have hfr8 := hfr7.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr8 (fun a _ => hm8 a)
  -- [49] sh x6, 4(x9) -> carrySqA 2
  have hA2 : u8.getReg .x9 + signExtend12 4#12 = carrySqA 2 := by rw [hu8x9]; decide
  obtain ⟨u9, hs9, hpc9, hm9, hr9⟩ := step_sh codeAt_us 49 0x00649223#32 (rs1 := .x9) (rs2 := .x6) (off := 4#12) rfl rfl
    u8 hu8pc (by rw [hA2]; exact carrySqA_valid (by decide))
  have hfr9 := hfr8.step hsp (c := []) (by decide) (by decide) hr9 (fun a ha => by
    rw [hm9, hA2]
    exact setHalfword_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)]; omega)
      (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  -- [50..51] divu a0, a0, 22; remu t1, a0, 22
  have hst10 := symRun_reloc usS50 usI50 (CodeAt.sub codeAt_us 50 2 (by decide)) u9 hpc9 trivial
  set u10 := usS50.res.st.toState u9 (usS50.res.pc.eval u9 + (pcU 50 - 0x1000#64)) with hu10
  have hr10 : RegsPreserved [.x6, .x10] u9 u10 := SymState.regsPreserved usP50 u9 _
  have hm10 : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil usM50 u9 _
  have hu10pc : u10.pc = pcU 52 := by simp only [hu10, SymState.toState_pc, usS50.res, E.eval]; decide
  have hu10x9 : u10.getReg .x9 = 0x49c0#64 := (hr10 .x9 (by decide)).trans ((hr9 .x9 (by simp)).trans hu8x9)
  have hu10x5 : u10.getReg .x5 = 22#64 := (hr10 .x5 (by decide)).trans ((hr9 .x5 (by simp)).trans hu8x5)
  have hq22_lt : rem238 / 22 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hrem238_lt
  have hu10x10 : u10.getReg .x10 = BitVec.ofNat 64 (rem238 / 22) := by
    simp only [hu10, SymState.toState_getReg, usS50.res, RegFile.get, E.eval, BinOp.eval,
      hr9 .x10 (by simp), hr9 .x5 (by simp), hu8x10, hu8x5]
    exact rv64_divu_ofNat' rem238 22 hrem238_lt (by decide) (by decide)
  have hu10x6 : u10.getReg .x6 = BitVec.ofNat 64 ((rem238 / 22) % 22) := by
    simp only [hu10, SymState.toState_getReg, usS50.res, RegFile.get, E.eval, BinOp.eval,
      hr9 .x10 (by simp), hr9 .x5 (by simp), hu8x10, hu8x5]
    rw [rv64_divu_ofNat' rem238 22 hrem238_lt (by decide) (by decide)]
    exact rv64_remu_ofNat' (rem238 / 22) 22 hq22_lt (by decide) (by decide)
  have hfr10 := hfr9.step hsp (c := [.x6, .x10]) (by decide) (by decide) hr10 (fun a _ => hm10 a)
  -- [52] sh x6, 6(x9) -> carrySqA 3
  have hA3 : u10.getReg .x9 + signExtend12 6#12 = carrySqA 3 := by rw [hu10x9]; decide
  obtain ⟨u11, hs11, hpc11, hm11, hr11⟩ := step_sh codeAt_us 52 0x00649323#32 (rs1 := .x9) (rs2 := .x6) (off := 6#12) rfl rfl
    u10 hu10pc (by rw [hA3]; exact carrySqA_valid (by decide))
  have hfr11 := hfr10.step hsp (c := []) (by decide) (by decide) hr11 (fun a ha => by
    rw [hm11, hA3]
    exact setHalfword_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)]; omega)
      (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  -- [53] divu a0, a0, 22
  have hst12 := symRun_reloc usS53 usI53 (CodeAt.sub codeAt_us 53 1 (by decide)) u11 hpc11 trivial
  set u12 := usS53.res.st.toState u11 (usS53.res.pc.eval u11 + (pcU 53 - 0x1000#64)) with hu12
  have hr12 : RegsPreserved [.x10] u11 u12 := SymState.regsPreserved usP53 u11 _
  have hm12 : ∀ a, u12.getMem a = u11.getMem a := SymState.memEq_of_nil usM53 u11 _
  have hu12pc : u12.pc = pcU 54 := by simp only [hu12, SymState.toState_pc, usS53.res, E.eval]; decide
  have hu12x9 : u12.getReg .x9 = 0x49c0#64 := (hr12 .x9 (by decide)).trans ((hr11 .x9 (by simp)).trans hu10x9)
  have hu12x10 : u12.getReg .x10 = BitVec.ofNat 64 ((rem238 / 22) / 22) := by
    simp only [hu12, SymState.toState_getReg, usS53.res, RegFile.get, E.eval, BinOp.eval,
      hr11 .x10 (by simp), hr11 .x5 (by simp), hu10x10, hu10x5]
    exact rv64_divu_ofNat' (rem238 / 22) 22 hq22_lt (by decide) (by decide)
  have hfr12 := hfr11.step hsp (c := [.x10]) (by decide) (by decide) hr12 (fun a _ => hm12 a)
  -- [54] sh x10, 8(x9) -> carrySqA 4
  have hA4 : u12.getReg .x9 + signExtend12 8#12 = carrySqA 4 := by rw [hu12x9]; decide
  obtain ⟨v, hs13, hpc13, hm13, hr13⟩ := step_sh codeAt_us 54 0x00a49423#32 (rs1 := .x9) (rs2 := .x10) (off := 8#12) rfl rfl
    u12 hu12pc (by rw [hA4]; exact carrySqA_valid (by decide))
  have hfr13 := hfr12.step hsp (c := []) (by decide) (by decide) hr13 (fun a ha => by
    rw [hm13, hA4]
    exact setHalfword_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)]; omega)
      (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  have hsh_out : ∀ a : Word, a.toNat < 0x49c0 → v.getMem a = u7.getMem a := fun a ha => by
    rw [hm13, hA4, setHalfword_frame _ _ _ (lo := 0x49c0) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)]; omega)
      (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) a (Or.inl ha),
      hm12, hm11, hA3, setHalfword_frame _ _ _ (lo := 0x49c0) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)]; omega)
      (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) a (Or.inl ha),
      hm10, hm9, hA2, setHalfword_frame _ _ _ (lo := 0x49c0) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)]; omega)
      (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) a (Or.inl ha), hm8]
  refine ⟨v, Steps.of_eq (((((((((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans
    hst6).trans hs7).trans hst8).trans hs9).trans hst10).trans hs11).trans hst12).trans hs13) rfl rfl,
    hpc13, ?_, ⟨ls2, hlen2, hok2, LimbsAtN.of_getMem (by norm_num) hla7 (fun a _ ha2 => hsh_out a (by omega)), hval2⟩,
    ?_, ?_, hfr13⟩
  · rw [hr13 .x11 (by simp), hr12 .x11 (by decide), hr11 .x11 (by simp), hr10 .x11 (by decide),
        hr9 .x11 (by simp), hr8 .x11 (by decide), hr7 .x11 (by decide), hu6x11]
  · intro k hk
    have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk5 with rfl | rfl | rfl | rfl | rfl
    · rw [getHalfword_congr hm13, hA4, getHalfword_setHalfword_ne _ _ _ _ (carrySqA_align (by decide)) (carrySqA_align (by decide)) (carrySqA_ne (by decide) (by decide) (by decide)),
          getHalfword_congr hm12, getHalfword_congr hm11, hA3, getHalfword_setHalfword_ne _ _ _ _ (carrySqA_align (by decide)) (carrySqA_align (by decide)) (carrySqA_ne (by decide) (by decide) (by decide)),
          getHalfword_congr hm10, getHalfword_congr hm9, hA2, getHalfword_setHalfword_ne _ _ _ _ (carrySqA_align (by decide)) (carrySqA_align (by decide)) (carrySqA_ne (by decide) (by decide) (by decide)),
          getHalfword_congr hm8]
      have h70 : u7.getHalfword (carrySqA 0) = u6.getHalfword (carrySqA 0) := by
        unfold MachineState.getHalfword; rw [hm7 _ (Or.inr (by rw [alignToDword_toNat, carrySqA_toNat (by decide)]; omega))]
      rw [h70, getHalfword_congr hm6, getHalfword_congr hm5, hA1, getHalfword_setHalfword_ne _ _ _ _ (carrySqA_align (by decide)) (carrySqA_align (by decide)) (carrySqA_ne (by decide) (by decide) (by decide)),
          getHalfword_congr hm4, getHalfword_congr hm3, hA0, getHalfword_setHalfword_eq, hu2x6,
          trunc16_ofNat_toNat (lt_trans (Nat.mod_lt _ (by decide)) (by decide)), ← hchunk.1]
    · rw [getHalfword_congr hm13, hA4, getHalfword_setHalfword_ne _ _ _ _ (carrySqA_align (by decide)) (carrySqA_align (by decide)) (carrySqA_ne (by decide) (by decide) (by decide)),
          getHalfword_congr hm12, getHalfword_congr hm11, hA3, getHalfword_setHalfword_ne _ _ _ _ (carrySqA_align (by decide)) (carrySqA_align (by decide)) (carrySqA_ne (by decide) (by decide) (by decide)),
          getHalfword_congr hm10, getHalfword_congr hm9, hA2, getHalfword_setHalfword_ne _ _ _ _ (carrySqA_align (by decide)) (carrySqA_align (by decide)) (carrySqA_ne (by decide) (by decide) (by decide)),
          getHalfword_congr hm8]
      have h71 : u7.getHalfword (carrySqA 1) = u6.getHalfword (carrySqA 1) := by
        unfold MachineState.getHalfword; rw [hm7 _ (Or.inr (by rw [alignToDword_toNat, carrySqA_toNat (by decide)]; omega))]
      rw [h71, getHalfword_congr hm6, getHalfword_congr hm5, hA1, getHalfword_setHalfword_eq, hu4x10,
          trunc16_ofNat_toNat (by have : rem01 < 1396 * 1396 := Nat.mod_lt _ (by decide); omega), ← hchunk.2.1]
    · rw [getHalfword_congr hm13, hA4, getHalfword_setHalfword_ne _ _ _ _ (carrySqA_align (by decide)) (carrySqA_align (by decide)) (carrySqA_ne (by decide) (by decide) (by decide)),
          getHalfword_congr hm12, getHalfword_congr hm11, hA3, getHalfword_setHalfword_ne _ _ _ _ (carrySqA_align (by decide)) (carrySqA_align (by decide)) (carrySqA_ne (by decide) (by decide) (by decide)),
          getHalfword_congr hm10, getHalfword_congr hm9, hA2, getHalfword_setHalfword_eq, hu8x6,
          trunc16_ofNat_toNat (lt_trans (Nat.mod_lt _ (by decide)) (by decide)), ← hchunk.2.2.1]
    · rw [getHalfword_congr hm13, hA4, getHalfword_setHalfword_ne _ _ _ _ (carrySqA_align (by decide)) (carrySqA_align (by decide)) (carrySqA_ne (by decide) (by decide) (by decide)),
          getHalfword_congr hm12, getHalfword_congr hm11, hA3, getHalfword_setHalfword_eq, hu10x6,
          trunc16_ofNat_toNat (lt_trans (Nat.mod_lt _ (by decide)) (by decide)), ← hchunk.2.2.2.1]
    · rw [getHalfword_congr hm13, hA4, getHalfword_setHalfword_eq, hu12x10,
          trunc16_ofNat_toNat (by have : rem238 < 13068 := Nat.mod_lt _ (by decide); omega), ← hchunk.2.2.2.2]
  · intro k hk
    have hct_lt : (ctrW k).toNat < 0x4800 := by rw [ctrW_toNat hk]; omega
    rw [hsh_out _ (by omega), hm7 _ (Or.inl hct_lt), hm6,
        hm5, hA1, setHalfword_frame _ _ _ (lo := 0x49c0) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)]; omega)
          (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) _ (Or.inl (by omega)),
        hm4, hm3, hA0, setHalfword_frame _ _ _ (lo := 0x49c0) (hi := 0x49d0) (by rw [carrySqA_toNat (by decide)])
          (by rw [carrySqA_toNat (by decide)]; omega) (by norm_num) (by norm_num) _ (Or.inl (by omega)),
        hm2, hm1 _ (Or.inl hct_lt), hm0]
    exact hct k hk

/-! ### Phase 4a: 3 chunks of `137^4` (`n = 37`, `1,122` steps / `1,860` cycles) -/

def hidigA (j : Nat) : Word := BitVec.ofNat 64 (0x4900 + j)

theorem hidigA_toNat {j : Nat} (hj : j < 180) : (hidigA j).toNat = 0x4900 + j :=
  bv_ofNat_toNat_of_lt (by omega)

theorem hidigA_ne {i j : Nat} (hi : i < 180) (hj : j < 180) (h : i ≠ j) : hidigA i ≠ hidigA j := by
  intro he; have := congrArg BitVec.toNat he; rw [hidigA_toNat hi, hidigA_toNat hj] at this; omega

def HidigAt (u : MachineState) (V n : Nat) : Prop :=
  ∀ j < n, (u.getByte (hidigA j)).toNat = hdig V j

theorem trunc8_ofNat_toNat {n : Nat} (hn : n < 256) : ((BitVec.ofNat 64 n).truncate 8).toNat = n := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt hn

def SplitInv0 (s0 : MachineState) (V k c m : Nat) (ls : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = 137#64 ∧ u.getReg .x7 = BitVec.ofNat 64 (4 - m) ∧
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + 4 * k + m) ∧
  u.getReg .x10 = BitVec.ofNat 64 (c / 137 ^ m) ∧
  u.getReg .x11 = 37#64 ∧ u.getReg .x18 = BitVec.ofNat 64 (3 - k) ∧
  LimbsAtN u 37 ls ∧ HidigAt u V (4 * k + m) ∧ SqAt u V ∧ CtrsAt u V 4 ∧ UsFrame s0 u

def ChunkInv0 (s0 : MachineState) (V k : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + 4 * k) ∧
  u.getReg .x11 = 37#64 ∧
  u.getReg .x18 = BitVec.ofNat 64 (3 - k) ∧
  (∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN u 37 ls ∧
    FracCodec.ofLimbs ls = V / (CTRP * SQP * 137 ^ (4 * k))) ∧
  HidigAt u V (4 * k) ∧ SqAt u V ∧ CtrsAt u V 4 ∧ UsFrame s0 u

theorem chunkD_val0 : (352275361 : Nat) = 137 ^ 4 := by norm_num

theorem us_split_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c m : Nat) (ls : List Nat)
    (hk : k < 3) (hm : m < 4) (hc : c = (V / (CTRP * SQP * 137 ^ (4 * k))) % 137 ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 63) (hinv : SplitInv0 s0 V k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 69 else pcU 63) ∧
      SplitInv0 s0 V k c (m + 1) ls v := by
  obtain ⟨h5, h7, h9, h10, h11, h18, hla, hhd, hsq, hct, hfr⟩ := hinv
  have hclt : c < 137 ^ 4 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hcq : c / 137 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hclt (by norm_num))
  have hst0 := symRun_reloc usS63 usI63 (CodeAt.sub codeAt_us 63 1 (by decide)) u hpc trivial
  set u0 := usS63.res.st.toState u (usS63.res.pc.eval u + (pcU 63 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP63 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM63 u _
  have hu0pc : u0.pc = pcU 64 := by simp only [hu0, SymState.toState_pc, usS63.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 137 ^ m) % 137) := by
    simp only [hu0, SymState.toState_getReg, usS63.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ 137 hcq (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (4 * k + m) := by rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (4 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 64 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12) rfl rfl
    u0 hu0pc (by rw [hse0]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hst2 := symRun_reloc usS65 usI65 (CodeAt.sub codeAt_us 65 4 (by decide)) u1 hpc1 trivial
  set v := usS65.res.st.toState u1 (usS65.res.pc.eval u1 + (pcU 65 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP65 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM65 u1 _
  have hu1x5 : u1.getReg .x5 = 137#64 := (hr1 .x5 (by simp)).trans ((hr0 .x5 (by decide)).trans h5)
  have hu1x7 : u1.getReg .x7 = BitVec.ofNat 64 (4 - m) := (hr1 .x7 (by simp)).trans ((hr0 .x7 (by decide)).trans h7)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 (0x4900 + 4 * k + m) := (hr1 .x9 (by simp)).trans ((hr0 .x9 (by decide)).trans h9)
  have hu1x10 : u1.getReg .x10 = BitVec.ofNat 64 (c / 137 ^ m) := (hr1 .x10 (by simp)).trans ((hr0 .x10 (by decide)).trans h10)
  have hm1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hdig : (c / 137 ^ m) % 137 = hdig V (4 * k + m) := by
    rw [hc, chunkDigit 137 _ m hm, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, hdig_g0 V (by omega)]
  have hmem_out : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49c0 ≤ a.toNat) → v.getMem a = u.getMem a := fun a ha => by
    rw [hm2, hm1, hse0, setByte_frame _ _ _ (lo := 0x4900) (hi := 0x49c0) (by rw [hidigA_toNat (by omega)]; omega)
      (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a ha, hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_,
    (hr2 .x5 (by decide)).trans hu1x5,
    by simp only [hv, SymState.toState_getReg, usS65.res, RegFile.get, E.eval, BinOp.eval, hu1x7, hm1bv],
    by simp only [hv, SymState.toState_getReg, usS65.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
       rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1,
    by simp only [hv, SymState.toState_getReg, usS65.res, RegFile.get, E.eval, BinOp.eval, hu1x10, hu1x5]
       rw [rv64_divu_ofNat' _ 137 hcq (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ],
    (hr2 .x11 (by decide)).trans ((hr1 .x11 (by simp)).trans ((hr0 .x11 (by decide)).trans h11)),
    (hr2 .x18 (by decide)).trans ((hr1 .x18 (by simp)).trans ((hr0 .x18 (by decide)).trans h18)),
    LimbsAtN.of_getMem (by norm_num) hla (fun a _ ha2 => hmem_out a (Or.inl ha2)), ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS65.res, E.eval, CmpOp.eval, BinOp.eval, hu1x7, hm1bv]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 4 - (m + 1) = 0 by omega]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (4 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_neg h0, bne_iff_ne.mpr hne]; simp only [↓reduceIte]; decide
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hje : j = 4 * k + m
    · subst hje; rw [getByte_setByte_eq, hu0x6, trunc8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)), hdig]
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hje), getByte_congr hm0]; exact hhd j (by omega)
  · intro j hj; unfold MachineState.getHalfword
    rw [hmem_out _ (Or.inr (by rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega))]; exact hsq j hj
  · intro j hj; rw [hmem_out _ (Or.inl (by rw [ctrW_toNat hj]; omega))]; exact hct j hj
  · exact ((hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)).step hsp (c := []) (by decide)
      (by decide) hr1 (fun a ha => by
        rw [hm1, hse0]
        exact setByte_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [hidigA_toNat (by omega)]; omega)
          (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a (by
            have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))).step hsp
      (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c : Nat) (ls : List Nat)
    (hk : k < 3) (hc : c = (V / (CTRP * SQP * 137 ^ (4 * k))) % 137 ^ 4) :
    ∀ r m, m + r = 4 → 1 ≤ r → ∀ u : MachineState, u.pc = pcU 63 → SplitInv0 s0 V k c m ls u →
      ∃ v, Steps verifyImage u (6 * r) (12 * r) v ∧ v.pc = pcU 69 ∧ SplitInv0 s0 V k c 4 ls v := by
  intro r
  induction r with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro m hmr _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter0 s0 hsp V k c m ls hk (by omega) hc u hpc hinv
    by_cases hr0 : r = 0
    · subst hr0
      have hm4 : m + 1 = 4 := by omega
      rw [if_pos hm4] at hpc1; rw [hm4] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k : Nat) (hk : k < 3)
    (u : MachineState) (hpc : u.pc = pcU 58) (hinv : ChunkInv0 s0 V k u) :
    ∃ v, Steps verifyImage u 373 619 v ∧ v.pc = (if k + 1 = 3 then pcU 71 else pcU 58) ∧
      ChunkInv0 s0 V (k + 1) v := by
  obtain ⟨h9, h11, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hsq, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS58 usI58 (CodeAt.sub codeAt_us 58 2 (by decide)) u hpc trivial
  set u0 := usS58.res.st.toState u (usS58.res.pc.eval u + (pcU 58 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP58 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM58 u _
  have hu0pc : u0.pc = pcU 60 := by simp only [hu0, SymState.toState_pc, usS58.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (137 ^ 4) := by
    simp only [hu0, SymState.toState_getReg, usS58.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hu1a0, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 60 0xe49ff0ef#32 0x1ffe48#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (137 ^ 4) 37 (by decide) (by decide) (by norm_num) (by norm_num)
    ls hlen hok (LimbsAtN.of_getMem (by norm_num) hla fun a _ _ => hm0 a) hu0a0
    (by rw [hr0 .x11 (by decide), h11])
  have hst2 := symRun_reloc usS61 usI61 (CodeAt.sub codeAt_us 61 2 (by decide)) u1 hpc1 trivial
  set u2 := usS61.res.st.toState u1 (usS61.res.pc.eval u1 + (pcU 61 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP61 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM61 u1 _
  have hu2pc : u2.pc = pcU 63 := by simp only [hu2, SymState.toState_pc, usS61.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hspec := FracCodec.divModLimbs32_spec (D := 137 ^ 4) (by decide) ls
  have hok' := (FracCodec.divModLimbs32_ok (D := 137 ^ 4) (by decide) (by decide) hok).1
  set c := (V / (CTRP * SQP * 137 ^ (4 * k))) % 137 ^ 4
  have hinvS : SplitInv0 s0 V k c 0 (FracCodec.divModLimbs32 (137 ^ 4) ls).1 u2 := by
    refine ⟨by simp only [hu2, SymState.toState_getReg, usS61.res, RegFile.get, E.eval],
      by simp only [hu2, SymState.toState_getReg, usS61.res, RegFile.get, E.eval],
      by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp,
      by rw [hr2 .x10 (by decide), hu1a0, hspec.2, hval]; simp [c],
      by rw [hr2 .x11 (by decide), hr1 .x11 (by decide), hr0 .x11 (by decide), h11],
      by rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18],
      LimbsAtN.of_getMem (by norm_num) hla1 (fun a _ _ => hm2 a),
      fun j hj => by
        unfold MachineState.getByte
        rw [hm2, hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)), hm0]
        exact hhd j hj,
      fun j hj => by
        unfold MachineState.getHalfword
        rw [hm2, hm1 _ (Or.inr (by rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega)), hm0]
        exact hsq j hj,
      fun j hj => by
        rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hj]; omega)), hm0]
        exact hct j hj,
      hfr2⟩
  obtain ⟨u3, hs3, hpc3, ⟨_, _, hu3x9, _, hu3x11, hu3x18, hla3, hhd3, hsq3, hct3, hfr3⟩⟩ :=
    us_split_loop0 s0 hsp V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hinvS
  have hst4 := symRun_reloc usS69 usI69 (CodeAt.sub codeAt_us 69 2 (by decide)) u3 hpc3 trivial
  set v := usS69.res.st.toState u3 (usS69.res.pc.eval u3 + (pcU 69 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP69 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM69 u3 _
  have hk1bv : BitVec.ofNat 64 (3 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (3 - (k + 1)) := by
    rw [show 3 - k = (3 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_,
    by rw [hr4 .x9 (by decide), hu3x9]; congr 1,
    (hr4 .x11 (by decide)).trans hu3x11,
    by simp only [hv, SymState.toState_getReg, usS69.res, RegFile.get, E.eval, BinOp.eval, hu3x18, hk1bv],
    ⟨_, by rw [FracCodec.length_divModLimbs32, hlen], hok', LimbsAtN.of_getMem (by norm_num) hla3 (fun a _ _ => hm4 a), ?_⟩,
    fun j hj => by rw [getByte_congr hm4]; exact hhd3 j (by omega),
    fun j hj => by rw [getHalfword_congr hm4]; exact hsq3 j hj,
    fun j hj => by rw [hm4]; exact hct3 j hj,
    hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, usS69.res, E.eval, CmpOp.eval, BinOp.eval, hu3x18, hk1bv]
    by_cases h0 : k + 1 = 3
    · rw [if_pos h0, show 3 - (k + 1) = 0 by omega]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (3 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_neg h0, bne_iff_ne.mpr hne]; simp only [↓reduceIte]; decide
  · rw [hspec.1, hval, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, show 4 * k + 4 = 4 * (k + 1) by omega]

theorem us_p4a (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 55)
    (h11 : u.getReg .x11 = 37#64)
    (hls : ∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN u 37 ls ∧
      FracCodec.ofLimbs ls = V / (CTRP * SQP))
    (hsq : SqAt u V) (hct : CtrsAt u V 4) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 1122 1860 v ∧ v.pc = pcU 71 ∧
      v.getReg .x9 = BitVec.ofNat 64 (0x4900 + 12) ∧
      (∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN v 37 ls ∧
        FracCodec.ofLimbs ls = V / (CTRP * SQP * 137 ^ 12)) ∧
      HidigAt v V 12 ∧ SqAt v V ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS55 usI55 (CodeAt.sub codeAt_us 55 3 (by decide)) u hpc trivial
  set u0 := usS55.res.st.toState u (usS55.res.pc.eval u + (pcU 55 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18] u u0 := SymState.regsPreserved usP55 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM55 u _
  have hu0pc : u0.pc = pcU 58 := by simp only [hu0, SymState.toState_pc, usS55.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨ls, hlen, hok, hla, hval⟩ := hls
  have hinv0 : ChunkInv0 s0 V 0 u0 := ⟨
    by simp only [hu0, SymState.toState_getReg, usS55.res, RegFile.get, E.eval, BinOp.eval],
    (hr0 .x11 (by decide)).trans h11,
    by simp only [hu0, SymState.toState_getReg, usS55.res, RegFile.get, E.eval],
    ⟨ls, hlen, hok, LimbsAtN.of_getMem (by norm_num) hla (fun a _ _ => hm0 a), by simpa using hval⟩,
    fun j hj => by omega, fun j hj => by rw [getHalfword_congr hm0]; exact hsq j hj,
    fun j hj => by rw [hm0]; exact hct j hj, hfr0⟩
  obtain ⟨u1, hs1, hpc1, hinv1⟩ := us_chunk_iter0 s0 hsp V 0 (by decide) u0 hu0pc hinv0
  rw [if_neg (by decide)] at hpc1
  obtain ⟨u2, hs2, hpc2, hinv2⟩ := us_chunk_iter0 s0 hsp V 1 (by decide) u1 hpc1 hinv1
  rw [if_neg (by decide)] at hpc2
  obtain ⟨v, hs3, hpc3, ⟨hv9, _, _, hls3, hhd3, hsq3, hct3, hfr3⟩⟩ := us_chunk_iter0 s0 hsp V 2 (by decide) u2 hpc2 hinv2
  rw [if_pos rfl] at hpc3
  exact ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hs3) rfl rfl, hpc3, hv9, hls3, hhd3, hsq3, hct3, hfr3⟩

/-! ### Phase 4b: staged `66^5` + limb-shrinking (`37 → 31 → 22 → 12`) + final `66^3` + final zero check -/

/-- Helper: check `LIMBS[lo..lo+cnt-1] == 0` and branch to `us_fail (183)` if nonzero. -/
theorem us_czl_branch (s0 : MachineState) (hsp : SpOK (s0.getReg .x2))
    (idx lo cnt : Nat) (hc1 : 1 ≤ cnt) (hb : lo + cnt ≤ 64)
    (w_jal : BitVec 32) (off_jal : BitVec 21) (hw : usLit[idx + 2]? = some w_jal)
    (hdec : decodeInstruction w_jal = some (.base (.JAL .x1 off_jal)))
    (htgt : pcU (idx + 2) + signExtend21 off_jal = AutoLayout.VR_PC_check_zero_limbs) (hidx : idx + 3 < 187)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u)
    (ls : List Nat) (hlen : ls.length = lo + cnt) (hok : FracCodec.LimbsOK ls) (hla : LimbsAtN u (lo + cnt) ls)
    (hload : ∃ u0, Steps verifyImage u 2 2 u0 ∧ u0.pc = pcU (idx + 2) ∧
      u0.getReg .x10 = BitVec.ofNat 64 lo ∧ u0.getReg .x11 = BitVec.ofNat 64 cnt ∧
      RegsPreserved [.x10, .x11] u u0 ∧ (∀ a, u0.getMem a = u.getMem a) ∧ UsFrame s0 u0)
    (hbne : ∀ u1 : MachineState, u1.pc = pcU (idx + 3) →
      ∃ v, Steps verifyImage u1 1 1 v ∧
        v.pc = (if u1.getReg .x10 = 0#64 then pcU (idx + 4) else pcU 183) ∧
        RegsPreserved [] u1 v ∧ (∀ a, v.getMem a = u1.getMem a)) :
    ∃ v, Steps verifyImage u (5 * cnt + 10) (5 * cnt + 10) v ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11] u v ∧ UsFrame s0 v ∧
      ((v.pc = pcU (idx + 4) ∧ FracCodec.ofLimbs (ls.take lo) = FracCodec.ofLimbs ls) ∨
       (v.pc = pcU 183 ∧ 2 ^ (32 * lo) ≤ FracCodec.ofLimbs ls)) := by
  obtain ⟨u0, hs0, hpc0, ha0, ha1, hr0, hm0, hfr0⟩ := hload
  obtain ⟨u1, hs1, hpc1, hcz, hr1, hm1, hfr1⟩ := us_call_czl s0 hsp (idx + 2) w_jal off_jal hw hdec htgt (by omega)
    u0 hpc0 hfr0 lo cnt hc1 hb ha0 ha1
  obtain ⟨v, hs2, hpc2, hr2, hm2⟩ := hbne u1 hpc1
  have hm_all : ∀ a, v.getMem a = u.getMem a := fun a => (hm2 a).trans ((hm1 a).trans (hm0 a))
  have hr_all : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11] u v :=
    ((hr0.trans hr1 (by decide) (by decide)).trans hr2 (fun _ h => h) (by simp))
  have hfr_v := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  refine ⟨v, Steps.of_eq ((hs0.trans hs1).trans hs2) (by ring) (by ring), hm_all, hr_all, hfr_v, ?_⟩
  by_cases hz : u1.getReg .x10 = 0#64
  · rw [if_pos hz] at hpc2
    left; refine ⟨hpc2, ofLimbs_eq_take_of_zero fun i hi1 hi2 => ?_⟩
    have h0 := hcz.mp hz i hi1 (by omega)
    have hl_i := hla i (by omega)
    rw [getWord32_congr hm0] at h0; rw [h0] at hl_i; exact hl_i.symm
  · rw [if_neg hz] at hpc2
    right; refine ⟨hpc2, ?_⟩
    have hnot : ¬ (∀ i, lo ≤ i → i < lo + cnt → u0.getWord32 (limbA i) = 0#32) := fun h => hz (hcz.mpr h)
    push Not at hnot
    obtain ⟨i, hi1, hi2, hne⟩ := hnot
    have hne_nat : ls.getD i 0 ≠ 0 := by
      intro h0; apply hne; apply BitVec.eq_of_toNat_eq
      rw [getWord32_congr hm0, hla i hi2, h0]; rfl
    have hge := ofLimbs_ge_of_ne_zero ls i (by omega) hne_nat
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hge

/-- Helper: run `a0 = n_chunks; a1 = n_limbs; call unpack_66_5_stage` for base-66 digits `[base..base + 5*nc)`. -/
theorem us_u66_stage (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat)
    (idx nc nl base : Nat)
    (hc1 : 1 ≤ nc) (hc_lt : nc < 2 ^ 32) (hn1 : 1 ≤ nl) (hn : nl ≤ 64)
    (hbase_lo : 12 ≤ base) (hbase_hi : base + 5 * nc ≤ 175)
    (w_jal : BitVec 32) (off_jal : BitVec 21) (hw : usLit[idx + 2]? = some w_jal)
    (hdec : decodeInstruction w_jal = some (.base (.JAL .x1 off_jal)))
    (htgt : pcU (idx + 2) + signExtend21 off_jal = AutoLayout.VR_PC_unpack_66_5_stage) (hidx : idx + 2 < 187)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 (0x4900 + base))
    (ls : List Nat) (hlen : ls.length = nl) (hok : FracCodec.LimbsOK ls) (hla : LimbsAtN u nl ls)
    (hval : FracCodec.ofLimbs ls = V / (CTRP * SQP * 137 ^ 12 * 66 ^ (base - 12)))
    (hhd : HidigAt u V base) (hsq : SqAt u V) (hct : CtrsAt u V 4)
    (hload : ∃ u0, Steps verifyImage u 2 2 u0 ∧ u0.pc = pcU (idx + 2) ∧
      u0.getReg .x10 = BitVec.ofNat 64 nc ∧ u0.getReg .x11 = BitVec.ofNat 64 nl ∧
      RegsPreserved [.x10, .x11] u u0 ∧ (∀ a, u0.getMem a = u.getMem a) ∧ UsFrame s0 u0) :
    ∃ v, Steps verifyImage u (nc * (9 * nl + 46) + 11) (nc * (15 * nl + 76) + 11) v ∧
      v.pc = pcU (idx + 3) ∧
      v.getReg .x9 = BitVec.ofNat 64 (0x4900 + (base + 5 * nc)) ∧
      (∃ ls' : List Nat, ls'.length = nl ∧ FracCodec.LimbsOK ls' ∧ LimbsAtN v nl ls' ∧
        FracCodec.ofLimbs ls' = V / (CTRP * SQP * 137 ^ 12 * 66 ^ (base + 5 * nc - 12))) ∧
      HidigAt v V (base + 5 * nc) ∧ SqAt v V ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  obtain ⟨u0, hs0, hpc0, ha0, ha1, hr0, hm0, hfr0⟩ := hload
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 (0x4900 + base) := (hr0 .x9 (by decide)).trans hx9
  obtain ⟨v, ls', hs1, hpc1, hlen', hok', hval', hla', hv9, hbd, hne, hmem_v, _, hfr1⟩ :=
    us_call_u66 s0 hsp (idx + 2) w_jal off_jal hw hdec htgt (by omega) u0 hpc0 hfr0
      nc nl (0x4900 + base) hc1 hc_lt hn1 hn (by omega) (by omega)
      ls hlen hok (LimbsAtN.of_getMem hn hla fun a _ _ => hm0 a) ha0 ha1 hu0x9
  refine ⟨v, Steps.of_eq (hs0.trans hs1) (by ring) (by ring), hpc1,
    by rw [hv9]; congr 1; omega,
    ⟨ls', hlen', hok', hla', ?_⟩, ?_, ?_, ?_, hfr1⟩
  · rw [hval', hval, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add]; congr 3; omega
  · intro j hj
    by_cases hjb : j < base
    · have hne_j : ∀ m < 5 * nc, hidigA j ≠ BitVec.ofNat 64 (0x4900 + base + m) := by
        intro m hm heq; have := congrArg BitVec.toNat heq
        rw [hidigA_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      rw [hne (hidigA j) (by rw [hidigA_toNat (by omega)]; omega) hne_j, getByte_congr hm0]
      exact hhd j hjb
    · have heq : hidigA j = BitVec.ofNat 64 (0x4900 + base + (j - base)) := by unfold hidigA; congr 1; omega
      rw [heq, hbd (j - base) (by omega), hval, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add,
          hdig_g1 V (by omega)]
      congr 4; omega
  · intro k hk
    unfold MachineState.getHalfword
    have hal : (alignToDword (carrySqA k)).toNat = 0x49c0 + (2 * k - (2 * k) % 8) := by
      rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega
    have hsp_lo := hsp.2.1
    rw [hmem_v _ (Or.inr (by omega)) (Or.inl (by omega)), hm0]
    exact hsq k hk
  · intro k hk
    have hct_lt : (ctrW k).toNat < 0x4800 := by rw [ctrW_toNat hk]; omega
    have hsp_lo := hsp.2.1
    rw [hmem_v _ (Or.inl hct_lt) (Or.inl (by omega)), hm0]
    exact hct k hk

/-- Final `3` base-66 digits (`66^3 = 287,496`, `n = 12`, indices `92..103`, `141` steps / `231` cycles). -/
def SplitInv3 (s0 : MachineState) (V c m : Nat) (ls : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = 66#64 ∧ u.getReg .x7 = BitVec.ofNat 64 (3 - m) ∧
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + 172 + m) ∧
  u.getReg .x10 = BitVec.ofNat 64 (c / 66 ^ m) ∧
  LimbsAtN u 12 ls ∧ HidigAt u V (172 + m) ∧ SqAt u V ∧ CtrsAt u V 4 ∧ UsFrame s0 u

theorem us_split_iter3 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V c m : Nat) (ls : List Nat)
    (hm : m < 3) (hc : c = (V / (CTRP * SQP * 137 ^ 12 * 66 ^ 160)) % 66 ^ 3)
    (u : MachineState) (hpc : u.pc = pcU 98) (hinv : SplitInv3 s0 V c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 3 then pcU 104 else pcU 98) ∧
      SplitInv3 s0 V c (m + 1) ls v := by
  obtain ⟨h5, h7, h9, h10, hla, hhd, hsq, hct, hfr⟩ := hinv
  have hclt : c < 66 ^ 3 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hcq : c / 66 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hclt (by norm_num))
  have hst0 := symRun_reloc usS98 usI98 (CodeAt.sub codeAt_us 98 1 (by decide)) u hpc trivial
  set u0 := usS98.res.st.toState u (usS98.res.pc.eval u + (pcU 98 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP98 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM98 u _
  have hu0pc : u0.pc = pcU 99 := by simp only [hu0, SymState.toState_pc, usS98.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 66 ^ m) % 66) := by
    simp only [hu0, SymState.toState_getReg, usS98.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ 66 hcq (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (172 + m) := by rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (172 + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 99 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12) rfl rfl
    u0 hu0pc (by rw [hse0]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hst2 := symRun_reloc usS100 usI100 (CodeAt.sub codeAt_us 100 4 (by decide)) u1 hpc1 trivial
  set v := usS100.res.st.toState u1 (usS100.res.pc.eval u1 + (pcU 100 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP100 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM100 u1 _
  have hu1x5 : u1.getReg .x5 = 66#64 := (hr1 .x5 (by simp)).trans ((hr0 .x5 (by decide)).trans h5)
  have hu1x7 : u1.getReg .x7 = BitVec.ofNat 64 (3 - m) := (hr1 .x7 (by simp)).trans ((hr0 .x7 (by decide)).trans h7)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 (0x4900 + 172 + m) := (hr1 .x9 (by simp)).trans ((hr0 .x9 (by decide)).trans h9)
  have hu1x10 : u1.getReg .x10 = BitVec.ofNat 64 (c / 66 ^ m) := (hr1 .x10 (by simp)).trans ((hr0 .x10 (by decide)).trans h10)
  have hm1bv : BitVec.ofNat 64 (3 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (3 - (m + 1)) := by
    rw [show 3 - m = (3 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hdig : (c / 66 ^ m) % 66 = hdig V (172 + m) := by
    rw [hc, chunkDigit3 66 _ m hm, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, hdig_g1 V (by omega)]
    congr 4; omega
  have hmem_out : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49c0 ≤ a.toNat) → v.getMem a = u.getMem a := fun a ha => by
    rw [hm2, hm1, hse0, setByte_frame _ _ _ (lo := 0x4900) (hi := 0x49c0) (by rw [hidigA_toNat (by omega)]; omega)
      (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a ha, hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_,
    (hr2 .x5 (by decide)).trans hu1x5,
    by simp only [hv, SymState.toState_getReg, usS100.res, RegFile.get, E.eval, BinOp.eval, hu1x7, hm1bv],
    by simp only [hv, SymState.toState_getReg, usS100.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
       rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1,
    by simp only [hv, SymState.toState_getReg, usS100.res, RegFile.get, E.eval, BinOp.eval, hu1x10, hu1x5]
       rw [rv64_divu_ofNat' _ 66 hcq (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ],
    LimbsAtN.of_getMem (by norm_num) hla (fun a _ ha2 => hmem_out a (Or.inl ha2)), ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS100.res, E.eval, CmpOp.eval, BinOp.eval, hu1x7, hm1bv]
    by_cases h0 : m + 1 = 3
    · rw [if_pos h0, show 3 - (m + 1) = 0 by omega]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (3 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_neg h0, bne_iff_ne.mpr hne]; simp only [↓reduceIte]; decide
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hje : j = 172 + m
    · subst hje; rw [getByte_setByte_eq, hu0x6, trunc8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)), hdig]
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hje), getByte_congr hm0]; exact hhd j (by omega)
  · intro j hj; unfold MachineState.getHalfword
    rw [hmem_out _ (Or.inr (by rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega))]; exact hsq j hj
  · intro j hj; rw [hmem_out _ (Or.inl (by rw [ctrW_toNat hj]; omega))]; exact hct j hj
  · exact ((hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)).step hsp (c := []) (by decide)
      (by decide) hr1 (fun a ha => by
        rw [hm1, hse0]
        exact setByte_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [hidigA_toNat (by omega)]; omega)
          (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a (by
            have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))).step hsp
      (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_sp3 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 92)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 (0x4900 + 172))
    (ls : List Nat) (hlen : ls.length = 12) (hok : FracCodec.LimbsOK ls) (hla : LimbsAtN u 12 ls)
    (hval : FracCodec.ofLimbs ls = V / (CTRP * SQP * 137 ^ 12 * 66 ^ 160))
    (hhd : HidigAt u V 172) (hsq : SqAt u V) (hct : CtrsAt u V 4) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 141 231 v ∧ v.pc = pcU 104 ∧
      (∃ ls' : List Nat, ls'.length = 12 ∧ FracCodec.LimbsOK ls' ∧ LimbsAtN v 12 ls' ∧
        FracCodec.ofLimbs ls' = V / smallRadices.prod) ∧
      HidigAt v V 175 ∧ SqAt v V ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS92 usI92 (CodeAt.sub codeAt_us 92 3 (by decide)) u hpc trivial
  set u0 := usS92.res.st.toState u (usS92.res.pc.eval u + (pcU 92 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP92 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM92 u _
  have hu0pc : u0.pc = pcU 95 := by simp only [hu0, SymState.toState_pc, usS92.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (66 ^ 3) := by
    simp only [hu0, SymState.toState_getReg, usS92.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 12 := by
    simp only [hu0, SymState.toState_getReg, usS92.res, RegFile.get, E.eval]
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hu1a0, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 95 0xdbdff0ef#32 0x1ffdbc#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (66 ^ 3) 12 (by decide) (by decide) (by norm_num) (by norm_num)
    ls hlen hok (LimbsAtN.of_getMem (by norm_num) hla fun a _ _ => hm0 a) hu0a0 hu0a1
  have hst2 := symRun_reloc usS96 usI96 (CodeAt.sub codeAt_us 96 2 (by decide)) u1 hpc1 trivial
  set u2 := usS96.res.st.toState u1 (usS96.res.pc.eval u1 + (pcU 96 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP96 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM96 u1 _
  have hu2pc : u2.pc = pcU 98 := by simp only [hu2, SymState.toState_pc, usS96.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hspec := FracCodec.divModLimbs32_spec (D := 66 ^ 3) (by decide) ls
  have hok' := (FracCodec.divModLimbs32_ok (D := 66 ^ 3) (by decide) (by decide) hok).1
  set c := (V / (CTRP * SQP * 137 ^ 12 * 66 ^ 160)) % 66 ^ 3
  have hinv0 : SplitInv3 s0 V c 0 (FracCodec.divModLimbs32 (66 ^ 3) ls).1 u2 := ⟨
    by simp only [hu2, SymState.toState_getReg, usS96.res, RegFile.get, E.eval],
    by simp only [hu2, SymState.toState_getReg, usS96.res, RegFile.get, E.eval],
    by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), hx9],
    by rw [hr2 .x10 (by decide), hu1a0, hspec.2, hval]; simp [c],
    LimbsAtN.of_getMem (by norm_num) hla1 (fun a _ _ => hm2 a),
    fun j hj => by
      unfold MachineState.getByte
      rw [hm2, hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)), hm0]
      exact hhd j hj,
    fun j hj => by
      unfold MachineState.getHalfword
      rw [hm2, hm1 _ (Or.inr (by rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega)), hm0]
      exact hsq j hj,
    fun j hj => by rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hj]; omega)), hm0]; exact hct j hj,
    hfr2⟩
  obtain ⟨u3, hs3, hpc3, hinv1⟩ := us_split_iter3 s0 hsp V c 0 _ (by decide) rfl u2 hu2pc hinv0
  rw [if_neg (by decide)] at hpc3
  obtain ⟨u4, hs4, hpc4, hinv2⟩ := us_split_iter3 s0 hsp V c 1 _ (by decide) rfl u3 hpc3 hinv1
  rw [if_neg (by decide)] at hpc4
  obtain ⟨v, hs5, hpc5, ⟨_, _, _, _, hla5, hhd5, hsq5, hct5, hfr5⟩⟩ :=
    us_split_iter3 s0 hsp V c 2 _ (by decide) rfl u4 hpc4 hinv2
  rw [if_pos rfl] at hpc5
  have hprod : CTRP * SQP * 137 ^ 12 * 66 ^ 160 * 66 ^ 3 = smallRadices.prod := by
    rw [smallRadices_prod]; unfold hiProd; rw [if_neg (by norm_num)]; ring
  refine ⟨v, Steps.of_eq (((((hst0.trans hs1).trans hst2).trans hs3).trans hs4).trans hs5) rfl rfl,
    hpc5, ⟨_, by rw [FracCodec.length_divModLimbs32, hlen], hok', hla5, ?_⟩, hhd5, hsq5, hct5, hfr5⟩
  rw [hspec.1, hval, Nat.div_div_eq_div_mul, hprod]

/-- Combined Phase 4b (`pcU 71`): either rejects to `pcU 183` (proving `smallRadices.prod ≤ V`, in `≤ 7937` steps /
    `≤ 13031` cycles) or accepts to `pcU 108` (proving `V < smallRadices.prod` and `HidigAt v V 175`, in exact
    `7,937` steps / `13,031` cycles). -/
theorem us_p4b (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 71)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 (0x4900 + 12))
    (hls : ∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN u 37 ls ∧
      FracCodec.ofLimbs ls = V / (CTRP * SQP * 137 ^ 12))
    (hhd : HidigAt u V 12) (hsq : SqAt u V) (hct : CtrsAt u V 4) (hfr : UsFrame s0 u) :
    ∃ v k c, Steps verifyImage u k c v ∧ k ≤ 7937 ∧ c ≤ 13031 ∧ UsFrame s0 v ∧
      ((v.pc = pcU 108 ∧ k = 7937 ∧ c = 13031 ∧ V < smallRadices.prod ∧
        HidigAt v V 175 ∧ SqAt v V ∧ CtrsAt v V 4) ∨
       (v.pc = pcU 183 ∧ smallRadices.prod ≤ V)) := by
  obtain ⟨ls0, hlen0, hok0, hla0, hval0⟩ := hls
  have hprod_eq : smallRadices.prod = CTRP * SQP * 137 ^ 12 * 66 ^ 163 := by
    rw [smallRadices_prod]; unfold hiProd; rw [if_neg (by norm_num)]; ring
  have hdiv_ge : ∀ (A B : Nat), 0 < A → B ≤ V / A → A * B ≤ V := fun A B hA h => by
    have h1 := Nat.mul_le_mul_left A h
    exact le_trans h1 (Nat.mul_div_le V A)
  -- Check 1: limbs 31..36 (idx 71..74, 40 s/c)
  obtain ⟨u1, hs1, hm1, hr1, hfr1, hres1⟩ := us_czl_branch s0 hsp 71 31 6 (by decide) (by decide)
    0xe5dff0ef#32 0x1ffe5c#21 rfl rfl (by decide) (by decide) u hpc hfr ls0 hlen0 hok0 hla0
    (by
      have hst := symRun_reloc usS71 usI71 (CodeAt.sub codeAt_us 71 2 (by decide)) u hpc trivial
      set w := usS71.res.st.toState u (usS71.res.pc.eval u + (pcU 71 - 0x1000#64))
      have hr : RegsPreserved [.x10, .x11] u w := SymState.regsPreserved usP71 u _
      have hm : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil usM71 u _
      exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS71.res, E.eval]; decide,
        by simp only [w, SymState.toState_getReg, usS71.res, RegFile.get, E.eval],
        by simp only [w, SymState.toState_getReg, usS71.res, RegFile.get, E.eval],
        hr, hm, hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
    (by
      intro w hwpc
      have hst := symRun_reloc usS74 usI74 (CodeAt.sub codeAt_us 74 1 (by decide)) w hwpc trivial
      set v := usS74.res.st.toState w (usS74.res.pc.eval w + (pcU 74 - 0x1000#64))
      refine ⟨v, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved usP74 w _, SymState.memEq_of_nil usM74 w _⟩
      simp only [v, SymState.toState_pc, usS74.res, E.eval, CmpOp.eval]
      by_cases hz : w.getReg .x10 = 0#64
      · rw [if_pos hz]; simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      · rw [if_neg hz]; simp only [bne_iff_ne.mpr hz, ↓reduceIte]; decide)
  rcases hres1 with ⟨hpc1, htake1⟩ | ⟨hpc1, hge1⟩
  swap
  · refine ⟨u1, 40, 40, Steps.of_eq hs1 rfl rfl, by decide, by decide, hfr1, Or.inr ⟨hpc1, ?_⟩⟩
    rw [hprod_eq]
    have hq : 66 ^ 163 ≤ V / (CTRP * SQP * 137 ^ 12) := le_trans (le_of_lt shrink_bound_31) (hval0 ▸ hge1)
    exact hdiv_ge _ _ (by have := ctrProd_pos 4; have := sqProd_pos 5; unfold CTRP SQP; positivity) hq
  -- Stage 1: unpack_66_5_stage(10, 31) at idx 75..77 (3261 s / 5421 c)
  obtain ⟨u2, hs2, hpc2, hu2x9, ⟨ls1, hlen1, hok1, hla1, hval1⟩, hhd2, hsq2, hct2, hfr2⟩ :=
    us_u66_stage s0 hsp V 75 10 31 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      0xe79ff0ef#32 0x1ffe78#21 rfl rfl (by decide) (by decide) u1 hpc1 hfr1
      ((hr1 .x9 (by decide)).trans hx9) (ls0.take 31) (by simp [hlen0]) (limbsOK_take hok0 31)
      ((LimbsAtN.of_getMem (by norm_num) hla0 fun a _ _ => hm1 a).take (by decide))
      (by rw [htake1, hval0]; simp)
      (fun j hj => by rw [getByte_congr hm1]; exact hhd j hj)
      (fun j hj => by rw [getHalfword_congr hm1]; exact hsq j hj)
      (fun j hj => by rw [hm1]; exact hct j hj)
      (by
        have hst := symRun_reloc usS75 usI75 (CodeAt.sub codeAt_us 75 2 (by decide)) u1 hpc1 trivial
        set w := usS75.res.st.toState u1 (usS75.res.pc.eval u1 + (pcU 75 - 0x1000#64))
        have hr : RegsPreserved [.x10, .x11] u1 w := SymState.regsPreserved usP75 u1 _
        have hm : ∀ a, w.getMem a = u1.getMem a := SymState.memEq_of_nil usM75 u1 _
        exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS75.res, E.eval]; decide,
          by simp only [w, SymState.toState_getReg, usS75.res, RegFile.get, E.eval],
          by simp only [w, SymState.toState_getReg, usS75.res, RegFile.get, E.eval],
          hr, hm, hfr1.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
  -- Check 2: limbs 22..30 (idx 78..81, 55 s/c)
  obtain ⟨u3, hs3, hm3, hr3, hfr3, hres3⟩ := us_czl_branch s0 hsp 78 22 9 (by decide) (by decide)
    0xe41ff0ef#32 0x1ffe40#21 rfl rfl (by decide) (by decide) u2 hpc2 hfr2 ls1 hlen1 hok1 hla1
    (by
      have hst := symRun_reloc usS78 usI78 (CodeAt.sub codeAt_us 78 2 (by decide)) u2 hpc2 trivial
      set w := usS78.res.st.toState u2 (usS78.res.pc.eval u2 + (pcU 78 - 0x1000#64))
      have hr : RegsPreserved [.x10, .x11] u2 w := SymState.regsPreserved usP78 u2 _
      have hm : ∀ a, w.getMem a = u2.getMem a := SymState.memEq_of_nil usM78 u2 _
      exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS78.res, E.eval]; decide,
        by simp only [w, SymState.toState_getReg, usS78.res, RegFile.get, E.eval],
        by simp only [w, SymState.toState_getReg, usS78.res, RegFile.get, E.eval],
        hr, hm, hfr2.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
    (by
      intro w hwpc
      have hst := symRun_reloc usS81 usI81 (CodeAt.sub codeAt_us 81 1 (by decide)) w hwpc trivial
      set v := usS81.res.st.toState w (usS81.res.pc.eval w + (pcU 81 - 0x1000#64))
      refine ⟨v, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved usP81 w _, SymState.memEq_of_nil usM81 w _⟩
      simp only [v, SymState.toState_pc, usS81.res, E.eval, CmpOp.eval]
      by_cases hz : w.getReg .x10 = 0#64
      · rw [if_pos hz]; simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      · rw [if_neg hz]; simp only [bne_iff_ne.mpr hz, ↓reduceIte]; decide)
  rcases hres3 with ⟨hpc3, htake3⟩ | ⟨hpc3, hge3⟩
  swap
  · refine ⟨u3, 40 + 3261 + 55, 40 + 5421 + 55, Steps.of_eq ((hs1.trans hs2).trans hs3) rfl rfl,
      by decide, by decide, hfr3, Or.inr ⟨hpc3, ?_⟩⟩
    rw [hprod_eq, show CTRP * SQP * 137 ^ 12 * 66 ^ 163 = (CTRP * SQP * 137 ^ 12 * 66 ^ 50) * 66 ^ 113 by ring]
    have hq : 66 ^ 113 ≤ V / (CTRP * SQP * 137 ^ 12 * 66 ^ 50) := le_trans (le_of_lt shrink_bound_22) (hval1 ▸ hge3)
    exact hdiv_ge _ _ (by have := ctrProd_pos 4; have := sqProd_pos 5; unfold CTRP SQP; positivity) hq
  -- Stage 2: unpack_66_5_stage(10, 22) at idx 82..84 (2451 s / 4071 c)
  obtain ⟨u4, hs4, hpc4, hu4x9, ⟨ls2, hlen2, hok2, hla2, hval2⟩, hhd4, hsq4, hct4, hfr4⟩ :=
    us_u66_stage s0 hsp V 82 10 22 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      0xe5dff0ef#32 0x1ffe5c#21 rfl rfl (by decide) (by decide) u3 hpc3 hfr3
      ((hr3 .x9 (by decide)).trans hu2x9) (ls1.take 22) (by simp [hlen1]) (limbsOK_take hok1 22)
      ((LimbsAtN.of_getMem (by norm_num) hla1 fun a _ _ => hm3 a).take (by decide))
      (by rw [htake3, hval1])
      (fun j hj => by rw [getByte_congr hm3]; exact hhd2 j hj)
      (fun j hj => by rw [getHalfword_congr hm3]; exact hsq2 j hj)
      (fun j hj => by rw [hm3]; exact hct2 j hj)
      (by
        have hst := symRun_reloc usS82 usI82 (CodeAt.sub codeAt_us 82 2 (by decide)) u3 hpc3 trivial
        set w := usS82.res.st.toState u3 (usS82.res.pc.eval u3 + (pcU 82 - 0x1000#64))
        have hr : RegsPreserved [.x10, .x11] u3 w := SymState.regsPreserved usP82 u3 _
        have hm : ∀ a, w.getMem a = u3.getMem a := SymState.memEq_of_nil usM82 u3 _
        exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS82.res, E.eval]; decide,
          by simp only [w, SymState.toState_getReg, usS82.res, RegFile.get, E.eval],
          by simp only [w, SymState.toState_getReg, usS82.res, RegFile.get, E.eval],
          hr, hm, hfr3.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
  -- Check 3: limbs 12..21 (idx 85..88, 60 s/c)
  obtain ⟨u5, hs5, hm5, hr5, hfr5, hres5⟩ := us_czl_branch s0 hsp 85 12 10 (by decide) (by decide)
    0xe25ff0ef#32 0x1ffe24#21 rfl rfl (by decide) (by decide) u4 hpc4 hfr4 ls2 hlen2 hok2 hla2
    (by
      have hst := symRun_reloc usS85 usI85 (CodeAt.sub codeAt_us 85 2 (by decide)) u4 hpc4 trivial
      set w := usS85.res.st.toState u4 (usS85.res.pc.eval u4 + (pcU 85 - 0x1000#64))
      have hr : RegsPreserved [.x10, .x11] u4 w := SymState.regsPreserved usP85 u4 _
      have hm : ∀ a, w.getMem a = u4.getMem a := SymState.memEq_of_nil usM85 u4 _
      exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS85.res, E.eval]; decide,
        by simp only [w, SymState.toState_getReg, usS85.res, RegFile.get, E.eval],
        by simp only [w, SymState.toState_getReg, usS85.res, RegFile.get, E.eval],
        hr, hm, hfr4.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
    (by
      intro w hwpc
      have hst := symRun_reloc usS88 usI88 (CodeAt.sub codeAt_us 88 1 (by decide)) w hwpc trivial
      set v := usS88.res.st.toState w (usS88.res.pc.eval w + (pcU 88 - 0x1000#64))
      refine ⟨v, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved usP88 w _, SymState.memEq_of_nil usM88 w _⟩
      simp only [v, SymState.toState_pc, usS88.res, E.eval, CmpOp.eval]
      by_cases hz : w.getReg .x10 = 0#64
      · rw [if_pos hz]; simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      · rw [if_neg hz]; simp only [bne_iff_ne.mpr hz, ↓reduceIte]; decide)
  rcases hres5 with ⟨hpc5, htake5⟩ | ⟨hpc5, hge5⟩
  swap
  · refine ⟨u5, 40 + 3261 + 55 + 2451 + 60, 40 + 5421 + 55 + 4071 + 60,
      Steps.of_eq ((((hs1.trans hs2).trans hs3).trans hs4).trans hs5) rfl rfl,
      by decide, by decide, hfr5, Or.inr ⟨hpc5, ?_⟩⟩
    rw [hprod_eq, show CTRP * SQP * 137 ^ 12 * 66 ^ 163 = (CTRP * SQP * 137 ^ 12 * 66 ^ 100) * 66 ^ 63 by ring]
    have hq : 66 ^ 63 ≤ V / (CTRP * SQP * 137 ^ 12 * 66 ^ 100) := le_trans (le_of_lt shrink_bound_12) (hval2 ▸ hge5)
    exact hdiv_ge _ _ (by have := ctrProd_pos 4; have := sqProd_pos 5; unfold CTRP SQP; positivity) hq
  -- Stage 3: unpack_66_5_stage(12, 12) at idx 89..91 (1859 s / 3083 c)
  obtain ⟨u6, hs6, hpc6, hu6x9, ⟨ls3, hlen3, hok3, hla3, hval3⟩, hhd6, hsq6, hct6, hfr6⟩ :=
    us_u66_stage s0 hsp V 89 12 12 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      0xe41ff0ef#32 0x1ffe40#21 rfl rfl (by decide) (by decide) u5 hpc5 hfr5
      ((hr5 .x9 (by decide)).trans hu4x9) (ls2.take 12) (by simp [hlen2]) (limbsOK_take hok2 12)
      ((LimbsAtN.of_getMem (by norm_num) hla2 fun a _ _ => hm5 a).take (by decide))
      (by rw [htake5, hval2])
      (fun j hj => by rw [getByte_congr hm5]; exact hhd4 j hj)
      (fun j hj => by rw [getHalfword_congr hm5]; exact hsq4 j hj)
      (fun j hj => by rw [hm5]; exact hct4 j hj)
      (by
        have hst := symRun_reloc usS89 usI89 (CodeAt.sub codeAt_us 89 2 (by decide)) u5 hpc5 trivial
        set w := usS89.res.st.toState u5 (usS89.res.pc.eval u5 + (pcU 89 - 0x1000#64))
        have hr : RegsPreserved [.x10, .x11] u5 w := SymState.regsPreserved usP89 u5 _
        have hm : ∀ a, w.getMem a = u5.getMem a := SymState.memEq_of_nil usM89 u5 _
        exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS89.res, E.eval]; decide,
          by simp only [w, SymState.toState_getReg, usS89.res, RegFile.get, E.eval],
          by simp only [w, SymState.toState_getReg, usS89.res, RegFile.get, E.eval],
          hr, hm, hfr5.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
  -- Final 3 base-66 digits (idx 92..103, 141 s / 231 c)
  obtain ⟨u7, hs7, hpc7, ⟨ls4, hlen4, hok4, hla4, hval4⟩, hhd7, hsq7, hct7, hfr7⟩ :=
    us_sp3 s0 hsp V u6 hpc6 hu6x9 ls3 hlen3 hok3 hla3 hval3 hhd6 hsq6 hct6 hfr6
  -- Final zero check: limbs 0..11 (idx 104..107, 70 s/c)
  obtain ⟨v, hs8, hm8, _, hfr8, hres8⟩ := us_czl_branch s0 hsp 104 0 12 (by decide) (by decide)
    0xdd9ff0ef#32 0x1ffdd8#21 rfl rfl (by decide) (by decide) u7 hpc7 hfr7 ls4 hlen4 hok4 hla4
    (by
      have hst := symRun_reloc usS104 usI104 (CodeAt.sub codeAt_us 104 2 (by decide)) u7 hpc7 trivial
      set w := usS104.res.st.toState u7 (usS104.res.pc.eval u7 + (pcU 104 - 0x1000#64))
      have hr : RegsPreserved [.x10, .x11] u7 w := SymState.regsPreserved usP104 u7 _
      have hm : ∀ a, w.getMem a = u7.getMem a := SymState.memEq_of_nil usM104 u7 _
      exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS104.res, E.eval]; decide,
        by simp only [w, SymState.toState_getReg, usS104.res, RegFile.get, E.eval],
        by simp only [w, SymState.toState_getReg, usS104.res, RegFile.get, E.eval],
        hr, hm, hfr7.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
    (by
      intro w hwpc
      have hst := symRun_reloc usS107 usI107 (CodeAt.sub codeAt_us 107 1 (by decide)) w hwpc trivial
      set v := usS107.res.st.toState w (usS107.res.pc.eval w + (pcU 107 - 0x1000#64))
      refine ⟨v, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved usP107 w _, SymState.memEq_of_nil usM107 w _⟩
      simp only [v, SymState.toState_pc, usS107.res, E.eval, CmpOp.eval]
      by_cases hz : w.getReg .x10 = 0#64
      · rw [if_pos hz]; simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      · rw [if_neg hz]; simp only [bne_iff_ne.mpr hz, ↓reduceIte]; decide)
  have hall := ((((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hs6).trans hs7).trans hs8
  have hprod_pos : 0 < smallRadices.prod := FracCodec.prod_pos smallRadices_pos
  rcases hres8 with ⟨hpc8, htake8⟩ | ⟨hpc8, hge8⟩
  · have hz : V / smallRadices.prod = 0 := by rw [← hval4, ← htake8]; rfl
    have hlt : V < smallRadices.prod := by
      rcases Nat.div_eq_zero_iff.mp hz with h | h
      · omega
      · exact h
    exact ⟨v, 7937, 13031, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hfr8, Or.inl ⟨hpc8, rfl, rfl, hlt,
      fun j hj => by rw [getByte_congr hm8]; exact hhd7 j hj,
      fun j hj => by rw [getHalfword_congr hm8]; exact hsq7 j hj,
      fun j hj => by rw [hm8]; exact hct7 j hj⟩⟩
  · have hge : smallRadices.prod ≤ V := by
      have h1 : 1 ≤ V / smallRadices.prod := by rw [← hval4]; simpa using hge8
      exact le_trans (by omega : smallRadices.prod ≤ smallRadices.prod * 1) (hdiv_ge _ _ hprod_pos h1)
    exact ⟨v, 7937, 13031, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hfr8, Or.inr ⟨hpc8, hge⟩⟩

/-! ### Phase 5: walk the `181` wire nodes (`13,342` steps / cycles) -/

/-- Wire node `i < 181` assembled by `unpack_sig` from `sig` and `V = SMALL`. -/
def wireNode (sig : Bytes S_BYTES) (V i : Nat) : Node :=
  if i < 12 then slotOfParts (sig.extractLsb' (wirePos i) 121) (hdig V i)
  else if i = 12 then (sig.extractLsb' 2636 94).setWidth 129
  else if i < 141 then chainOfParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1))
  else match narrCarryLayer i with
    | some l => ofParts (sig.extractLsb' (wirePos i) (htCarryRawBits l)) (sqdig V l)
    | none => if i = 180 then ofParts (sig.extractLsb' (wirePos i) HMSG_CARRY_RAW_BITS) (sqdig V 4)
              else merkleOfParts (sig.extractLsb' (wirePos i) 121) (hdig V (hcount i))

def WalkInv (s0 : MachineState) (sig : Bytes S_BYTES) (V i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) ∧
  u.getReg .x20 = BitVec.ofNat 64 181 ∧
  HidigAt u V 175 ∧ SqAt u V ∧ CtrsAt u V 4 ∧
  (∀ j < i, NarrAtVer u j (wireNode sig V j)) ∧ UsFrame s0 u

def wchkCost (i : Nat) : Nat :=
  if i = 12 then 2 else if i = 144 then 4 else if i = 153 then 6
  else if i = 162 then 8 else if i = 172 then 10 else 12

def wcost (i : Nat) : Nat :=
  if i = 12 then 53
  else if i = 144 then 63 else if i = 153 then 65 else if i = 162 then 67 else if i = 172 then 69
  else if i = 180 then 70 else 74

private theorem bv_beq_ofNat_eq {i c : Nat} (hi : i < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 i == BitVec.ofNat 64 c) = decide (i = c) := by
  by_cases h : i = c
  · subst h; simp
  · have hne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 c := by
      intro he; apply h; have := congrArg BitVec.toNat he
      rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hc] at this
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]

def walkClobMid : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x21, .x28, .x29]

theorem us_walk_disp (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (i : Nat) (hi : i < 181)
    (u : MachineState) (hpc : u.pc = pcU 117) (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u (wchkCost i) (wchkCost i) v ∧
      v.pc = (if i = 12 then pcU 171
              else if i = 144 then pcU 146 else if i = 153 then pcU 149
              else if i = 162 then pcU 152 else if i = 172 then pcU 155
              else if i = 180 then pcU 158 else pcU 129) ∧
      RegsPreserved [.x5] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS117 usI117 (CodeAt.sub codeAt_us 117 2 (by decide)) u hpc trivial
  set u0 := usS117.res.st.toState u (usS117.res.pc.eval u + (pcU 117 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved usP117 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM117 u _
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := (hr0 .x9 (by decide)).trans h9
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  by_cases h12 : i = 12
  · subst h12
    exact ⟨u0, Steps.of_eq hst0 rfl rfl,
      by simp only [hu0, SymState.toState_pc, usS117.res, E.eval, CmpOp.eval, h9]; decide, hr0, hm0, hfr0⟩
  have hu0pc : u0.pc = pcU 119 := by
    simp only [hu0, SymState.toState_pc, usS117.res, E.eval, CmpOp.eval, h9,
      show (12#64 : Word) = BitVec.ofNat 64 12 from rfl, @bv_beq_ofNat_eq i 12 (by omega) (by norm_num), h12,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst1 := symRun_reloc usS119 usI119 (CodeAt.sub codeAt_us 119 2 (by decide)) u0 hu0pc trivial
  set u1 := usS119.res.st.toState u0 (usS119.res.pc.eval u0 + (pcU 119 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] u u1 := (RegsPreserved.sigCat hr0 (SymState.regsPreserved usP119 u0 _)).mono (by decide)
  have hm1 : ∀ a, u1.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM119 u0 _ a).trans (hm0 a)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans h9
  have hfr1 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  by_cases h144 : i = 144
  · subst h144
    exact ⟨u1, Steps.of_eq (hst0.trans hst1) rfl rfl,
      by simp only [hu1, SymState.toState_pc, usS119.res, E.eval, CmpOp.eval, hu0x9]; decide, hr1, hm1, hfr1⟩
  have hu1pc : u1.pc = pcU 121 := by
    simp only [hu1, SymState.toState_pc, usS119.res, E.eval, CmpOp.eval, hu0x9,
      show (144#64 : Word) = BitVec.ofNat 64 144 from rfl, @bv_beq_ofNat_eq i 144 (by omega) (by norm_num), h144,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst2 := symRun_reloc usS121 usI121 (CodeAt.sub codeAt_us 121 2 (by decide)) u1 hu1pc trivial
  set u2 := usS121.res.st.toState u1 (usS121.res.pc.eval u1 + (pcU 121 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5] u u2 := (RegsPreserved.sigCat hr1 (SymState.regsPreserved usP121 u1 _)).mono (by decide)
  have hm2 : ∀ a, u2.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM121 u1 _ a).trans (hm1 a)
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := (hr2 .x9 (by decide)).trans h9
  have hfr2 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  by_cases h153 : i = 153
  · subst h153
    exact ⟨u2, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl,
      by simp only [hu2, SymState.toState_pc, usS121.res, E.eval, CmpOp.eval, hu1x9]; decide, hr2, hm2, hfr2⟩
  have hu2pc : u2.pc = pcU 123 := by
    simp only [hu2, SymState.toState_pc, usS121.res, E.eval, CmpOp.eval, hu1x9,
      show (153#64 : Word) = BitVec.ofNat 64 153 from rfl, @bv_beq_ofNat_eq i 153 (by omega) (by norm_num), h153,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst3 := symRun_reloc usS123 usI123 (CodeAt.sub codeAt_us 123 2 (by decide)) u2 hu2pc trivial
  set u3 := usS123.res.st.toState u2 (usS123.res.pc.eval u2 + (pcU 123 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x5] u u3 := (RegsPreserved.sigCat hr2 (SymState.regsPreserved usP123 u2 _)).mono (by decide)
  have hm3 : ∀ a, u3.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM123 u2 _ a).trans (hm2 a)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans h9
  have hfr3 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  by_cases h162 : i = 162
  · subst h162
    exact ⟨u3, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl,
      by simp only [hu3, SymState.toState_pc, usS123.res, E.eval, CmpOp.eval, hu2x9]; decide, hr3, hm3, hfr3⟩
  have hu3pc : u3.pc = pcU 125 := by
    simp only [hu3, SymState.toState_pc, usS123.res, E.eval, CmpOp.eval, hu2x9,
      show (162#64 : Word) = BitVec.ofNat 64 162 from rfl, @bv_beq_ofNat_eq i 162 (by omega) (by norm_num), h162,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst4 := symRun_reloc usS125 usI125 (CodeAt.sub codeAt_us 125 2 (by decide)) u3 hu3pc trivial
  set u4 := usS125.res.st.toState u3 (usS125.res.pc.eval u3 + (pcU 125 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x5] u u4 := (RegsPreserved.sigCat hr3 (SymState.regsPreserved usP125 u3 _)).mono (by decide)
  have hm4 : ∀ a, u4.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM125 u3 _ a).trans (hm3 a)
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := (hr4 .x9 (by decide)).trans h9
  have hfr4 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  by_cases h172 : i = 172
  · subst h172
    exact ⟨u4, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) rfl rfl,
      by simp only [hu4, SymState.toState_pc, usS125.res, E.eval, CmpOp.eval, hu3x9]; decide, hr4, hm4, hfr4⟩
  have hu4pc : u4.pc = pcU 127 := by
    simp only [hu4, SymState.toState_pc, usS125.res, E.eval, CmpOp.eval, hu3x9,
      show (172#64 : Word) = BitVec.ofNat 64 172 from rfl, @bv_beq_ofNat_eq i 172 (by omega) (by norm_num), h172,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst5 := symRun_reloc usS127 usI127 (CodeAt.sub codeAt_us 127 2 (by decide)) u4 hu4pc trivial
  set u5 := usS127.res.st.toState u4 (usS127.res.pc.eval u4 + (pcU 127 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x5] u u5 := (RegsPreserved.sigCat hr4 (SymState.regsPreserved usP127 u4 _)).mono (by decide)
  have hm5 : ∀ a, u5.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM127 u4 _ a).trans (hm4 a)
  have hfr5 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  have hchk12 : wchkCost i = 12 := by simp [wchkCost, h12, h144, h153, h162, h172]
  by_cases h180 : i = 180
  · subst h180
    exact ⟨u5, Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5) rfl rfl,
      by simp only [hu5, SymState.toState_pc, usS127.res, E.eval, CmpOp.eval, hu4x9]; decide, hr5, hm5, hfr5⟩
  · refine ⟨u5, Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5)
      (by rw [hchk12]; rfl) (by rw [hchk12]; rfl), ?_, hr5, hm5, hfr5⟩
    simp only [h12, h144, h153, h162, h172, h180, ↓reduceIte, hu5, SymState.toState_pc, usS127.res, E.eval, CmpOp.eval,
      hu4x9, show (180#64 : Word) = BitVec.ofNat 64 180 from rfl, @bv_beq_ofNat_eq i 180 (by omega) (by norm_num),
      decide_false, Bool.false_eq_true]; decide

/-- Shared `us_carry` body (`pcU 160 → pcU 177`, `26` steps / cycles) reading `u16` `sq` via `lhu` from `carrySqA k`. -/
theorem us_walk_carry (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i k rb : Nat) (hi : i < 181) (hk : k < 5)
    (hrb_b : 1 ≤ rb ∧ rb ≤ 64) (hpos_ok : wirePos i + 64 + rb ≤ 23104)
    (hpos_eq : wirePos (i + 1) = wirePos i + 64 + rb)
    (u : MachineState) (hpc : u.pc = pcU 160)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (2 * k))
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (h21 : u.getReg .x21 = BitVec.ofNat 64 rb)
    (hsq : SqAt u V) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 26 26 v ∧ v.pc = pcU 177 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) rb) ∧
      v.getReg .x16 = BitVec.ofNat 64 (sqdig V k) ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      RegsPreserved walkClobMid u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  -- [160..162] t1 = 0x49c0 + t0
  have hst0 := symRun_reloc usS160 usI160 (CodeAt.sub codeAt_us 160 3 (by decide)) u hpc trivial
  set u0 := usS160.res.st.toState u (usS160.res.pc.eval u + (pcU 160 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP160 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM160 u _
  have hu0pc : u0.pc = pcU 163 := by simp only [hu0, SymState.toState_pc, usS160.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = carrySqA k := by
    simp only [hu0, SymState.toState_getReg, usS160.res, RegFile.get, E.eval, BinOp.eval, h5]
    have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> decide
  -- [163] lhu a6, 0(t1)
  have hse0 : u0.getReg .x6 + signExtend12 0#12 = carrySqA k := by
    rw [hu0x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u1, hs1, hpc1, hx16, hr1, hm1⟩ := step_lhu codeAt_us 163 0x00035803#32 (rd := .x16) (rs := .x6) (off := 0#12)
    rfl rfl (by decide) u0 hu0pc (by rw [hse0]; exact carrySqA_valid (by omega))
  have hu1x16 : u1.getReg .x16 = BitVec.ofNat 64 (sqdig V k) := by
    rw [hx16, hse0]
    have hlt16 : sqdig V k < 2 ^ 16 := lt_trans (sqdig_lt V k) (by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide)
    exact zeroExtend64_getHalfword_eq hlt16 (by rw [getHalfword_congr hm0]; exact hsq k hk)
  -- [164..165] a0 = s2 + 64; a1 = s5
  have hst2 := symRun_reloc usS164 usI164 (CodeAt.sub codeAt_us 164 2 (by decide)) u1 hpc1 trivial
  set u2 := usS164.res.st.toState u1 (usS164.res.pc.eval u1 + (pcU 164 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved usP164 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM164 u1 _
  have hu2pc : u2.pc = pcU 166 := by simp only [hu2, SymState.toState_pc, usS164.res, E.eval]; decide
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr1 .x18 (by decide)).trans ((hr0 .x18 (by decide)).trans h18)
  have hu1x21 : u1.getReg .x21 = BitVec.ofNat 64 rb := (hr1 .x21 (by decide)).trans ((hr0 .x21 (by decide)).trans h21)
  have hfr2 := ((hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)).step hsp
    (c := [.x16]) (by decide) (by decide) hr1 (fun a _ => hm1 a)).step hsp
    (c := [.x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  -- [166] get_bits(wirePos i + 64, rb)
  obtain ⟨u3, hs3, hpc3, hx12, hr3, hm3, hfr3⟩ := us_call_getbits s0 hsp sig hsig 166 0xc65ff0ef#32 0x1ffc64#21
    rfl rfl (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i + 64) rb hrb_b.1 hrb_b.2 hpos_ok
    (by simp only [hu2, SymState.toState_getReg, usS164.res, RegFile.get, E.eval, BinOp.eval, hu1x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu2, SymState.toState_getReg, usS164.res, RegFile.get, E.eval, hu1x21])
  -- [167..170] a5 = a2; s2 += s5 + 64; j 177
  have hst4 := symRun_reloc usS167 usI167 (CodeAt.sub codeAt_us 167 4 (by decide)) u3 hpc3 trivial
  set v := usS167.res.st.toState u3 (usS167.res.pc.eval u3 + (pcU 167 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x15, .x18] u3 v := SymState.regsPreserved usP167 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM167 u3 _
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS167.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, usS167.res, RegFile.get, E.eval, hx12],
    (hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans hu1x16)),
    by simp only [hv, SymState.toState_getReg, usS167.res, RegFile.get, E.eval, BinOp.eval]
       rw [hr3 .x18 (by decide), hr2 .x18 (by decide), hu1x18, hr3 .x21 (by decide), hr2 .x21 (by decide), hu1x21,
           bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add,
           show wirePos i + rb + 64 = wirePos (i + 1) by omega],
    ((((RegsPreserved.sigCat hr0 hr1).sigCat hr2).sigCat hr3).sigCat hr4).mono (by decide),
    fun a => (hm4 a).trans ((hm3 a).trans ((hm2 a).trans ((hm1 a).trans (hm0 a)))),
    hfr3.step hsp (c := [.x15, .x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩

theorem us_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcU 113)
    (hinv : WalkInv s0 sig V i u) :
    ∃ v, Steps verifyImage u (wcost i) (wcost i) v ∧ v.pc = (if i + 1 < 181 then pcU 113 else pcU 181) ∧
      WalkInv s0 sig V (i + 1) v := by
  obtain ⟨h9, h18, h19, h20, hhd, hsq, hct, hn, hfr⟩ := hinv
  have hp1 := wirePos_succ hi
  have hp2 := wirePos_le (i := i + 1) (by omega)
  -- [113..114] a0 = s2; a1 = 64
  have hst0 := symRun_reloc usS113 usI113 (CodeAt.sub codeAt_us 113 2 (by decide)) u hpc trivial
  set u0 := usS113.res.st.toState u (usS113.res.pc.eval u + (pcU 113 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP113 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM113 u _
  have hu0pc : u0.pc = pcU 115 := by simp only [hu0, SymState.toState_pc, usS113.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- [115] get_bits(wirePos i, 64)
  obtain ⟨u1, hs1, hpc1, hx12_1, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 115 0xd31ff0ef#32 0x1ffd30#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i) 64 (by norm_num) (by norm_num)
    (by unfold wireW at hp1; omega)
    (by simp only [hu0, SymState.toState_getReg, usS113.res, RegFile.get, E.eval, h18])
    (by simp only [hu0, SymState.toState_getReg, usS113.res, RegFile.get, E.eval])
  -- [116] a4 = a2
  have hst2 := symRun_reloc usS116 usI116 (CodeAt.sub codeAt_us 116 1 (by decide)) u1 hpc1 trivial
  set u2 := usS116.res.st.toState u1 (usS116.res.pc.eval u1 + (pcU 116 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x14] u1 u2 := SymState.regsPreserved usP116 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM116 u1 _
  have hu2pc : u2.pc = pcU 117 := by simp only [hu2, SymState.toState_pc, usS116.res, E.eval]; decide
  have hu2x14 : u2.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) := by
    simp only [hu2, SymState.toState_getReg, usS116.res, RegFile.get, E.eval, hx12_1]
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := (hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9))
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans ((hr0 .x18 (by decide)).trans h18))
  have hu2x19 : u2.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) := (hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans ((hr0 .x19 (by decide)).trans h19))
  have hu2x20 : u2.getReg .x20 = BitVec.ofNat 64 181 := (hr2 .x20 (by decide)).trans ((hr1 .x20 (by decide)).trans ((hr0 .x20 (by decide)).trans h20))
  have hfr2 := hfr1.step hsp (c := [.x14]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  -- [117..128] dispatch
  obtain ⟨u3, hs3, hpc3, hr3, hm3, hfr3⟩ := us_walk_disp s0 hsp i hi u2 hu2pc hu2x9 hfr2
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans hu2x9
  have hu3x14 : u3.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) := (hr3 .x14 (by decide)).trans hu2x14
  have hu3x18 : u3.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr3 .x18 (by decide)).trans hu2x18
  have hu3x19 : u3.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) := (hr3 .x19 (by decide)).trans hu2x19
  have hu3x20 : u3.getReg .x20 = BitVec.ofNat 64 181 := (hr3 .x20 (by decide)).trans hu2x20
  have hm03 : ∀ a, u3.getMem a = u.getMem a := fun a => (hm3 a).trans ((hm2 a).trans ((hm1 a).trans (hm0 a)))
  -- Helper tail: [177..180] write_sig_node + loop increment (11 steps/cycles)
  have htail : ∀ (m : MachineState) (v14 v15 v16 : Word),
      m.pc = pcU 177 →
      m.getReg .x9 = BitVec.ofNat 64 i →
      m.getReg .x14 = v14 → m.getReg .x15 = v15 → m.getReg .x16 = v16 →
      m.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) →
      m.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) →
      m.getReg .x20 = BitVec.ofNat 64 181 →
      (∀ a, m.getMem a = u.getMem a) → UsFrame s0 m →
      (∀ w : MachineState, w.getMem (narrW i 0) = v14 → w.getMem (narrW i 8) = v15 →
        w.getMem (narrW i 16) = v16 → NarrAtVer w i (wireNode sig V i)) →
      ∃ v, Steps verifyImage m 11 11 v ∧ v.pc = (if i + 1 < 181 then pcU 113 else pcU 181) ∧
        WalkInv s0 sig V (i + 1) v := by
    intro m v14 v15 v16 hmpc hm9 hm14 hm15 hm16 hm18 hm19 hm20 hmm hmfr hnav_i
    have hstA := symRun_reloc usS177 usI177 (CodeAt.sub codeAt_us 177 1 (by decide)) m hmpc trivial
    set m1 := usS177.res.st.toState m (usS177.res.pc.eval m + (pcU 177 - 0x1000#64)) with hm1_d
    have hrA : RegsPreserved [.x10] m m1 := SymState.regsPreserved usP177 m _
    have hmA : ∀ a, m1.getMem a = m.getMem a := SymState.memEq_of_nil usM177 m _
    have hm1pc : m1.pc = pcU 178 := by simp only [hm1_d, SymState.toState_pc, usS177.res, E.eval]; decide
    have hmfr1 := hmfr.step hsp (c := [.x10]) (by decide) (by decide) hrA (fun a _ => hmA a)
    obtain ⟨m2, hsB, hm2pc, hw0, hw8, hw16, hrB, hmB, hmfr2⟩ :=
      us_call_wsn_raw s0 hsp 178 0x9b5ff0ef#32 0x1ff9b4#21 rfl rfl (by decide) (by norm_num) m1 hm1pc hmfr1
        i (by unfold N_NARR; omega)
        (by simp only [hm1_d, SymState.toState_getReg, usS177.res, RegFile.get, E.eval, hm9])
        v14 v15 v16 ((hrA .x14 (by decide)).trans hm14) ((hrA .x15 (by decide)).trans hm15) ((hrA .x16 (by decide)).trans hm16)
    have hstC := symRun_reloc usS179 usI179 (CodeAt.sub codeAt_us 179 2 (by decide)) m2 hm2pc trivial
    set v := usS179.res.st.toState m2 (usS179.res.pc.eval m2 + (pcU 179 - 0x1000#64)) with hv_d
    have hrC : RegsPreserved [.x9] m2 v := SymState.regsPreserved usP179 m2 _
    have hmC : ∀ a, v.getMem a = m2.getMem a := SymState.memEq_of_nil usM179 m2 _
    have hm2x9 : m2.getReg .x9 = BitVec.ofNat 64 i := (hrB .x9 (by decide)).trans ((hrA .x9 (by decide)).trans hm9)
    have hm2x20 : m2.getReg .x20 = BitVec.ofNat 64 181 := (hrB .x20 (by decide)).trans ((hrA .x20 (by decide)).trans hm20)
    have hi1bv : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hmem_out : ∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a :=
      fun a ha => (hmC a).trans ((hmB a ha).trans ((hmA a).trans (hmm a)))
    refine ⟨v, Steps.of_eq ((hstA.trans hsB).trans hstC) rfl rfl, ?_,
      by simp only [hv_d, SymState.toState_getReg, usS179.res, RegFile.get, E.eval, BinOp.eval, hm2x9, hi1bv],
      (hrC .x18 (by decide)).trans ((hrB .x18 (by decide)).trans ((hrA .x18 (by decide)).trans hm18)),
      (hrC .x19 (by decide)).trans ((hrB .x19 (by decide)).trans ((hrA .x19 (by decide)).trans hm19)),
      (hrC .x20 (by decide)).trans hm2x20,
      fun j hj => by unfold MachineState.getByte; rw [hmem_out _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]; exact hhd j hj,
      fun j hj => by unfold MachineState.getHalfword; rw [hmem_out _ (Or.inr (by rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega))]; exact hsq j hj,
      fun j hj => by rw [hmem_out _ (Or.inl (by rw [ctrW_toNat hj]; omega))]; exact hct j hj,
      ?_, hmfr2.step hsp (c := [.x9]) (by decide) (by decide) hrC (fun a _ => hmC a)⟩
    · simp only [hv_d, SymState.toState_pc, usS179.res, E.eval, CmpOp.eval, BinOp.eval, hm2x9, hm2x20, hi1bv,
        bv_ofNat_slt (show i + 1 < 2 ^ 63 by omega) (show 181 < 2 ^ 63 by norm_num)]
      by_cases hlt : i + 1 < 181
      · simp only [hlt, decide_true, ↓reduceIte]; decide
      · simp only [hlt, decide_false, ↓reduceIte, Bool.false_eq_true]; decide
    · intro j hj
      by_cases hji : j = i
      · subst hji; exact hnav_i v (by rw [hmC, hw0]) (by rw [hmC, hw8]) (by rw [hmC, hw16])
      · have hjlt : j < i := by omega
        have hprev := hn j hjlt
        have hnw : ∀ o ∈ [0, 8, 16], v.getMem (narrW j o) = u.getMem (narrW j o) := fun o ho => by
          apply hmem_out; left
          have h1 : o ≤ 16 := by simp at ho; rcases ho with rfl | rfl | rfl <;> omega
          unfold narrW; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        unfold NarrAtVer at hprev ⊢
        cases hcl : narrCarryLayer j with
        | some l =>
          rw [hcl] at hprev; exact ⟨by rw [hnw 0 (by simp), hprev.1], by rw [hnw 8 (by simp), hprev.2.1], by rw [hnw 16 (by simp), hprev.2.2]⟩
        | none =>
          rw [hcl] at hprev
          by_cases h180j : j = 180
          · rw [if_pos h180j] at hprev ⊢
            exact ⟨by rw [hnw 0 (by simp), hprev.1], by rw [hnw 8 (by simp), hprev.2.1], by rw [hnw 16 (by simp), hprev.2.2]⟩
          · rw [if_neg h180j] at hprev ⊢
            exact ⟨by rw [hnw 0 (by simp), hprev.1], by rw [hnw 8 (by simp), hprev.2.1], by rw [hnw 16 (by simp), hprev.2.2]⟩
  -- Case split on i: R (12), 5 carried slots (144, 153, 162, 172, 180), or normal non-carried
  by_cases h12 : i = 12
  · subst h12
    rw [if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS171 usI171 (CodeAt.sub codeAt_us 171 2 (by decide)) u3 hpc3 trivial
    set u4 := usS171.res.st.toState u3 (usS171.res.pc.eval u3 + (pcU 171 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x10, .x11] u3 u4 := SymState.regsPreserved usP171 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM171 u3 _
    have hu4pc : u4.pc = pcU 173 := by simp only [hu4, SymState.toState_pc, usS171.res, E.eval]; decide
    have hfr4 := hfr3.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx12_5, hr5, hm5, hfr5⟩ := us_call_getbits s0 hsp sig hsig 173 0xc49ff0ef#32 0x1ffc48#21
      rfl rfl (by decide) (by norm_num) u4 hu4pc hfr4 (wirePos 12 + 64) 30 (by norm_num) (by norm_num)
      (by decide)
      (by simp only [hu4, SymState.toState_getReg, usS171.res, RegFile.get, E.eval, BinOp.eval, hu3x18]
          rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
      (by simp only [hu4, SymState.toState_getReg, usS171.res, RegFile.get, E.eval])
    have hst6 := symRun_reloc usS174 usI174 (CodeAt.sub codeAt_us 174 3 (by decide)) u5 hpc5 trivial
    set u6 := usS174.res.st.toState u5 (usS174.res.pc.eval u5 + (pcU 174 - 0x1000#64)) with hu6
    have hr6 : RegsPreserved [.x15, .x16, .x18] u5 u6 := SymState.regsPreserved usP174 u5 _
    have hm6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil usM174 u5 _
    have hu6pc : u6.pc = pcU 177 := by simp only [hu6, SymState.toState_pc, usS174.res, E.eval]; decide
    have hfr6 := hfr5.step hsp (c := [.x15, .x16, .x18]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
    have hrR := rNode_regs sig 2636
    obtain ⟨v, hs7, hpc7, hinv'⟩ := htail u6
      (BitVec.ofNat 64 (sigWin sig (wirePos 12) 64))
      (BitVec.ofNat 64 (sigWin sig (wirePos 12 + 64) 30)) 0#64 hu6pc
      ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9)))
      ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)))
      (by simp only [hu6, SymState.toState_getReg, usS174.res, RegFile.get, E.eval, hx12_5])
      (by simp only [hu6, SymState.toState_getReg, usS174.res, RegFile.get, E.eval])
      (by simp only [hu6, SymState.toState_getReg, usS174.res, RegFile.get, E.eval, BinOp.eval]
          rw [hr5 .x18 (by decide), hr4 .x18 (by decide), hu3x18]; decide)
      ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19)))
      ((hr6 .x20 (by decide)).trans ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20)))
      (fun a => (hm6 a).trans ((hm5 a).trans ((hm4 a).trans (hm03 a)))) hfr6
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer; rw [show narrCarryLayer 12 = none by decide, if_neg (by decide)]
        unfold NarrAt wireNode; rw [if_neg (by decide), if_pos rfl]
        exact ⟨hw0.trans hrR.1.symm, hw8.trans hrR.2.1.symm, hw16.trans hrR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq (((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hst6).trans hs7) rfl rfl,
      hpc7, hinv'⟩
  -- Carried slot helper for 144 (k=0, rb=37), 153 (k=1, rb=37), 162 (k=2, rb=43), 172 (k=3, rb=43), 180 (k=4, rb=42)
  by_cases h144 : i = 144
  · subst h144
    rw [if_neg (by decide), if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS146 usI146 (CodeAt.sub codeAt_us 146 3 (by decide)) u3 hpc3 trivial
    set u4 := usS146.res.st.toState u3 (usS146.res.pc.eval u3 + (pcU 146 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x5, .x21] u3 u4 := SymState.regsPreserved usP146 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM146 u3 _
    have hfr4 := hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx15, hx16, hx18, hr5, hm5, hfr5⟩ := us_walk_carry s0 hsp sig hsig V 144 0 37 (by decide) (by decide)
      (by decide) (by decide) (by decide) u4 (by simp only [hu4, SymState.toState_pc, usS146.res, E.eval]; decide)
      (by simp only [hu4, SymState.toState_getReg, usS146.res, RegFile.get, E.eval])
      ((hr4 .x18 (by decide)).trans hu3x18)
      (by simp only [hu4, SymState.toState_getReg, usS146.res, RegFile.get, E.eval])
      (fun k hk => by rw [getHalfword_congr hm4, getHalfword_congr hm03]; exact hsq k hk) hfr4
    have hcR := carriedNode_regs sig 0 (wirePos 144) (sqdig V 0) (sqdig_lt_ht V (by decide))
    obtain ⟨v, hs6, hpc6, hinv'⟩ := htail u5 _ _ _ hpc5
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)) hx15 hx16 hx18
      ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
      ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))
      (fun a => (hm5 a).trans ((hm4 a).trans (hm03 a))) hfr5
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer wireNode; rw [show narrCarryLayer 144 = some 0 by decide]
        exact ⟨hw0.trans hcR.1.symm, hw8.trans hcR.2.1.symm, hw16.trans hcR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6) rfl rfl, hpc6, hinv'⟩
  by_cases h153 : i = 153
  · subst h153
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS149 usI149 (CodeAt.sub codeAt_us 149 3 (by decide)) u3 hpc3 trivial
    set u4 := usS149.res.st.toState u3 (usS149.res.pc.eval u3 + (pcU 149 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x5, .x21] u3 u4 := SymState.regsPreserved usP149 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM149 u3 _
    have hfr4 := hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx15, hx16, hx18, hr5, hm5, hfr5⟩ := us_walk_carry s0 hsp sig hsig V 153 1 37 (by decide) (by decide)
      (by decide) (by decide) (by decide) u4 (by simp only [hu4, SymState.toState_pc, usS149.res, E.eval]; decide)
      (by simp only [hu4, SymState.toState_getReg, usS149.res, RegFile.get, E.eval])
      ((hr4 .x18 (by decide)).trans hu3x18)
      (by simp only [hu4, SymState.toState_getReg, usS149.res, RegFile.get, E.eval])
      (fun k hk => by rw [getHalfword_congr hm4, getHalfword_congr hm03]; exact hsq k hk) hfr4
    have hcR := carriedNode_regs sig 1 (wirePos 153) (sqdig V 1) (sqdig_lt_ht V (by decide))
    obtain ⟨v, hs6, hpc6, hinv'⟩ := htail u5 _ _ _ hpc5
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)) hx15 hx16 hx18
      ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
      ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))
      (fun a => (hm5 a).trans ((hm4 a).trans (hm03 a))) hfr5
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer wireNode; rw [show narrCarryLayer 153 = some 1 by decide]
        exact ⟨hw0.trans hcR.1.symm, hw8.trans hcR.2.1.symm, hw16.trans hcR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6) rfl rfl, hpc6, hinv'⟩
  by_cases h162 : i = 162
  · subst h162
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS152 usI152 (CodeAt.sub codeAt_us 152 3 (by decide)) u3 hpc3 trivial
    set u4 := usS152.res.st.toState u3 (usS152.res.pc.eval u3 + (pcU 152 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x5, .x21] u3 u4 := SymState.regsPreserved usP152 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM152 u3 _
    have hfr4 := hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx15, hx16, hx18, hr5, hm5, hfr5⟩ := us_walk_carry s0 hsp sig hsig V 162 2 43 (by decide) (by decide)
      (by decide) (by decide) (by decide) u4 (by simp only [hu4, SymState.toState_pc, usS152.res, E.eval]; decide)
      (by simp only [hu4, SymState.toState_getReg, usS152.res, RegFile.get, E.eval])
      ((hr4 .x18 (by decide)).trans hu3x18)
      (by simp only [hu4, SymState.toState_getReg, usS152.res, RegFile.get, E.eval])
      (fun k hk => by rw [getHalfword_congr hm4, getHalfword_congr hm03]; exact hsq k hk) hfr4
    have hcR := carriedNode_regs sig 2 (wirePos 162) (sqdig V 2) (sqdig_lt_ht V (by decide))
    obtain ⟨v, hs6, hpc6, hinv'⟩ := htail u5 _ _ _ hpc5
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)) hx15 hx16 hx18
      ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
      ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))
      (fun a => (hm5 a).trans ((hm4 a).trans (hm03 a))) hfr5
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer wireNode; rw [show narrCarryLayer 162 = some 2 by decide]
        exact ⟨hw0.trans hcR.1.symm, hw8.trans hcR.2.1.symm, hw16.trans hcR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6) rfl rfl, hpc6, hinv'⟩
  by_cases h172 : i = 172
  · subst h172
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS155 usI155 (CodeAt.sub codeAt_us 155 3 (by decide)) u3 hpc3 trivial
    set u4 := usS155.res.st.toState u3 (usS155.res.pc.eval u3 + (pcU 155 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x5, .x21] u3 u4 := SymState.regsPreserved usP155 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM155 u3 _
    have hfr4 := hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx15, hx16, hx18, hr5, hm5, hfr5⟩ := us_walk_carry s0 hsp sig hsig V 172 3 43 (by decide) (by decide)
      (by decide) (by decide) (by decide) u4 (by simp only [hu4, SymState.toState_pc, usS155.res, E.eval]; decide)
      (by simp only [hu4, SymState.toState_getReg, usS155.res, RegFile.get, E.eval])
      ((hr4 .x18 (by decide)).trans hu3x18)
      (by simp only [hu4, SymState.toState_getReg, usS155.res, RegFile.get, E.eval])
      (fun k hk => by rw [getHalfword_congr hm4, getHalfword_congr hm03]; exact hsq k hk) hfr4
    have hcR := carriedNode_regs sig 3 (wirePos 172) (sqdig V 3) (sqdig_lt_ht V (by decide))
    obtain ⟨v, hs6, hpc6, hinv'⟩ := htail u5 _ _ _ hpc5
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)) hx15 hx16 hx18
      ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
      ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))
      (fun a => (hm5 a).trans ((hm4 a).trans (hm03 a))) hfr5
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer wireNode; rw [show narrCarryLayer 172 = some 3 by decide]
        exact ⟨hw0.trans hcR.1.symm, hw8.trans hcR.2.1.symm, hw16.trans hcR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6) rfl rfl, hpc6, hinv'⟩
  by_cases h180 : i = 180
  · subst h180
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS158 usI158 (CodeAt.sub codeAt_us 158 2 (by decide)) u3 hpc3 trivial
    set u4 := usS158.res.st.toState u3 (usS158.res.pc.eval u3 + (pcU 158 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x5, .x21] u3 u4 := SymState.regsPreserved usP158 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM158 u3 _
    have hfr4 := hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx15, hx16, hx18, hr5, hm5, hfr5⟩ := us_walk_carry s0 hsp sig hsig V 180 4 42 (by decide) (by decide)
      (by decide) (by decide) (by decide) u4 (by simp only [hu4, SymState.toState_pc, usS158.res, E.eval]; decide)
      (by simp only [hu4, SymState.toState_getReg, usS158.res, RegFile.get, E.eval])
      ((hr4 .x18 (by decide)).trans hu3x18)
      (by simp only [hu4, SymState.toState_getReg, usS158.res, RegFile.get, E.eval])
      (fun k hk => by rw [getHalfword_congr hm4, getHalfword_congr hm03]; exact hsq k hk) hfr4
    have hcR := hmsgCarriedNode_regs sig (wirePos 180) (sqdig V 4) (sqdig_lt_38 V)
    obtain ⟨v, hs6, hpc6, hinv'⟩ := htail u5 _ _ _ hpc5
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)) hx15 hx16 hx18
      ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
      ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))
      (fun a => (hm5 a).trans ((hm4 a).trans (hm03 a))) hfr5
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer wireNode; rw [show narrCarryLayer 180 = none by decide]
        simp only [show ¬ (180 < 12) by decide, show ¬ (180 = 12) by decide, show ¬ (180 < 141) by decide, ↓reduceIte]
        exact ⟨hw0.trans hcR.1.symm, hw8.trans hcR.2.1.symm, hw16.trans hcR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6) rfl rfl, hpc6, hinv'⟩
  -- Normal non-carried node (indices 129..145)
  simp only [h12, h144, h153, h162, h172, h180, ↓reduceIte] at hpc3
  have hnc : narrCarryLayer i = none := by
    unfold narrCarryLayer
    by_cases h141 : i < 141
    · rw [if_pos h141]
    · rw [if_neg h141]; unfold merkleCarryLayer; split <;> first | omega | rfl
  have hnb5758 : wireNb i = 57 ∨ wireNb i = 58 := by
    by_cases hlt12 : i < 12
    · left; unfold wireNb; rw [if_pos hlt12]
    · by_cases hlt141 : i < 141
      · right; unfold wireNb; rw [if_neg hlt12, if_neg h12, if_pos hlt141]
      · left; unfold wireNb; rw [if_neg hlt12, if_neg h12, if_neg hlt141]
        have hmc : merkleCarryLayer (i - 141) = none := by unfold narrCarryLayer at hnc; rwa [if_neg hlt141] at hnc
        unfold merkleRawBits; rw [if_neg (by unfold HMSG_CARRY_SLOT; omega), hmc]; rfl
  have hhc_lt : hcount i < 175 := by
    unfold hcount; rw [if_neg (by omega : ¬ (180 < i))]; split_ifs <;> omega
  -- [129..134] kind_nb -> s5, a0 = s2+64, a1 = s5
  have hst4 := symRun_reloc usS129 usI129 (CodeAt.sub codeAt_us 129 6 (by decide)) u3 hpc3 trivial
  set u4 := usS129.res.st.toState u3 (usS129.res.pc.eval u3 + (pcU 129 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x5, .x6, .x10, .x11, .x21] u3 u4 := SymState.regsPreserved usP129 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM129 u3 _
  have hu4pc : u4.pc = pcU 135 := by simp only [hu4, SymState.toState_pc, usS129.res, E.eval]; decide
  have hu4x21 : u4.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu4, SymState.toState_getReg, usS129.res, RegFile.get, E.eval, hu3x9]
    exact kindNb_eval i (by omega) h12 hnc h180
  have hu4x11 : u4.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu4, SymState.toState_getReg, usS129.res, RegFile.get, E.eval, hu3x9]
    exact kindNb_eval i (by omega) h12 hnc h180
  have hfr4 := hfr3.step hsp (c := [.x5, .x6, .x10, .x11, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  -- [135] get_bits(wirePos i + 64, wireNb i)
  obtain ⟨u5, hs5, hpc5, hx12_5, hr5, hm5, hfr5⟩ := us_call_getbits s0 hsp sig hsig 135 0xce1ff0ef#32 0x1ffce0#21
    rfl rfl (by decide) (by norm_num) u4 hu4pc hfr4 (wirePos i + 64) (wireNb i) (by omega) (by omega)
    (by unfold wireW at hp1; omega)
    (by simp only [hu4, SymState.toState_getReg, usS129.res, RegFile.get, E.eval, BinOp.eval, hu3x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    hu4x11
  have hu5x19 : u5.getReg .x19 = hidigA (hcount i) := by
    rw [hr5 .x19 (by decide), hr4 .x19 (by decide), hu3x19]; rfl
  -- [136] lbu x5, 0(x19)
  obtain ⟨u6, hs6, hpc6, hx5_6, hr6, hm6⟩ := step_lbu codeAt_us 136 0x0009c283#32 (rd := .x5) (rs := .x19) rfl rfl
    (by decide) u5 hpc5 (by rw [hu5x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr6 := hfr5.step hsp (c := [.x5]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  have hu6x5 : u6.getReg .x5 = BitVec.ofNat 64 (hdig V (hcount i)) := by
    rw [hx5_6, hu5x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
        bv_ofNat_toNat_of_lt (lt_trans (hdig_lt137 V _) (by norm_num)),
        getByte_congr hm5, getByte_congr hm4, getByte_congr hm03]
    exact hhd (hcount i) hhc_lt
  -- [137..145] assemble a5, a6, advance s3, s2, j 177
  have hst7 := symRun_reloc usS137 usI137 (CodeAt.sub codeAt_us 137 9 (by decide)) u6 hpc6 trivial
  set u7 := usS137.res.st.toState u6 (usS137.res.pc.eval u6 + (pcU 137 - 0x1000#64)) with hu7
  have hr7 : RegsPreserved [.x6, .x7, .x15, .x16, .x18, .x19] u6 u7 := SymState.regsPreserved usP137 u6 _
  have hm7 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil usM137 u6 _
  have hu7pc : u7.pc = pcU 177 := by simp only [hu7, SymState.toState_pc, usS137.res, E.eval]; decide
  have hfr7 := hfr6.step hsp (c := [.x6, .x7, .x15, .x16, .x18, .x19]) (by decide) (by decide) hr7 (fun a _ => hm7 a)
  have hu6x12 : u6.getReg .x12 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) := (hr6 .x12 (by decide)).trans hx12_5
  have hu6x18 : u6.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans hu3x18))
  have hu6x19 : u6.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) := (hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
  have hu6x21 : u6.getReg .x21 = BitVec.ofNat 64 (wireNb i) := (hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans hu4x21)
  have hsh1 : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
  have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hnode_regs :
      BitVec.ofNat 64 (sigWin sig (wirePos i) 64) = nodeLo0 (wireNode sig V i) ∧
      (BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) |||
        (BitVec.ofNat 64 (hdig V (hcount i)) <<< wireNb i)) = nodeLo1 (wireNode sig V i) ∧
      (BitVec.ofNat 64 (hdig V (hcount i)) >>> (64 - wireNb i)) = BitVec.ofNat 64 (nodeHiBit (wireNode sig V i)) := by
    unfold wireNode
    by_cases hlt12 : i < 12
    · have hc : hcount i = i := by
        unfold hcount; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]; omega
      have hnb : wireNb i = 57 := by unfold wireNb; rw [if_pos hlt12]
      rw [if_pos hlt12, hc, hnb]
      have hnr := node121_regs sig (wirePos i) (hdig V i) (lt_trans (hdig_lt137 V i) (by norm_num))
      exact ⟨hnr.1.symm, hnr.2.1.symm, hnr.2.2.symm⟩
    · by_cases hlt141 : i < 141
      · have hc : hcount i = i - 1 := by
          unfold hcount; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]; omega
        have hnb : wireNb i = 58 := by unfold wireNb; rw [if_neg hlt12, if_neg h12, if_pos hlt141]
        rw [if_neg hlt12, if_neg h12, if_pos hlt141, hc, hnb]
        have hlt66 : hdig V (i - 1) < 66 := by
          have := hdig_lt V (i - 1); unfold hiRad at this; rwa [if_neg (by omega)] at this
        have hnr := node122_regs sig (wirePos i) (hdig V (i - 1)) (lt_trans hlt66 (by norm_num))
        exact ⟨hnr.1.symm, hnr.2.1.symm, hnr.2.2.symm⟩
      · have hnb : wireNb i = 57 := by
          unfold wireNb; rw [if_neg hlt12, if_neg h12, if_neg hlt141]
          have hmc : merkleCarryLayer (i - 141) = none := by unfold narrCarryLayer at hnc; rwa [if_neg hlt141] at hnc
          unfold merkleRawBits; rw [if_neg (by unfold HMSG_CARRY_SLOT; omega), hmc]; rfl
        rw [if_neg hlt12, if_neg h12, if_neg hlt141, hnc, if_neg h180, hnb]
        have hnr := node121_regs sig (wirePos i) (hdig V (hcount i)) (lt_trans (hdig_lt137 V _) (by norm_num))
        exact ⟨hnr.1.symm, hnr.2.1.symm, hnr.2.2.symm⟩
  obtain ⟨v, hs8, hpc8, hinv'⟩ := htail u7
    (BitVec.ofNat 64 (sigWin sig (wirePos i) 64))
    (BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) ||| BitVec.ofNat 64 (hdig V (hcount i)) <<< wireNb i)
    (BitVec.ofNat 64 (hdig V (hcount i)) >>> (64 - wireNb i)) hu7pc
    ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))))
    ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14))))
    (by simp only [hu7, SymState.toState_getReg, usS137.res, RegFile.get, E.eval, BinOp.eval, hu6x12, hu6x5, hu6x21, hsh1])
    (by simp only [hu7, SymState.toState_getReg, usS137.res, RegFile.get, E.eval, BinOp.eval, hu6x5, hu6x21, hsub, hsh2])
    (by simp only [hu7, SymState.toState_getReg, usS137.res, RegFile.get, E.eval, BinOp.eval, hu6x18, hu6x21]
        rw [bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hp1]; unfold wireW; congr 1; omega)
    (by simp only [hu7, SymState.toState_getReg, usS137.res, RegFile.get, E.eval, BinOp.eval, hu6x19]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hcount_succ_nonCarried h12 hnc h180]; congr 1)
    ((hr7 .x20 (by decide)).trans ((hr6 .x20 (by decide)).trans ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))))
    (fun a => (hm7 a).trans ((hm6 a).trans ((hm5 a).trans ((hm4 a).trans (hm03 a))))) hfr7
    (fun w hw0 hw8 hw16 => by
      unfold NarrAtVer; rw [hnc, if_neg h180]
      exact ⟨hw0.trans hnode_regs.1, hw8.trans hnode_regs.2.1, hw16.trans hnode_regs.2.2⟩)
  have hchk12 : wchkCost i = 12 := by simp [wchkCost, h12, h144, h153, h162, h172]
  have hwc74 : wcost i = 74 := by simp [wcost, h12, h144, h153, h162, h172, h180]
  exact ⟨v, Steps.of_eq ((((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6).trans hst7).trans hs8)
    (by simp only [usS113.res, usS116.res, usS129.res, usS137.res, hchk12, hwc74])
    (by simp only [usS113.res, usS116.res, usS129.res, usS137.res, hchk12, hwc74]), hpc8, hinv'⟩

def wsum : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => wcost i + wsum (i + 1) n

theorem us_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) :
    ∀ n i, i + n = 181 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 113 → WalkInv s0 sig V i u →
      ∃ v, Steps verifyImage u (wsum i n) (wsum i n) v ∧ v.pc = pcU 181 ∧ WalkInv s0 sig V 181 v := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro i hin _ u hpc hinv
    obtain ⟨w, hs1, hpc1, hinv1⟩ := us_walk_iter s0 hsp sig hsig V i (by omega) u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hi1 : i + 1 = 181 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hi1] at hinv1
      exact ⟨w, Steps.of_eq hs1 (by simp [wsum]) (by simp [wsum]), hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨v, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w hpc1 hinv1
      exact ⟨v, Steps.of_eq (hs1.trans hs2) (by simp [wsum]) (by simp [wsum]), hpc2, hinv2⟩

theorem wsum_walk : wsum 0 181 = 13337 := by decide +kernel

theorem us_walk (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (V : Nat) (u : MachineState) (hpc : u.pc = pcU 108) (hhd : HidigAt u V 175) (hsq : SqAt u V)
    (hct : CtrsAt u V 4) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 13342 13342 v ∧ v.pc = pcU 181 ∧
      (∀ i < 181, NarrAtVer v i (wireNode sig V i)) ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS108 usI108 (CodeAt.sub codeAt_us 108 5 (by decide)) u hpc trivial
  set u0 := usS108.res.st.toState u (usS108.res.pc.eval u + (pcU 108 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18, .x19, .x20] u u0 := SymState.regsPreserved usP108 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM108 u _
  have hu0pc : u0.pc = pcU 113 := by simp only [hu0, SymState.toState_pc, usS108.res, E.eval]; decide
  have hinv0 : WalkInv s0 sig V 0 u0 := ⟨
    by simp only [hu0, SymState.toState_getReg, usS108.res, RegFile.get, E.eval],
    by simp only [hu0, SymState.toState_getReg, usS108.res, RegFile.get, E.eval]; decide,
    by simp only [hu0, SymState.toState_getReg, usS108.res, RegFile.get, E.eval, BinOp.eval]; decide,
    by simp only [hu0, SymState.toState_getReg, usS108.res, RegFile.get, E.eval],
    fun j hj => by rw [getByte_congr hm0]; exact hhd j hj,
    fun j hj => by rw [getHalfword_congr hm0]; exact hsq j hj,
    fun j hj => by rw [hm0]; exact hct j hj,
    fun j hj => by omega,
    hfr.step hsp (c := [.x9, .x18, .x19, .x20]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
  obtain ⟨v, hs1, hpc1, ⟨_, _, _, _, _, _, hct1, hn1, hfr1⟩⟩ :=
    us_walk_loop s0 hsp sig hsig V 181 0 rfl (by norm_num) u0 hu0pc hinv0
  rw [wsum_walk] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hn1, hct1, hfr1⟩

/-! ### Phase 6: return epilogue (`us_ret_ok`: `5` steps, `us_ret_fail`: `4` steps) -/

theorem spU_add16 (s0 : MachineState) : spU s0 + 16#64 = s0.getReg .x2 := by
  unfold spU; rw [BitVec.add_assoc]; simp

/-- Registers clobbered by `unpack_sig` (visible to caller; `ra`, `sp`, `s6..s11` preserved). -/
def unpackSigClob : List Reg :=
  [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

theorem us_epi (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hfr : UsFrame s0 u)
    (hpc : u.pc = pcU 184) (a0v : Word) (ha0 : u.getReg .x10 = a0v) :
    ∃ t, Steps verifyImage u 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = a0v ∧ t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧
      RegsPreserved usClob s0 t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have h16 := spU_toNat hsp
  have hobl : usS184.res.obligs u := by
    simp only [Result.obligs, usS184.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; have := hsp.2.2; unfold MEMORY_BYTES at this ⊢; omega)
      (by rw [h16]; have := hsp.1; omega)
  have hst0 := symRun_reloc usS184 usI184 (CodeAt.sub codeAt_us 184 2 (by decide)) u hpc hobl
  set w := usS184.res.st.toState u (usS184.res.pc.eval u + (pcU 184 - 0x1000#64)) with hw
  have hwpc : w.pc = pcU 186 := by simp only [hw, SymState.toState_pc, usS184.res, E.eval]; decide
  have hr0 : RegsPreserved [.x1, .x2] u w := SymState.regsPreserved usP184 u _
  have hm0 : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil usM184 u _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, usS184.res, RegFile.get, E.eval]; rw [hfr.sp, hfr.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by
    simp only [hw, SymState.toState_getReg, usS184.res, RegFile.get, E.eval, BinOp.eval]; rw [hfr.sp, spU_add16]
  have hret := Steps.of_ret codeAt_us 186 rfl w hwpc
  refine ⟨_, Steps.of_eq (hst0.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]
  · rw [MachineState.getReg_setPC, hr0 .x10 (by decide), ha0]
  · rw [MachineState.getReg_setPC, hw1]
  · rw [MachineState.getReg_setPC, hw2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact (hr0 r (by
      intro hmem; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> decide)).trans (hfr.regs r hr)
  · intro a; rw [MachineState.getMem_setPC, hm0]

theorem us_ret_ok (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 181)
    (hfr : UsFrame s0 u) :
    ∃ t, Steps verifyImage u 5 5 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧ t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧
      RegsPreserved usClob s0 t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst0 := symRun_reloc usS181 usI181 (CodeAt.sub codeAt_us 181 2 (by decide)) u hpc trivial
  set u0 := usS181.res.st.toState u (usS181.res.pc.eval u + (pcU 181 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP181 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM181 u _
  have hu0pc : u0.pc = pcU 184 := by simp only [hu0, SymState.toState_pc, usS181.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = 0#64 := by simp only [hu0, SymState.toState_getReg, usS181.res, RegFile.get, E.eval]
  obtain ⟨t, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u0
    (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) hu0pc 0#64 hu0a0
  exact ⟨t, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hx10, hx1, hx2, hr1, fun a => (hm1 a).trans (hm0 a)⟩

theorem us_ret_fail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 183)
    (hfr : UsFrame s0 u) :
    ∃ t, Steps verifyImage u 4 4 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 1#64 ∧ t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧
      RegsPreserved usClob s0 t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst0 := symRun_reloc usS183 usI183 (CodeAt.sub codeAt_us 183 1 (by decide)) u hpc trivial
  set u0 := usS183.res.st.toState u (usS183.res.pc.eval u + (pcU 183 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP183 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM183 u _
  have hu0pc : u0.pc = pcU 184 := by simp only [hu0, SymState.toState_pc, usS183.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = 1#64 := by simp only [hu0, SymState.toState_getReg, usS183.res, RegFile.get, E.eval]
  obtain ⟨t, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u0
    (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) hu0pc 1#64 hu0a0
  exact ⟨t, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hx10, hx1, hx2, hr1, fun a => (hm1 a).trans (hm0 a)⟩

/-! ### Bridge to `Scheme.decodeSig` -/

theorem extract0_toNat (sig : Bytes S_BYTES) : (sig.extractLsb' 0 1184).toNat = sig.toNat % 2 ^ 1184 := by
  rw [extractLsb'_toNat_sigWin]; simp [sigWin]

theorem decodeSig_pad {sig : Bytes S_BYTES} (h : sig.getLsbD 23103 = true) : decodeSig sig = none := by
  unfold decodeSig BIT_PAD; rw [h]; rfl

theorem decodeSig_big {sig : Bytes S_BYTES} (h : smallRadices.prod ≤ sig.toNat % 2 ^ 1184) : decodeSig sig = none := by
  unfold decodeSig
  by_cases hp : sig.getLsbD BIT_PAD = true
  · rw [hp]; rfl
  · rw [if_neg hp, extract0_toNat, FracCodec.decodeChecked_eq_none.mpr h]

theorem merkleSmallIdx_eq {i : Nat} (hi1 : 141 ≤ i) (hi2 : i < 181) :
    merkleSmallIdx (i - 141) =
      match narrCarryLayer i with
      | some l => 4 + l
      | none => if i = 180 then 8 else 9 + hcount i := by
  have hall : (List.range 40).all (fun k =>
      decide (merkleSmallIdx k =
        match narrCarryLayer (141 + k) with
        | some l => 4 + l
        | none => if 141 + k = 180 then 8 else 9 + hcount (141 + k))) = true := by
    decide +kernel
  have hk := of_decide_eq_true (List.all_eq_true.mp hall (i - 141) (List.mem_range.mpr (by omega)))
  simpa [show 141 + (i - 141) = i by omega] using hk

/-- A successful decode is exactly what `unpack_sig` computes: pad bit `23103 = false`, `SMALL` canonical,
    `NARR` holds `wireNode` in verify's `NarrSigAtVer` layout, and the counters are the low `SMALL` digits. -/
theorem decodeSig_wire {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.getLsbD 23103 = false ∧
    sig.toNat % 2 ^ 1184 < smallRadices.prod ∧
    (∀ i < 181, narrNodeOf p i = wireNode sig (sig.toNat % 2 ^ 1184) i) ∧
    (∀ l : Fin D_LAYERS, p.ctrsHt l = ((sig.toNat % 2 ^ 1184) / ctrProd l.val) % htMaxCtr l.val) := by
  unfold decodeSig at h
  cases hpad : sig.getLsbD BIT_PAD with
  | true => rw [hpad] at h; simp at h
  | false =>
    simp only [hpad, Bool.false_eq_true, ↓reduceIte] at h
    cases hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1184).toNat with
    | none => rw [hds] at h; cases h
    | some ds =>
      rw [hds] at h; injection h with hp; subst hp
      rw [extract0_toNat] at hds
      set V := sig.toNat % 2 ^ 1184 with hV
      have hlt : V < smallRadices.prod := by
        by_contra hge
        rw [FracCodec.decodeChecked_eq_none.mpr (by omega)] at hds; cases hds
      have hdsE : ds = FracCodec.decode smallRadices V := by
        unfold FracCodec.decodeChecked at hds; rw [if_pos hlt] at hds; exact (Option.some.inj hds).symm
      subst hdsE
      refine ⟨by simpa [BIT_PAD] using hpad, hlt, ?_, ?_⟩
      · intro i hi
        unfold wireNode
        by_cases h12 : i < 12
        · rw [if_pos h12]
          unfold narrNodeOf; rw [dif_pos h12]
          show slotOfParts (sig.extractLsb' (1184 + 121 * i) 121) ((FracCodec.decode smallRadices V).getD (9 + i) 0) = _
          rw [decode_small_hi V (by omega)]
          unfold wirePos; rw [if_pos (by omega)]
        · by_cases hR : i = 12
          · subst hR
            rw [if_neg h12, if_pos rfl, show narrNodeOf _ 12 = (sig.extractLsb' 2636 94).setWidth 129 from narrNodeOf_R _]
          · rw [if_neg h12, if_neg hR]
            by_cases h141 : i < 141
            · rw [if_pos h141]
              have hw : wirePos i = 2730 + 122 * (i - 13) := by unfold wirePos; rw [if_neg (by omega), if_pos h141]
              unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_pos h141]
              show chainOfParts (sig.extractLsb' (2730 + 122 * (i - 13)) 122)
                ((FracCodec.decode smallRadices V).getD (21 + (i - 13)) 0) = _
              rw [show 21 + (i - 13) = 9 + (i - 1) by omega, decode_small_hi V (by omega), hw]
            · rw [if_neg h141]
              have hw : wirePos i = merkleBitOff (i - 141) := by unfold wirePos; rw [if_neg (by omega), if_neg h141]
              unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_neg h141, dif_pos hi]
              have hidx := merkleSmallIdx_eq (by omega) hi
              dsimp only; rw [hidx]
              cases hcL : narrCarryLayer i with
              | some l =>
                have hl : l < 4 := by
                  unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL
                  unfold merkleCarryLayer at hcL; split at hcL <;> (try cases hcL) <;> omega
                have hmc : merkleCarryLayer (i - 141) = some l := by
                  unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL; exact hcL
                have h180 : i - 141 ≠ HMSG_CARRY_SLOT := by
                  intro heq; rw [heq] at hmc; simp [HMSG_CARRY_SLOT, merkleCarryLayer] at hmc
                have hrb : merkleRawBits (i - 141) = htCarryRawBits l := by unfold merkleRawBits; rw [if_neg h180, hmc]
                dsimp only; rw [decode_small_sq V (by omega), hw, hrb]
              | none =>
                have hmc : merkleCarryLayer (i - 141) = none := by
                  unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL; exact hcL
                by_cases h180 : i = 180
                · subst h180
                  have hrb : merkleRawBits (180 - 141) = HMSG_CARRY_RAW_BITS := by decide
                  have hsq8 : (FracCodec.decode smallRadices V).getD 8 0 = sqdig V 4 := decode_small_sq V (k := 4) (by decide)
                  dsimp only; rw [if_pos rfl, if_pos rfl, hsq8, hw, hrb]
                · have hrb : merkleRawBits (i - 141) = 121 := by
                    unfold merkleRawBits; rw [if_neg (by unfold HMSG_CARRY_SLOT; omega), hmc]; rfl
                  have hhc : hcount i < 175 := by
                    have h144 : i ≠ 144 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
                    have h153 : i ≠ 153 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
                    have h162 : i ≠ 162 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
                    have h172 : i ≠ 172 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
                    unfold hcount; rw [if_neg (by omega : ¬ (180 < i))]; split_ifs <;> omega
                  dsimp only; rw [if_neg h180, if_neg h180, decode_small_hi V hhc, hw, hrb]
      · intro l
        exact decode_small_lo V (by have := l.isLt; unfold D_LAYERS at this; omega)

/-! ### `unpack_sig` ↔ `decodeSig` -/

/-- Exact steps / cycles of `unpack_sig` on the accept path (`31,953 ≤ 34,000` cycles!). -/
def US_STEPS : Nat := 24771
def US_CYCLES : Nat := 31953

/-- **`unpack_sig` spec** (verify image, called with `ra` and an `SpOK` stack): with `sig` in `SIG = 80` and
    `HT_PARAMS` initialised, `unpack_sig` returns to `ra` in `≤ 24,771` steps / `≤ 31,953` cycles with `a0 = 1`
    when `decodeSig sig = none` (pad bit `23103 ≠ 0`, nonzero dropped limbs, or `SMALL ≥ ∏ radices`) and `a0 = 0`,
    `NarrSigAtVer t p`, `CTRS[1..4] = p.ctrsHt` when `decodeSig sig = some p`. -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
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
      · exact hr r (by simp only [usClob, unpackSigClob, List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; tauto)
  have hmemF : ∀ u v : MachineState, UsFrame s u → (∀ a, v.getMem a = u.getMem a) →
      MemEqOutside (usMem (s.getReg .x2)) s v := fun u v hf hm a ha => (hm a).trans (hf.mem a ha)
  -- Phase 0: pad bit 23103 check
  obtain ⟨t0, hs0, hpc0, hfr0⟩ := us_p0 s (by rw [hpc]; decide) sig hsig hsp
  by_cases hpad : sig.getLsbD 23103 = false
  swap
  · rw [if_neg hpad] at hpc0
    obtain ⟨t, hsF, hpcF, hx10, hx1, hx2, hrF, hmF⟩ := us_ret_fail s hsp t0 hpc0 hfr0
    have hpadT : sig.getLsbD 23103 = true := by cases h : sig.getLsbD 23103 <;> simp_all
    have hnone : decodeSig sig = none := decodeSig_pad hpadT
    refine ⟨t, 11, 11, Steps.of_eq (hs0.trans hsF) rfl rfl, by unfold US_STEPS; decide, by unfold US_CYCLES; decide,
      hpcF, hregs t hx1 hx2 hrF, hmemF t0 t hfr0 hmF, fun _ => hx10, fun p hp => by rw [hnone] at hp; cases hp⟩
  rw [if_pos hpad] at hpc0
  -- Phase 1: copy 37 limbs
  obtain ⟨t1, hs1, hpc1, h11_1, h9_1, hl1, hfr1⟩ := us_p1 s hsp sig hsig t0 hpc0 hfr0
  have hV1184 : V < 2 ^ 1184 := Nat.mod_lt _ (by positivity)
  have hinv2 : CtrInv s V 0 t1 := by
    refine ⟨h9_1, h11_1, ⟨limbsOfNat 37 V, limbsOfNat_length 37 V, limbsOfNat_ok 37 V, hl1, ?_⟩,
      fun k hk => by omega, hfr1⟩
    rw [limbsOfNat_ofLimbs, show 32 * 37 = 1184 by norm_num, Nat.mod_eq_of_lt hV1184]; simp [ctrProd]
  -- Phase 2: 4 HT counters
  obtain ⟨t2, hs2, hpc2, hinv2'⟩ := us_ctr_loop s hsp ht V 4 0 rfl (by norm_num) t1 hpc1 hinv2
  -- Phase 3: 5 carried sq digits (u16)
  obtain ⟨t3, hs3, hpc3, h11_3, hls3, hsq3, hct3, hfr3⟩ := us_sq s hsp V t2 hpc2 hinv2'
  -- Phase 4a: 3 chunks of 137^4
  obtain ⟨t4a, hs4a, hpc4a, hx9_4a, hls4a, hhd4a, hsq4a, hct4a, hfr4a⟩ :=
    us_p4a s hsp V t3 hpc3 h11_3 hls3 hsq3 hct3 hfr3
  -- Phase 4b: staged 66^5 + shrinking + 66^3 + zero check
  obtain ⟨t4b, k4b, c4b, hs4b, hk4b, hc4b, hfr4b, hres4b⟩ :=
    us_p4b s hsp V t4a hpc4a hx9_4a hls4a hhd4a hsq4a hct4a hfr4a
  have hsPre := ((((hs0.trans hs1).trans hs2).trans hs3).trans hs4a).trans hs4b
  rcases hres4b with ⟨hpc4b, rfl, rfl, hlt, hhd4b, hsq4b, hct4b⟩ | ⟨hpc4b, hge⟩
  · -- Accept path!
    obtain ⟨t5, hs5, hpc5, hn5, hct5, hfr5⟩ := us_walk s hsp sig hsig V t4b hpc4b hhd4b hsq4b hct4b hfr4b
    obtain ⟨t, hs6, hpc6, hx10, hx1, hx2, hr6, hm6⟩ := us_ret_ok s hsp t5 hpc5 hfr5
    refine ⟨t, US_STEPS, US_CYCLES, Steps.of_eq ((hsPre.trans hs5).trans hs6) rfl rfl, le_rfl, le_rfl,
      hpc6, hregs t hx1 hx2 hr6, hmemF t5 t hfr5 hm6, ?_, ?_⟩
    · intro hnone
      exfalso
      unfold decodeSig at hnone
      rw [show sig.getLsbD BIT_PAD = false from hpad, if_neg (by decide), extract0_toNat, ← hV] at hnone
      cases hd : FracCodec.decodeChecked smallRadices V with
      | none => have := FracCodec.decodeChecked_eq_none.mp hd; omega
      | some ds => rw [hd] at hnone; simp at hnone
    · intro p hp
      obtain ⟨_, _, hwire, hctrs⟩ := decodeSig_wire hp
      refine ⟨rfl, rfl, hx10, fun i hi => ?_, fun l => ?_⟩
      · rw [hwire i (by unfold N_NARR at hi; omega)]
        have hnv := hn5 i (by unfold N_NARR at hi; omega)
        unfold NarrAtVer at hnv ⊢
        cases hcl : narrCarryLayer i with
        | some l => rw [hcl] at hnv; exact ⟨by rw [hm6, hnv.1], by rw [hm6, hnv.2.1], by rw [hm6, hnv.2.2]⟩
        | none =>
          rw [hcl] at hnv
          by_cases h180 : i = 180
          · rw [if_pos h180] at hnv ⊢; exact ⟨by rw [hm6, hnv.1], by rw [hm6, hnv.2.1], by rw [hm6, hnv.2.2]⟩
          · rw [if_neg h180] at hnv ⊢; exact ⟨by rw [hm6, hnv.1], by rw [hm6, hnv.2.1], by rw [hm6, hnv.2.2]⟩
      · rw [hm6, hct5 l.val (by have := l.isLt; unfold D_LAYERS at this; omega), hctrs l]
  · -- Reject path (dropped limbs or final quotient nonzero => V ≥ smallRadices.prod)!
    obtain ⟨t, hsF, hpcF, hx10, hx1, hx2, hrF, hmF⟩ := us_ret_fail s hsp t4b hpc4b hfr4b
    have hnone : decodeSig sig = none := decodeSig_big hge
    refine ⟨t, 7 + 229 + 356 * 4 + 705 + 1122 + k4b + 4, 7 + 229 + 578 * 4 + 1167 + 1860 + c4b + 4,
      Steps.of_eq (hsPre.trans hsF) (by ring) (by ring),
      by unfold US_STEPS; omega, by unfold US_CYCLES; omega,
      hpcF, hregs t hx1 hx2 hrF, hmemF t4b t hfr4b hmF, fun _ => hx10,
      fun p hp => by rw [hnone] at hp; cases hp⟩

/-- `unpackSig_spec` from the loader's byte view of the signature (`SigBytesAt`). -/
theorem unpackSig_spec_bytes (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBytesAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧ NarrSigAtVer t p ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) :=
  unpackSig_spec s hpc sig (SigBitsAt.of_bytes hsig) ht hsp

end ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
