import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,873 B` (`W10-2873`) `unpack_sig` ↔ `Scheme.decodeSig` (`SigUnpack.lean`)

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
  0xff010113#32, 0x00113023#32, 0x000012b7#32, 0xb8828293#32, 0x0002c303#32, 0x00735313#32,
  0x2c031063#32, 0x05000293#32, 0x00005337#32, 0x80030313#32, 0x02400393#32, 0x0002ee03#32,
  0x01c32023#32, 0x00428293#32, 0x00430313#32, 0xfff38393#32, 0xfe0396e3#32, 0x0002ee03#32,
  0x7ffe7e13#32, 0x01c32023#32, 0x00032223#32, 0x02500593#32, 0x00000493#32, 0x00749293#32,
  0x00003337#32, 0xc0030313#32, 0x006282b3#32, 0x0402b503#32, 0xec9ff0ef#32, 0x00349293#32,
  0x00001337#32, 0x35830313#32, 0x006282b3#32, 0x00a2b023#32, 0x00148493#32, 0x00400293#32,
  0xfc54c6e3#32, 0x00002537#32, 0x89c50513#32, 0xe9dff0ef#32, 0x000054b7#32, 0x9c048493#32,
  0x00500293#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x02557333#32, 0x006480a3#32,
  0x02555533#32, 0x00600293#32, 0x02557333#32, 0x00648123#32, 0x02555533#32, 0x02557333#32,
  0x006481a3#32, 0x02555533#32, 0x00a48223#32, 0x000054b7#32, 0x90048493#32, 0x00300913#32,
  0x178f2537#32, 0x99150513#32, 0xe41ff0ef#32, 0x08d00293#32, 0x00400393#32, 0x02557333#32,
  0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32,
  0xfc0918e3#32, 0x08d00513#32, 0xe11ff0ef#32, 0x00a48023#32, 0x00148493#32, 0x01f00513#32,
  0x00600593#32, 0xe45ff0ef#32, 0x18051c63#32, 0x00a00513#32, 0x01f00593#32, 0xe61ff0ef#32,
  0x01600513#32, 0x00900593#32, 0xe29ff0ef#32, 0x16051e63#32, 0x00a00513#32, 0x01600593#32,
  0xe45ff0ef#32, 0x00c00513#32, 0x00a00593#32, 0xe0dff0ef#32, 0x16051063#32, 0x00c00513#32,
  0x00c00593#32, 0xe29ff0ef#32, 0x04300513#32, 0x00c00593#32, 0xda9ff0ef#32, 0x00a48023#32,
  0x00148493#32, 0x00000513#32, 0x00c00593#32, 0xdddff0ef#32, 0x12051863#32, 0x00000493#32,
  0x48b00913#32, 0x000059b7#32, 0x90098993#32, 0x0b400a13#32, 0x00090513#32, 0x04000593#32,
  0xd35ff0ef#32, 0x00060713#32, 0x00d00293#32, 0x0c548a63#32, 0x08f00293#32, 0x06548463#32,
  0x09800293#32, 0x06548663#32, 0x0a100293#32, 0x06548863#32, 0x0ab00293#32, 0x06548a63#32,
  0x0b300293#32, 0x06548c63#32, 0x08b4b293#32, 0x00d4b313#32, 0x03928a93#32, 0x406a8ab3#32,
  0x04090513#32, 0x000a8593#32, 0xce5ff0ef#32, 0x0009c283#32, 0x00198993#32, 0x01529333#32,
  0x006667b3#32, 0x04000393#32, 0x415383b3#32, 0x0072d833#32, 0x01590933#32, 0x04090913#32,
  0x0800006f#32, 0x00000293#32, 0x02d00a93#32, 0x0300006f#32, 0x00100293#32, 0x02d00a93#32,
  0x0240006f#32, 0x00200293#32, 0x02d00a93#32, 0x0180006f#32, 0x00300293#32, 0x02d00a93#32,
  0x00c0006f#32, 0x00400293#32, 0x02c00a93#32, 0x00005337#32, 0x9c030313#32, 0x00530333#32,
  0x00034803#32, 0x04090513#32, 0x000a8593#32, 0xc69ff0ef#32, 0x00060793#32, 0x01590933#32,
  0x04090913#32, 0x01c0006f#32, 0x04090513#32, 0x02100593#32, 0xc4dff0ef#32, 0x00060793#32,
  0x00000813#32, 0x06190913#32, 0x00048513#32, 0x9b1ff0ef#32, 0x00148493#32, 0xef44cae3#32,
  0x00000513#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x01010113#32, 0x00008067#32]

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

def usB18 : List (BitVec 32) := (usLit.drop 18).take 1
shrincs_block usS18 := symRun {} usB18 0x1000#64 5
theorem usI18 : allPcIndep usB18 = true := rfl
theorem usP18 : regFilePreserved [.x28] usS18.res.st.regs = true := rfl
theorem usM18 : usS18.res.st.mem = [] := rfl

def usB21 : List (BitVec 32) := (usLit.drop 21).take 2
shrincs_block usS21 := symRun {} usB21 0x1000#64 6
theorem usI21 : allPcIndep usB21 = true := rfl
theorem usP21 : regFilePreserved [.x9, .x11] usS21.res.st.regs = true := rfl
theorem usM21 : usS21.res.st.mem = [] := rfl

def usB23 : List (BitVec 32) := (usLit.drop 23).take 5
shrincs_block usS23 := symRun {} usB23 0x1000#64 9
theorem usI23 : allPcIndep usB23 = true := rfl
theorem usP23 : regFilePreserved [.x5, .x6, .x10] usS23.res.st.regs = true := rfl
theorem usM23 : usS23.res.st.mem = [] := rfl

def usB29 : List (BitVec 32) := (usLit.drop 29).take 8
shrincs_block usS29 := symRun {} usB29 0x1000#64 12
theorem usI29 : allPcIndep usB29 = true := rfl
theorem usP29 : regFilePreserved [.x5, .x6, .x9] usS29.res.st.regs = true := rfl

def usB37 : List (BitVec 32) := (usLit.drop 37).take 2
shrincs_block usS37 := symRun {} usB37 0x1000#64 6
theorem usI37 : allPcIndep usB37 = true := rfl
theorem usP37 : regFilePreserved [.x10] usS37.res.st.regs = true := rfl
theorem usM37 : usS37.res.st.mem = [] := rfl

def usB40 : List (BitVec 32) := (usLit.drop 40).take 4
shrincs_block usS40 := symRun {} usB40 0x1000#64 8
theorem usI40 : allPcIndep usB40 = true := rfl
theorem usP40 : regFilePreserved [.x5, .x6, .x9] usS40.res.st.regs = true := rfl
theorem usM40 : usS40.res.st.mem = [] := rfl

def usB45 : List (BitVec 32) := (usLit.drop 45).take 2
shrincs_block usS45 := symRun {} usB45 0x1000#64 6
theorem usI45 : allPcIndep usB45 = true := rfl
theorem usP45 : regFilePreserved [.x6, .x10] usS45.res.st.regs = true := rfl
theorem usM45 : usS45.res.st.mem = [] := rfl

def usB48 : List (BitVec 32) := (usLit.drop 48).take 3
shrincs_block usS48 := symRun {} usB48 0x1000#64 7
theorem usI48 : allPcIndep usB48 = true := rfl
theorem usP48 : regFilePreserved [.x5, .x6, .x10] usS48.res.st.regs = true := rfl
theorem usM48 : usS48.res.st.mem = [] := rfl

def usB52 : List (BitVec 32) := (usLit.drop 52).take 2
shrincs_block usS52 := symRun {} usB52 0x1000#64 6
theorem usI52 : allPcIndep usB52 = true := rfl
theorem usP52 : regFilePreserved [.x6, .x10] usS52.res.st.regs = true := rfl
theorem usM52 : usS52.res.st.mem = [] := rfl

def usB55 : List (BitVec 32) := (usLit.drop 55).take 1
shrincs_block usS55 := symRun {} usB55 0x1000#64 5
theorem usI55 : allPcIndep usB55 = true := rfl
theorem usP55 : regFilePreserved [.x10] usS55.res.st.regs = true := rfl
theorem usM55 : usS55.res.st.mem = [] := rfl

def usB57 : List (BitVec 32) := (usLit.drop 57).take 3
shrincs_block usS57 := symRun {} usB57 0x1000#64 7
theorem usI57 : allPcIndep usB57 = true := rfl
theorem usP57 : regFilePreserved [.x9, .x18] usS57.res.st.regs = true := rfl
theorem usM57 : usS57.res.st.mem = [] := rfl

def usB60 : List (BitVec 32) := (usLit.drop 60).take 2
shrincs_block usS60 := symRun {} usB60 0x1000#64 6
theorem usI60 : allPcIndep usB60 = true := rfl
theorem usP60 : regFilePreserved [.x10] usS60.res.st.regs = true := rfl
theorem usM60 : usS60.res.st.mem = [] := rfl

def usB63 : List (BitVec 32) := (usLit.drop 63).take 2
shrincs_block usS63 := symRun {} usB63 0x1000#64 6
theorem usI63 : allPcIndep usB63 = true := rfl
theorem usP63 : regFilePreserved [.x5, .x7] usS63.res.st.regs = true := rfl
theorem usM63 : usS63.res.st.mem = [] := rfl

def usB65 : List (BitVec 32) := (usLit.drop 65).take 1
shrincs_block usS65 := symRun {} usB65 0x1000#64 5
theorem usI65 : allPcIndep usB65 = true := rfl
theorem usP65 : regFilePreserved [.x6] usS65.res.st.regs = true := rfl
theorem usM65 : usS65.res.st.mem = [] := rfl

def usB67 : List (BitVec 32) := (usLit.drop 67).take 4
shrincs_block usS67 := symRun {} usB67 0x1000#64 8
theorem usI67 : allPcIndep usB67 = true := rfl
theorem usP67 : regFilePreserved [.x7, .x9, .x10] usS67.res.st.regs = true := rfl
theorem usM67 : usS67.res.st.mem = [] := rfl

def usB71 : List (BitVec 32) := (usLit.drop 71).take 2
shrincs_block usS71 := symRun {} usB71 0x1000#64 6
theorem usI71 : allPcIndep usB71 = true := rfl
theorem usP71 : regFilePreserved [.x18] usS71.res.st.regs = true := rfl
theorem usM71 : usS71.res.st.mem = [] := rfl

def usB73 : List (BitVec 32) := (usLit.drop 73).take 1
shrincs_block usS73 := symRun {} usB73 0x1000#64 5
theorem usI73 : allPcIndep usB73 = true := rfl
theorem usP73 : regFilePreserved [.x10] usS73.res.st.regs = true := rfl
theorem usM73 : usS73.res.st.mem = [] := rfl

def usB76 : List (BitVec 32) := (usLit.drop 76).take 1
shrincs_block usS76 := symRun {} usB76 0x1000#64 5
theorem usI76 : allPcIndep usB76 = true := rfl
theorem usP76 : regFilePreserved [.x9] usS76.res.st.regs = true := rfl
theorem usM76 : usS76.res.st.mem = [] := rfl

def usB77 : List (BitVec 32) := (usLit.drop 77).take 2
shrincs_block usS77 := symRun {} usB77 0x1000#64 6
theorem usI77 : allPcIndep usB77 = true := rfl
theorem usP77 : regFilePreserved [.x10, .x11] usS77.res.st.regs = true := rfl
theorem usM77 : usS77.res.st.mem = [] := rfl

def usB80 : List (BitVec 32) := (usLit.drop 80).take 1
shrincs_block usS80 := symRun {} usB80 0x1000#64 5
theorem usI80 : allPcIndep usB80 = true := rfl
theorem usP80 : regFilePreserved [] usS80.res.st.regs = true := rfl
theorem usM80 : usS80.res.st.mem = [] := rfl

def usB81 : List (BitVec 32) := (usLit.drop 81).take 2
shrincs_block usS81 := symRun {} usB81 0x1000#64 6
theorem usI81 : allPcIndep usB81 = true := rfl
theorem usP81 : regFilePreserved [.x10, .x11] usS81.res.st.regs = true := rfl
theorem usM81 : usS81.res.st.mem = [] := rfl

def usB84 : List (BitVec 32) := (usLit.drop 84).take 2
shrincs_block usS84 := symRun {} usB84 0x1000#64 6
theorem usI84 : allPcIndep usB84 = true := rfl
theorem usP84 : regFilePreserved [.x10, .x11] usS84.res.st.regs = true := rfl
theorem usM84 : usS84.res.st.mem = [] := rfl

def usB87 : List (BitVec 32) := (usLit.drop 87).take 1
shrincs_block usS87 := symRun {} usB87 0x1000#64 5
theorem usI87 : allPcIndep usB87 = true := rfl
theorem usP87 : regFilePreserved [] usS87.res.st.regs = true := rfl
theorem usM87 : usS87.res.st.mem = [] := rfl

def usB88 : List (BitVec 32) := (usLit.drop 88).take 2
shrincs_block usS88 := symRun {} usB88 0x1000#64 6
theorem usI88 : allPcIndep usB88 = true := rfl
theorem usP88 : regFilePreserved [.x10, .x11] usS88.res.st.regs = true := rfl
theorem usM88 : usS88.res.st.mem = [] := rfl

def usB91 : List (BitVec 32) := (usLit.drop 91).take 2
shrincs_block usS91 := symRun {} usB91 0x1000#64 6
theorem usI91 : allPcIndep usB91 = true := rfl
theorem usP91 : regFilePreserved [.x10, .x11] usS91.res.st.regs = true := rfl
theorem usM91 : usS91.res.st.mem = [] := rfl

def usB94 : List (BitVec 32) := (usLit.drop 94).take 1
shrincs_block usS94 := symRun {} usB94 0x1000#64 5
theorem usI94 : allPcIndep usB94 = true := rfl
theorem usP94 : regFilePreserved [] usS94.res.st.regs = true := rfl
theorem usM94 : usS94.res.st.mem = [] := rfl

def usB95 : List (BitVec 32) := (usLit.drop 95).take 2
shrincs_block usS95 := symRun {} usB95 0x1000#64 6
theorem usI95 : allPcIndep usB95 = true := rfl
theorem usP95 : regFilePreserved [.x10, .x11] usS95.res.st.regs = true := rfl
theorem usM95 : usS95.res.st.mem = [] := rfl

def usB98 : List (BitVec 32) := (usLit.drop 98).take 2
shrincs_block usS98 := symRun {} usB98 0x1000#64 6
theorem usI98 : allPcIndep usB98 = true := rfl
theorem usP98 : regFilePreserved [.x10, .x11] usS98.res.st.regs = true := rfl
theorem usM98 : usS98.res.st.mem = [] := rfl

def usB102 : List (BitVec 32) := (usLit.drop 102).take 1
shrincs_block usS102 := symRun {} usB102 0x1000#64 5
theorem usI102 : allPcIndep usB102 = true := rfl
theorem usP102 : regFilePreserved [.x9] usS102.res.st.regs = true := rfl
theorem usM102 : usS102.res.st.mem = [] := rfl

def usB103 : List (BitVec 32) := (usLit.drop 103).take 2
shrincs_block usS103 := symRun {} usB103 0x1000#64 6
theorem usI103 : allPcIndep usB103 = true := rfl
theorem usP103 : regFilePreserved [.x10, .x11] usS103.res.st.regs = true := rfl
theorem usM103 : usS103.res.st.mem = [] := rfl

def usB106 : List (BitVec 32) := (usLit.drop 106).take 1
shrincs_block usS106 := symRun {} usB106 0x1000#64 5
theorem usI106 : allPcIndep usB106 = true := rfl
theorem usP106 : regFilePreserved [] usS106.res.st.regs = true := rfl
theorem usM106 : usS106.res.st.mem = [] := rfl

def usB107 : List (BitVec 32) := (usLit.drop 107).take 5
shrincs_block usS107 := symRun {} usB107 0x1000#64 9
theorem usI107 : allPcIndep usB107 = true := rfl
theorem usP107 : regFilePreserved [.x9, .x18, .x19, .x20] usS107.res.st.regs = true := rfl
theorem usM107 : usS107.res.st.mem = [] := rfl

def usB112 : List (BitVec 32) := (usLit.drop 112).take 2
shrincs_block usS112 := symRun {} usB112 0x1000#64 6
theorem usI112 : allPcIndep usB112 = true := rfl
theorem usP112 : regFilePreserved [.x10, .x11] usS112.res.st.regs = true := rfl
theorem usM112 : usS112.res.st.mem = [] := rfl

def usB115 : List (BitVec 32) := (usLit.drop 115).take 1
shrincs_block usS115 := symRun {} usB115 0x1000#64 5
theorem usI115 : allPcIndep usB115 = true := rfl
theorem usP115 : regFilePreserved [.x14] usS115.res.st.regs = true := rfl
theorem usM115 : usS115.res.st.mem = [] := rfl

def usB116 : List (BitVec 32) := (usLit.drop 116).take 2
shrincs_block usS116 := symRun {} usB116 0x1000#64 6
theorem usI116 : allPcIndep usB116 = true := rfl
theorem usP116 : regFilePreserved [.x5] usS116.res.st.regs = true := rfl
theorem usM116 : usS116.res.st.mem = [] := rfl

def usB118 : List (BitVec 32) := (usLit.drop 118).take 2
shrincs_block usS118 := symRun {} usB118 0x1000#64 6
theorem usI118 : allPcIndep usB118 = true := rfl
theorem usP118 : regFilePreserved [.x5] usS118.res.st.regs = true := rfl
theorem usM118 : usS118.res.st.mem = [] := rfl

def usB120 : List (BitVec 32) := (usLit.drop 120).take 2
shrincs_block usS120 := symRun {} usB120 0x1000#64 6
theorem usI120 : allPcIndep usB120 = true := rfl
theorem usP120 : regFilePreserved [.x5] usS120.res.st.regs = true := rfl
theorem usM120 : usS120.res.st.mem = [] := rfl

def usB122 : List (BitVec 32) := (usLit.drop 122).take 2
shrincs_block usS122 := symRun {} usB122 0x1000#64 6
theorem usI122 : allPcIndep usB122 = true := rfl
theorem usP122 : regFilePreserved [.x5] usS122.res.st.regs = true := rfl
theorem usM122 : usS122.res.st.mem = [] := rfl

def usB124 : List (BitVec 32) := (usLit.drop 124).take 2
shrincs_block usS124 := symRun {} usB124 0x1000#64 6
theorem usI124 : allPcIndep usB124 = true := rfl
theorem usP124 : regFilePreserved [.x5] usS124.res.st.regs = true := rfl
theorem usM124 : usS124.res.st.mem = [] := rfl

def usB126 : List (BitVec 32) := (usLit.drop 126).take 2
shrincs_block usS126 := symRun {} usB126 0x1000#64 6
theorem usI126 : allPcIndep usB126 = true := rfl
theorem usP126 : regFilePreserved [.x5] usS126.res.st.regs = true := rfl
theorem usM126 : usS126.res.st.mem = [] := rfl

def usB128 : List (BitVec 32) := (usLit.drop 128).take 6
shrincs_block usS128 := symRun {} usB128 0x1000#64 10
theorem usI128 : allPcIndep usB128 = true := rfl
theorem usP128 : regFilePreserved [.x5, .x6, .x10, .x11, .x21] usS128.res.st.regs = true := rfl
theorem usM128 : usS128.res.st.mem = [] := rfl

def usB136 : List (BitVec 32) := (usLit.drop 136).take 9
shrincs_block usS136 := symRun {} usB136 0x1000#64 13
theorem usI136 : allPcIndep usB136 = true := rfl
theorem usP136 : regFilePreserved [.x6, .x7, .x15, .x16, .x18, .x19] usS136.res.st.regs = true := rfl
theorem usM136 : usS136.res.st.mem = [] := rfl

def usB145 : List (BitVec 32) := (usLit.drop 145).take 3
shrincs_block usS145 := symRun {} usB145 0x1000#64 7
theorem usI145 : allPcIndep usB145 = true := rfl
theorem usP145 : regFilePreserved [.x5, .x21] usS145.res.st.regs = true := rfl
theorem usM145 : usS145.res.st.mem = [] := rfl

def usB148 : List (BitVec 32) := (usLit.drop 148).take 3
shrincs_block usS148 := symRun {} usB148 0x1000#64 7
theorem usI148 : allPcIndep usB148 = true := rfl
theorem usP148 : regFilePreserved [.x5, .x21] usS148.res.st.regs = true := rfl
theorem usM148 : usS148.res.st.mem = [] := rfl

def usB151 : List (BitVec 32) := (usLit.drop 151).take 3
shrincs_block usS151 := symRun {} usB151 0x1000#64 7
theorem usI151 : allPcIndep usB151 = true := rfl
theorem usP151 : regFilePreserved [.x5, .x21] usS151.res.st.regs = true := rfl
theorem usM151 : usS151.res.st.mem = [] := rfl

def usB154 : List (BitVec 32) := (usLit.drop 154).take 3
shrincs_block usS154 := symRun {} usB154 0x1000#64 7
theorem usI154 : allPcIndep usB154 = true := rfl
theorem usP154 : regFilePreserved [.x5, .x21] usS154.res.st.regs = true := rfl
theorem usM154 : usS154.res.st.mem = [] := rfl

def usB157 : List (BitVec 32) := (usLit.drop 157).take 2
shrincs_block usS157 := symRun {} usB157 0x1000#64 6
theorem usI157 : allPcIndep usB157 = true := rfl
theorem usP157 : regFilePreserved [.x5, .x21] usS157.res.st.regs = true := rfl
theorem usM157 : usS157.res.st.mem = [] := rfl

def usB159 : List (BitVec 32) := (usLit.drop 159).take 3
shrincs_block usS159 := symRun {} usB159 0x1000#64 7
theorem usI159 : allPcIndep usB159 = true := rfl
theorem usP159 : regFilePreserved [.x6] usS159.res.st.regs = true := rfl
theorem usM159 : usS159.res.st.mem = [] := rfl

def usB163 : List (BitVec 32) := (usLit.drop 163).take 2
shrincs_block usS163 := symRun {} usB163 0x1000#64 6
theorem usI163 : allPcIndep usB163 = true := rfl
theorem usP163 : regFilePreserved [.x10, .x11] usS163.res.st.regs = true := rfl
theorem usM163 : usS163.res.st.mem = [] := rfl

def usB166 : List (BitVec 32) := (usLit.drop 166).take 4
shrincs_block usS166 := symRun {} usB166 0x1000#64 8
theorem usI166 : allPcIndep usB166 = true := rfl
theorem usP166 : regFilePreserved [.x15, .x18] usS166.res.st.regs = true := rfl
theorem usM166 : usS166.res.st.mem = [] := rfl

def usB170 : List (BitVec 32) := (usLit.drop 170).take 2
shrincs_block usS170 := symRun {} usB170 0x1000#64 6
theorem usI170 : allPcIndep usB170 = true := rfl
theorem usP170 : regFilePreserved [.x10, .x11] usS170.res.st.regs = true := rfl
theorem usM170 : usS170.res.st.mem = [] := rfl

def usB173 : List (BitVec 32) := (usLit.drop 173).take 3
shrincs_block usS173 := symRun {} usB173 0x1000#64 7
theorem usI173 : allPcIndep usB173 = true := rfl
theorem usP173 : regFilePreserved [.x15, .x16, .x18] usS173.res.st.regs = true := rfl
theorem usM173 : usS173.res.st.mem = [] := rfl

def usB176 : List (BitVec 32) := (usLit.drop 176).take 1
shrincs_block usS176 := symRun {} usB176 0x1000#64 5
theorem usI176 : allPcIndep usB176 = true := rfl
theorem usP176 : regFilePreserved [.x10] usS176.res.st.regs = true := rfl
theorem usM176 : usS176.res.st.mem = [] := rfl

def usB178 : List (BitVec 32) := (usLit.drop 178).take 2
shrincs_block usS178 := symRun {} usB178 0x1000#64 6
theorem usI178 : allPcIndep usB178 = true := rfl
theorem usP178 : regFilePreserved [.x9] usS178.res.st.regs = true := rfl
theorem usM178 : usS178.res.st.mem = [] := rfl

def usB180 : List (BitVec 32) := (usLit.drop 180).take 2
shrincs_block usS180 := symRun {} usB180 0x1000#64 6
theorem usI180 : allPcIndep usB180 = true := rfl
theorem usP180 : regFilePreserved [.x10] usS180.res.st.regs = true := rfl
theorem usM180 : usS180.res.st.mem = [] := rfl

def usB182 : List (BitVec 32) := (usLit.drop 182).take 1
shrincs_block usS182 := symRun {} usB182 0x1000#64 5
theorem usI182 : allPcIndep usB182 = true := rfl
theorem usP182 : regFilePreserved [.x10] usS182.res.st.regs = true := rfl
theorem usM182 : usS182.res.st.mem = [] := rfl

def usB183 : List (BitVec 32) := (usLit.drop 183).take 2
shrincs_block usS183 := symRun {} usB183 0x1000#64 6
theorem usI183 : allPcIndep usB183 = true := rfl
theorem usP183 : regFilePreserved [.x1, .x2] usS183.res.st.regs = true := rfl
theorem usM183 : usS183.res.st.mem = [] := rfl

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

/-- Scratch written by `unpack_sig`: `CTRS[1..4]`, `NARR` (`180 × 32` B), `LIMBS` + `HIDIG` + `CARRY_SQ` (`5 × u16`). -/
def usRegions : List (Nat × Nat) := [(0x1358, 0x1378), (0x3000, 0x46a0), (0x4800, 0x49d0)]

/-- Stack (`32` B for `unpack_sig` + nested `unpack_67_5_stage`) plus scratch regions. -/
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

theorem pcU_toNat {k : Nat} (hk : k < 1000) : (pcU k).toNat = 0x26cc + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (US : Word).toNat = 0x26cc from rfl]; omega

theorem pcU_even {k : Nat} (hk : k < 1000) : pcU k &&& ~~~1#64 = pcU k :=
  and_not1_of_even (by rw [pcU_toNat hk]; omega)

theorem us_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : usLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 186)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 22984) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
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
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_divmod_limbs) (hidx : idx < 186)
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
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_check_zero_limbs) (hidx : idx < 186)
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

theorem us_call_u67 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_unpack_67_5_stage) (hidx : idx < 186)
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
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls / 67 ^ (5 * n_chunks) ∧
      LimbsAtN v n_limbs ls' ∧
      v.getReg .x9 = BitVec.ofNat 64 (ptr + 5 * n_chunks) ∧
      (∀ j < 5 * n_chunks, (v.getByte (BitVec.ofNat 64 (ptr + j))).toNat =
        (FracCodec.ofLimbs ls / 67 ^ j) % 67) ∧
      (∀ a : Word, (0x4900 ≤ a.toNat ∧ a.toNat < 0x49c0) →
        (∀ j < 5 * n_chunks, a ≠ BitVec.ofNat 64 (ptr + j)) → v.getByte a = u.getByte a) ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x49c0 ≤ wa.toNat) →
        (wa.toNat < (s0.getReg .x2).toNat - 32 ∨ (s0.getReg .x2).toNat - 16 ≤ wa.toNat) →
        v.getMem wa = u.getMem wa) ∧
      RegsPreserved (.x1 :: unpack675StageClob) u v ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hsp16 := spU_toNat hsp
  have hsp_v0 : v0.getReg .x2 = spU s0 := hfr0.sp
  obtain ⟨hsp_al, hsp_lo, hsp_hi⟩ := hsp
  obtain ⟨v, ls', hs1_st, hpc1, hlen', hok', hval', hl', hv9, hbd, hne, _, hfr1, hr1⟩ :=
    unpack675Stage_spec v0 hpc0 (by rw [hsp_v0, hsp16]; omega) (by rw [hsp_v0, hsp16]; omega)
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
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 186)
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

/-! ### Phase 0: prologue + pad bit 22983 check (`7` steps / cycles) -/

theorem us_p0 (s : MachineState) (hpc : s.pc = pcU 0) (sig : Bytes S_BYTES) (hsig : SigBitsAt s sig)
    (hsp : SpOK (s.getReg .x2)) :
    ∃ v, Steps verifyImage s 7 7 v ∧
      v.pc = (if sig.getLsbD 22983 = false then pcU 7 else pcU 182) ∧ UsFrame s v := by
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
    have hlt : (BitVec.ofNat 64 (80 + S_BYTES - 1)).toNat = 2952 := by unfold S_BYTES; exact bv_ofNat_toNat_of_lt (by norm_num)
    rw [hlt] at hto; omega
  have hpad := sig_pad_bit hsig
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, hfr2⟩
  simp only [hv, SymState.toState_pc, usS5.res, E.eval, CmpOp.eval, BinOp.eval, hx6, hu0x5, hbyte_eq, h7]
  by_cases hp : sig.getLsbD 22983 = false
  · rw [if_pos hp, hpad.mpr hp]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
  · have hne : (s.getByte (BitVec.ofNat 64 (80 + S_BYTES - 1))).zeroExtend 64 >>> 7 ≠ 0#64 := fun h => hp (hpad.mp h)
    rw [if_neg hp, bne_iff_ne.mpr hne]; simp only [↓reduceIte]; decide

/-! ### Phase 1: copy 36 full limbs + 11-bit limb 36 `SIG → LIMBS`, zero limb 37, set `a1 = 37, s1 = 0` (`226` steps / cycles) -/

def LcpInv (s0 : MachineState) (sig : Bytes S_BYTES) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) ∧
  u.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (36 - k) ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = (sig.toNat / 2 ^ (32 * i)) % 2 ^ 32) ∧
  UsFrame s0 u

theorem us_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (k : Nat) (hk : k < 36) (u : MachineState) (hpc : u.pc = pcU 11) (hinv : LcpInv s0 sig k u) :
    ∃ v, Steps verifyImage u 6 6 v ∧ v.pc = (if k + 1 = 36 then pcU 17 else pcU 11) ∧ LcpInv s0 sig (k + 1) v := by
  obtain ⟨h5, h6, h7, hw, hfr⟩ := hinv
  have ha0 : u.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) := h5
  have hv1 : accessValid (u.getReg .x5) 4 = true :=
    accessValid_of_nat _ 4 (by rw [ha0, bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [ha0, bv_ofNat_toNat_of_lt (by omega)]; omega)
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 11 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc hv1
  have hu1x6 : u1.getReg .x6 = limbA k := by rw [hr1 .x6 (by decide), h6]; rfl
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_us 12 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) rfl rfl u1 hpc1
    (by rw [hu1x6]; exact limbA_valid (by omega))
  have hst3 := symRun_reloc usS13 usI13 (CodeAt.sub codeAt_us 13 4 (by decide)) u2 hpc2 trivial
  set v := usS13.res.st.toState u2 (usS13.res.pc.eval u2 + (pcU 13 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved usP13 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM13 u2 _
  have hu2x5 : u2.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) := by rw [hr2 .x5 (by simp), hr1 .x5 (by decide), h5]
  have hu2x6 : u2.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) := by rw [hr2 .x6 (by simp), hr1 .x6 (by decide), h6]
  have hu2x7 : u2.getReg .x7 = BitVec.ofNat 64 (36 - k) := by rw [hr2 .x7 (by simp), hr1 .x7 (by decide), h7]
  have hk1 : BitVec.ofNat 64 (36 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (36 - (k + 1)) := by
    rw [show 36 - k = (36 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
    rw [hm2, hu1x6]
    exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [limbA_toNat (by omega)]; omega)
      (by rw [limbA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, usS13.res, E.eval, CmpOp.eval, BinOp.eval, hu2x7, hk1]
    by_cases h0 : k + 1 = 36
    · have hz : 36 - (k + 1) = 0 := by omega
      rw [hz, if_pos h0]; decide
    · have hne : BitVec.ofNat 64 (36 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2x5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 1
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2x6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 1
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2x7, hk1]
  · intro i hi
    rw [getWord32_congr hm3, getWord32_congr hm2, hu1x6]
    by_cases e : i = k
    · subst e
      rw [getWord32_setWord32_eq, hx28, trunc32_zext32, ha0]
      exact sig_word32 (hfr.sigBits hsp hsig) (by omega)
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega))
        (limbA_ne (by omega) (by omega) e), getWord32_congr hm1]
      exact hw i (by omega)

theorem us_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig) :
    ∀ m k, k + m = 36 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 11 → LcpInv s0 sig k u →
      ∃ v, Steps verifyImage u (6 * m) (6 * m) v ∧ v.pc = pcU 17 ∧ LcpInv s0 sig 36 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_lcp_iter s0 hsp sig hsig k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk1 : k + 1 = 36 := by omega
      rw [if_pos hk1] at hpc1; rw [hk1] at hinv1
      exact ⟨w1, Steps.of_eq hs1 (by ring) (by ring), hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_p1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (u : MachineState) (hpc : u.pc = pcU 7) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 226 226 v ∧ v.pc = pcU 23 ∧
      v.getReg .x11 = 37#64 ∧ v.getReg .x9 = 0#64 ∧
      LimbsAtN v 37 (limbsOfNat 37 (sig.toNat % 2 ^ 1163)) ∧ UsFrame s0 v := by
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
  obtain ⟨u1, hs1, hpc1, ⟨h5, h6, _, hw1, hfr1⟩⟩ := us_lcp_loop s0 hsp sig hsig 36 0 rfl (by norm_num) u0 hu0pc hinv0
  have hv17 : accessValid (u1.getReg .x5) 4 = true :=
    accessValid_of_nat _ 4 (by rw [h5]; unfold MEMORY_BYTES; decide) (by rw [h5]; decide)
  obtain ⟨u2, hs2, hpc2, hx28_2, hr2, hm2⟩ := step_lwu codeAt_us 17 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u1 hpc1 hv17
  have hfr2 := hfr1.step hsp (c := [.x28]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hst3 := symRun_reloc usS18 usI18 (CodeAt.sub codeAt_us 18 1 (by decide)) u2 hpc2 trivial
  set u3 := usS18.res.st.toState u2 (usS18.res.pc.eval u2 + (pcU 18 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x28] u2 u3 := SymState.regsPreserved usP18 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil usM18 u2 _
  have hu3pc : u3.pc = pcU 19 := by simp only [hu3, SymState.toState_pc, usS18.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x28]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  have hu3x28_nat : (u3.getReg .x28).toNat = ((sig.toNat / 2 ^ (32 * 36)) % 2 ^ 32) % 2 ^ 11 := by
    have hraw : (u2.getReg .x28).toNat = (sig.toNat / 2 ^ (32 * 36)) % 2 ^ 32 := by
      rw [hx28_2, h5]
      change (BitVec.setWidth 64 (u1.getWord32 (BitVec.ofNat 64 (80 + 4 * 36)))).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (u1.getWord32 _).isLt (by decide))]
      exact sig_word32 (hfr1.sigBits hsp hsig) (by decide)
    simp only [hu3, SymState.toState_getReg, usS18.res, RegFile.get, E.eval, BinOp.eval]
    rw [BitVec.toNat_and, hraw, show (2047#64 : Word).toNat = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hu3x6 : u3.getReg .x6 = limbA 36 := by rw [hr3 .x6 (by decide), hr2 .x6 (by decide), h6]; rfl
  obtain ⟨u4, hs4, hpc4, hm4, hr4⟩ := step_sw codeAt_us 19 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) rfl rfl u3 hu3pc
    (by rw [hu3x6]; exact limbA_valid (by norm_num))
  have hfr4 := hfr3.step hsp (c := []) (by decide) (by decide) hr4 (fun a ha => by
    rw [hm4, hu3x6]
    exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [limbA_toNat (by norm_num)]; omega)
      (by rw [limbA_toNat (by norm_num)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  have hu4x6 : u4.getReg .x6 = limbA 36 := by rw [hr4 .x6 (by simp), hu3x6]
  have hA37 : u4.getReg .x6 + signExtend12 4#12 = limbA 37 := by rw [hu4x6]; decide
  have hsw20 : fetch verifyImage u4 = some (.base (.SW .x6 .x0 4#12)) := by
    rw [CodeAt.fetch_at codeAt_us 20 0x00032223#32 rfl u4 hpc4]; rfl
  have hv20 : accessValid (u4.getReg .x6 + signExtend12 4#12) 4 = true := by rw [hA37]; exact limbA_valid (by norm_num)
  have hs5 : Steps verifyImage u4 1 1 ((u4.setWord32 (u4.getReg .x6 + signExtend12 4#12) ((u4.getReg .x0).truncate 32)).setPC (u4.pc + 4#64)) :=
    Steps.of_sw hsw20 hv20
  set u5 := (u4.setWord32 (u4.getReg .x6 + signExtend12 4#12) ((u4.getReg .x0).truncate 32)).setPC (u4.pc + 4#64) with hu5
  have hu5pc : u5.pc = pcU 21 := by change u4.pc + 4#64 = _; rw [hpc4]; exact pc_next US 20
  have hm5 : ∀ a, u5.getMem a = (u4.setWord32 (limbA 37) 0#32).getMem a := fun a => by
    rw [hu5, MachineState.getMem_setPC, hA37]; rfl
  have hr5 : RegsPreserved [] u4 u5 := (setWord32_regsPreserved [] u4 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hfr5 := hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a ha => by
    rw [hm5]
    exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [limbA_toNat (by norm_num)]; omega)
      (by rw [limbA_toNat (by norm_num)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  have hst6 := symRun_reloc usS21 usI21 (CodeAt.sub codeAt_us 21 2 (by decide)) u5 hu5pc trivial
  set v := usS21.res.st.toState u5 (usS21.res.pc.eval u5 + (pcU 21 - 0x1000#64)) with hv
  have hr6 : RegsPreserved [.x9, .x11] u5 v := SymState.regsPreserved usP21 u5 _
  have hm6 : ∀ a, v.getMem a = u5.getMem a := SymState.memEq_of_nil usM21 u5 _
  refine ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hs2).trans hst3).trans hs4).trans hs5).trans hst6) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS21.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, usS21.res, RegFile.get, E.eval],
    by simp only [hv, SymState.toState_getReg, usS21.res, RegFile.get, E.eval],
    ?_, hfr5.step hsp (c := [.x9, .x11]) (by decide) (by decide) hr6 (fun a _ => hm6 a)⟩
  intro i hi
  rw [getWord32_congr hm6, getWord32_congr hm5,
    getWord32_setWord32_ne _ _ _ _ (limbA_align (by norm_num)) (limbA_align (by omega))
      (limbA_ne (by omega) (by norm_num) (by omega)),
    getWord32_congr hm4, hu3x6, limbsOfNat_getD 37 _ i hi]
  by_cases hi36 : i = 36
  · subst hi36
    rw [getWord32_setWord32_eq, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hu3x28_nat,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide)), smallLimb_36 sig.toNat]
  · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by norm_num)) (limbA_align (by omega))
        (limbA_ne (by omega) (by norm_num) hi36),
      getWord32_congr hm3, getWord32_congr hm2, smallLimb_lo sig.toNat (by omega), hw1 i (by omega)]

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
    (hl : l < 4) (u : MachineState) (hpc : u.pc = pcU 23) (hinv : CtrInv s0 V l u) :
    ∃ v, Steps verifyImage u 356 578 v ∧ v.pc = (if l + 1 < 4 then pcU 23 else pcU 37) ∧
      CtrInv s0 V (l + 1) v := by
  obtain ⟨h9, h11, ⟨ls, hlen, hok, hla, hval⟩, hct, hfr⟩ := hinv
  have hp6 := HtParamsTableAt.radix (hfr.htParams hsp ht) hl
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hA7 : (BitVec.ofNat 64 l <<< 7) + 11328#64 = BitVec.ofNat 64 (11328 + 128 * l) := by
    rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add]
    rw [show l * 2 ^ 7 + 11328 = 11328 + 128 * l by omega]
  have hobl0 : usS23.res.obligs u := by
    simp only [Result.obligs, usS23.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
    rw [hA7]
    exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hst0 := symRun_reloc usS23 usI23 (CodeAt.sub codeAt_us 23 5 (by decide)) u hpc hobl0
  set u0 := usS23.res.st.toState u (usS23.res.pc.eval u + (pcU 23 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10] u u0 := SymState.regsPreserved usP23 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM23 u _
  have hu0pc : u0.pc = pcU 28 := by simp only [hu0, SymState.toState_pc, usS23.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) := by
    simp only [hu0, SymState.toState_getReg, usS23.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr]; exact hp6
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hu1a0, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 28 0xec9ff0ef#32 0x1ffec8#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (htMaxCtr l) 37 (htMaxCtr_pos l)
    (le_trans (htMaxCtr_le l) (by norm_num)) (by norm_num) (by norm_num)
    ls hlen hok (LimbsAtN.of_getMem (by norm_num) hla fun a _ _ => hm0 a) hu0a0
    (by rw [hr0 .x11 (by decide), h11])
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1x11 : u1.getReg .x11 = 37#64 := by rw [hr1 .x11 (by decide), hr0 .x11 (by decide), h11]
  have hA3 : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
    rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
    rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]
  have hobl2 : usS29.res.obligs u1 := by
    simp only [Result.obligs, usS29.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1x9, h3, BitVec.add_zero]
    rw [hA3]
    exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega)
  have hst2 := symRun_reloc usS29 usI29 (CodeAt.sub codeAt_us 29 8 (by decide)) u1 hpc1 hobl2
  set v := usS29.res.st.toState u1 (usS29.res.pc.eval u1 + (pcU 29 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x6, .x9] u1 v := SymState.regsPreserved usP29 u1 _
  have hm2 : ∀ a, v.getMem a = if a = ctrW l then u1.getReg .x10 else u1.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, usS29.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu1x9, h3, hA3, BitVec.add_zero]
  have hl1bv : BitVec.ofNat 64 l + 1#64 = BitVec.ofNat 64 (l + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hspec := FracCodec.divModLimbs32_spec (htMaxCtr_pos l) ls
  have hok' := (FracCodec.divModLimbs32_ok (htMaxCtr_pos l) (le_trans (htMaxCtr_le l) (by norm_num)) hok).1
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, (hr2 .x11 (by decide)).trans hu1x11,
    ⟨(FracCodec.divModLimbs32 (htMaxCtr l) ls).1, by rw [FracCodec.length_divModLimbs32, hlen], hok', ?_, ?_⟩, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS29.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hl1bv,
      bv_ofNat_slt (show l + 1 < 2 ^ 63 by omega) (show 4 < 2 ^ 63 by norm_num)]
    by_cases hlt : l + 1 < 4
    · simp only [hlt, decide_true, ↓reduceIte]; decide
    · simp only [hlt, decide_false, ↓reduceIte, Bool.false_eq_true]; decide
  · simp only [hv, SymState.toState_getReg, usS29.res, RegFile.get, E.eval, BinOp.eval, hu1x9, hl1bv]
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
    ∀ m l, l + m = 4 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 23 → CtrInv s0 V l u →
      ∃ v, Steps verifyImage u (356 * m) (578 * m) v ∧ v.pc = pcU 37 ∧ CtrInv s0 V 4 v := by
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

/-! ### Phase 3: unpack 5 carried `sq` digits (`5 × u8` at `0x49c0`, `362` steps / `608` cycles) -/

def SqAt (u : MachineState) (V : Nat) : Prop :=
  ∀ k < 5, (u.getByte (carrySqA k)).toNat = sqdig V k

theorem us_sq (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 37) (hinv : CtrInv s0 V 4 u) :
    ∃ v, Steps verifyImage u 362 608 v ∧ v.pc = pcU 57 ∧
      v.getReg .x11 = 37#64 ∧
      (∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN v 37 ls ∧
        FracCodec.ofLimbs ls = V / (CTRP * SQP)) ∧
      SqAt v V ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  obtain ⟨_, h11, ⟨ls, hlen, hok, hla, hval⟩, hct, hfr⟩ := hinv
  have hchunk := sqdig_of_chunk V
  have hst0 := symRun_reloc usS37 usI37 (CodeAt.sub codeAt_us 37 2 (by decide)) u hpc trivial
  set u0 := usS37.res.st.toState u (usS37.res.pc.eval u + (pcU 37 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP37 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM37 u _
  have hu0pc : u0.pc = pcU 39 := by simp only [hu0, SymState.toState_pc, usS37.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 SQP := by
    simp only [hu0, SymState.toState_getReg, usS37.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hu1a0, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 39 0xe9dff0ef#32 0x1ffe9c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 SQP 37 (by decide) (by decide) (by norm_num) (by norm_num)
    ls hlen hok (LimbsAtN.of_getMem (by norm_num) hla fun a _ _ => hm0 a) hu0a0
    (by rw [hr0 .x11 (by decide), h11])
  set ls1 := (FracCodec.divModLimbs32 SQP ls).1
  have hsp1 := FracCodec.divModLimbs32_spec (D := SQP) (by decide) ls
  have hok1 := (FracCodec.divModLimbs32_ok (D := SQP) (by decide) (by decide) hok).1
  have hlen1 : ls1.length = 37 := by rw [FracCodec.length_divModLimbs32, hlen]
  have hval1 : FracCodec.ofLimbs ls1 = V / (CTRP * SQP) := by
    rw [hsp1.1, hval, Nat.div_div_eq_div_mul]; rfl
  set rem := (V / CTRP) % SQP
  have hrem_eq : (FracCodec.divModLimbs32 SQP ls).2 = rem := by rw [hsp1.2, hval]; rfl
  have hrem_lt : rem < 6300 := by rw [← SQP_val]; exact Nat.mod_lt _ (by decide)
  rw [hrem_eq] at hu1a0
  have hst2 := symRun_reloc usS40 usI40 (CodeAt.sub codeAt_us 40 4 (by decide)) u1 hpc1 trivial
  set u2 := usS40.res.st.toState u1 (usS40.res.pc.eval u1 + (pcU 40 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x6, .x9] u1 u2 := SymState.regsPreserved usP40 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM40 u1 _
  have hu2pc : u2.pc = pcU 44 := by simp only [hu2, SymState.toState_pc, usS40.res, E.eval]; decide
  have hu2x9 : u2.getReg .x9 = 0x49c0#64 := by
    simp only [hu2, SymState.toState_getReg, usS40.res, RegFile.get, E.eval, BinOp.eval]
  have hu2x5 : u2.getReg .x5 = 5#64 := by simp only [hu2, SymState.toState_getReg, usS40.res, RegFile.get, E.eval]
  have hu2x6 : u2.getReg .x6 = BitVec.ofNat 64 (rem % 5) := by
    simp only [hu2, SymState.toState_getReg, usS40.res, RegFile.get, E.eval, BinOp.eval, hu1a0]
    exact rv64_remu_ofNat' rem 5 (by omega) (by decide) (by decide)
  have hu2x10 : u2.getReg .x10 = BitVec.ofNat 64 rem := (hr2 .x10 (by decide)).trans hu1a0
  have hfr2 := hfr1.step hsp (c := [.x5, .x6, .x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hsb_frame : ∀ (st : MachineState) (k : Nat) (hk : k < 5) (b : BitVec 8) (a : Word),
      (∀ r ∈ usRegions, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
      (st.setByte (carrySqA k) b).getMem a = st.getMem a := fun st k hk b a ha =>
    setByte_frame st (carrySqA k) b (lo := 0x4800) (hi := 0x49d0) (by rw [carrySqA_toNat (by omega)]; omega)
      (by rw [carrySqA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this)
  -- [44] sb t1, 0(s1) -> carrySqA 0
  have hA0 : u2.getReg .x9 + signExtend12 0#12 = carrySqA 0 := by rw [hu2x9]; decide
  obtain ⟨u3, hs3, hpc3, hm3, hr3⟩ := step_sb codeAt_us 44 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u2 hu2pc (by rw [hA0]; exact carrySqA_valid (by decide))
  have hm3' : ∀ a, u3.getMem a = (u2.setByte (carrySqA 0) ((BitVec.ofNat 64 (rem % 5)).truncate 8)).getMem a := fun a => by
    rw [hm3, hA0, hu2x6]
  have hfr3 := hfr2.step hsp (c := []) (by decide) (by decide) hr3 (fun a ha => by rw [hm3']; exact hsb_frame u2 0 (by decide) _ a ha)
  -- [45..46] divu a0, a0, t0; remu t1, a0, t0
  have hst4 := symRun_reloc usS45 usI45 (CodeAt.sub codeAt_us 45 2 (by decide)) u3 hpc3 trivial
  set u4 := usS45.res.st.toState u3 (usS45.res.pc.eval u3 + (pcU 45 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x6, .x10] u3 u4 := SymState.regsPreserved usP45 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM45 u3 _
  have hu4pc : u4.pc = pcU 47 := by simp only [hu4, SymState.toState_pc, usS45.res, E.eval]; decide
  have hu3x5 : u3.getReg .x5 = 5#64 := (hr3 .x5 (by simp)).trans hu2x5
  have hu3x10 : u3.getReg .x10 = BitVec.ofNat 64 rem := (hr3 .x10 (by simp)).trans hu2x10
  have hu4x10 : u4.getReg .x10 = BitVec.ofNat 64 (rem / 5) := by
    simp only [hu4, SymState.toState_getReg, usS45.res, RegFile.get, E.eval, BinOp.eval, hu3x10, hu3x5]
    exact rv64_divu_ofNat' rem 5 (by omega) (by decide) (by decide)
  have hu4x6 : u4.getReg .x6 = BitVec.ofNat 64 ((rem / 5) % 5) := by
    simp only [hu4, SymState.toState_getReg, usS45.res, RegFile.get, E.eval, BinOp.eval, hu3x10, hu3x5]
    rw [rv64_divu_ofNat' rem 5 (by omega) (by decide) (by decide)]
    exact rv64_remu_ofNat' (rem / 5) 5 (by omega) (by decide) (by decide)
  have hu4x9 : u4.getReg .x9 = 0x49c0#64 := (hr4 .x9 (by decide)).trans ((hr3 .x9 (by simp)).trans hu2x9)
  have hfr4 := hfr3.step hsp (c := [.x6, .x10]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  -- [47] sb t1, 1(s1) -> carrySqA 1
  have hA1 : u4.getReg .x9 + signExtend12 1#12 = carrySqA 1 := by rw [hu4x9]; decide
  obtain ⟨u5, hs5, hpc5, hm5, hr5⟩ := step_sb codeAt_us 47 0x006480a3#32 (rs1 := .x9) (rs2 := .x6) (off := 1#12)
    rfl rfl u4 hu4pc (by rw [hA1]; exact carrySqA_valid (by decide))
  have hm5' : ∀ a, u5.getMem a = (u4.setByte (carrySqA 1) ((BitVec.ofNat 64 ((rem / 5) % 5)).truncate 8)).getMem a := fun a => by
    rw [hm5, hA1, hu4x6]
  have hfr5 := hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a ha => by rw [hm5']; exact hsb_frame u4 1 (by decide) _ a ha)
  -- [48..50] divu a0, a0, t0; li t0, 6; remu t1, a0, t0
  have hst6 := symRun_reloc usS48 usI48 (CodeAt.sub codeAt_us 48 3 (by decide)) u5 hpc5 trivial
  set u6 := usS48.res.st.toState u5 (usS48.res.pc.eval u5 + (pcU 48 - 0x1000#64)) with hu6
  have hr6 : RegsPreserved [.x5, .x6, .x10] u5 u6 := SymState.regsPreserved usP48 u5 _
  have hm6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil usM48 u5 _
  have hu6pc : u6.pc = pcU 51 := by simp only [hu6, SymState.toState_pc, usS48.res, E.eval]; decide
  have hu5x5 : u5.getReg .x5 = 5#64 := (hr5 .x5 (by simp)).trans ((hr4 .x5 (by decide)).trans hu3x5)
  have hu5x10 : u5.getReg .x10 = BitVec.ofNat 64 (rem / 5) := (hr5 .x10 (by simp)).trans hu4x10
  have hu6x5 : u6.getReg .x5 = 6#64 := by simp only [hu6, SymState.toState_getReg, usS48.res, RegFile.get, E.eval]
  have hu6x10 : u6.getReg .x10 = BitVec.ofNat 64 ((rem / 5) / 5) := by
    simp only [hu6, SymState.toState_getReg, usS48.res, RegFile.get, E.eval, BinOp.eval, hu5x10, hu5x5]
    exact rv64_divu_ofNat' (rem / 5) 5 (by omega) (by decide) (by decide)
  have hu6x6 : u6.getReg .x6 = BitVec.ofNat 64 (((rem / 5) / 5) % 6) := by
    simp only [hu6, SymState.toState_getReg, usS48.res, RegFile.get, E.eval, BinOp.eval, hu5x10, hu5x5]
    rw [rv64_divu_ofNat' (rem / 5) 5 (by omega) (by decide) (by decide)]
    exact rv64_remu_ofNat' ((rem / 5) / 5) 6 (by omega) (by decide) (by decide)
  have hu6x9 : u6.getReg .x9 = 0x49c0#64 := (hr6 .x9 (by decide)).trans ((hr5 .x9 (by simp)).trans hu4x9)
  have hfr6 := hfr5.step hsp (c := [.x5, .x6, .x10]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  -- [51] sb t1, 2(s1) -> carrySqA 2
  have hA2 : u6.getReg .x9 + signExtend12 2#12 = carrySqA 2 := by rw [hu6x9]; decide
  obtain ⟨u7, hs7, hpc7, hm7, hr7⟩ := step_sb codeAt_us 51 0x00648123#32 (rs1 := .x9) (rs2 := .x6) (off := 2#12)
    rfl rfl u6 hu6pc (by rw [hA2]; exact carrySqA_valid (by decide))
  have hm7' : ∀ a, u7.getMem a = (u6.setByte (carrySqA 2) ((BitVec.ofNat 64 (((rem / 5) / 5) % 6)).truncate 8)).getMem a := fun a => by
    rw [hm7, hA2, hu6x6]
  have hfr7 := hfr6.step hsp (c := []) (by decide) (by decide) hr7 (fun a ha => by rw [hm7']; exact hsb_frame u6 2 (by decide) _ a ha)
  -- [52..53] divu a0, a0, t0; remu t1, a0, t0
  have hst8 := symRun_reloc usS52 usI52 (CodeAt.sub codeAt_us 52 2 (by decide)) u7 hpc7 trivial
  set u8 := usS52.res.st.toState u7 (usS52.res.pc.eval u7 + (pcU 52 - 0x1000#64)) with hu8
  have hr8 : RegsPreserved [.x6, .x10] u7 u8 := SymState.regsPreserved usP52 u7 _
  have hm8 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil usM52 u7 _
  have hu8pc : u8.pc = pcU 54 := by simp only [hu8, SymState.toState_pc, usS52.res, E.eval]; decide
  have hu7x5 : u7.getReg .x5 = 6#64 := (hr7 .x5 (by simp)).trans hu6x5
  have hu7x10 : u7.getReg .x10 = BitVec.ofNat 64 ((rem / 5) / 5) := (hr7 .x10 (by simp)).trans hu6x10
  have hu8x10 : u8.getReg .x10 = BitVec.ofNat 64 (((rem / 5) / 5) / 6) := by
    simp only [hu8, SymState.toState_getReg, usS52.res, RegFile.get, E.eval, BinOp.eval, hu7x10, hu7x5]
    exact rv64_divu_ofNat' ((rem / 5) / 5) 6 (by omega) (by decide) (by decide)
  have hu8x6 : u8.getReg .x6 = BitVec.ofNat 64 ((((rem / 5) / 5) / 6) % 6) := by
    simp only [hu8, SymState.toState_getReg, usS52.res, RegFile.get, E.eval, BinOp.eval, hu7x10, hu7x5]
    rw [rv64_divu_ofNat' ((rem / 5) / 5) 6 (by omega) (by decide) (by decide)]
    exact rv64_remu_ofNat' (((rem / 5) / 5) / 6) 6 (by omega) (by decide) (by decide)
  have hu8x9 : u8.getReg .x9 = 0x49c0#64 := (hr8 .x9 (by decide)).trans ((hr7 .x9 (by simp)).trans hu6x9)
  have hfr8 := hfr7.step hsp (c := [.x6, .x10]) (by decide) (by decide) hr8 (fun a _ => hm8 a)
  -- [54] sb t1, 3(s1) -> carrySqA 3
  have hA3 : u8.getReg .x9 + signExtend12 3#12 = carrySqA 3 := by rw [hu8x9]; decide
  obtain ⟨u9, hs9, hpc9, hm9, hr9⟩ := step_sb codeAt_us 54 0x006481a3#32 (rs1 := .x9) (rs2 := .x6) (off := 3#12)
    rfl rfl u8 hu8pc (by rw [hA3]; exact carrySqA_valid (by decide))
  have hm9' : ∀ a, u9.getMem a = (u8.setByte (carrySqA 3) ((BitVec.ofNat 64 ((((rem / 5) / 5) / 6) % 6)).truncate 8)).getMem a := fun a => by
    rw [hm9, hA3, hu8x6]
  have hfr9 := hfr8.step hsp (c := []) (by decide) (by decide) hr9 (fun a ha => by rw [hm9']; exact hsb_frame u8 3 (by decide) _ a ha)
  -- [55] divu a0, a0, t0
  have hst10 := symRun_reloc usS55 usI55 (CodeAt.sub codeAt_us 55 1 (by decide)) u9 hpc9 trivial
  set u10 := usS55.res.st.toState u9 (usS55.res.pc.eval u9 + (pcU 55 - 0x1000#64)) with hu10
  have hr10 : RegsPreserved [.x10] u9 u10 := SymState.regsPreserved usP55 u9 _
  have hm10 : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil usM55 u9 _
  have hu10pc : u10.pc = pcU 56 := by simp only [hu10, SymState.toState_pc, usS55.res, E.eval]; decide
  have hu9x5 : u9.getReg .x5 = 6#64 := (hr9 .x5 (by simp)).trans ((hr8 .x5 (by decide)).trans hu7x5)
  have hu9x10 : u9.getReg .x10 = BitVec.ofNat 64 (((rem / 5) / 5) / 6) := (hr9 .x10 (by simp)).trans hu8x10
  have hu10x10 : u10.getReg .x10 = BitVec.ofNat 64 ((((rem / 5) / 5) / 6) / 6) := by
    simp only [hu10, SymState.toState_getReg, usS55.res, RegFile.get, E.eval, BinOp.eval, hu9x10, hu9x5]
    exact rv64_divu_ofNat' (((rem / 5) / 5) / 6) 6 (by omega) (by decide) (by decide)
  have hu10x9 : u10.getReg .x9 = 0x49c0#64 := (hr10 .x9 (by decide)).trans ((hr9 .x9 (by simp)).trans hu8x9)
  have hfr10 := hfr9.step hsp (c := [.x10]) (by decide) (by decide) hr10 (fun a _ => hm10 a)
  -- [56] sb a0, 4(s1) -> carrySqA 4
  have hA4 : u10.getReg .x9 + signExtend12 4#12 = carrySqA 4 := by rw [hu10x9]; decide
  obtain ⟨v, hs11, hvpc, hm11, hr11⟩ := step_sb codeAt_us 56 0x00a48223#32 (rs1 := .x9) (rs2 := .x10) (off := 4#12)
    rfl rfl u10 hu10pc (by rw [hA4]; exact carrySqA_valid (by decide))
  have hm11' : ∀ a, v.getMem a = (u10.setByte (carrySqA 4) ((BitVec.ofNat 64 ((((rem / 5) / 5) / 6) / 6)).truncate 8)).getMem a := fun a => by
    rw [hm11, hA4, hu10x10]
  have hfr11 := hfr10.step hsp (c := []) (by decide) (by decide) hr11 (fun a ha => by rw [hm11']; exact hsb_frame u10 4 (by decide) _ a ha)
  have hall := ((((((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hst6).trans hs7).trans hst8).trans hs9).trans hst10).trans hs11
  have hmem_sq : ∀ wa : Word, (wa.toNat < 0x49c0 ∨ 0x49c8 ≤ wa.toNat) → v.getMem wa = u1.getMem wa := fun wa hwa => by
    rw [hm11', getMem_setByte_ne _ _ _ _ (carrySqA_frame (by decide) wa hwa), hm10,
        hm9', getMem_setByte_ne _ _ _ _ (carrySqA_frame (by decide) wa hwa), hm8,
        hm7', getMem_setByte_ne _ _ _ _ (carrySqA_frame (by decide) wa hwa), hm6,
        hm5', getMem_setByte_ne _ _ _ _ (carrySqA_frame (by decide) wa hwa), hm4,
        hm3', getMem_setByte_ne _ _ _ _ (carrySqA_frame (by decide) wa hwa), hm2]
  have ht8 : ∀ n, n < 256 → ((BitVec.ofNat 64 n).truncate 8).toNat = n := fun n hn => by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hn]
  refine ⟨v, Steps.of_eq hall rfl rfl, hvpc,
    (hr11 .x11 (by simp)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by simp)).trans
      ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by simp)).trans ((hr6 .x11 (by decide)).trans
      ((hr5 .x11 (by simp)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by simp)).trans
      ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans ((hr0 .x11 (by decide)).trans h11))))))))))),
    ⟨ls1, hlen1, hok1, LimbsAtN.of_getMem (by norm_num) hla1 (fun a ha1 ha2 => hmem_sq a (Or.inl (by omega))), hval1⟩,
    ?_, fun l hl => by
      rw [hmem_sq _ (Or.inl (by rw [ctrW_toNat hl]; omega)),
          hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl, hfr11⟩
  intro k hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [getByte_congr hm11', getByte_setByte_ne _ _ _ _ (carrySqA_ne (by decide) (by decide) (by decide)),
        getByte_congr hm10, getByte_congr hm9', getByte_setByte_ne _ _ _ _ (carrySqA_ne (by decide) (by decide) (by decide)),
        getByte_congr hm8, getByte_congr hm7', getByte_setByte_ne _ _ _ _ (carrySqA_ne (by decide) (by decide) (by decide)),
        getByte_congr hm6, getByte_congr hm5', getByte_setByte_ne _ _ _ _ (carrySqA_ne (by decide) (by decide) (by decide)),
        getByte_congr hm4, getByte_congr hm3', getByte_setByte_eq, ht8 _ (by omega), hchunk.1]
  · rw [getByte_congr hm11', getByte_setByte_ne _ _ _ _ (carrySqA_ne (by decide) (by decide) (by decide)),
        getByte_congr hm10, getByte_congr hm9', getByte_setByte_ne _ _ _ _ (carrySqA_ne (by decide) (by decide) (by decide)),
        getByte_congr hm8, getByte_congr hm7', getByte_setByte_ne _ _ _ _ (carrySqA_ne (by decide) (by decide) (by decide)),
        getByte_congr hm6, getByte_congr hm5', getByte_setByte_eq, ht8 _ (by omega), hchunk.2.1]
  · rw [getByte_congr hm11', getByte_setByte_ne _ _ _ _ (carrySqA_ne (by decide) (by decide) (by decide)),
        getByte_congr hm10, getByte_congr hm9', getByte_setByte_ne _ _ _ _ (carrySqA_ne (by decide) (by decide) (by decide)),
        getByte_congr hm8, getByte_congr hm7', getByte_setByte_eq, ht8 _ (by omega), hchunk.2.2.1]
  · rw [getByte_congr hm11', getByte_setByte_ne _ _ _ _ (carrySqA_ne (by decide) (by decide) (by decide)),
        getByte_congr hm10, getByte_congr hm9', getByte_setByte_eq, ht8 _ (by omega), hchunk.2.2.2.1]
  · rw [getByte_congr hm11', getByte_setByte_eq, ht8 _ (by omega), hchunk.2.2.2.2]

/-! ### Phase 4a: 3 chunks of `141^4` (`n = 37`, `1,122` steps / `1,860` cycles) -/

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
  u.getReg .x5 = 141#64 ∧ u.getReg .x7 = BitVec.ofNat 64 (4 - m) ∧
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + 4 * k + m) ∧
  u.getReg .x10 = BitVec.ofNat 64 (c / 141 ^ m) ∧
  u.getReg .x11 = 37#64 ∧ u.getReg .x18 = BitVec.ofNat 64 (3 - k) ∧
  LimbsAtN u 37 ls ∧ HidigAt u V (4 * k + m) ∧ SqAt u V ∧ CtrsAt u V 4 ∧ UsFrame s0 u

def ChunkInv0 (s0 : MachineState) (V k : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + 4 * k) ∧
  u.getReg .x11 = 37#64 ∧
  u.getReg .x18 = BitVec.ofNat 64 (3 - k) ∧
  (∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN u 37 ls ∧
    FracCodec.ofLimbs ls = V / (CTRP * SQP * 141 ^ (4 * k))) ∧
  HidigAt u V (4 * k) ∧ SqAt u V ∧ CtrsAt u V 4 ∧ UsFrame s0 u

theorem chunkD_val0 : (395254161 : Nat) = 141 ^ 4 := by norm_num

theorem us_split_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c m : Nat) (ls : List Nat)
    (hk : k < 3) (hm : m < 4) (hc : c = (V / (CTRP * SQP * 141 ^ (4 * k))) % 141 ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 65) (hinv : SplitInv0 s0 V k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 71 else pcU 65) ∧
      SplitInv0 s0 V k c (m + 1) ls v := by
  obtain ⟨h5, h7, h9, h10, h11, h18, hla, hhd, hsq, hct, hfr⟩ := hinv
  have hclt : c < 141 ^ 4 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hcq : c / 141 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hclt (by norm_num))
  have hst0 := symRun_reloc usS65 usI65 (CodeAt.sub codeAt_us 65 1 (by decide)) u hpc trivial
  set u0 := usS65.res.st.toState u (usS65.res.pc.eval u + (pcU 65 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP65 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM65 u _
  have hu0pc : u0.pc = pcU 66 := by simp only [hu0, SymState.toState_pc, usS65.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 141 ^ m) % 141) := by
    simp only [hu0, SymState.toState_getReg, usS65.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ 141 hcq (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (4 * k + m) := by rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (4 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 66 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12) rfl rfl
    u0 hu0pc (by rw [hse0]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hst2 := symRun_reloc usS67 usI67 (CodeAt.sub codeAt_us 67 4 (by decide)) u1 hpc1 trivial
  set v := usS67.res.st.toState u1 (usS67.res.pc.eval u1 + (pcU 67 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP67 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM67 u1 _
  have hu1x5 : u1.getReg .x5 = 141#64 := (hr1 .x5 (by simp)).trans ((hr0 .x5 (by decide)).trans h5)
  have hu1x7 : u1.getReg .x7 = BitVec.ofNat 64 (4 - m) := (hr1 .x7 (by simp)).trans ((hr0 .x7 (by decide)).trans h7)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 (0x4900 + 4 * k + m) := (hr1 .x9 (by simp)).trans ((hr0 .x9 (by decide)).trans h9)
  have hu1x10 : u1.getReg .x10 = BitVec.ofNat 64 (c / 141 ^ m) := (hr1 .x10 (by simp)).trans ((hr0 .x10 (by decide)).trans h10)
  have hm1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hdig : (c / 141 ^ m) % 141 = hdig V (4 * k + m) := by
    rw [hc, chunkDigit 141 _ m hm, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, hdig_g0 V (by omega)]
  have hmem_out : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49c0 ≤ a.toNat) → v.getMem a = u.getMem a := fun a ha => by
    rw [hm2, hm1, hse0, setByte_frame _ _ _ (lo := 0x4900) (hi := 0x49c0) (by rw [hidigA_toNat (by omega)]; omega)
      (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a ha, hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_,
    (hr2 .x5 (by decide)).trans hu1x5,
    by simp only [hv, SymState.toState_getReg, usS67.res, RegFile.get, E.eval, BinOp.eval, hu1x7, hm1bv],
    by simp only [hv, SymState.toState_getReg, usS67.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
       rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1,
    by simp only [hv, SymState.toState_getReg, usS67.res, RegFile.get, E.eval, BinOp.eval, hu1x10, hu1x5]
       rw [rv64_divu_ofNat' _ 141 hcq (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ],
    (hr2 .x11 (by decide)).trans ((hr1 .x11 (by simp)).trans ((hr0 .x11 (by decide)).trans h11)),
    (hr2 .x18 (by decide)).trans ((hr1 .x18 (by simp)).trans ((hr0 .x18 (by decide)).trans h18)),
    LimbsAtN.of_getMem (by norm_num) hla (fun a _ ha2 => hmem_out a (Or.inl ha2)), ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS67.res, E.eval, CmpOp.eval, BinOp.eval, hu1x7, hm1bv]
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
  · intro j hj; unfold MachineState.getByte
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
    (hk : k < 3) (hc : c = (V / (CTRP * SQP * 141 ^ (4 * k))) % 141 ^ 4) :
    ∀ r m, m + r = 4 → 1 ≤ r → ∀ u : MachineState, u.pc = pcU 65 → SplitInv0 s0 V k c m ls u →
      ∃ v, Steps verifyImage u (6 * r) (12 * r) v ∧ v.pc = pcU 71 ∧ SplitInv0 s0 V k c 4 ls v := by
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
    (u : MachineState) (hpc : u.pc = pcU 60) (hinv : ChunkInv0 s0 V k u) :
    ∃ v, Steps verifyImage u 373 619 v ∧ v.pc = (if k + 1 = 3 then pcU 73 else pcU 60) ∧
      ChunkInv0 s0 V (k + 1) v := by
  obtain ⟨h9, h11, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hsq, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS60 usI60 (CodeAt.sub codeAt_us 60 2 (by decide)) u hpc trivial
  set u0 := usS60.res.st.toState u (usS60.res.pc.eval u + (pcU 60 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP60 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM60 u _
  have hu0pc : u0.pc = pcU 62 := by simp only [hu0, SymState.toState_pc, usS60.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (141 ^ 4) := by
    simp only [hu0, SymState.toState_getReg, usS60.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hu1a0, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 62 0xe41ff0ef#32 0x1ffe40#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (141 ^ 4) 37 (by decide) (by decide) (by norm_num) (by norm_num)
    ls hlen hok (LimbsAtN.of_getMem (by norm_num) hla fun a _ _ => hm0 a) hu0a0
    (by rw [hr0 .x11 (by decide), h11])
  have hst2 := symRun_reloc usS63 usI63 (CodeAt.sub codeAt_us 63 2 (by decide)) u1 hpc1 trivial
  set u2 := usS63.res.st.toState u1 (usS63.res.pc.eval u1 + (pcU 63 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP63 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM63 u1 _
  have hu2pc : u2.pc = pcU 65 := by simp only [hu2, SymState.toState_pc, usS63.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hspec := FracCodec.divModLimbs32_spec (D := 141 ^ 4) (by decide) ls
  have hok' := (FracCodec.divModLimbs32_ok (D := 141 ^ 4) (by decide) (by decide) hok).1
  set c := (V / (CTRP * SQP * 141 ^ (4 * k))) % 141 ^ 4
  have hinvS : SplitInv0 s0 V k c 0 (FracCodec.divModLimbs32 (141 ^ 4) ls).1 u2 := by
    refine ⟨by simp only [hu2, SymState.toState_getReg, usS63.res, RegFile.get, E.eval],
      by simp only [hu2, SymState.toState_getReg, usS63.res, RegFile.get, E.eval],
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
        unfold MachineState.getByte
        rw [hm2, hm1 _ (Or.inr (by rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega)), hm0]
        exact hsq j hj,
      fun j hj => by
        rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hj]; omega)), hm0]
        exact hct j hj,
      hfr2⟩
  obtain ⟨u3, hs3, hpc3, ⟨_, _, hu3x9, _, hu3x11, hu3x18, hla3, hhd3, hsq3, hct3, hfr3⟩⟩ :=
    us_split_loop0 s0 hsp V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hinvS
  have hst4 := symRun_reloc usS71 usI71 (CodeAt.sub codeAt_us 71 2 (by decide)) u3 hpc3 trivial
  set v := usS71.res.st.toState u3 (usS71.res.pc.eval u3 + (pcU 71 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP71 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM71 u3 _
  have hk1bv : BitVec.ofNat 64 (3 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (3 - (k + 1)) := by
    rw [show 3 - k = (3 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_,
    by rw [hr4 .x9 (by decide), hu3x9]; congr 1,
    (hr4 .x11 (by decide)).trans hu3x11,
    by simp only [hv, SymState.toState_getReg, usS71.res, RegFile.get, E.eval, BinOp.eval, hu3x18, hk1bv],
    ⟨_, by rw [FracCodec.length_divModLimbs32, hlen], hok', LimbsAtN.of_getMem (by norm_num) hla3 (fun a _ _ => hm4 a), ?_⟩,
    fun j hj => by rw [getByte_congr hm4]; exact hhd3 j (by omega),
    fun j hj => by rw [getByte_congr hm4]; exact hsq3 j hj,
    fun j hj => by rw [hm4]; exact hct3 j hj,
    hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, usS71.res, E.eval, CmpOp.eval, BinOp.eval, hu3x18, hk1bv]
    by_cases h0 : k + 1 = 3
    · rw [if_pos h0, show 3 - (k + 1) = 0 by omega]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (3 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_neg h0, bne_iff_ne.mpr hne]; simp only [↓reduceIte]; decide
  · rw [hspec.1, hval, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, show 4 * k + 4 = 4 * (k + 1) by omega]

theorem us_p4a_chunks (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 57)
    (h11 : u.getReg .x11 = 37#64)
    (hls : ∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN u 37 ls ∧
      FracCodec.ofLimbs ls = V / (CTRP * SQP))
    (hsq : SqAt u V) (hct : CtrsAt u V 4) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 1122 1860 v ∧ v.pc = pcU 73 ∧
      v.getReg .x9 = BitVec.ofNat 64 (0x4900 + 12) ∧ v.getReg .x11 = 37#64 ∧
      (∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN v 37 ls ∧
        FracCodec.ofLimbs ls = V / (CTRP * SQP * 141 ^ 12)) ∧
      HidigAt v V 12 ∧ SqAt v V ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS57 usI57 (CodeAt.sub codeAt_us 57 3 (by decide)) u hpc trivial
  set u0 := usS57.res.st.toState u (usS57.res.pc.eval u + (pcU 57 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18] u u0 := SymState.regsPreserved usP57 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM57 u _
  have hu0pc : u0.pc = pcU 60 := by simp only [hu0, SymState.toState_pc, usS57.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨ls, hlen, hok, hla, hval⟩ := hls
  have hinv0 : ChunkInv0 s0 V 0 u0 := ⟨
    by simp only [hu0, SymState.toState_getReg, usS57.res, RegFile.get, E.eval, BinOp.eval],
    (hr0 .x11 (by decide)).trans h11,
    by simp only [hu0, SymState.toState_getReg, usS57.res, RegFile.get, E.eval],
    ⟨ls, hlen, hok, LimbsAtN.of_getMem (by norm_num) hla (fun a _ _ => hm0 a), by simpa using hval⟩,
    fun j hj => by omega, fun j hj => by rw [getByte_congr hm0]; exact hsq j hj,
    fun j hj => by rw [hm0]; exact hct j hj, hfr0⟩
  obtain ⟨u1, hs1, hpc1, hinv1⟩ := us_chunk_iter0 s0 hsp V 0 (by decide) u0 hu0pc hinv0
  rw [if_neg (by decide)] at hpc1
  obtain ⟨u2, hs2, hpc2, hinv2⟩ := us_chunk_iter0 s0 hsp V 1 (by decide) u1 hpc1 hinv1
  rw [if_neg (by decide)] at hpc2
  obtain ⟨v, hs3, hpc3, ⟨hv9, hv11, _, hls3, hhd3, hsq3, hct3, hfr3⟩⟩ := us_chunk_iter0 s0 hsp V 2 (by decide) u2 hpc2 hinv2
  rw [if_pos rfl] at hpc3
  exact ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hs3) rfl rfl, hpc3, hv9, hv11, hls3, hhd3, hsq3, hct3, hfr3⟩


/-- Phase 4a complete (`pcU 57 → pcU 77`, `1,468` steps / `2,428` cycles): 13 step-1 base-141 digits (`3 × 141⁴ + 141`). -/
theorem us_p4a (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 57)
    (h11 : u.getReg .x11 = 37#64)
    (hls : ∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN u 37 ls ∧
      FracCodec.ofLimbs ls = V / (CTRP * SQP))
    (hsq : SqAt u V) (hct : CtrsAt u V 4) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 1468 2428 v ∧ v.pc = pcU 77 ∧
      v.getReg .x9 = BitVec.ofNat 64 (0x4900 + 13) ∧
      (∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN v 37 ls ∧
        FracCodec.ofLimbs ls = V / (CTRP * SQP * 141 ^ 13)) ∧
      HidigAt v V 13 ∧ SqAt v V ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  obtain ⟨u0, hs0, hpc0, hx9_0, hx11_0, ⟨ls, hlen, hok, hla, hval⟩, hhd0, hsq0, hct0, hfr0⟩ :=
    us_p4a_chunks s0 hsp V u hpc h11 hls hsq hct hfr
  -- [73] addi a0, zero, 141
  have hst1 := symRun_reloc usS73 usI73 (CodeAt.sub codeAt_us 73 1 (by decide)) u0 hpc0 trivial
  set u1 := usS73.res.st.toState u0 (usS73.res.pc.eval u0 + (pcU 73 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved usP73 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil usM73 u0 _
  have hu1pc : u1.pc = pcU 74 := by simp only [hu1, SymState.toState_pc, usS73.res, E.eval]; decide
  have hu1a0 : u1.getReg .x10 = BitVec.ofNat 64 141 := by
    simp only [hu1, SymState.toState_getReg, usS73.res, RegFile.get, E.eval]
  have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  -- [74] call divmod_limbs(141, 37)
  obtain ⟨u2, hs2, hpc2, hla2, hu2a0, hr2, hm2, hfr2⟩ := us_call_divmod s0 hsp 74 0xe11ff0ef#32 0x1ffe10#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1 141 37 (by decide) (by decide) (by norm_num) (by norm_num)
    ls hlen hok (LimbsAtN.of_getMem (by norm_num) hla fun a _ _ => hm1 a) hu1a0
    (by rw [hr1 .x11 (by decide), hx11_0])
  set ls' := (FracCodec.divModLimbs32 141 ls).1
  have hsp2 := FracCodec.divModLimbs32_spec (D := 141) (by decide) ls
  have hok2 := (FracCodec.divModLimbs32_ok (D := 141) (by decide) (by decide) hok).1
  have hlen2 : ls'.length = 37 := by rw [FracCodec.length_divModLimbs32, hlen]
  have hval2 : FracCodec.ofLimbs ls' = V / (CTRP * SQP * 141 ^ 13) := by
    rw [hsp2.1, hval, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_succ]
  have hrem2 : (FracCodec.divModLimbs32 141 ls).2 = hdig V 12 := by
    rw [hsp2.2, hval, hdig_g0 V (by decide)]
  rw [hrem2] at hu2a0
  -- [75] sb a0, 0(s1) -> hidigA 12
  have hu2x9 : u2.getReg .x9 = hidigA 12 := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hx9_0]; rfl
  have hse75 : u2.getReg .x9 + signExtend12 0#12 = hidigA 12 := by
    rw [hu2x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u3, hs3, hpc3, hm3, hr3⟩ := step_sb codeAt_us 75 0x00a48023#32 (rs1 := .x9) (rs2 := .x10) (off := 0#12) rfl rfl u2 hpc2
    (by rw [hse75]; exact accessValid_of_nat _ 1
          (by rw [hidigA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega)
          (by omega))
  have hfr3 := hfr2.step hsp (c := []) (by decide) (by decide) hr3 (fun a ha => by
    rw [hm3, hse75]
    exact setByte_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [hidigA_toNat (by norm_num)]; omega)
      (by rw [hidigA_toNat (by norm_num)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  -- [76] addi s1, s1, 1
  have hst4 := symRun_reloc usS76 usI76 (CodeAt.sub codeAt_us 76 1 (by decide)) u3 hpc3 trivial
  set v := usS76.res.st.toState u3 (usS76.res.pc.eval u3 + (pcU 76 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9] u3 v := SymState.regsPreserved usP76 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM76 u3 _
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 (0x4900 + 12) := by rw [hr3 .x9 (by simp), hu2x9]; rfl
  have hmem_3 : ∀ wa : Word, (wa.toNat < 0x4900 ∨ 0x49c0 ≤ wa.toNat) → v.getMem wa = u2.getMem wa := fun wa hwa => by
    rw [hm4, hm3, hse75]
    exact getMem_setByte_ne _ _ _ _ (by intro heq; have := congrArg BitVec.toNat heq
                                        rw [alignToDword_toNat, hidigA_toNat (by norm_num)] at this; omega)
  refine ⟨v, Steps.of_eq ((((hs0.trans hst1).trans hs2).trans hs3).trans hst4) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS76.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, usS76.res, RegFile.get, E.eval, BinOp.eval, hu3x9]
       rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
    ⟨ls', hlen2, hok2, LimbsAtN.of_getMem (by norm_num) hla2 (fun a ha1 ha2 => hmem_3 a (Or.inl (by omega))), hval2⟩,
    ?_, ?_, ?_, hfr3.step hsp (c := [.x9]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · intro j hj
    rw [getByte_congr hm4, getByte_congr hm3, hse75]
    by_cases hj12 : j = 12
    · subst hj12; rw [getByte_setByte_eq, hu2a0, trunc8_ofNat_toNat (lt_trans (hdig_lt141 V 12) (by decide))]
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by decide) hj12)]
      unfold MachineState.getByte
      rw [hm2 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)), hm1]
      exact hhd0 j (by omega)
  · intro k hk
    unfold MachineState.getByte
    have hal : (alignToDword (carrySqA k)).toNat = 0x49c0 := by
      rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega
    rw [hmem_3 _ (Or.inr (by omega)), hm2 _ (Or.inr (by omega)), hm1]
    exact hsq0 k hk
  · intro k hk
    rw [hmem_3 _ (Or.inl (by rw [ctrW_toNat hk]; omega)), hm2 _ (Or.inl (by rw [ctrW_toNat hk]; omega)), hm1]
    exact hct0 k hk

/-! ### Phase 4b: staged `67^5` + limb-shrinking (`37 → 31 → 22 → 12`) + final `67` + final zero check -/

/-- Helper: check `LIMBS[lo..lo+cnt-1] == 0` and branch to `us_fail (183)` if nonzero. -/
theorem us_czl_branch (s0 : MachineState) (hsp : SpOK (s0.getReg .x2))
    (idx lo cnt : Nat) (hc1 : 1 ≤ cnt) (hb : lo + cnt ≤ 64)
    (w_jal : BitVec 32) (off_jal : BitVec 21) (hw : usLit[idx + 2]? = some w_jal)
    (hdec : decodeInstruction w_jal = some (.base (.JAL .x1 off_jal)))
    (htgt : pcU (idx + 2) + signExtend21 off_jal = AutoLayout.VR_PC_check_zero_limbs) (hidx : idx + 3 < 186)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u)
    (ls : List Nat) (hlen : ls.length = lo + cnt) (hok : FracCodec.LimbsOK ls) (hla : LimbsAtN u (lo + cnt) ls)
    (hload : ∃ u0, Steps verifyImage u 2 2 u0 ∧ u0.pc = pcU (idx + 2) ∧
      u0.getReg .x10 = BitVec.ofNat 64 lo ∧ u0.getReg .x11 = BitVec.ofNat 64 cnt ∧
      RegsPreserved [.x10, .x11] u u0 ∧ (∀ a, u0.getMem a = u.getMem a) ∧ UsFrame s0 u0)
    (hbne : ∀ u1 : MachineState, u1.pc = pcU (idx + 3) →
      ∃ v, Steps verifyImage u1 1 1 v ∧
        v.pc = (if u1.getReg .x10 = 0#64 then pcU (idx + 4) else pcU 182) ∧
        RegsPreserved [] u1 v ∧ (∀ a, v.getMem a = u1.getMem a)) :
    ∃ v, Steps verifyImage u (5 * cnt + 10) (5 * cnt + 10) v ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11] u v ∧ UsFrame s0 v ∧
      ((v.pc = pcU (idx + 4) ∧ FracCodec.ofLimbs (ls.take lo) = FracCodec.ofLimbs ls) ∨
       (v.pc = pcU 182 ∧ 2 ^ (32 * lo) ≤ FracCodec.ofLimbs ls)) := by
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

/-- Helper: run `a0 = n_chunks; a1 = n_limbs; call unpack_67_5_stage` for base-67 digits `[base..base + 5*nc)`. -/
theorem us_u67_stage (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat)
    (idx nc nl base : Nat)
    (hc1 : 1 ≤ nc) (hc_lt : nc < 2 ^ 32) (hn1 : 1 ≤ nl) (hn : nl ≤ 64)
    (hbase_lo : 13 ≤ base) (hbase_hi : base + 5 * nc ≤ 174)
    (w_jal : BitVec 32) (off_jal : BitVec 21) (hw : usLit[idx + 2]? = some w_jal)
    (hdec : decodeInstruction w_jal = some (.base (.JAL .x1 off_jal)))
    (htgt : pcU (idx + 2) + signExtend21 off_jal = AutoLayout.VR_PC_unpack_67_5_stage) (hidx : idx + 2 < 186)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 (0x4900 + base))
    (ls : List Nat) (hlen : ls.length = nl) (hok : FracCodec.LimbsOK ls) (hla : LimbsAtN u nl ls)
    (hval : FracCodec.ofLimbs ls = V / (CTRP * SQP * 141 ^ 13 * 67 ^ (base - 13)))
    (hhd : HidigAt u V base) (hsq : SqAt u V) (hct : CtrsAt u V 4)
    (hload : ∃ u0, Steps verifyImage u 2 2 u0 ∧ u0.pc = pcU (idx + 2) ∧
      u0.getReg .x10 = BitVec.ofNat 64 nc ∧ u0.getReg .x11 = BitVec.ofNat 64 nl ∧
      RegsPreserved [.x10, .x11] u u0 ∧ (∀ a, u0.getMem a = u.getMem a) ∧ UsFrame s0 u0) :
    ∃ v, Steps verifyImage u (nc * (9 * nl + 46) + 11) (nc * (15 * nl + 76) + 11) v ∧
      v.pc = pcU (idx + 3) ∧
      v.getReg .x9 = BitVec.ofNat 64 (0x4900 + (base + 5 * nc)) ∧
      (∃ ls' : List Nat, ls'.length = nl ∧ FracCodec.LimbsOK ls' ∧ LimbsAtN v nl ls' ∧
        FracCodec.ofLimbs ls' = V / (CTRP * SQP * 141 ^ 13 * 67 ^ (base + 5 * nc - 13))) ∧
      HidigAt v V (base + 5 * nc) ∧ SqAt v V ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  obtain ⟨u0, hs0, hpc0, ha0, ha1, hr0, hm0, hfr0⟩ := hload
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 (0x4900 + base) := (hr0 .x9 (by decide)).trans hx9
  obtain ⟨v, ls', hs1, hpc1, hlen', hok', hval', hla', hv9, hbd, hne, hmem_v, _, hfr1⟩ :=
    us_call_u67 s0 hsp (idx + 2) w_jal off_jal hw hdec htgt (by omega) u0 hpc0 hfr0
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
    unfold MachineState.getByte
    have hal : (alignToDword (carrySqA k)).toNat = 0x49c0 := by
      rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega
    have hsp_lo := hsp.2.1
    rw [hmem_v _ (Or.inr (by omega)) (Or.inl (by omega)), hm0]
    exact hsq k hk
  · intro k hk
    have hct_lt : (ctrW k).toNat < 0x4800 := by rw [ctrW_toNat hk]; omega
    have hsp_lo := hsp.2.1
    rw [hmem_v _ (Or.inl hct_lt) (Or.inl (by omega)), hm0]
    exact hct k hk

/-- Final `1` base-67 digit (`n = 12`, indices `98..102`, `122` steps / `194` cycles). -/
theorem us_sp1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 98)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 (0x4900 + 173))
    (ls : List Nat) (hlen : ls.length = 12) (hok : FracCodec.LimbsOK ls) (hla : LimbsAtN u 12 ls)
    (hval : FracCodec.ofLimbs ls = V / (CTRP * SQP * 141 ^ 13 * 67 ^ 160))
    (hhd : HidigAt u V 173) (hsq : SqAt u V) (hct : CtrsAt u V 4) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 122 194 v ∧ v.pc = pcU 103 ∧
      (∃ ls' : List Nat, ls'.length = 12 ∧ FracCodec.LimbsOK ls' ∧ LimbsAtN v 12 ls' ∧
        FracCodec.ofLimbs ls' = V / smallRadices.prod) ∧
      HidigAt v V 174 ∧ SqAt v V ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS98 usI98 (CodeAt.sub codeAt_us 98 2 (by decide)) u hpc trivial
  set u0 := usS98.res.st.toState u (usS98.res.pc.eval u + (pcU 98 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP98 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM98 u _
  have hu0pc : u0.pc = pcU 100 := by simp only [hu0, SymState.toState_pc, usS98.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 67 := by
    simp only [hu0, SymState.toState_getReg, usS98.res, RegFile.get, E.eval]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 12 := by
    simp only [hu0, SymState.toState_getReg, usS98.res, RegFile.get, E.eval]
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, hu1a0, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 100 0xda9ff0ef#32 0x1ffda8#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 67 12 (by decide) (by decide) (by norm_num) (by norm_num)
    ls hlen hok (LimbsAtN.of_getMem (by norm_num) hla fun a _ _ => hm0 a) hu0a0 hu0a1
  set ls' := (FracCodec.divModLimbs32 67 ls).1
  have hsp1 := FracCodec.divModLimbs32_spec (D := 67) (by decide) ls
  have hok1 := (FracCodec.divModLimbs32_ok (D := 67) (by decide) (by decide) hok).1
  have hlen1 : ls'.length = 12 := by rw [FracCodec.length_divModLimbs32, hlen]
  have hprod_eq : smallRadices.prod = CTRP * SQP * 141 ^ 13 * 67 ^ 161 := by
    rw [smallRadices_prod]; unfold hiProd; rw [if_neg (by omega)]; ring
  have hval1 : FracCodec.ofLimbs ls' = V / smallRadices.prod := by
    rw [hsp1.1, hval, Nat.div_div_eq_div_mul, hprod_eq]; congr 1
  have hrem1 : (FracCodec.divModLimbs32 67 ls).2 = hdig V 173 := by
    rw [hsp1.2, hval, hdig_g1 V (by decide)]
  rw [hrem1] at hu1a0
  have hu1x9 : u1.getReg .x9 = hidigA 173 := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), hx9]; rfl
  have hse101 : u1.getReg .x9 + signExtend12 0#12 = hidigA 173 := by
    rw [hu1x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sb codeAt_us 101 0x00a48023#32 (rs1 := .x9) (rs2 := .x10) (off := 0#12) rfl rfl u1 hpc1
    (by rw [hse101]; exact accessValid_of_nat _ 1
          (by rw [hidigA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega)
          (by omega))
  have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
    rw [hm2, hse101]
    exact setByte_frame _ _ _ (lo := 0x4800) (hi := 0x49d0) (by rw [hidigA_toNat (by norm_num)]; omega)
      (by rw [hidigA_toNat (by norm_num)]; omega) (by norm_num) (by norm_num) a (by
        have := ha (0x4800, 0x49d0) (by simp [usRegions]); simpa using this))
  have hst3 := symRun_reloc usS102 usI102 (CodeAt.sub codeAt_us 102 1 (by decide)) u2 hpc2 trivial
  set v := usS102.res.st.toState u2 (usS102.res.pc.eval u2 + (pcU 102 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x9] u2 v := SymState.regsPreserved usP102 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM102 u2 _
  have hmem_2 : ∀ wa : Word, (wa.toNat < 0x4900 ∨ 0x49c0 ≤ wa.toNat) → v.getMem wa = u1.getMem wa := fun wa hwa => by
    rw [hm3, hm2, hse101]
    exact getMem_setByte_ne _ _ _ _ (by intro heq; have := congrArg BitVec.toNat heq
                                        rw [alignToDword_toNat, hidigA_toNat (by norm_num)] at this; omega)
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst3) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS102.res, E.eval]; decide,
    ⟨ls', hlen1, hok1, LimbsAtN.of_getMem (by norm_num) hla1 (fun a ha1 ha2 => hmem_2 a (Or.inl (by omega))), hval1⟩,
    ?_, ?_, ?_, hfr2.step hsp (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · intro j hj
    rw [getByte_congr hm3, getByte_congr hm2, hse101]
    by_cases hj173 : j = 173
    · subst hj173; rw [getByte_setByte_eq, hu1a0, trunc8_ofNat_toNat (lt_trans (hdig_lt141 V 173) (by decide))]
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by decide) hj173)]
      unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)), hm0]
      exact hhd j (by omega)
  · intro k hk
    unfold MachineState.getByte
    have hal : (alignToDword (carrySqA k)).toNat = 0x49c0 := by
      rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega
    rw [hmem_2 _ (Or.inr (by omega)), hm1 _ (Or.inr (by omega)), hm0]
    exact hsq k hk
  · intro k hk
    rw [hmem_2 _ (Or.inl (by rw [ctrW_toNat hk]; omega)), hm1 _ (Or.inl (by rw [ctrW_toNat hk]; omega)), hm0]
    exact hct k hk

/-- Phase 4b (`pcU 77 → pcU 107` on accept, or `pcU 182` on early/final overflow):
    checks & shrinks `37 → 31 → 22 → 12` across `10+10+12` `67^5` chunks + final `67` + final zero check.
    Exact accept cost: `7,918` steps / `12,994` cycles; every reject path finishes in `≤ 7,918` / `≤ 12,994`. -/
theorem us_p4b (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 77)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 (0x4900 + 13))
    (hls : ∃ ls : List Nat, ls.length = 37 ∧ FracCodec.LimbsOK ls ∧ LimbsAtN u 37 ls ∧
      FracCodec.ofLimbs ls = V / (CTRP * SQP * 141 ^ 13))
    (hhd : HidigAt u V 13) (hsq : SqAt u V) (hct : CtrsAt u V 4) (hfr : UsFrame s0 u) :
    ∃ v k c, Steps verifyImage u k c v ∧ k ≤ 7918 ∧ c ≤ 12994 ∧ UsFrame s0 v ∧
      ((v.pc = pcU 107 ∧ k = 7918 ∧ c = 12994 ∧ V < smallRadices.prod ∧
        HidigAt v V 174 ∧ SqAt v V ∧ CtrsAt v V 4) ∨
       (v.pc = pcU 182 ∧ smallRadices.prod ≤ V)) := by
  obtain ⟨ls0, hlen0, hok0, hla0, hval0⟩ := hls
  have hprod_eq : smallRadices.prod = CTRP * SQP * 141 ^ 13 * 67 ^ 161 := by
    rw [smallRadices_prod]; unfold hiProd; rw [if_neg (by omega)]; ring
  have hdiv_ge : ∀ (d q : Nat), 0 < d → q ≤ V / d → d * q ≤ V := fun d q _ hq =>
    le_trans (Nat.mul_le_mul_left d hq) (Nat.mul_div_le V d)
  -- Check 1: limbs 31..36 (idx 77..80, 40 s/c)
  obtain ⟨u1, hs1, hm1, hr1, hfr1, hres1⟩ := us_czl_branch s0 hsp 77 31 6 (by decide) (by decide)
    0xe45ff0ef#32 0x1ffe44#21 rfl rfl (by decide) (by decide) u hpc hfr ls0 hlen0 hok0 hla0
    (by
      have hst := symRun_reloc usS77 usI77 (CodeAt.sub codeAt_us 77 2 (by decide)) u hpc trivial
      set w := usS77.res.st.toState u (usS77.res.pc.eval u + (pcU 77 - 0x1000#64))
      have hr : RegsPreserved [.x10, .x11] u w := SymState.regsPreserved usP77 u _
      have hm : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil usM77 u _
      exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS77.res, E.eval]; decide,
        by simp only [w, SymState.toState_getReg, usS77.res, RegFile.get, E.eval],
        by simp only [w, SymState.toState_getReg, usS77.res, RegFile.get, E.eval],
        hr, hm, hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
    (by
      intro w hwpc
      have hst := symRun_reloc usS80 usI80 (CodeAt.sub codeAt_us 80 1 (by decide)) w hwpc trivial
      set v := usS80.res.st.toState w (usS80.res.pc.eval w + (pcU 80 - 0x1000#64))
      refine ⟨v, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved usP80 w _, SymState.memEq_of_nil usM80 w _⟩
      simp only [v, SymState.toState_pc, usS80.res, E.eval, CmpOp.eval]
      by_cases hz : w.getReg .x10 = 0#64
      · rw [if_pos hz]; simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      · rw [if_neg hz]; simp only [bne_iff_ne.mpr hz, ↓reduceIte]; decide)
  rcases hres1 with ⟨hpc1, htake1⟩ | ⟨hpc1, hge1⟩
  swap
  · refine ⟨u1, 40, 40, hs1, by decide, by decide, hfr1, Or.inr ⟨hpc1, ?_⟩⟩
    rw [hprod_eq]
    have hq : 67 ^ 161 ≤ V / (CTRP * SQP * 141 ^ 13) := le_trans (le_of_lt shrink_bound_31) (hval0 ▸ hge1)
    exact hdiv_ge _ _ (by have := ctrProd_pos 4; have := sqProd_pos 5; unfold CTRP SQP; positivity) hq
  -- Stage 1: unpack_67_5_stage(10, 31) at idx 81..83 (3261 s / 5421 c)
  obtain ⟨u2, hs2, hpc2, hu2x9, ⟨ls1, hlen1, hok1, hla1, hval1⟩, hhd2, hsq2, hct2, hfr2⟩ :=
    us_u67_stage s0 hsp V 81 10 31 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      0xe61ff0ef#32 0x1ffe60#21 rfl rfl (by decide) (by decide) u1 hpc1 hfr1
      ((hr1 .x9 (by decide)).trans hx9) (ls0.take 31) (by simp [hlen0]) (limbsOK_take hok0 31)
      ((LimbsAtN.of_getMem (by norm_num) hla0 fun a _ _ => hm1 a).take (by decide))
      (by rw [htake1, hval0]; simp)
      (fun j hj => by rw [getByte_congr hm1]; exact hhd j hj)
      (fun j hj => by rw [getByte_congr hm1]; exact hsq j hj)
      (fun j hj => by rw [hm1]; exact hct j hj)
      (by
        have hst := symRun_reloc usS81 usI81 (CodeAt.sub codeAt_us 81 2 (by decide)) u1 hpc1 trivial
        set w := usS81.res.st.toState u1 (usS81.res.pc.eval u1 + (pcU 81 - 0x1000#64))
        have hr : RegsPreserved [.x10, .x11] u1 w := SymState.regsPreserved usP81 u1 _
        have hm : ∀ a, w.getMem a = u1.getMem a := SymState.memEq_of_nil usM81 u1 _
        exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS81.res, E.eval]; decide,
          by simp only [w, SymState.toState_getReg, usS81.res, RegFile.get, E.eval],
          by simp only [w, SymState.toState_getReg, usS81.res, RegFile.get, E.eval],
          hr, hm, hfr1.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
  -- Check 2: limbs 22..30 (idx 84..87, 55 s/c)
  obtain ⟨u3, hs3, hm3, hr3, hfr3, hres3⟩ := us_czl_branch s0 hsp 84 22 9 (by decide) (by decide)
    0xe29ff0ef#32 0x1ffe28#21 rfl rfl (by decide) (by decide) u2 hpc2 hfr2 ls1 hlen1 hok1 hla1
    (by
      have hst := symRun_reloc usS84 usI84 (CodeAt.sub codeAt_us 84 2 (by decide)) u2 hpc2 trivial
      set w := usS84.res.st.toState u2 (usS84.res.pc.eval u2 + (pcU 84 - 0x1000#64))
      have hr : RegsPreserved [.x10, .x11] u2 w := SymState.regsPreserved usP84 u2 _
      have hm : ∀ a, w.getMem a = u2.getMem a := SymState.memEq_of_nil usM84 u2 _
      exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS84.res, E.eval]; decide,
        by simp only [w, SymState.toState_getReg, usS84.res, RegFile.get, E.eval],
        by simp only [w, SymState.toState_getReg, usS84.res, RegFile.get, E.eval],
        hr, hm, hfr2.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
    (by
      intro w hwpc
      have hst := symRun_reloc usS87 usI87 (CodeAt.sub codeAt_us 87 1 (by decide)) w hwpc trivial
      set v := usS87.res.st.toState w (usS87.res.pc.eval w + (pcU 87 - 0x1000#64))
      refine ⟨v, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved usP87 w _, SymState.memEq_of_nil usM87 w _⟩
      simp only [v, SymState.toState_pc, usS87.res, E.eval, CmpOp.eval]
      by_cases hz : w.getReg .x10 = 0#64
      · rw [if_pos hz]; simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      · rw [if_neg hz]; simp only [bne_iff_ne.mpr hz, ↓reduceIte]; decide)
  rcases hres3 with ⟨hpc3, htake3⟩ | ⟨hpc3, hge3⟩
  swap
  · refine ⟨u3, _, _, (hs1.trans hs2).trans hs3, by decide, by decide, hfr3, Or.inr ⟨hpc3, ?_⟩⟩
    rw [hprod_eq, show CTRP * SQP * 141 ^ 13 * 67 ^ 161 = (CTRP * SQP * 141 ^ 13 * 67 ^ 50) * 67 ^ 111 by ring]
    have hq : 67 ^ 111 ≤ V / (CTRP * SQP * 141 ^ 13 * 67 ^ 50) := le_trans (le_of_lt shrink_bound_22) (hval1 ▸ hge3)
    exact hdiv_ge _ _ (by have := ctrProd_pos 4; have := sqProd_pos 5; unfold CTRP SQP; positivity) hq
  -- Stage 2: unpack_67_5_stage(10, 22) at idx 88..90 (2451 s / 4071 c)
  obtain ⟨u4, hs4, hpc4, hu4x9, ⟨ls2, hlen2, hok2, hla2, hval2⟩, hhd4, hsq4, hct4, hfr4⟩ :=
    us_u67_stage s0 hsp V 88 10 22 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      0xe45ff0ef#32 0x1ffe44#21 rfl rfl (by decide) (by decide) u3 hpc3 hfr3
      ((hr3 .x9 (by decide)).trans hu2x9) (ls1.take 22) (by simp [hlen1]) (limbsOK_take hok1 22)
      ((LimbsAtN.of_getMem (by norm_num) hla1 fun a _ _ => hm3 a).take (by decide))
      (by rw [htake3, hval1])
      (fun j hj => by rw [getByte_congr hm3]; exact hhd2 j hj)
      (fun j hj => by rw [getByte_congr hm3]; exact hsq2 j hj)
      (fun j hj => by rw [hm3]; exact hct2 j hj)
      (by
        have hst := symRun_reloc usS88 usI88 (CodeAt.sub codeAt_us 88 2 (by decide)) u3 hpc3 trivial
        set w := usS88.res.st.toState u3 (usS88.res.pc.eval u3 + (pcU 88 - 0x1000#64))
        have hr : RegsPreserved [.x10, .x11] u3 w := SymState.regsPreserved usP88 u3 _
        have hm : ∀ a, w.getMem a = u3.getMem a := SymState.memEq_of_nil usM88 u3 _
        exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS88.res, E.eval]; decide,
          by simp only [w, SymState.toState_getReg, usS88.res, RegFile.get, E.eval],
          by simp only [w, SymState.toState_getReg, usS88.res, RegFile.get, E.eval],
          hr, hm, hfr3.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
  -- Check 3: limbs 12..21 (idx 91..94, 60 s/c)
  obtain ⟨u5, hs5, hm5, hr5, hfr5, hres5⟩ := us_czl_branch s0 hsp 91 12 10 (by decide) (by decide)
    0xe0dff0ef#32 0x1ffe0c#21 rfl rfl (by decide) (by decide) u4 hpc4 hfr4 ls2 hlen2 hok2 hla2
    (by
      have hst := symRun_reloc usS91 usI91 (CodeAt.sub codeAt_us 91 2 (by decide)) u4 hpc4 trivial
      set w := usS91.res.st.toState u4 (usS91.res.pc.eval u4 + (pcU 91 - 0x1000#64))
      have hr : RegsPreserved [.x10, .x11] u4 w := SymState.regsPreserved usP91 u4 _
      have hm : ∀ a, w.getMem a = u4.getMem a := SymState.memEq_of_nil usM91 u4 _
      exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS91.res, E.eval]; decide,
        by simp only [w, SymState.toState_getReg, usS91.res, RegFile.get, E.eval],
        by simp only [w, SymState.toState_getReg, usS91.res, RegFile.get, E.eval],
        hr, hm, hfr4.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
    (by
      intro w hwpc
      have hst := symRun_reloc usS94 usI94 (CodeAt.sub codeAt_us 94 1 (by decide)) w hwpc trivial
      set v := usS94.res.st.toState w (usS94.res.pc.eval w + (pcU 94 - 0x1000#64))
      refine ⟨v, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved usP94 w _, SymState.memEq_of_nil usM94 w _⟩
      simp only [v, SymState.toState_pc, usS94.res, E.eval, CmpOp.eval]
      by_cases hz : w.getReg .x10 = 0#64
      · rw [if_pos hz]; simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      · rw [if_neg hz]; simp only [bne_iff_ne.mpr hz, ↓reduceIte]; decide)
  rcases hres5 with ⟨hpc5, htake5⟩ | ⟨hpc5, hge5⟩
  swap
  · refine ⟨u5, _, _, (((hs1.trans hs2).trans hs3).trans hs4).trans hs5, by decide, by decide, hfr5, Or.inr ⟨hpc5, ?_⟩⟩
    rw [hprod_eq, show CTRP * SQP * 141 ^ 13 * 67 ^ 161 = (CTRP * SQP * 141 ^ 13 * 67 ^ 100) * 67 ^ 61 by ring]
    have hq : 67 ^ 61 ≤ V / (CTRP * SQP * 141 ^ 13 * 67 ^ 100) := le_trans (le_of_lt shrink_bound_12) (hval2 ▸ hge5)
    exact hdiv_ge _ _ (by have := ctrProd_pos 4; have := sqProd_pos 5; unfold CTRP SQP; positivity) hq
  -- Stage 3: unpack_67_5_stage(12, 12) at idx 95..97 (1859 s / 3083 c)
  obtain ⟨u6, hs6, hpc6, hu6x9, ⟨ls3, hlen3, hok3, hla3, hval3⟩, hhd6, hsq6, hct6, hfr6⟩ :=
    us_u67_stage s0 hsp V 95 12 12 113 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      0xe29ff0ef#32 0x1ffe28#21 rfl rfl (by decide) (by decide) u5 hpc5 hfr5
      ((hr5 .x9 (by decide)).trans hu4x9) (ls2.take 12) (by simp [hlen2]) (limbsOK_take hok2 12)
      ((LimbsAtN.of_getMem (by norm_num) hla2 fun a _ _ => hm5 a).take (by decide))
      (by rw [htake5, hval2])
      (fun j hj => by rw [getByte_congr hm5]; exact hhd4 j hj)
      (fun j hj => by rw [getByte_congr hm5]; exact hsq4 j hj)
      (fun j hj => by rw [hm5]; exact hct4 j hj)
      (by
        have hst := symRun_reloc usS95 usI95 (CodeAt.sub codeAt_us 95 2 (by decide)) u5 hpc5 trivial
        set w := usS95.res.st.toState u5 (usS95.res.pc.eval u5 + (pcU 95 - 0x1000#64))
        have hr : RegsPreserved [.x10, .x11] u5 w := SymState.regsPreserved usP95 u5 _
        have hm : ∀ a, w.getMem a = u5.getMem a := SymState.memEq_of_nil usM95 u5 _
        exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS95.res, E.eval]; decide,
          by simp only [w, SymState.toState_getReg, usS95.res, RegFile.get, E.eval],
          by simp only [w, SymState.toState_getReg, usS95.res, RegFile.get, E.eval],
          hr, hm, hfr5.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
  -- Final 1 base-67 digit (idx 98..102, 122 s / 194 c)
  obtain ⟨u7, hs7, hpc7, ⟨ls4, hlen4, hok4, hla4, hval4⟩, hhd7, hsq7, hct7, hfr7⟩ :=
    us_sp1 s0 hsp V u6 hpc6 hu6x9 ls3 hlen3 hok3 hla3 hval3 hhd6 hsq6 hct6 hfr6
  -- Final zero check: limbs 0..11 (idx 103..106, 70 s/c)
  obtain ⟨v, hs8, hm8, _, hfr8, hres8⟩ := us_czl_branch s0 hsp 103 0 12 (by decide) (by decide)
    0xdddff0ef#32 0x1ffddc#21 rfl rfl (by decide) (by decide) u7 hpc7 hfr7 ls4 hlen4 hok4 hla4
    (by
      have hst := symRun_reloc usS103 usI103 (CodeAt.sub codeAt_us 103 2 (by decide)) u7 hpc7 trivial
      set w := usS103.res.st.toState u7 (usS103.res.pc.eval u7 + (pcU 103 - 0x1000#64))
      have hr : RegsPreserved [.x10, .x11] u7 w := SymState.regsPreserved usP103 u7 _
      have hm : ∀ a, w.getMem a = u7.getMem a := SymState.memEq_of_nil usM103 u7 _
      exact ⟨w, Steps.of_eq hst rfl rfl, by simp only [w, SymState.toState_pc, usS103.res, E.eval]; decide,
        by simp only [w, SymState.toState_getReg, usS103.res, RegFile.get, E.eval],
        by simp only [w, SymState.toState_getReg, usS103.res, RegFile.get, E.eval],
        hr, hm, hfr7.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr (fun a _ => hm a)⟩)
    (by
      intro w hwpc
      have hst := symRun_reloc usS106 usI106 (CodeAt.sub codeAt_us 106 1 (by decide)) w hwpc trivial
      set v := usS106.res.st.toState w (usS106.res.pc.eval w + (pcU 106 - 0x1000#64))
      refine ⟨v, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved usP106 w _, SymState.memEq_of_nil usM106 w _⟩
      simp only [v, SymState.toState_pc, usS106.res, E.eval, CmpOp.eval]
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
    exact ⟨v, 7918, 12994, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hfr8, Or.inl ⟨hpc8, rfl, rfl, hlt,
      fun j hj => by rw [getByte_congr hm8]; exact hhd7 j hj,
      fun j hj => by rw [getByte_congr hm8]; exact hsq7 j hj,
      fun j hj => by rw [hm8]; exact hct7 j hj⟩⟩
  · have hge : smallRadices.prod ≤ V := by
      have h1 : 1 ≤ V / smallRadices.prod := by rw [← hval4]; simpa using hge8
      exact le_trans (by omega : smallRadices.prod ≤ smallRadices.prod * 1) (hdiv_ge _ _ hprod_pos h1)
    exact ⟨v, 7918, 12994, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hfr8, Or.inr ⟨hpc8, hge⟩⟩

/-! ### Phase 5: walk the `180` wire nodes (`13,342` steps / cycles) -/

/-- Wire node `i < 180` assembled by `unpack_sig` from `sig` and `V = SMALL`. -/
def wireNode (sig : Bytes S_BYTES) (V i : Nat) : Node :=
  if i < 13 then slotOfParts (sig.extractLsb' (wirePos i) 121) (hdig V i)
  else if i = 13 then (sig.extractLsb' 2736 97).setWidth 129
  else if i < 139 then chainOfParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1))
  else match narrCarryLayer i with
    | some l => ofParts (sig.extractLsb' (wirePos i) (htCarryRawBits l)) (sqdig V l)
    | none => if i = 179 then ofParts (sig.extractLsb' (wirePos i) HMSG_CARRY_RAW_BITS) (sqdig V 4)
              else merkleOfParts (sig.extractLsb' (wirePos i) 121) (hdig V (hcount i))

def WalkInv (s0 : MachineState) (sig : Bytes S_BYTES) (V i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) ∧
  u.getReg .x20 = BitVec.ofNat 64 180 ∧
  HidigAt u V 174 ∧ SqAt u V ∧ CtrsAt u V 4 ∧
  (∀ j < i, NarrAtVer u j (wireNode sig V j)) ∧ UsFrame s0 u

def wchkCost (i : Nat) : Nat :=
  if i = 13 then 2 else if i = 143 then 4 else if i = 152 then 6
  else if i = 161 then 8 else if i = 171 then 10 else 12

def wcost (i : Nat) : Nat :=
  if i = 13 then 53
  else if i = 143 then 63 else if i = 152 then 65 else if i = 161 then 67 else if i = 171 then 69
  else if i = 179 then 70 else 74

private theorem bv_beq_ofNat_eq {i c : Nat} (hi : i < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 i == BitVec.ofNat 64 c) = decide (i = c) := by
  by_cases h : i = c
  · subst h; simp
  · have hne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 c := by
      intro he; apply h; have := congrArg BitVec.toNat he
      rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hc] at this
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]

def walkClobMid : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x21, .x28, .x29]

theorem us_walk_disp (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (i : Nat) (hi : i < 180)
    (u : MachineState) (hpc : u.pc = pcU 116) (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u (wchkCost i) (wchkCost i) v ∧
      v.pc = (if i = 13 then pcU 170
              else if i = 143 then pcU 145 else if i = 152 then pcU 148
              else if i = 161 then pcU 151 else if i = 171 then pcU 154
              else if i = 179 then pcU 157 else pcU 128) ∧
      RegsPreserved [.x5] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS116 usI116 (CodeAt.sub codeAt_us 116 2 (by decide)) u hpc trivial
  set u0 := usS116.res.st.toState u (usS116.res.pc.eval u + (pcU 116 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved usP116 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM116 u _
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := (hr0 .x9 (by decide)).trans h9
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  by_cases h13 : i = 13
  · subst h13
    exact ⟨u0, Steps.of_eq hst0 rfl rfl,
      by simp only [hu0, SymState.toState_pc, usS116.res, E.eval, CmpOp.eval, h9]; decide, hr0, hm0, hfr0⟩
  have hu0pc : u0.pc = pcU 118 := by
    simp only [hu0, SymState.toState_pc, usS116.res, E.eval, CmpOp.eval, h9,
      show (13#64 : Word) = BitVec.ofNat 64 13 from rfl, @bv_beq_ofNat_eq i 13 (by omega) (by norm_num), h13,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst1 := symRun_reloc usS118 usI118 (CodeAt.sub codeAt_us 118 2 (by decide)) u0 hu0pc trivial
  set u1 := usS118.res.st.toState u0 (usS118.res.pc.eval u0 + (pcU 118 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] u u1 := (RegsPreserved.sigCat hr0 (SymState.regsPreserved usP118 u0 _)).mono (by decide)
  have hm1 : ∀ a, u1.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM118 u0 _ a).trans (hm0 a)
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := (hr1 .x9 (by decide)).trans h9
  have hfr1 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  by_cases h143 : i = 143
  · subst h143
    exact ⟨u1, Steps.of_eq (hst0.trans hst1) rfl rfl,
      by simp only [hu1, SymState.toState_pc, usS118.res, E.eval, CmpOp.eval, hu0x9]; decide, hr1, hm1, hfr1⟩
  have hu1pc : u1.pc = pcU 120 := by
    simp only [hu1, SymState.toState_pc, usS118.res, E.eval, CmpOp.eval, hu0x9,
      show (143#64 : Word) = BitVec.ofNat 64 143 from rfl, @bv_beq_ofNat_eq i 143 (by omega) (by norm_num), h143,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst2 := symRun_reloc usS120 usI120 (CodeAt.sub codeAt_us 120 2 (by decide)) u1 hu1pc trivial
  set u2 := usS120.res.st.toState u1 (usS120.res.pc.eval u1 + (pcU 120 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5] u u2 := (RegsPreserved.sigCat hr1 (SymState.regsPreserved usP120 u1 _)).mono (by decide)
  have hm2 : ∀ a, u2.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM120 u1 _ a).trans (hm1 a)
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := (hr2 .x9 (by decide)).trans h9
  have hfr2 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  by_cases h152 : i = 152
  · subst h152
    exact ⟨u2, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl,
      by simp only [hu2, SymState.toState_pc, usS120.res, E.eval, CmpOp.eval, hu1x9]; decide, hr2, hm2, hfr2⟩
  have hu2pc : u2.pc = pcU 122 := by
    simp only [hu2, SymState.toState_pc, usS120.res, E.eval, CmpOp.eval, hu1x9,
      show (152#64 : Word) = BitVec.ofNat 64 152 from rfl, @bv_beq_ofNat_eq i 152 (by omega) (by norm_num), h152,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst3 := symRun_reloc usS122 usI122 (CodeAt.sub codeAt_us 122 2 (by decide)) u2 hu2pc trivial
  set u3 := usS122.res.st.toState u2 (usS122.res.pc.eval u2 + (pcU 122 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x5] u u3 := (RegsPreserved.sigCat hr2 (SymState.regsPreserved usP122 u2 _)).mono (by decide)
  have hm3 : ∀ a, u3.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM122 u2 _ a).trans (hm2 a)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans h9
  have hfr3 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  by_cases h161 : i = 161
  · subst h161
    exact ⟨u3, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl,
      by simp only [hu3, SymState.toState_pc, usS122.res, E.eval, CmpOp.eval, hu2x9]; decide, hr3, hm3, hfr3⟩
  have hu3pc : u3.pc = pcU 124 := by
    simp only [hu3, SymState.toState_pc, usS122.res, E.eval, CmpOp.eval, hu2x9,
      show (161#64 : Word) = BitVec.ofNat 64 161 from rfl, @bv_beq_ofNat_eq i 161 (by omega) (by norm_num), h161,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst4 := symRun_reloc usS124 usI124 (CodeAt.sub codeAt_us 124 2 (by decide)) u3 hu3pc trivial
  set u4 := usS124.res.st.toState u3 (usS124.res.pc.eval u3 + (pcU 124 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x5] u u4 := (RegsPreserved.sigCat hr3 (SymState.regsPreserved usP124 u3 _)).mono (by decide)
  have hm4 : ∀ a, u4.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM124 u3 _ a).trans (hm3 a)
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := (hr4 .x9 (by decide)).trans h9
  have hfr4 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  by_cases h171 : i = 171
  · subst h171
    exact ⟨u4, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) rfl rfl,
      by simp only [hu4, SymState.toState_pc, usS124.res, E.eval, CmpOp.eval, hu3x9]; decide, hr4, hm4, hfr4⟩
  have hu4pc : u4.pc = pcU 126 := by
    simp only [hu4, SymState.toState_pc, usS124.res, E.eval, CmpOp.eval, hu3x9,
      show (171#64 : Word) = BitVec.ofNat 64 171 from rfl, @bv_beq_ofNat_eq i 171 (by omega) (by norm_num), h171,
      decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  have hst5 := symRun_reloc usS126 usI126 (CodeAt.sub codeAt_us 126 2 (by decide)) u4 hu4pc trivial
  set u5 := usS126.res.st.toState u4 (usS126.res.pc.eval u4 + (pcU 126 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x5] u u5 := (RegsPreserved.sigCat hr4 (SymState.regsPreserved usP126 u4 _)).mono (by decide)
  have hm5 : ∀ a, u5.getMem a = u.getMem a := fun a => (SymState.memEq_of_nil usM126 u4 _ a).trans (hm4 a)
  have hfr5 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  have hchk12 : wchkCost i = 12 := by simp [wchkCost, h13, h143, h152, h161, h171]
  by_cases h179 : i = 179
  · subst h179
    exact ⟨u5, Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5) rfl rfl,
      by simp only [hu5, SymState.toState_pc, usS126.res, E.eval, CmpOp.eval, hu4x9]; decide, hr5, hm5, hfr5⟩
  · refine ⟨u5, Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5)
      (by rw [hchk12]; rfl) (by rw [hchk12]; rfl), ?_, hr5, hm5, hfr5⟩
    simp only [h13, h143, h152, h161, h171, h179, ↓reduceIte, hu5, SymState.toState_pc, usS126.res, E.eval, CmpOp.eval,
      hu4x9, show (179#64 : Word) = BitVec.ofNat 64 179 from rfl, @bv_beq_ofNat_eq i 179 (by omega) (by norm_num),
      decide_false, Bool.false_eq_true]; decide

/-- Shared `us_carry` body (`pcU 159 → pcU 176`, `26` steps / cycles) reading `u16` `sq` via `lhu` from `carrySqA k`. -/
theorem us_walk_carry (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i k rb : Nat) (hi : i < 180) (hk : k < 5)
    (hrb_b : 1 ≤ rb ∧ rb ≤ 64) (hpos_ok : wirePos i + 64 + rb ≤ 22984)
    (hpos_eq : wirePos (i + 1) = wirePos i + 64 + rb)
    (u : MachineState) (hpc : u.pc = pcU 159)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 k)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (h21 : u.getReg .x21 = BitVec.ofNat 64 rb)
    (hsq : SqAt u V) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 26 26 v ∧ v.pc = pcU 176 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) rb) ∧
      v.getReg .x16 = BitVec.ofNat 64 (sqdig V k) ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      RegsPreserved walkClobMid u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  -- [160..161] t1 = 0x49c0 + t0
  have hst0 := symRun_reloc usS159 usI159 (CodeAt.sub codeAt_us 159 3 (by decide)) u hpc trivial
  set u0 := usS159.res.st.toState u (usS159.res.pc.eval u + (pcU 159 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP159 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM159 u _
  have hu0pc : u0.pc = pcU 162 := by simp only [hu0, SymState.toState_pc, usS159.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = carrySqA k := by
    simp only [hu0, SymState.toState_getReg, usS159.res, RegFile.get, E.eval, BinOp.eval, h5]
    have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> decide
  -- [162] lbu a6, 0(t1)
  obtain ⟨u1, hs1, hpc1, hx16, hr1, hm1⟩ := step_lbu codeAt_us 162 0x00034803#32 (rd := .x16) (rs := .x6)
    rfl rfl (by decide) u0 hu0pc (by rw [hu0x6]; exact carrySqA_valid (by omega))
  have hu1x16 : u1.getReg .x16 = BitVec.ofNat 64 (sqdig V k) := by
    rw [hx16, hu0x6]
    have hlt8 : sqdig V k < 2 ^ 8 := lt_trans (sqdig_lt V k) (by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide)
    exact zeroExtend64_getByte_eq hlt8 (by rw [getByte_congr hm0]; exact hsq k hk)
  -- [164..165] a0 = s2 + 64; a1 = s5
  have hst2 := symRun_reloc usS163 usI163 (CodeAt.sub codeAt_us 163 2 (by decide)) u1 hpc1 trivial
  set u2 := usS163.res.st.toState u1 (usS163.res.pc.eval u1 + (pcU 163 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved usP163 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM163 u1 _
  have hu2pc : u2.pc = pcU 165 := by simp only [hu2, SymState.toState_pc, usS163.res, E.eval]; decide
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr1 .x18 (by decide)).trans ((hr0 .x18 (by decide)).trans h18)
  have hu1x21 : u1.getReg .x21 = BitVec.ofNat 64 rb := (hr1 .x21 (by decide)).trans ((hr0 .x21 (by decide)).trans h21)
  have hfr2 := ((hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)).step hsp
    (c := [.x16]) (by decide) (by decide) hr1 (fun a _ => hm1 a)).step hsp
    (c := [.x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  -- [166] get_bits(wirePos i + 64, rb)
  obtain ⟨u3, hs3, hpc3, hx12, hr3, hm3, hfr3⟩ := us_call_getbits s0 hsp sig hsig 165 0xc69ff0ef#32 0x1ffc68#21
    rfl rfl (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i + 64) rb hrb_b.1 hrb_b.2 hpos_ok
    (by simp only [hu2, SymState.toState_getReg, usS163.res, RegFile.get, E.eval, BinOp.eval, hu1x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu2, SymState.toState_getReg, usS163.res, RegFile.get, E.eval, hu1x21])
  -- [167..170] a5 = a2; s2 += s5 + 64; j 177
  have hst4 := symRun_reloc usS166 usI166 (CodeAt.sub codeAt_us 166 4 (by decide)) u3 hpc3 trivial
  set v := usS166.res.st.toState u3 (usS166.res.pc.eval u3 + (pcU 166 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x15, .x18] u3 v := SymState.regsPreserved usP166 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM166 u3 _
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS166.res, E.eval]; decide,
    by simp only [hv, SymState.toState_getReg, usS166.res, RegFile.get, E.eval, hx12],
    (hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans hu1x16)),
    by simp only [hv, SymState.toState_getReg, usS166.res, RegFile.get, E.eval, BinOp.eval]
       rw [hr3 .x18 (by decide), hr2 .x18 (by decide), hu1x18, hr3 .x21 (by decide), hr2 .x21 (by decide), hu1x21,
           bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add,
           show wirePos i + rb + 64 = wirePos (i + 1) by omega],
    ((((RegsPreserved.sigCat hr0 hr1).sigCat hr2).sigCat hr3).sigCat hr4).mono (by decide),
    fun a => (hm4 a).trans ((hm3 a).trans ((hm2 a).trans ((hm1 a).trans (hm0 a)))),
    hfr3.step hsp (c := [.x15, .x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩

theorem us_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 180) (u : MachineState) (hpc : u.pc = pcU 112)
    (hinv : WalkInv s0 sig V i u) :
    ∃ v, Steps verifyImage u (wcost i) (wcost i) v ∧ v.pc = (if i + 1 < 180 then pcU 112 else pcU 180) ∧
      WalkInv s0 sig V (i + 1) v := by
  obtain ⟨h9, h18, h19, h20, hhd, hsq, hct, hn, hfr⟩ := hinv
  have hp1 := wirePos_succ hi
  have hp2 := wirePos_le (i := i + 1) (by omega)
  -- [113..114] a0 = s2; a1 = 64
  have hst0 := symRun_reloc usS112 usI112 (CodeAt.sub codeAt_us 112 2 (by decide)) u hpc trivial
  set u0 := usS112.res.st.toState u (usS112.res.pc.eval u + (pcU 112 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP112 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM112 u _
  have hu0pc : u0.pc = pcU 114 := by simp only [hu0, SymState.toState_pc, usS112.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- [115] get_bits(wirePos i, 64)
  obtain ⟨u1, hs1, hpc1, hx12_1, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 114 0xd35ff0ef#32 0x1ffd34#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i) 64 (by norm_num) (by norm_num)
    (by unfold wireW at hp1; omega)
    (by simp only [hu0, SymState.toState_getReg, usS112.res, RegFile.get, E.eval, h18])
    (by simp only [hu0, SymState.toState_getReg, usS112.res, RegFile.get, E.eval])
  -- [116] a4 = a2
  have hst2 := symRun_reloc usS115 usI115 (CodeAt.sub codeAt_us 115 1 (by decide)) u1 hpc1 trivial
  set u2 := usS115.res.st.toState u1 (usS115.res.pc.eval u1 + (pcU 115 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x14] u1 u2 := SymState.regsPreserved usP115 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM115 u1 _
  have hu2pc : u2.pc = pcU 116 := by simp only [hu2, SymState.toState_pc, usS115.res, E.eval]; decide
  have hu2x14 : u2.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) := by
    simp only [hu2, SymState.toState_getReg, usS115.res, RegFile.get, E.eval, hx12_1]
  have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := (hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9))
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans ((hr0 .x18 (by decide)).trans h18))
  have hu2x19 : u2.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) := (hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans ((hr0 .x19 (by decide)).trans h19))
  have hu2x20 : u2.getReg .x20 = BitVec.ofNat 64 180 := (hr2 .x20 (by decide)).trans ((hr1 .x20 (by decide)).trans ((hr0 .x20 (by decide)).trans h20))
  have hfr2 := hfr1.step hsp (c := [.x14]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  -- [117..128] dispatch
  obtain ⟨u3, hs3, hpc3, hr3, hm3, hfr3⟩ := us_walk_disp s0 hsp i hi u2 hu2pc hu2x9 hfr2
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := (hr3 .x9 (by decide)).trans hu2x9
  have hu3x14 : u3.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) := (hr3 .x14 (by decide)).trans hu2x14
  have hu3x18 : u3.getReg .x18 = BitVec.ofNat 64 (wirePos i) := (hr3 .x18 (by decide)).trans hu2x18
  have hu3x19 : u3.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) := (hr3 .x19 (by decide)).trans hu2x19
  have hu3x20 : u3.getReg .x20 = BitVec.ofNat 64 180 := (hr3 .x20 (by decide)).trans hu2x20
  have hm03 : ∀ a, u3.getMem a = u.getMem a := fun a => (hm3 a).trans ((hm2 a).trans ((hm1 a).trans (hm0 a)))
  -- Helper tail: [177..179] write_sig_node + loop increment (11 steps/cycles)
  have htail : ∀ (m : MachineState) (v14 v15 v16 : Word),
      m.pc = pcU 176 →
      m.getReg .x9 = BitVec.ofNat 64 i →
      m.getReg .x14 = v14 → m.getReg .x15 = v15 → m.getReg .x16 = v16 →
      m.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) →
      m.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) →
      m.getReg .x20 = BitVec.ofNat 64 180 →
      (∀ a, m.getMem a = u.getMem a) → UsFrame s0 m →
      (∀ w : MachineState, w.getMem (narrW i 0) = v14 → w.getMem (narrW i 8) = v15 →
        w.getMem (narrW i 16) = v16 → NarrAtVer w i (wireNode sig V i)) →
      ∃ v, Steps verifyImage m 11 11 v ∧ v.pc = (if i + 1 < 180 then pcU 112 else pcU 180) ∧
        WalkInv s0 sig V (i + 1) v := by
    intro m v14 v15 v16 hmpc hm9 hm14 hm15 hm16 hm18 hm19 hm20 hmm hmfr hnav_i
    have hstA := symRun_reloc usS176 usI176 (CodeAt.sub codeAt_us 176 1 (by decide)) m hmpc trivial
    set m1 := usS176.res.st.toState m (usS176.res.pc.eval m + (pcU 176 - 0x1000#64)) with hm1_d
    have hrA : RegsPreserved [.x10] m m1 := SymState.regsPreserved usP176 m _
    have hmA : ∀ a, m1.getMem a = m.getMem a := SymState.memEq_of_nil usM176 m _
    have hm1pc : m1.pc = pcU 177 := by simp only [hm1_d, SymState.toState_pc, usS176.res, E.eval]; decide
    have hmfr1 := hmfr.step hsp (c := [.x10]) (by decide) (by decide) hrA (fun a _ => hmA a)
    obtain ⟨m2, hsB, hm2pc, hw0, hw8, hw16, hrB, hmB, hmfr2⟩ :=
      us_call_wsn_raw s0 hsp 177 0x9b1ff0ef#32 0x1ff9b0#21 rfl rfl (by decide) (by norm_num) m1 hm1pc hmfr1
        i (by unfold N_NARR; omega)
        (by simp only [hm1_d, SymState.toState_getReg, usS176.res, RegFile.get, E.eval, hm9])
        v14 v15 v16 ((hrA .x14 (by decide)).trans hm14) ((hrA .x15 (by decide)).trans hm15) ((hrA .x16 (by decide)).trans hm16)
    have hstC := symRun_reloc usS178 usI178 (CodeAt.sub codeAt_us 178 2 (by decide)) m2 hm2pc trivial
    set v := usS178.res.st.toState m2 (usS178.res.pc.eval m2 + (pcU 178 - 0x1000#64)) with hv_d
    have hrC : RegsPreserved [.x9] m2 v := SymState.regsPreserved usP178 m2 _
    have hmC : ∀ a, v.getMem a = m2.getMem a := SymState.memEq_of_nil usM178 m2 _
    have hm2x9 : m2.getReg .x9 = BitVec.ofNat 64 i := (hrB .x9 (by decide)).trans ((hrA .x9 (by decide)).trans hm9)
    have hm2x20 : m2.getReg .x20 = BitVec.ofNat 64 180 := (hrB .x20 (by decide)).trans ((hrA .x20 (by decide)).trans hm20)
    have hi1bv : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hmem_out : ∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a :=
      fun a ha => (hmC a).trans ((hmB a ha).trans ((hmA a).trans (hmm a)))
    refine ⟨v, Steps.of_eq ((hstA.trans hsB).trans hstC) rfl rfl, ?_,
      by simp only [hv_d, SymState.toState_getReg, usS178.res, RegFile.get, E.eval, BinOp.eval, hm2x9, hi1bv],
      (hrC .x18 (by decide)).trans ((hrB .x18 (by decide)).trans ((hrA .x18 (by decide)).trans hm18)),
      (hrC .x19 (by decide)).trans ((hrB .x19 (by decide)).trans ((hrA .x19 (by decide)).trans hm19)),
      (hrC .x20 (by decide)).trans hm2x20,
      fun j hj => by unfold MachineState.getByte; rw [hmem_out _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]; exact hhd j hj,
      fun j hj => by unfold MachineState.getByte; rw [hmem_out _ (Or.inr (by rw [alignToDword_toNat, carrySqA_toNat (by omega)]; omega))]; exact hsq j hj,
      fun j hj => by rw [hmem_out _ (Or.inl (by rw [ctrW_toNat hj]; omega))]; exact hct j hj,
      ?_, hmfr2.step hsp (c := [.x9]) (by decide) (by decide) hrC (fun a _ => hmC a)⟩
    · simp only [hv_d, SymState.toState_pc, usS178.res, E.eval, CmpOp.eval, BinOp.eval, hm2x9, hm2x20, hi1bv,
        bv_ofNat_slt (show i + 1 < 2 ^ 63 by omega) (show 180 < 2 ^ 63 by norm_num)]
      by_cases hlt : i + 1 < 180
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
          by_cases h179j : j = 179
          · rw [if_pos h179j] at hprev ⊢
            exact ⟨by rw [hnw 0 (by simp), hprev.1], by rw [hnw 8 (by simp), hprev.2.1], by rw [hnw 16 (by simp), hprev.2.2]⟩
          · rw [if_neg h179j] at hprev ⊢
            exact ⟨by rw [hnw 0 (by simp), hprev.1], by rw [hnw 8 (by simp), hprev.2.1], by rw [hnw 16 (by simp), hprev.2.2]⟩
  -- Case split on i: R (12), 5 carried slots (143, 152, 161, 171, 179), or normal non-carried
  by_cases h13 : i = 13
  · subst h13
    rw [if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS170 usI170 (CodeAt.sub codeAt_us 170 2 (by decide)) u3 hpc3 trivial
    set u4 := usS170.res.st.toState u3 (usS170.res.pc.eval u3 + (pcU 170 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x10, .x11] u3 u4 := SymState.regsPreserved usP170 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM170 u3 _
    have hu4pc : u4.pc = pcU 172 := by simp only [hu4, SymState.toState_pc, usS170.res, E.eval]; decide
    have hfr4 := hfr3.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx12_5, hr5, hm5, hfr5⟩ := us_call_getbits s0 hsp sig hsig 172 0xc4dff0ef#32 0x1ffc4c#21
      rfl rfl (by decide) (by norm_num) u4 hu4pc hfr4 (wirePos 13 + 64) 33 (by norm_num) (by norm_num)
      (by decide)
      (by simp only [hu4, SymState.toState_getReg, usS170.res, RegFile.get, E.eval, BinOp.eval, hu3x18]
          rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
      (by simp only [hu4, SymState.toState_getReg, usS170.res, RegFile.get, E.eval])
    have hst6 := symRun_reloc usS173 usI173 (CodeAt.sub codeAt_us 173 3 (by decide)) u5 hpc5 trivial
    set u6 := usS173.res.st.toState u5 (usS173.res.pc.eval u5 + (pcU 173 - 0x1000#64)) with hu6
    have hr6 : RegsPreserved [.x15, .x16, .x18] u5 u6 := SymState.regsPreserved usP173 u5 _
    have hm6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil usM173 u5 _
    have hu6pc : u6.pc = pcU 176 := by simp only [hu6, SymState.toState_pc, usS173.res, E.eval]; decide
    have hfr6 := hfr5.step hsp (c := [.x15, .x16, .x18]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
    have hrR := rNode_regs sig 2736
    obtain ⟨v, hs7, hpc7, hinv'⟩ := htail u6
      (BitVec.ofNat 64 (sigWin sig (wirePos 13) 64))
      (BitVec.ofNat 64 (sigWin sig (wirePos 13 + 64) 33)) 0#64 hu6pc
      ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9)))
      ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)))
      (by simp only [hu6, SymState.toState_getReg, usS173.res, RegFile.get, E.eval, hx12_5])
      (by simp only [hu6, SymState.toState_getReg, usS173.res, RegFile.get, E.eval])
      (by simp only [hu6, SymState.toState_getReg, usS173.res, RegFile.get, E.eval, BinOp.eval]
          rw [hr5 .x18 (by decide), hr4 .x18 (by decide), hu3x18]; decide)
      ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19)))
      ((hr6 .x20 (by decide)).trans ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20)))
      (fun a => (hm6 a).trans ((hm5 a).trans ((hm4 a).trans (hm03 a)))) hfr6
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer; rw [show narrCarryLayer 13 = none by decide, if_neg (by decide)]
        unfold NarrAt wireNode; rw [if_neg (by decide), if_pos rfl]
        exact ⟨hw0.trans hrR.1.symm, hw8.trans hrR.2.1.symm, hw16.trans hrR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq (((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hst6).trans hs7) rfl rfl,
      hpc7, hinv'⟩
  -- Carried slot helper for 143 (k=0, rb=37), 152 (k=1, rb=37), 161 (k=2, rb=43), 171 (k=3, rb=43), 179 (k=4, rb=42)
  by_cases h143 : i = 143
  · subst h143
    rw [if_neg (by decide), if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS145 usI145 (CodeAt.sub codeAt_us 145 3 (by decide)) u3 hpc3 trivial
    set u4 := usS145.res.st.toState u3 (usS145.res.pc.eval u3 + (pcU 145 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x5, .x21] u3 u4 := SymState.regsPreserved usP145 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM145 u3 _
    have hfr4 := hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx15, hx16, hx18, hr5, hm5, hfr5⟩ := us_walk_carry s0 hsp sig hsig V 143 0 45 (by decide) (by decide)
      (by decide) (by decide) (by decide) u4 (by simp only [hu4, SymState.toState_pc, usS145.res, E.eval]; decide)
      (by simp only [hu4, SymState.toState_getReg, usS145.res, RegFile.get, E.eval])
      ((hr4 .x18 (by decide)).trans hu3x18)
      (by simp only [hu4, SymState.toState_getReg, usS145.res, RegFile.get, E.eval])
      (fun k hk => by rw [getByte_congr hm4, getByte_congr hm03]; exact hsq k hk) hfr4
    have hcR := carriedNode_regs sig 0 (wirePos 143) (sqdig V 0) (sqdig_lt_ht V (by decide))
    obtain ⟨v, hs6, hpc6, hinv'⟩ := htail u5 _ _ _ hpc5
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)) hx15 hx16 hx18
      ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
      ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))
      (fun a => (hm5 a).trans ((hm4 a).trans (hm03 a))) hfr5
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer wireNode; rw [show narrCarryLayer 143 = some 0 by decide]
        exact ⟨hw0.trans hcR.1.symm, hw8.trans hcR.2.1.symm, hw16.trans hcR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6) rfl rfl, hpc6, hinv'⟩
  by_cases h152 : i = 152
  · subst h152
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS148 usI148 (CodeAt.sub codeAt_us 148 3 (by decide)) u3 hpc3 trivial
    set u4 := usS148.res.st.toState u3 (usS148.res.pc.eval u3 + (pcU 148 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x5, .x21] u3 u4 := SymState.regsPreserved usP148 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM148 u3 _
    have hfr4 := hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx15, hx16, hx18, hr5, hm5, hfr5⟩ := us_walk_carry s0 hsp sig hsig V 152 1 45 (by decide) (by decide)
      (by decide) (by decide) (by decide) u4 (by simp only [hu4, SymState.toState_pc, usS148.res, E.eval]; decide)
      (by simp only [hu4, SymState.toState_getReg, usS148.res, RegFile.get, E.eval])
      ((hr4 .x18 (by decide)).trans hu3x18)
      (by simp only [hu4, SymState.toState_getReg, usS148.res, RegFile.get, E.eval])
      (fun k hk => by rw [getByte_congr hm4, getByte_congr hm03]; exact hsq k hk) hfr4
    have hcR := carriedNode_regs sig 1 (wirePos 152) (sqdig V 1) (sqdig_lt_ht V (by decide))
    obtain ⟨v, hs6, hpc6, hinv'⟩ := htail u5 _ _ _ hpc5
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)) hx15 hx16 hx18
      ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
      ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))
      (fun a => (hm5 a).trans ((hm4 a).trans (hm03 a))) hfr5
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer wireNode; rw [show narrCarryLayer 152 = some 1 by decide]
        exact ⟨hw0.trans hcR.1.symm, hw8.trans hcR.2.1.symm, hw16.trans hcR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6) rfl rfl, hpc6, hinv'⟩
  by_cases h161 : i = 161
  · subst h161
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS151 usI151 (CodeAt.sub codeAt_us 151 3 (by decide)) u3 hpc3 trivial
    set u4 := usS151.res.st.toState u3 (usS151.res.pc.eval u3 + (pcU 151 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x5, .x21] u3 u4 := SymState.regsPreserved usP151 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM151 u3 _
    have hfr4 := hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx15, hx16, hx18, hr5, hm5, hfr5⟩ := us_walk_carry s0 hsp sig hsig V 161 2 45 (by decide) (by decide)
      (by decide) (by decide) (by decide) u4 (by simp only [hu4, SymState.toState_pc, usS151.res, E.eval]; decide)
      (by simp only [hu4, SymState.toState_getReg, usS151.res, RegFile.get, E.eval])
      ((hr4 .x18 (by decide)).trans hu3x18)
      (by simp only [hu4, SymState.toState_getReg, usS151.res, RegFile.get, E.eval])
      (fun k hk => by rw [getByte_congr hm4, getByte_congr hm03]; exact hsq k hk) hfr4
    have hcR := carriedNode_regs sig 2 (wirePos 161) (sqdig V 2) (sqdig_lt_ht V (by decide))
    obtain ⟨v, hs6, hpc6, hinv'⟩ := htail u5 _ _ _ hpc5
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)) hx15 hx16 hx18
      ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
      ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))
      (fun a => (hm5 a).trans ((hm4 a).trans (hm03 a))) hfr5
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer wireNode; rw [show narrCarryLayer 161 = some 2 by decide]
        exact ⟨hw0.trans hcR.1.symm, hw8.trans hcR.2.1.symm, hw16.trans hcR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6) rfl rfl, hpc6, hinv'⟩
  by_cases h171 : i = 171
  · subst h171
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS154 usI154 (CodeAt.sub codeAt_us 154 3 (by decide)) u3 hpc3 trivial
    set u4 := usS154.res.st.toState u3 (usS154.res.pc.eval u3 + (pcU 154 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x5, .x21] u3 u4 := SymState.regsPreserved usP154 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM154 u3 _
    have hfr4 := hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx15, hx16, hx18, hr5, hm5, hfr5⟩ := us_walk_carry s0 hsp sig hsig V 171 3 45 (by decide) (by decide)
      (by decide) (by decide) (by decide) u4 (by simp only [hu4, SymState.toState_pc, usS154.res, E.eval]; decide)
      (by simp only [hu4, SymState.toState_getReg, usS154.res, RegFile.get, E.eval])
      ((hr4 .x18 (by decide)).trans hu3x18)
      (by simp only [hu4, SymState.toState_getReg, usS154.res, RegFile.get, E.eval])
      (fun k hk => by rw [getByte_congr hm4, getByte_congr hm03]; exact hsq k hk) hfr4
    have hcR := carriedNode_regs sig 3 (wirePos 171) (sqdig V 3) (sqdig_lt_ht V (by decide))
    obtain ⟨v, hs6, hpc6, hinv'⟩ := htail u5 _ _ _ hpc5
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)) hx15 hx16 hx18
      ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
      ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))
      (fun a => (hm5 a).trans ((hm4 a).trans (hm03 a))) hfr5
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer wireNode; rw [show narrCarryLayer 171 = some 3 by decide]
        exact ⟨hw0.trans hcR.1.symm, hw8.trans hcR.2.1.symm, hw16.trans hcR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6) rfl rfl, hpc6, hinv'⟩
  by_cases h179 : i = 179
  · subst h179
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl] at hpc3
    have hst4 := symRun_reloc usS157 usI157 (CodeAt.sub codeAt_us 157 2 (by decide)) u3 hpc3 trivial
    set u4 := usS157.res.st.toState u3 (usS157.res.pc.eval u3 + (pcU 157 - 0x1000#64)) with hu4
    have hr4 : RegsPreserved [.x5, .x21] u3 u4 := SymState.regsPreserved usP157 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM157 u3 _
    have hfr4 := hfr3.step hsp (c := [.x5, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    obtain ⟨u5, hs5, hpc5, hx15, hx16, hx18, hr5, hm5, hfr5⟩ := us_walk_carry s0 hsp sig hsig V 179 4 44 (by decide) (by decide)
      (by decide) (by decide) (by decide) u4 (by simp only [hu4, SymState.toState_pc, usS157.res, E.eval]; decide)
      (by simp only [hu4, SymState.toState_getReg, usS157.res, RegFile.get, E.eval])
      ((hr4 .x18 (by decide)).trans hu3x18)
      (by simp only [hu4, SymState.toState_getReg, usS157.res, RegFile.get, E.eval])
      (fun k hk => by rw [getByte_congr hm4, getByte_congr hm03]; exact hsq k hk) hfr4
    have hcR := hmsgCarriedNode_regs sig (wirePos 179) (sqdig V 4) (sqdig_lt_38 V)
    obtain ⟨v, hs6, hpc6, hinv'⟩ := htail u5 _ _ _ hpc5
      ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14)) hx15 hx16 hx18
      ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans hu3x19))
      ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))
      (fun a => (hm5 a).trans ((hm4 a).trans (hm03 a))) hfr5
      (fun w hw0 hw8 hw16 => by
        unfold NarrAtVer wireNode; rw [show narrCarryLayer 179 = none by decide]
        simp only [show ¬ (179 < 12) by decide, show ¬ (179 = 12) by decide, show ¬ (179 < 139) by decide, ↓reduceIte]
        exact ⟨hw0.trans hcR.1.symm, hw8.trans hcR.2.1.symm, hw16.trans hcR.2.2.symm⟩)
    exact ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6) rfl rfl, hpc6, hinv'⟩
  -- Normal non-carried node (indices 129..145)
  simp only [h13, h143, h152, h161, h171, h179, ↓reduceIte] at hpc3
  have hnc : narrCarryLayer i = none := by
    unfold narrCarryLayer
    by_cases h139 : i < 139
    · rw [if_pos h139]
    · rw [if_neg h139]; unfold merkleCarryLayer; split <;> first | omega | rfl
  have hnb5758 : wireNb i = 57 ∨ wireNb i = 58 := by
    by_cases hlt12 : i < 13
    · left; unfold wireNb; rw [if_pos hlt12]
    · by_cases hlt139 : i < 139
      · right; unfold wireNb; rw [if_neg hlt12, if_neg h13, if_pos hlt139]
      · left; unfold wireNb; rw [if_neg hlt12, if_neg h13, if_neg hlt139]
        have hmc : merkleCarryLayer (i - 139) = none := by unfold narrCarryLayer at hnc; rwa [if_neg hlt139] at hnc
        unfold merkleRawBits; rw [if_neg (by unfold HMSG_CARRY_SLOT; omega), hmc]; rfl
  have hhc_lt : hcount i < 174 := by
    unfold hcount; rw [if_neg (by omega : ¬ (179 < i))]; split_ifs <;> omega
  -- [129..134] kind_nb -> s5, a0 = s2+64, a1 = s5
  have hst4 := symRun_reloc usS128 usI128 (CodeAt.sub codeAt_us 128 6 (by decide)) u3 hpc3 trivial
  set u4 := usS128.res.st.toState u3 (usS128.res.pc.eval u3 + (pcU 128 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x5, .x6, .x10, .x11, .x21] u3 u4 := SymState.regsPreserved usP128 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM128 u3 _
  have hu4pc : u4.pc = pcU 134 := by simp only [hu4, SymState.toState_pc, usS128.res, E.eval]; decide
  have hu4x21 : u4.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu4, SymState.toState_getReg, usS128.res, RegFile.get, E.eval, hu3x9]
    exact kindNb_eval i (by omega) h13 hnc h179
  have hu4x11 : u4.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu4, SymState.toState_getReg, usS128.res, RegFile.get, E.eval, hu3x9]
    exact kindNb_eval i (by omega) h13 hnc h179
  have hfr4 := hfr3.step hsp (c := [.x5, .x6, .x10, .x11, .x21]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  -- [135] get_bits(wirePos i + 64, wireNb i)
  obtain ⟨u5, hs5, hpc5, hx12_5, hr5, hm5, hfr5⟩ := us_call_getbits s0 hsp sig hsig 134 0xce5ff0ef#32 0x1ffce4#21
    rfl rfl (by decide) (by norm_num) u4 hu4pc hfr4 (wirePos i + 64) (wireNb i) (by omega) (by omega)
    (by unfold wireW at hp1; omega)
    (by simp only [hu4, SymState.toState_getReg, usS128.res, RegFile.get, E.eval, BinOp.eval, hu3x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    hu4x11
  have hu5x19 : u5.getReg .x19 = hidigA (hcount i) := by
    rw [hr5 .x19 (by decide), hr4 .x19 (by decide), hu3x19]; rfl
  -- [136] lbu x5, 0(x19)
  obtain ⟨u6, hs6, hpc6, hx5_6, hr6, hm6⟩ := step_lbu codeAt_us 135 0x0009c283#32 (rd := .x5) (rs := .x19) rfl rfl
    (by decide) u5 hpc5 (by rw [hu5x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hfr6 := hfr5.step hsp (c := [.x5]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  have hu6x5 : u6.getReg .x5 = BitVec.ofNat 64 (hdig V (hcount i)) := by
    rw [hx5_6, hu5x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
        bv_ofNat_toNat_of_lt (lt_trans (hdig_lt141 V _) (by norm_num)),
        getByte_congr hm5, getByte_congr hm4, getByte_congr hm03]
    exact hhd (hcount i) hhc_lt
  -- [137..145] assemble a5, a6, advance s3, s2, j 177
  have hst7 := symRun_reloc usS136 usI136 (CodeAt.sub codeAt_us 136 9 (by decide)) u6 hpc6 trivial
  set u7 := usS136.res.st.toState u6 (usS136.res.pc.eval u6 + (pcU 136 - 0x1000#64)) with hu7
  have hr7 : RegsPreserved [.x6, .x7, .x15, .x16, .x18, .x19] u6 u7 := SymState.regsPreserved usP136 u6 _
  have hm7 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil usM136 u6 _
  have hu7pc : u7.pc = pcU 176 := by simp only [hu7, SymState.toState_pc, usS136.res, E.eval]; decide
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
    by_cases hlt12 : i < 13
    · have hc : hcount i = i := by
        unfold hcount; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]; omega
      have hnb : wireNb i = 57 := by unfold wireNb; rw [if_pos hlt12]
      rw [if_pos hlt12, hc, hnb]
      have hnr := node121_regs sig (wirePos i) (hdig V i) (lt_trans (hdig_lt141 V i) (by norm_num))
      exact ⟨hnr.1.symm, hnr.2.1.symm, hnr.2.2.symm⟩
    · by_cases hlt139 : i < 139
      · have hc : hcount i = i - 1 := by
          unfold hcount; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]; omega
        have hnb : wireNb i = 58 := by unfold wireNb; rw [if_neg hlt12, if_neg h13, if_pos hlt139]
        rw [if_neg hlt12, if_neg h13, if_pos hlt139, hc, hnb]
        have hlt67 : hdig V (i - 1) < 67 := by
          have := hdig_lt V (i - 1); unfold hiRad at this; rwa [if_neg (by omega)] at this
        have hnr := node122_regs sig (wirePos i) (hdig V (i - 1)) (lt_trans hlt67 (by norm_num))
        exact ⟨hnr.1.symm, hnr.2.1.symm, hnr.2.2.symm⟩
      · have hnb : wireNb i = 57 := by
          unfold wireNb; rw [if_neg hlt12, if_neg h13, if_neg hlt139]
          have hmc : merkleCarryLayer (i - 139) = none := by unfold narrCarryLayer at hnc; rwa [if_neg hlt139] at hnc
          unfold merkleRawBits; rw [if_neg (by unfold HMSG_CARRY_SLOT; omega), hmc]; rfl
        rw [if_neg hlt12, if_neg h13, if_neg hlt139, hnc, if_neg h179, hnb]
        have hnr := node121_regs sig (wirePos i) (hdig V (hcount i)) (lt_trans (hdig_lt141 V _) (by norm_num))
        exact ⟨hnr.1.symm, hnr.2.1.symm, hnr.2.2.symm⟩
  obtain ⟨v, hs8, hpc8, hinv'⟩ := htail u7
    (BitVec.ofNat 64 (sigWin sig (wirePos i) 64))
    (BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) ||| BitVec.ofNat 64 (hdig V (hcount i)) <<< wireNb i)
    (BitVec.ofNat 64 (hdig V (hcount i)) >>> (64 - wireNb i)) hu7pc
    ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hu3x9))))
    ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans hu3x14))))
    (by simp only [hu7, SymState.toState_getReg, usS136.res, RegFile.get, E.eval, BinOp.eval, hu6x12, hu6x5, hu6x21, hsh1])
    (by simp only [hu7, SymState.toState_getReg, usS136.res, RegFile.get, E.eval, BinOp.eval, hu6x5, hu6x21, hsub, hsh2])
    (by simp only [hu7, SymState.toState_getReg, usS136.res, RegFile.get, E.eval, BinOp.eval, hu6x18, hu6x21]
        rw [bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hp1]; unfold wireW; congr 1; omega)
    (by simp only [hu7, SymState.toState_getReg, usS136.res, RegFile.get, E.eval, BinOp.eval, hu6x19]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hcount_succ_nonCarried h13 hnc h179]; congr 1)
    ((hr7 .x20 (by decide)).trans ((hr6 .x20 (by decide)).trans ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans hu3x20))))
    (fun a => (hm7 a).trans ((hm6 a).trans ((hm5 a).trans ((hm4 a).trans (hm03 a))))) hfr7
    (fun w hw0 hw8 hw16 => by
      unfold NarrAtVer; rw [hnc, if_neg h179]
      exact ⟨hw0.trans hnode_regs.1, hw8.trans hnode_regs.2.1, hw16.trans hnode_regs.2.2⟩)
  have hchk12 : wchkCost i = 12 := by simp [wchkCost, h13, h143, h152, h161, h171]
  have hwc74 : wcost i = 74 := by simp [wcost, h13, h143, h152, h161, h171, h179]
  exact ⟨v, Steps.of_eq ((((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hs6).trans hst7).trans hs8)
    (by simp only [usS112.res, usS115.res, usS128.res, usS136.res, hchk12, hwc74])
    (by simp only [usS112.res, usS115.res, usS128.res, usS136.res, hchk12, hwc74]), hpc8, hinv'⟩

def wsum : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => wcost i + wsum (i + 1) n

theorem us_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) :
    ∀ n i, i + n = 180 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 112 → WalkInv s0 sig V i u →
      ∃ v, Steps verifyImage u (wsum i n) (wsum i n) v ∧ v.pc = pcU 180 ∧ WalkInv s0 sig V 180 v := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro i hin _ u hpc hinv
    obtain ⟨w, hs1, hpc1, hinv1⟩ := us_walk_iter s0 hsp sig hsig V i (by omega) u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hi1 : i + 1 = 180 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hi1] at hinv1
      exact ⟨w, Steps.of_eq hs1 (by simp [wsum]) (by simp [wsum]), hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨v, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w hpc1 hinv1
      exact ⟨v, Steps.of_eq (hs1.trans hs2) (by simp [wsum]) (by simp [wsum]), hpc2, hinv2⟩

theorem wsum_walk : wsum 0 180 = 13263 := by decide +kernel

theorem us_walk (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (V : Nat) (u : MachineState) (hpc : u.pc = pcU 107) (hhd : HidigAt u V 174) (hsq : SqAt u V)
    (hct : CtrsAt u V 4) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 13268 13268 v ∧ v.pc = pcU 180 ∧
      (∀ i < 180, NarrAtVer v i (wireNode sig V i)) ∧ CtrsAt v V 4 ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS107 usI107 (CodeAt.sub codeAt_us 107 5 (by decide)) u hpc trivial
  set u0 := usS107.res.st.toState u (usS107.res.pc.eval u + (pcU 107 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18, .x19, .x20] u u0 := SymState.regsPreserved usP107 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM107 u _
  have hu0pc : u0.pc = pcU 112 := by simp only [hu0, SymState.toState_pc, usS107.res, E.eval]; decide
  have hinv0 : WalkInv s0 sig V 0 u0 := ⟨
    by simp only [hu0, SymState.toState_getReg, usS107.res, RegFile.get, E.eval],
    by simp only [hu0, SymState.toState_getReg, usS107.res, RegFile.get, E.eval]; decide,
    by simp only [hu0, SymState.toState_getReg, usS107.res, RegFile.get, E.eval, BinOp.eval]; decide,
    by simp only [hu0, SymState.toState_getReg, usS107.res, RegFile.get, E.eval],
    fun j hj => by rw [getByte_congr hm0]; exact hhd j hj,
    fun j hj => by rw [getByte_congr hm0]; exact hsq j hj,
    fun j hj => by rw [hm0]; exact hct j hj,
    fun j hj => by omega,
    hfr.step hsp (c := [.x9, .x18, .x19, .x20]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
  obtain ⟨v, hs1, hpc1, ⟨_, _, _, _, _, _, hct1, hn1, hfr1⟩⟩ :=
    us_walk_loop s0 hsp sig hsig V 180 0 rfl (by norm_num) u0 hu0pc hinv0
  rw [wsum_walk] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hn1, hct1, hfr1⟩

/-! ### Phase 6: return epilogue (`us_ret_ok`: `5` steps, `us_ret_fail`: `4` steps) -/

theorem spU_add16 (s0 : MachineState) : spU s0 + 16#64 = s0.getReg .x2 := by
  unfold spU; rw [BitVec.add_assoc]; simp

/-- Registers clobbered by `unpack_sig` (visible to caller; `ra`, `sp`, `s6..s11` preserved). -/
def unpackSigClob : List Reg :=
  [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

theorem us_epi (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hfr : UsFrame s0 u)
    (hpc : u.pc = pcU 183) (a0v : Word) (ha0 : u.getReg .x10 = a0v) :
    ∃ t, Steps verifyImage u 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = a0v ∧ t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧
      RegsPreserved usClob s0 t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have h16 := spU_toNat hsp
  have hobl : usS183.res.obligs u := by
    simp only [Result.obligs, usS183.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; have := hsp.2.2; unfold MEMORY_BYTES at this ⊢; omega)
      (by rw [h16]; have := hsp.1; omega)
  have hst0 := symRun_reloc usS183 usI183 (CodeAt.sub codeAt_us 183 2 (by decide)) u hpc hobl
  set w := usS183.res.st.toState u (usS183.res.pc.eval u + (pcU 183 - 0x1000#64)) with hw
  have hwpc : w.pc = pcU 185 := by simp only [hw, SymState.toState_pc, usS183.res, E.eval]; decide
  have hr0 : RegsPreserved [.x1, .x2] u w := SymState.regsPreserved usP183 u _
  have hm0 : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil usM183 u _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, usS183.res, RegFile.get, E.eval]; rw [hfr.sp, hfr.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by
    simp only [hw, SymState.toState_getReg, usS183.res, RegFile.get, E.eval, BinOp.eval]; rw [hfr.sp, spU_add16]
  have hret := Steps.of_ret codeAt_us 185 rfl w hwpc
  refine ⟨_, Steps.of_eq (hst0.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]
  · rw [MachineState.getReg_setPC, hr0 .x10 (by decide), ha0]
  · rw [MachineState.getReg_setPC, hw1]
  · rw [MachineState.getReg_setPC, hw2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact (hr0 r (by
      intro hmem; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> decide)).trans (hfr.regs r hr)
  · intro a; rw [MachineState.getMem_setPC, hm0]

theorem us_ret_ok (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 180)
    (hfr : UsFrame s0 u) :
    ∃ t, Steps verifyImage u 5 5 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧ t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧
      RegsPreserved usClob s0 t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst0 := symRun_reloc usS180 usI180 (CodeAt.sub codeAt_us 180 2 (by decide)) u hpc trivial
  set u0 := usS180.res.st.toState u (usS180.res.pc.eval u + (pcU 180 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP180 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM180 u _
  have hu0pc : u0.pc = pcU 183 := by simp only [hu0, SymState.toState_pc, usS180.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = 0#64 := by simp only [hu0, SymState.toState_getReg, usS180.res, RegFile.get, E.eval]
  obtain ⟨t, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u0
    (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) hu0pc 0#64 hu0a0
  exact ⟨t, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hx10, hx1, hx2, hr1, fun a => (hm1 a).trans (hm0 a)⟩

theorem us_ret_fail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 182)
    (hfr : UsFrame s0 u) :
    ∃ t, Steps verifyImage u 4 4 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 1#64 ∧ t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧
      RegsPreserved usClob s0 t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst0 := symRun_reloc usS182 usI182 (CodeAt.sub codeAt_us 182 1 (by decide)) u hpc trivial
  set u0 := usS182.res.st.toState u (usS182.res.pc.eval u + (pcU 182 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP182 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM182 u _
  have hu0pc : u0.pc = pcU 183 := by simp only [hu0, SymState.toState_pc, usS182.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = 1#64 := by simp only [hu0, SymState.toState_getReg, usS182.res, RegFile.get, E.eval]
  obtain ⟨t, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u0
    (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) hu0pc 1#64 hu0a0
  exact ⟨t, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hx10, hx1, hx2, hr1, fun a => (hm1 a).trans (hm0 a)⟩

/-! ### Bridge to `Scheme.decodeSig` -/

theorem extract0_toNat (sig : Bytes S_BYTES) : (sig.extractLsb' 0 1163).toNat = sig.toNat % 2 ^ 1163 := by
  rw [extractLsb'_toNat_sigWin]; simp [sigWin]

theorem decodeSig_pad {sig : Bytes S_BYTES} (h : sig.getLsbD 22983 = true) : decodeSig sig = none := by
  unfold decodeSig BIT_PAD; rw [h]; rfl

theorem decodeSig_big {sig : Bytes S_BYTES} (h : smallRadices.prod ≤ sig.toNat % 2 ^ 1163) : decodeSig sig = none := by
  unfold decodeSig
  by_cases hp : sig.getLsbD BIT_PAD = true
  · rw [hp]; rfl
  · rw [if_neg hp, extract0_toNat, FracCodec.decodeChecked_eq_none.mpr h]

theorem merkleSmallIdx_eq {i : Nat} (hi1 : 139 ≤ i) (hi2 : i < 180) :
    merkleSmallIdx (i - 139) =
      match narrCarryLayer i with
      | some l => 4 + l
      | none => if i = 179 then 8 else 9 + hcount i := by
  have hall : (List.range 41).all (fun k =>
      decide (merkleSmallIdx k =
        match narrCarryLayer (139 + k) with
        | some l => 4 + l
        | none => if 139 + k = 179 then 8 else 9 + hcount (139 + k))) = true := by
    decide +kernel
  have hk := of_decide_eq_true (List.all_eq_true.mp hall (i - 139) (List.mem_range.mpr (by omega)))
  simpa [show 139 + (i - 139) = i by omega] using hk

/-- A successful decode is exactly what `unpack_sig` computes: pad bit `22983 = false`, `SMALL` canonical,
    `NARR` holds `wireNode` in verify's `NarrSigAtVer` layout, and the counters are the low `SMALL` digits. -/
theorem decodeSig_wire {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.getLsbD 22983 = false ∧
    sig.toNat % 2 ^ 1163 < smallRadices.prod ∧
    (∀ i < 180, narrNodeOf p i = wireNode sig (sig.toNat % 2 ^ 1163) i) ∧
    (∀ l : Fin D_LAYERS, p.ctrsHt l = ((sig.toNat % 2 ^ 1163) / ctrProd l.val) % htMaxCtr l.val) := by
  unfold decodeSig at h
  cases hpad : sig.getLsbD BIT_PAD with
  | true => rw [hpad] at h; simp at h
  | false =>
    simp only [hpad, Bool.false_eq_true, ↓reduceIte] at h
    cases hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1163).toNat with
    | none => rw [hds] at h; cases h
    | some ds =>
      rw [hds] at h; injection h with hp; subst hp
      rw [extract0_toNat] at hds
      set V := sig.toNat % 2 ^ 1163 with hV
      have hlt : V < smallRadices.prod := by
        by_contra hge
        rw [FracCodec.decodeChecked_eq_none.mpr (by omega)] at hds; cases hds
      have hdsE : ds = FracCodec.decode smallRadices V := by
        unfold FracCodec.decodeChecked at hds; rw [if_pos hlt] at hds; exact (Option.some.inj hds).symm
      subst hdsE
      refine ⟨by simpa [BIT_PAD] using hpad, hlt, ?_, ?_⟩
      · intro i hi
        unfold wireNode
        by_cases h13 : i < 13
        · rw [if_pos h13]
          unfold narrNodeOf; rw [dif_pos h13]
          show slotOfParts (sig.extractLsb' (1163 + 121 * i) 121) ((FracCodec.decode smallRadices V).getD (9 + i) 0) = _
          rw [decode_small_hi V (by omega)]
          unfold wirePos; rw [if_pos (by omega)]
        · by_cases hR : i = 13
          · subst hR
            rw [if_neg h13, if_pos rfl, show narrNodeOf _ 13 = (sig.extractLsb' 2736 97).setWidth 129 from narrNodeOf_R _]
          · rw [if_neg h13, if_neg hR]
            by_cases h139 : i < 139
            · rw [if_pos h139]
              have hw : wirePos i = 2833 + 122 * (i - 14) := by unfold wirePos; rw [if_neg (by omega), if_pos h139]
              unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_pos h139]
              show chainOfParts (sig.extractLsb' (2833 + 122 * (i - 14)) 122)
                ((FracCodec.decode smallRadices V).getD (22 + (i - 14)) 0) = _
              rw [show 22 + (i - 14) = 9 + (i - 1) by omega, decode_small_hi V (by omega), hw]
            · rw [if_neg h139]
              have hw : wirePos i = merkleBitOff (i - 139) := by unfold wirePos; rw [if_neg (by omega), if_neg h139]
              unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_neg h139, dif_pos hi]
              have hidx := merkleSmallIdx_eq (by omega) hi
              dsimp only; rw [hidx]
              cases hcL : narrCarryLayer i with
              | some l =>
                have hl : l < 4 := by
                  unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL
                  unfold merkleCarryLayer at hcL; split at hcL <;> (try cases hcL) <;> omega
                have hmc : merkleCarryLayer (i - 139) = some l := by
                  unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL; exact hcL
                have h179 : i - 139 ≠ HMSG_CARRY_SLOT := by
                  intro heq; rw [heq] at hmc; simp [HMSG_CARRY_SLOT, merkleCarryLayer] at hmc
                have hrb : merkleRawBits (i - 139) = htCarryRawBits l := by unfold merkleRawBits; rw [if_neg h179, hmc]
                dsimp only; rw [decode_small_sq V (by omega), hw, hrb]
              | none =>
                have hmc : merkleCarryLayer (i - 139) = none := by
                  unfold narrCarryLayer at hcL; rw [if_neg (by omega)] at hcL; exact hcL
                by_cases h179 : i = 179
                · subst h179
                  have hrb : merkleRawBits (179 - 139) = HMSG_CARRY_RAW_BITS := by decide
                  have hsq8 : (FracCodec.decode smallRadices V).getD 8 0 = sqdig V 4 := decode_small_sq V (k := 4) (by decide)
                  dsimp only; rw [if_pos rfl, if_pos rfl, hsq8, hw, hrb]
                · have hrb : merkleRawBits (i - 139) = 121 := by
                    unfold merkleRawBits; rw [if_neg (by unfold HMSG_CARRY_SLOT; omega), hmc]; rfl
                  have hhc : hcount i < 174 := by
                    have h143 : i ≠ 143 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
                    have h152 : i ≠ 152 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
                    have h161 : i ≠ 161 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
                    have h171 : i ≠ 171 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hcL
                    unfold hcount; rw [if_neg (by omega : ¬ (179 < i))]; split_ifs <;> omega
                  dsimp only; rw [if_neg h179, if_neg h179, decode_small_hi V hhc, hw, hrb]
      · intro l
        exact decode_small_lo V (by have := l.isLt; unfold D_LAYERS at this; omega)

/-! ### `unpack_sig` ↔ `decodeSig` -/

/-- Exact steps / cycles of `unpack_sig` on the accept path (`31,953 ≤ 34,000` cycles!). -/
def US_STEPS : Nat := 24678
def US_CYCLES : Nat := 31848

/-- **`unpack_sig` spec** (verify image, called with `ra` and an `SpOK` stack): with `sig` in `SIG = 80` and
    `HT_PARAMS` initialised, `unpack_sig` returns to `ra` in `≤ 24,771` steps / `≤ 31,953` cycles with `a0 = 1`
    when `decodeSig sig = none` (pad bit `22983 ≠ 0`, nonzero dropped limbs, or `SMALL ≥ ∏ radices`) and `a0 = 0`,
    `NarrSigAtVer t p`, `CTRS[1..4] = p.ctrsHt` when `decodeSig sig = some p`. -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧ NarrSigAtVer t p ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) := by
  set V := sig.toNat % 2 ^ 1163 with hV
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
  -- Phase 0: pad bit 22983 check
  obtain ⟨t0, hs0, hpc0, hfr0⟩ := us_p0 s (by rw [hpc]; decide) sig hsig hsp
  by_cases hpad : sig.getLsbD 22983 = false
  swap
  · rw [if_neg hpad] at hpc0
    obtain ⟨t, hsF, hpcF, hx10, hx1, hx2, hrF, hmF⟩ := us_ret_fail s hsp t0 hpc0 hfr0
    have hpadT : sig.getLsbD 22983 = true := by cases h : sig.getLsbD 22983 <;> simp_all
    have hnone : decodeSig sig = none := decodeSig_pad hpadT
    refine ⟨t, 11, 11, Steps.of_eq (hs0.trans hsF) rfl rfl, by unfold US_STEPS; decide, by unfold US_CYCLES; decide,
      hpcF, hregs t hx1 hx2 hrF, hmemF t0 t hfr0 hmF, fun _ => hx10, fun p hp => by rw [hnone] at hp; cases hp⟩
  rw [if_pos hpad] at hpc0
  -- Phase 1: copy 37 limbs
  obtain ⟨t1, hs1, hpc1, h11_1, h9_1, hl1, hfr1⟩ := us_p1 s hsp sig hsig t0 hpc0 hfr0
  have hV1163 : V < 2 ^ 1163 := Nat.mod_lt _ (by positivity)
  have hinv2 : CtrInv s V 0 t1 := by
    refine ⟨h9_1, h11_1, ⟨limbsOfNat 37 V, limbsOfNat_length 37 V, limbsOfNat_ok 37 V, hl1, ?_⟩,
      fun k hk => by omega, hfr1⟩
    rw [limbsOfNat_ofLimbs, Nat.mod_eq_of_lt (lt_trans hV1163 (Nat.pow_lt_pow_right (by decide) (by decide)))]; simp [ctrProd]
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
          by_cases h179 : i = 179
          · rw [if_pos h179] at hnv ⊢; exact ⟨by rw [hm6, hnv.1], by rw [hm6, hnv.2.1], by rw [hm6, hnv.2.2]⟩
          · rw [if_neg h179] at hnv ⊢; exact ⟨by rw [hm6, hnv.1], by rw [hm6, hnv.2.1], by rw [hm6, hnv.2.2]⟩
      · rw [hm6, hct5 l.val (by have := l.isLt; unfold D_LAYERS at this; omega), hctrs l]
  · -- Reject path (dropped limbs or final quotient nonzero => V ≥ smallRadices.prod)!
    obtain ⟨t, hsF, hpcF, hx10, hx1, hx2, hrF, hmF⟩ := us_ret_fail s hsp t4b hpc4b hfr4b
    have hnone : decodeSig sig = none := decodeSig_big hge
    refine ⟨t, 7 + 226 + 356 * 4 + 362 + 1468 + k4b + 4, 7 + 226 + 578 * 4 + 608 + 2428 + c4b + 4,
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
