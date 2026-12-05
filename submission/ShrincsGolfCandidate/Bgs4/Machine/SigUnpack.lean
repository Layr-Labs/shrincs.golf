import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,889 B` `unpack_sig` ↔ `Scheme.decodeSig` (`SigUnpack.lean`)

`unpackSig_spec`: verify's `unpack_sig` (`164` insns at `VR_PC_unpack_sig`) copies `SMALL` into the `38` limbs
(`37` `SIG` words, limb `37` = `get_bits(1184, 3)`), peels the `4` counters (`divmod_limbs` by `htMaxCtr l`, stored
at `CTRS[1 + l]`), `3` chunks of `141⁴`, `40` chunks of `67⁴`, one of `67³` and the `5` carried radices
(`82, 82, 83, 83, 62`; `180` hi digits into `HIDIG`), rejects a nonzero final quotient, walks the `181` wire nodes
into `NARR` (`get_bits` from bit `1187`: `12 × 121 | R 97 | 128 × 122 | 35 × 121 | 5 × 105`, + `write_sig_node`) and
restores the canonical `NARR` order with `swap_carried_narr`. It returns `a0 = 1` iff `decodeSig sig = none`;
otherwise `a0 = 0`, `NarrSigAt t p` and the counters of `p`.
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
open ShrincsGolfCandidate.Bgs4.Machine.CarryVerify
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 10000

/-! ### Code slices and symbolic blocks -/

def usLit : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x05000293#32, 0x00005337#32, 0x80030313#32, 0x02500393#32, 0x0002ee03#32, 0x01c32023#32,
  0x00428293#32, 0x00430313#32, 0xfff38393#32, 0xfe0396e3#32, 0x4a000513#32, 0x00300593#32, 0xf51ff0ef#32, 0x00005337#32,
  0x89430313#32, 0x00c32023#32, 0x00000493#32, 0x00749293#32, 0x00003337#32, 0xc0030313#32, 0x006282b3#32, 0x0402b503#32,
  0xf65ff0ef#32, 0x00349293#32, 0x00001337#32, 0x35830313#32, 0x006282b3#32, 0x00a2b023#32, 0x00148493#32, 0x00400293#32,
  0xfc54c6e3#32, 0x000054b7#32, 0x90048493#32, 0x00300913#32, 0x178f2537#32, 0x99150513#32, 0xf2dff0ef#32, 0x08d00293#32,
  0x00400393#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32,
  0xfc0918e3#32, 0x02800913#32, 0x01338537#32, 0xb5150513#32, 0xef5ff0ef#32, 0x04300293#32, 0x00400393#32, 0x02557333#32,
  0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32, 0xfc0918e3#32, 0x00049537#32,
  0x6db50513#32, 0xec1ff0ef#32, 0x04300293#32, 0x00300393#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32,
  0xfff38393#32, 0xfe0396e3#32, 0x2ac00513#32, 0x00b51513#32, 0x5cb50513#32, 0x00b51513#32, 0x13850513#32, 0xe89ff0ef#32,
  0x05200293#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32, 0x05200293#32, 0x02557333#32, 0x00648023#32,
  0x02555533#32, 0x00148493#32, 0x05300293#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32, 0x05300293#32,
  0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32, 0x03e00293#32, 0x02557333#32, 0x00648023#32, 0x02555533#32,
  0x00148493#32, 0x000052b7#32, 0x80028293#32, 0x02600313#32, 0x00000393#32, 0x0002ee03#32, 0x01c3e3b3#32, 0x00428293#32,
  0xfff30313#32, 0xfe0318e3#32, 0x0a039c63#32, 0x00000493#32, 0x4a300913#32, 0x000059b7#32, 0x90098993#32, 0x0b500a13#32,
  0x00090513#32, 0x04000593#32, 0xda1ff0ef#32, 0x00060713#32, 0x00c00293#32, 0x04548c63#32, 0x08d4b293#32, 0x00d4b313#32,
  0x03928a93#32, 0x406a8ab3#32, 0x0b04b393#32, 0x0013c393#32, 0x00439393#32, 0x407a8ab3#32, 0x04090513#32, 0x000a8593#32,
  0xd69ff0ef#32, 0x0009c283#32, 0x00198993#32, 0x01529333#32, 0x006667b3#32, 0x04000393#32, 0x415383b3#32, 0x0072d833#32,
  0x01590933#32, 0x04090913#32, 0x01c0006f#32, 0x04090513#32, 0x02100593#32, 0xd35ff0ef#32, 0x00060793#32, 0x00000813#32,
  0x06190913#32, 0x00048513#32, 0xa99ff0ef#32, 0x00148493#32, 0xf744c8e3#32, 0x01c000ef#32, 0x00000513#32, 0x0080006f#32,
  0x00100513#32, 0x00013083#32, 0x01010113#32, 0x00008067#32]

def usB0 : List (BitVec 32) := (usLit.drop 0).take 2
shrincs_block usS0 := symRun {} usB0 0x1000#64 6
theorem usI0 : allPcIndep usB0 = true := rfl
theorem usP0 : regFilePreserved [.x2] usS0.res.st.regs = true := rfl
def usB2 : List (BitVec 32) := (usLit.drop 2).take 4
shrincs_block usS2 := symRun {} usB2 0x1000#64 8
theorem usI2 : allPcIndep usB2 = true := rfl
theorem usP2 : regFilePreserved [.x5, .x6, .x7] usS2.res.st.regs = true := rfl
theorem usM2 : usS2.res.st.mem = [] := rfl
def usB8 : List (BitVec 32) := (usLit.drop 8).take 4
shrincs_block usS8 := symRun {} usB8 0x1000#64 8
theorem usI8 : allPcIndep usB8 = true := rfl
theorem usP8 : regFilePreserved [.x5, .x6, .x7] usS8.res.st.regs = true := rfl
theorem usM8 : usS8.res.st.mem = [] := rfl
def usB12 : List (BitVec 32) := (usLit.drop 12).take 2
shrincs_block usS12 := symRun {} usB12 0x1000#64 6
theorem usI12 : allPcIndep usB12 = true := rfl
theorem usP12 : regFilePreserved [.x10, .x11] usS12.res.st.regs = true := rfl
theorem usM12 : usS12.res.st.mem = [] := rfl
def usB15 : List (BitVec 32) := (usLit.drop 15).take 2
shrincs_block usS15 := symRun {} usB15 0x1000#64 6
theorem usI15 : allPcIndep usB15 = true := rfl
theorem usP15 : regFilePreserved [.x6] usS15.res.st.regs = true := rfl
theorem usM15 : usS15.res.st.mem = [] := rfl
def usB18 : List (BitVec 32) := (usLit.drop 18).take 1
shrincs_block usS18 := symRun {} usB18 0x1000#64 5
theorem usI18 : allPcIndep usB18 = true := rfl
theorem usP18 : regFilePreserved [.x9] usS18.res.st.regs = true := rfl
theorem usM18 : usS18.res.st.mem = [] := rfl
def usB19 : List (BitVec 32) := (usLit.drop 19).take 5
shrincs_block usS19 := symRun {} usB19 0x1000#64 9
theorem usI19 : allPcIndep usB19 = true := rfl
theorem usP19 : regFilePreserved [.x5, .x6, .x10] usS19.res.st.regs = true := rfl
theorem usM19 : usS19.res.st.mem = [] := rfl
def usB25 : List (BitVec 32) := (usLit.drop 25).take 8
shrincs_block usS25 := symRun {} usB25 0x1000#64 12
theorem usI25 : allPcIndep usB25 = true := rfl
theorem usP25 : regFilePreserved [.x5, .x6, .x9] usS25.res.st.regs = true := rfl
def usB33 : List (BitVec 32) := (usLit.drop 33).take 3
shrincs_block usS33 := symRun {} usB33 0x1000#64 7
theorem usI33 : allPcIndep usB33 = true := rfl
theorem usP33 : regFilePreserved [.x9, .x18] usS33.res.st.regs = true := rfl
theorem usM33 : usS33.res.st.mem = [] := rfl
def usB36 : List (BitVec 32) := (usLit.drop 36).take 2
shrincs_block usS36 := symRun {} usB36 0x1000#64 6
theorem usI36 : allPcIndep usB36 = true := rfl
theorem usP36 : regFilePreserved [.x10] usS36.res.st.regs = true := rfl
theorem usM36 : usS36.res.st.mem = [] := rfl
def usB39 : List (BitVec 32) := (usLit.drop 39).take 2
shrincs_block usS39 := symRun {} usB39 0x1000#64 6
theorem usI39 : allPcIndep usB39 = true := rfl
theorem usP39 : regFilePreserved [.x5, .x7] usS39.res.st.regs = true := rfl
theorem usM39 : usS39.res.st.mem = [] := rfl
def usB41 : List (BitVec 32) := (usLit.drop 41).take 1
shrincs_block usS41 := symRun {} usB41 0x1000#64 5
theorem usI41 : allPcIndep usB41 = true := rfl
theorem usP41 : regFilePreserved [.x6] usS41.res.st.regs = true := rfl
theorem usM41 : usS41.res.st.mem = [] := rfl
def usB43 : List (BitVec 32) := (usLit.drop 43).take 4
shrincs_block usS43 := symRun {} usB43 0x1000#64 8
theorem usI43 : allPcIndep usB43 = true := rfl
theorem usP43 : regFilePreserved [.x7, .x9, .x10] usS43.res.st.regs = true := rfl
theorem usM43 : usS43.res.st.mem = [] := rfl
def usB47 : List (BitVec 32) := (usLit.drop 47).take 2
shrincs_block usS47 := symRun {} usB47 0x1000#64 6
theorem usI47 : allPcIndep usB47 = true := rfl
theorem usP47 : regFilePreserved [.x18] usS47.res.st.regs = true := rfl
theorem usM47 : usS47.res.st.mem = [] := rfl
def usB49 : List (BitVec 32) := (usLit.drop 49).take 1
shrincs_block usS49 := symRun {} usB49 0x1000#64 5
theorem usI49 : allPcIndep usB49 = true := rfl
theorem usP49 : regFilePreserved [.x18] usS49.res.st.regs = true := rfl
theorem usM49 : usS49.res.st.mem = [] := rfl
def usB50 : List (BitVec 32) := (usLit.drop 50).take 2
shrincs_block usS50 := symRun {} usB50 0x1000#64 6
theorem usI50 : allPcIndep usB50 = true := rfl
theorem usP50 : regFilePreserved [.x10] usS50.res.st.regs = true := rfl
theorem usM50 : usS50.res.st.mem = [] := rfl
def usB53 : List (BitVec 32) := (usLit.drop 53).take 2
shrincs_block usS53 := symRun {} usB53 0x1000#64 6
theorem usI53 : allPcIndep usB53 = true := rfl
theorem usP53 : regFilePreserved [.x5, .x7] usS53.res.st.regs = true := rfl
theorem usM53 : usS53.res.st.mem = [] := rfl
def usB55 : List (BitVec 32) := (usLit.drop 55).take 1
shrincs_block usS55 := symRun {} usB55 0x1000#64 5
theorem usI55 : allPcIndep usB55 = true := rfl
theorem usP55 : regFilePreserved [.x6] usS55.res.st.regs = true := rfl
theorem usM55 : usS55.res.st.mem = [] := rfl
def usB57 : List (BitVec 32) := (usLit.drop 57).take 4
shrincs_block usS57 := symRun {} usB57 0x1000#64 8
theorem usI57 : allPcIndep usB57 = true := rfl
theorem usP57 : regFilePreserved [.x7, .x9, .x10] usS57.res.st.regs = true := rfl
theorem usM57 : usS57.res.st.mem = [] := rfl
def usB61 : List (BitVec 32) := (usLit.drop 61).take 2
shrincs_block usS61 := symRun {} usB61 0x1000#64 6
theorem usI61 : allPcIndep usB61 = true := rfl
theorem usP61 : regFilePreserved [.x18] usS61.res.st.regs = true := rfl
theorem usM61 : usS61.res.st.mem = [] := rfl
def usB63 : List (BitVec 32) := (usLit.drop 63).take 2
shrincs_block usS63 := symRun {} usB63 0x1000#64 6
theorem usI63 : allPcIndep usB63 = true := rfl
theorem usP63 : regFilePreserved [.x10] usS63.res.st.regs = true := rfl
theorem usM63 : usS63.res.st.mem = [] := rfl
def usB66 : List (BitVec 32) := (usLit.drop 66).take 2
shrincs_block usS66 := symRun {} usB66 0x1000#64 6
theorem usI66 : allPcIndep usB66 = true := rfl
theorem usP66 : regFilePreserved [.x5, .x7] usS66.res.st.regs = true := rfl
theorem usM66 : usS66.res.st.mem = [] := rfl
def usB68 : List (BitVec 32) := (usLit.drop 68).take 1
shrincs_block usS68 := symRun {} usB68 0x1000#64 5
theorem usI68 : allPcIndep usB68 = true := rfl
theorem usP68 : regFilePreserved [.x6] usS68.res.st.regs = true := rfl
theorem usM68 : usS68.res.st.mem = [] := rfl
def usB70 : List (BitVec 32) := (usLit.drop 70).take 4
shrincs_block usS70 := symRun {} usB70 0x1000#64 8
theorem usI70 : allPcIndep usB70 = true := rfl
theorem usP70 : regFilePreserved [.x7, .x9, .x10] usS70.res.st.regs = true := rfl
theorem usM70 : usS70.res.st.mem = [] := rfl
def usB74 : List (BitVec 32) := (usLit.drop 74).take 5
shrincs_block usS74 := symRun {} usB74 0x1000#64 9
theorem usI74 : allPcIndep usB74 = true := rfl
theorem usP74 : regFilePreserved [.x10] usS74.res.st.regs = true := rfl
theorem usM74 : usS74.res.st.mem = [] := rfl
def usB80 : List (BitVec 32) := (usLit.drop 80).take 2
shrincs_block usS80 := symRun {} usB80 0x1000#64 6
theorem usI80 : allPcIndep usB80 = true := rfl
theorem usP80 : regFilePreserved [.x5, .x6] usS80.res.st.regs = true := rfl
theorem usM80 : usS80.res.st.mem = [] := rfl
def usB83 : List (BitVec 32) := (usLit.drop 83).take 2
shrincs_block usS83 := symRun {} usB83 0x1000#64 6
theorem usI83 : allPcIndep usB83 = true := rfl
theorem usP83 : regFilePreserved [.x9, .x10] usS83.res.st.regs = true := rfl
theorem usM83 : usS83.res.st.mem = [] := rfl
def usB85 : List (BitVec 32) := (usLit.drop 85).take 2
shrincs_block usS85 := symRun {} usB85 0x1000#64 6
theorem usI85 : allPcIndep usB85 = true := rfl
theorem usP85 : regFilePreserved [.x5, .x6] usS85.res.st.regs = true := rfl
theorem usM85 : usS85.res.st.mem = [] := rfl
def usB88 : List (BitVec 32) := (usLit.drop 88).take 2
shrincs_block usS88 := symRun {} usB88 0x1000#64 6
theorem usI88 : allPcIndep usB88 = true := rfl
theorem usP88 : regFilePreserved [.x9, .x10] usS88.res.st.regs = true := rfl
theorem usM88 : usS88.res.st.mem = [] := rfl
def usB90 : List (BitVec 32) := (usLit.drop 90).take 2
shrincs_block usS90 := symRun {} usB90 0x1000#64 6
theorem usI90 : allPcIndep usB90 = true := rfl
theorem usP90 : regFilePreserved [.x5, .x6] usS90.res.st.regs = true := rfl
theorem usM90 : usS90.res.st.mem = [] := rfl
def usB93 : List (BitVec 32) := (usLit.drop 93).take 2
shrincs_block usS93 := symRun {} usB93 0x1000#64 6
theorem usI93 : allPcIndep usB93 = true := rfl
theorem usP93 : regFilePreserved [.x9, .x10] usS93.res.st.regs = true := rfl
theorem usM93 : usS93.res.st.mem = [] := rfl
def usB95 : List (BitVec 32) := (usLit.drop 95).take 2
shrincs_block usS95 := symRun {} usB95 0x1000#64 6
theorem usI95 : allPcIndep usB95 = true := rfl
theorem usP95 : regFilePreserved [.x5, .x6] usS95.res.st.regs = true := rfl
theorem usM95 : usS95.res.st.mem = [] := rfl
def usB98 : List (BitVec 32) := (usLit.drop 98).take 2
shrincs_block usS98 := symRun {} usB98 0x1000#64 6
theorem usI98 : allPcIndep usB98 = true := rfl
theorem usP98 : regFilePreserved [.x9, .x10] usS98.res.st.regs = true := rfl
theorem usM98 : usS98.res.st.mem = [] := rfl
def usB100 : List (BitVec 32) := (usLit.drop 100).take 2
shrincs_block usS100 := symRun {} usB100 0x1000#64 6
theorem usI100 : allPcIndep usB100 = true := rfl
theorem usP100 : regFilePreserved [.x5, .x6] usS100.res.st.regs = true := rfl
theorem usM100 : usS100.res.st.mem = [] := rfl
def usB103 : List (BitVec 32) := (usLit.drop 103).take 2
shrincs_block usS103 := symRun {} usB103 0x1000#64 6
theorem usI103 : allPcIndep usB103 = true := rfl
theorem usP103 : regFilePreserved [.x9, .x10] usS103.res.st.regs = true := rfl
theorem usM103 : usS103.res.st.mem = [] := rfl
def usB105 : List (BitVec 32) := (usLit.drop 105).take 4
shrincs_block usS105 := symRun {} usB105 0x1000#64 8
theorem usI105 : allPcIndep usB105 = true := rfl
theorem usP105 : regFilePreserved [.x5, .x6, .x7] usS105.res.st.regs = true := rfl
theorem usM105 : usS105.res.st.mem = [] := rfl
def usB110 : List (BitVec 32) := (usLit.drop 110).take 4
shrincs_block usS110 := symRun {} usB110 0x1000#64 8
theorem usI110 : allPcIndep usB110 = true := rfl
theorem usP110 : regFilePreserved [.x5, .x6, .x7] usS110.res.st.regs = true := rfl
theorem usM110 : usS110.res.st.mem = [] := rfl
def usB114 : List (BitVec 32) := (usLit.drop 114).take 1
shrincs_block usS114 := symRun {} usB114 0x1000#64 5
theorem usI114 : allPcIndep usB114 = true := rfl
theorem usP114 : regFilePreserved [] usS114.res.st.regs = true := rfl
theorem usM114 : usS114.res.st.mem = [] := rfl
def usB115 : List (BitVec 32) := (usLit.drop 115).take 5
shrincs_block usS115 := symRun {} usB115 0x1000#64 9
theorem usI115 : allPcIndep usB115 = true := rfl
theorem usP115 : regFilePreserved [.x9, .x18, .x19, .x20] usS115.res.st.regs = true := rfl
theorem usM115 : usS115.res.st.mem = [] := rfl
def usB120 : List (BitVec 32) := (usLit.drop 120).take 2
shrincs_block usS120 := symRun {} usB120 0x1000#64 6
theorem usI120 : allPcIndep usB120 = true := rfl
theorem usP120 : regFilePreserved [.x10, .x11] usS120.res.st.regs = true := rfl
theorem usM120 : usS120.res.st.mem = [] := rfl
def usB123 : List (BitVec 32) := (usLit.drop 123).take 3
shrincs_block usS123 := symRun {} usB123 0x1000#64 7
theorem usI123 : allPcIndep usB123 = true := rfl
theorem usP123 : regFilePreserved [.x5, .x14] usS123.res.st.regs = true := rfl
theorem usM123 : usS123.res.st.mem = [] := rfl
def usB126 : List (BitVec 32) := (usLit.drop 126).take 10
shrincs_block usS126 := symRun {} usB126 0x1000#64 14
theorem usI126 : allPcIndep usB126 = true := rfl
theorem usP126 : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x21] usS126.res.st.regs = true := rfl
theorem usM126 : usS126.res.st.mem = [] := rfl
def usB138 : List (BitVec 32) := (usLit.drop 138).take 9
shrincs_block usS138 := symRun {} usB138 0x1000#64 13
theorem usI138 : allPcIndep usB138 = true := rfl
theorem usP138 : regFilePreserved [.x6, .x7, .x15, .x16, .x18, .x19] usS138.res.st.regs = true := rfl
theorem usM138 : usS138.res.st.mem = [] := rfl
def usB147 : List (BitVec 32) := (usLit.drop 147).take 2
shrincs_block usS147 := symRun {} usB147 0x1000#64 6
theorem usI147 : allPcIndep usB147 = true := rfl
theorem usP147 : regFilePreserved [.x10, .x11] usS147.res.st.regs = true := rfl
theorem usM147 : usS147.res.st.mem = [] := rfl
def usB150 : List (BitVec 32) := (usLit.drop 150).take 3
shrincs_block usS150 := symRun {} usB150 0x1000#64 7
theorem usI150 : allPcIndep usB150 = true := rfl
theorem usP150 : regFilePreserved [.x15, .x16, .x18] usS150.res.st.regs = true := rfl
theorem usM150 : usS150.res.st.mem = [] := rfl
def usB153 : List (BitVec 32) := (usLit.drop 153).take 1
shrincs_block usS153 := symRun {} usB153 0x1000#64 5
theorem usI153 : allPcIndep usB153 = true := rfl
theorem usP153 : regFilePreserved [.x10] usS153.res.st.regs = true := rfl
theorem usM153 : usS153.res.st.mem = [] := rfl
def usB155 : List (BitVec 32) := (usLit.drop 155).take 2
shrincs_block usS155 := symRun {} usB155 0x1000#64 6
theorem usI155 : allPcIndep usB155 = true := rfl
theorem usP155 : regFilePreserved [.x9] usS155.res.st.regs = true := rfl
theorem usM155 : usS155.res.st.mem = [] := rfl
def usB158 : List (BitVec 32) := (usLit.drop 158).take 2
shrincs_block usS158 := symRun {} usB158 0x1000#64 6
theorem usI158 : allPcIndep usB158 = true := rfl
theorem usP158 : regFilePreserved [.x10] usS158.res.st.regs = true := rfl
theorem usM158 : usS158.res.st.mem = [] := rfl
def usB160 : List (BitVec 32) := (usLit.drop 160).take 3
shrincs_block usS160 := symRun {} usB160 0x1000#64 7
theorem usI160 : allPcIndep usB160 = true := rfl
theorem usP160 : regFilePreserved [.x1, .x2, .x10] usS160.res.st.regs = true := rfl
theorem usM160 : usS160.res.st.mem = [] := rfl
def usB161 : List (BitVec 32) := (usLit.drop 161).take 2
shrincs_block usS161 := symRun {} usB161 0x1000#64 6
theorem usI161 : allPcIndep usB161 = true := rfl
theorem usP161 : regFilePreserved [.x1, .x2] usS161.res.st.regs = true := rfl
theorem usM161 : usS161.res.st.mem = [] := rfl


set_option maxRecDepth 100000 in
theorem usCode_eq : unpackSigCode = usLit := rfl

abbrev US : Word := AutoLayout.VR_PC_unpack_sig
abbrev pcU (k : Nat) : Word := US + BitVec.ofNat 64 (4 * k)

theorem codeAt_us : CodeAt verifyImage US usLit := usCode_eq ▸ codeAt_unpackSig_verify

/-! ### Stack and frame invariant -/

/-- `unpack_sig`'s stack slot (`sp - 16`, holds `ra`). -/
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

/-- Scratch written by `unpack_sig`: `CTRS[1..4]`, `NARR` (`181 × 32` B), `LIMBS` + `HIDIG`. -/
def usRegions : List (Nat × Nat) := [(0x1358, 0x1378), (0x3000, 0x46a0), (0x4800, 0x49b8)]

/-- All memory `unpack_sig` may write: `usRegions`, its stack slot and `swap_carried_narr`'s slot below it. -/
def usMem (sp : Word) : List (Nat × Nat) := usRegions ++ [(sp.toNat - 32, sp.toNat)]

/-- Frame invariant of the `unpack_sig` body relative to the entry state `s0`. -/
structure UsFrame (s0 u : MachineState) : Prop where
  sp : u.getReg .x2 = spU s0
  ra : u.getMem (spU s0) = s0.getReg .x1
  regs : RegsPreserved usClob s0 u
  mem : MemEqOutside (usMem (s0.getReg .x2)) s0 u

theorem outside_usRegions {a : Word} (h : 0x49b8 ≤ a.toNat ∨ a.toNat < 0x1358) :
    ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr; simp only [usRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega

theorem outside_usMem {sp : Word} (hsp : SpOK sp) {a : Word} (h : 0x49b8 ≤ a.toNat ∧ a.toNat + 32 < sp.toNat ∨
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

/-! ### Phase 0: prologue (`2` steps) -/

theorem us_p0 (s : MachineState) (hpc : s.pc = pcU 0) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = pcU 2 ∧ UsFrame s t := by
  have h16 := spU_toNat hsp
  have hspl := hsp.2.1
  have hsph := hsp.2.2
  have hspa := hsp.1
  have hobl : usS0.res.obligs s := by
    simp only [Result.obligs, usS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    unfold spU at h16
    exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc usS0 usI0 (CodeAt.sub codeAt_us 0 2 (by decide)) s hpc hobl
  set u0 := usS0.res.st.toState s (usS0.res.pc.eval s + (pcU 0 - 0x1000#64)) with hu0
  have hu0r : RegsPreserved [.x2] s u0 := SymState.regsPreserved usP0 s _
  have hu0m : ∀ a, u0.getMem a = if a = spU s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, usS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  refine ⟨u0, Steps.of_eq hst0 rfl rfl, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [hu0, SymState.toState_pc, usS0.res, E.eval]; decide
  · simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  · rw [hu0m, if_pos rfl]
  · exact hu0r.mono (by decide)
  · intro a ha
    rw [hu0m, if_neg]
    intro he; rw [he] at ha
    have := ha ((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat) (by simp [usMem])
    rw [h16] at this; omega

/-! ### Call helpers (`call` + callee + return to `pcU (idx + 1)`) -/

theorem pcU_toNat {k : Nat} (hk : k < 1000) : (pcU k).toNat = 0x2304 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (US : Word).toNat = 0x2304 from rfl]; omega

theorem pcU_even {k : Nat} (hk : k < 1000) : pcU k &&& ~~~1#64 = pcU k :=
  and_not1_of_even (by rw [pcU_toNat hk]; omega)

theorem us_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : usLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 164)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 23112) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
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
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_divmod_limbs) (hidx : idx < 164)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ v, Steps verifyImage u 349 577 v ∧ v.pc = pcU (idx + 1) ∧ LimbsAt v (FracCodec.divModLimbs32 D ls).1 ∧
      v.getReg .x10 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D ls).2 ∧
      RegsPreserved (.x1 :: divModLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, ha1, hr1, hm1⟩ := divModLimbs_spec codeAt_divModLimbs_verify v0 hpc0 D hD0 hD ls hlen
    hok (fun i hi => by rw [getWord32_congr hm0]; exact hl i hi) (by rw [hr0 .x10 (by decide), ha0])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hl1, ha1,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step hsp (c := divModLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))

theorem us_call_wsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : usLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 164)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (h14 : u.getReg .x14 = nodeLo0 nd)
    (h15 : u.getReg .x15 = nodeLo1 nd) (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ v, Steps verifyImage u 8 8 v ∧ v.pc = pcU (idx + 1) ∧ NarrAt v i nd ∧
      (∀ j nd', j < N_NARR → j ≠ i → NarrAt u j nd' → NarrAt v j nd') ∧
      RegsPreserved (.x1 :: writeSigNodeClob) u v ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hn1, hoth, hm1, hr1⟩ := writeSigNode_narr codeAt_writeSigNode_verify v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd (by rw [hr0 .x14 (by decide), h14])
    (by rw [hr0 .x15 (by decide), h15]) (by rw [hr0 .x16 (by decide), h16])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcU_even (by omega)], hn1, ?_,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  · intro j nd' hj hne ⟨e0, e8, e16⟩
    exact hoth j nd' hj hne ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  · unfold N_NARR at hi
    exact hfr0.step hsp (c := writeSigNodeClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := ha (0x3000, 0x46a0) (by simp [usRegions]); dsimp only at this; omega))

/-! ### Phase 1: `SMALL` → `LIMBS` (`248` steps) -/

/-- Loop invariant of `us_lcp` (`pcU 6`) after `k` limbs. -/
def LcpInv (s0 : MachineState) (sig : Bytes S_BYTES) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (37 - k) ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = (sig.toNat / 2 ^ (32 * i)) % 2 ^ 32) ∧ UsFrame s0 u

theorem limbA_frame' {i : Nat} (hi : i < 38) (a : Word)
    (ha : ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) (s : MachineState) (v : BitVec 32) :
    (s.setWord32 (limbA i) v).getMem a = s.getMem a :=
  setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49b8) (by rw [limbA_toNat (by omega)]; omega)
    (by rw [limbA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a
    (by have := ha (0x4800, 0x49b8) (by simp [usRegions]); simpa using this)

theorem us_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcU 6)
    (hinv : LcpInv s0 sig k u) :
    ∃ v, Steps verifyImage u 6 6 v ∧ v.pc = (if k + 1 = 37 then pcU 12 else pcU 6) ∧
      LcpInv s0 sig (k + 1) v := by
  obtain ⟨h5, h6, h7, hw, hfr⟩ := hinv
  have hsigu := hfr.sigBits hsp hsig
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 6 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by
      rw [h5]; exact accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  have hu1_6 : u1.getReg .x6 = limbA k := by rw [hr1 .x6 (by decide), h6]; rfl
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_us 7 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) rfl rfl u1 hpc1
    (by rw [hu1_6]; exact limbA_valid (by omega))
  have hst3 := symRun_reloc usS8 usI8 (CodeAt.sub codeAt_us 8 4 (by decide)) u2 hpc2 trivial
  set v := usS8.res.st.toState u2 (usS8.res.pc.eval u2 + (pcU 8 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved usP8 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM8 u2 _
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) := by rw [hr2 .x5 (by simp), hr1 .x5 (by decide), h5]
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) := by rw [hr2 .x6 (by simp), hu1_6]; rfl
  have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (37 - k) := by rw [hr2 .x7 (by simp), hr1 .x7 (by decide), h7]
  have hk1bv : BitVec.ofNat 64 (37 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (37 - (k + 1)) := by
    rw [show 37 - k = (37 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS8.res, E.eval, CmpOp.eval, BinOp.eval, hu2_7, hk1bv]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 37 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (37 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS8.res, RegFile.get, E.eval, BinOp.eval, hu2_5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 80 + 4 * k + 4 = 80 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS8.res, RegFile.get, E.eval, BinOp.eval, hu2_6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
      show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS8.res, RegFile.get, E.eval, BinOp.eval, hu2_7, hk1bv]
  · intro i hi
    rw [getWord32_congr hm3, getWord32_congr hm2, hu1_6]
    by_cases hik : i = k
    · subst hik
      rw [getWord32_setWord32_eq, hx28, trunc32_zext32, h5]
      exact sig_word32 hsigu (by omega)
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega))
        (limbA_ne (by omega) (by omega) hik), getWord32_congr hm1]
      exact hw i (by omega)
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hu1_6]; exact limbA_frame' (by omega) a ha _ _)
    exact hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

theorem us_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) :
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

theorem trunc32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) : ((BitVec.ofNat 64 n).truncate 32).toNat = n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hn]

theorem us_p1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (u : MachineState) (hpc : u.pc = pcU 2) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 248 248 v ∧ v.pc = pcU 19 ∧ v.getReg .x9 = 0#64 ∧
      LimbsAt v (limbsOfNat 38 (sig.toNat % 2 ^ 1187)) ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS2 usI2 (CodeAt.sub codeAt_us 2 4 (by decide)) u hpc trivial
  set u0 := usS2.res.st.toState u (usS2.res.pc.eval u + (pcU 2 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP2 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM2 u _
  have hinv0 : LcpInv s0 sig 0 u0 := by
    refine ⟨?_, ?_, ?_, fun i hi => by omega, hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0
      (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS2.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS2.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS2.res, RegFile.get, E.eval] <;> try rfl
  have hu0pc : u0.pc = pcU 6 := by simp only [hu0, SymState.toState_pc, usS2.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, h5, h6, h7, hw, hfr1⟩ := us_lcp_loop s0 hsp sig hsig 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS12 usI12 (CodeAt.sub codeAt_us 12 2 (by decide)) u1 hpc1 trivial
  set u2 := usS12.res.st.toState u1 (usS12.res.pc.eval u1 + (pcU 12 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved usP12 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM12 u1 _
  have hu2pc : u2.pc = pcU 14 := by simp only [hu2, SymState.toState_pc, usS12.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hx12, hr3, hm3, hfr3⟩ := us_call_getbits s0 hsp sig hsig 14 0xf51ff0ef#32 0x1fff50#21
    rfl rfl (by decide) (by norm_num) u2 hu2pc hfr2 1184 3 (by norm_num) (by norm_num) (by norm_num)
    (by simp only [hu2, SymState.toState_getReg, usS12.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, usS12.res, RegFile.get, E.eval] <;> try rfl)
  have hst4 := symRun_reloc usS15 usI15 (CodeAt.sub codeAt_us 15 2 (by decide)) u3 hpc3 trivial
  set u4 := usS15.res.st.toState u3 (usS15.res.pc.eval u3 + (pcU 15 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved usP15 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM15 u3 _
  have hu4pc : u4.pc = pcU 17 := by simp only [hu4, SymState.toState_pc, usS15.res, E.eval]; decide
  have hu4x6 : u4.getReg .x6 = limbA 37 := by
    simp only [hu4, SymState.toState_getReg, usS15.res, RegFile.get, E.eval] <;> try rfl
  have hu4x12 : u4.getReg .x12 = BitVec.ofNat 64 (sigWin sig 1184 3) := by rw [hr4 .x12 (by decide), hx12]
  obtain ⟨u5, hs5, hpc5, hm5, hr5⟩ := step_sw codeAt_us 17 0x00c32023#32 (rs1 := .x6) (rs2 := .x12) rfl rfl u4 hu4pc
    (by rw [hu4x6]; exact limbA_valid (by omega))
  have hst6 := symRun_reloc usS18 usI18 (CodeAt.sub codeAt_us 18 1 (by decide)) u5 hpc5 trivial
  set v := usS18.res.st.toState u5 (usS18.res.pc.eval u5 + (pcU 18 - 0x1000#64)) with hv
  have hr6 : RegsPreserved [.x9] u5 v := SymState.regsPreserved usP18 u5 _
  have hm6 : ∀ a, v.getMem a = u5.getMem a := SymState.memEq_of_nil usM18 u5 _
  refine ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hst6) rfl rfl,
    ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS18.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS18.res, RegFile.get, E.eval] <;> try rfl
  · intro i hi
    unfold N_LIMBS at hi
    rw [getWord32_congr hm6, getWord32_congr hm5, hu4x6, limbsOfNat_getD _ _ _ hi]
    by_cases hik : i = 37
    · subst hik
      rw [getWord32_setWord32_eq, hu4x12, trunc32_ofNat_toNat (lt_trans (sigWin_lt _ _ _) (by norm_num)),
        smallLimb_37]
      rfl
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega))
        (limbA_ne (by omega) (by omega) hik), getWord32_congr hm4, getWord32_congr hm3, getWord32_congr hm2,
        hw i (by omega), smallLimb_lo _ (by omega)]
  · have hfr4 := hfr3.step hsp (c := [.x6]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    have hfr5 := hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a ha => by
      rw [hm5, hu4x6]; exact limbA_frame' (by omega) a ha _ _)
    exact hfr5.step hsp (c := [.x9]) (by decide) (by decide) hr6 (fun a _ => hm6 a)

/-! ### Phase 2: the four counters (`4 × 362` steps) -/

def CtrInv (s0 : MachineState) (V l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / ctrProd l) ∧
  (∀ k < l, u.getMem (ctrW k) = BitVec.ofNat 64 ((V / ctrProd k) % htMaxCtr k)) ∧
  UsFrame s0 u

theorem hp_radix_addr (l : Nat) (hl : l < 4) :
    (BitVec.ofNat 64 l <<< 7) + 11328#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 := by
  rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add,
    show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add,
    show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  congr 1; omega

theorem LimbsAt.of_getMem {u v : MachineState} {ls : List Nat} (h : LimbsAt u ls)
    (hm : ∀ a : Word, 0x4800 ≤ a.toNat → a.toNat < 0x4900 → v.getMem a = u.getMem a) : LimbsAt v ls := by
  intro i hi
  unfold N_LIMBS at hi
  have : v.getWord32 (limbA i) = u.getWord32 (limbA i) := by
    unfold MachineState.getWord32
    rw [hm _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)
      (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
  rw [this]; exact h i (by unfold N_LIMBS; omega)

theorem us_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V l : Nat)
    (hl : l < 4) (u : MachineState) (hpc : u.pc = pcU 19) (hinv : CtrInv s0 V l u) :
    ∃ v, Steps verifyImage u 362 590 v ∧ v.pc = (if l + 1 < 4 then pcU 19 else pcU 33) ∧
      CtrInv s0 V (l + 1) v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hctr, hfr⟩ := hinv
  have hp6 := HtParamsTableAt.radix (hfr.htParams hsp ht) hl
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hA : (BitVec.ofNat 64 l <<< 7) + 11328#64 = BitVec.ofNat 64 (11328 + 128 * l) := by
    rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add]; congr 1; omega
  have hobl : usS19.res.obligs u := by
    simp only [Result.obligs, usS19.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7]
    rw [hA]; exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hst0 := symRun_reloc usS19 usI19 (CodeAt.sub codeAt_us 19 5 (by decide)) u hpc hobl
  set u0 := usS19.res.st.toState u (usS19.res.pc.eval u + (pcU 19 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcU 24 := by simp only [hu0, SymState.toState_pc, usS19.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x6, .x10] u u0 := SymState.regsPreserved usP19 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM19 u _
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) := by
    simp only [hu0, SymState.toState_getReg, usS19.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr l hl]; exact hp6
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 24 0xf65ff0ef#32 0x1fff64#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (htMaxCtr l) (htMaxCtr_pos l)
    (le_trans (htMaxCtr_le l) (by norm_num)) ls hlen hok (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi)
    hu0a0
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hC : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
    rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
    rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]
  have hobl2 : usS25.res.obligs u1 := by
    simp only [Result.obligs, usS25.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1x9, h3]
    rw [hC]; exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega)
      (by rw [ctrW_toNat hl]; omega)
  have hst2 := symRun_reloc usS25 usI25 (CodeAt.sub codeAt_us 25 8 (by decide)) u1 hpc1 hobl2
  set v := usS25.res.st.toState u1 (usS25.res.pc.eval u1 + (pcU 25 - 0x1000#64)) with hv
  have hvr : RegsPreserved [.x5, .x6, .x9] u1 v := SymState.regsPreserved usP25 u1 _
  have hvm : ∀ a, v.getMem a = if a = ctrW l then u1.getReg .x10 else u1.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, usS25.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1x9, h3]
    rw [hC]
  have hvm' : ∀ a : Word, (a.toNat < 0x1358 ∨ 0x1378 ≤ a.toNat) → v.getMem a = u1.getMem a := by
    intro a ha; rw [hvm, if_neg]; intro he; rw [he, ctrW_toNat hl] at ha; omega
  have hD0 := htMaxCtr_pos l
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS25.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : l + 1 < 4
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS25.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (le_trans (htMaxCtr_le l) (by norm_num)) hok).1,
      LimbsAt.of_getMem hla1 (fun a h1 h2 => hvm' a (Or.inr (by omega))), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul]; rfl
  · intro k hk
    by_cases hkl : k = l
    · subst hkl; rw [hvm, if_pos rfl, ha1, hrm, hval]
    · rw [hvm, if_neg (fun he => hkl (by
        have := congrArg BitVec.toNat he; rw [ctrW_toNat (by omega), ctrW_toNat hl] at this; omega)),
        hm1 _ (Or.inl (by rw [ctrW_toNat (by omega)]; omega)), hm0]
      exact hctr k (by omega)
  · exact hfr1.step hsp (c := [.x5, .x6, .x9]) (by decide) (by decide) hvr (fun a ha => hvm' a (by
      have := ha (0x1358, 0x1378) (by simp [usRegions]); dsimp only at this; omega))

theorem us_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V : Nat) :
    ∀ m l, l + m = 4 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 19 → CtrInv s0 V l u →
      ∃ v, Steps verifyImage u (362 * m) (590 * m) v ∧ v.pc = pcU 33 ∧ CtrInv s0 V 4 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro l hlm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_ctr_iter s0 hsp ht V l (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : l + 1 = 4 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (l + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-! ### Phase 3: `3` chunks of `141⁴`, then `42` chunks of `67⁴` (`3 + 3 × 379 + 1 + 42 × 379` steps) -/

def hidigA (j : Nat) : Word := BitVec.ofNat 64 (0x4900 + j)

theorem hidigA_toNat {j : Nat} (hj : j < 184) : (hidigA j).toNat = 0x4900 + j := by
  unfold hidigA; rw [bv_ofNat_toNat_of_lt (by omega)]

theorem hidigA_ne {i j : Nat} (hi : i < 184) (hj : j < 184) (h : i ≠ j) : hidigA i ≠ hidigA j := by
  intro he; have := congrArg BitVec.toNat he; rw [hidigA_toNat hi, hidigA_toNat hj] at this; omega

/-- The decoded hi digits `HIDIG[j] = hdig V j`, `j < n`. -/
def HidigAt (u : MachineState) (V n : Nat) : Prop :=
  ∀ j < n, (u.getByte (hidigA j)).toNat = hdig V j

/-- The four counters at `CTRS[1..4]`. -/
def CtrsAt (u : MachineState) (V : Nat) : Prop :=
  ∀ l < 4, u.getMem (ctrW l) = BitVec.ofNat 64 ((V / ctrProd l) % htMaxCtr l)

/-- Chunk-loop invariant of a group (base `B`, first digit `j0`, `N` chunks, prefix product `P0`) after `k`
    chunks. -/
def ChunkInv (s0 : MachineState) (V B j0 N P0 k : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + j0 + 4 * k) ∧ u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / (P0 * B ^ (4 * k))) ∧
  HidigAt u V (j0 + 4 * k) ∧ CtrsAt u V ∧ UsFrame s0 u

/-- Byte store into `HIDIG` (frame: every dword outside `[0x4900, 0x49b8)`). -/
theorem hidig_store_frame {j : Nat} (hj : j < 180) (s : MachineState) (b : BitVec 8) (a : Word)
    (ha : a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) : (s.setByte (hidigA j) b).getMem a = s.getMem a :=
  setByte_frame _ _ _ (lo := 0x4900) (hi := 0x49b8) (by rw [hidigA_toNat (by omega)]; omega)
    (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a ha

/-- Digit-split invariant (`m` of the `4` digits of chunk `c` stored). -/
def SplitInv (s0 : MachineState) (V B j0 N k c m : Nat) (ls : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 B ∧ u.getReg .x7 = BitVec.ofNat 64 (4 - m) ∧
  u.getReg .x10 = BitVec.ofNat 64 (c / B ^ m) ∧ u.getReg .x9 = BitVec.ofNat 64 (0x4900 + j0 + 4 * k + m) ∧
  u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧ LimbsAt u ls ∧ HidigAt u V (j0 + 4 * k + m) ∧ CtrsAt u V ∧
  UsFrame s0 u

/-- Slot digits: `hdig V (4k + m)` is digit `m` of chunk `k` of `V / CTRP` (base `141`). -/
theorem hdig_chunk0 (V k m : Nat) (hk : k < 3) (hm : m < 4) :
    hdig V (0 + 4 * k + m) = ((V / (CTRP * 141 ^ (4 * k))) % 141 ^ 4 / 141 ^ m) % 141 := by
  rw [chunkDigit _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, hdig_g0 V (by omega)]
  congr 4; omega

/-- Chain / Merkle digits: `hdig V (12 + 4k + m)` is digit `m` of chunk `k` of `V / (CTRP · 141¹²)` (base `67`). -/
theorem hdig_chunk1 (V k m : Nat) (hk : k < 40) (hm : m < 4) :
    hdig V (12 + 4 * k + m) = ((V / (CTRP * 141 ^ 12 * 67 ^ (4 * k))) % 67 ^ 4 / 67 ^ m) % 67 := by
  rw [chunkDigit _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * 141 ^ 12), ← pow_add,
    hdig_g1 V (by omega) (by omega)]
  congr 4; omega

/-- Last plain Merkle digits: `hdig V (172 + m)` is digit `m` of the `67³` chunk. -/
theorem hdig_rem (V m : Nat) (hm : m < 3) :
    hdig V (172 + m) = ((V / (CTRP * 141 ^ 12 * 67 ^ 160)) % 67 ^ 3 / 67 ^ m) % 67 := by
  have hc : ((V / (CTRP * 141 ^ 12 * 67 ^ 160)) % 67 ^ 3 / 67 ^ m) % 67 =
      (V / (CTRP * 141 ^ 12 * 67 ^ 160) / 67 ^ m) % 67 := by
    rw [show (67 : Nat) ^ 3 = 67 ^ m * 67 ^ (3 - m) by rw [← pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ (dvd_pow_self 67 (by omega))
  rw [hc, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * 141 ^ 12), ← pow_add, hdig_g1 V (by omega) (by omega)]
  congr 4; omega

/-- Carried digits: `hdig V (175 + q)` is digit `q` (mixed radix `carryRHi`) of the `carryProd 5` chunk. -/
theorem hdig_carry (V q : Nat) (hq : q < 5) :
    hdig V (175 + q) =
      ((V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd q) % carryRHi q := by
  have hsplit : carryProd 5 = carryProd q * (carryRHi q * (carryProd 5 / carryProd (q + 1))) := by
    interval_cases q <;> decide
  rw [hdig_g2 V (by omega), show 175 + q - 175 = q by omega, hsplit, Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul]

theorem chunkD_val0 : (395254161 : Nat) = 141 ^ 4 := by norm_num
theorem chunkD_val1 : (20151121 : Nat) = 67 ^ 4 := by norm_num

theorem us_split_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c m : Nat) (ls : List Nat)
    (hk : k < 3) (hm : m < 4) (hc : c = (V / (CTRP * 141 ^ (4 * k))) % 141 ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 41) (hinv : SplitInv s0 V 141 0 3 k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 47 else pcU 41) ∧
      SplitInv s0 V 141 0 3 k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hct, hfr⟩ := hinv
  have hc4 : c < 141 ^ 4 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hcm : c / 141 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS41 usI41 (CodeAt.sub codeAt_us 41 1 (by decide)) u hpc trivial
  set u0 := usS41.res.st.toState u (usS41.res.pc.eval u + (pcU 41 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP41 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM41 u _
  have hu0pc : u0.pc = pcU 42 := by simp only [hu0, SymState.toState_pc, usS41.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 141 ^ m) % 141) := by
    simp only [hu0, SymState.toState_getReg, usS41.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (0 + 4 * k + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 42 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (0 + 4 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS43 usI43 (CodeAt.sub codeAt_us 43 4 (by decide)) u1 hpc1 trivial
  set v := usS43.res.st.toState u1 (usS43.res.pc.eval u1 + (pcU 43 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP43 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM43 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS43.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 4 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (4 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS43.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS43.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS43.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 0 + 4 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat (by omega), hc]
      exact (hdig_chunk0 V k m hk hm).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c : Nat) (ls : List Nat)
    (hk : k < 3) (hc : c = (V / (CTRP * 141 ^ (4 * k))) % 141 ^ 4) :
    ∀ n m, m + n = 4 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 41 → SplitInv s0 V 141 0 3 k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 47 ∧ SplitInv s0 V 141 0 3 k c 4 ls v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter0 s0 hsp V k c m ls hk (by omega) hc u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hk4 : m + 1 = 4 := by omega
      rw [if_pos hk4] at hpc1; rw [hk4] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k : Nat) (hk : k < 3)
    (u : MachineState) (hpc : u.pc = pcU 36) (hinv : ChunkInv s0 V 141 0 3 CTRP k u) :
    ∃ v, Steps verifyImage u 379 631 v ∧ v.pc = (if k + 1 = 3 then pcU 49 else pcU 36) ∧
      ChunkInv s0 V 141 0 3 CTRP (k + 1) v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS36 usI36 (CodeAt.sub codeAt_us 36 2 (by decide)) u hpc trivial
  set u0 := usS36.res.st.toState u (usS36.res.pc.eval u + (pcU 36 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP36 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM36 u _
  have hu0pc : u0.pc = pcU 38 := by simp only [hu0, SymState.toState_pc, usS36.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 395254161 := by
    simp only [hu0, SymState.toState_getReg, usS36.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 38 0xf2dff0ef#32 0x1fff2c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 395254161 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS39 usI39 (CodeAt.sub codeAt_us 39 2 (by decide)) u1 hpc1 trivial
  set u2 := usS39.res.st.toState u1 (usS39.res.pc.eval u1 + (pcU 39 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP39 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM39 u1 _
  have hu2pc : u2.pc = pcU 41 := by simp only [hu2, SymState.toState_pc, usS39.res, E.eval]; decide
  have hD0 : 0 < 395254161 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / (CTRP * 141 ^ (4 * k))) % 141 ^ 4 with hc
  have hsplit : SplitInv s0 V 141 0 3 k c 0 (FracCodec.divModLimbs32 395254161 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS39.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS39.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, chunkD_val0, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · intro j hj
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, h35, h37, h310, h39, h318, hla3, hhd3, hct3, hfr3⟩ :=
    us_split_loop0 s0 hsp V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS47 usI47 (CodeAt.sub codeAt_us 47 2 (by decide)) u3 hpc3 trivial
  set v := usS47.res.st.toState u3 (usS47.res.pc.eval u3 + (pcU 47 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP47 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM47 u3 _
  have hk1bv : BitVec.ofNat 64 (3 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (3 - (k + 1)) := by
    rw [show 3 - k = (3 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [hv, SymState.toState_pc, usS47.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = 3
    · rw [if_pos h0, show 3 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (3 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + 0 + 4 * k + 4 = 0x4900 + 0 + 4 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS47.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1, LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, chunkD_val0, Nat.div_div_eq_div_mul, Nat.mul_assoc CTRP (141 ^ (4 * k)) (141 ^ 4), ← pow_add,
      show 4 * k + 4 = 4 * (k + 1) by ring]
  · intro j hj; rw [getByte_congr hm4]; exact hhd3 j (by omega)
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) :
    ∀ m k, k + m = 3 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 36 → ChunkInv s0 V 141 0 3 CTRP k u →
      ∃ v, Steps verifyImage u (379 * m) (631 * m) v ∧ v.pc = pcU 49 ∧ ChunkInv s0 V 141 0 3 CTRP 3 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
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
    (hk : k < 40) (hm : m < 4) (hc : c = (V / ((CTRP * 141 ^ 12) * 67 ^ (4 * k))) % 67 ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 55) (hinv : SplitInv s0 V 67 12 40 k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 61 else pcU 55) ∧
      SplitInv s0 V 67 12 40 k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hct, hfr⟩ := hinv
  have hc4 : c < 67 ^ 4 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hcm : c / 67 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS55 usI55 (CodeAt.sub codeAt_us 55 1 (by decide)) u hpc trivial
  set u0 := usS55.res.st.toState u (usS55.res.pc.eval u + (pcU 55 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP55 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM55 u _
  have hu0pc : u0.pc = pcU 56 := by simp only [hu0, SymState.toState_pc, usS55.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 67 ^ m) % 67) := by
    simp only [hu0, SymState.toState_getReg, usS55.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (12 + 4 * k + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 56 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (12 + 4 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS57 usI57 (CodeAt.sub codeAt_us 57 4 (by decide)) u1 hpc1 trivial
  set v := usS57.res.st.toState u1 (usS57.res.pc.eval u1 + (pcU 57 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP57 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM57 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS57.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 4 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (4 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS57.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS57.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS57.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 12 + 4 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat (by omega), hc]
      exact (hdig_chunk1 V k m hk hm).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c : Nat) (ls : List Nat)
    (hk : k < 40) (hc : c = (V / ((CTRP * 141 ^ 12) * 67 ^ (4 * k))) % 67 ^ 4) :
    ∀ n m, m + n = 4 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 55 → SplitInv s0 V 67 12 40 k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 61 ∧ SplitInv s0 V 67 12 40 k c 4 ls v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter1 s0 hsp V k c m ls hk (by omega) hc u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hk4 : m + 1 = 4 := by omega
      rw [if_pos hk4] at hpc1; rw [hk4] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k : Nat) (hk : k < 40)
    (u : MachineState) (hpc : u.pc = pcU 50) (hinv : ChunkInv s0 V 67 12 40 (CTRP * 141 ^ 12) k u) :
    ∃ v, Steps verifyImage u 379 631 v ∧ v.pc = (if k + 1 = 40 then pcU 63 else pcU 50) ∧
      ChunkInv s0 V 67 12 40 (CTRP * 141 ^ 12) (k + 1) v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS50 usI50 (CodeAt.sub codeAt_us 50 2 (by decide)) u hpc trivial
  set u0 := usS50.res.st.toState u (usS50.res.pc.eval u + (pcU 50 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP50 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM50 u _
  have hu0pc : u0.pc = pcU 52 := by simp only [hu0, SymState.toState_pc, usS50.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 20151121 := by
    simp only [hu0, SymState.toState_getReg, usS50.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 52 0xef5ff0ef#32 0x1ffef4#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 20151121 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS53 usI53 (CodeAt.sub codeAt_us 53 2 (by decide)) u1 hpc1 trivial
  set u2 := usS53.res.st.toState u1 (usS53.res.pc.eval u1 + (pcU 53 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP53 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM53 u1 _
  have hu2pc : u2.pc = pcU 55 := by simp only [hu2, SymState.toState_pc, usS53.res, E.eval]; decide
  have hD0 : 0 < 20151121 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / ((CTRP * 141 ^ 12) * 67 ^ (4 * k))) % 67 ^ 4 with hc
  have hsplit : SplitInv s0 V 67 12 40 k c 0 (FracCodec.divModLimbs32 20151121 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS53.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS53.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, chunkD_val1, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · intro j hj
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, h35, h37, h310, h39, h318, hla3, hhd3, hct3, hfr3⟩ :=
    us_split_loop1 s0 hsp V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS61 usI61 (CodeAt.sub codeAt_us 61 2 (by decide)) u3 hpc3 trivial
  set v := usS61.res.st.toState u3 (usS61.res.pc.eval u3 + (pcU 61 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP61 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM61 u3 _
  have hk1bv : BitVec.ofNat 64 (40 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (40 - (k + 1)) := by
    rw [show 40 - k = (40 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [hv, SymState.toState_pc, usS61.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = 40
    · rw [if_pos h0, show 40 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (40 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + 12 + 4 * k + 4 = 0x4900 + 12 + 4 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS61.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1, LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, chunkD_val1, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * 141 ^ 12) (67 ^ (4 * k)) (67 ^ 4), ← pow_add,
      show 4 * k + 4 = 4 * (k + 1) by ring]
  · intro j hj; rw [getByte_congr hm4]; exact hhd3 j (by omega)
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) :
    ∀ m k, k + m = 40 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 50 → ChunkInv s0 V 67 12 40 (CTRP * 141 ^ 12) k u →
      ∃ v, Steps verifyImage u (379 * m) (631 * m) v ∧ v.pc = pcU 63 ∧ ChunkInv s0 V 67 12 40 (CTRP * 141 ^ 12) 40 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_chunk_iter1 s0 hsp V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 40 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_split_iter2 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V c m : Nat) (ls : List Nat)
    (hm1 : 1 ≤ m) (hm : m < 4) (hc : c = 67 * ((V / (CTRP * 141 ^ 12 * 67 ^ 160)) % 67 ^ 3))
    (u : MachineState) (hpc : u.pc = pcU 68) (hinv : SplitInv s0 V 67 11 40 40 c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 74 else pcU 68) ∧
      SplitInv s0 V 67 11 40 40 c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hct, hfr⟩ := hinv
  have hc4 : c < 67 ^ 4 := by
    have := Nat.mod_lt (V / (CTRP * 141 ^ 12 * 67 ^ 160)) (show 0 < 67 ^ 3 by norm_num)
    rw [hc]; norm_num at this ⊢; omega
  have hcm : c / 67 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS68 usI68 (CodeAt.sub codeAt_us 68 1 (by decide)) u hpc trivial
  set u0 := usS68.res.st.toState u (usS68.res.pc.eval u + (pcU 68 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP68 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM68 u _
  have hu0pc : u0.pc = pcU 69 := by simp only [hu0, SymState.toState_pc, usS68.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 67 ^ m) % 67) := by
    simp only [hu0, SymState.toState_getReg, usS68.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (11 + 4 * 40 + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 69 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (11 + 4 * 40 + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS70 usI70 (CodeAt.sub codeAt_us 70 4 (by decide)) u1 hpc1 trivial
  set v := usS70.res.st.toState u1 (usS70.res.pc.eval u1 + (pcU 70 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP70 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM70 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS70.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 4 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (4 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS70.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS70.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS70.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 11 + 4 * 40 + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat (by omega), hc]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [show 11 + 4 * 40 + (m' + 1) = 172 + m' by omega, hdig_rem V m' (by omega), pow_succ' 67 m',
        Nat.mul_div_mul_left _ _ (by norm_num : 0 < 67)]
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop2 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V c : Nat) (ls : List Nat)
    (hc : c = 67 * ((V / (CTRP * 141 ^ 12 * 67 ^ 160)) % 67 ^ 3)) :
    ∀ n m, m + n = 4 → 1 ≤ n → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 68 → SplitInv s0 V 67 11 40 40 c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 74 ∧ SplitInv s0 V 67 11 40 40 c 4 ls v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ hm1 u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter2 s0 hsp V c m ls hm1 (by omega) hc u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hk4 : m + 1 = 4 := by omega
      rw [if_pos hk4] at hpc1; rw [hk4] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-- Carried-digit invariant: `q` of the `5` carried digits stored, `a0 = chunk / carryProd q`. -/
def CInv (s0 : MachineState) (V q : Nat) (ls : List Nat) (u : MachineState) : Prop :=
  u.getReg .x10 = BitVec.ofNat 64 ((V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd q) ∧
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + 175 + q) ∧ LimbsAt u ls ∧ HidigAt u V (175 + q) ∧ CtrsAt u V ∧
  UsFrame s0 u

theorem us_cdig0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (ls : List Nat)
    (u : MachineState) (hpc : u.pc = pcU 80) (hinv : CInv s0 V 0 ls u) :
    ∃ v, Steps verifyImage u 5 11 v ∧ v.pc = pcU 85 ∧ CInv s0 V 1 ls v := by
  obtain ⟨h10, h9, hla, hhd, hct, hfr⟩ := hinv
  have hcm : (V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd 0 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_lt_of_le (Nat.mod_lt _ (carryProd_pos 5)) (by rw [carryProd_5]; norm_num))
  have hst0 := symRun_reloc usS80 usI80 (CodeAt.sub codeAt_us 80 2 (by decide)) u hpc trivial
  set u0 := usS80.res.st.toState u (usS80.res.pc.eval u + (pcU 80 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6] u u0 := SymState.regsPreserved usP80 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM80 u _
  have hu0pc : u0.pc = pcU 82 := by simp only [hu0, SymState.toState_pc, usS80.res, E.eval]; decide
  have hu0x5 : u0.getReg .x5 = BitVec.ofNat 64 (carryRHi 0) := by
    simp only [hu0, SymState.toState_getReg, usS80.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0x6 : u0.getReg .x6 =
      BitVec.ofNat 64 ((V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd 0 % carryRHi 0) := by
    simp only [hu0, SymState.toState_getReg, usS80.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact rv64_remu_ofNat' _ _ hcm (by decide) (by decide)
  have hu0x9 : u0.getReg .x9 = hidigA (175 + 0) := by rw [hr0 .x9 (by decide), h9]; rfl
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 82 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (175 + 0) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS83 usI83 (CodeAt.sub codeAt_us 83 2 (by decide)) u1 hpc1 trivial
  set v := usS83.res.st.toState u1 (usS83.res.pc.eval u1 + (pcU 83 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x10] u1 v := SymState.regsPreserved usP83 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM83 u1 _
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS83.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS83.res, RegFile.get, E.eval, BinOp.eval,
      hr1 .x10 (by simp), hr1 .x5 (by simp), hr0 .x10 (by decide), h10, hu0x5]
    rw [rv64_divu_ofNat' _ _ hcm (carryRHi_pos _) (lt_of_le_of_lt (carryRHi_le _) (by norm_num)),
      Nat.div_div_eq_div_mul]
    rfl
  · simp only [hv, SymState.toState_getReg, usS83.res, RegFile.get, E.eval, BinOp.eval,
      hr1 .x9 (by simp), hr0 .x9 (by decide), h9] <;> try decide
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 175 + 0
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat
        (lt_of_lt_of_le (Nat.mod_lt _ (carryRHi_pos _)) (le_trans (carryRHi_le _) (by norm_num)))]
      exact (hdig_carry V 0 (by norm_num)).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_cdig1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (ls : List Nat)
    (u : MachineState) (hpc : u.pc = pcU 85) (hinv : CInv s0 V 1 ls u) :
    ∃ v, Steps verifyImage u 5 11 v ∧ v.pc = pcU 90 ∧ CInv s0 V 2 ls v := by
  obtain ⟨h10, h9, hla, hhd, hct, hfr⟩ := hinv
  have hcm : (V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd 1 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_lt_of_le (Nat.mod_lt _ (carryProd_pos 5)) (by rw [carryProd_5]; norm_num))
  have hst0 := symRun_reloc usS85 usI85 (CodeAt.sub codeAt_us 85 2 (by decide)) u hpc trivial
  set u0 := usS85.res.st.toState u (usS85.res.pc.eval u + (pcU 85 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6] u u0 := SymState.regsPreserved usP85 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM85 u _
  have hu0pc : u0.pc = pcU 87 := by simp only [hu0, SymState.toState_pc, usS85.res, E.eval]; decide
  have hu0x5 : u0.getReg .x5 = BitVec.ofNat 64 (carryRHi 1) := by
    simp only [hu0, SymState.toState_getReg, usS85.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0x6 : u0.getReg .x6 =
      BitVec.ofNat 64 ((V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd 1 % carryRHi 1) := by
    simp only [hu0, SymState.toState_getReg, usS85.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact rv64_remu_ofNat' _ _ hcm (by decide) (by decide)
  have hu0x9 : u0.getReg .x9 = hidigA (175 + 1) := by rw [hr0 .x9 (by decide), h9]; rfl
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 87 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (175 + 1) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS88 usI88 (CodeAt.sub codeAt_us 88 2 (by decide)) u1 hpc1 trivial
  set v := usS88.res.st.toState u1 (usS88.res.pc.eval u1 + (pcU 88 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x10] u1 v := SymState.regsPreserved usP88 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM88 u1 _
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS88.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS88.res, RegFile.get, E.eval, BinOp.eval,
      hr1 .x10 (by simp), hr1 .x5 (by simp), hr0 .x10 (by decide), h10, hu0x5]
    rw [rv64_divu_ofNat' _ _ hcm (carryRHi_pos _) (lt_of_le_of_lt (carryRHi_le _) (by norm_num)),
      Nat.div_div_eq_div_mul]
    rfl
  · simp only [hv, SymState.toState_getReg, usS88.res, RegFile.get, E.eval, BinOp.eval,
      hr1 .x9 (by simp), hr0 .x9 (by decide), h9] <;> try decide
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 175 + 1
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat
        (lt_of_lt_of_le (Nat.mod_lt _ (carryRHi_pos _)) (le_trans (carryRHi_le _) (by norm_num)))]
      exact (hdig_carry V 1 (by norm_num)).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_cdig2 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (ls : List Nat)
    (u : MachineState) (hpc : u.pc = pcU 90) (hinv : CInv s0 V 2 ls u) :
    ∃ v, Steps verifyImage u 5 11 v ∧ v.pc = pcU 95 ∧ CInv s0 V 3 ls v := by
  obtain ⟨h10, h9, hla, hhd, hct, hfr⟩ := hinv
  have hcm : (V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd 2 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_lt_of_le (Nat.mod_lt _ (carryProd_pos 5)) (by rw [carryProd_5]; norm_num))
  have hst0 := symRun_reloc usS90 usI90 (CodeAt.sub codeAt_us 90 2 (by decide)) u hpc trivial
  set u0 := usS90.res.st.toState u (usS90.res.pc.eval u + (pcU 90 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6] u u0 := SymState.regsPreserved usP90 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM90 u _
  have hu0pc : u0.pc = pcU 92 := by simp only [hu0, SymState.toState_pc, usS90.res, E.eval]; decide
  have hu0x5 : u0.getReg .x5 = BitVec.ofNat 64 (carryRHi 2) := by
    simp only [hu0, SymState.toState_getReg, usS90.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0x6 : u0.getReg .x6 =
      BitVec.ofNat 64 ((V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd 2 % carryRHi 2) := by
    simp only [hu0, SymState.toState_getReg, usS90.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact rv64_remu_ofNat' _ _ hcm (by decide) (by decide)
  have hu0x9 : u0.getReg .x9 = hidigA (175 + 2) := by rw [hr0 .x9 (by decide), h9]; rfl
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 92 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (175 + 2) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS93 usI93 (CodeAt.sub codeAt_us 93 2 (by decide)) u1 hpc1 trivial
  set v := usS93.res.st.toState u1 (usS93.res.pc.eval u1 + (pcU 93 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x10] u1 v := SymState.regsPreserved usP93 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM93 u1 _
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS93.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS93.res, RegFile.get, E.eval, BinOp.eval,
      hr1 .x10 (by simp), hr1 .x5 (by simp), hr0 .x10 (by decide), h10, hu0x5]
    rw [rv64_divu_ofNat' _ _ hcm (carryRHi_pos _) (lt_of_le_of_lt (carryRHi_le _) (by norm_num)),
      Nat.div_div_eq_div_mul]
    rfl
  · simp only [hv, SymState.toState_getReg, usS93.res, RegFile.get, E.eval, BinOp.eval,
      hr1 .x9 (by simp), hr0 .x9 (by decide), h9] <;> try decide
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 175 + 2
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat
        (lt_of_lt_of_le (Nat.mod_lt _ (carryRHi_pos _)) (le_trans (carryRHi_le _) (by norm_num)))]
      exact (hdig_carry V 2 (by norm_num)).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_cdig3 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (ls : List Nat)
    (u : MachineState) (hpc : u.pc = pcU 95) (hinv : CInv s0 V 3 ls u) :
    ∃ v, Steps verifyImage u 5 11 v ∧ v.pc = pcU 100 ∧ CInv s0 V 4 ls v := by
  obtain ⟨h10, h9, hla, hhd, hct, hfr⟩ := hinv
  have hcm : (V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd 3 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_lt_of_le (Nat.mod_lt _ (carryProd_pos 5)) (by rw [carryProd_5]; norm_num))
  have hst0 := symRun_reloc usS95 usI95 (CodeAt.sub codeAt_us 95 2 (by decide)) u hpc trivial
  set u0 := usS95.res.st.toState u (usS95.res.pc.eval u + (pcU 95 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6] u u0 := SymState.regsPreserved usP95 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM95 u _
  have hu0pc : u0.pc = pcU 97 := by simp only [hu0, SymState.toState_pc, usS95.res, E.eval]; decide
  have hu0x5 : u0.getReg .x5 = BitVec.ofNat 64 (carryRHi 3) := by
    simp only [hu0, SymState.toState_getReg, usS95.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0x6 : u0.getReg .x6 =
      BitVec.ofNat 64 ((V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd 3 % carryRHi 3) := by
    simp only [hu0, SymState.toState_getReg, usS95.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact rv64_remu_ofNat' _ _ hcm (by decide) (by decide)
  have hu0x9 : u0.getReg .x9 = hidigA (175 + 3) := by rw [hr0 .x9 (by decide), h9]; rfl
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 97 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (175 + 3) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS98 usI98 (CodeAt.sub codeAt_us 98 2 (by decide)) u1 hpc1 trivial
  set v := usS98.res.st.toState u1 (usS98.res.pc.eval u1 + (pcU 98 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x10] u1 v := SymState.regsPreserved usP98 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM98 u1 _
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS98.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS98.res, RegFile.get, E.eval, BinOp.eval,
      hr1 .x10 (by simp), hr1 .x5 (by simp), hr0 .x10 (by decide), h10, hu0x5]
    rw [rv64_divu_ofNat' _ _ hcm (carryRHi_pos _) (lt_of_le_of_lt (carryRHi_le _) (by norm_num)),
      Nat.div_div_eq_div_mul]
    rfl
  · simp only [hv, SymState.toState_getReg, usS98.res, RegFile.get, E.eval, BinOp.eval,
      hr1 .x9 (by simp), hr0 .x9 (by decide), h9] <;> try decide
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 175 + 3
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat
        (lt_of_lt_of_le (Nat.mod_lt _ (carryRHi_pos _)) (le_trans (carryRHi_le _) (by norm_num)))]
      exact (hdig_carry V 3 (by norm_num)).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_cdig4 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (ls : List Nat)
    (u : MachineState) (hpc : u.pc = pcU 100) (hinv : CInv s0 V 4 ls u) :
    ∃ v, Steps verifyImage u 5 11 v ∧ v.pc = pcU 105 ∧ CInv s0 V 5 ls v := by
  obtain ⟨h10, h9, hla, hhd, hct, hfr⟩ := hinv
  have hcm : (V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd 4 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_lt_of_le (Nat.mod_lt _ (carryProd_pos 5)) (by rw [carryProd_5]; norm_num))
  have hst0 := symRun_reloc usS100 usI100 (CodeAt.sub codeAt_us 100 2 (by decide)) u hpc trivial
  set u0 := usS100.res.st.toState u (usS100.res.pc.eval u + (pcU 100 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6] u u0 := SymState.regsPreserved usP100 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM100 u _
  have hu0pc : u0.pc = pcU 102 := by simp only [hu0, SymState.toState_pc, usS100.res, E.eval]; decide
  have hu0x5 : u0.getReg .x5 = BitVec.ofNat 64 (carryRHi 4) := by
    simp only [hu0, SymState.toState_getReg, usS100.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0x6 : u0.getReg .x6 =
      BitVec.ofNat 64 ((V / (CTRP * 141 ^ 12 * 67 ^ 163)) % carryProd 5 / carryProd 4 % carryRHi 4) := by
    simp only [hu0, SymState.toState_getReg, usS100.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact rv64_remu_ofNat' _ _ hcm (by decide) (by decide)
  have hu0x9 : u0.getReg .x9 = hidigA (175 + 4) := by rw [hr0 .x9 (by decide), h9]; rfl
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 102 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (175 + 4) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS103 usI103 (CodeAt.sub codeAt_us 103 2 (by decide)) u1 hpc1 trivial
  set v := usS103.res.st.toState u1 (usS103.res.pc.eval u1 + (pcU 103 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9, .x10] u1 v := SymState.regsPreserved usP103 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM103 u1 _
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS103.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS103.res, RegFile.get, E.eval, BinOp.eval,
      hr1 .x10 (by simp), hr1 .x5 (by simp), hr0 .x10 (by decide), h10, hu0x5]
    rw [rv64_divu_ofNat' _ _ hcm (carryRHi_pos _) (lt_of_le_of_lt (carryRHi_le _) (by norm_num)),
      Nat.div_div_eq_div_mul]
    rfl
  · simp only [hv, SymState.toState_getReg, usS103.res, RegFile.get, E.eval, BinOp.eval,
      hr1 .x9 (by simp), hr0 .x9 (by decide), h9] <;> try decide
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 175 + 4
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat
        (lt_of_lt_of_le (Nat.mod_lt _ (carryRHi_pos _)) (le_trans (carryRHi_le _) (by norm_num)))]
      exact (hdig_carry V 4 (by norm_num)).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

/-- Phase 3c: the `67³` chunk (`usB63`, `divmod_limbs`, `usB66`, `3` digits) and the carried chunk (`usB74`,
    `divmod_limbs`, `5` mixed-radix digits). -/
theorem us_tail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 63) (hinv : ChunkInv s0 V 67 12 40 (CTRP * 141 ^ 12) 40 u) :
    ∃ v, Steps verifyImage u 750 1254 v ∧ v.pc = pcU 105 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / (CTRP * 141 ^ 12 * 67 ^ 163) / carryProd 5) ∧
      HidigAt v V 180 ∧ CtrsAt v V ∧ UsFrame s0 v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS63 usI63 (CodeAt.sub codeAt_us 63 2 (by decide)) u hpc trivial
  set u0 := usS63.res.st.toState u (usS63.res.pc.eval u + (pcU 63 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP63 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM63 u _
  have hu0pc : u0.pc = pcU 65 := by simp only [hu0, SymState.toState_pc, usS63.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 300763 := by
    simp only [hu0, SymState.toState_getReg, usS63.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 65 0xec1ff0ef#32 0x1ffec0#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 300763 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS66 usI66 (CodeAt.sub codeAt_us 66 2 (by decide)) u1 hpc1 trivial
  set u2 := usS66.res.st.toState u1 (usS66.res.pc.eval u1 + (pcU 66 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP66 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM66 u1 _
  have hu2pc : u2.pc = pcU 68 := by simp only [hu2, SymState.toState_pc, usS66.res, E.eval]; decide
  have hD0 : 0 < 300763 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  have hval' : FracCodec.ofLimbs ls = V / (CTRP * 141 ^ 12 * 67 ^ 160) := by rw [hval]
  set c := 67 * ((V / (CTRP * 141 ^ 12 * 67 ^ 160)) % 67 ^ 3) with hc
  have hsplit : SplitInv s0 V 67 11 40 40 c 1 (FracCodec.divModLimbs32 300763 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS66.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS66.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval', hc, pow_one, Nat.mul_div_cancel_left _ (by norm_num : 0 < 67)]
      norm_num
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · intro j hj
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, h35, h37, h310, h39, h318, hla3, hhd3, hct3, hfr3⟩ :=
    us_split_loop2 s0 hsp V c _ rfl 3 1 rfl (by norm_num) le_rfl u2 hu2pc hsplit
  have hst4 := symRun_reloc usS74 usI74 (CodeAt.sub codeAt_us 74 5 (by decide)) u3 hpc3 trivial
  set u4 := usS74.res.st.toState u3 (usS74.res.pc.eval u3 + (pcU 74 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x10] u3 u4 := SymState.regsPreserved usP74 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM74 u3 _
  have hu4pc : u4.pc = pcU 79 := by simp only [hu4, SymState.toState_pc, usS74.res, E.eval]; decide
  have hu4a0 : u4.getReg .x10 = BitVec.ofNat 64 2871941432 := by
    simp only [hu4, SymState.toState_getReg, usS74.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hfr4 := hfr3.step hsp (c := [.x10]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  have hok3 := (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1
  have hD1 : 0 < 2871941432 := by norm_num
  obtain ⟨u5, hs5, hpc5, hla5, ha5, hr5, hm5, hfr5⟩ := us_call_divmod s0 hsp 79 0xe89ff0ef#32 0x1ffe88#21 rfl rfl
    (by decide) (by norm_num) u4 hu4pc hfr4 2871941432 hD1 (by norm_num) _
    (by rw [FracCodec.length_divModLimbs32, hlen]) hok3 (LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a)) hu4a0
  obtain ⟨hq1, hrm1⟩ := FracCodec.divModLimbs32_spec hD1 (FracCodec.divModLimbs32 300763 ls).1
  have hval3 : FracCodec.ofLimbs (FracCodec.divModLimbs32 300763 ls).1 = V / (CTRP * 141 ^ 12 * 67 ^ 163) := by
    rw [hq, hval', Nat.div_div_eq_div_mul,
      show CTRP * 141 ^ 12 * 67 ^ 160 * 300763 = CTRP * 141 ^ 12 * 67 ^ 163 by ring]
  have hc0 : CInv s0 V 0 (FracCodec.divModLimbs32 2871941432 (FracCodec.divModLimbs32 300763 ls).1).1 u5 := by
    refine ⟨?_, ?_, hla5, ?_, ?_, hfr5⟩
    · rw [ha5, hrm1, hval3, carryProd_5, show carryProd 0 = 1 from rfl, Nat.div_one]
    · rw [hr5 .x9 (by decide), hr4 .x9 (by decide), h39]
    · intro j hj
      unfold MachineState.getByte
      rw [hm5 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)), hm4]
      have := hhd3 j (by omega); unfold MachineState.getByte at this; exact this
    · intro l hl; rw [hm5 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm4]; exact hct3 l hl
  obtain ⟨w1, hw1s, hw1pc, hc1⟩ := us_cdig0 s0 hsp V _ u5 hpc5 hc0
  obtain ⟨w2, hw2s, hw2pc, hc2⟩ := us_cdig1 s0 hsp V _ w1 hw1pc hc1
  obtain ⟨w3, hw3s, hw3pc, hc3⟩ := us_cdig2 s0 hsp V _ w2 hw2pc hc2
  obtain ⟨w4, hw4s, hw4pc, hc4⟩ := us_cdig3 s0 hsp V _ w3 hw3pc hc3
  obtain ⟨w5, hw5s, hw5pc, hc5⟩ := us_cdig4 s0 hsp V _ w4 hw4pc hc4
  obtain ⟨_, _, hla6, hhd6, hct6, hfr6⟩ := hc5
  refine ⟨w5, Steps.of_eq ((((((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans
    hw1s).trans hw2s).trans hw3s).trans hw4s).trans hw5s) rfl rfl, hw5pc, ⟨_, ?_, ?_, hla6, ?_⟩,
    fun j hj => hhd6 j (by omega), hct6, hfr6⟩
  · rw [FracCodec.length_divModLimbs32, FracCodec.length_divModLimbs32, hlen]
  · exact (FracCodec.divModLimbs32_ok hD1 (by norm_num) hok3).1
  · rw [hq1, hval3, carryProd_5]

theorem hiProd_180 : hiProd 180 = 141 ^ 12 * 67 ^ 163 * carryProd 5 := by
  unfold hiProd; rw [if_neg (by norm_num), if_neg (by norm_num)]

/-- Phases 3a–3c: `usB33`, the `3` base-`141` chunks, `usB49`, the `40` base-`67` chunks, `us_tail`. -/
theorem us_chunks (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 33) (hinv : CtrInv s0 V 4 u) :
    ∃ v, Steps verifyImage u 17051 28391 v ∧ v.pc = pcU 105 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / smallRadices.prod) ∧
      HidigAt v V 180 ∧ CtrsAt v V ∧ UsFrame s0 v := by
  obtain ⟨_, ⟨ls2, hlen2, hok2, hla2, hval2⟩, hctr2, hfr2⟩ := hinv
  have hst3 := symRun_reloc usS33 usI33 (CodeAt.sub codeAt_us 33 3 (by decide)) u hpc trivial
  set t3 := usS33.res.st.toState u (usS33.res.pc.eval u + (pcU 33 - 0x1000#64)) with ht3
  have hr3 : RegsPreserved [.x9, .x18] u t3 := SymState.regsPreserved usP33 u _
  have hm3 : ∀ a, t3.getMem a = u.getMem a := SymState.memEq_of_nil usM33 u _
  have hpc3 : t3.pc = pcU 36 := by simp only [ht3, SymState.toState_pc, usS33.res, E.eval]; decide
  have hinv3 : ChunkInv s0 V 141 0 3 CTRP 0 t3 := by
    refine ⟨?_, ?_, ⟨ls2, hlen2, hok2, LimbsAt.of_getMem hla2 (fun a _ _ => hm3 a), ?_⟩, fun j hj => by omega,
      fun l hl => by rw [hm3]; exact hctr2 l hl,
      hfr2.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
    · simp only [ht3, SymState.toState_getReg, usS33.res, RegFile.get, E.eval] <;> try rfl
    · simp only [ht3, SymState.toState_getReg, usS33.res, RegFile.get, E.eval] <;> try rfl
    · rw [hval2]; simp [CTRP]
  obtain ⟨t4, hs4, hpc4, ⟨h49, _, ⟨ls4, hlen4, hok4, hla4, hval4⟩, hhd4, hct4, hfr4⟩⟩ :=
    us_chunk_loop0 s0 hsp V 3 0 rfl (by norm_num) t3 hpc3 hinv3
  have hst5 := symRun_reloc usS49 usI49 (CodeAt.sub codeAt_us 49 1 (by decide)) t4 hpc4 trivial
  set t5 := usS49.res.st.toState t4 (usS49.res.pc.eval t4 + (pcU 49 - 0x1000#64)) with ht5
  have hr5 : RegsPreserved [.x18] t4 t5 := SymState.regsPreserved usP49 t4 _
  have hm5 : ∀ a, t5.getMem a = t4.getMem a := SymState.memEq_of_nil usM49 t4 _
  have hpc5 : t5.pc = pcU 50 := by simp only [ht5, SymState.toState_pc, usS49.res, E.eval]; decide
  have hinv5 : ChunkInv s0 V 67 12 40 (CTRP * 141 ^ 12) 0 t5 := by
    refine ⟨by rw [hr5 .x9 (by decide), h49], ?_, ⟨ls4, hlen4, hok4, LimbsAt.of_getMem hla4 (fun a _ _ => hm5 a), ?_⟩,
      fun j hj => by rw [getByte_congr hm5]; exact hhd4 j (by omega),
      fun l hl => by rw [hm5]; exact hct4 l hl,
      hfr4.step hsp (c := [.x18]) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
    · simp only [ht5, SymState.toState_getReg, usS49.res, RegFile.get, E.eval] <;> try rfl
    · rw [hval4]; simp
  obtain ⟨t6, hs6, hpc6, hinv6⟩ := us_chunk_loop1 s0 hsp V 40 0 rfl (by norm_num) t5 hpc5 hinv5
  obtain ⟨v, hs7, hpc7, ⟨ls7, hlen7, hok7, hla7, hval7⟩, hhd7, hct7, hfr7⟩ := us_tail s0 hsp V t6 hpc6 hinv6
  refine ⟨v, Steps.of_eq ((((hst3.trans hs4).trans hst5).trans hs6).trans hs7) rfl rfl, hpc7,
    ⟨ls7, hlen7, hok7, hla7, ?_⟩, hhd7, hct7, hfr7⟩
  rw [hval7, smallRadices_prod, hiProd_180, Nat.div_div_eq_div_mul]; simp only [Nat.mul_assoc]

/-! ### Phase 4: zero final quotient (`195` steps) -/

def ZqInv (s0 base : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (38 - k) ∧
  (u.getReg .x7 = 0#64 ↔ ∀ i < k, ls.getD i 0 = 0) ∧ (∀ a, u.getMem a = base.getMem a) ∧ UsFrame s0 u

theorem us_zq_iter (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hla : LimbsAt base ls)
    (k : Nat) (hk : k < 38) (u : MachineState) (hpc : u.pc = pcU 109) (hinv : ZqInv s0 base ls k u) :
    ∃ v, Steps verifyImage u 5 5 v ∧ v.pc = (if k + 1 = 38 then pcU 114 else pcU 109) ∧
      ZqInv s0 base ls (k + 1) v ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  obtain ⟨h5, h6, h7, hmb, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 109 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact limbA_valid (i := k) (by omega))
  have hst2 := symRun_reloc usS110 usI110 (CodeAt.sub codeAt_us 110 4 (by decide)) u1 hpc1 trivial
  set v := usS110.res.st.toState u1 (usS110.res.pc.eval u1 + (pcU 110 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x6, .x7] u1 v := SymState.regsPreserved usP110 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM110 u1 _
  have hk1bv : BitVec.ofNat 64 (38 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (38 - (k + 1)) := by
    rw [show 38 - k = (38 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hlimb : (u.getWord32 (limbA k)).toNat = ls.getD k 0 := by
    rw [getWord32_congr hmb]; exact hla k (by unfold N_LIMBS; omega)
  refine ⟨v, Steps.of_eq (hs1.trans hst2) rfl rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, RegsPreserved.sigCat hr1 hr2 |>.mono
    (by decide)⟩
  · simp only [hv, SymState.toState_pc, usS110.res, E.eval, CmpOp.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
    by_cases h0 : k + 1 = 38
    · rw [if_pos h0, show 38 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (38 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS110.res, RegFile.get, E.eval, BinOp.eval, hr1 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS110.res, RegFile.get, E.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS110.res, RegFile.get, E.eval, BinOp.eval, hr1 .x7 (by decide), hx28]
    rw [BitVec.or_eq_zero_iff, h7, h5]
    have hz : ((u.getWord32 (BitVec.ofNat 64 (0x4800 + 4 * k))).zeroExtend 64 = 0#64) ↔ ls.getD k 0 = 0 := by
      rw [← hlimb]; constructor
      · intro h; have := congrArg BitVec.toNat h
        change (BitVec.setWidth 64 _).toNat = _ at this
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num))] at this
        simpa [limbA] using this
      · intro h; apply BitVec.eq_of_toNat_eq
        change (BitVec.setWidth 64 _).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num))]
        simpa [limbA] using h
    rw [hz]
    constructor
    · rintro ⟨ha, hb⟩ i hi; by_cases hik : i = k
      · subst hik; exact hb
      · exact ha i (by omega)
    · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  · intro a; rw [hm2, hm1, hmb]
  · exact (hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)).step hsp
      (c := [.x5, .x6, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_zq_loop (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hla : LimbsAt base ls) :
    ∀ m k, k + m = 38 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 109 → ZqInv s0 base ls k u →
      ∃ v, Steps verifyImage u (5 * m) (5 * m) v ∧ v.pc = pcU 114 ∧ ZqInv s0 base ls 38 v ∧
        RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  intro m
  induction m with
  | zero => intro _ h; omega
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
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2, hr1.trans hr2 (fun _ h => h) (fun _ h => h)⟩

theorem us_zq (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (u : MachineState) (hpc : u.pc = pcU 105) (hla : LimbsAt u ls) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 195 195 v ∧ v.pc = (if FracCodec.ofLimbs ls = 0 then pcU 115 else pcU 160) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS105 usI105 (CodeAt.sub codeAt_us 105 4 (by decide)) u hpc trivial
  set u0 := usS105.res.st.toState u (usS105.res.pc.eval u + (pcU 105 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP105 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM105 u _
  have hu0pc : u0.pc = pcU 109 := by simp only [hu0, SymState.toState_pc, usS105.res, E.eval]; decide
  have hinv0 : ZqInv s0 u ls 0 u0 := by
    refine ⟨?_, ?_, ?_, hm0, hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS105.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS105.res, RegFile.get, E.eval] <;> try rfl
    · have hx7 : u0.getReg .x7 = 0#64 := by
        simp only [hu0, SymState.toState_getReg, usS105.res, RegFile.get, E.eval] <;> try rfl
      rw [hx7]; exact ⟨fun _ i hi => by omega, fun _ => rfl⟩
  obtain ⟨u1, hs1, hpc1, ⟨_, _, h7, hmb, hfr1⟩, hr1⟩ := us_zq_loop s0 u hsp ls hla 38 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS114 usI114 (CodeAt.sub codeAt_us 114 1 (by decide)) u1 hpc1 trivial
  set v := usS114.res.st.toState u1 (usS114.res.pc.eval u1 + (pcU 114 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [] u1 v := SymState.regsPreserved usP114 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM114 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, fun a => (hm2 a).trans (hmb a),
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide),
    hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  have hz : FracCodec.ofLimbs ls = 0 ↔ u1.getReg .x7 = 0#64 := by
    rw [ofLimbs_eq_zero_iff, h7, hlen]; rfl
  by_cases h0 : FracCodec.ofLimbs ls = 0
  · have hx : u1.getReg .x7 = 0#64 := hz.mp h0
    simp only [hv, SymState.toState_pc, usS114.res, E.eval, CmpOp.eval, hx, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, if_pos h0]; decide
  · have hne : u1.getReg .x7 ≠ 0#64 := fun h => h0 (hz.mpr h)
    simp only [hv, SymState.toState_pc, usS114.res, E.eval, CmpOp.eval, bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
    decide

/-! ### Phase 5: the `181`-node wire walk (`5 + 180 × 64 + 53` steps) -/

/-- Wire node `i` rebuilt from the signature bits and the decoded hi digits (`R` = node `12` is raw). -/
def wireNode (sig : Bytes S_BYTES) (V i : Nat) : Node :=
  if i < 12 then slotOfParts (sig.extractLsb' (wirePos i) 121) (hdig V i)
  else if i = 12 then (sig.extractLsb' 2639 97).setWidth 129
  else if i < 141 then chainOfParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1))
  else if i < 176 then merkleOfParts (sig.extractLsb' (wirePos i) 121) (hdig V (i - 1))
  else carryOfParts (sig.extractLsb' (wirePos i) 105) (hdig V (i - 1))

def WalkInv (s0 : MachineState) (sig : Bytes S_BYTES) (V i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) ∧ u.getReg .x20 = BitVec.ofNat 64 181 ∧
  HidigAt u V 180 ∧ CtrsAt u V ∧ (∀ k < i, NarrAt u k (wireNode sig V k)) ∧ UsFrame s0 u

/-- Registers the walk prefix may clobber. -/
def walkClobPre : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29]

theorem us_walk_pre (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcU 120)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = (if i = 12 then pcU 147 else pcU 126) ∧
      v.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) ∧
      RegsPreserved walkClobPre u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hp1 := wirePos_succ hi
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hw := wireW_ge i
  have hst0 := symRun_reloc usS120 usI120 (CodeAt.sub codeAt_us 120 2 (by decide)) u hpc trivial
  set u0 := usS120.res.st.toState u (usS120.res.pc.eval u + (pcU 120 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP120 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM120 u _
  have hu0pc : u0.pc = pcU 122 := by simp only [hu0, SymState.toState_pc, usS120.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i) := by
    simp only [hu0, SymState.toState_getReg, usS120.res, RegFile.get, E.eval, h18]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hu0, SymState.toState_getReg, usS120.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 122 0xda1ff0ef#32 0x1ffda0#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i) 64 (by norm_num) le_rfl (by omega) hu0a0 hu0a1
  have hst2 := symRun_reloc usS123 usI123 (CodeAt.sub codeAt_us 123 3 (by decide)) u1 hpc1 trivial
  set v := usS123.res.st.toState u1 (usS123.res.pc.eval u1 + (pcU 123 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x14] u1 v := SymState.regsPreserved usP123 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM123 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    (((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide)), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step hsp (c := [.x5, .x14]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS123.res, E.eval, CmpOp.eval, hu1x9]
    by_cases h : i = 12
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 12#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · simp only [hv, SymState.toState_getReg, usS123.res, RegFile.get, E.eval, hx12]

/-- Registers the `R` section may clobber. -/
def walkClobR : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x28, .x29]

theorem us_walk_r (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (u : MachineState) (hpc : u.pc = pcU 147)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 12)) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = pcU 153 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos 12 + 64) 33) ∧ v.getReg .x16 = 0#64 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (12 + 1)) ∧
      RegsPreserved walkClobR u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hw12 : wirePos 12 = 2639 := rfl
  have hst0 := symRun_reloc usS147 usI147 (CodeAt.sub codeAt_us 147 2 (by decide)) u hpc trivial
  set u0 := usS147.res.st.toState u (usS147.res.pc.eval u + (pcU 147 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP147 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM147 u _
  have hu0pc : u0.pc = pcU 149 := by simp only [hu0, SymState.toState_pc, usS147.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 149 0xd35ff0ef#32 0x1ffd34#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) (wirePos 12 + 64) 33
    (by norm_num) (by norm_num) (by omega)
    (by simp only [hu0, SymState.toState_getReg, usS147.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu0, SymState.toState_getReg, usS147.res, RegFile.get, E.eval] <;> try rfl)
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos 12) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc usS150 usI150 (CodeAt.sub codeAt_us 150 3 (by decide)) u1 hpc1 trivial
  set v := usS150.res.st.toState u1 (usS150.res.pc.eval u1 + (pcU 150 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x15, .x16, .x18] u1 v := SymState.regsPreserved usP150 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM150 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step hsp (c := [.x15, .x16, .x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS150.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS150.res, RegFile.get, E.eval, hx12]
  · simp only [hv, SymState.toState_getReg, usS150.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, usS150.res, RegFile.get, E.eval, BinOp.eval, hu1x18]
    rw [show (97#64 : Word) = BitVec.ofNat 64 97 from rfl, bv_ofNat_add, show wirePos 12 + 97 = wirePos (12 + 1) from rfl]

/-- Registers the FRAC-node middle section may clobber (`a4`, `s1`, `s4` are kept). -/
def walkClobMid : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x19, .x21, .x28, .x29]

/-- `kind_nb` + the carried adjustment (`sltiu t2, s1, 176; xori; slli 4; sub`) computes `wireNb s1`. -/
theorem kindNb_eval' (i : Nat) (hi : i < 181) :
    BinOp.eval .sub (BinOp.eval .sub (BinOp.eval .add (BinOp.eval .sltu (BitVec.ofNat 64 i) 141#64) 57#64)
      (BinOp.eval .sltu (BitVec.ofNat 64 i) 13#64))
      (BinOp.eval .sll (BinOp.eval .xor (BinOp.eval .sltu (BitVec.ofNat 64 i) 176#64) 1#64) 4#64) =
      BitVec.ofNat 64 (wireNb i) := by
  rw [kindNb_eval i (by omega)]
  simp only [BinOp.eval]
  rw [show (176#64 : Word) = BitVec.ofNat 64 176 from rfl, bv_ult_ofNat (by omega) (by norm_num), wireNb_eq]
  unfold wireNb0
  by_cases h176 : i < 176
  · by_cases h13 : i < 13
    · simp only [h176, h13, show i < 141 by omega, decide_true, ↓reduceIte]; decide
    · by_cases h141 : i < 141
      · simp only [h176, h13, h141, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]; decide
      · simp only [h176, h13, h141, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]; decide
  · simp only [h176, show ¬ i < 13 by omega, show ¬ i < 141 by omega, decide_false, ↓reduceIte,
      Bool.false_eq_true]; decide

theorem us_walk_lo (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 181) (hR : i ≠ 12) (u : MachineState) (hpc : u.pc = pcU 126)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i)) (hhd : HidigAt u V 180) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 36 36 v ∧ v.pc = pcU 153 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) |||
        (BitVec.ofNat 64 (hdig V (hcount i)) <<< wireNb i) ∧
      v.getReg .x16 = BitVec.ofNat 64 (hdig V (hcount i)) >>> (64 - wireNb i) ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      v.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) ∧
      RegsPreserved walkClobMid u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hnb := wireNb_cases i
  have hw : wirePos (i + 1) = wirePos i + wireNb i + 64 := by
    rw [wirePos_succ hi]; unfold wireW; rw [if_neg hR]; omega
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hhc : hcount i < 180 := by unfold hcount; split_ifs <;> omega
  have hst0 := symRun_reloc usS126 usI126 (CodeAt.sub codeAt_us 126 10 (by decide)) u hpc trivial
  set u0 := usS126.res.st.toState u (usS126.res.pc.eval u + (pcU 126 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x21] u u0 := SymState.regsPreserved usP126 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM126 u _
  have hu0pc : u0.pc = pcU 136 := by simp only [hu0, SymState.toState_pc, usS126.res, E.eval]; decide
  have hu0x21 : u0.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS126.res, RegFile.get, E.eval, h9]; exact kindNb_eval' i hi
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS126.res, RegFile.get, E.eval, h9]; exact kindNb_eval' i hi
  have hu0x10 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i + 64) := by
    simp only [hu0, SymState.toState_getReg, usS126.res, RegFile.get, E.eval, BinOp.eval, h18]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 136 0xd69ff0ef#32 0x1ffd68#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x21]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireNb i) (by omega) (by omega) (by omega) hu0x10 hu0x11
  have hu1x19 : u1.getReg .x19 = hidigA (hcount i) := by rw [hr1 .x19 (by decide), hr0 .x19 (by decide), h19]; rfl
  obtain ⟨u2, hs2, hpc2, hx5, hr2, hm2⟩ := step_lbu codeAt_us 137 0x0009c283#32 (rd := .x5) (rs := .x19) rfl rfl
    (by decide) u1 hpc1 (by
      rw [hu1x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega)
        (by omega))
  have hd : u2.getReg .x5 = BitVec.ofNat 64 (hdig V (hcount i)) := by
    rw [hx5, hu1x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
      bv_ofNat_toNat_of_lt (lt_trans (hdig_lt141 _ _) (by norm_num)), getByte_congr hm1, getByte_congr hm0]
    exact hhd (hcount i) hhc
  have hst3 := symRun_reloc usS138 usI138 (CodeAt.sub codeAt_us 138 9 (by decide)) u2 hpc2 trivial
  set v := usS138.res.st.toState u2 (usS138.res.pc.eval u2 + (pcU 138 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x6, .x7, .x15, .x16, .x18, .x19] u2 v := SymState.regsPreserved usP138 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM138 u2 _
  have hu2x21 : u2.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
    rw [hr2 .x21 (by decide), hr1 .x21 (by decide), hu0x21]
  have hu2x12 : u2.getReg .x12 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) := by
    rw [hr2 .x12 (by decide), hx12]
  have hsh : (BitVec.ofNat 64 (wireNb i)).toNat % 64 = wireNb i := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb i) = BitVec.ofNat 64 (64 - wireNb i) := by
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
  have hsh2 : (BitVec.ofNat 64 (64 - wireNb i)).toNat % 64 = 64 - wireNb i := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    (((RegsPreserved.sigCat hr0 hr1).sigCat hr2).sigCat hr3).mono (by decide),
    fun a => (((hm3 a).trans (hm2 a)).trans (hm1 a)).trans (hm0 a),
    (hfr1.step hsp (c := [.x5]) (by decide) (by decide) hr2 (fun a _ => hm2 a)).step hsp
      (c := [.x6, .x7, .x15, .x16, .x18, .x19]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, usS138.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS138.res, RegFile.get, E.eval, BinOp.eval, hu2x12, hd, hu2x21, hsh]
  · simp only [hv, SymState.toState_getReg, usS138.res, RegFile.get, E.eval, BinOp.eval, hd, hu2x21, hsub, hsh2]
  · simp only [hv, SymState.toState_getReg, usS138.res, RegFile.get, E.eval, BinOp.eval, hu2x21]
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw]
  · simp only [hv, SymState.toState_getReg, usS138.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr2 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hcount_succ hR, Nat.add_assoc]

theorem us_walk_join (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (V i : Nat)
    (hi : i < 181) (u : MachineState) (hpc : u.pc = pcU 153) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1))) (h20 : u.getReg .x20 = BitVec.ofNat 64 181)
    (hhd : HidigAt u V 180) (hct : CtrsAt u V) (hn : ∀ k < i, NarrAt u k (wireNode sig V k)) (hfr : UsFrame s0 u)
    (h14 : u.getReg .x14 = nodeLo0 (wireNode sig V i)) (h15 : u.getReg .x15 = nodeLo1 (wireNode sig V i))
    (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (wireNode sig V i))) :
    ∃ v, Steps verifyImage u 11 11 v ∧ v.pc = (if i + 1 < 181 then pcU 120 else pcU 157) ∧
      WalkInv s0 sig V (i + 1) v := by
  have hst0 := symRun_reloc usS153 usI153 (CodeAt.sub codeAt_us 153 1 (by decide)) u hpc trivial
  set u0 := usS153.res.st.toState u (usS153.res.pc.eval u + (pcU 153 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP153 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM153 u _
  have hu0pc : u0.pc = pcU 154 := by simp only [hu0, SymState.toState_pc, usS153.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hnar, hoth, hr1, hm1, hfr1⟩ := us_call_wsn s0 hsp 154 0xa99ff0ef#32 0x1ffa98#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, usS153.res, RegFile.get, E.eval, h9]) (wireNode sig V i)
    (by rw [hr0 .x14 (by decide), h14]) (by rw [hr0 .x15 (by decide), h15]) (by rw [hr0 .x16 (by decide), h16])
  have hst2 := symRun_reloc usS155 usI155 (CodeAt.sub codeAt_us 155 2 (by decide)) u1 hpc1 trivial
  set v := usS155.res.st.toState u1 (usS155.res.pc.eval u1 + (pcU 155 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved usP155 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM155 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1x20 : u1.getReg .x20 = BitVec.ofNat 64 181 := by rw [hr1 .x20 (by decide), hr0 .x20 (by decide), h20]
  have hfar : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x46a0 ≤ a.toNat) → v.getMem a = u.getMem a := by
    intro a ha; rw [hm2, hm1 a (by omega), hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS155.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hu1x20]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 181
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS155.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  · rw [hr2 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]
  · rw [hr2 .x20 (by decide), hu1x20]
  · intro j hj
    unfold MachineState.getByte
    rw [hfar _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
    exact hhd j hj
  · intro l hl; rw [hfar _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · intro k hk
    have hnv : ∀ j nd, NarrAt u1 j nd → NarrAt v j nd := fun j nd ⟨e0, e8, e16⟩ =>
      ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩
    by_cases hki : k = i
    · subst hki; exact hnv _ _ hnar
    · refine hnv _ _ (hoth k _ (by unfold N_NARR; omega) hki ?_)
      obtain ⟨e0, e8, e16⟩ := hn k (by omega)
      exact ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  · exact hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

/-- Steps of walk iteration `i` (`53` for `R`, `64` otherwise). -/
def wcost (i : Nat) : Nat := if i = 12 then 53 else 68

theorem us_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcU 120)
    (hinv : WalkInv s0 sig V i u) :
    ∃ v, Steps verifyImage u (wcost i) (wcost i) v ∧ v.pc = (if i + 1 < 181 then pcU 120 else pcU 157) ∧
      WalkInv s0 sig V (i + 1) v := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, h14, hr1, hm1, hfr1⟩ := us_walk_pre s0 hsp sig hsig i hi u hpc h9 h18 hfr
  have hnarr1 : ∀ k < i, NarrAt u1 k (wireNode sig V k) := fun k hk =>
    let ⟨e0, e8, e16⟩ := hn k hk; ⟨by rw [hm1, e0], by rw [hm1, e8], by rw [hm1, e16]⟩
  by_cases hR : i = 12
  · subst hR
    rw [if_pos rfl] at hpc1
    obtain ⟨u2, hs2, hpc2, h15, h16, h18', hr2, hm2, hfr2⟩ := us_walk_r s0 hsp sig hsig u1 hpc1
      (by rw [hr1 .x18 (by decide), h18]) hfr1
    have hnode : wireNode sig V 12 = (sig.extractLsb' (wirePos 12) 97).setWidth 129 := by
      unfold wireNode wirePos; simp
    obtain ⟨r0, r1, r2⟩ := rNode_regs sig (wirePos 12)
    obtain ⟨v, hs3, hpc3, hinv⟩ := us_walk_join s0 hsp sig V 12 hi u2 hpc2
      (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), h9]) h18'
      (by rw [hr2 .x19 (by decide), hr1 .x19 (by decide), h19, show hcount (12 + 1) = hcount 12 from rfl])
      (by rw [hr2 .x20 (by decide), hr1 .x20 (by decide), h20])
      (fun j hj => by unfold MachineState.getByte; rw [hm2, hm1]; exact hhd j hj)
      (fun l hl => by rw [hm2, hm1]; exact hct l hl)
      (fun k hk => let ⟨e0, e8, e16⟩ := hnarr1 k hk; ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩) hfr2
      (by rw [hr2 .x14 (by decide), h14, hnode, r0]) (by rw [h15, hnode, r1]) (by rw [h16, hnode, r2])
    exact ⟨v, Steps.of_eq ((hs1.trans hs2).trans hs3) (by simp [wcost]) (by simp [wcost]), hpc3, hinv⟩
  · rw [if_neg hR] at hpc1
    obtain ⟨u2, hs2, hpc2, h15, h16, h18', h19', hr2, hm2, hfr2⟩ := us_walk_lo s0 hsp sig hsig V i hi hR u1
      hpc1 (by rw [hr1 .x9 (by decide), h9]) (by rw [hr1 .x18 (by decide), h18])
      (by rw [hr1 .x19 (by decide), h19]) (fun j hj => by unfold MachineState.getByte; rw [hm1]; exact hhd j hj) hfr1
    have hregs : u2.getReg .x14 = nodeLo0 (wireNode sig V i) ∧ u2.getReg .x15 = nodeLo1 (wireNode sig V i) ∧
        u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (wireNode sig V i)) := by
      by_cases h12 : i < 12
      · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 121) (hdig V i) := by
          unfold wireNode; rw [if_pos h12]
        have hnb : wireNb i = 57 := by unfold wireNb; rw [if_pos (by omega)]
        have hc : hcount i = i := by unfold hcount; rw [if_pos (by omega)]
        obtain ⟨r0, r1, r2⟩ := node121_regs sig (wirePos i) (hdig V i) (lt_trans (hdig_lt141 _ _) (by norm_num))
        rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
      · by_cases h141 : i < 141
        · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1)) := by
            unfold wireNode; rw [if_neg h12, if_neg hR, if_pos h141]
          have hnb : wireNb i = 58 := by unfold wireNb; rw [if_neg (by omega), if_pos h141]
          have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
          have hd : hdig V (i - 1) < 128 := by
            have := hdig_lt V (i - 1); unfold hiRad at this; rw [if_neg (by omega), if_pos (by omega)] at this; omega
          obtain ⟨r0, r1, r2⟩ := node122_regs sig (wirePos i) (hdig V (i - 1)) hd
          rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
        · by_cases h176 : i < 176
          · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 121) (hdig V (i - 1)) := by
              unfold wireNode; rw [if_neg h12, if_neg hR, if_neg h141, if_pos h176]
            have hnb : wireNb i = 57 := by unfold wireNb; rw [if_neg (by omega), if_neg h141, if_pos h176]
            have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
            obtain ⟨r0, r1, r2⟩ :=
              node121_regs sig (wirePos i) (hdig V (i - 1)) (lt_trans (hdig_lt141 _ _) (by norm_num))
            rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
          · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 105) (hdig V (i - 1)) := by
              unfold wireNode; rw [if_neg h12, if_neg hR, if_neg h141, if_neg h176]
            have hnb : wireNb i = 41 := by unfold wireNb; rw [if_neg (by omega), if_neg h141, if_neg h176]
            have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
            obtain ⟨r0, r1, r2⟩ :=
              node105_regs sig (wirePos i) (hdig V (i - 1)) (lt_trans (hdig_lt141 _ _) (by norm_num))
            rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨v, hs3, hpc3, hinv⟩ := us_walk_join s0 hsp sig V i hi u2 hpc2
      (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), h9]) h18' h19'
      (by rw [hr2 .x20 (by decide), hr1 .x20 (by decide), h20])
      (fun j hj => by unfold MachineState.getByte; rw [hm2, hm1]; exact hhd j hj)
      (fun l hl => by rw [hm2, hm1]; exact hct l hl)
      (fun k hk => let ⟨e0, e8, e16⟩ := hnarr1 k hk; ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩) hfr2
      hregs.1 hregs.2.1 hregs.2.2
    exact ⟨v, Steps.of_eq ((hs1.trans hs2).trans hs3) (by simp [wcost, hR]) (by simp [wcost, hR]), hpc3, hinv⟩

def wsum : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => wcost k + wsum (k + 1) m

theorem us_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) :
    ∀ m i, i + m = 181 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 120 → WalkInv s0 sig V i u →
      ∃ v, Steps verifyImage u (wsum i m) (wsum i m) v ∧ v.pc = pcU 157 ∧ WalkInv s0 sig V 181 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_walk_iter s0 hsp sig hsig V i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 181 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [wsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxRecDepth 100000 in
theorem wsum_walk : wsum 0 181 = 12293 := by decide +kernel

theorem us_walk (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (V : Nat) (u : MachineState) (hpc : u.pc = pcU 115) (hhd : HidigAt u V 180) (hct : CtrsAt u V)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 12298 12298 v ∧ v.pc = pcU 157 ∧ (∀ k < 181, NarrAt v k (wireNode sig V k)) ∧
      CtrsAt v V ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS115 usI115 (CodeAt.sub codeAt_us 115 5 (by decide)) u hpc trivial
  set u0 := usS115.res.st.toState u (usS115.res.pc.eval u + (pcU 115 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18, .x19, .x20] u u0 := SymState.regsPreserved usP115 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM115 u _
  have hu0pc : u0.pc = pcU 120 := by simp only [hu0, SymState.toState_pc, usS115.res, E.eval]; decide
  have hinv0 : WalkInv s0 sig V 0 u0 := by
    refine ⟨?_, ?_, ?_, ?_, fun j hj => by unfold MachineState.getByte; rw [hm0]; exact hhd j hj,
      fun l hl => by rw [hm0]; exact hct l hl, fun k hk => by omega,
      hfr.step hsp (c := [.x9, .x18, .x19, .x20]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS115.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS115.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS115.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS115.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, ⟨_, _, _, _, _, hct1, hn1, hfr1⟩⟩ :=
    us_walk_loop s0 hsp sig hsig V 181 0 rfl (by norm_num) u0 hu0pc hinv0
  rw [wsum_walk] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hn1, hct1, hfr1⟩

/-! ### Phase 6: `swap_carried_narr` (wire order → canonical `NARR` order) -/

theorem carryNarrSwap_moved {i : Nat} (h : carryNarrSwap i ≠ i) : 144 ≤ i ∧ i ≤ 180 := by
  by_contra hc
  apply h
  simp [carryNarrSwap, swapPair, show i ≠ 144 by omega, show i ≠ 176 by omega, show i ≠ 153 by omega,
    show i ≠ 177 by omega, show i ≠ 162 by omega, show i ≠ 178 by omega, show i ≠ 172 by omega,
    show i ≠ 179 by omega, show i ≠ 173 by omega, show i ≠ 180 by omega]

theorem us_swap (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 157)
    (hfr : UsFrame s0 u) :
    ∃ v k c, Steps verifyImage u (1 + k) (1 + c) v ∧ k ≤ 110 ∧ c ≤ 110 ∧ v.pc = pcU 158 ∧
      (∀ i k, i < N_NARR → (k = 0 ∨ k = 8 ∨ k = 16) →
        v.getMem (narrW i k) = u.getMem (narrW (carryNarrSwap i) k)) ∧
      (∀ a : Word, a.toNat < 0x3000 → v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_us 157 0x01c000ef#32 0x00001c#21 rfl rfl
    AutoLayout.VR_PC_swap_carried_narr (by decide) u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have h16 := spU_toNat hsp
  have hsp0 : (v0.getReg .x2).toNat = (s0.getReg .x2).toNat - 16 := by rw [hfr0.sp, h16]
  have hal := hsp.1
  have hlo := hsp.2.1
  have hhi := hsp.2.2
  obtain ⟨v, k, c, hs1, hk, hc, hpc1, hnarr, hmem, hr1⟩ := swapCarriedNarr_spec codeAt_swapCarriedNarr_verify
    codeAt_swapNarrPair_after_verify (by decide) v0 hpc0 (by rw [hsp0]; omega) (by rw [hsp0]; omega)
    (by rw [hsp0]; omega)
  have hnotnarr : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x46a0 ≤ a.toNat) →
      ∀ i k, (k = 0 ∨ k = 8 ∨ k = 16) → carryNarrSwap i ≠ i → a ≠ narrW i k := by
    intro a ha i k hk hi he
    obtain ⟨h1, h2⟩ := carryNarrSwap_moved hi
    have := congrArg BitVec.toNat he
    rw [narrW_toNat (by unfold N_NARR; omega) (by omega)] at this; omega
  refine ⟨v, k, c, hs0.trans hs1, hk.le, hc.le, by rw [hpc1, hra0, pcU_even (by omega)], ?_, ?_, ?_⟩
  · intro i k hi hk; rw [hnarr i k hi hk, hm0]
  · intro a ha
    rw [hmem a (Or.inl (by rw [hsp0]; omega)) (hnotnarr a (Or.inl ha)), hm0]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr1 .x2 (by decide)]; exact hfr0.sp
    · rw [hmem _ (Or.inr (le_of_eq (by rw [hfr0.sp]))) (hnotnarr _ (Or.inr (by rw [h16]; omega))), hfr0.ra]
    · exact hfr0.regs.trans hr1 (fun _ h => h) (by decide)
    · intro a ha
      have hst := ha ((s0.getReg .x2).toNat - 32, (s0.getReg .x2).toNat) (by simp [usMem])
      have hnr := ha (0x3000, 0x46a0) (by simp [usMem, usRegions])
      dsimp only at hst hnr
      rw [hmem a (by rw [hsp0]; omega) (hnotnarr a hnr), hfr0.mem a ha]

/-! ### Epilogues -/

theorem spU_add16 (s0 : MachineState) : spU s0 + 16#64 = s0.getReg .x2 := by
  unfold spU; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `unpack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def unpackSigClob : List Reg :=
  [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

theorem us_epi (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hfr : UsFrame s0 u)
    {start len : Nat} {fuel : Nat} {r : Result} (hrun : symRun {} ((usLit.drop start).take len) 0x1000#64 fuel = some r)
    (hind : allPcIndep ((usLit.drop start).take len) = true) (hlen : start + len ≤ usLit.length)
    (hpc : u.pc = pcU start) (hpcr : r.pc.eval u + (pcU start - 0x1000#64) = pcU 163)
    (hobl : r.obligs u ↔ accessValid (u.getReg .x2) 8 = true)
    (hx1 : (r.st.toState u (pcU 163)).getReg .x1 = u.getMem (u.getReg .x2))
    (hx2 : (r.st.toState u (pcU 163)).getReg .x2 = u.getReg .x2 + 16#64)
    (hpres : regFilePreserved [.x1, .x2, .x10] r.st.regs = true) (hmem : r.st.mem = []) :
    ∃ v, Steps verifyImage u (r.steps + 1) (r.cycles + 1) v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      v.getReg .x10 = (r.st.toState u (pcU 163)).getReg .x10 ∧ v.getReg .x1 = s0.getReg .x1 ∧
      v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have h16 := spU_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hob : r.obligs u := hobl.mpr (by
    rw [hfr.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega))
  have hst := symRun_reloc hrun hind (CodeAt.sub codeAt_us start len hlen) u hpc hob
  rw [hpcr] at hst
  set w := r.st.toState u (pcU 163) with hw
  have hret := Steps.of_ret codeAt_us 163 rfl w (by rw [hw, SymState.toState_pc])
  have hr : RegsPreserved [.x1, .x2, .x10] u w := SymState.regsPreserved hpres u _
  have hm : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil hmem u _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by rw [hx1, hfr.sp, hfr.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by rw [hx2, hfr.sp, spU_add16]
  refine ⟨_, hst.trans hret, ?_, by rw [MachineState.getReg_setPC], by rw [MachineState.getReg_setPC, hw1],
    by rw [MachineState.getReg_setPC, hw2], fun q hq => by rw [MachineState.getReg_setPC]; exact (hr q (fun h => hq
      (by simp at h; rcases h with rfl | rfl | rfl <;> decide))).trans (hfr.regs q hq),
    fun a => by rw [MachineState.getMem_setPC, hm]⟩
  change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]

theorem us_ret_ok (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 158)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 5 5 v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧ v.getReg .x10 = 0#64 ∧
      v.getReg .x1 = s0.getReg .x1 ∧ v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧
      (∀ a, v.getMem a = u.getMem a) := by
  have hst0 := symRun_reloc usS158 usI158 (CodeAt.sub codeAt_us 158 2 (by decide)) u hpc trivial
  set u0 := usS158.res.st.toState u (usS158.res.pc.eval u + (pcU 158 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP158 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM158 u _
  have hu0pc : u0.pc = pcU 161 := by simp only [hu0, SymState.toState_pc, usS158.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u0 hfr0 usS161 usI161 (by decide) hu0pc
    (by simp only [usS161.res, E.eval]; decide)
    (by simp only [Result.obligs, usS161.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS161.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS161.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
    (by decide) usM161
  refine ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, ?_, hx1, hx2, hr1, fun a => (hm1 a).trans (hm0 a)⟩
  rw [hx10]; simp only [SymState.toState_getReg, usS161.res, RegFile.get, E.eval]
  simp only [hu0, SymState.toState_getReg, usS158.res, RegFile.get, E.eval] <;> try rfl

theorem us_ret_fail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 160)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 4 4 v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧ v.getReg .x10 = 1#64 ∧
      v.getReg .x1 = s0.getReg .x1 ∧ v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧
      (∀ a, v.getMem a = u.getMem a) := by
  obtain ⟨v, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u hfr usS160 usI160 (by decide) hpc
    (by simp only [usS160.res, E.eval]; decide)
    (by simp only [Result.obligs, usS160.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS160.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS160.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
    (by decide) usM160
  refine ⟨v, Steps.of_eq hs1 rfl rfl, hpc1, ?_, hx1, hx2, hr1, hm1⟩
  rw [hx10]; simp only [SymState.toState_getReg, usS160.res, RegFile.get, E.eval] <;> try rfl

/-! ### `decodeSig` bridge -/

theorem extract0_toNat (sig : Bytes S_BYTES) : (sig.extractLsb' 0 1187).toNat = sig.toNat % 2 ^ 1187 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem decodeSig_big {sig : Bytes S_BYTES} (h : smallRadices.prod ≤ sig.toNat % 2 ^ 1187) :
    decodeSig sig = none := by
  unfold decodeSig; rw [extract0_toNat, FracCodec.decodeChecked_eq_none.mpr h]

/-- A successful decode is exactly what `unpack_sig`'s walk computes: `SMALL` canonical, wire node `i`
    (`NARR[carryNarrSwap i]` of the parsed signature) is `wireNode`, and the counters are the low `SMALL` digits. -/
theorem decodeSig_wire {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.toNat % 2 ^ 1187 < smallRadices.prod ∧
    (∀ i < 181, wireNodeOf p i = wireNode sig (sig.toNat % 2 ^ 1187) i) ∧
    (∀ l : Fin D_LAYERS, p.ctrsHt l = ((sig.toNat % 2 ^ 1187) / ctrProd l.val) % htMaxCtr l.val) := by
  obtain ⟨ds, hds, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  rw [extract0_toNat] at hds
  set V := sig.toNat % 2 ^ 1187 with hV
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
      have e : wireNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by
        rw [wireNodeOf_lo p (by omega)]; unfold narrNodeOf; rw [dif_pos h12]
      rw [e, hs1]
      show slotOfParts (sig.extractLsb' (1187 + 121 * i) 121) ((FracCodec.decode smallRadices V).getD (4 + i) 0) = _
      rw [decode_small_hi V (by omega)]
      unfold wirePos; rw [if_pos (by omega)]
    · by_cases hR : i = 12
      · subst hR
        rw [if_neg h12, if_pos rfl, wireNodeOf_lo p (by omega),
          show narrNodeOf p 12 = p.r.setWidth 129 from narrNodeOf_R p, hr]
      · rw [if_neg h12, if_neg hR]
        by_cases h141 : i < 141
        · rw [if_pos h141]
          have hw : wirePos i = 2736 + 122 * (i - 13) := by unfold wirePos; rw [if_neg (by omega), if_pos h141]
          have e : wireNodeOf p i = p.chains ⟨i - 13, by unfold CHAIN_SLOTS; omega⟩ := by
            rw [wireNodeOf_lo p h141]; unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_pos h141]
          rw [e, hch]
          show chainOfParts (sig.extractLsb' (2736 + 122 * (i - 13)) 122)
            ((FracCodec.decode smallRadices V).getD (16 + (i - 13)) 0) = _
          rw [show 16 + (i - 13) = 4 + (i - 1) by omega, decode_small_hi V (by omega), hw]
        · rw [if_neg h141]
          have hs : carrySwapIdx (carrySwapFin ⟨i - 141, by unfold MERKLE_SLOTS; omega⟩).val = i - 141 :=
            carrySwapIdx_invol (i - 141)
          rw [wireNodeOf_merkle p (by omega) hi, hmk]
          simp only [hs]
          by_cases h176 : i < 176
          · rw [if_pos h176, if_pos (show i - 141 < 35 by omega)]
            have hw : wirePos i = 18352 + 121 * (i - 141) := by
              unfold wirePos; rw [if_neg (by omega), if_neg h141, if_pos (by omega)]
            rw [show 144 + (i - 141) = 4 + (i - 1) by omega, decode_small_hi V (by omega), hw]
          · rw [if_neg h176, if_neg (show ¬ i - 141 < 35 by omega)]
            have hw : wirePos i = 22587 + 105 * (i - 176) := by unfold wirePos; split_ifs <;> omega
            rw [show 144 + (i - 141) = 4 + (i - 1) by omega, decode_small_hi V (by omega), hw,
              show i - 141 - 35 = i - 176 by omega]
  · intro l
    rw [hc l, decode_small_lo V (by have := l.isLt; unfold D_LAYERS at this; omega)]

/-! ### `unpack_sig` ↔ `decodeSig` -/

/-- Step / cycle bounds of `unpack_sig`: accept path `31,248 + k / 43,500 + c` with `swap_carried_narr`'s
    `k, c ≤ 110`; reject path (`SMALL ≥ ∏`) `18,948 / 31,200`. -/
def US_STEPS : Nat := 31358
def US_CYCLES : Nat := 43610

set_option maxHeartbeats 400000 in
/-- **`unpack_sig` spec** (verify image, called with `ra` and an `SpOK` stack): with the signature bits at
    `SIG = 80` and `HT_PARAMS` initialised, `unpack_sig` returns to `ra` with `a0 = 1` iff `decodeSig sig = none`;
    on `decodeSig sig = some p` it returns `a0 = 0`, `NarrSigAt t p` and `CTRS[1 + l] = p.ctrsHt l`, within
    `US_STEPS` steps / `US_CYCLES` cycles. Only `usMem sp` (`CTRS[1..4]`, `NARR`, `LIMBS`/`HIDIG`, its
    `32`-byte stack area) and `unpackSigClob` change. -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → t.getReg .x10 = 0#64 ∧ NarrSigAt t p ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) := by
  set V := sig.toNat % 2 ^ 1187 with hV
  have hregs : ∀ v : MachineState, v.getReg .x1 = s.getReg .x1 → v.getReg .x2 = s.getReg .x2 →
      RegsPreserved usClob s v → RegsPreserved unpackSigClob s v := by
    intro v h1 h2 hr r hr'
    by_cases e1 : r = .x1
    · subst e1; exact h1
    · by_cases e2 : r = .x2
      · subst e2; exact h2
      · exact hr r (by simp only [usClob, unpackSigClob, List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
                       tauto)
  have hmemF : ∀ u v : MachineState, UsFrame s u → (∀ a, v.getMem a = u.getMem a) →
      MemEqOutside (usMem (s.getReg .x2)) s v := fun u v hf hm a ha => (hm a).trans (hf.mem a ha)
  obtain ⟨t0, hs0, hpc0, hfr0⟩ := us_p0 s (by rw [hpc]; decide) hsp
  obtain ⟨t1, hs1, hpc1, h9, hl1, hfr1⟩ := us_p1 s hsp sig hsig t0 hpc0 hfr0
  have hV1187 : V < 2 ^ 1187 := Nat.mod_lt _ (by positivity)
  have hinv2 : CtrInv s V 0 t1 := by
    refine ⟨h9, ⟨limbsOfNat 38 V, limbsOfNat_length 38 V, limbsOfNat_ok 38 V, hl1, ?_⟩, fun k hk => by omega,
      hfr1⟩
    rw [limbsOfNat_ofLimbs, Nat.mod_eq_of_lt (lt_trans hV1187 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]
    simp [ctrProd]
  obtain ⟨t2, hs2, hpc2, hinv2'⟩ := us_ctr_loop s hsp ht V 4 0 rfl (by norm_num) t1 hpc1 hinv2
  obtain ⟨t5, hs5, hpc5, ⟨ls5, hlen5, hok5, hla5, hval5⟩, hhd5, hct5, hfr5⟩ :=
    us_chunks s hsp V t2 hpc2 hinv2'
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
      (fun j hj => by rw [getByte_congr hm6]; exact hhd5 j hj) (fun l hl => by rw [hm6]; exact hct5 l hl) hfr6
    obtain ⟨t7', k7, c7, hs7', hk7, hc7, hpc7', hnw, hlo7, hfr7'⟩ := us_swap s hsp t7 hpc7 hfr7
    obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_ok s hsp t7' hpc7' hfr7'
    have hlt := hzero.mp hz
    have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs7 |>.trans hs7' |>.trans hs8
    refine ⟨t, _, _, hall, by unfold US_STEPS; omega, by unfold US_CYCLES; omega, hpc8, hregs t hx1 hx2 hr8,
      hmemF t7' t hfr7' hm8, ?_, ?_⟩
    · intro hnone
      exfalso
      unfold decodeSig at hnone
      rw [extract0_toNat, ← hV] at hnone
      cases hd : FracCodec.decodeChecked smallRadices V with
      | none => have := FracCodec.decodeChecked_eq_none.mp hd; omega
      | some ds => rw [hd] at hnone; simp at hnone
    · intro p hp
      obtain ⟨_, hwire, hctrs⟩ := decodeSig_wire hp
      refine ⟨hx10, fun i hi => ?_, fun l => ?_⟩
      · have hi' : i < 181 := by unfold N_NARR at hi; omega
        have hci := carryNarrSwap_lt hi'
        have e : narrNodeOf p i = wireNode sig V (carryNarrSwap i) := by
          rw [show wireNode sig V (carryNarrSwap i) = wireNodeOf p (carryNarrSwap i) from (hwire _ hci).symm]
          unfold wireNodeOf; rw [carryNarrSwap_invol hi']
        rw [e]
        obtain ⟨e0, e8, e16⟩ := hn7 (carryNarrSwap i) hci
        exact ⟨by rw [hm8, hnw i 0 hi (Or.inl rfl), e0], by rw [hm8, hnw i 8 hi (Or.inr (Or.inl rfl)), e8],
          by rw [hm8, hnw i 16 hi (Or.inr (Or.inr rfl)), e16]⟩
      · have hl : l.val < 4 := by have := l.isLt; unfold D_LAYERS at this; omega
        rw [hm8, hlo7 _ (by rw [ctrW_toNat hl]; omega), hct7 l.val hl, hctrs l]
  · rw [if_neg hz] at hpc6
    obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_fail s hsp t6 hpc6 hfr6
    have hnone : decodeSig sig = none := decodeSig_big (by have := mt hzero.mpr hz; omega)
    have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs8
    refine ⟨t, _, _, hall, by unfold US_STEPS; omega, by unfold US_CYCLES; omega,
      hpc8, hregs t hx1 hx2 hr8, hmemF t6 t hfr6 hm8, fun _ => hx10, ?_⟩
    intro p hp; rw [hnone] at hp; cases hp

/-- `unpackSig_spec` from the loader's byte view of the signature (`SigBytesAt`). -/
theorem unpackSig_spec_bytes (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBytesAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → t.getReg .x10 = 0#64 ∧ NarrSigAt t p ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) :=
  unpackSig_spec s hpc sig (SigBitsAt.of_bytes hsig) ht hsp

end ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
