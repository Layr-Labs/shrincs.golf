import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,874 B` `unpack_sig` ↔ `Scheme.decodeSig` (`SigUnpack.lean`, stage 2: HT carries `U-T`)

`unpackSig_spec`: verify's `unpack_sig` (`126` insns at `VR_PC_unpack_sig` + the appended stubs `vgate`, `vf179`,
`us_ctr2`, `us69t`, `us_seg`; `usLit` = verify words `1039..1409`) rejects the pad bit `22,991`, copies `SMALL`
(`1,182` bits) into the `37` limbs (`36` `SIG` words, limb `36` = `get_bits(1152, 30)`), peels the `4` counters
(`divmod_limbs` by `htMaxCtr l` read from `HT_PARAMS + 64`, stored at `CTRS[1 + l]`) and the `sq` chunk (`176,400`:
the four carried `sq` digits into `HIDIG[171, 172, 173, 170]`), `3` chunks of `150⁴` + `1` digit (`150`), `31`
chunks of `69⁵`, one `69²` chunk and one `69⁵` chunk (`179` `NARR`-ordered hi digits in `HIDIG`), rejects a nonzero
final quotient, and walks the wire nodes into `NARR` (`get_bits` from bit `1182`: `13 × 121 | R 97 | 125 × 122 |
32 × 121 | 4 × 107 | 4 × 121`, + `write_sig_node`): nodes `0..170` (walk loop), the HT-carried nodes `171..174`
(`us_seg`, `lo107 + sq · 2^107`), nodes `175..178` (walk loop) and the `105`-bit gate-carry node `179` (`vf179`,
`NARR[179] = gcSplice w 0`). It returns `a0 = 1` iff `decodeSig sig = none`; otherwise `a0 = 0`,
`NarrSigAt t (gcSpliceSig p 0)` and the counters of `p`.
Exact cost on the accept path: `27,526` steps / `37,906` cycles.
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

/-! ### Code slices and symbolic blocks -/

def usLit : List (BitVec 32) := [0xff010113#32, 0x00113023#32, 0x00006537#32, 0x9cf50513#32, 0x00100593#32, 0xf75ff0ef#32, 0x1c061863#32, 0x05000293#32, 0x00005337#32, 0x80030313#32, 0x02400393#32, 0x0002ee03#32, 0x01c32023#32, 0x00428293#32, 0x00430313#32, 0xfff38393#32, 0xfe0396e3#32, 0x48000513#32, 0x01e00593#32, 0xf3dff0ef#32, 0x00005337#32, 0x89030313#32, 0x00c32023#32, 0x44c0006f#32, 0x00062537#32, 0x51d50513#32, 0xf5dff0ef#32, 0x00349293#32, 0x00001337#32, 0x006282b3#32, 0x34a2bc23#32, 0x00148493#32, 0x00400293#32, 0xfc54cee3#32, 0x000054b7#32, 0x90048493#32, 0x00300913#32, 0x1e2cc537#32, 0x31050513#32, 0xf29ff0ef#32, 0x09600293#32, 0x00400393#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32, 0xfc0918e3#32, 0x09600513#32, 0xef9ff0ef#32, 0x00a48023#32, 0x00148493#32, 0x01f00913#32, 0x5d394537#32, 0x97550513#32, 0xee1ff0ef#32, 0x04500293#32, 0x00500393#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xfff90913#32, 0xfc0918e3#32, 0x4100006f#32, 0xeb1ff0ef#32, 0x00a48023#32, 0x00148493#32, 0x000052b7#32, 0x80028293#32, 0x02500313#32, 0x00000393#32, 0x0002ee03#32, 0x01c3e3b3#32, 0x00428293#32, 0xfff30313#32, 0xfe0318e3#32, 0x0a039263#32, 0x00000493#32, 0x49e00913#32, 0x000059b7#32, 0x90098993#32, 0x0ab00a13#32, 0x00090513#32, 0x04000593#32, 0xe25ff0ef#32, 0x00060713#32, 0x00d00293#32, 0x04548463#32, 0x08b4b293#32, 0x00d4b313#32, 0x03928a93#32, 0x406a8ab3#32, 0x04090513#32, 0x000a8593#32, 0xdfdff0ef#32, 0x0009c283#32, 0x00198993#32, 0x01529333#32, 0x006667b3#32, 0x04000393#32, 0x415383b3#32, 0x0072d833#32, 0x01590933#32, 0x04090913#32, 0x01c0006f#32, 0x04090513#32, 0x02100593#32, 0xdc9ff0ef#32, 0x00060793#32, 0x00000813#32, 0x06190913#32, 0x00048513#32, 0xb2dff0ef#32, 0x00148493#32, 0xf944c0e3#32, 0x3940006f#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x01010113#32, 0x00008067#32, 0x000012b7#32, 0x24028293#32, 0x0002b303#32, 0x01835393#32, 0x0073f393#32, 0x01839593#32, 0x00b34333#32, 0x0062b023#32, 0x0082b303#32, 0x03335593#32, 0x00d31313#32, 0x00d35313#32, 0x0062b423#32, 0x00359593#32, 0x00b3e3b3#32, 0x000042b7#32, 0x6602b303#32, 0x00736333#32, 0x6662b023#32, 0xf54ff06f#32, 0x00090513#32, 0x03000593#32, 0xd39ff0ef#32, 0x01061713#32, 0x03090513#32, 0x03900593#32, 0xd29ff0ef#32, 0x0009c283#32, 0x03929313#32, 0x006667b3#32, 0x0072d813#32, 0x00048513#32, 0xa89ff0ef#32, 0x00000513#32, 0xf6dff06f#32, 0x00719293#32, 0x0005e337#32, 0x006282b3#32, 0x0782b303#32, 0x00531313#32, 0x000033b7#32, 0x00730333#32, 0x00833383#32, 0x02b3de13#32, 0x0702be83#32, 0x03ce8eb3#32, 0x00ce8eb3#32, 0x0602bf03#32, 0xa9eef263#32, 0x41ce8eb3#32, 0x02be9e93#32, 0x01d383b3#32, 0x00733423#32, 0x00018513#32, 0x00068613#32, 0x700000ef#32, 0x000012b7#32, 0x9e4ff06f#32, 0x00008b13#32, 0x01c000ef#32, 0x00000513#32, 0x3ac000ef#32, 0x00100513#32, 0x3a4000ef#32, 0x000b0093#32, 0xf34ff06f#32, 0x0005e2b7#32, 0x014b0337#32, 0x2fb30313#32, 0x00d31313#32, 0xc6b30313#32, 0x00d31313#32, 0xd2130313#32, 0x00c31313#32, 0x0f030313#32, 0x0262b023#32, 0x0a62b023#32, 0x00270337#32, 0xd4d30313#32, 0x00c31313#32, 0x76f30313#32, 0x00e31313#32, 0x34730313#32, 0x0262b423#32, 0x0a62b423#32, 0x04dfb337#32, 0x9af30313#32, 0x00d31313#32, 0xbc330313#32, 0x0262b823#32, 0x0a62b823#32, 0x01a43337#32, 0x5ee30313#32, 0x0262bc23#32, 0x0a62bc23#32, 0x01400313#32, 0x0462bc23#32, 0x0c62bc23#32, 0x00114337#32, 0x0662b023#32, 0x0e62b023#32, 0x0000e337#32, 0x2f330313#32, 0x0662b823#32, 0x0e62b823#32, 0x0ac00313#32, 0x0662bc23#32, 0x01d00313#32, 0x0062b023#32, 0x00022337#32, 0x00830313#32, 0x0062b423#32, 0x0ad00313#32, 0x0e62bc23#32, 0x01500313#32, 0x0862b023#32, 0x00021337#32, 0x00830313#32, 0x0862b423#32, 0x032e3337#32, 0x09f30313#32, 0x00c31313#32, 0x4e930313#32, 0x00c31313#32, 0x8f130313#32, 0x00d31313#32, 0xa3830313#32, 0x1262b023#32, 0x1a62b023#32, 0x0052e337#32, 0x06f30313#32, 0x00d31313#32, 0x49d30313#32, 0x00c31313#32, 0x8e330313#32, 0x1262b423#32, 0x1a62b423#32, 0x0a5c1337#32, 0xde530313#32, 0x00c31313#32, 0x9c830313#32, 0x1262b823#32, 0x1a62b823#32, 0x018b6337#32, 0x18430313#32, 0x1262bc23#32, 0x1a62bc23#32, 0x01500313#32, 0x1462bc23#32, 0x1c62bc23#32, 0x00114337#32, 0x1662b023#32, 0x1e62b023#32, 0x0000d337#32, 0x58a30313#32, 0x1662b823#32, 0x1e62b823#32, 0x0ae00313#32, 0x1662bc23#32, 0x00d00313#32, 0x1062b023#32, 0x00021337#32, 0x80830313#32, 0x1062b423#32, 0x0ab00313#32, 0x1e62bc23#32, 0x00000313#32, 0x1862b023#32, 0x00024337#32, 0x00830313#32, 0x1862b423#32, 0x00008067#32, 0x00000493#32, 0x00449293#32, 0x00003337#32, 0x006282b3#32, 0xc402b503#32, 0xb09ff0ef#32, 0x000012b7#32, 0x009282b3#32, 0x34a2bc23#32, 0x00848493#32, 0x02000293#32, 0xfc54cce3#32, 0x0002b537#32, 0x11050513#32, 0xae5ff0ef#32, 0x00005337#32, 0x9aa30313#32, 0x01400293#32, 0x025573b3#32, 0x007300a3#32, 0x02555533#32, 0x025573b3#32, 0x00730123#32, 0x02555533#32, 0x01500293#32, 0x025573b3#32, 0x007301a3#32, 0x02555533#32, 0x00a30023#32, 0xb6dff06f#32, 0x00001537#32, 0x29950513#32, 0xa9dff0ef#32, 0x04500293#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00a480a3#32, 0x00648493#32, 0x5d394537#32, 0x97550513#32, 0xa79ff0ef#32, 0x04500293#32, 0x00500393#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32, 0xfe0396e3#32, 0xbb1ff06f#32, 0x0b300293#32, 0xcc5488e3#32, 0x00090513#32, 0x04000593#32, 0xa05ff0ef#32, 0x00060713#32, 0x04090513#32, 0x02b00593#32, 0x9f5ff0ef#32, 0x0009c283#32, 0x00198993#32, 0x02b29313#32, 0x006667b3#32, 0x00000813#32, 0x06b90913#32, 0x00048513#32, 0xf4cff0ef#32, 0x00148493#32, 0x0af00293#32, 0xfa54cee3#32, 0x0b300a13#32, 0xb95ff06f#32]

-- `unpack_sig` (`usLit` words `0..125` = verify words `1039..1164`)
def usB0 : List (BitVec 32) := (usLit.drop 0).take 5
shrincs_block usS0 := symRun {} usB0 0x1000#64 9
theorem usI0 : allPcIndep usB0 = true := rfl
theorem usP0 : regFilePreserved [.x2, .x10, .x11] usS0.res.st.regs = true := rfl
def usB6 : List (BitVec 32) := (usLit.drop 6).take 1
shrincs_block usS6 := symRun {} usB6 0x1000#64 5
theorem usI6 : allPcIndep usB6 = true := rfl
theorem usP6 : regFilePreserved [] usS6.res.st.regs = true := rfl
theorem usM6 : usS6.res.st.mem = [] := rfl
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
def usB17 : List (BitVec 32) := (usLit.drop 17).take 2
shrincs_block usS17 := symRun {} usB17 0x1000#64 6
theorem usI17 : allPcIndep usB17 = true := rfl
theorem usP17 : regFilePreserved [.x10, .x11] usS17.res.st.regs = true := rfl
theorem usM17 : usS17.res.st.mem = [] := rfl
def usB20 : List (BitVec 32) := (usLit.drop 20).take 2
shrincs_block usS20 := symRun {} usB20 0x1000#64 6
theorem usI20 : allPcIndep usB20 = true := rfl
theorem usP20 : regFilePreserved [.x6] usS20.res.st.regs = true := rfl
theorem usM20 : usS20.res.st.mem = [] := rfl
def usB23 : List (BitVec 32) := (usLit.drop 23).take 1
shrincs_block usS23 := symRun {} usB23 0x1000#64 5
theorem usI23 : allPcIndep usB23 = true := rfl
theorem usP23 : regFilePreserved [] usS23.res.st.regs = true := rfl
theorem usM23 : usS23.res.st.mem = [] := rfl
def usB34 : List (BitVec 32) := (usLit.drop 34).take 3
shrincs_block usS34 := symRun {} usB34 0x1000#64 7
theorem usI34 : allPcIndep usB34 = true := rfl
theorem usP34 : regFilePreserved [.x9, .x18] usS34.res.st.regs = true := rfl
theorem usM34 : usS34.res.st.mem = [] := rfl
def usB37 : List (BitVec 32) := (usLit.drop 37).take 2
shrincs_block usS37 := symRun {} usB37 0x1000#64 6
theorem usI37 : allPcIndep usB37 = true := rfl
theorem usP37 : regFilePreserved [.x10] usS37.res.st.regs = true := rfl
theorem usM37 : usS37.res.st.mem = [] := rfl
def usB40 : List (BitVec 32) := (usLit.drop 40).take 2
shrincs_block usS40 := symRun {} usB40 0x1000#64 6
theorem usI40 : allPcIndep usB40 = true := rfl
theorem usP40 : regFilePreserved [.x5, .x7] usS40.res.st.regs = true := rfl
theorem usM40 : usS40.res.st.mem = [] := rfl
def usB42 : List (BitVec 32) := (usLit.drop 42).take 1
shrincs_block usS42 := symRun {} usB42 0x1000#64 5
theorem usI42 : allPcIndep usB42 = true := rfl
theorem usP42 : regFilePreserved [.x6] usS42.res.st.regs = true := rfl
theorem usM42 : usS42.res.st.mem = [] := rfl
def usB44 : List (BitVec 32) := (usLit.drop 44).take 4
shrincs_block usS44 := symRun {} usB44 0x1000#64 8
theorem usI44 : allPcIndep usB44 = true := rfl
theorem usP44 : regFilePreserved [.x7, .x9, .x10] usS44.res.st.regs = true := rfl
theorem usM44 : usS44.res.st.mem = [] := rfl
def usB48 : List (BitVec 32) := (usLit.drop 48).take 2
shrincs_block usS48 := symRun {} usB48 0x1000#64 6
theorem usI48 : allPcIndep usB48 = true := rfl
theorem usP48 : regFilePreserved [.x18] usS48.res.st.regs = true := rfl
theorem usM48 : usS48.res.st.mem = [] := rfl
def usB50 : List (BitVec 32) := (usLit.drop 50).take 1
shrincs_block usS50 := symRun {} usB50 0x1000#64 5
theorem usI50 : allPcIndep usB50 = true := rfl
theorem usP50 : regFilePreserved [.x10] usS50.res.st.regs = true := rfl
theorem usM50 : usS50.res.st.mem = [] := rfl
def usB53 : List (BitVec 32) := (usLit.drop 53).take 2
shrincs_block usS53 := symRun {} usB53 0x1000#64 6
theorem usI53 : allPcIndep usB53 = true := rfl
theorem usP53 : regFilePreserved [.x9, .x18] usS53.res.st.regs = true := rfl
theorem usM53 : usS53.res.st.mem = [] := rfl
def usB55 : List (BitVec 32) := (usLit.drop 55).take 2
shrincs_block usS55 := symRun {} usB55 0x1000#64 6
theorem usI55 : allPcIndep usB55 = true := rfl
theorem usP55 : regFilePreserved [.x10] usS55.res.st.regs = true := rfl
theorem usM55 : usS55.res.st.mem = [] := rfl
def usB58 : List (BitVec 32) := (usLit.drop 58).take 2
shrincs_block usS58 := symRun {} usB58 0x1000#64 6
theorem usI58 : allPcIndep usB58 = true := rfl
theorem usP58 : regFilePreserved [.x5, .x7] usS58.res.st.regs = true := rfl
theorem usM58 : usS58.res.st.mem = [] := rfl
def usB60 : List (BitVec 32) := (usLit.drop 60).take 1
shrincs_block usS60 := symRun {} usB60 0x1000#64 5
theorem usI60 : allPcIndep usB60 = true := rfl
theorem usP60 : regFilePreserved [.x6] usS60.res.st.regs = true := rfl
theorem usM60 : usS60.res.st.mem = [] := rfl
def usB62 : List (BitVec 32) := (usLit.drop 62).take 4
shrincs_block usS62 := symRun {} usB62 0x1000#64 8
theorem usI62 : allPcIndep usB62 = true := rfl
theorem usP62 : regFilePreserved [.x7, .x9, .x10] usS62.res.st.regs = true := rfl
theorem usM62 : usS62.res.st.mem = [] := rfl
def usB66 : List (BitVec 32) := (usLit.drop 66).take 2
shrincs_block usS66 := symRun {} usB66 0x1000#64 6
theorem usI66 : allPcIndep usB66 = true := rfl
theorem usP66 : regFilePreserved [.x18] usS66.res.st.regs = true := rfl
theorem usM66 : usS66.res.st.mem = [] := rfl
def usB68 : List (BitVec 32) := (usLit.drop 68).take 1
shrincs_block usS68 := symRun {} usB68 0x1000#64 5
theorem usI68 : allPcIndep usB68 = true := rfl
theorem usP68 : regFilePreserved [] usS68.res.st.regs = true := rfl
theorem usM68 : usS68.res.st.mem = [] := rfl
def usB72 : List (BitVec 32) := (usLit.drop 72).take 4
shrincs_block usS72 := symRun {} usB72 0x1000#64 8
theorem usI72 : allPcIndep usB72 = true := rfl
theorem usP72 : regFilePreserved [.x5, .x6, .x7] usS72.res.st.regs = true := rfl
theorem usM72 : usS72.res.st.mem = [] := rfl
def usB77 : List (BitVec 32) := (usLit.drop 77).take 4
shrincs_block usS77 := symRun {} usB77 0x1000#64 8
theorem usI77 : allPcIndep usB77 = true := rfl
theorem usP77 : regFilePreserved [.x5, .x6, .x7] usS77.res.st.regs = true := rfl
theorem usM77 : usS77.res.st.mem = [] := rfl
def usB81 : List (BitVec 32) := (usLit.drop 81).take 1
shrincs_block usS81 := symRun {} usB81 0x1000#64 5
theorem usI81 : allPcIndep usB81 = true := rfl
theorem usP81 : regFilePreserved [] usS81.res.st.regs = true := rfl
theorem usM81 : usS81.res.st.mem = [] := rfl
def usB82 : List (BitVec 32) := (usLit.drop 82).take 5
shrincs_block usS82 := symRun {} usB82 0x1000#64 9
theorem usI82 : allPcIndep usB82 = true := rfl
theorem usP82 : regFilePreserved [.x9, .x18, .x19, .x20] usS82.res.st.regs = true := rfl
theorem usM82 : usS82.res.st.mem = [] := rfl
def usB87 : List (BitVec 32) := (usLit.drop 87).take 2
shrincs_block usS87 := symRun {} usB87 0x1000#64 6
theorem usI87 : allPcIndep usB87 = true := rfl
theorem usP87 : regFilePreserved [.x10, .x11] usS87.res.st.regs = true := rfl
theorem usM87 : usS87.res.st.mem = [] := rfl
def usB90 : List (BitVec 32) := (usLit.drop 90).take 3
shrincs_block usS90 := symRun {} usB90 0x1000#64 7
theorem usI90 : allPcIndep usB90 = true := rfl
theorem usP90 : regFilePreserved [.x5, .x14] usS90.res.st.regs = true := rfl
theorem usM90 : usS90.res.st.mem = [] := rfl
def usB93 : List (BitVec 32) := (usLit.drop 93).take 6
shrincs_block usS93 := symRun {} usB93 0x1000#64 10
theorem usI93 : allPcIndep usB93 = true := rfl
theorem usP93 : regFilePreserved [.x5, .x6, .x10, .x11, .x21] usS93.res.st.regs = true := rfl
theorem usM93 : usS93.res.st.mem = [] := rfl
def usB101 : List (BitVec 32) := (usLit.drop 101).take 9
shrincs_block usS101 := symRun {} usB101 0x1000#64 13
theorem usI101 : allPcIndep usB101 = true := rfl
theorem usP101 : regFilePreserved [.x6, .x7, .x15, .x16, .x18, .x19] usS101.res.st.regs = true := rfl
theorem usM101 : usS101.res.st.mem = [] := rfl
def usB110 : List (BitVec 32) := (usLit.drop 110).take 2
shrincs_block usS110 := symRun {} usB110 0x1000#64 6
theorem usI110 : allPcIndep usB110 = true := rfl
theorem usP110 : regFilePreserved [.x10, .x11] usS110.res.st.regs = true := rfl
theorem usM110 : usS110.res.st.mem = [] := rfl
def usB113 : List (BitVec 32) := (usLit.drop 113).take 3
shrincs_block usS113 := symRun {} usB113 0x1000#64 7
theorem usI113 : allPcIndep usB113 = true := rfl
theorem usP113 : regFilePreserved [.x15, .x16, .x18] usS113.res.st.regs = true := rfl
theorem usM113 : usS113.res.st.mem = [] := rfl
def usB116 : List (BitVec 32) := (usLit.drop 116).take 1
shrincs_block usS116 := symRun {} usB116 0x1000#64 5
theorem usI116 : allPcIndep usB116 = true := rfl
theorem usP116 : regFilePreserved [.x10] usS116.res.st.regs = true := rfl
theorem usM116 : usS116.res.st.mem = [] := rfl
def usB118 : List (BitVec 32) := (usLit.drop 118).take 2
shrincs_block usS118 := symRun {} usB118 0x1000#64 6
theorem usI118 : allPcIndep usB118 = true := rfl
theorem usP118 : regFilePreserved [.x9] usS118.res.st.regs = true := rfl
theorem usM118 : usS118.res.st.mem = [] := rfl
def usB120 : List (BitVec 32) := (usLit.drop 120).take 1
shrincs_block usS120 := symRun {} usB120 0x1000#64 5
theorem usI120 : allPcIndep usB120 = true := rfl
theorem usP120 : regFilePreserved [] usS120.res.st.regs = true := rfl
theorem usM120 : usS120.res.st.mem = [] := rfl
def usB122 : List (BitVec 32) := (usLit.drop 122).take 3
shrincs_block usS122 := symRun {} usB122 0x1000#64 7
theorem usI122 : allPcIndep usB122 = true := rfl
theorem usP122 : regFilePreserved [.x1, .x2, .x10] usS122.res.st.regs = true := rfl
theorem usM122 : usS122.res.st.mem = [] := rfl
def usB123 : List (BitVec 32) := (usLit.drop 123).take 2
shrincs_block usS123 := symRun {} usB123 0x1000#64 6
theorem usI123 : allPcIndep usB123 = true := rfl
theorem usP123 : regFilePreserved [.x1, .x2] usS123.res.st.regs = true := rfl
theorem usM123 : usS123.res.st.mem = [] := rfl
-- the appended `vf179` stub (`usLit` words `146..160` = verify words `1185..1199`)
def usB146 : List (BitVec 32) := (usLit.drop 146).take 2
shrincs_block usS146 := symRun {} usB146 0x1000#64 6
theorem usI146 : allPcIndep usB146 = true := rfl
theorem usP146 : regFilePreserved [.x10, .x11] usS146.res.st.regs = true := rfl
theorem usM146 : usS146.res.st.mem = [] := rfl
def usB149 : List (BitVec 32) := (usLit.drop 149).take 3
shrincs_block usS149 := symRun {} usB149 0x1000#64 7
theorem usI149 : allPcIndep usB149 = true := rfl
theorem usP149 : regFilePreserved [.x10, .x11, .x14] usS149.res.st.regs = true := rfl
theorem usM149 : usS149.res.st.mem = [] := rfl
def usB154 : List (BitVec 32) := (usLit.drop 154).take 4
shrincs_block usS154 := symRun {} usB154 0x1000#64 8
theorem usI154 : allPcIndep usB154 = true := rfl
theorem usP154 : regFilePreserved [.x6, .x10, .x15, .x16] usS154.res.st.regs = true := rfl
theorem usM154 : usS154.res.st.mem = [] := rfl
def usB159 : List (BitVec 32) := (usLit.drop 159).take 2
shrincs_block usS159 := symRun {} usB159 0x1000#64 6
theorem usI159 : allPcIndep usB159 = true := rfl
theorem usP159 : regFilePreserved [.x10] usS159.res.st.regs = true := rfl
theorem usM159 : usS159.res.st.mem = [] := rfl
-- the appended `us_ctr2` stub (`usLit` words `298..327` = verify words `1337..1366`)
def usB298 : List (BitVec 32) := (usLit.drop 298).take 1
shrincs_block usS298 := symRun {} usB298 0x1000#64 5
theorem usI298 : allPcIndep usB298 = true := rfl
theorem usP298 : regFilePreserved [.x9] usS298.res.st.regs = true := rfl
theorem usM298 : usS298.res.st.mem = [] := rfl
def usB299 : List (BitVec 32) := (usLit.drop 299).take 4
shrincs_block usS299 := symRun {} usB299 0x1000#64 8
theorem usI299 : allPcIndep usB299 = true := rfl
theorem usP299 : regFilePreserved [.x5, .x6, .x10] usS299.res.st.regs = true := rfl
theorem usM299 : usS299.res.st.mem = [] := rfl
def usB304 : List (BitVec 32) := (usLit.drop 304).take 6
shrincs_block usS304 := symRun {} usB304 0x1000#64 10
theorem usI304 : allPcIndep usB304 = true := rfl
theorem usP304 : regFilePreserved [.x5, .x9] usS304.res.st.regs = true := rfl
def usB310 : List (BitVec 32) := (usLit.drop 310).take 2
shrincs_block usS310 := symRun {} usB310 0x1000#64 6
theorem usI310 : allPcIndep usB310 = true := rfl
theorem usP310 : regFilePreserved [.x10] usS310.res.st.regs = true := rfl
theorem usM310 : usS310.res.st.mem = [] := rfl
def usB313 : List (BitVec 32) := (usLit.drop 313).take 4
shrincs_block usS313 := symRun {} usB313 0x1000#64 8
theorem usI313 : allPcIndep usB313 = true := rfl
theorem usP313 : regFilePreserved [.x5, .x6, .x7] usS313.res.st.regs = true := rfl
theorem usM313 : usS313.res.st.mem = [] := rfl
def usB318 : List (BitVec 32) := (usLit.drop 318).take 2
shrincs_block usS318 := symRun {} usB318 0x1000#64 6
theorem usI318 : allPcIndep usB318 = true := rfl
theorem usP318 : regFilePreserved [.x7, .x10] usS318.res.st.regs = true := rfl
theorem usM318 : usS318.res.st.mem = [] := rfl
def usB321 : List (BitVec 32) := (usLit.drop 321).take 3
shrincs_block usS321 := symRun {} usB321 0x1000#64 7
theorem usI321 : allPcIndep usB321 = true := rfl
theorem usP321 : regFilePreserved [.x5, .x7, .x10] usS321.res.st.regs = true := rfl
theorem usM321 : usS321.res.st.mem = [] := rfl
def usB325 : List (BitVec 32) := (usLit.drop 325).take 1
shrincs_block usS325 := symRun {} usB325 0x1000#64 5
theorem usI325 : allPcIndep usB325 = true := rfl
theorem usP325 : regFilePreserved [.x10] usS325.res.st.regs = true := rfl
theorem usM325 : usS325.res.st.mem = [] := rfl
def usB327 : List (BitVec 32) := (usLit.drop 327).take 1
shrincs_block usS327 := symRun {} usB327 0x1000#64 5
theorem usI327 : allPcIndep usB327 = true := rfl
theorem usP327 : regFilePreserved [] usS327.res.st.regs = true := rfl
theorem usM327 : usS327.res.st.mem = [] := rfl
-- the appended `us69t` stub (`usLit` words `328..348` = verify words `1367..1387`)
def usB328 : List (BitVec 32) := (usLit.drop 328).take 2
shrincs_block usS328 := symRun {} usB328 0x1000#64 6
theorem usI328 : allPcIndep usB328 = true := rfl
theorem usP328 : regFilePreserved [.x10] usS328.res.st.regs = true := rfl
theorem usM328 : usS328.res.st.mem = [] := rfl
def usB331 : List (BitVec 32) := (usLit.drop 331).take 2
shrincs_block usS331 := symRun {} usB331 0x1000#64 6
theorem usI331 : allPcIndep usB331 = true := rfl
theorem usP331 : regFilePreserved [.x5, .x6] usS331.res.st.regs = true := rfl
theorem usM331 : usS331.res.st.mem = [] := rfl
def usB334 : List (BitVec 32) := (usLit.drop 334).take 1
shrincs_block usS334 := symRun {} usB334 0x1000#64 5
theorem usI334 : allPcIndep usB334 = true := rfl
theorem usP334 : regFilePreserved [.x10] usS334.res.st.regs = true := rfl
theorem usM334 : usS334.res.st.mem = [] := rfl
def usB336 : List (BitVec 32) := (usLit.drop 336).take 3
shrincs_block usS336 := symRun {} usB336 0x1000#64 7
theorem usI336 : allPcIndep usB336 = true := rfl
theorem usP336 : regFilePreserved [.x9, .x10] usS336.res.st.regs = true := rfl
theorem usM336 : usS336.res.st.mem = [] := rfl
def usB340 : List (BitVec 32) := (usLit.drop 340).take 2
shrincs_block usS340 := symRun {} usB340 0x1000#64 6
theorem usI340 : allPcIndep usB340 = true := rfl
theorem usP340 : regFilePreserved [.x5, .x7] usS340.res.st.regs = true := rfl
theorem usM340 : usS340.res.st.mem = [] := rfl
def usB342 : List (BitVec 32) := (usLit.drop 342).take 1
shrincs_block usS342 := symRun {} usB342 0x1000#64 5
theorem usI342 : allPcIndep usB342 = true := rfl
theorem usP342 : regFilePreserved [.x6] usS342.res.st.regs = true := rfl
theorem usM342 : usS342.res.st.mem = [] := rfl
def usB344 : List (BitVec 32) := (usLit.drop 344).take 4
shrincs_block usS344 := symRun {} usB344 0x1000#64 8
theorem usI344 : allPcIndep usB344 = true := rfl
theorem usP344 : regFilePreserved [.x7, .x9, .x10] usS344.res.st.regs = true := rfl
theorem usM344 : usS344.res.st.mem = [] := rfl
def usB348 : List (BitVec 32) := (usLit.drop 348).take 1
shrincs_block usS348 := symRun {} usB348 0x1000#64 5
theorem usI348 : allPcIndep usB348 = true := rfl
theorem usP348 : regFilePreserved [] usS348.res.st.regs = true := rfl
theorem usM348 : usS348.res.st.mem = [] := rfl
-- the appended `us_seg` stub (`usLit` words `349..370` = verify words `1388..1409`)
def usB349 : List (BitVec 32) := (usLit.drop 349).take 2
shrincs_block usS349 := symRun {} usB349 0x1000#64 6
theorem usI349 : allPcIndep usB349 = true := rfl
theorem usP349 : regFilePreserved [.x5] usS349.res.st.regs = true := rfl
theorem usM349 : usS349.res.st.mem = [] := rfl
def usB351 : List (BitVec 32) := (usLit.drop 351).take 2
shrincs_block usS351 := symRun {} usB351 0x1000#64 6
theorem usI351 : allPcIndep usB351 = true := rfl
theorem usP351 : regFilePreserved [.x10, .x11] usS351.res.st.regs = true := rfl
theorem usM351 : usS351.res.st.mem = [] := rfl
def usB354 : List (BitVec 32) := (usLit.drop 354).take 3
shrincs_block usS354 := symRun {} usB354 0x1000#64 7
theorem usI354 : allPcIndep usB354 = true := rfl
theorem usP354 : regFilePreserved [.x10, .x11, .x14] usS354.res.st.regs = true := rfl
theorem usM354 : usS354.res.st.mem = [] := rfl
def usB359 : List (BitVec 32) := (usLit.drop 359).take 6
shrincs_block usS359 := symRun {} usB359 0x1000#64 10
theorem usI359 : allPcIndep usB359 = true := rfl
theorem usP359 : regFilePreserved [.x6, .x10, .x15, .x16, .x18, .x19] usS359.res.st.regs = true := rfl
theorem usM359 : usS359.res.st.mem = [] := rfl
def usB366 : List (BitVec 32) := (usLit.drop 366).take 3
shrincs_block usS366 := symRun {} usB366 0x1000#64 7
theorem usI366 : allPcIndep usB366 = true := rfl
theorem usP366 : regFilePreserved [.x5, .x9] usS366.res.st.regs = true := rfl
theorem usM366 : usS366.res.st.mem = [] := rfl
def usB369 : List (BitVec 32) := (usLit.drop 369).take 2
shrincs_block usS369 := symRun {} usB369 0x1000#64 6
theorem usI369 : allPcIndep usB369 = true := rfl
theorem usP369 : regFilePreserved [.x20] usS369.res.st.regs = true := rfl
theorem usM369 : usS369.res.st.mem = [] := rfl

set_option maxRecDepth 100000 in
theorem usCode_eq : unpackSigCode = usLit.take 126 := rfl

abbrev US : Word := AutoLayout.VR_PC_unpack_sig
abbrev pcU (k : Nat) : Word := US + BitVec.ofNat 64 (4 * k)

set_option maxRecDepth 100000 in
/-- `usLit` = `unpack_sig` (`126` words), the appended `vgate` (`20`) and `vf179` (`15`) stubs, then (verify words
    `1176..1336`, not run here) and the stage-2 stubs `us_ctr2` (`298..327`), `us69t` (`328..348`), `us_seg`
    (`349..370`). -/
theorem codeAt_us : CodeAt verifyImage US usLit := CodeAt.of_take (by decide) (by decide) (by decide) rfl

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

/-- Scratch written by `unpack_sig`: `CTRS[1..4]`, `NARR` (`180 × 32` B), `LIMBS` + `HIDIG`. -/
def usRegions : List (Nat × Nat) := [(0x1358, 0x1378), (0x3000, 0x4680), (0x4800, 0x49b8)]

/-- All memory `unpack_sig` may write: `usRegions` and its stack slot. -/
def usMem (sp : Word) : List (Nat × Nat) := usRegions ++ [(sp.toNat - 16, sp.toNat)]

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

theorem outside_usMem {sp : Word} (hsp : SpOK sp) {a : Word} (h : 0x49b8 ≤ a.toNat ∧ a.toNat + 16 < sp.toNat ∨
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

/-! ### Call helpers (`call` + callee + return to `pcU (idx + 1)`) -/

theorem pcU_toNat {k : Nat} (hk : k < 1000) : (pcU k).toNat = 0x203c + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (US : Word).toNat = 0x203c from rfl]; omega

theorem pcU_even {k : Nat} (hk : k < 1000) : pcU k &&& ~~~1#64 = pcU k :=
  and_not1_of_even (by rw [pcU_toNat hk]; omega)

theorem us_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : usLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 371)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 22992) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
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
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_divmod_limbs) (hidx : idx < 371)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ v, Steps verifyImage u 340 562 v ∧ v.pc = pcU (idx + 1) ∧ LimbsAt v (FracCodec.divModLimbs32 D ls).1 ∧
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
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 371)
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
      have := ha (0x3000, 0x4680) (by simp [usRegions]); dsimp only at this; omega))

/-! ### Phase 0: prologue and pad check (`22` steps; pad bit `22,991` set → `pcU 122`) -/

theorem us_p0 (s : MachineState) (hpc : s.pc = pcU 0) (hsp : SpOK (s.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) :
    ∃ t, Steps verifyImage s 22 22 t ∧ t.pc = (if sig.getLsbD 22991 then pcU 122 else pcU 7) ∧ UsFrame s t := by
  have h16 := spU_toNat hsp
  have hspl := hsp.2.1
  have hsph := hsp.2.2
  have hspa := hsp.1
  have hobl : usS0.res.obligs s := by
    simp only [Result.obligs, usS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    unfold spU at h16
    exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc usS0 usI0 (CodeAt.sub codeAt_us 0 5 (by decide)) s hpc hobl
  set u0 := usS0.res.st.toState s (usS0.res.pc.eval s + (pcU 0 - 0x1000#64)) with hu0
  have hu0r : RegsPreserved [.x2, .x10, .x11] s u0 := SymState.regsPreserved usP0 s _
  have hu0x2 : u0.getReg .x2 = spU s := by
    simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0m : ∀ a, u0.getMem a = if a = spU s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, usS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  have hu0pc : u0.pc = pcU 5 := by simp only [hu0, SymState.toState_pc, usS0.res, E.eval]; decide
  have hfr0 : UsFrame s u0 := ⟨hu0x2, by rw [hu0m, if_pos rfl], hu0r.mono (by decide), fun a ha => by
    rw [hu0m, if_neg]
    intro he; rw [he] at ha
    have := ha ((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat) (by simp [usMem])
    rw [h16] at this; omega⟩
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s hsp sig hsig 5 0xf75ff0ef#32 0x1fff74#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 22991 1 le_rfl (by norm_num) (by norm_num)
    (by simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval] <;> try rfl)
  have hst2 := symRun_reloc usS6 usI6 (CodeAt.sub codeAt_us 6 1 (by decide)) u1 hpc1 trivial
  set v := usS6.res.st.toState u1 (usS6.res.pc.eval u1 + (pcU 6 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [] u1 v := SymState.regsPreserved usP6 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM6 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_,
    hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  simp only [hv, SymState.toState_pc, usS6.res, E.eval, CmpOp.eval, hx12, sigWin_one]
  cases sig.getLsbD 22991 <;> decide

/-! ### Phase 1: `SMALL` → `LIMBS` (`242` steps) -/

/-- Loop invariant of `us_lcp` (`pcU 11`) after `k` limbs. -/
def LcpInv (s0 : MachineState) (sig : Bytes S_BYTES) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (36 - k) ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = (sig.toNat / 2 ^ (32 * i)) % 2 ^ 32) ∧ UsFrame s0 u

theorem limbA_frame' {i : Nat} (hi : i < 37) (a : Word)
    (ha : ∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) (s : MachineState) (v : BitVec 32) :
    (s.setWord32 (limbA i) v).getMem a = s.getMem a :=
  setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x49b8) (by rw [limbA_toNat (by omega)]; omega)
    (by rw [limbA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a
    (by have := ha (0x4800, 0x49b8) (by simp [usRegions]); simpa using this)

theorem us_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (k : Nat) (hk : k < 36) (u : MachineState) (hpc : u.pc = pcU 11)
    (hinv : LcpInv s0 sig k u) :
    ∃ v, Steps verifyImage u 6 6 v ∧ v.pc = (if k + 1 = 36 then pcU 17 else pcU 11) ∧
      LcpInv s0 sig (k + 1) v := by
  obtain ⟨h5, h6, h7, hw, hfr⟩ := hinv
  have hsigu := hfr.sigBits hsp hsig
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 11 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by
      rw [h5]; exact accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  have hu1_6 : u1.getReg .x6 = limbA k := by rw [hr1 .x6 (by decide), h6]; rfl
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_us 12 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) rfl rfl u1 hpc1
    (by rw [hu1_6]; exact limbA_valid (by omega))
  have hst3 := symRun_reloc usS13 usI13 (CodeAt.sub codeAt_us 13 4 (by decide)) u2 hpc2 trivial
  set v := usS13.res.st.toState u2 (usS13.res.pc.eval u2 + (pcU 13 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved usP13 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM13 u2 _
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (80 + 4 * k) := by rw [hr2 .x5 (by simp), hr1 .x5 (by decide), h5]
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (0x4800 + 4 * k) := by rw [hr2 .x6 (by simp), hu1_6]; rfl
  have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (36 - k) := by rw [hr2 .x7 (by simp), hr1 .x7 (by decide), h7]
  have hk1bv : BitVec.ofNat 64 (36 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (36 - (k + 1)) := by
    rw [show 36 - k = (36 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS13.res, E.eval, CmpOp.eval, BinOp.eval, hu2_7, hk1bv]
    by_cases h0 : k + 1 = 36
    · rw [if_pos h0, show 36 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (36 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2_5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 80 + 4 * k + 4 = 80 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2_6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
      show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS13.res, RegFile.get, E.eval, BinOp.eval, hu2_7, hk1bv]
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
    ∀ m k, k + m = 36 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 11 → LcpInv s0 sig k u →
      ∃ v, Steps verifyImage u (6 * m) (6 * m) v ∧ v.pc = pcU 17 ∧ LcpInv s0 sig 36 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_lcp_iter s0 hsp sig hsig k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 36 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem trunc32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) : ((BitVec.ofNat 64 n).truncate 32).toNat = n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hn]

theorem us_p1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (u : MachineState) (hpc : u.pc = pcU 7) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 242 242 v ∧ v.pc = pcU 298 ∧
      LimbsAt v (limbsOfNat 37 (sig.toNat % 2 ^ 1182)) ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS7 usI7 (CodeAt.sub codeAt_us 7 4 (by decide)) u hpc trivial
  set u0 := usS7.res.st.toState u (usS7.res.pc.eval u + (pcU 7 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP7 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM7 u _
  have hinv0 : LcpInv s0 sig 0 u0 := by
    refine ⟨?_, ?_, ?_, fun i hi => by omega, hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0
      (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS7.res, RegFile.get, E.eval] <;> try rfl
  have hu0pc : u0.pc = pcU 11 := by simp only [hu0, SymState.toState_pc, usS7.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, h5, h6, h7, hw, hfr1⟩ := us_lcp_loop s0 hsp sig hsig 36 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS17 usI17 (CodeAt.sub codeAt_us 17 2 (by decide)) u1 hpc1 trivial
  set u2 := usS17.res.st.toState u1 (usS17.res.pc.eval u1 + (pcU 17 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11] u1 u2 := SymState.regsPreserved usP17 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM17 u1 _
  have hu2pc : u2.pc = pcU 19 := by simp only [hu2, SymState.toState_pc, usS17.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hx12, hr3, hm3, hfr3⟩ := us_call_getbits s0 hsp sig hsig 19 0xf3dff0ef#32 0x1fff3c#21
    rfl rfl (by decide) (by norm_num) u2 hu2pc hfr2 1152 30 (by norm_num) (by norm_num) (by norm_num)
    (by simp only [hu2, SymState.toState_getReg, usS17.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, usS17.res, RegFile.get, E.eval] <;> try rfl)
  have hst4 := symRun_reloc usS20 usI20 (CodeAt.sub codeAt_us 20 2 (by decide)) u3 hpc3 trivial
  set u4 := usS20.res.st.toState u3 (usS20.res.pc.eval u3 + (pcU 20 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved usP20 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM20 u3 _
  have hu4pc : u4.pc = pcU 22 := by simp only [hu4, SymState.toState_pc, usS20.res, E.eval]; decide
  have hu4x6 : u4.getReg .x6 = limbA 36 := by
    simp only [hu4, SymState.toState_getReg, usS20.res, RegFile.get, E.eval] <;> try rfl
  have hu4x12 : u4.getReg .x12 = BitVec.ofNat 64 (sigWin sig 1152 30) := by rw [hr4 .x12 (by decide), hx12]
  obtain ⟨u5, hs5, hpc5, hm5, hr5⟩ := step_sw codeAt_us 22 0x00c32023#32 (rs1 := .x6) (rs2 := .x12) rfl rfl u4 hu4pc
    (by rw [hu4x6]; exact limbA_valid (by omega))
  have hst6 := symRun_reloc usS23 usI23 (CodeAt.sub codeAt_us 23 1 (by decide)) u5 hpc5 trivial
  set v := usS23.res.st.toState u5 (usS23.res.pc.eval u5 + (pcU 23 - 0x1000#64)) with hv
  have hr6 : RegsPreserved [] u5 v := SymState.regsPreserved usP23 u5 _
  have hm6 : ∀ a, v.getMem a = u5.getMem a := SymState.memEq_of_nil usM23 u5 _
  refine ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hst6) rfl rfl,
    ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS23.res, E.eval]; decide
  · intro i hi
    unfold N_LIMBS at hi
    rw [getWord32_congr hm6, getWord32_congr hm5, hu4x6, limbsOfNat_getD _ _ _ hi]
    by_cases hik : i = 36
    · subst hik
      rw [getWord32_setWord32_eq, hu4x12, trunc32_ofNat_toNat (lt_trans (sigWin_lt _ _ _) (by norm_num)),
        smallLimb_36]
      rfl
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega))
        (limbA_ne (by omega) (by omega) hik), getWord32_congr hm4, getWord32_congr hm3, getWord32_congr hm2,
        hw i (by omega), smallLimb_lo _ (by omega)]
  · have hfr4 := hfr3.step hsp (c := [.x6]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
    have hfr5 := hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a ha => by
      rw [hm5, hu4x6]; exact limbA_frame' (by omega) a ha _ _)
    exact hfr5.step hsp (c := []) (by decide) (by decide) hr6 (fun a _ => hm6 a)

/-! ### Phase 2: the four counters (`us_ctr2`, `1 + 4 × 350` steps; radix `htMaxCtr l` from `HT_PARAMS + 64`) -/

def CtrInv (s0 : MachineState) (V l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 (8 * l) ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / ctrProd l) ∧
  (∀ k < l, u.getMem (ctrW k) = BitVec.ofNat 64 ((V / ctrProd k) % htWireRadix k)) ∧
  UsFrame s0 u

theorem LimbsAt.of_getMem {u v : MachineState} {ls : List Nat} (h : LimbsAt u ls)
    (hm : ∀ a : Word, 0x4800 ≤ a.toNat → a.toNat < 0x4900 → v.getMem a = u.getMem a) : LimbsAt v ls := by
  intro i hi
  unfold N_LIMBS at hi
  have : v.getWord32 (limbA i) = u.getWord32 (limbA i) := by
    unfold MachineState.getWord32
    rw [hm _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)
      (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
  rw [this]; exact h i (by unfold N_LIMBS; omega)

/-- `us_ctr2` word `298`: `s1 = 0` (`s1 = 8 l` is the `CTRS` / `HT_PARAMS` index). -/
theorem us_ctr_entry (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 298) (hla : LimbsAt u (limbsOfNat 37 V)) (hV : V < 2 ^ 1182) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 1 1 v ∧ v.pc = pcU 299 ∧ CtrInv s0 V 0 v := by
  have hst0 := symRun_reloc usS298 usI298 (CodeAt.sub codeAt_us 298 1 (by decide)) u hpc trivial
  set v := usS298.res.st.toState u (usS298.res.pc.eval u + (pcU 298 - 0x1000#64)) with hv
  have hr0 : RegsPreserved [.x9] u v := SymState.regsPreserved usP298 u _
  have hm0 : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil usM298 u _
  refine ⟨v, Steps.of_eq hst0 rfl rfl, by simp only [hv, SymState.toState_pc, usS298.res, E.eval]; decide, ?_,
    ⟨limbsOfNat 37 V, limbsOfNat_length 37 V, limbsOfNat_ok 37 V, LimbsAt.of_getMem hla (fun a _ _ => hm0 a), ?_⟩,
    fun k hk => by omega, hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
  · simp only [hv, SymState.toState_getReg, usS298.res, RegFile.get, E.eval] <;> try rfl
  · rw [limbsOfNat_ofLimbs, Nat.mod_eq_of_lt (lt_trans hV (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]
    simp [ctrProd]

theorem us_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V l : Nat)
    (hl : l < 4) (u : MachineState) (hpc : u.pc = pcU 299) (hinv : CtrInv s0 V l u) :
    ∃ v, Steps verifyImage u 350 572 v ∧ v.pc = (if l + 1 < 4 then pcU 299 else pcU 310) ∧
      CtrInv s0 V (l + 1) v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hctr, hfr⟩ := hinv
  have hhtu : HtParamsTableAt u := hfr.htParams hsp ht
  have hobl0 : usS299.res.obligs u := by
    simp only [Result.obligs, usS299.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9]
    interval_cases l <;> decide
  have hst0 := symRun_reloc usS299 usI299 (CodeAt.sub codeAt_us 299 4 (by decide)) u hpc hobl0
  set u0 := usS299.res.st.toState u (usS299.res.pc.eval u + (pcU 299 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcU 303 := by simp only [hu0, SymState.toState_pc, usS299.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x6, .x10] u u0 := SymState.regsPreserved usP299 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM299 u _
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (htWireRadix l) := by
    simp only [hu0, SymState.toState_getReg, usS299.res, RegFile.get, E.eval, BinOp.eval, h9]
    rw [htWireRadix_eq, ← HtParamsTableAt.radix hhtu hl]
    exact congrArg u.getMem (by interval_cases l <;> decide)
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hD32 : htWireRadix l ≤ 2 ^ 32 := by rw [htWireRadix_eq]; exact le_trans (htMaxCtr_le l) (by norm_num)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 303 0xb09ff0ef#32 0x1ffb08#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (htWireRadix l) (htWireRadix_pos l) hD32 ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 (8 * l) := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hC : BitVec.ofNat 64 (8 * l) + 4952#64 = ctrW l := by
    rw [show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
    rw [show 8 * l + 4952 = 0x1358 + 8 * l by omega]
  have hobl2 : usS304.res.obligs u1 := by
    simp only [Result.obligs, usS304.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1x9]
    rw [hC]; exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega)
      (by rw [ctrW_toNat hl]; omega)
  have hst2 := symRun_reloc usS304 usI304 (CodeAt.sub codeAt_us 304 6 (by decide)) u1 hpc1 hobl2
  set v := usS304.res.st.toState u1 (usS304.res.pc.eval u1 + (pcU 304 - 0x1000#64)) with hv
  have hvr : RegsPreserved [.x5, .x9] u1 v := SymState.regsPreserved usP304 u1 _
  have hm2' : ∀ a, v.getMem a = if a = ctrW l then u1.getReg .x10 else u1.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, usS304.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1x9]
    rw [hC]
  have hvm' : ∀ a : Word, (a.toNat < 0x1358 ∨ 0x1378 ≤ a.toNat) → v.getMem a = u1.getMem a := by
    intro a ha; rw [hm2', if_neg]; intro he; rw [he, ctrW_toNat hl] at ha; omega
  have hD0 := htWireRadix_pos l
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS304.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl,
      bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : l + 1 < 4
    · simp only [show 8 * l + 8 < 32 by omega, h, decide_true, ↓reduceIte]; decide
    · simp only [show ¬ (8 * l + 8 < 32) by omega, h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS304.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 8 * l + 8 = 8 * (l + 1) by ring]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 hD32 hok).1,
      LimbsAt.of_getMem hla1 (fun a h1 h2 => hvm' a (Or.inr (by omega))), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul]; rfl
  · intro k hk
    by_cases hkl : k = l
    · subst hkl; rw [hm2', if_pos rfl, ha1, hrm, hval]
    · rw [hm2', if_neg (fun he => hkl (by
        have := congrArg BitVec.toNat he; rw [ctrW_toNat (by omega), ctrW_toNat hl] at this; omega)),
        hm1 _ (Or.inl (by rw [ctrW_toNat (by omega)]; omega)), hm0]
      exact hctr k (by omega)
  · exact hfr1.step hsp (c := [.x5, .x9]) (by decide) (by decide) hvr (fun a ha => hvm' a (by
      have := ha (0x1358, 0x1378) (by simp [usRegions]); dsimp only at this; omega))

theorem us_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V : Nat) :
    ∀ m l, l + m = 4 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 299 → CtrInv s0 V l u →
      ∃ v, Steps verifyImage u (350 * m) (572 * m) v ∧ v.pc = pcU 310 ∧ CtrInv s0 V 4 v := by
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

/-! ### Phase 3: the `sq` chunk (`176,400`), `3` chunks of `150⁴` + `1` digit (`150`), `31` chunks of `69⁵`, `69²`, `69⁵` -/

def hidigA (j : Nat) : Word := BitVec.ofNat 64 (0x4900 + j)

theorem hidigA_toNat {j : Nat} (hj : j < 184) : (hidigA j).toNat = 0x4900 + j := by
  unfold hidigA; rw [bv_ofNat_toNat_of_lt (by omega)]

theorem hidigA_ne {i j : Nat} (hi : i < 184) (hj : j < 184) (h : i ≠ j) : hidigA i ≠ hidigA j := by
  intro he; have := congrArg BitVec.toNat he; rw [hidigA_toNat hi, hidigA_toNat hj] at this; omega

/-- The decoded hi digits `HIDIG[j] = hdig V (hidE j)` (`HIDIG` is `NARR`-ordered): for `j < n` and for the four
    carried `sq` digits `j ∈ [170, 174)` (written first, by `us_ctr2`). -/
def HidigAt (u : MachineState) (V n : Nat) : Prop :=
  ∀ j < 179, (j < n ∨ (170 ≤ j ∧ j < 174)) → (u.getByte (hidigA j)).toNat = hdig V (hidE j)

/-- The four counters at `CTRS[1..4]`. -/
def CtrsAt (u : MachineState) (V : Nat) : Prop :=
  ∀ l < 4, u.getMem (ctrW l) = BitVec.ofNat 64 ((V / ctrProd l) % htWireRadix l)

/-- Chunk-loop invariant of a group (base `B`, first digit `j0`, width `w`, `N` chunks, prefix product `P0`) after
    `k` chunks. -/
def ChunkInv (s0 : MachineState) (V B j0 w N P0 k : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + j0 + w * k) ∧ u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = V / (P0 * B ^ (w * k))) ∧
  HidigAt u V (j0 + w * k) ∧ CtrsAt u V ∧ UsFrame s0 u

/-- Byte store into `HIDIG` (frame: every dword outside `[0x4900, 0x49b8)`). -/
theorem hidig_store_frame {j : Nat} (hj : j < 180) (s : MachineState) (b : BitVec 8) (a : Word)
    (ha : a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) : (s.setByte (hidigA j) b).getMem a = s.getMem a :=
  setByte_frame _ _ _ (lo := 0x4900) (hi := 0x49b8) (by rw [hidigA_toNat (by omega)]; omega)
    (by rw [hidigA_toNat (by omega)]; omega) (by norm_num) (by norm_num) a ha

/-- Digit-split invariant (`m` of the `w` digits of chunk `c` stored). -/
def SplitInv (s0 : MachineState) (V B j0 w N k c m : Nat) (ls : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 B ∧ u.getReg .x7 = BitVec.ofNat 64 (w - m) ∧
  u.getReg .x10 = BitVec.ofNat 64 (c / B ^ m) ∧ u.getReg .x9 = BitVec.ofNat 64 (0x4900 + j0 + w * k + m) ∧
  u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧ LimbsAt u ls ∧ HidigAt u V (j0 + w * k + m) ∧ CtrsAt u V ∧
  UsFrame s0 u

theorem getByte_sb_ne {u v : MachineState} {A B : Word} {x : BitVec 8}
    (hm : ∀ a, v.getMem a = (u.setByte A x).getMem a) (hne : B ≠ A) : v.getByte B = u.getByte B := by
  rw [getByte_congr hm, getByte_setByte_ne _ _ _ _ hne]

theorem getByte_sb_eq {u v : MachineState} {A : Word} {x : BitVec 8}
    (hm : ∀ a, v.getMem a = (u.setByte A x).getMem a) : v.getByte A = x := by
  rw [getByte_congr hm, getByte_setByte_eq]

theorem hiProd_sq : hiProd 0 = 1 ∧ hiProd 1 = 20 ∧ hiProd 2 = 400 ∧ hiProd 3 = 8400 := by decide

theorem sqRad : htCarrySqRadix 0 = 20 ∧ htCarrySqRadix 1 = 20 ∧ htCarrySqRadix 2 = 21 ∧ htCarrySqRadix 3 = 21 := by
  decide

set_option maxHeartbeats 1000000 in
/-- `us_ctr2` words `310..327`: `divmod_limbs(SQP)` and the four carried `sq` digits `q = (V / CTRP) % SQP` into
    `HIDIG[171, 172, 173, 170]` (bases `20, 20, 21`, last quotient `< 21`), then `j 34`. -/
theorem us_sq (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 310) (hinv : CtrInv s0 V 4 u) :
    ∃ v, Steps verifyImage u 357 597 v ∧ v.pc = pcU 34 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / (CTRP * SQP)) ∧
      HidigAt v V 0 ∧ CtrsAt v V ∧ UsFrame s0 v := by
  obtain ⟨_, ⟨ls, hlen, hok, hla, hval⟩, hctr, hfr⟩ := hinv
  -- 310..311: `a0 = SQP`
  have hst0 := symRun_reloc usS310 usI310 (CodeAt.sub codeAt_us 310 2 (by decide)) u hpc trivial
  set u0 := usS310.res.st.toState u (usS310.res.pc.eval u + (pcU 310 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP310 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM310 u _
  have hu0pc : u0.pc = pcU 312 := by simp only [hu0, SymState.toState_pc, usS310.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 SQP := by
    simp only [hu0, SymState.toState_getReg, usS310.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- 312: `divmod_limbs(SQP)`
  have hSQ : 0 < SQP := by unfold SQP; norm_num
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 312 0xae5ff0ef#32 0x1ffae4#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 SQP hSQ (by unfold SQP; norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hSQ ls
  set q := (V / CTRP) % SQP with hqdef
  have hq1 : u1.getReg .x10 = BitVec.ofNat 64 q := by rw [ha1, hrm, hval]; rfl
  have hqlt : q < SQP := Nat.mod_lt _ hSQ
  have hqS : SQP = 176400 := rfl
  -- 313..316: `t1 = 0x49aa`, `t0 = 20`, `t2 = q % 20`
  have hst2 := symRun_reloc usS313 usI313 (CodeAt.sub codeAt_us 313 4 (by decide)) u1 hpc1 trivial
  set u2 := usS313.res.st.toState u1 (usS313.res.pc.eval u1 + (pcU 313 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x6, .x7] u1 u2 := SymState.regsPreserved usP313 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM313 u1 _
  have hu2pc : u2.pc = pcU 317 := by simp only [hu2, SymState.toState_pc, usS313.res, E.eval]; decide
  have hu2x6 : u2.getReg .x6 = hidigA 170 := by
    simp only [hu2, SymState.toState_getReg, usS313.res, RegFile.get, E.eval] <;> try rfl
  have hu2x7 : u2.getReg .x7 = BitVec.ofNat 64 (q % 20) := by
    simp only [hu2, SymState.toState_getReg, usS313.res, RegFile.get, E.eval, BinOp.eval, hq1]
    exact rv64_remu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)
  have hfr2 := hfr1.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hA : ∀ k : Nat, k < 4 → u2.getReg .x6 + signExtend12 (BitVec.ofNat 12 k) = hidigA (170 + k) := by
    intro k hk; rw [hu2x6]; interval_cases k <;> decide
  have hvalid : ∀ k : Nat, k < 4 → accessValid (hidigA (170 + k)) 1 = true := fun k hk =>
    accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
  have hsbF : ∀ (w : MachineState) (k : Nat) (x : BitVec 8), k < 4 → ∀ a : Word,
      (∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → (w.setByte (hidigA (170 + k)) x).getMem a = w.getMem a :=
    fun w k x hk a ha => hidig_store_frame (by omega) _ _ a (by
      have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega)
  -- 317: `sb t2, 1(t1)` -> `HIDIG[171]`
  obtain ⟨u3, hs3, hpc3, hm3, hr3⟩ := step_sb codeAt_us 317 0x007300a3#32 (rs1 := .x6) (rs2 := .x7) (off := 1#12)
    rfl rfl u2 hu2pc (by rw [hA 1 (by norm_num)]; exact hvalid 1 (by norm_num))
  rw [hA 1 (by norm_num), hu2x7] at hm3
  have hfr3 := hfr2.step hsp (c := []) (by decide) (by decide) hr3 (fun a ha => by
    rw [hm3]; exact hsbF _ 1 _ (by norm_num) a ha)
  -- 318..319: `a0 = q / 20`, `t2 = (q / 20) % 20`
  have hst4 := symRun_reloc usS318 usI318 (CodeAt.sub codeAt_us 318 2 (by decide)) u3 hpc3 trivial
  set u4 := usS318.res.st.toState u3 (usS318.res.pc.eval u3 + (pcU 318 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x7, .x10] u3 u4 := SymState.regsPreserved usP318 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM318 u3 _
  have hu4pc : u4.pc = pcU 320 := by simp only [hu4, SymState.toState_pc, usS318.res, E.eval]; decide
  have hu3x5 : u3.getReg .x5 = BitVec.ofNat 64 20 := by
    rw [hr3 .x5 (by simp)]; simp only [hu2, SymState.toState_getReg, usS313.res, RegFile.get, E.eval] <;> try rfl
  have hu3x10 : u3.getReg .x10 = BitVec.ofNat 64 q := by rw [hr3 .x10 (by simp), hr2 .x10 (by decide), hq1]
  have hu4x10 : u4.getReg .x10 = BitVec.ofNat 64 (q / 20) := by
    simp only [hu4, SymState.toState_getReg, usS318.res, RegFile.get, E.eval, BinOp.eval, hu3x10, hu3x5]
    exact rv64_divu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)
  have hu4x7 : u4.getReg .x7 = BitVec.ofNat 64 ((q / 20) % 20) := by
    simp only [hu4, SymState.toState_getReg, usS318.res, RegFile.get, E.eval, BinOp.eval, hu3x10, hu3x5]
    rw [rv64_divu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)]
    exact rv64_remu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)
  have hfr4 := hfr3.step hsp (c := [.x7, .x10]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  have hu4x6 : u4.getReg .x6 = u2.getReg .x6 := by rw [hr4 .x6 (by decide), hr3 .x6 (by simp)]
  -- 320: `sb t2, 2(t1)` -> `HIDIG[172]`
  obtain ⟨u5, hs5, hpc5, hm5, hr5⟩ := step_sb codeAt_us 320 0x00730123#32 (rs1 := .x6) (rs2 := .x7) (off := 2#12)
    rfl rfl u4 hu4pc (by rw [hu4x6, hA 2 (by norm_num)]; exact hvalid 2 (by norm_num))
  rw [hu4x6, hA 2 (by norm_num), hu4x7] at hm5
  have hfr5 := hfr4.step hsp (c := []) (by decide) (by decide) hr5 (fun a ha => by
    rw [hm5]; exact hsbF _ 2 _ (by norm_num) a ha)
  -- 321..323: `a0 = q / 400`, `t0 = 21`, `t2 = (q / 400) % 21`
  have hst6 := symRun_reloc usS321 usI321 (CodeAt.sub codeAt_us 321 3 (by decide)) u5 hpc5 trivial
  set u6 := usS321.res.st.toState u5 (usS321.res.pc.eval u5 + (pcU 321 - 0x1000#64)) with hu6
  have hr6 : RegsPreserved [.x5, .x7, .x10] u5 u6 := SymState.regsPreserved usP321 u5 _
  have hm6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil usM321 u5 _
  have hu6pc : u6.pc = pcU 324 := by simp only [hu6, SymState.toState_pc, usS321.res, E.eval]; decide
  have hu5x5 : u5.getReg .x5 = BitVec.ofNat 64 20 := by
    rw [hr5 .x5 (by simp), hr4 .x5 (by decide), hu3x5]
  have hu5x10 : u5.getReg .x10 = BitVec.ofNat 64 (q / 20) := by rw [hr5 .x10 (by simp), hu4x10]
  have hq400 : q / 20 / 20 = q / 400 := by rw [Nat.div_div_eq_div_mul]
  have hu6x10 : u6.getReg .x10 = BitVec.ofNat 64 (q / 400) := by
    simp only [hu6, SymState.toState_getReg, usS321.res, RegFile.get, E.eval, BinOp.eval, hu5x10, hu5x5]
    rw [rv64_divu_ofNat' _ _ (by omega) (by norm_num) (by norm_num), hq400]
  have hu6x7 : u6.getReg .x7 = BitVec.ofNat 64 ((q / 400) % 21) := by
    simp only [hu6, SymState.toState_getReg, usS321.res, RegFile.get, E.eval, BinOp.eval, hu5x10, hu5x5]
    rw [rv64_divu_ofNat' _ _ (by omega) (by norm_num) (by norm_num), hq400]
    exact rv64_remu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)
  have hu6x5 : u6.getReg .x5 = BitVec.ofNat 64 21 := by
    simp only [hu6, SymState.toState_getReg, usS321.res, RegFile.get, E.eval] <;> try rfl
  have hfr6 := hfr5.step hsp (c := [.x5, .x7, .x10]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  have hu6x6 : u6.getReg .x6 = u2.getReg .x6 := by rw [hr6 .x6 (by decide), hr5 .x6 (by simp), hu4x6]
  -- 324: `sb t2, 3(t1)` -> `HIDIG[173]`
  obtain ⟨u7, hs7, hpc7, hm7, hr7⟩ := step_sb codeAt_us 324 0x007301a3#32 (rs1 := .x6) (rs2 := .x7) (off := 3#12)
    rfl rfl u6 hu6pc (by rw [hu6x6, hA 3 (by norm_num)]; exact hvalid 3 (by norm_num))
  rw [hu6x6, hA 3 (by norm_num), hu6x7] at hm7
  have hfr7 := hfr6.step hsp (c := []) (by decide) (by decide) hr7 (fun a ha => by
    rw [hm7]; exact hsbF _ 3 _ (by norm_num) a ha)
  -- 325: `a0 = q / 8400`
  have hst8 := symRun_reloc usS325 usI325 (CodeAt.sub codeAt_us 325 1 (by decide)) u7 hpc7 trivial
  set u8 := usS325.res.st.toState u7 (usS325.res.pc.eval u7 + (pcU 325 - 0x1000#64)) with hu8
  have hr8 : RegsPreserved [.x10] u7 u8 := SymState.regsPreserved usP325 u7 _
  have hm8 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil usM325 u7 _
  have hu8pc : u8.pc = pcU 326 := by simp only [hu8, SymState.toState_pc, usS325.res, E.eval]; decide
  have hu8x10 : u8.getReg .x10 = BitVec.ofNat 64 (q / 8400) := by
    simp only [hu8, SymState.toState_getReg, usS325.res, RegFile.get, E.eval, BinOp.eval,
      hr7 .x10 (by simp), hu6x10, hr7 .x5 (by simp), hu6x5]
    rw [rv64_divu_ofNat' _ _ (by omega) (by norm_num) (by norm_num), Nat.div_div_eq_div_mul]
  have hfr8 := hfr7.step hsp (c := [.x10]) (by decide) (by decide) hr8 (fun a _ => hm8 a)
  have hu8x6 : u8.getReg .x6 = u2.getReg .x6 := by rw [hr8 .x6 (by decide), hr7 .x6 (by simp), hu6x6]
  -- 326: `sb a0, 0(t1)` -> `HIDIG[170]`
  obtain ⟨u9, hs9, hpc9, hm9, hr9⟩ := step_sb codeAt_us 326 0x00a30023#32 (rs1 := .x6) (rs2 := .x10) (off := 0#12)
    rfl rfl u8 hu8pc (by rw [hu8x6, hA 0 (by norm_num)]; exact hvalid 0 (by norm_num))
  rw [hu8x6, hA 0 (by norm_num), hu8x10] at hm9
  have hfr9 := hfr8.step hsp (c := []) (by decide) (by decide) hr9 (fun a ha => by
    rw [hm9]; exact hsbF _ 0 _ (by norm_num) a ha)
  -- 327: `j 34`
  have hst10 := symRun_reloc usS327 usI327 (CodeAt.sub codeAt_us 327 1 (by decide)) u9 hpc9 trivial
  set v := usS327.res.st.toState u9 (usS327.res.pc.eval u9 + (pcU 327 - 0x1000#64)) with hv
  have hr10 : RegsPreserved [] u9 v := SymState.regsPreserved usP327 u9 _
  have hm10 : ∀ a, v.getMem a = u9.getMem a := SymState.memEq_of_nil usM327 u9 _
  -- memory bookkeeping
  have hfar : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → v.getMem a = u1.getMem a := by
    intro a ha
    rw [hm10, hm9, hidig_store_frame (by norm_num) _ _ a ha, hm8, hm7, hidig_store_frame (by norm_num) _ _ a ha, hm6,
      hm5, hidig_store_frame (by norm_num) _ _ a ha, hm4, hm3, hidig_store_frame (by norm_num) _ _ a ha, hm2]
  have hb : ∀ {w w' : MachineState}, (∀ a, w'.getMem a = w.getMem a) → ∀ B, w'.getByte B = w.getByte B :=
    fun h B => getByte_congr h B
  have hne : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j → hidigA (170 + i) ≠ hidigA (170 + j) :=
    fun i j hi hj h => hidigA_ne (by omega) (by omega) (by omega)
  have hbt : ∀ n : Nat, n < 256 → ((BitVec.ofNat 64 n).truncate 8).toNat = n := fun n hn =>
    bv_truncate8_ofNat_toNat hn
  have hdq : ∀ e : Nat, e < 4 → hdig V e = (q / hiProd e) % htCarrySqRadix e := fun e he => hdig_sq V he
  obtain ⟨p0, p1, p2, p3⟩ := hiProd_sq
  obtain ⟨r0, r1, r2, r3⟩ := sqRad
  refine ⟨v, Steps.of_eq (hst0.trans hs1 |>.trans hst2 |>.trans hs3 |>.trans hst4 |>.trans hs5 |>.trans hst6
    |>.trans hs7 |>.trans hst8 |>.trans hs9 |>.trans hst10) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS327.res, E.eval]; decide
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen], (FracCodec.divModLimbs32_ok hSQ
      (by unfold SQP; norm_num) hok).1, LimbsAt.of_getMem hla1 (fun a h1 h2 => hfar a (Or.inl h2)), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul]; rfl
  · intro j hj hor
    have hj4 : 170 ≤ j ∧ j < 174 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, j = 170 + k := ⟨j - 170, by omega⟩
    have hk : k < 4 := by omega
    rw [hb hm10]
    interval_cases k
    · rw [getByte_sb_eq hm9, hbt _ (by omega), show hidE (170 + 0) = 3 from rfl, hdq 3 (by norm_num), p3, r3,
        Nat.mod_eq_of_lt (by omega)]
    · rw [getByte_sb_ne hm9 (hne 1 0 (by norm_num) (by norm_num) (by norm_num)), hb hm8,
        getByte_sb_ne hm7 (hne 1 3 (by norm_num) (by norm_num) (by norm_num)), hb hm6,
        getByte_sb_ne hm5 (hne 1 2 (by norm_num) (by norm_num) (by norm_num)), hb hm4, getByte_sb_eq hm3,
        hbt _ (by omega), show hidE (170 + 1) = 0 from rfl, hdq 0 (by norm_num), p0, r0, Nat.div_one]
    · rw [getByte_sb_ne hm9 (hne 2 0 (by norm_num) (by norm_num) (by norm_num)), hb hm8,
        getByte_sb_ne hm7 (hne 2 3 (by norm_num) (by norm_num) (by norm_num)), hb hm6, getByte_sb_eq hm5,
        hbt _ (by omega), show hidE (170 + 2) = 1 from rfl, hdq 1 (by norm_num), p1, r1]
    · rw [getByte_sb_ne hm9 (hne 3 0 (by norm_num) (by norm_num) (by norm_num)), hb hm8, getByte_sb_eq hm7,
        hbt _ (by omega), show hidE (170 + 3) = 2 from rfl, hdq 2 (by norm_num), p2, r2]
  · intro l hl; rw [hfar _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]
    exact hctr l hl
  · exact hfr9.step hsp (c := []) (by decide) (by decide) hr10 (fun a _ => hm10 a)

/-- Slot digits: `HIDIG[4k + m]` (`hidE = 4k + m + 4`) is digit `m` of chunk `k` of `V / (CTRP · SQP)` (base `150`). -/
theorem hdig_chunk0 (V k m : Nat) (hk : k < 3) (hm : m < 4) :
    hdig V (hidE (0 + 4 * k + m)) = ((V / (CTRP * SQP * 150 ^ (4 * k))) % 150 ^ 4 / 150 ^ m) % 150 := by
  have hE : hidE (0 + 4 * k + m) = 4 * k + m + 4 := by unfold hidE; rw [if_pos (by omega)] <;> omega
  rw [chunkDigit _ _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * SQP), ← pow_add, hE,
    hdig_g0 V (by omega) (by omega), show 4 * k + m + 4 - 4 = 4 * k + m by omega]

/-- Chain / Merkle digits: `HIDIG[13 + 5k + m]` (`hidE = 5k + m + 17`) is digit `m` of chunk `k` of
    `V / (CTRP · SQP · 150¹³)` (base `69`). -/
theorem hdig_chunk1 (V k m : Nat) (hk : k < 31) (hm : m < 5) :
    hdig V (hidE (13 + 5 * k + m)) = ((V / (CTRP * SQP * 150 ^ 13 * 69 ^ (5 * k))) % 69 ^ 5 / 69 ^ m) % 69 := by
  have hE : hidE (13 + 5 * k + m) = 5 * k + m + 17 := by unfold hidE; rw [if_pos (by omega)] <;> omega
  rw [chunkDigit _ _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * SQP * 150 ^ 13), ← pow_add, hE,
    hdig_g1 V (by omega), show 5 * k + m + 17 - 17 = 5 * k + m by omega]

theorem chunkD_val0 : (506250000 : Nat) = 150 ^ 4 := by norm_num
theorem chunkD_val1 : (1564031349 : Nat) = 69 ^ 5 := by norm_num

theorem us_split_iter0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c m : Nat) (ls : List Nat)
    (hk : k < 3) (hm : m < 4) (hc : c = (V / (CTRP * SQP * 150 ^ (4 * k))) % 150 ^ 4)
    (u : MachineState) (hpc : u.pc = pcU 42) (hinv : SplitInv s0 V 150 0 4 3 k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 4 then pcU 48 else pcU 42) ∧
      SplitInv s0 V 150 0 4 3 k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hct, hfr⟩ := hinv
  have hc4 : c < 150 ^ 4 := by rw [hc]; exact Nat.mod_lt _ (by positivity)
  have hcm : c / 150 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS42 usI42 (CodeAt.sub codeAt_us 42 1 (by decide)) u hpc trivial
  set u0 := usS42.res.st.toState u (usS42.res.pc.eval u + (pcU 42 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP42 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM42 u _
  have hu0pc : u0.pc = pcU 43 := by simp only [hu0, SymState.toState_pc, usS42.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 150 ^ m) % 150) := by
    simp only [hu0, SymState.toState_getReg, usS42.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (0 + 4 * k + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 43 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (0 + 4 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS44 usI44 (CodeAt.sub codeAt_us 44 4 (by decide)) u1 hpc1 trivial
  set v := usS44.res.st.toState u1 (usS44.res.pc.eval u1 + (pcU 44 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP44 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM44 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (4 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (m + 1)) := by
    rw [show 4 - m = (4 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS44.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = 4
    · rw [if_pos h0, show 4 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (4 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS44.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS44.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS44.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj hor
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = 0 + 4 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat (by omega), hc]
      exact (hdig_chunk0 V k m hk hm).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j hj (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k c : Nat) (ls : List Nat)
    (hk : k < 3) (hc : c = (V / (CTRP * SQP * 150 ^ (4 * k))) % 150 ^ 4) :
    ∀ n m, m + n = 4 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 42 → SplitInv s0 V 150 0 4 3 k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 48 ∧ SplitInv s0 V 150 0 4 3 k c 4 ls v := by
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
    (u : MachineState) (hpc : u.pc = pcU 37) (hinv : ChunkInv s0 V 150 0 4 3 (CTRP * SQP) k u) :
    ∃ v, Steps verifyImage u 370 616 v ∧ v.pc = (if k + 1 = 3 then pcU 50 else pcU 37) ∧
      ChunkInv s0 V 150 0 4 3 (CTRP * SQP) (k + 1) v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS37 usI37 (CodeAt.sub codeAt_us 37 2 (by decide)) u hpc trivial
  set u0 := usS37.res.st.toState u (usS37.res.pc.eval u + (pcU 37 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP37 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM37 u _
  have hu0pc : u0.pc = pcU 39 := by simp only [hu0, SymState.toState_pc, usS37.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 506250000 := by
    simp only [hu0, SymState.toState_getReg, usS37.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 39 0xf29ff0ef#32 0x1fff28#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 506250000 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS40 usI40 (CodeAt.sub codeAt_us 40 2 (by decide)) u1 hpc1 trivial
  set u2 := usS40.res.st.toState u1 (usS40.res.pc.eval u1 + (pcU 40 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP40 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM40 u1 _
  have hu2pc : u2.pc = pcU 42 := by simp only [hu2, SymState.toState_pc, usS40.res, E.eval]; decide
  have hD0 : 0 < 506250000 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / (CTRP * SQP * 150 ^ (4 * k))) % 150 ^ 4 with hc
  have hsplit : SplitInv s0 V 150 0 4 3 k c 0 (FracCodec.divModLimbs32 506250000 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS40.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS40.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, chunkD_val0, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · intro j hj hor
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j hj (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, h35, h37, h310, h39, h318, hla3, hhd3, hct3, hfr3⟩ :=
    us_split_loop0 s0 hsp V k c _ hk rfl 4 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS48 usI48 (CodeAt.sub codeAt_us 48 2 (by decide)) u3 hpc3 trivial
  set v := usS48.res.st.toState u3 (usS48.res.pc.eval u3 + (pcU 48 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP48 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM48 u3 _
  have hk1bv : BitVec.ofNat 64 (3 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (3 - (k + 1)) := by
    rw [show 3 - k = (3 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [hv, SymState.toState_pc, usS48.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = 3
    · rw [if_pos h0, show 3 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (3 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + 0 + 4 * k + 4 = 0x4900 + 0 + 4 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS48.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1, LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, chunkD_val0, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * SQP) (150 ^ (4 * k)) (150 ^ 4), ← pow_add,
      show 4 * k + 4 = 4 * (k + 1) by ring]
  · intro j hj hor; rw [getByte_congr hm4]; exact hhd3 j hj (by omega)
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop0 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) :
    ∀ m k, k + m = 3 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 37 → ChunkInv s0 V 150 0 4 3 (CTRP * SQP) k u →
      ∃ v, Steps verifyImage u (370 * m) (616 * m) v ∧ v.pc = pcU 50 ∧
        ChunkInv s0 V 150 0 4 3 (CTRP * SQP) 3 v := by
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

theorem us_split_iter1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V j0 N k c m : Nat) (ls : List Nat)
    (hj0 : j0 + 5 * k + 5 ≤ 179) (hgap : j0 + 5 * k + 5 ≤ 170 ∨ 174 ≤ j0 + 5 * k) (hm : m < 5) (hc5 : c < 69 ^ 5)
    (hdg : ∀ m < 5, hdig V (hidE (j0 + 5 * k + m)) = (c / 69 ^ m) % 69)
    (u : MachineState) (hpc : u.pc = pcU 60) (hinv : SplitInv s0 V 69 j0 5 N k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 5 then pcU 66 else pcU 60) ∧
      SplitInv s0 V 69 j0 5 N k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hct, hfr⟩ := hinv
  have hcm : c / 69 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS60 usI60 (CodeAt.sub codeAt_us 60 1 (by decide)) u hpc trivial
  set u0 := usS60.res.st.toState u (usS60.res.pc.eval u + (pcU 60 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP60 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM60 u _
  have hu0pc : u0.pc = pcU 61 := by simp only [hu0, SymState.toState_pc, usS60.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 69 ^ m) % 69) := by
    simp only [hu0, SymState.toState_getReg, usS60.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (j0 + 5 * k + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 61 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (j0 + 5 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS62 usI62 (CodeAt.sub codeAt_us 62 4 (by decide)) u1 hpc1 trivial
  set v := usS62.res.st.toState u1 (usS62.res.pc.eval u1 + (pcU 62 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP62 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM62 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (5 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (5 - (m + 1)) := by
    rw [show 5 - m = (5 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS62.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = 5
    · rw [if_pos h0, show 5 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (5 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS62.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS62.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS62.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj hor
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = j0 + 5 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat (by omega)]
      exact (hdg m hm).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j hj (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V j0 N k c : Nat) (ls : List Nat)
    (hj0 : j0 + 5 * k + 5 ≤ 179) (hgap : j0 + 5 * k + 5 ≤ 170 ∨ 174 ≤ j0 + 5 * k) (hc5 : c < 69 ^ 5)
    (hdg : ∀ m < 5, hdig V (hidE (j0 + 5 * k + m)) = (c / 69 ^ m) % 69) :
    ∀ n m, m + n = 5 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 60 → SplitInv s0 V 69 j0 5 N k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 66 ∧ SplitInv s0 V 69 j0 5 N k c 5 ls v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter1 s0 hsp V j0 N k c m ls hj0 hgap (by omega) hc5 hdg u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hk5 : m + 1 = 5 := by omega
      rw [if_pos hk5] at hpc1; rw [hk5] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_split_iter2 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V j0 N k c m : Nat) (ls : List Nat)
    (hj0 : j0 + 5 * k + 5 ≤ 179) (hgap : j0 + 5 * k + 5 ≤ 170 ∨ 174 ≤ j0 + 5 * k) (hm : m < 5) (hc5 : c < 69 ^ 5)
    (hdg : ∀ m < 5, hdig V (hidE (j0 + 5 * k + m)) = (c / 69 ^ m) % 69)
    (u : MachineState) (hpc : u.pc = pcU 342) (hinv : SplitInv s0 V 69 j0 5 N k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = 5 then pcU 348 else pcU 342) ∧
      SplitInv s0 V 69 j0 5 N k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, hla, hhd, hct, hfr⟩ := hinv
  have hcm : c / 69 ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hst0 := symRun_reloc usS342 usI342 (CodeAt.sub codeAt_us 342 1 (by decide)) u hpc trivial
  set u0 := usS342.res.st.toState u (usS342.res.pc.eval u + (pcU 342 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP342 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM342 u _
  have hu0pc : u0.pc = pcU 343 := by simp only [hu0, SymState.toState_pc, usS342.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / 69 ^ m) % 69) := by
    simp only [hu0, SymState.toState_getReg, usS342.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm (by norm_num) (by norm_num)
  have hu0x9 : u0.getReg .x9 = hidigA (j0 + 5 * k + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 343 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (j0 + 5 * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS344 usI344 (CodeAt.sub codeAt_us 344 4 (by decide)) u1 hpc1 trivial
  set v := usS344.res.st.toState u1 (usS344.res.pc.eval u1 + (pcU 344 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP344 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM344 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (5 - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (5 - (m + 1)) := by
    rw [show 5 - m = (5 - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS344.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = 5
    · rw [if_pos h0, show 5 - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (5 - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS344.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS344.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm (by norm_num) (by norm_num), Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS344.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj hor
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = j0 + 5 * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat (by omega)]
      exact (hdg m hm).symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j hj (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop2 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V j0 N k c : Nat) (ls : List Nat)
    (hj0 : j0 + 5 * k + 5 ≤ 179) (hgap : j0 + 5 * k + 5 ≤ 170 ∨ 174 ≤ j0 + 5 * k) (hc5 : c < 69 ^ 5)
    (hdg : ∀ m < 5, hdig V (hidE (j0 + 5 * k + m)) = (c / 69 ^ m) % 69) :
    ∀ n m, m + n = 5 → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 342 → SplitInv s0 V 69 j0 5 N k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 348 ∧ SplitInv s0 V 69 j0 5 N k c 5 ls v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter2 s0 hsp V j0 N k c m ls hj0 hgap (by omega) hc5 hdg u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hk5 : m + 1 = 5 := by omega
      rw [if_pos hk5] at hpc1; rw [hk5] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V k : Nat) (hk : k < 31)
    (u : MachineState) (hpc : u.pc = pcU 55) (hinv : ChunkInv s0 V 69 13 5 31 (CTRP * SQP * 150 ^ 13) k u) :
    ∃ v, Steps verifyImage u 376 628 v ∧ v.pc = (if k + 1 = 31 then pcU 68 else pcU 55) ∧
      ChunkInv s0 V 69 13 5 31 (CTRP * SQP * 150 ^ 13) (k + 1) v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hst0 := symRun_reloc usS55 usI55 (CodeAt.sub codeAt_us 55 2 (by decide)) u hpc trivial
  set u0 := usS55.res.st.toState u (usS55.res.pc.eval u + (pcU 55 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP55 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM55 u _
  have hu0pc : u0.pc = pcU 57 := by simp only [hu0, SymState.toState_pc, usS55.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 1564031349 := by
    simp only [hu0, SymState.toState_getReg, usS55.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 57 0xee1ff0ef#32 0x1ffee0#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 1564031349 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS58 usI58 (CodeAt.sub codeAt_us 58 2 (by decide)) u1 hpc1 trivial
  set u2 := usS58.res.st.toState u1 (usS58.res.pc.eval u1 + (pcU 58 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP58 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM58 u1 _
  have hu2pc : u2.pc = pcU 60 := by simp only [hu2, SymState.toState_pc, usS58.res, E.eval]; decide
  have hD0 : 0 < 1564031349 := by norm_num
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / ((CTRP * SQP * 150 ^ 13) * 69 ^ (5 * k))) % 69 ^ 5 with hc
  have hsplit : SplitInv s0 V 69 13 5 31 k c 0 (FracCodec.divModLimbs32 1564031349 ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS58.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu2, SymState.toState_getReg, usS58.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, chunkD_val1, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · intro j hj hor
      rw [getByte_congr hm2]; unfold MachineState.getByte
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j hj (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, h35, h37, h310, h39, h318, hla3, hhd3, hct3, hfr3⟩ :=
    us_split_loop1 s0 hsp V 13 31 k c _ (by omega) (Or.inl (by omega)) (Nat.mod_lt _ (by positivity))
      (fun m hm => by rw [hc]; exact hdig_chunk1 V k m hk hm) 5 0 rfl (by norm_num) u2 hu2pc hsplit
  have hst4 := symRun_reloc usS66 usI66 (CodeAt.sub codeAt_us 66 2 (by decide)) u3 hpc3 trivial
  set v := usS66.res.st.toState u3 (usS66.res.pc.eval u3 + (pcU 66 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP66 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM66 u3 _
  have hk1bv : BitVec.ofNat 64 (31 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (31 - (k + 1)) := by
    rw [show 31 - k = (31 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [hv, SymState.toState_pc, usS66.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = 31
    · rw [if_pos h0, show 31 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (31 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + 13 + 5 * k + 5 = 0x4900 + 13 + 5 * (k + 1) by omega]
  · simp only [hv, SymState.toState_getReg, usS66.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by norm_num) hok).1, LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, chunkD_val1, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * SQP * 150 ^ 13) (69 ^ (5 * k)) (69 ^ 5),
      ← pow_add, show 5 * k + 5 = 5 * (k + 1) by ring]
  · intro j hj hor; rw [getByte_congr hm4]; exact hhd3 j hj (by omega)
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) :
    ∀ m k, k + m = 31 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 55 →
      ChunkInv s0 V 69 13 5 31 (CTRP * SQP * 150 ^ 13) k u →
      ∃ v, Steps verifyImage u (376 * m) (628 * m) v ∧ v.pc = pcU 68 ∧
        ChunkInv s0 V 69 13 5 31 (CTRP * SQP * 150 ^ 13) 31 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_chunk_iter1 s0 hsp V k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 31 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-- Phase 3 (words `34..67`): `usB34`, `3` chunks of `150⁴` + leftover digit `12` (`HIDIG[0..13)` = the step-1
    digits), then `31` chunks of `69⁵` (`HIDIG[13..168)`); ends at word `68` (`j us69t`). -/
theorem us_chunks (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 34)
    (hl : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
      FracCodec.ofLimbs ls = V / (CTRP * SQP))
    (hhd : HidigAt u V 0) (hctr2 : CtrsAt u V) (hfr2 : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 13113 21885 v ∧ v.pc = pcU 68 ∧
      ChunkInv s0 V 69 13 5 31 (CTRP * SQP * 150 ^ 13) 31 v := by
  obtain ⟨ls2, hlen2, hok2, hla2, hval2⟩ := hl
  have hst3 := symRun_reloc usS34 usI34 (CodeAt.sub codeAt_us 34 3 (by decide)) u hpc trivial
  set t3 := usS34.res.st.toState u (usS34.res.pc.eval u + (pcU 34 - 0x1000#64)) with ht3
  have hr3 : RegsPreserved [.x9, .x18] u t3 := SymState.regsPreserved usP34 u _
  have hm3 : ∀ a, t3.getMem a = u.getMem a := SymState.memEq_of_nil usM34 u _
  have hpc3 : t3.pc = pcU 37 := by simp only [ht3, SymState.toState_pc, usS34.res, E.eval]; decide
  have hinv3 : ChunkInv s0 V 150 0 4 3 (CTRP * SQP) 0 t3 := by
    refine ⟨?_, ?_, ⟨ls2, hlen2, hok2, LimbsAt.of_getMem hla2 (fun a _ _ => hm3 a), ?_⟩,
      fun j hj hor => by rw [getByte_congr hm3]; exact hhd j hj hor,
      fun l hl => by rw [hm3]; exact hctr2 l hl,
      hfr2.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
    · simp only [ht3, SymState.toState_getReg, usS34.res, RegFile.get, E.eval] <;> try rfl
    · simp only [ht3, SymState.toState_getReg, usS34.res, RegFile.get, E.eval] <;> try rfl
    · rw [hval2, Nat.mul_zero, pow_zero, Nat.mul_one]
  obtain ⟨t4, hs4, hpc4, ⟨h49, _, ⟨ls4, hlen4, hok4, hla4, hval4⟩, hhd4, hct4, hfr4⟩⟩ :=
    us_chunk_loop0 s0 hsp V 3 0 rfl (by norm_num) t3 hpc3 hinv3
  -- leftover digit 12 (`divmod 150` -> `HIDIG[12]`)
  have hst4a := symRun_reloc usS50 usI50 (CodeAt.sub codeAt_us 50 1 (by decide)) t4 hpc4 trivial
  set t4a := usS50.res.st.toState t4 (usS50.res.pc.eval t4 + (pcU 50 - 0x1000#64)) with ht4a
  have hr4a : RegsPreserved [.x10] t4 t4a := SymState.regsPreserved usP50 t4 _
  have hm4a : ∀ a, t4a.getMem a = t4.getMem a := SymState.memEq_of_nil usM50 t4 _
  have hpc4a : t4a.pc = pcU 51 := by simp only [ht4a, SymState.toState_pc, usS50.res, E.eval]; decide
  have ht4a10 : t4a.getReg .x10 = BitVec.ofNat 64 150 := by
    simp only [ht4a, SymState.toState_getReg, usS50.res, RegFile.get, E.eval] <;> try rfl
  have hfr4a := hfr4.step hsp (c := [.x10]) (by decide) (by decide) hr4a (fun a _ => hm4a a)
  obtain ⟨t4b, hs4b, hpc4b, hla4b, ha4b, hr4b, hm4b, hfr4b⟩ := us_call_divmod s0 hsp 51 0xef9ff0ef#32 0x1ffef8#21
    rfl rfl (by decide) (by norm_num) t4a hpc4a hfr4a 150 (by norm_num) (by norm_num) ls4 hlen4 hok4
    (fun i hi => by rw [getWord32_congr hm4a]; exact hla4 i hi) ht4a10
  have ht4bx9 : t4b.getReg .x9 = hidigA 12 := by
    rw [hr4b .x9 (by decide), hr4a .x9 (by decide), h49]; unfold hidigA; congr 1
  obtain ⟨t4c, hs4c, hpc4c, hm4c, hr4c⟩ := step_sb codeAt_us 52 0x00a48023#32 (rs1 := .x9) (rs2 := .x10) (off := 0#12)
    rfl rfl t4b hpc4b (by
      rw [ht4bx9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse4b : t4b.getReg .x9 + signExtend12 0#12 = hidigA 12 := by
    rw [ht4bx9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hfr4c := hfr4b.step hsp (c := []) (by decide) (by decide) hr4c (fun a ha => by
    rw [hm4c, hse4b]; exact hidig_store_frame (by omega) _ _ a (by
      have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
  have hst5 := symRun_reloc usS53 usI53 (CodeAt.sub codeAt_us 53 2 (by decide)) t4c hpc4c trivial
  set t5 := usS53.res.st.toState t4c (usS53.res.pc.eval t4c + (pcU 53 - 0x1000#64)) with ht5
  have hr5 : RegsPreserved [.x9, .x18] t4c t5 := SymState.regsPreserved usP53 t4c _
  have hm5 : ∀ a, t5.getMem a = t4c.getMem a := SymState.memEq_of_nil usM53 t4c _
  have hpc5 : t5.pc = pcU 55 := by simp only [ht5, SymState.toState_pc, usS53.res, E.eval]; decide
  obtain ⟨hq4, hrm4⟩ := FracCodec.divModLimbs32_spec (by norm_num : 0 < 150) ls4
  have h12 : hdig V (hidE 12) = (V / (CTRP * SQP * 150 ^ (4 * 3))) % 150 :=
    hdig_g0 V (e := 16) (by norm_num) (by norm_num)
  have hinv5 : ChunkInv s0 V 69 13 5 31 (CTRP * SQP * 150 ^ 13) 0 t5 := by
    refine ⟨?_, ?_, ⟨_, by rw [FracCodec.length_divModLimbs32, hlen4],
      (FracCodec.divModLimbs32_ok (by norm_num) (by norm_num) hok4).1,
      LimbsAt.of_getMem hla4b (fun a h1 h2 => by
        rw [hm5, hm4c, hse4b, hidig_store_frame (by omega) _ _ a (Or.inl (by omega))]), ?_⟩, ?_, ?_,
      hfr4c.step hsp (c := [.x9, .x18]) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
    · simp only [ht5, SymState.toState_getReg, usS53.res, RegFile.get, E.eval, BinOp.eval,
        hr4c .x9 (by decide), ht4bx9, hidigA, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    · simp only [ht5, SymState.toState_getReg, usS53.res, RegFile.get, E.eval] <;> try rfl
    · rw [hq4, hval4, Nat.div_div_eq_div_mul]; congr 1 <;> ring
    · intro j hj hor
      rw [getByte_congr hm5, getByte_congr hm4c, hse4b]
      by_cases hj12 : j = 12
      · subst hj12
        rw [getByte_setByte_eq, ha4b, hrm4, hval4,
          bv_truncate8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by positivity)) (by norm_num)), h12]
      · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hj12)]
        unfold MachineState.getByte
        rw [hm4b _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
        have := hhd4 j hj (by omega); unfold MachineState.getByte at this; rw [← this, hm4a]
    · intro l hl
      rw [hm5, hm4c, hse4b, hidig_store_frame (by omega) _ _ _ (Or.inl (by rw [ctrW_toNat hl]; omega)),
        hm4b _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm4a]
      exact hct4 l hl
  obtain ⟨t6, hs6, hpc6, hinv6⟩ := us_chunk_loop1 s0 hsp V 31 0 rfl (by norm_num) t5 hpc5 hinv5
  exact ⟨t6, Steps.of_eq (hst3.trans hs4 |>.trans hst4a |>.trans hs4b |>.trans hs4c |>.trans hst5 |>.trans hs6)
    rfl rfl, hpc6, hinv6⟩

theorem hiProd_179 : hiProd 179 = SQP * 150 ^ 13 * 69 ^ 162 := by
  rw [hiProd_of_ge4 (by norm_num), if_neg (by norm_num)]

/-- `HIDIG[168]` (Merkle slot `30`): the low digit of the `69²` chunk. -/
theorem us69_d168 (V : Nat) :
    hdig V (hidE 168) = (V / (CTRP * SQP * 150 ^ 13 * 69 ^ (5 * 31)) % 4761) % 69 := by
  rw [show hidE 168 = 172 from rfl, hdig_g1 V (by norm_num), Nat.mod_mod_of_dvd _ (by norm_num : 69 ∣ 4761),
    show 172 - 17 = 5 * 31 from rfl]

/-- `HIDIG[169]` (Merkle slot `31`): the high digit of the `69²` chunk. -/
theorem us69_d169 (V : Nat) :
    hdig V (hidE 169) = (V / (CTRP * SQP * 150 ^ 13 * 69 ^ (5 * 31)) % 4761) / 69 := by
  rw [show hidE 169 = 173 from rfl, hdig_g1 V (by norm_num), show (4761 : Nat) = 69 * 69 from rfl,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, show 173 - 17 = 5 * 31 + 1 from rfl, pow_succ (69 : Nat) (5 * 31),
    Nat.mul_assoc (CTRP * SQP * 150 ^ 13)]

/-- `HIDIG[174 + m]` (Merkle slots `36..40`): digit `m` of the final `69⁵` chunk. -/
theorem us69_digit (V m : Nat) (hm : m < 5) :
    hdig V (hidE (174 + 5 * 0 + m)) =
      ((V / (CTRP * SQP * 150 ^ 13 * 69 ^ (5 * 31)) / 4761) % 69 ^ 5 / 69 ^ m) % 69 := by
  rw [chunkDigit _ _ _ _ hm, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    show hidE (174 + 5 * 0 + m) = 174 + m by
      unfold hidE; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] <;> omega,
    hdig_g1 V (by omega), show 174 + m - 17 = 5 * 31 + 2 + m by omega, pow_add, pow_add]
  congr 2; ring

set_option maxHeartbeats 1000000 in
/-- `j us69t` (word `68`) + the stub `us69t` (`328..348`): the `69²` chunk (`HIDIG[168..170)`, Merkle slots `30, 31`)
    and the final `69⁵` chunk (`HIDIG[174..179)`, Merkle slots `36..40`; the `sq` bytes `[170, 174)` are skipped),
    then `j 72`. -/
theorem us_69t (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 68) (hinv : ChunkInv s0 V 69 13 5 31 (CTRP * SQP * 150 ^ 13) 31 u) :
    ∃ v, Steps verifyImage u 724 1204 v ∧ v.pc = pcU 72 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / smallRadices.prod) ∧
      HidigAt v V 179 ∧ CtrsAt v V ∧ UsFrame s0 v := by
  obtain ⟨h9, h18, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hsbF : ∀ (w : MachineState) (j : Nat) (x : BitVec 8), j < 179 → ∀ a : Word,
      (∀ rng ∈ usRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → (w.setByte (hidigA j) x).getMem a = w.getMem a :=
    fun w j x hj a ha => hidig_store_frame (by omega) _ _ a (by
      have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega)
  -- 68: `j us69t`
  have hst0 := symRun_reloc usS68 usI68 (CodeAt.sub codeAt_us 68 1 (by decide)) u hpc trivial
  set u0 := usS68.res.st.toState u (usS68.res.pc.eval u + (pcU 68 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved usP68 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM68 u _
  have hu0pc : u0.pc = pcU 328 := by simp only [hu0, SymState.toState_pc, usS68.res, E.eval]; decide
  -- 328..329: `a0 = 69²`
  have hst1 := symRun_reloc usS328 usI328 (CodeAt.sub codeAt_us 328 2 (by decide)) u0 hu0pc trivial
  set u1 := usS328.res.st.toState u0 (usS328.res.pc.eval u0 + (pcU 328 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved usP328 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil usM328 u0 _
  have hu1pc : u1.pc = pcU 330 := by simp only [hu1, SymState.toState_pc, usS328.res, E.eval]; decide
  have hu1a0 : u1.getReg .x10 = BitVec.ofNat 64 4761 := by
    simp only [hu1, SymState.toState_getReg, usS328.res, RegFile.get, E.eval] <;> try rfl
  have hfr1 := (hfr.step hsp (c := []) (by decide) (by decide) hr0 (fun a _ => hm0 a)).step hsp (c := [.x10])
    (by decide) (by decide) hr1 (fun a _ => hm1 a)
  -- 330: `divmod_limbs(69²)`
  obtain ⟨u2, hs2, hpc2, hla2, ha2, hr2, hm2, hfr2⟩ := us_call_divmod s0 hsp 330 0xa9dff0ef#32 0x1ffa9c#21 rfl rfl
    (by decide) (by norm_num) u1 hu1pc hfr1 4761 (by norm_num) (by norm_num) ls hlen hok
    (fun i hi => by rw [getWord32_congr hm1, getWord32_congr hm0]; exact hla i hi) hu1a0
  obtain ⟨hq2, hrm2⟩ := FracCodec.divModLimbs32_spec (by norm_num : 0 < 4761) ls
  set Q := V / (CTRP * SQP * 150 ^ 13 * 69 ^ (5 * 31)) with hQ
  have hu2a0 : u2.getReg .x10 = BitVec.ofNat 64 (Q % 4761) := by rw [ha2, hrm2, hval]
  have hrlt : Q % 4761 < 4761 := Nat.mod_lt _ (by norm_num)
  have hu2x9 : u2.getReg .x9 = hidigA 168 := by
    rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by simp), h9]; rfl
  -- 331..332: `t0 = 69`, `t1 = r % 69`
  have hst3 := symRun_reloc usS331 usI331 (CodeAt.sub codeAt_us 331 2 (by decide)) u2 hpc2 trivial
  set u3 := usS331.res.st.toState u2 (usS331.res.pc.eval u2 + (pcU 331 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x5, .x6] u2 u3 := SymState.regsPreserved usP331 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil usM331 u2 _
  have hu3pc : u3.pc = pcU 333 := by simp only [hu3, SymState.toState_pc, usS331.res, E.eval]; decide
  have hu3x6 : u3.getReg .x6 = BitVec.ofNat 64 (Q % 4761 % 69) := by
    simp only [hu3, SymState.toState_getReg, usS331.res, RegFile.get, E.eval, BinOp.eval, hu2a0]
    exact rv64_remu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)
  have hu3x5 : u3.getReg .x5 = BitVec.ofNat 64 69 := by
    simp only [hu3, SymState.toState_getReg, usS331.res, RegFile.get, E.eval] <;> try rfl
  have hu3x9 : u3.getReg .x9 = hidigA 168 := by rw [hr3 .x9 (by decide), hu2x9]
  have hfr3 := hfr2.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  -- 333: `sb t1, 0(s1)` -> `HIDIG[168]`
  obtain ⟨u4, hs4, hpc4, hm4, hr4⟩ := step_sb codeAt_us 333 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u3 hu3pc (by rw [hu3x9]; decide)
  rw [hu3x9, hu3x6, show hidigA 168 + signExtend12 0#12 = hidigA 168 by decide] at hm4
  have hfr4 := hfr3.step hsp (c := []) (by decide) (by decide) hr4 (fun a ha => by
    rw [hm4]; exact hsbF _ 168 _ (by norm_num) a ha)
  -- 334: `a0 = r / 69`
  have hst5 := symRun_reloc usS334 usI334 (CodeAt.sub codeAt_us 334 1 (by decide)) u4 hpc4 trivial
  set u5 := usS334.res.st.toState u4 (usS334.res.pc.eval u4 + (pcU 334 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x10] u4 u5 := SymState.regsPreserved usP334 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil usM334 u4 _
  have hu5pc : u5.pc = pcU 335 := by simp only [hu5, SymState.toState_pc, usS334.res, E.eval]; decide
  have hu5x10 : u5.getReg .x10 = BitVec.ofNat 64 (Q % 4761 / 69) := by
    simp only [hu5, SymState.toState_getReg, usS334.res, RegFile.get, E.eval, BinOp.eval, hr4 .x10 (by simp),
      hr3 .x10 (by decide), hu2a0, hr4 .x5 (by simp), hu3x5]
    exact rv64_divu_ofNat' _ _ (by omega) (by norm_num) (by norm_num)
  have hu5x9 : u5.getReg .x9 = hidigA 168 := by rw [hr5 .x9 (by decide), hr4 .x9 (by simp), hu3x9]
  have hfr5 := hfr4.step hsp (c := [.x10]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  -- 335: `sb a0, 1(s1)` -> `HIDIG[169]`
  obtain ⟨u6, hs6, hpc6, hm6, hr6⟩ := step_sb codeAt_us 335 0x00a480a3#32 (rs1 := .x9) (rs2 := .x10) (off := 1#12)
    rfl rfl u5 hu5pc (by rw [hu5x9]; decide)
  rw [hu5x9, hu5x10, show hidigA 168 + signExtend12 1#12 = hidigA 169 by decide] at hm6
  have hfr6 := hfr5.step hsp (c := []) (by decide) (by decide) hr6 (fun a ha => by
    rw [hm6]; exact hsbF _ 169 _ (by norm_num) a ha)
  -- 336..338: `s1 += 6` (skip the `sq` bytes), `a0 = 69⁵`
  have hst7 := symRun_reloc usS336 usI336 (CodeAt.sub codeAt_us 336 3 (by decide)) u6 hpc6 trivial
  set u7 := usS336.res.st.toState u6 (usS336.res.pc.eval u6 + (pcU 336 - 0x1000#64)) with hu7
  have hr7 : RegsPreserved [.x9, .x10] u6 u7 := SymState.regsPreserved usP336 u6 _
  have hm7 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil usM336 u6 _
  have hu7pc : u7.pc = pcU 339 := by simp only [hu7, SymState.toState_pc, usS336.res, E.eval]; decide
  have hu7x10 : u7.getReg .x10 = BitVec.ofNat 64 1564031349 := by
    simp only [hu7, SymState.toState_getReg, usS336.res, RegFile.get, E.eval] <;> try rfl
  have hu7x9 : u7.getReg .x9 = BitVec.ofNat 64 (0x4900 + 174 + 5 * 0 + 0) := by
    simp only [hu7, SymState.toState_getReg, usS336.res, RegFile.get, E.eval, BinOp.eval, hr6 .x9 (by simp), hu5x9]
    decide
  have hfr7 := hfr6.step hsp (c := [.x9, .x10]) (by decide) (by decide) hr7 (fun a _ => hm7 a)
  -- limbs `ls2 = ls / 69²` survive the two byte stores
  have hfar7 : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u7.getMem a = u2.getMem a := by
    intro a ha
    rw [hm7, hm6, hidig_store_frame (by norm_num) _ _ a ha, hm5, hm4, hidig_store_frame (by norm_num) _ _ a ha, hm3]
  -- 339: `divmod_limbs(69⁵)`
  obtain ⟨u8, hs8, hpc8, hla8, ha8, hr8, hm8, hfr8⟩ := us_call_divmod s0 hsp 339 0xa79ff0ef#32 0x1ffa78#21 rfl rfl
    (by decide) (by norm_num) u7 hu7pc hfr7 1564031349 (by norm_num) (by norm_num) _
    (by rw [FracCodec.length_divModLimbs32, hlen]) (FracCodec.divModLimbs32_ok (by norm_num) (by norm_num) hok).1
    (LimbsAt.of_getMem hla2 (fun a h1 h2 => hfar7 a (Or.inl h2))) hu7x10
  obtain ⟨hq8, hrm8⟩ := FracCodec.divModLimbs32_spec (by norm_num : 0 < 1564031349) (FracCodec.divModLimbs32 4761 ls).1
  -- 340..341: `t0 = 69`, `t2 = 5`
  have hst9 := symRun_reloc usS340 usI340 (CodeAt.sub codeAt_us 340 2 (by decide)) u8 hpc8 trivial
  set u9 := usS340.res.st.toState u8 (usS340.res.pc.eval u8 + (pcU 340 - 0x1000#64)) with hu9
  have hr9 : RegsPreserved [.x5, .x7] u8 u9 := SymState.regsPreserved usP340 u8 _
  have hm9 : ∀ a, u9.getMem a = u8.getMem a := SymState.memEq_of_nil usM340 u8 _
  have hu9pc : u9.pc = pcU 342 := by simp only [hu9, SymState.toState_pc, usS340.res, E.eval]; decide
  set c := (Q / 4761) % 69 ^ 5 with hc
  have hfar9 : ∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → u9.getMem a = u7.getMem a := by
    intro a ha; rw [hm9, hm8 a ha]
  have hsplit : SplitInv s0 V 69 174 5 0 0 c 0 (FracCodec.divModLimbs32 1564031349
      (FracCodec.divModLimbs32 4761 ls).1).1 u9 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu9, SymState.toState_getReg, usS340.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu9, SymState.toState_getReg, usS340.res, RegFile.get, E.eval] <;> try rfl
    · rw [hr9 .x10 (by decide), ha8, hrm8, hq2, hval, chunkD_val1, pow_zero, Nat.div_one]
    · rw [hr9 .x9 (by decide), hr8 .x9 (by decide), hu7x9]
    · rw [hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by simp), hr5 .x18 (by decide),
        hr4 .x18 (by simp), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by simp), h18]
    · exact LimbsAt.of_getMem hla8 (fun a _ _ => hm9 a)
    · intro j hj hor
      rw [show (u9.getByte (hidigA j)) = u7.getByte (hidigA j) by
        unfold MachineState.getByte; rw [hfar9 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))],
        getByte_congr hm7]
      by_cases h169 : j = 169
      · subst h169; rw [getByte_congr hm6, getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega), us69_d169]
      · rw [getByte_congr hm6, getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) h169), getByte_congr hm5]
        by_cases h168 : j = 168
        · subst h168; rw [getByte_congr hm4, getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega), us69_d168]
        · rw [getByte_congr hm4, getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) h168), getByte_congr hm3]
          rw [show u2.getByte (hidigA j) = u.getByte (hidigA j) by
            unfold MachineState.getByte
            rw [hm2 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega)), hm1, hm0]]
          exact hhd j hj (by omega)
    · intro l hl
      rw [hfar9 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hfar7 _ (Or.inl (by rw [ctrW_toNat hl]; omega)),
        hm2 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm1, hm0]
      exact hct l hl
    · exact hfr8.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr9 (fun a _ => hm9 a)
  obtain ⟨u10, hs10, hpc10, _, _, _, _, _, hla10, hhd10, hct10, hfr10⟩ :=
    us_split_loop2 s0 hsp V 174 0 0 c _ (by norm_num) (Or.inr le_rfl) (Nat.mod_lt _ (by positivity))
      (fun m hm => us69_digit V m hm) 5 0 rfl (by norm_num) u9 hu9pc hsplit
  -- 348: `j 72`
  have hst11 := symRun_reloc usS348 usI348 (CodeAt.sub codeAt_us 348 1 (by decide)) u10 hpc10 trivial
  set v := usS348.res.st.toState u10 (usS348.res.pc.eval u10 + (pcU 348 - 0x1000#64)) with hv
  have hr11 : RegsPreserved [] u10 v := SymState.regsPreserved usP348 u10 _
  have hm11 : ∀ a, v.getMem a = u10.getMem a := SymState.memEq_of_nil usM348 u10 _
  refine ⟨v, Steps.of_eq (hst0.trans hst1 |>.trans hs2 |>.trans hst3 |>.trans hs4 |>.trans hst5 |>.trans hs6
    |>.trans hst7 |>.trans hs8 |>.trans hst9 |>.trans hs10 |>.trans hst11) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS348.res, E.eval]; decide,
    ⟨_, by rw [FracCodec.length_divModLimbs32, FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok (by norm_num) (by norm_num)
        (FracCodec.divModLimbs32_ok (by norm_num) (by norm_num) hok).1).1,
      LimbsAt.of_getMem hla10 (fun a _ _ => hm11 a), ?_⟩, fun j hj hor => ?_, fun l hl => ?_,
    hfr10.step hsp (c := []) (by decide) (by decide) hr11 (fun a _ => hm11 a)⟩
  · rw [hq8, hq2, hval, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, smallRadices_chunks.1]
    congr 1 <;> ring
  · rw [getByte_congr hm11]; exact hhd10 j hj (by omega)
  · rw [hm11]; exact hct10 l hl

/-! ### Phase 4: zero final quotient (`190` steps) -/

def ZqInv (s0 base : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (37 - k) ∧
  (u.getReg .x7 = 0#64 ↔ ∀ i < k, ls.getD i 0 = 0) ∧ (∀ a, u.getMem a = base.getMem a) ∧ UsFrame s0 u

theorem us_zq_iter (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hla : LimbsAt base ls)
    (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcU 76) (hinv : ZqInv s0 base ls k u) :
    ∃ v, Steps verifyImage u 5 5 v ∧ v.pc = (if k + 1 = 37 then pcU 81 else pcU 76) ∧
      ZqInv s0 base ls (k + 1) v ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  obtain ⟨h5, h6, h7, hmb, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 76 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact limbA_valid (i := k) (by omega))
  have hst2 := symRun_reloc usS77 usI77 (CodeAt.sub codeAt_us 77 4 (by decide)) u1 hpc1 trivial
  set v := usS77.res.st.toState u1 (usS77.res.pc.eval u1 + (pcU 77 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x6, .x7] u1 v := SymState.regsPreserved usP77 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM77 u1 _
  have hk1bv : BitVec.ofNat 64 (37 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (37 - (k + 1)) := by
    rw [show 37 - k = (37 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hlimb : (u.getWord32 (limbA k)).toNat = ls.getD k 0 := by
    rw [getWord32_congr hmb]; exact hla k (by unfold N_LIMBS; omega)
  refine ⟨v, Steps.of_eq (hs1.trans hst2) rfl rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, RegsPreserved.sigCat hr1 hr2 |>.mono
    (by decide)⟩
  · simp only [hv, SymState.toState_pc, usS77.res, E.eval, CmpOp.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 37 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (37 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS77.res, RegFile.get, E.eval, BinOp.eval, hr1 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS77.res, RegFile.get, E.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS77.res, RegFile.get, E.eval, BinOp.eval, hr1 .x7 (by decide), hx28]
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
    ∀ m k, k + m = 37 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 76 → ZqInv s0 base ls k u →
      ∃ v, Steps verifyImage u (5 * m) (5 * m) v ∧ v.pc = pcU 81 ∧ ZqInv s0 base ls 37 v ∧
        RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1, hr1⟩ := us_zq_iter s0 base hsp ls hla k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 37 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1, hr1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2, hr2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2, hr1.trans hr2 (fun _ h => h) (fun _ h => h)⟩

theorem us_zq (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (u : MachineState) (hpc : u.pc = pcU 72) (hla : LimbsAt u ls) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 190 190 v ∧ v.pc = (if FracCodec.ofLimbs ls = 0 then pcU 82 else pcU 122) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS72 usI72 (CodeAt.sub codeAt_us 72 4 (by decide)) u hpc trivial
  set u0 := usS72.res.st.toState u (usS72.res.pc.eval u + (pcU 72 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP72 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM72 u _
  have hu0pc : u0.pc = pcU 76 := by simp only [hu0, SymState.toState_pc, usS72.res, E.eval]; decide
  have hinv0 : ZqInv s0 u ls 0 u0 := by
    refine ⟨?_, ?_, ?_, hm0, hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS72.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS72.res, RegFile.get, E.eval] <;> try rfl
    · have hx7 : u0.getReg .x7 = 0#64 := by
        simp only [hu0, SymState.toState_getReg, usS72.res, RegFile.get, E.eval] <;> try rfl
      rw [hx7]; exact ⟨fun _ i hi => by omega, fun _ => rfl⟩
  obtain ⟨u1, hs1, hpc1, ⟨_, _, h7, hmb, hfr1⟩, hr1⟩ := us_zq_loop s0 u hsp ls hla 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS81 usI81 (CodeAt.sub codeAt_us 81 1 (by decide)) u1 hpc1 trivial
  set v := usS81.res.st.toState u1 (usS81.res.pc.eval u1 + (pcU 81 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [] u1 v := SymState.regsPreserved usP81 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM81 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, fun a => (hm2 a).trans (hmb a),
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide),
    hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  have hz : FracCodec.ofLimbs ls = 0 ↔ u1.getReg .x7 = 0#64 := by
    rw [ofLimbs_eq_zero_iff, h7, hlen]; rfl
  by_cases h0 : FracCodec.ofLimbs ls = 0
  · have hx : u1.getReg .x7 = 0#64 := hz.mp h0
    simp only [hv, SymState.toState_pc, usS81.res, E.eval, CmpOp.eval, hx, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, if_pos h0]; decide
  · have hne : u1.getReg .x7 ≠ 0#64 := fun h => h0 (hz.mpr h)
    simp only [hv, SymState.toState_pc, usS81.res, E.eval, CmpOp.eval, bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
    decide

/-! ### Phase 5: the wire walk (`5 + 170 × 64 + 53` | `us_seg`: `3 + 4 × 55 + 2` | `4 × 64` steps) -/

/-- Wire node `i` as `unpack_sig` writes it: raw bits at `wirePos i` + the hi digit `HIDIG[hcount i]` above them
    (Merkle nodes `i ≥ 139`: `wireW i` raw bits, `121` / `107` for the HT-carried slots `32..35` / `105` for the
    gate-carry slot `40`). -/
def wireNode (sig : Bytes S_BYTES) (V i : Nat) : Node :=
  if i < 13 then slotOfParts (sig.extractLsb' (wirePos i) 121) (hdig V (hidE i))
  else if i = 13 then (sig.extractLsb' 2755 97).setWidth 129
  else if i < 139 then chainOfParts (sig.extractLsb' (wirePos i) 122) (hdig V (hidE (i - 1)))
  else ofParts (sig.extractLsb' (wirePos i) (wireW i)) (hdig V (hidE (i - 1)))

/-- Walk invariant before node `i`, with loop bound `e` in `s4` (`171` for the first segment, `179` for the second). -/
def WalkInv (s0 : MachineState) (sig : Bytes S_BYTES) (V e i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) ∧ u.getReg .x20 = BitVec.ofNat 64 e ∧
  HidigAt u V 179 ∧ CtrsAt u V ∧ (∀ k < i, NarrAt u k (wireNode sig V k)) ∧ UsFrame s0 u

/-- Registers the walk prefix may clobber. -/
def walkClobPre : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29]

theorem us_walk_pre (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (i : Nat) (hi : i < 180) (u : MachineState) (hpc : u.pc = pcU 87)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = (if i = 13 then pcU 110 else pcU 93) ∧
      v.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) ∧
      RegsPreserved walkClobPre u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hp1 := wirePos_succ hi
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hw := wireW_ge i
  have hst0 := symRun_reloc usS87 usI87 (CodeAt.sub codeAt_us 87 2 (by decide)) u hpc trivial
  set u0 := usS87.res.st.toState u (usS87.res.pc.eval u + (pcU 87 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP87 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM87 u _
  have hu0pc : u0.pc = pcU 89 := by simp only [hu0, SymState.toState_pc, usS87.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i) := by
    simp only [hu0, SymState.toState_getReg, usS87.res, RegFile.get, E.eval, h18]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hu0, SymState.toState_getReg, usS87.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 89 0xe25ff0ef#32 0x1ffe24#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i) 64 (by norm_num) le_rfl (by omega) hu0a0 hu0a1
  have hst2 := symRun_reloc usS90 usI90 (CodeAt.sub codeAt_us 90 3 (by decide)) u1 hpc1 trivial
  set v := usS90.res.st.toState u1 (usS90.res.pc.eval u1 + (pcU 90 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x14] u1 v := SymState.regsPreserved usP90 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM90 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    (((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide)), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step hsp (c := [.x5, .x14]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS90.res, E.eval, CmpOp.eval, hu1x9]
    by_cases h : i = 13
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 13#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · simp only [hv, SymState.toState_getReg, usS90.res, RegFile.get, E.eval, hx12]

/-- Registers the `R` section may clobber. -/
def walkClobR : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x28, .x29]

theorem us_walk_r (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (u : MachineState) (hpc : u.pc = pcU 110)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 13)) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = pcU 116 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos 13 + 64) 33) ∧ v.getReg .x16 = 0#64 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (13 + 1)) ∧
      RegsPreserved walkClobR u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hw13 : wirePos 13 = 2755 := rfl
  have hst0 := symRun_reloc usS110 usI110 (CodeAt.sub codeAt_us 110 2 (by decide)) u hpc trivial
  set u0 := usS110.res.st.toState u (usS110.res.pc.eval u + (pcU 110 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP110 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM110 u _
  have hu0pc : u0.pc = pcU 112 := by simp only [hu0, SymState.toState_pc, usS110.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 112 0xdc9ff0ef#32 0x1ffdc8#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) (wirePos 13 + 64) 33
    (by norm_num) (by norm_num) (by omega)
    (by simp only [hu0, SymState.toState_getReg, usS110.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu0, SymState.toState_getReg, usS110.res, RegFile.get, E.eval] <;> try rfl)
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos 13) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc usS113 usI113 (CodeAt.sub codeAt_us 113 3 (by decide)) u1 hpc1 trivial
  set v := usS113.res.st.toState u1 (usS113.res.pc.eval u1 + (pcU 113 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x15, .x16, .x18] u1 v := SymState.regsPreserved usP113 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM113 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step hsp (c := [.x15, .x16, .x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS113.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS113.res, RegFile.get, E.eval, hx12]
  · simp only [hv, SymState.toState_getReg, usS113.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, usS113.res, RegFile.get, E.eval, BinOp.eval, hu1x18]
    rw [show (97#64 : Word) = BitVec.ofNat 64 97 from rfl, bv_ofNat_add, show wirePos 13 + 97 = wirePos (13 + 1) from rfl]

/-- Registers the FRAC-node middle section may clobber (`a4`, `s1`, `s4` are kept). -/
def walkClobMid : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x19, .x21, .x28, .x29]

theorem us_walk_lo (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 179) (hR : i ≠ 13) (hc : ¬ (171 ≤ i ∧ i < 175)) (u : MachineState)
    (hpc : u.pc = pcU 93)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i)) (hhd : HidigAt u V 179) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 32 32 v ∧ v.pc = pcU 116 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) |||
        (BitVec.ofNat 64 (hdig V (hidE (hcount i))) <<< wireNb i) ∧
      v.getReg .x16 = BitVec.ofNat 64 (hdig V (hidE (hcount i))) >>> (64 - wireNb i) ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      v.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) ∧
      RegsPreserved walkClobMid u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hnb := wireNb_cases i
  have hw : wirePos (i + 1) = wirePos i + wireNb i + 64 := by
    rw [wirePos_succ (by omega), wireW_of_ne hR (by omega)]; omega
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hhc : hcount i < 179 := by unfold hcount; split_ifs <;> omega
  have hst0 := symRun_reloc usS93 usI93 (CodeAt.sub codeAt_us 93 6 (by decide)) u hpc trivial
  set u0 := usS93.res.st.toState u (usS93.res.pc.eval u + (pcU 93 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11, .x21] u u0 := SymState.regsPreserved usP93 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM93 u _
  have hu0pc : u0.pc = pcU 99 := by simp only [hu0, SymState.toState_pc, usS93.res, E.eval]; decide
  have hu0x21 : u0.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS93.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega) hc
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS93.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega) hc
  have hu0x10 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i + 64) := by
    simp only [hu0, SymState.toState_getReg, usS93.res, RegFile.get, E.eval, BinOp.eval, h18]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 99 0xdfdff0ef#32 0x1ffdfc#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x5, .x6, .x10, .x11, .x21]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireNb i) (by omega) (by omega) (by omega) hu0x10 hu0x11
  have hu1x19 : u1.getReg .x19 = hidigA (hcount i) := by rw [hr1 .x19 (by decide), hr0 .x19 (by decide), h19]; rfl
  obtain ⟨u2, hs2, hpc2, hx5, hr2, hm2⟩ := step_lbu codeAt_us 100 0x0009c283#32 (rd := .x5) (rs := .x19) rfl rfl
    (by decide) u1 hpc1 (by
      rw [hu1x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega)
        (by omega))
  have hd : u2.getReg .x5 = BitVec.ofNat 64 (hdig V (hidE (hcount i))) := by
    rw [hx5, hu1x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
      bv_ofNat_toNat_of_lt (lt_trans (hdig_lt150 _ _) (by norm_num)), getByte_congr hm1, getByte_congr hm0]
    exact hhd (hcount i) hhc (Or.inl hhc)
  have hst3 := symRun_reloc usS101 usI101 (CodeAt.sub codeAt_us 101 9 (by decide)) u2 hpc2 trivial
  set v := usS101.res.st.toState u2 (usS101.res.pc.eval u2 + (pcU 101 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x6, .x7, .x15, .x16, .x18, .x19] u2 v := SymState.regsPreserved usP101 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM101 u2 _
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
  · simp only [hv, SymState.toState_pc, usS101.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS101.res, RegFile.get, E.eval, BinOp.eval, hu2x12, hd, hu2x21, hsh]
  · simp only [hv, SymState.toState_getReg, usS101.res, RegFile.get, E.eval, BinOp.eval, hd, hu2x21, hsub, hsh2]
  · simp only [hv, SymState.toState_getReg, usS101.res, RegFile.get, E.eval, BinOp.eval, hu2x21]
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw]
  · simp only [hv, SymState.toState_getReg, usS101.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr2 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hcount_succ hR, Nat.add_assoc]

theorem us_walk_join (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (V e i : Nat)
    (he : e ≤ 179) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcU 116) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1))) (h20 : u.getReg .x20 = BitVec.ofNat 64 e)
    (hhd : HidigAt u V 179) (hct : CtrsAt u V) (hn : ∀ k < i, NarrAt u k (wireNode sig V k)) (hfr : UsFrame s0 u)
    (h14 : u.getReg .x14 = nodeLo0 (wireNode sig V i)) (h15 : u.getReg .x15 = nodeLo1 (wireNode sig V i))
    (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (wireNode sig V i))) :
    ∃ v, Steps verifyImage u 11 11 v ∧ v.pc = (if i + 1 < e then pcU 87 else pcU 120) ∧
      WalkInv s0 sig V e (i + 1) v := by
  have hst0 := symRun_reloc usS116 usI116 (CodeAt.sub codeAt_us 116 1 (by decide)) u hpc trivial
  set u0 := usS116.res.st.toState u (usS116.res.pc.eval u + (pcU 116 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP116 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM116 u _
  have hu0pc : u0.pc = pcU 117 := by simp only [hu0, SymState.toState_pc, usS116.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hnar, hoth, hr1, hm1, hfr1⟩ := us_call_wsn s0 hsp 117 0xb2dff0ef#32 0x1ffb2c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, usS116.res, RegFile.get, E.eval, h9]) (wireNode sig V i)
    (by rw [hr0 .x14 (by decide), h14]) (by rw [hr0 .x15 (by decide), h15]) (by rw [hr0 .x16 (by decide), h16])
  have hst2 := symRun_reloc usS118 usI118 (CodeAt.sub codeAt_us 118 2 (by decide)) u1 hpc1 trivial
  set v := usS118.res.st.toState u1 (usS118.res.pc.eval u1 + (pcU 118 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved usP118 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM118 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1x20 : u1.getReg .x20 = BitVec.ofNat 64 e := by rw [hr1 .x20 (by decide), hr0 .x20 (by decide), h20]
  have hfar : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x4680 ≤ a.toNat) → v.getMem a = u.getMem a := by
    intro a ha; rw [hm2, hm1 a (by omega), hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS118.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hu1x20]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by omega)]
    by_cases h : i + 1 < e
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS118.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  · rw [hr2 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]
  · rw [hr2 .x20 (by decide), hu1x20]
  · intro j hj hor
    unfold MachineState.getByte
    rw [hfar _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
    exact hhd j hj hor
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
def wcost (i : Nat) : Nat := if i = 13 then 53 else 64

theorem us_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V e i : Nat) (he : e ≤ 179) (hi : i < e) (hc : ¬ (171 ≤ i ∧ i < 175))
    (u : MachineState) (hpc : u.pc = pcU 87) (hinv : WalkInv s0 sig V e i u) :
    ∃ v, Steps verifyImage u (wcost i) (wcost i) v ∧ v.pc = (if i + 1 < e then pcU 87 else pcU 120) ∧
      WalkInv s0 sig V e (i + 1) v := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, h14, hr1, hm1, hfr1⟩ := us_walk_pre s0 hsp sig hsig i (by omega) u hpc h9 h18 hfr
  have hnarr1 : ∀ k < i, NarrAt u1 k (wireNode sig V k) := fun k hk =>
    let ⟨e0, e8, e16⟩ := hn k hk; ⟨by rw [hm1, e0], by rw [hm1, e8], by rw [hm1, e16]⟩
  by_cases hR : i = 13
  · subst hR
    rw [if_pos rfl] at hpc1
    obtain ⟨u2, hs2, hpc2, h15, h16, h18', hr2, hm2, hfr2⟩ := us_walk_r s0 hsp sig hsig u1 hpc1
      (by rw [hr1 .x18 (by decide), h18]) hfr1
    have hnode : wireNode sig V 13 = (sig.extractLsb' (wirePos 13) 97).setWidth 129 := by
      unfold wireNode wirePos; simp
    obtain ⟨r0, r1, r2⟩ := rNode_regs sig (wirePos 13)
    obtain ⟨v, hs3, hpc3, hinv⟩ := us_walk_join s0 hsp sig V e 13 he (by omega) u2 hpc2
      (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), h9]) h18'
      (by rw [hr2 .x19 (by decide), hr1 .x19 (by decide), h19, show hcount (13 + 1) = hcount 13 from rfl])
      (by rw [hr2 .x20 (by decide), hr1 .x20 (by decide), h20])
      (fun j hj hor => by unfold MachineState.getByte; rw [hm2, hm1]; exact hhd j hj hor)
      (fun l hl => by rw [hm2, hm1]; exact hct l hl)
      (fun k hk => let ⟨e0, e8, e16⟩ := hnarr1 k hk; ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩) hfr2
      (by rw [hr2 .x14 (by decide), h14, hnode, r0]) (by rw [h15, hnode, r1]) (by rw [h16, hnode, r2])
    exact ⟨v, Steps.of_eq ((hs1.trans hs2).trans hs3) (by simp [wcost]) (by simp [wcost]), hpc3, hinv⟩
  · rw [if_neg hR] at hpc1
    obtain ⟨u2, hs2, hpc2, h15, h16, h18', h19', hr2, hm2, hfr2⟩ := us_walk_lo s0 hsp sig hsig V i (by omega) hR hc u1
      hpc1 (by rw [hr1 .x9 (by decide), h9]) (by rw [hr1 .x18 (by decide), h18])
      (by rw [hr1 .x19 (by decide), h19]) (fun j hj hor => by unfold MachineState.getByte; rw [hm1]; exact hhd j hj hor)
      hfr1
    have hregs : u2.getReg .x14 = nodeLo0 (wireNode sig V i) ∧ u2.getReg .x15 = nodeLo1 (wireNode sig V i) ∧
        u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (wireNode sig V i)) := by
      by_cases h13 : i < 13
      · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 121) (hdig V (hidE i)) := by
          unfold wireNode; rw [if_pos h13]
        have hnb : wireNb i = 57 := by unfold wireNb; rw [if_pos (by omega)]
        have hcn : hcount i = i := by unfold hcount; rw [if_pos (by omega)]
        obtain ⟨r0, r1, r2⟩ := node121_regs sig (wirePos i) (hdig V (hidE i))
          (lt_trans (hdig_lt150 _ _) (by norm_num))
        rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hcn]; exact ⟨rfl, rfl, rfl⟩
      · by_cases h139 : i < 139
        · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 122) (hdig V (hidE (i - 1))) := by
            unfold wireNode; rw [if_neg h13, if_neg hR, if_pos h139]
          have hnb : wireNb i = 58 := by unfold wireNb; rw [if_neg (by omega), if_pos h139]
          have hcn : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
          have hE : hidE (i - 1) = i + 3 := by unfold hidE; rw [if_pos (by omega)]; omega
          have hd : hdig V (hidE (i - 1)) < 128 := by
            have := hdig_lt V (i + 3); unfold hiRad at this; rw [if_neg (by omega), if_neg (by omega)] at this
            rw [hE]; omega
          obtain ⟨r0, r1, r2⟩ := node122_regs sig (wirePos i) (hdig V (hidE (i - 1))) hd
          rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hcn]; exact ⟨rfl, rfl, rfl⟩
        · have hW : wireW i = 121 := by unfold wireW wireNb; split_ifs <;> omega
          have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 121) (hdig V (hidE (i - 1))) := by
            unfold wireNode; rw [if_neg h13, if_neg hR, if_neg h139, hW]
          have hnb : wireNb i = 57 := by unfold wireNb; split_ifs <;> omega
          have hcn : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
          obtain ⟨r0, r1, r2⟩ := node121_regs sig (wirePos i) (hdig V (hidE (i - 1)))
            (lt_trans (hdig_lt150 _ _) (by norm_num))
          rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hcn]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨v, hs3, hpc3, hinv⟩ := us_walk_join s0 hsp sig V e i he (by omega) u2 hpc2
      (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), h9]) h18' h19'
      (by rw [hr2 .x20 (by decide), hr1 .x20 (by decide), h20])
      (fun j hj hor => by unfold MachineState.getByte; rw [hm2, hm1]; exact hhd j hj hor)
      (fun l hl => by rw [hm2, hm1]; exact hct l hl)
      (fun k hk => let ⟨e0, e8, e16⟩ := hnarr1 k hk; ⟨by rw [hm2, e0], by rw [hm2, e8], by rw [hm2, e16]⟩) hfr2
      hregs.1 hregs.2.1 hregs.2.2
    exact ⟨v, Steps.of_eq ((hs1.trans hs2).trans hs3) (by simp [wcost, hR]) (by simp [wcost, hR]), hpc3, hinv⟩

def wsum : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => wcost k + wsum (k + 1) m

theorem us_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V e : Nat) (he : e ≤ 179) :
    ∀ m i, i + m = e → 1 ≤ m → (∀ j, i ≤ j → j < e → ¬ (171 ≤ j ∧ j < 175)) → ∀ u : MachineState, u.pc = pcU 87 →
      WalkInv s0 sig V e i u →
      ∃ v, Steps verifyImage u (wsum i m) (wsum i m) v ∧ v.pc = pcU 120 ∧ WalkInv s0 sig V e e v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ hseg u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_walk_iter s0 hsp sig hsig V e i he (by omega) (hseg i le_rfl (by omega)) u
      hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = e := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [wsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) (fun j h1 h2 => hseg j (by omega) h2) w1 hpc1
        hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxRecDepth 100000 in
theorem wsum_walk : wsum 0 171 = 10933 ∧ wsum 175 4 = 256 := by decide +kernel

/-- Walk segment `1` (words `82..120`): nodes `0..170` (`s4 = 171`). -/
theorem us_walk (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (V : Nat) (u : MachineState) (hpc : u.pc = pcU 82) (hhd : HidigAt u V 179) (hct : CtrsAt u V)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 10938 10938 v ∧ v.pc = pcU 120 ∧ WalkInv s0 sig V 171 171 v := by
  have hst0 := symRun_reloc usS82 usI82 (CodeAt.sub codeAt_us 82 5 (by decide)) u hpc trivial
  set u0 := usS82.res.st.toState u (usS82.res.pc.eval u + (pcU 82 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18, .x19, .x20] u u0 := SymState.regsPreserved usP82 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM82 u _
  have hu0pc : u0.pc = pcU 87 := by simp only [hu0, SymState.toState_pc, usS82.res, E.eval]; decide
  have hinv0 : WalkInv s0 sig V 171 0 u0 := by
    refine ⟨?_, ?_, ?_, ?_, fun j hj hor => by unfold MachineState.getByte; rw [hm0]; exact hhd j hj hor,
      fun l hl => by rw [hm0]; exact hct l hl, fun k hk => by omega,
      hfr.step hsp (c := [.x9, .x18, .x19, .x20]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS82.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS82.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS82.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS82.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, hinv1⟩ := us_walk_loop s0 hsp sig hsig V 171 (by norm_num) 171 0 rfl (by norm_num)
    (fun j _ h2 => by omega) u0 hu0pc hinv0
  rw [wsum_walk.1] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hinv1⟩

/-! ### HT-carried nodes `171..174` (`us_seg`, words `349..370`: `107` raw bits + the `sq` digit at bit `107`) -/

/-- An HT-carried Merkle node `lo + d · 2^107` (`lo` = 107 signature bits at `pos`) in register form. -/
theorem node107_regs (sig : Bytes S_BYTES) (pos d : Nat) (hd : d < 256) :
    nodeLo0 (ofParts (sig.extractLsb' pos 107) d) = BitVec.ofNat 64 (sigWin sig pos 64) ∧
    nodeLo1 (ofParts (sig.extractLsb' pos 107) d) =
      BitVec.ofNat 64 (sigWin sig (pos + 64) 43) ||| (BitVec.ofNat 64 d <<< 43) ∧
    BitVec.ofNat 64 (nodeHiBit (ofParts (sig.extractLsb' pos 107) d)) = 0#64 := by
  have hN := ofParts_toNat (H := 256) (by norm_num) (sig.extractLsb' pos 107) hd
  rw [extractLsb'_toNat_sigWin] at hN
  have s1 : sigWin sig pos 107 % 2 ^ 64 = sigWin sig pos 64 := (sigWin_split sig pos 64 43).1
  have s2 : sigWin sig pos 107 / 2 ^ 64 = sigWin sig (pos + 64) 43 := (sigWin_split sig pos 64 43).2
  have hw := sigWin_lt sig pos 107
  have hw43 := sigWin_lt sig (pos + 64) 43
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hN, bv_ofNat_toNat_of_lt (sigWin_lt _ _ _), ← s1]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hN, bv_or_shl_toNat _ _ 43 (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hw43),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), ← s2]
    omega
  · rw [nodeHiBit_eq_div, hN, Nat.div_eq_of_lt (by omega)]

theorem wireNode_car (sig : Bytes S_BYTES) (V : Nat) {i : Nat} (h1 : 171 ≤ i) (h2 : i < 175) :
    wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 107) (hdig V (hidE (i - 1))) := by
  have hW : wireW i = 107 := by unfold wireW wireNb; split_ifs <;> omega
  unfold wireNode; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hW]

/-- Registers a carried-node iteration may clobber. -/
def carClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29]

set_option maxHeartbeats 1000000 in
/-- One HT-carried node `i ∈ [171, 175)` (`us_seg` words `351..368`, `55` steps). -/
theorem us_car_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi1 : 171 ≤ i) (hi2 : i < 175) (u : MachineState) (hpc : u.pc = pcU 351)
    (hinv : WalkInv s0 sig V 171 i u) :
    ∃ v, Steps verifyImage u 55 55 v ∧ v.pc = (if i + 1 < 175 then pcU 351 else pcU 369) ∧
      WalkInv s0 sig V 171 (i + 1) v := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  have hp1 := wirePos_succ (i := i) (by omega)
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hW : wireW i = 107 := by unfold wireW wireNb; split_ifs <;> omega
  have hhc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
  -- 351..352: `a0 = s2`, `a1 = 64`
  have hst0 := symRun_reloc usS351 usI351 (CodeAt.sub codeAt_us 351 2 (by decide)) u hpc trivial
  set u0 := usS351.res.st.toState u (usS351.res.pc.eval u + (pcU 351 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP351 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM351 u _
  have hu0pc : u0.pc = pcU 353 := by simp only [hu0, SymState.toState_pc, usS351.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- 353: `get_bits(wirePos i, 64)`
  obtain ⟨u1, hs1, hpc1, hx12a, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 353 0xa05ff0ef#32 0x1ffa04#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i) 64 (by norm_num) le_rfl (by omega)
    (by simp only [hu0, SymState.toState_getReg, usS351.res, RegFile.get, E.eval, h18])
    (by simp only [hu0, SymState.toState_getReg, usS351.res, RegFile.get, E.eval] <;> try rfl)
  -- 354..356: `a4 = a2`, `a0 = s2 + 64`, `a1 = 43`
  have hst2 := symRun_reloc usS354 usI354 (CodeAt.sub codeAt_us 354 3 (by decide)) u1 hpc1 trivial
  set u2 := usS354.res.st.toState u1 (usS354.res.pc.eval u1 + (pcU 354 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x14] u1 u2 := SymState.regsPreserved usP354 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM354 u1 _
  have hu2pc : u2.pc = pcU 357 := by simp only [hu2, SymState.toState_pc, usS354.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x14]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hu2x14 : u2.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) := by
    simp only [hu2, SymState.toState_getReg, usS354.res, RegFile.get, E.eval, hx12a]
  -- 357: `get_bits(wirePos i + 64, 43)`
  obtain ⟨u3, hs3, hpc3, hx12b, hr3, hm3, hfr3⟩ := us_call_getbits s0 hsp sig hsig 357 0x9f5ff0ef#32 0x1ff9f4#21
    rfl rfl (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i + 64) 43 (by norm_num) (by norm_num) (by omega)
    (by simp only [hu2, SymState.toState_getReg, usS354.res, RegFile.get, E.eval, BinOp.eval, hu1x18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu2, SymState.toState_getReg, usS354.res, RegFile.get, E.eval] <;> try rfl)
  have hr03 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29] u u3 :=
    (((RegsPreserved.sigCat hr0 hr1).sigCat hr2).sigCat hr3).mono (by decide)
  have hm03 : ∀ a, u3.getMem a = u.getMem a := fun a => (hm3 a).trans ((hm2 a).trans ((hm1 a).trans (hm0 a)))
  have hu3x19 : u3.getReg .x19 = hidigA (hcount i) := by rw [hr03 .x19 (by decide), h19]; rfl
  -- 358: `lbu t0, 0(s3)` (the `sq` digit `HIDIG[hcount i]`)
  have hhc179 : hcount i < 179 := by omega
  obtain ⟨u4, hs4, hpc4, hx5, hr4, hm4⟩ := step_lbu codeAt_us 358 0x0009c283#32 (rd := .x5) (rs := .x19)
    rfl rfl (by decide) u3 hpc3
    (by rw [hu3x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega)
          (by omega))
  have hfr4 := hfr3.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  have hd : u4.getReg .x5 = BitVec.ofNat 64 (hdig V (hidE (hcount i))) := by
    rw [hx5, hu3x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
      bv_ofNat_toNat_of_lt (lt_trans (hdig_lt150 _ _) (by norm_num)), getByte_congr hm03]
    exact hhd (hcount i) hhc179 (Or.inl hhc179)
  -- 359..364: `s3 += 1`, `t1 = t0 << 43`, `a5 = a2 | t1`, `a6 = 0`, `s2 += 107`, `a0 = s1`
  have hst5 := symRun_reloc usS359 usI359 (CodeAt.sub codeAt_us 359 6 (by decide)) u4 hpc4 trivial
  set u5 := usS359.res.st.toState u4 (usS359.res.pc.eval u4 + (pcU 359 - 0x1000#64)) with hu5
  have hr5 : RegsPreserved [.x6, .x10, .x15, .x16, .x18, .x19] u4 u5 := SymState.regsPreserved usP359 u4 _
  have hm5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil usM359 u4 _
  have hu5pc : u5.pc = pcU 365 := by simp only [hu5, SymState.toState_pc, usS359.res, E.eval]; decide
  have hfr5 := hfr4.step hsp (c := [.x6, .x10, .x15, .x16, .x18, .x19]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  have hu4x12 : u4.getReg .x12 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) 43) := (hr4 .x12 (by decide)).trans hx12b
  have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := by rw [hr4 .x9 (by decide), hr03 .x9 (by decide), h9]
  have hu4x18 : u4.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by rw [hr4 .x18 (by decide), hr03 .x18 (by decide), h18]
  have hu4x19 : u4.getReg .x19 = hidigA (hcount i) := by rw [hr4 .x19 (by decide), hu3x19]
  have hu4x14 : u4.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) := by
    rw [hr4 .x14 (by decide), hr3 .x14 (by decide), hu2x14]
  have hu5x15 : u5.getReg .x15 =
      BitVec.ofNat 64 (sigWin sig (wirePos i + 64) 43) ||| (BitVec.ofNat 64 (hdig V (hidE (hcount i))) <<< 43) := by
    simp only [hu5, SymState.toState_getReg, usS359.res, RegFile.get, E.eval, BinOp.eval, hu4x12, hd]
    rfl
  have hu5x16 : u5.getReg .x16 = 0#64 := by
    simp only [hu5, SymState.toState_getReg, usS359.res, RegFile.get, E.eval] <;> try rfl
  have hu5x10 : u5.getReg .x10 = BitVec.ofNat 64 i := by
    simp only [hu5, SymState.toState_getReg, usS359.res, RegFile.get, E.eval, BinOp.eval, hu4x9] <;> try rfl
  have hu5x18 : u5.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) := by
    simp only [hu5, SymState.toState_getReg, usS359.res, RegFile.get, E.eval, BinOp.eval, hu4x18]
    rw [show (107#64 : Word) = BitVec.ofNat 64 107 from rfl, bv_ofNat_add, hp1, hW]
  have hu5x19 : u5.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) := by
    simp only [hu5, SymState.toState_getReg, usS359.res, RegFile.get, E.eval, BinOp.eval, hu4x19]
    rw [hidigA, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hcount_succ (by omega), Nat.add_assoc]
  have hu5x14 : u5.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) := by
    rw [hr5 .x14 (by decide), hu4x14]
  -- 365: `write_sig_node(i)`
  have hnode := wireNode_car sig V hi1 hi2
  have hdd : hdig V (hidE (i - 1)) < 256 := lt_trans (hdig_lt150 _ _) (by norm_num)
  obtain ⟨r0, r1, r2⟩ := node107_regs sig (wirePos i) (hdig V (hidE (i - 1))) hdd
  obtain ⟨u6, hs6, hpc6, hnar, hoth, hr6, hm6, hfr6⟩ := us_call_wsn s0 hsp 365 0xf4cff0ef#32 0x1ff74c#21 rfl rfl
    (by decide) (by norm_num) u5 hu5pc hfr5 i (by unfold N_NARR; omega) hu5x10 (wireNode sig V i)
    (by rw [hu5x14, hnode, r0]) (by rw [hu5x15, hnode, r1, hhc]) (by rw [hu5x16, hnode, r2])
  -- 366..368: `s1 += 1`, `t0 = 175`, `blt s1, t0`
  have hst7 := symRun_reloc usS366 usI366 (CodeAt.sub codeAt_us 366 3 (by decide)) u6 hpc6 trivial
  set v := usS366.res.st.toState u6 (usS366.res.pc.eval u6 + (pcU 366 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x5, .x9] u6 v := SymState.regsPreserved usP366 u6 _
  have hm7 : ∀ a, v.getMem a = u6.getMem a := SymState.memEq_of_nil usM366 u6 _
  have hu6x9 : u6.getReg .x9 = BitVec.ofNat 64 i := by rw [hr6 .x9 (by decide), hr5 .x9 (by decide), hu4x9]
  have hr47 : RegsPreserved carClob u v :=
    ((((((RegsPreserved.sigCat hr03 hr4).sigCat hr5).sigCat hr6).sigCat hr7)).mono (by decide))
  have hfar : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x4680 ≤ a.toNat) → v.getMem a = u.getMem a := by
    intro a ha; rw [hm7, hm6 a (by omega), hm5, hm4, hm03]
  refine ⟨v, Steps.of_eq (hst0.trans hs1 |>.trans hst2 |>.trans hs3 |>.trans hs4 |>.trans hst5 |>.trans hs6
    |>.trans hst7) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS366.res, E.eval, CmpOp.eval, BinOp.eval, hu6x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show (175#64 : Word) = BitVec.ofNat 64 175 from rfl,
      bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 175
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS366.res, RegFile.get, E.eval, BinOp.eval, hu6x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr7 .x18 (by decide), hr6 .x18 (by decide), hu5x18]
  · rw [hr7 .x19 (by decide), hr6 .x19 (by decide), hu5x19]
  · rw [hr47 .x20 (by decide), h20]
  · intro j hj hor
    unfold MachineState.getByte
    rw [hfar _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
    exact hhd j hj hor
  · intro l hl; rw [hfar _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · intro k hk
    have hnv : ∀ j nd, NarrAt u6 j nd → NarrAt v j nd := fun j nd ⟨e0, e8, e16⟩ =>
      ⟨by rw [hm7, e0], by rw [hm7, e8], by rw [hm7, e16]⟩
    by_cases hki : k = i
    · subst hki; exact hnv _ _ hnar
    · refine hnv _ _ (hoth k _ (by unfold N_NARR; omega) hki ?_)
      obtain ⟨e0, e8, e16⟩ := hn k (by omega)
      exact ⟨by rw [hm5, hm4, hm03, e0], by rw [hm5, hm4, hm03, e8], by rw [hm5, hm4, hm03, e16]⟩
  · exact hfr6.step hsp (c := [.x5, .x9]) (by decide) (by decide) hr7 (fun a _ => hm7 a)

theorem us_car_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) :
    ∀ m i, i + m = 175 → 1 ≤ m → 171 ≤ i → ∀ u : MachineState, u.pc = pcU 351 → WalkInv s0 sig V 171 i u →
      ∃ v, Steps verifyImage u (55 * m) (55 * m) v ∧ v.pc = pcU 369 ∧ WalkInv s0 sig V 171 175 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ hi1 u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_car_iter s0 hsp sig hsig V i hi1 (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 175 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

/-- Word `120` after walk segment `1`: `j us_seg`, `s1 = 171 ≠ 179`, the four carried nodes, `s4 = 179`, back to the
    walk loop head (`225` steps). -/
theorem us_seg_car (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 120)
    (hinv : WalkInv s0 sig V 171 171 u) :
    ∃ v, Steps verifyImage u 225 225 v ∧ v.pc = pcU 87 ∧ WalkInv s0 sig V 179 175 v := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  have hst0 := symRun_reloc usS120 usI120 (CodeAt.sub codeAt_us 120 1 (by decide)) u hpc trivial
  set u0 := usS120.res.st.toState u (usS120.res.pc.eval u + (pcU 120 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved usP120 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM120 u _
  have hu0pc : u0.pc = pcU 349 := by simp only [hu0, SymState.toState_pc, usS120.res, E.eval]; decide
  have hst1 := symRun_reloc usS349 usI349 (CodeAt.sub codeAt_us 349 2 (by decide)) u0 hu0pc trivial
  set u1 := usS349.res.st.toState u0 (usS349.res.pc.eval u0 + (pcU 349 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x5] u0 u1 := SymState.regsPreserved usP349 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil usM349 u0 _
  have hr01 : RegsPreserved [.x5] u u1 := (RegsPreserved.sigCat hr0 hr1).mono (by decide)
  have hm01 : ∀ a, u1.getMem a = u.getMem a := fun a => (hm1 a).trans (hm0 a)
  have hu1pc : u1.pc = pcU 351 := by
    simp only [hu1, SymState.toState_pc, usS349.res, E.eval, CmpOp.eval, hr0 .x9 (by simp), h9]; decide
  have hinv1 : WalkInv s0 sig V 171 171 u1 :=
    ⟨by rw [hr01 .x9 (by decide), h9], by rw [hr01 .x18 (by decide), h18], by rw [hr01 .x19 (by decide), h19],
      by rw [hr01 .x20 (by decide), h20],
      fun j hj hor => by rw [getByte_congr hm01]; exact hhd j hj hor, fun l hl => by rw [hm01]; exact hct l hl,
      fun k hk => let ⟨e0, e8, e16⟩ := hn k hk; ⟨by rw [hm01, e0], by rw [hm01, e8], by rw [hm01, e16]⟩,
      hfr.step hsp (c := [.x5]) (by decide) (by decide) hr01 (fun a _ => hm01 a)⟩
  obtain ⟨u2, hs2, hpc2, hinv2⟩ := us_car_loop s0 hsp sig hsig V 4 171 rfl (by norm_num) le_rfl u1 hu1pc hinv1
  obtain ⟨h9', h18', h19', h20', hhd', hct', hn', hfr'⟩ := hinv2
  have hst3 := symRun_reloc usS369 usI369 (CodeAt.sub codeAt_us 369 2 (by decide)) u2 hpc2 trivial
  set v := usS369.res.st.toState u2 (usS369.res.pc.eval u2 + (pcU 369 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x20] u2 v := SymState.regsPreserved usP369 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM369 u2 _
  refine ⟨v, Steps.of_eq (((hst0.trans hst1).trans hs2).trans hst3) rfl rfl,
    by simp only [hv, SymState.toState_pc, usS369.res, E.eval]; decide,
    by rw [hr3 .x9 (by decide), h9'], by rw [hr3 .x18 (by decide), h18'], by rw [hr3 .x19 (by decide), h19'],
    by simp only [hv, SymState.toState_getReg, usS369.res, RegFile.get, E.eval] <;> try rfl,
    fun j hj hor => by rw [getByte_congr hm3]; exact hhd' j hj hor, fun l hl => by rw [hm3]; exact hct' l hl,
    fun k hk => let ⟨e0, e8, e16⟩ := hn' k hk; ⟨by rw [hm3, e0], by rw [hm3, e8], by rw [hm3, e16]⟩,
    hfr'.step hsp (c := [.x20]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩

/-! ### Epilogues -/

theorem spU_add16 (s0 : MachineState) : spU s0 + 16#64 = s0.getReg .x2 := by
  unfold spU; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `unpack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def unpackSigClob : List Reg :=
  [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

theorem us_epi (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hfr : UsFrame s0 u)
    {start len : Nat} {fuel : Nat} {r : Result} (hrun : symRun {} ((usLit.drop start).take len) 0x1000#64 fuel = some r)
    (hind : allPcIndep ((usLit.drop start).take len) = true) (hlen : start + len ≤ usLit.length)
    (hpc : u.pc = pcU start) (hpcr : r.pc.eval u + (pcU start - 0x1000#64) = pcU 125)
    (hobl : r.obligs u ↔ accessValid (u.getReg .x2) 8 = true)
    (hx1 : (r.st.toState u (pcU 125)).getReg .x1 = u.getMem (u.getReg .x2))
    (hx2 : (r.st.toState u (pcU 125)).getReg .x2 = u.getReg .x2 + 16#64)
    (hpres : regFilePreserved [.x1, .x2, .x10] r.st.regs = true) (hmem : r.st.mem = []) :
    ∃ v, Steps verifyImage u (r.steps + 1) (r.cycles + 1) v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      v.getReg .x10 = (r.st.toState u (pcU 125)).getReg .x10 ∧ v.getReg .x1 = s0.getReg .x1 ∧
      v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have h16 := spU_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hob : r.obligs u := hobl.mpr (by
    rw [hfr.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega))
  have hst := symRun_reloc hrun hind (CodeAt.sub codeAt_us start len hlen) u hpc hob
  rw [hpcr] at hst
  set w := r.st.toState u (pcU 125) with hw
  have hret := Steps.of_ret codeAt_us 125 rfl w (by rw [hw, SymState.toState_pc])
  have hr : RegsPreserved [.x1, .x2, .x10] u w := SymState.regsPreserved hpres u _
  have hm : ∀ a, w.getMem a = u.getMem a := SymState.memEq_of_nil hmem u _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by rw [hx1, hfr.sp, hfr.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by rw [hx2, hfr.sp, spU_add16]
  refine ⟨_, hst.trans hret, ?_, by rw [MachineState.getReg_setPC], by rw [MachineState.getReg_setPC, hw1],
    by rw [MachineState.getReg_setPC, hw2], fun q hq => by rw [MachineState.getReg_setPC]; exact (hr q (fun h => hq
      (by simp at h; rcases h with rfl | rfl | rfl <;> decide))).trans (hfr.regs q hq),
    fun a => by rw [MachineState.getMem_setPC, hm]⟩
  change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]

/-! ### Gate carry: wire node `179` (Merkle slot `40`, `105` raw bits) by the appended stub `vf179`

`unpack_sig` walks nodes `0..178` (`s4 = 179` after `us_seg`); word `120` jumps to `us_seg`, whose `beq s1, 179`
(word `350`) goes to the appended `vf179` (`usLit` words `146..160` = verify words `1185..1199`), which reads `48`
bits at `wirePos 179` into `a4 = bits << 16`, then `57`
bits plus the hi digit `HIDIG[178]` into `a5` / `a6`, writes `NARR[179]` and returns through `us_ret` (word `123`)
with `a0 = 0`. So `NARR[179] = gcSplice w 0` for the decoded slot-`40` wire value `w`; `vgate` (verify word `27`)
ORs the carried `H_msg` gate bits in later. -/

theorem node105gc_regs (sig : Bytes S_BYTES) (pos d : Nat) (hd : d < 128) :
    nodeLo0 (gcSplice (ofParts (sig.extractLsb' pos 105) d) 0) = BitVec.ofNat 64 (sigWin sig pos 48) <<< 16 ∧
    nodeLo1 (gcSplice (ofParts (sig.extractLsb' pos 105) d) 0) =
      BitVec.ofNat 64 (sigWin sig (pos + 48) 57) ||| (BitVec.ofNat 64 d <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (gcSplice (ofParts (sig.extractLsb' pos 105) d) 0)) = BitVec.ofNat 64 d >>> 7 := by
  have hN := ofParts_toNat (H := 128) (by norm_num) (sig.extractLsb' pos 105) hd
  rw [extractLsb'_toNat_sigWin] at hN
  have s1 : sigWin sig pos 105 % 2 ^ 48 = sigWin sig pos 48 := (sigWin_split sig pos 48 57).1
  have s2 : sigWin sig pos 105 / 2 ^ 48 = sigWin sig (pos + 48) 57 := (sigWin_split sig pos 48 57).2
  have hw := sigWin_lt sig pos 105
  have hw48 := sigWin_lt sig pos 48
  have hw57 := sigWin_lt sig (pos + 48) 57
  have hG : (gcSplice (ofParts (sig.extractLsb' pos 105) d) 0).toNat =
      (sigWin sig pos 105 + d * 2 ^ 105) * 2 ^ 16 := by
    unfold gcSplice GC_BITS
    rw [BitVec.toNat_ofNat, hN, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hG, bv_ofNat_shl, BitVec.toNat_ofNat, ← s1]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hG, bv_or_shl_toNat _ _ 57 (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hw57),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), ← s2]
    omega
  · rw [bv_ofNat_shr (by omega), nodeHiBit_eq_div, hG]
    congr 1
    omega

/-- Steps of the accept tail: `j us_seg` (`1`) + `t0 = 179; beq` (`2`) + `vf179` (`52`) + epilogue (`3`). -/
def US_TAIL : Nat := 58

theorem wireNode_179 (sig : Bytes S_BYTES) (V : Nat) :
    wireNode sig V 179 = ofParts (sig.extractLsb' (wirePos 179) 105) (hdig V 178) := by
  unfold wireNode; rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)] <;> rfl

set_option maxHeartbeats 1000000 in
/-- Accept tail from word `120` after the walk over nodes `0..178`: `vf179` writes
    `NARR[179] = gcSplice (wireNode sig V 179) 0`, then the epilogue returns `a0 = 0`. -/
theorem us_tail179 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 120)
    (hinv : WalkInv s0 sig V 179 179 u) :
    ∃ t, Steps verifyImage u US_TAIL US_TAIL t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 t ∧
      MemEqOutside (usMem (s0.getReg .x2)) s0 t ∧ CtrsAt t V ∧
      (∀ k < 179, NarrAt t k (wireNode sig V k)) ∧ NarrAt t 179 (gcSplice (wireNode sig V 179) 0) := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  -- w120: `j us_seg`; 349..350: `t0 = 179`, `beq s1, t0` (taken)
  have hst0a := symRun_reloc usS120 usI120 (CodeAt.sub codeAt_us 120 1 (by decide)) u hpc trivial
  set ua := usS120.res.st.toState u (usS120.res.pc.eval u + (pcU 120 - 0x1000#64)) with hua
  have hra : RegsPreserved [] u ua := SymState.regsPreserved usP120 u _
  have hma : ∀ a, ua.getMem a = u.getMem a := SymState.memEq_of_nil usM120 u _
  have huapc : ua.pc = pcU 349 := by simp only [hua, SymState.toState_pc, usS120.res, E.eval]; decide
  have hst0b := symRun_reloc usS349 usI349 (CodeAt.sub codeAt_us 349 2 (by decide)) ua huapc trivial
  set u0 := usS349.res.st.toState ua (usS349.res.pc.eval ua + (pcU 349 - 0x1000#64)) with hu0
  have hrb : RegsPreserved [.x5] ua u0 := SymState.regsPreserved usP349 ua _
  have hmb : ∀ a, u0.getMem a = ua.getMem a := SymState.memEq_of_nil usM349 ua _
  have hr0 : RegsPreserved [.x5] u u0 := (RegsPreserved.sigCat hra hrb).mono (by decide)
  have hm0 : ∀ a, u0.getMem a = u.getMem a := fun a => (hmb a).trans (hma a)
  have hu0pc : u0.pc = pcU 146 := by
    simp only [hu0, SymState.toState_pc, usS349.res, E.eval, CmpOp.eval, hra .x9 (by simp), h9]; decide
  have hst0 := hst0a.trans hst0b
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- 146..147: `a0 = s2`, `a1 = 48`
  have hst1 := symRun_reloc usS146 usI146 (CodeAt.sub codeAt_us 146 2 (by decide)) u0 hu0pc trivial
  set u1 := usS146.res.st.toState u0 (usS146.res.pc.eval u0 + (pcU 146 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10, .x11] u0 u1 := SymState.regsPreserved usP146 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil usM146 u0 _
  have hu1pc : u1.pc = pcU 148 := by simp only [hu1, SymState.toState_pc, usS146.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  have hu0x18 : u0.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := (hr0 .x18 (by decide)).trans h18
  -- 148: `get_bits(wirePos 179, 48)`
  obtain ⟨u2, hs2, hpc2, hx12a, hr2, hm2, hfr2⟩ := us_call_getbits s0 hsp sig hsig 148 0xd39ff0ef#32 0x1ffd38#21
    rfl rfl (by decide) (by norm_num) u1 hu1pc hfr1 (wirePos 179) 48 (by norm_num) (by norm_num) (by decide)
    (by simp only [hu1, SymState.toState_getReg, usS146.res, RegFile.get, E.eval, hu0x18])
    (by simp only [hu1, SymState.toState_getReg, usS146.res, RegFile.get, E.eval] <;> try rfl)
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos 179) :=
    (hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hu0x18)
  -- 149..151: `a4 = a2 << 16`, `a0 = s2 + 48`, `a1 = 57`
  have hst3 := symRun_reloc usS149 usI149 (CodeAt.sub codeAt_us 149 3 (by decide)) u2 hpc2 trivial
  set u3 := usS149.res.st.toState u2 (usS149.res.pc.eval u2 + (pcU 149 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x10, .x11, .x14] u2 u3 := SymState.regsPreserved usP149 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil usM149 u2 _
  have hu3pc : u3.pc = pcU 152 := by simp only [hu3, SymState.toState_pc, usS149.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x10, .x11, .x14]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  have hu3x14 : u3.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos 179) 48) <<< 16 := by
    simp only [hu3, SymState.toState_getReg, usS149.res, RegFile.get, E.eval, BinOp.eval, hx12a]
    rfl
  have hr03 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29] u0 u3 :=
    ((RegsPreserved.sigCat hr1 hr2).sigCat hr3).mono (by decide)
  -- 152: `get_bits(wirePos 179 + 48, 57)`
  obtain ⟨u4, hs4, hpc4, hx12b, hr4, hm4, hfr4⟩ := us_call_getbits s0 hsp sig hsig 152 0xd29ff0ef#32 0x1ffd28#21
    rfl rfl (by decide) (by norm_num) u3 hu3pc hfr3 (wirePos 179 + 48) 57 (by norm_num) (by norm_num) (by decide)
    (by simp only [hu3, SymState.toState_getReg, usS149.res, RegFile.get, E.eval, BinOp.eval, hu2x18]
        rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add])
    (by simp only [hu3, SymState.toState_getReg, usS149.res, RegFile.get, E.eval] <;> try rfl)
  have hr04 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29] u0 u4 :=
    (hr03.sigCat hr4).mono (by decide)
  have hm04 : ∀ a, u4.getMem a = u0.getMem a := fun a =>
    (hm4 a).trans ((hm3 a).trans ((hm2 a).trans (hm1 a)))
  have hu4x19 : u4.getReg .x19 = hidigA 178 := by
    rw [hr04 .x19 (by decide), hr0 .x19 (by decide), h19]; rfl
  have hu4x14 : u4.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos 179) 48) <<< 16 :=
    (hr4 .x14 (by decide)).trans hu3x14
  -- 153: `lbu t0, 0(s3)` (the slot-`40` hi digit `HIDIG[178]`)
  obtain ⟨u5, hs5, hpc5, hx5, hr5, hm5⟩ := step_lbu codeAt_us 153 0x0009c283#32 (rd := .x5) (rs := .x19)
    rfl rfl (by decide) u4 hpc4
    (by rw [hu4x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by norm_num)]; unfold MEMORY_BYTES; omega)
          (by omega))
  have hfr5 := hfr4.step hsp (c := [.x5]) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  have hd : u5.getReg .x5 = BitVec.ofNat 64 (hdig V 178) := by
    rw [hx5, hu4x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
      bv_ofNat_toNat_of_lt (lt_trans (hdig_lt150 _ _) (by norm_num)), getByte_congr hm04, getByte_congr hm0]
    exact hhd 178 (by norm_num) (Or.inl (by norm_num))
  have hd128 : hdig V 178 < 128 := by
    have := hdig_lt V 178; unfold hiRad at this; split_ifs at this <;> omega
  -- 154..157: `t1 = t0 << 57`, `a5 = a2 | t1`, `a6 = t0 >> 7`, `a0 = s1`
  have hst6 := symRun_reloc usS154 usI154 (CodeAt.sub codeAt_us 154 4 (by decide)) u5 hpc5 trivial
  set u6 := usS154.res.st.toState u5 (usS154.res.pc.eval u5 + (pcU 154 - 0x1000#64)) with hu6
  have hr6 : RegsPreserved [.x6, .x10, .x15, .x16] u5 u6 := SymState.regsPreserved usP154 u5 _
  have hm6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil usM154 u5 _
  have hu6pc : u6.pc = pcU 158 := by simp only [hu6, SymState.toState_pc, usS154.res, E.eval]; decide
  have hfr6 := hfr5.step hsp (c := [.x6, .x10, .x15, .x16]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  have hu5x12 : u5.getReg .x12 = BitVec.ofNat 64 (sigWin sig (wirePos 179 + 48) 57) :=
    (hr5 .x12 (by decide)).trans hx12b
  have hu5x9 : u5.getReg .x9 = BitVec.ofNat 64 179 :=
    (hr5 .x9 (by decide)).trans ((hr04 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9))
  have hu6x15 : u6.getReg .x15 =
      BitVec.ofNat 64 (sigWin sig (wirePos 179 + 48) 57) ||| (BitVec.ofNat 64 (hdig V 178) <<< 57) := by
    simp only [hu6, SymState.toState_getReg, usS154.res, RegFile.get, E.eval, BinOp.eval, hu5x12, hd]
    rfl
  have hu6x16 : u6.getReg .x16 = BitVec.ofNat 64 (hdig V 178) >>> 7 := by
    simp only [hu6, SymState.toState_getReg, usS154.res, RegFile.get, E.eval, BinOp.eval, hd]
    rfl
  have hu6x10 : u6.getReg .x10 = BitVec.ofNat 64 179 := by
    simp only [hu6, SymState.toState_getReg, usS154.res, RegFile.get, E.eval, BinOp.eval, hu5x9] <;> try rfl
  have hu6x14 : u6.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos 179) 48) <<< 16 :=
    (hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans hu4x14)
  -- 158: `write_sig_node(179)`
  have hr := node105gc_regs sig (wirePos 179) (hdig V 178) hd128
  have hwn := wireNode_179 sig V
  obtain ⟨u7, hs7, hpc7, hnar, hoth, hr7, hm7, hfr7⟩ := us_call_wsn s0 hsp 158 0xa89ff0ef#32 0x1ffa88#21 rfl rfl
    (by decide) (by norm_num) u6 hu6pc hfr6 179 (by unfold N_NARR; norm_num) hu6x10
    (gcSplice (wireNode sig V 179) 0) (by rw [hu6x14, hwn, hr.1]) (by rw [hu6x15, hwn, hr.2.1])
    (by rw [hu6x16, hwn, hr.2.2])
  -- 159..160: `a0 = 0`, `j us_ret`
  have hst8 := symRun_reloc usS159 usI159 (CodeAt.sub codeAt_us 159 2 (by decide)) u7 hpc7 trivial
  set u8 := usS159.res.st.toState u7 (usS159.res.pc.eval u7 + (pcU 159 - 0x1000#64)) with hu8
  have hr8 : RegsPreserved [.x10] u7 u8 := SymState.regsPreserved usP159 u7 _
  have hm8 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil usM159 u7 _
  have hu8pc : u8.pc = pcU 123 := by simp only [hu8, SymState.toState_pc, usS159.res, E.eval]; decide
  have hfr8 := hfr7.step hsp (c := [.x10]) (by decide) (by decide) hr8 (fun a _ => hm8 a)
  obtain ⟨t, hs9, hpc9, hx10, hx1, hx2, hr9, hm9⟩ := us_epi s0 hsp u8 hfr8 usS123 usI123 (by decide) hu8pc
    (by simp only [usS123.res, E.eval]; decide)
    (by simp only [Result.obligs, usS123.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS123.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS123.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
    (by decide) usM123
  have hmem6 : ∀ a, u6.getMem a = u.getMem a := fun a => by rw [hm6, hm5, hm04, hm0]
  have hmemT : ∀ a, t.getMem a = u7.getMem a := fun a => by rw [hm9, hm8]
  refine ⟨t, Steps.of_eq (((((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hs5).trans hst6).trans
      hs7).trans hst8).trans hs9) rfl rfl, hpc9, ?_, hx1, hx2, hr9,
    fun a ha => (hm9 a).trans (hfr8.mem a ha), fun l hl => ?_, fun k hk => ?_, ?_⟩
  · rw [hx10]; simp only [SymState.toState_getReg, usS123.res, RegFile.get, E.eval]
    simp only [hu8, SymState.toState_getReg, usS159.res, RegFile.get, E.eval] <;> try rfl
  · rw [hmemT, hm7 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hmem6]; exact hct l hl
  · obtain ⟨e0, e8, e16⟩ := hn k hk
    obtain ⟨f0, f8, f16⟩ := hoth k _ (by unfold N_NARR; omega) (by omega)
      ⟨by rw [hmem6, e0], by rw [hmem6, e8], by rw [hmem6, e16]⟩
    exact ⟨by rw [hmemT, f0], by rw [hmemT, f8], by rw [hmemT, f16]⟩
  · obtain ⟨f0, f8, f16⟩ := hnar
    exact ⟨by rw [hmemT, f0], by rw [hmemT, f8], by rw [hmemT, f16]⟩

theorem us_ret_fail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 122)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 4 4 v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧ v.getReg .x10 = 1#64 ∧
      v.getReg .x1 = s0.getReg .x1 ∧ v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧
      (∀ a, v.getMem a = u.getMem a) := by
  obtain ⟨v, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u hfr usS122 usI122 (by decide) hpc
    (by simp only [usS122.res, E.eval]; decide)
    (by simp only [Result.obligs, usS122.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS122.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS122.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
    (by decide) usM122
  refine ⟨v, Steps.of_eq hs1 rfl rfl, hpc1, ?_, hx1, hx2, hr1, hm1⟩
  rw [hx10]; simp only [SymState.toState_getReg, usS122.res, RegFile.get, E.eval] <;> try rfl

/-! ### `decodeSig` bridge -/

theorem extract0_toNat (sig : Bytes S_BYTES) : (sig.extractLsb' 0 1182).toNat = sig.toNat % 2 ^ 1182 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem decodeSig_big {sig : Bytes S_BYTES} (h : smallRadices.prod ≤ sig.toNat % 2 ^ 1182) :
    decodeSig sig = none := by
  unfold decodeSig
  by_cases hp : sig.getLsbD 22991 = true
  · rw [if_pos hp]
  · rw [if_neg hp, extract0_toNat, FracCodec.decodeChecked_eq_none.mpr h]

theorem decodeSig_pad {sig : Bytes S_BYTES} (h : sig.getLsbD 22991 = true) : decodeSig sig = none := by
  unfold decodeSig; rw [if_pos h]

/-- The `SMALL` digit of Merkle slot `k` is the hi digit `hidE` of its `NARR`-ordered `HIDIG` index `138 + k`. -/
theorem merkleSmallIdx_hidE {k : Nat} (hk : k < 41) : merkleSmallIdx k = 4 + hidE (138 + k) := by
  unfold merkleSmallIdx hidE; split_ifs <;> omega

/-- A successful decode is exactly what `unpack_sig` computes: `SMALL` canonical, `NARR` holds `wireNode` (node
    `179` = the gate-carry slot's wire value, nodes `171..174` the HT-carried slots `lo + sq · 2^107`) and the
    counters are the low `SMALL` digits. -/
theorem decodeSig_wire {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.toNat % 2 ^ 1182 < smallRadices.prod ∧
    (∀ i < 180, narrNodeOf p i = wireNode sig (sig.toNat % 2 ^ 1182) i) ∧
    (∀ l : Fin D_LAYERS, p.ctrsHt l = ((sig.toNat % 2 ^ 1182) / ctrProd l.val) % htWireRadix l.val) := by
  obtain ⟨ds, _, hds, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  rw [extract0_toNat] at hds
  set V := sig.toNat % 2 ^ 1182 with hV
  have hlt : V < smallRadices.prod := by
    by_contra hge
    rw [FracCodec.decodeChecked_eq_none.mpr (by omega)] at hds; cases hds
  have hdsE : ds = FracCodec.decode smallRadices V := by
    unfold FracCodec.decodeChecked at hds; rw [if_pos hlt] at hds; exact (Option.some.inj hds).symm
  subst hdsE
  refine ⟨hlt, ?_, ?_⟩
  · intro i hi
    unfold wireNode
    by_cases h13 : i < 13
    · rw [if_pos h13]
      have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by unfold narrNodeOf; rw [dif_pos h13]
      rw [e, hs1]
      show slotOfParts (sig.extractLsb' (1182 + 121 * i) 121) ((FracCodec.decode smallRadices V).getD (8 + i) 0) = _
      rw [show 8 + i = 4 + hidE i by unfold hidE; rw [if_pos (by omega)] <;> omega,
        decode_small_hi V (hidE_lt (by omega))]
      unfold wirePos; rw [if_pos (by omega)]
    · by_cases hR : i = 13
      · subst hR
        rw [if_neg h13, if_pos rfl, show narrNodeOf p 13 = p.r.setWidth 129 from narrNodeOf_R p, hr]
      · rw [if_neg h13, if_neg hR]
        by_cases h139 : i < 139
        · rw [if_pos h139]
          have hw : wirePos i = 2852 + 122 * (i - 14) := by unfold wirePos; rw [if_neg (by omega), if_pos h139]
          have e : narrNodeOf p i = p.chains ⟨i - 14, by unfold CHAIN_SLOTS; omega⟩ := by
            unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_pos h139]
          rw [e, hch]
          show chainOfParts (sig.extractLsb' (2852 + 122 * (i - 14)) 122)
            ((FracCodec.decode smallRadices V).getD (21 + (i - 14)) 0) = _
          rw [show 21 + (i - 14) = 4 + hidE (i - 1) by unfold hidE; rw [if_pos (by omega)] <;> omega,
            decode_small_hi V (hidE_lt (by omega)), hw]
        · rw [if_neg h139]
          obtain ⟨k, rfl⟩ : ∃ k, i = 139 + k := ⟨i - 139, by omega⟩
          have hk41 : k < 41 := by omega
          have e : narrNodeOf p (139 + k) = p.merkle ⟨k, by unfold MERKLE_SLOTS; omega⟩ := by
            unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_neg h139, dif_pos hi]
            exact congrArg p.merkle (Fin.ext (by simp))
          rw [e, hmk]
          show ofParts (sig.extractLsb' (18102 + merkleOff k) (merkleLoBits k))
            ((FracCodec.decode smallRadices V).getD (merkleSmallIdx k) 0) = _
          rw [merkleSmallIdx_hidE hk41, decode_small_hi V (hidE_lt (by omega)), ← wirePos_merkle hk41,
            ← wireW_merkle hk41, show 138 + k = 139 + k - 1 by omega]
  · intro l
    rw [hc l, decode_small_lo V (by have := l.isLt; unfold D_LAYERS at this; omega)]

/-! ### `unpack_sig` ↔ `decodeSig` -/

/-- Steps / cycles of `unpack_sig` on the accept path (reject paths: pad bit set `26 / 26`, `SMALL ≥ ∏`
    `16,053 / 26,433`). -/
def US_STEPS : Nat := 27526
def US_CYCLES : Nat := 37906

/-- NARR node `179` is the gate-carry Merkle slot `GC_SLOT = 40`. -/
theorem narrNodeOf_179 (p : ParsedSig) : narrNodeOf p 179 = p.merkle ⟨GC_SLOT, by decide⟩ := rfl

/-- `narrNodeOf` of a gate-carry splice: only node `179` (Merkle slot `40`) changes. -/
theorem narrNodeOf_gcSpliceSig (p : ParsedSig) (c i : Nat) :
    narrNodeOf (gcSpliceSig p c) i = if i = 179 then gcSplice (narrNodeOf p 179) c else narrNodeOf p i := by
  by_cases h179 : i = 179
  · subst h179; rw [if_pos rfl]; rfl
  · rw [if_neg h179]
    unfold narrNodeOf
    split_ifs with h1 h2 h3 h4 <;> try rfl
    simp only [gcSpliceSig]
    split_ifs with h5
    · exfalso; simp only [GC_SLOT] at h5; omega
    · rfl

/-- `NARR` node `139 + k` is Merkle slot `k`. -/
theorem narrNodeOf_merkle (p : ParsedSig) {k : Nat} (hk : k < 41) :
    narrNodeOf p (139 + k) = p.merkle ⟨k, by unfold MERKLE_SLOTS; omega⟩ := by
  unfold narrNodeOf
  rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  exact congrArg p.merkle (Fin.ext (by simp))

/-- The four HT-carried wire nodes of a decoded signature (also after the gate-carry splice) are `< 2^128`
    (`lo107 + sq · 2^107`, `sq < 150`): `ht_carry`'s `lo1 >> 43` is exactly `w / 2^107` and the hi word is `0`. -/
theorem decodeSig_carryWire_lt {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) (c : Nat)
    {l : Nat} (hl : l < 4) : (htCarryWire (gcSpliceSig p c) l).toNat < 2 ^ 128 := by
  obtain ⟨_, hwire, _⟩ := decodeSig_wire h
  have hk := htCarrySlot_range l
  have e0 := narrNodeOf_merkle (gcSpliceSig p c) (k := htCarrySlot l) (by omega)
  rw [narrNodeOf_gcSpliceSig, if_neg (by omega)] at e0
  have e1 : htCarryWire (gcSpliceSig p c) l = narrNodeOf p (139 + htCarrySlot l) := by rw [e0]; rfl
  rw [e1, hwire _ (by omega), wireNode_car sig _ (by omega) (by omega)]
  have hd := hdig_lt150 (sig.toNat % 2 ^ 1182) (hidE (139 + htCarrySlot l - 1))
  have hN := ofParts_toNat (H := 256) (by norm_num) (sig.extractLsb' (wirePos (139 + htCarrySlot l)) 107)
    (lt_trans hd (by norm_num))
  rw [extractLsb'_toNat_sigWin] at hN
  have hw := sigWin_lt sig (wirePos (139 + htCarrySlot l)) 107
  rw [hN]; omega

set_option maxHeartbeats 400000 in
/-- **`unpack_sig` spec** (verify image, called with `ra` and an `SpOK` stack): with the signature bits at
    `SIG = 80` and `HT_PARAMS` initialised (`us_ctr2` reads `htMaxCtr l` at `+64`), `unpack_sig` returns to `ra` with
    `a0 = 1` iff `decodeSig sig = none`; on `decodeSig sig = some p` it returns `a0 = 0`,
    `NarrSigAt t (gcSpliceSig p 0)` (node `179` = the gate-carry slot's wire value shifted up by the `16` carried
    bits, still zero; nodes `171..174` = the HT-carried slots `lo + sq · 2^107` as decoded) and
    `CTRS[1 + l] = p.ctrsHt l`, in exactly `27,526` steps / `37,906` cycles (always `≤`). Only `usMem sp`
    (`CTRS[1..4]`, `NARR`, `LIMBS`/`HIDIG`, its `16`-byte stack slot) and `unpackSigClob` change. -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧
        NarrSigAt t (gcSpliceSig p 0) ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) := by
  set V := sig.toNat % 2 ^ 1182 with hV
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
  obtain ⟨t0, hs0, hpc0, hfr0⟩ := us_p0 s (by rw [hpc]; decide) hsp sig hsig
  by_cases hpad : sig.getLsbD 22991 = true
  · rw [if_pos hpad] at hpc0
    obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_fail s hsp t0 hpc0 hfr0
    have hnone : decodeSig sig = none := decodeSig_pad hpad
    refine ⟨t, 26, 26, Steps.of_eq (hs0.trans hs8) rfl rfl, by unfold US_STEPS; norm_num,
      by unfold US_CYCLES; norm_num, hpc8, hregs t hx1 hx2 hr8, hmemF t0 t hfr0 hm8, fun _ => hx10, ?_⟩
    intro p hp; rw [hnone] at hp; cases hp
  rw [if_neg hpad] at hpc0
  obtain ⟨t1, hs1, hpc1, hl1, hfr1⟩ := us_p1 s hsp sig hsig t0 hpc0 hfr0
  have hV1182 : V < 2 ^ 1182 := Nat.mod_lt _ (by positivity)
  obtain ⟨t1', hs1', hpc1', hinv2⟩ := us_ctr_entry s hsp V t1 hpc1 hl1 hV1182 hfr1
  obtain ⟨t2, hs2, hpc2, hinv2'⟩ := us_ctr_loop s hsp ht V 4 0 rfl (by norm_num) t1' hpc1' hinv2
  obtain ⟨t3, hs3, hpc3, hl3, hhd3, hct3, hfr3⟩ := us_sq s hsp V t2 hpc2 hinv2'
  obtain ⟨t4, hs4, hpc4, hinv4⟩ := us_chunks s hsp V t3 hpc3 hl3 hhd3 hct3 hfr3
  obtain ⟨t5, hs5, hpc5, ⟨ls5, hlen5, hok5, hla5, hval5⟩, hhd5, hct5, hfr5⟩ := us_69t s hsp V t4 hpc4 hinv4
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
    obtain ⟨t7, hs7, hpc7, hinv7⟩ := us_walk s hsp sig hsig V t6 hpc6
      (fun j hj hor => by rw [getByte_congr hm6]; exact hhd5 j hj hor) (fun l hl => by rw [hm6]; exact hct5 l hl) hfr6
    obtain ⟨t8, hs8, hpc8, hinv8⟩ := us_seg_car s hsp sig hsig V t7 hpc7 hinv7
    obtain ⟨t9, hs9, hpc9, hinv9⟩ := us_walk_loop s hsp sig hsig V 179 le_rfl 4 175 rfl (by norm_num)
      (fun j h1 h2 => by omega) t8 hpc8 hinv8
    rw [wsum_walk.2] at hs9
    obtain ⟨t, hs10, hpc10, hx10, hx1, hx2, hr10, hmem10, hct10, hn10, h179⟩ :=
      us_tail179 s hsp sig hsig V t9 hpc9 hinv9
    have hlt := hzero.mp hz
    have hall := hs0.trans hs1 |>.trans hs1' |>.trans hs2 |>.trans hs3 |>.trans hs4 |>.trans hs5 |>.trans hs6
      |>.trans hs7 |>.trans hs8 |>.trans hs9 |>.trans hs10
    refine ⟨t, US_STEPS, US_CYCLES, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hpc10, hregs t hx1 hx2 hr10,
      hmem10, ?_, ?_⟩
    · intro hnone
      exfalso
      unfold decodeSig at hnone
      rw [if_neg hpad, extract0_toNat, ← hV] at hnone
      cases hd : FracCodec.decodeChecked smallRadices V with
      | none => have := FracCodec.decodeChecked_eq_none.mp hd; omega
      | some ds => rw [hd] at hnone; simp at hnone
    · intro p hp
      obtain ⟨_, hwire, hctrs⟩ := decodeSig_wire hp
      refine ⟨rfl, rfl, hx10, fun i hi => ?_, fun l => ?_⟩
      · rw [narrNodeOf_gcSpliceSig]
        by_cases h179' : i = 179
        · subst h179'
          rw [if_pos rfl, hwire 179 (by norm_num)]
          exact h179
        · rw [if_neg h179', hwire i (by unfold N_NARR at hi; omega)]
          exact hn10 i (by unfold N_NARR at hi; omega)
      · rw [hct10 l.val (by have := l.isLt; unfold D_LAYERS at this; omega), hctrs l]
  · rw [if_neg hz] at hpc6
    obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_fail s hsp t6 hpc6 hfr6
    have hnone : decodeSig sig = none := decodeSig_big (by have := mt hzero.mpr hz; omega)
    have hall := hs0.trans hs1 |>.trans hs1' |>.trans hs2 |>.trans hs3 |>.trans hs4 |>.trans hs5 |>.trans hs6
      |>.trans hs8
    refine ⟨t, 16053, 26433, Steps.of_eq hall rfl rfl, by unfold US_STEPS; norm_num, by unfold US_CYCLES; norm_num,
      hpc8, hregs t hx1 hx2 hr8, hmemF t6 t hfr6 hm8, fun _ => hx10, ?_⟩
    intro p hp; rw [hnone] at hp; cases hp

/-- `unpackSig_spec` from the loader's byte view of the signature (`SigBytesAt`). -/
theorem unpackSig_spec_bytes (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBytesAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧
        NarrSigAt t (gcSpliceSig p 0) ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) :=
  unpackSig_spec s hpc sig (SigBitsAt.of_bytes hsig) ht hsp

end ShrincsGolfCandidate.Bgs4.Machine.SigUnpack
