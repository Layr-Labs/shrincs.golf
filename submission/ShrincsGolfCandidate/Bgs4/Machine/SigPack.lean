import ShrincsGolfCandidate.Bgs4.Machine.SigCodec
import ShrincsGolfCandidate.Bgs4.Machine.Divmod128

/-!
# `S = 2,889 B` `pack_sig` ↔ `Scheme.encodeSig ∘ carryCompress` (`SigPack.lean`)

`packSig_spec`: sign's `pack_sig` (`150` insns at `SG_PC_pack_sig`) first divides the five carried Merkle nodes
`NARR[144, 153, 162, 172, 173]` by `carryP j` (`read_sig_node`, `divmod_128_by_u32`, `write_sig_node`), swaps them
to the wire tail (`swap_carried_narr`), then zeroes `[LIMBS, WBUF_END)`, Horner-encodes `SMALL` (the `180` hi digits
of wire nodes `180..0`, `R` = node `12` skipped: `141` slots, `67` chain / plain Merkle, carried radices
`82, 82, 83, 83, 62` for nodes `176..180`, then the `4` counters by `htMaxCtr l`), copies the `38` limbs into `WBUF`
(`SMALL` = bits `[0, 1187)`), ORs the `181` wire nodes into the raw stream with `put_bits`
(`12 × 121 | R 97 | 128 × 122 | 35 × 121 | 5 × 105` from bit `1187`), and copies `2,889` bytes `WBUF → SIG`.
Result: `readBuffer t 80 2889 = encodeSig (carryCompress p)` in exactly `PS_STEPS` steps / `PS_CYCLES` cycles.

The prologue (`ps_pre`, words `0..37`) is proved for arbitrary `NARR` contents (`packView p`: the carried nodes
truncated to `128` bits and divided); the body (`38..149`) runs on the wire view of `packView p`, with the frame
taken relative to the virtual entry state `virt s u` (`ra`/`sp` of the caller, memory after the prologue).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigPack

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

def psLit : List (BitVec 32) := [0xff010113#32, 0x00113023#32, 0x09000513#32, 0xf5cff0ef#32, 0x0000d537#32, 0x16e50513#32, 0x440000ef#32, 0x09000513#32, 0xf2cff0ef#32, 0x09900513#32, 0xf40ff0ef#32, 0x0000d537#32, 0x16e50513#32, 0x424000ef#32, 0x09900513#32, 0xf10ff0ef#32, 0x0a200513#32, 0xf24ff0ef#32, 0x0000d537#32, 0xefd50513#32, 0x408000ef#32, 0x0a200513#32, 0xef4ff0ef#32, 0x0ac00513#32, 0xf08ff0ef#32, 0x0000d537#32, 0xefd50513#32, 0x3ec000ef#32, 0x0ac00513#32, 0xed8ff0ef#32, 0x0ad00513#32, 0xeecff0ef#32, 0x00011537#32, 0x62350513#32, 0x3d0000ef#32, 0x0ad00513#32, 0xebcff0ef#32, 0x32c000ef#32, 0x000052b7#32, 0x80028293#32, 0x27000313#32, 0x0002b023#32, 0x00828293#32, 0xfff30313#32, 0xfe031ae3#32, 0x0b400493#32, 0x00c00293#32, 0x06548c63#32, 0x00048513#32, 0xea4ff0ef#32, 0x0b000293#32, 0x0254de63#32, 0x08d4b293#32, 0x00d4b313#32, 0x03928393#32, 0x406383b3#32, 0x0077d5b3#32, 0x04000e13#32, 0x407e0e33#32, 0x01c81e33#32, 0x01c5e5b3#32, 0x04300513#32, 0x04a00e13#32, 0x026e0e33#32, 0x01c50533#32, 0x02c0006f#32, 0x0297d593#32, 0x0b400293#32, 0x00548e63#32, 0x0b200293#32, 0x0054d663#32, 0x05200513#32, 0x0100006f#32, 0x05300513#32, 0x0080006f#32, 0x03e00513#32, 0xe51ff0ef#32, 0xfff48493#32, 0xf804d0e3#32, 0x00300493#32, 0x00749293#32, 0x00003337#32, 0xc0030313#32, 0x006282b3#32, 0x0402b503#32, 0x00349293#32, 0x00001337#32, 0x35830313#32, 0x006282b3#32, 0x0002b583#32, 0xe19ff0ef#32, 0xfff48493#32, 0xfc04d8e3#32, 0x000052b7#32, 0x80028293#32, 0x00005337#32, 0x02500393#32, 0x0002ee03#32, 0x01c32023#32, 0x00428293#32, 0x00430313#32, 0xfff38393#32, 0xfe0396e3#32, 0x0002ee03#32, 0x01c32023#32, 0x00000493#32, 0x4a300913#32, 0x0b500993#32, 0x00048513#32, 0xdb4ff0ef#32, 0x00090513#32, 0x04000593#32, 0x00070613#32, 0xdedff0ef#32, 0x00c00293#32, 0x02548e63#32, 0x08d4b293#32, 0x00d4b313#32, 0x03928593#32, 0x406585b3#32, 0x0b04b393#32, 0x0013c393#32, 0x00439393#32, 0x407585b3#32, 0x04090513#32, 0x00078613#32, 0xdb9ff0ef#32, 0x00b90933#32, 0x04090913#32, 0x0180006f#32, 0x04090513#32, 0x02100593#32, 0x00078613#32, 0xd9dff0ef#32, 0x06190913#32, 0x00148493#32, 0xf934c8e3#32, 0x000052b7#32, 0x05000313#32, 0x000013b7#32, 0xb4938393#32, 0x0002ce03#32, 0x01c30023#32, 0x00128293#32, 0x00130313#32, 0xfff38393#32, 0xfe0396e3#32, 0x00013083#32, 0x01010113#32, 0x00008067#32]
def psB0 : List (BitVec 32) := (psLit.drop 0).take 2
shrincs_block psS0 := symRun {} psB0 0x1000#64 6
theorem psI0 : allPcIndep psB0 = true := rfl
theorem psP0 : regFilePreserved [.x2] psS0.res.st.regs = true := rfl
def psB2 : List (BitVec 32) := (psLit.drop 2).take 1
shrincs_block psS2 := symRun {} psB2 0x1000#64 5
theorem psI2 : allPcIndep psB2 = true := rfl
theorem psP2 : regFilePreserved [.x10] psS2.res.st.regs = true := rfl
theorem psM2 : psS2.res.st.mem = [] := rfl
def psB4 : List (BitVec 32) := (psLit.drop 4).take 2
shrincs_block psS4 := symRun {} psB4 0x1000#64 6
theorem psI4 : allPcIndep psB4 = true := rfl
theorem psP4 : regFilePreserved [.x10] psS4.res.st.regs = true := rfl
theorem psM4 : psS4.res.st.mem = [] := rfl
def psB7 : List (BitVec 32) := (psLit.drop 7).take 1
shrincs_block psS7 := symRun {} psB7 0x1000#64 5
theorem psI7 : allPcIndep psB7 = true := rfl
theorem psP7 : regFilePreserved [.x10] psS7.res.st.regs = true := rfl
theorem psM7 : psS7.res.st.mem = [] := rfl
def psB9 : List (BitVec 32) := (psLit.drop 9).take 1
shrincs_block psS9 := symRun {} psB9 0x1000#64 5
theorem psI9 : allPcIndep psB9 = true := rfl
theorem psP9 : regFilePreserved [.x10] psS9.res.st.regs = true := rfl
theorem psM9 : psS9.res.st.mem = [] := rfl
def psB11 : List (BitVec 32) := (psLit.drop 11).take 2
shrincs_block psS11 := symRun {} psB11 0x1000#64 6
theorem psI11 : allPcIndep psB11 = true := rfl
theorem psP11 : regFilePreserved [.x10] psS11.res.st.regs = true := rfl
theorem psM11 : psS11.res.st.mem = [] := rfl
def psB14 : List (BitVec 32) := (psLit.drop 14).take 1
shrincs_block psS14 := symRun {} psB14 0x1000#64 5
theorem psI14 : allPcIndep psB14 = true := rfl
theorem psP14 : regFilePreserved [.x10] psS14.res.st.regs = true := rfl
theorem psM14 : psS14.res.st.mem = [] := rfl
def psB16 : List (BitVec 32) := (psLit.drop 16).take 1
shrincs_block psS16 := symRun {} psB16 0x1000#64 5
theorem psI16 : allPcIndep psB16 = true := rfl
theorem psP16 : regFilePreserved [.x10] psS16.res.st.regs = true := rfl
theorem psM16 : psS16.res.st.mem = [] := rfl
def psB18 : List (BitVec 32) := (psLit.drop 18).take 2
shrincs_block psS18 := symRun {} psB18 0x1000#64 6
theorem psI18 : allPcIndep psB18 = true := rfl
theorem psP18 : regFilePreserved [.x10] psS18.res.st.regs = true := rfl
theorem psM18 : psS18.res.st.mem = [] := rfl
def psB21 : List (BitVec 32) := (psLit.drop 21).take 1
shrincs_block psS21 := symRun {} psB21 0x1000#64 5
theorem psI21 : allPcIndep psB21 = true := rfl
theorem psP21 : regFilePreserved [.x10] psS21.res.st.regs = true := rfl
theorem psM21 : psS21.res.st.mem = [] := rfl
def psB23 : List (BitVec 32) := (psLit.drop 23).take 1
shrincs_block psS23 := symRun {} psB23 0x1000#64 5
theorem psI23 : allPcIndep psB23 = true := rfl
theorem psP23 : regFilePreserved [.x10] psS23.res.st.regs = true := rfl
theorem psM23 : psS23.res.st.mem = [] := rfl
def psB25 : List (BitVec 32) := (psLit.drop 25).take 2
shrincs_block psS25 := symRun {} psB25 0x1000#64 6
theorem psI25 : allPcIndep psB25 = true := rfl
theorem psP25 : regFilePreserved [.x10] psS25.res.st.regs = true := rfl
theorem psM25 : psS25.res.st.mem = [] := rfl
def psB28 : List (BitVec 32) := (psLit.drop 28).take 1
shrincs_block psS28 := symRun {} psB28 0x1000#64 5
theorem psI28 : allPcIndep psB28 = true := rfl
theorem psP28 : regFilePreserved [.x10] psS28.res.st.regs = true := rfl
theorem psM28 : psS28.res.st.mem = [] := rfl
def psB30 : List (BitVec 32) := (psLit.drop 30).take 1
shrincs_block psS30 := symRun {} psB30 0x1000#64 5
theorem psI30 : allPcIndep psB30 = true := rfl
theorem psP30 : regFilePreserved [.x10] psS30.res.st.regs = true := rfl
theorem psM30 : psS30.res.st.mem = [] := rfl
def psB32 : List (BitVec 32) := (psLit.drop 32).take 2
shrincs_block psS32 := symRun {} psB32 0x1000#64 6
theorem psI32 : allPcIndep psB32 = true := rfl
theorem psP32 : regFilePreserved [.x10] psS32.res.st.regs = true := rfl
theorem psM32 : psS32.res.st.mem = [] := rfl
def psB35 : List (BitVec 32) := (psLit.drop 35).take 1
shrincs_block psS35 := symRun {} psB35 0x1000#64 5
theorem psI35 : allPcIndep psB35 = true := rfl
theorem psP35 : regFilePreserved [.x10] psS35.res.st.regs = true := rfl
theorem psM35 : psS35.res.st.mem = [] := rfl
def psB38 : List (BitVec 32) := (psLit.drop 38).take 3
shrincs_block psS38 := symRun {} psB38 0x1000#64 7
theorem psI38 : allPcIndep psB38 = true := rfl
theorem psP38 : regFilePreserved [.x5, .x6] psS38.res.st.regs = true := rfl
theorem psM38 : psS38.res.st.mem = [] := rfl
def psB41 : List (BitVec 32) := (psLit.drop 41).take 4
shrincs_block psS41 := symRun {} psB41 0x1000#64 8
theorem psI41 : allPcIndep psB41 = true := rfl
theorem psP41 : regFilePreserved [.x5, .x6] psS41.res.st.regs = true := rfl
def psB45 : List (BitVec 32) := (psLit.drop 45).take 1
shrincs_block psS45 := symRun {} psB45 0x1000#64 5
theorem psI45 : allPcIndep psB45 = true := rfl
theorem psP45 : regFilePreserved [.x9] psS45.res.st.regs = true := rfl
theorem psM45 : psS45.res.st.mem = [] := rfl
def psB46 : List (BitVec 32) := (psLit.drop 46).take 2
shrincs_block psS46 := symRun {} psB46 0x1000#64 6
theorem psI46 : allPcIndep psB46 = true := rfl
theorem psP46 : regFilePreserved [.x5] psS46.res.st.regs = true := rfl
theorem psM46 : psS46.res.st.mem = [] := rfl
def psB48 : List (BitVec 32) := (psLit.drop 48).take 1
shrincs_block psS48 := symRun {} psB48 0x1000#64 5
theorem psI48 : allPcIndep psB48 = true := rfl
theorem psP48 : regFilePreserved [.x10] psS48.res.st.regs = true := rfl
theorem psM48 : psS48.res.st.mem = [] := rfl
def psB50 : List (BitVec 32) := (psLit.drop 50).take 2
shrincs_block psS50 := symRun {} psB50 0x1000#64 6
theorem psI50 : allPcIndep psB50 = true := rfl
theorem psP50 : regFilePreserved [.x5] psS50.res.st.regs = true := rfl
theorem psM50 : psS50.res.st.mem = [] := rfl
def psB52 : List (BitVec 32) := (psLit.drop 52).take 14
shrincs_block psS52 := symRun {} psB52 0x1000#64 18
theorem psI52 : allPcIndep psB52 = true := rfl
theorem psP52 : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x28] psS52.res.st.regs = true := rfl
theorem psM52 : psS52.res.st.mem = [] := rfl
def psB66 : List (BitVec 32) := (psLit.drop 66).take 3
shrincs_block psS66 := symRun {} psB66 0x1000#64 7
theorem psI66 : allPcIndep psB66 = true := rfl
theorem psP66 : regFilePreserved [.x5, .x11] psS66.res.st.regs = true := rfl
theorem psM66 : psS66.res.st.mem = [] := rfl
def psB69 : List (BitVec 32) := (psLit.drop 69).take 2
shrincs_block psS69 := symRun {} psB69 0x1000#64 6
theorem psI69 : allPcIndep psB69 = true := rfl
theorem psP69 : regFilePreserved [.x5] psS69.res.st.regs = true := rfl
theorem psM69 : psS69.res.st.mem = [] := rfl
def psB71 : List (BitVec 32) := (psLit.drop 71).take 2
shrincs_block psS71 := symRun {} psB71 0x1000#64 6
theorem psI71 : allPcIndep psB71 = true := rfl
theorem psP71 : regFilePreserved [.x10] psS71.res.st.regs = true := rfl
theorem psM71 : psS71.res.st.mem = [] := rfl
def psB73 : List (BitVec 32) := (psLit.drop 73).take 2
shrincs_block psS73 := symRun {} psB73 0x1000#64 6
theorem psI73 : allPcIndep psB73 = true := rfl
theorem psP73 : regFilePreserved [.x10] psS73.res.st.regs = true := rfl
theorem psM73 : psS73.res.st.mem = [] := rfl
def psB75 : List (BitVec 32) := (psLit.drop 75).take 1
shrincs_block psS75 := symRun {} psB75 0x1000#64 5
theorem psI75 : allPcIndep psB75 = true := rfl
theorem psP75 : regFilePreserved [.x10] psS75.res.st.regs = true := rfl
theorem psM75 : psS75.res.st.mem = [] := rfl
def psB77 : List (BitVec 32) := (psLit.drop 77).take 2
shrincs_block psS77 := symRun {} psB77 0x1000#64 6
theorem psI77 : allPcIndep psB77 = true := rfl
theorem psP77 : regFilePreserved [.x9] psS77.res.st.regs = true := rfl
theorem psM77 : psS77.res.st.mem = [] := rfl
def psB79 : List (BitVec 32) := (psLit.drop 79).take 1
shrincs_block psS79 := symRun {} psB79 0x1000#64 5
theorem psI79 : allPcIndep psB79 = true := rfl
theorem psP79 : regFilePreserved [.x9] psS79.res.st.regs = true := rfl
theorem psM79 : psS79.res.st.mem = [] := rfl
def psB80 : List (BitVec 32) := (psLit.drop 80).take 10
shrincs_block psS80 := symRun {} psB80 0x1000#64 14
theorem psI80 : allPcIndep psB80 = true := rfl
theorem psP80 : regFilePreserved [.x5, .x6, .x10, .x11] psS80.res.st.regs = true := rfl
theorem psM80 : psS80.res.st.mem = [] := rfl
def psB91 : List (BitVec 32) := (psLit.drop 91).take 2
shrincs_block psS91 := symRun {} psB91 0x1000#64 6
theorem psI91 : allPcIndep psB91 = true := rfl
theorem psP91 : regFilePreserved [.x9] psS91.res.st.regs = true := rfl
theorem psM91 : psS91.res.st.mem = [] := rfl
def psB93 : List (BitVec 32) := (psLit.drop 93).take 4
shrincs_block psS93 := symRun {} psB93 0x1000#64 8
theorem psI93 : allPcIndep psB93 = true := rfl
theorem psP93 : regFilePreserved [.x5, .x6, .x7] psS93.res.st.regs = true := rfl
theorem psM93 : psS93.res.st.mem = [] := rfl
def psB99 : List (BitVec 32) := (psLit.drop 99).take 4
shrincs_block psS99 := symRun {} psB99 0x1000#64 8
theorem psI99 : allPcIndep psB99 = true := rfl
theorem psP99 : regFilePreserved [.x5, .x6, .x7] psS99.res.st.regs = true := rfl
theorem psM99 : psS99.res.st.mem = [] := rfl
def psB105 : List (BitVec 32) := (psLit.drop 105).take 3
shrincs_block psS105 := symRun {} psB105 0x1000#64 7
theorem psI105 : allPcIndep psB105 = true := rfl
theorem psP105 : regFilePreserved [.x9, .x18, .x19] psS105.res.st.regs = true := rfl
theorem psM105 : psS105.res.st.mem = [] := rfl
def psB108 : List (BitVec 32) := (psLit.drop 108).take 1
shrincs_block psS108 := symRun {} psB108 0x1000#64 5
theorem psI108 : allPcIndep psB108 = true := rfl
theorem psP108 : regFilePreserved [.x10] psS108.res.st.regs = true := rfl
theorem psM108 : psS108.res.st.mem = [] := rfl
def psB110 : List (BitVec 32) := (psLit.drop 110).take 3
shrincs_block psS110 := symRun {} psB110 0x1000#64 7
theorem psI110 : allPcIndep psB110 = true := rfl
theorem psP110 : regFilePreserved [.x10, .x11, .x12] psS110.res.st.regs = true := rfl
theorem psM110 : psS110.res.st.mem = [] := rfl
def psB114 : List (BitVec 32) := (psLit.drop 114).take 2
shrincs_block psS114 := symRun {} psB114 0x1000#64 6
theorem psI114 : allPcIndep psB114 = true := rfl
theorem psP114 : regFilePreserved [.x5] psS114.res.st.regs = true := rfl
theorem psM114 : psS114.res.st.mem = [] := rfl
def psB116 : List (BitVec 32) := (psLit.drop 116).take 10
shrincs_block psS116 := symRun {} psB116 0x1000#64 14
theorem psI116 : allPcIndep psB116 = true := rfl
theorem psP116 : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] psS116.res.st.regs = true := rfl
theorem psM116 : psS116.res.st.mem = [] := rfl
def psB127 : List (BitVec 32) := (psLit.drop 127).take 3
shrincs_block psS127 := symRun {} psB127 0x1000#64 7
theorem psI127 : allPcIndep psB127 = true := rfl
theorem psP127 : regFilePreserved [.x18] psS127.res.st.regs = true := rfl
theorem psM127 : psS127.res.st.mem = [] := rfl
def psB130 : List (BitVec 32) := (psLit.drop 130).take 3
shrincs_block psS130 := symRun {} psB130 0x1000#64 7
theorem psI130 : allPcIndep psB130 = true := rfl
theorem psP130 : regFilePreserved [.x10, .x11, .x12] psS130.res.st.regs = true := rfl
theorem psM130 : psS130.res.st.mem = [] := rfl
def psB134 : List (BitVec 32) := (psLit.drop 134).take 1
shrincs_block psS134 := symRun {} psB134 0x1000#64 5
theorem psI134 : allPcIndep psB134 = true := rfl
theorem psP134 : regFilePreserved [.x18] psS134.res.st.regs = true := rfl
theorem psM134 : psS134.res.st.mem = [] := rfl
def psB135 : List (BitVec 32) := (psLit.drop 135).take 2
shrincs_block psS135 := symRun {} psB135 0x1000#64 6
theorem psI135 : allPcIndep psB135 = true := rfl
theorem psP135 : regFilePreserved [.x9] psS135.res.st.regs = true := rfl
theorem psM135 : psS135.res.st.mem = [] := rfl
def psB137 : List (BitVec 32) := (psLit.drop 137).take 4
shrincs_block psS137 := symRun {} psB137 0x1000#64 8
theorem psI137 : allPcIndep psB137 = true := rfl
theorem psP137 : regFilePreserved [.x5, .x6, .x7] psS137.res.st.regs = true := rfl
theorem psM137 : psS137.res.st.mem = [] := rfl
def psB143 : List (BitVec 32) := (psLit.drop 143).take 4
shrincs_block psS143 := symRun {} psB143 0x1000#64 8
theorem psI143 : allPcIndep psB143 = true := rfl
theorem psP143 : regFilePreserved [.x5, .x6, .x7] psS143.res.st.regs = true := rfl
theorem psM143 : psS143.res.st.mem = [] := rfl
def psB147 : List (BitVec 32) := (psLit.drop 147).take 2
shrincs_block psS147 := symRun {} psB147 0x1000#64 6
theorem psI147 : allPcIndep psB147 = true := rfl
theorem psP147 : regFilePreserved [.x1, .x2] psS147.res.st.regs = true := rfl
theorem psM147 : psS147.res.st.mem = [] := rfl
set_option maxRecDepth 100000 in
theorem psCode_eq : packSigCode = psLit := rfl

abbrev PS : Word := AutoLayout.SG_PC_pack_sig
abbrev pcP (k : Nat) : Word := PS + BitVec.ofNat 64 (4 * k)

theorem codeAt_ps : CodeAt signImage PS psLit := psCode_eq ▸ codeAt_packSig_sign

theorem pcP_toNat {k : Nat} (hk : k < 1000) : (pcP k).toNat = 0x28a8 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (PS : Word).toNat = 0x28a8 from rfl]; omega

theorem pcP_even {k : Nat} (hk : k < 1000) : pcP k &&& ~~~1#64 = pcP k :=
  and_not1_of_even (by rw [pcP_toNat hk]; omega)

/-! ### Frame invariant -/

/-- Registers `pack_sig` may change inside its body (`ra`, `sp` are restored on return). -/
def psClob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29]

/-- Memory `pack_sig` writes (besides its stack slot): `SIG` dwords `[80, 2984)` and `[LIMBS, WBUF_END)`. -/
def psRegions : List (Nat × Nat) := [(80, 2984), (0x4800, 0x5b80)]

def psMem (sp : Word) : List (Nat × Nat) := psRegions ++ [(sp.toNat - 16, sp.toNat)]

def spP (s0 : MachineState) : Word := s0.getReg .x2 + 0xfffffffffffffff0#64

theorem spP_toNat {s0 : MachineState} (h : SpOK (s0.getReg .x2)) :
    (spP s0).toNat = (s0.getReg .x2).toNat - 16 := by
  obtain ⟨_, hlo, _⟩ := h
  unfold spP
  have hc : (0xfffffffffffffff0#64 : Word).toNat = 18446744073709551600 := rfl
  rw [BitVec.toNat_add, hc]; have := (s0.getReg .x2).isLt; omega

structure PsFrame (s0 u : MachineState) : Prop where
  sp : u.getReg .x2 = spP s0
  ra : u.getMem (spP s0) = s0.getReg .x1
  regs : RegsPreserved psClob s0 u
  mem : MemEqOutside (psMem (s0.getReg .x2)) s0 u

theorem PsFrame.step {s0 u v : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ psClob) (hx2 : Reg.x2 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (∀ rng ∈ psRegions, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → v.getMem a = u.getMem a) :
    PsFrame s0 v where
  sp := (hr .x2 hx2).trans h.sp
  ra := by
    have h16 := spP_toNat hsp
    have := hsp.2.1
    rw [hm _ (by
      intro rng hrng; simp only [psRegions, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> dsimp only <;> omega), h.ra]
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a ha => (hm a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans (h.mem a ha)

/-- Dwords in `[2984, 0x4800)` (`CTRS`, `HT_PARAMS`, `NARR`) and below `80` are never written. -/
theorem PsFrame.keep {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {a : Word}
    (ha : (2984 ≤ a.toNat ∧ a.toNat < 0x4800) ∨ a.toNat < 80) : u.getMem a = s0.getMem a :=
  h.mem a (by
    intro rng hr; simp only [psMem, psRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have := hsp.2.1
    rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega)

theorem PsFrame.narr {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u) {i : Nat} {nd : Node}
    (hi : i < N_NARR) (hn : NarrAt s0 i nd) : NarrAt u i nd := by
  obtain ⟨e0, e8, e16⟩ := hn
  exact ⟨by rw [h.keep hsp (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega)), e0],
    by rw [h.keep hsp (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega)), e8],
    by rw [h.keep hsp (Or.inl (by rw [narrW_toNat hi (by norm_num)]; unfold N_NARR at hi; omega)), e16]⟩

theorem PsFrame.htParams {s0 u : MachineState} (hsp : SpOK (s0.getReg .x2)) (h : PsFrame s0 u)
    (ht : HtParamsTableAt s0) : HtParamsTableAt u :=
  htParams_of_getMem ht (fun a h1 h2 => h.keep hsp (Or.inl ⟨by omega, by omega⟩))

/-! ### Call helpers -/

theorem ps_call_rsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_read_sig_node) (hidx : idx < 150)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (hn : NarrAt u i nd) :
    ∃ v, Steps signImage u 8 8 v ∧ v.pc = pcP (idx + 1) ∧ v.getReg .x14 = nodeLo0 nd ∧
      v.getReg .x15 = nodeLo1 nd ∧ v.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved (.x1 :: readSigNodeClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨e0, e8, e16⟩ := hn
  obtain ⟨v, hs1, hpc1, h14, h15, h16, hm1, hr1⟩ := readSigNode_narr codeAt_readSigNode_sign v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], h14, h15, h16,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := readSigNodeClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem ps_call_muladd (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_muladd_limbs) (hidx : idx < 150)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32)
    (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hl : LimbsAt u ls)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 D) (ha1 : u.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ v, Steps signImage u 309 423 v ∧ v.pc = pcP (idx + 1) ∧ LimbsAt v (FracCodec.mulAddLimbs32 D ls c).1 ∧
      RegsPreserved (.x1 :: mulAddLimbsClob) u v ∧
      (∀ a : Word, (a.toNat < 0x4800 ∨ 0x4900 ≤ a.toNat) → v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hl1, _, hr1, hm1⟩ := mulAddLimbs_spec codeAt_mulAddLimbs_sign v0 hpc0 D c hD hc ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hl i hi) (by rw [hr0 .x10 (by decide), ha0])
    (by rw [hr0 .x11 (by decide), ha1])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], hl1,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  exact hfr0.step hsp (c := mulAddLimbsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
    have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega))

theorem ps_call_putbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : psLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcP idx + signExtend21 off = AutoLayout.SG_PC_put_bits) (hidx : idx < 150)
    (u : MachineState) (hpc : u.pc = pcP idx) (hfr : PsFrame s0 u) (pos n : Nat) (v : Word) (hpos : pos ≤ 23400)
    (hn1 : 1 ≤ n) (hn : n ≤ 64) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : u.getReg .x12 = v) :
    ∃ t, Steps signImage u 21 21 t ∧ t.pc = pcP (idx + 1) ∧
      (∀ b, b < 2 ^ 20 → WbufBit t b =
        (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && v.getLsbD (b - pos)))) ∧
      RegsPreserved (.x1 :: putBitsClob) u t ∧ PsFrame s0 t := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨t, hs1, hpc1, hbits, hm1, hr1⟩ := putBits_spec codeAt_putBits_sign v0 hpc0 pos n v (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1]) (by rw [hr0 .x12 (by decide), ha2])
  refine ⟨t, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcP_even (by omega)], ?_,
    RegsPreserved.sigCat hr0 hr1, ?_⟩
  · intro b hb; rw [hbits b hb]; unfold WbufBit; rw [hm0]
  · exact hfr0.step hsp (c := putBitsClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; omega))

theorem psBlk2 (u : MachineState) (hpc : u.pc = pcP 2) :
    ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP 3 ∧ v.getReg .x10 = BitVec.ofNat 64 144 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS2 psI2 (CodeAt.sub codeAt_ps 2 1 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP2 u _, SymState.memEq_of_nil psM2 u _⟩
  · simp only [SymState.toState_pc, psS2.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS2.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk4 (u : MachineState) (hpc : u.pc = pcP 4) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = pcP 6 ∧ v.getReg .x10 = BitVec.ofNat 64 53614 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS4 psI4 (CodeAt.sub codeAt_ps 4 2 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP4 u _, SymState.memEq_of_nil psM4 u _⟩
  · simp only [SymState.toState_pc, psS4.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS4.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk7 (u : MachineState) (hpc : u.pc = pcP 7) :
    ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP 8 ∧ v.getReg .x10 = BitVec.ofNat 64 144 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS7 psI7 (CodeAt.sub codeAt_ps 7 1 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP7 u _, SymState.memEq_of_nil psM7 u _⟩
  · simp only [SymState.toState_pc, psS7.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS7.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk9 (u : MachineState) (hpc : u.pc = pcP 9) :
    ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP 10 ∧ v.getReg .x10 = BitVec.ofNat 64 153 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS9 psI9 (CodeAt.sub codeAt_ps 9 1 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP9 u _, SymState.memEq_of_nil psM9 u _⟩
  · simp only [SymState.toState_pc, psS9.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS9.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk11 (u : MachineState) (hpc : u.pc = pcP 11) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = pcP 13 ∧ v.getReg .x10 = BitVec.ofNat 64 53614 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS11 psI11 (CodeAt.sub codeAt_ps 11 2 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP11 u _, SymState.memEq_of_nil psM11 u _⟩
  · simp only [SymState.toState_pc, psS11.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS11.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk14 (u : MachineState) (hpc : u.pc = pcP 14) :
    ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP 15 ∧ v.getReg .x10 = BitVec.ofNat 64 153 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS14 psI14 (CodeAt.sub codeAt_ps 14 1 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP14 u _, SymState.memEq_of_nil psM14 u _⟩
  · simp only [SymState.toState_pc, psS14.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS14.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk16 (u : MachineState) (hpc : u.pc = pcP 16) :
    ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP 17 ∧ v.getReg .x10 = BitVec.ofNat 64 162 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS16 psI16 (CodeAt.sub codeAt_ps 16 1 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP16 u _, SymState.memEq_of_nil psM16 u _⟩
  · simp only [SymState.toState_pc, psS16.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS16.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk18 (u : MachineState) (hpc : u.pc = pcP 18) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = pcP 20 ∧ v.getReg .x10 = BitVec.ofNat 64 52989 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS18 psI18 (CodeAt.sub codeAt_ps 18 2 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP18 u _, SymState.memEq_of_nil psM18 u _⟩
  · simp only [SymState.toState_pc, psS18.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS18.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk21 (u : MachineState) (hpc : u.pc = pcP 21) :
    ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP 22 ∧ v.getReg .x10 = BitVec.ofNat 64 162 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS21 psI21 (CodeAt.sub codeAt_ps 21 1 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP21 u _, SymState.memEq_of_nil psM21 u _⟩
  · simp only [SymState.toState_pc, psS21.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS21.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk23 (u : MachineState) (hpc : u.pc = pcP 23) :
    ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP 24 ∧ v.getReg .x10 = BitVec.ofNat 64 172 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS23 psI23 (CodeAt.sub codeAt_ps 23 1 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP23 u _, SymState.memEq_of_nil psM23 u _⟩
  · simp only [SymState.toState_pc, psS23.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS23.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk25 (u : MachineState) (hpc : u.pc = pcP 25) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = pcP 27 ∧ v.getReg .x10 = BitVec.ofNat 64 52989 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS25 psI25 (CodeAt.sub codeAt_ps 25 2 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP25 u _, SymState.memEq_of_nil psM25 u _⟩
  · simp only [SymState.toState_pc, psS25.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS25.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk28 (u : MachineState) (hpc : u.pc = pcP 28) :
    ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP 29 ∧ v.getReg .x10 = BitVec.ofNat 64 172 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS28 psI28 (CodeAt.sub codeAt_ps 28 1 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP28 u _, SymState.memEq_of_nil psM28 u _⟩
  · simp only [SymState.toState_pc, psS28.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS28.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk30 (u : MachineState) (hpc : u.pc = pcP 30) :
    ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP 31 ∧ v.getReg .x10 = BitVec.ofNat 64 173 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS30 psI30 (CodeAt.sub codeAt_ps 30 1 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP30 u _, SymState.memEq_of_nil psM30 u _⟩
  · simp only [SymState.toState_pc, psS30.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS30.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk32 (u : MachineState) (hpc : u.pc = pcP 32) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = pcP 34 ∧ v.getReg .x10 = BitVec.ofNat 64 71203 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS32 psI32 (CodeAt.sub codeAt_ps 32 2 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP32 u _, SymState.memEq_of_nil psM32 u _⟩
  · simp only [SymState.toState_pc, psS32.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS32.res, RegFile.get, E.eval] <;> try rfl

theorem psBlk35 (u : MachineState) (hpc : u.pc = pcP 35) :
    ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP 36 ∧ v.getReg .x10 = BitVec.ofNat 64 173 ∧
      RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a := by
  have hst := symRun_reloc psS35 psI35 (CodeAt.sub codeAt_ps 35 1 (by decide)) u hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved psP35 u _, SymState.memEq_of_nil psM35 u _⟩
  · simp only [SymState.toState_pc, psS35.res, E.eval]; decide
  · simp only [SymState.toState_getReg, psS35.res, RegFile.get, E.eval] <;> try rfl

/-! ### Prologue: carried-node division and `swap_carried_narr` (words `0..37`) -/

/-- `pack_sig`'s carried quotient (`divmod_128_by_u32` reads only the low `128` bits of the node). -/
def ccNode (j : Nat) (x : Node) : Node := BitVec.ofNat 129 ((x.toNat % 2 ^ 128) / carryP j)

/-- The view `pack_sig` encodes: the five carried Merkle slots replaced by `ccNode`. -/
def packView (p : ParsedSig) : ParsedSig :=
  { p with merkle := fun k =>
      if carrySwapIdx k.val < N_WIRE_MERKLE_PLAIN then p.merkle k
      else ccNode (carrySwapIdx k.val - N_WIRE_MERKLE_PLAIN) (p.merkle k) }

theorem packView_eq {p : ParsedSig} (h : ∀ k, (p.merkle k).toNat < 2 ^ 128) : packView p = carryCompress p := by
  refine ParsedSig.ext' rfl rfl rfl rfl ?_
  funext k
  simp only [packView, carryCompress, ccNode]
  split_ifs
  · rfl
  · rw [Nat.mod_eq_of_lt (h k)]

theorem merkle_lt_of_full {p : ParsedSig} (hp : EncodableFull p) (k : Fin MERKLE_SLOTS) :
    (p.merkle k).toNat < 2 ^ 128 := by
  have h := hp.2.2.2 k
  unfold InMerkle MERKLE_RADIX at h
  exact lt_of_lt_of_le h (by norm_num)

theorem packView_full {p : ParsedSig} (hp : EncodableFull p) : packView p = carryCompress p :=
  packView_eq (merkle_lt_of_full hp)

/-- `NARR` holds the wire view of `p` (Merkle slots in `carrySwapIdx` order). -/
def NarrWireAt (s : MachineState) (p : ParsedSig) : Prop := ∀ i < N_NARR, NarrAt s i (wireNodeOf p i)

theorem narrNodeOf_packView (p : ParsedSig) {i : Nat} (hi : i < 181) :
    narrNodeOf (packView p) i =
      if i = 144 then ccNode 0 (narrNodeOf p i) else if i = 153 then ccNode 1 (narrNodeOf p i)
      else if i = 162 then ccNode 2 (narrNodeOf p i) else if i = 172 then ccNode 3 (narrNodeOf p i)
      else if i = 173 then ccNode 4 (narrNodeOf p i) else narrNodeOf p i := by
  by_cases h141 : i < 141
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    unfold narrNodeOf
    split_ifs <;> first | rfl | omega
  · rw [narrNodeOf_merkle (packView p) (by omega) hi, narrNodeOf_merkle p (by omega) hi]
    simp only [packView]
    interval_cases i <;> simp [carrySwapIdx, N_WIRE_MERKLE_PLAIN]

theorem mod128_lt (x : Node) : x.toNat % 2 ^ 128 < 2 ^ 129 :=
  lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)

theorem nodeLo0_mod128 (x : Node) : nodeLo0 (BitVec.ofNat 129 (x.toNat % 2 ^ 128)) = nodeLo0 x := by
  apply BitVec.eq_of_toNat_eq
  rw [nodeLo0_toNat, nodeLo0_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mod128_lt x)]
  exact Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 64 ∣ 2 ^ 128)

theorem nodeLo1_mod128 (x : Node) : nodeLo1 (BitVec.ofNat 129 (x.toNat % 2 ^ 128)) = nodeLo1 x := by
  apply BitVec.eq_of_toNat_eq
  rw [nodeLo1_toNat, nodeLo1_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mod128_lt x),
    show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem psNarr_congr {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) {i : Nat} {nd : Node}
    (hn : NarrAt u i nd) : NarrAt v i nd :=
  ⟨by rw [h]; exact hn.1, by rw [h]; exact hn.2.1, by rw [h]; exact hn.2.2⟩

/-- Prologue frame relative to the entry state `s`: `sp = spP s` with `ra` saved there, only `psClob` registers,
    `NARR`, and the `32` bytes below the caller's `sp` change. -/
structure PreFrame (s u : MachineState) : Prop where
  sp : u.getReg .x2 = spP s
  ra : u.getMem (spP s) = s.getReg .x1
  regs : RegsPreserved psClob s u
  mem : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x46a0 ≤ a.toNat) →
    (a.toNat < (s.getReg .x2).toNat - 32 ∨ (s.getReg .x2).toNat ≤ a.toNat) → u.getMem a = s.getMem a

theorem PreFrame.step {s u v : MachineState} (hsp : SpOK (s.getReg .x2)) (h : PreFrame s u) {c : List Reg}
    (hc : ∀ r ∈ c, r ∈ psClob) (hx2 : Reg.x2 ∉ c) (hr : RegsPreserved c u v)
    (hm : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x46a0 ≤ a.toNat) → v.getMem a = u.getMem a) : PreFrame s v where
  sp := (hr .x2 hx2).trans h.sp
  ra := by
    have h16 := spP_toNat hsp
    have := hsp.2.1
    rw [hm _ (Or.inr (by rw [h16]; omega)), h.ra]
  regs := h.regs.trans hr (fun _ h => h) hc
  mem := fun a h1 h2 => (hm a h1).trans (h.mem a h1 h2)

theorem ps_pre0 (s : MachineState) (hpc : s.pc = pcP 0) (hsp : SpOK (s.getReg .x2)) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = pcP 2 ∧ PreFrame s u ∧
      ∀ a : Word, a.toNat < 0x46a0 → u.getMem a = s.getMem a := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hsph := hsp.2.2
  have hspa := hsp.1
  have hobl : psS0.res.obligs s := by
    simp only [Result.obligs, psS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    unfold spP at h16
    exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc psS0 psI0 (CodeAt.sub codeAt_ps 0 2 (by decide)) s hpc hobl
  set u0 := psS0.res.st.toState s (psS0.res.pc.eval s + (pcP 0 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcP 2 := by simp only [hu0, SymState.toState_pc, psS0.res, E.eval]; decide
  have hu0r : RegsPreserved [.x2] s u0 := SymState.regsPreserved psP0 s _
  have hu0m : ∀ a, u0.getMem a = if a = spP s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, psS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  refine ⟨u0, hst0, hu0pc, ⟨by simp only [hu0, SymState.toState_getReg, psS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl,
    by rw [hu0m, if_pos rfl], hu0r.mono (by decide), fun a _ h2 => ?_⟩, fun a ha => ?_⟩
  · rw [hu0m, if_neg]; intro he; rw [he, h16] at h2; omega
  · rw [hu0m, if_neg]; intro he; rw [he, h16] at ha; omega

theorem codeAt_div_sign : CodeAt signImage AutoLayout.SG_PC_divmod_128_by_u32 Divmod128.divmod128Code :=
  codeAt_divmod128ByU32_sign

/-- One carried division (`li a0, N; call read_sig_node; li a0, d; call divmod_128_by_u32; li a0, N;
    call write_sig_node`, words `b..b+6`). -/
theorem ps_div_node (s : MachineState) (hsp : SpOK (s.getReg .x2)) (b N d : Nat) (hb : b + 7 ≤ 37)
    (hN : N < N_NARR) (hd0 : 0 < d) (hd : d < 2 ^ 32)
    (hB1 : ∀ u : MachineState, u.pc = pcP b → ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP (b + 1) ∧
      v.getReg .x10 = BitVec.ofNat 64 N ∧ RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a)
    (hB2 : ∀ u : MachineState, u.pc = pcP (b + 2) → ∃ v, Steps signImage u 2 2 v ∧ v.pc = pcP (b + 4) ∧
      v.getReg .x10 = BitVec.ofNat 64 d ∧ RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a)
    (hB3 : ∀ u : MachineState, u.pc = pcP (b + 5) → ∃ v, Steps signImage u 1 1 v ∧ v.pc = pcP (b + 6) ∧
      v.getReg .x10 = BitVec.ofNat 64 N ∧ RegsPreserved [.x10] u v ∧ ∀ a, v.getMem a = u.getMem a)
    (w1 w2 w3 : BitVec 32) (o1 o2 o3 : BitVec 21)
    (hw1 : psLit[b + 1]? = some w1) (hd1 : decodeInstruction w1 = some (.base (.JAL .x1 o1)))
    (ht1 : pcP (b + 1) + signExtend21 o1 = AutoLayout.SG_PC_read_sig_node)
    (hw2 : psLit[b + 4]? = some w2) (hd2 : decodeInstruction w2 = some (.base (.JAL .x1 o2)))
    (ht2 : pcP (b + 4) + signExtend21 o2 = AutoLayout.SG_PC_divmod_128_by_u32)
    (hw3 : psLit[b + 6]? = some w3) (hd3 : decodeInstruction w3 = some (.base (.JAL .x1 o3)))
    (ht3 : pcP (b + 6) + signExtend21 o3 = AutoLayout.SG_PC_write_sig_node)
    (g g' : Nat → Node) (hg1 : ∀ i, i ≠ N → g' i = g i)
    (hg2 : g' N = BitVec.ofNat 129 (((g N).toNat % 2 ^ 128) / d))
    (u : MachineState) (hpc : u.pc = pcP b) (hfr : PreFrame s u)
    (hn : ∀ i < N_NARR, NarrAt u i (g i)) :
    ∃ v, Steps signImage u (21 + Divmod128.DIVMOD128_STEPS) (21 + Divmod128.DIVMOD128_CYCLES) v ∧
      v.pc = pcP (b + 7) ∧ (∀ i < N_NARR, NarrAt v i (g' i)) ∧ PreFrame s v := by
  have hN181 : N < 181 := hN
  obtain ⟨u1, hs1, hpc1, h10a, hr1, hm1⟩ := hB1 u hpc
  have hfr1 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_ps (b + 1) w1 o1 hw1 hd1 _ ht1 u1 hpc1
  have hfr0 := hfr1.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u2, hs2, hpc2, h14, h15, h16, hm2, hr2⟩ := readSigNode_narr codeAt_readSigNode_sign v0 hpc0 N hN
    (by rw [hr0 .x10 (by decide), h10a]) (g N) (psNarr_congr hm0 (psNarr_congr hm1 (hn N hN)))
  have hfr2 := hfr0.step hsp (c := readSigNodeClob) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  have hpc2' : u2.pc = pcP (b + 2) := by rw [hpc2, hra0, pcP_even (by omega)]
  obtain ⟨u3, hs3, hpc3, h10b, hr3, hm3⟩ := hB2 u2 hpc2'
  have hfr3 := hfr2.step hsp (c := [.x10]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  obtain ⟨v1, hs4, hpc4, hra1, hr4, hm4⟩ := jal_call codeAt_ps (b + 4) w2 o2 hw2 hd2 _ ht2 u3 hpc3
  have hfr4 := hfr3.step hsp (c := [.x1]) (by decide) (by decide) hr4 (fun a _ => hm4 a)
  set nd' : Node := BitVec.ofNat 129 ((g N).toNat % 2 ^ 128) with hnd'
  have hnd'lt : nd'.toNat < 2 ^ 128 := by
    rw [hnd', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mod128_lt _)]; exact Nat.mod_lt _ (by norm_num)
  have hnd'v : nd'.toNat = (g N).toNat % 2 ^ 128 := by
    rw [hnd', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mod128_lt _)]
  obtain ⟨u5, hs5, hpc5, _, h14', h15', h16', hr5, hm5⟩ := Divmod128.divmod128ByU32_node codeAt_div_sign nd' hnd'lt
    d hd0 hd v1 hpc4
    (by rw [hr4 .x14 (by decide), hr3 .x14 (by decide), h14, hnd', nodeLo0_mod128])
    (by rw [hr4 .x15 (by decide), hr3 .x15 (by decide), h15, hnd', nodeLo1_mod128])
    (by rw [hr4 .x10 (by decide), h10b])
  have hfr5 := hfr4.step hsp (c := Divmod128.divmod128Clob) (by decide) (by decide) hr5 (fun a _ => hm5 a)
  have hpc5' : u5.pc = pcP (b + 5) := by rw [hpc5, hra1, pcP_even (by omega)]
  obtain ⟨u6, hs6, hpc6, h10c, hr6, hm6⟩ := hB3 u5 hpc5'
  have hfr6 := hfr5.step hsp (c := [.x10]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  obtain ⟨v2, hs7, hpc7, hra2, hr7, hm7⟩ := jal_call codeAt_ps (b + 6) w3 o3 hw3 hd3 _ ht3 u6 hpc6
  have hfr7 := hfr6.step hsp (c := [.x1]) (by decide) (by decide) hr7 (fun a _ => hm7 a)
  set q : Node := BitVec.ofNat 129 (((g N).toNat % 2 ^ 128) / d) with hq
  have hqe : BitVec.ofNat 129 (nd'.toNat / d) = q := by rw [hnd'v]
  obtain ⟨v, hs8, hpc8, hnv, hoth, hfar, hr8⟩ := writeSigNode_narr codeAt_writeSigNode_sign v2 hpc7 N hN
    (by rw [hr7 .x10 (by decide), h10c]) q
    (by rw [hr7 .x14 (by decide), hr6 .x14 (by decide), h14', hqe])
    (by rw [hr7 .x15 (by decide), hr6 .x15 (by decide), h15', hqe])
    (by rw [hr7 .x16 (by decide), hr6 .x16 (by decide), h16', hqe])
  have hfr8 := hfr7.step hsp (c := writeSigNodeClob) (by decide) (by decide) hr8 (fun a ha => hfar a (by
    rcases ha with ha | ha
    · left; omega
    · right; omega))
  have hmid : ∀ a, v2.getMem a = u.getMem a := fun a => by
    rw [hm7, hm6, hm5, hm4, hm3, hm2, hm0, hm1]
  refine ⟨v, Steps.of_eq ((((((((hs1.trans hs0).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6).trans hs7).trans
    hs8) (by omega) (by omega), by rw [hpc8, hra2, pcP_even (by omega)], ?_, hfr8⟩
  intro i hi
  by_cases hiN : i = N
  · subst hiN; rw [hg2]; exact hnv
  · rw [hg1 i hiN]
    exact hoth i _ hi hiN (psNarr_congr hmid (hn i hi))

theorem ps_moved {i : Nat} (h : carryNarrSwap i ≠ i) : 144 ≤ i ∧ i ≤ 180 := by
  by_contra hc
  apply h
  simp [carryNarrSwap, swapPair, show i ≠ 144 by omega, show i ≠ 176 by omega, show i ≠ 153 by omega,
    show i ≠ 177 by omega, show i ≠ 162 by omega, show i ≠ 178 by omega, show i ≠ 172 by omega,
    show i ≠ 179 by omega, show i ≠ 173 by omega, show i ≠ 180 by omega]

theorem codeAt_swapNarrPair_after_sign :
    CodeAt signImage (AutoLayout.SG_PC_swap_carried_narr + 80#64) swapNarrPairCode := by
  have h : AutoLayout.SG_PC_swap_carried_narr + 80#64 = AutoLayout.SG_PC_swap_narr_pair := by decide
  rw [h]; exact codeAt_swapNarrPair_sign

def PRE_STEPS : Nat := 2 + 5 * (21 + Divmod128.DIVMOD128_STEPS) + 1 + 110
def PRE_CYCLES : Nat := 2 + 5 * (21 + Divmod128.DIVMOD128_CYCLES) + 1 + 110

/-- `NARR` index of carried node `k` (canonical order). -/
def carriedN : Nat → Nat
  | 0 => 144
  | 1 => 153
  | 2 => 162
  | 3 => 172
  | _ => 173

/-- `NARR` contents after the first `k` carried divisions. -/
def stageF (p : ParsedSig) (k i : Nat) : Node :=
  if i = 144 ∧ 0 < k then ccNode 0 (narrNodeOf p i)
  else if i = 153 ∧ 1 < k then ccNode 1 (narrNodeOf p i)
  else if i = 162 ∧ 2 < k then ccNode 2 (narrNodeOf p i)
  else if i = 172 ∧ 3 < k then ccNode 3 (narrNodeOf p i)
  else if i = 173 ∧ 4 < k then ccNode 4 (narrNodeOf p i)
  else narrNodeOf p i

theorem stageF_zero (p : ParsedSig) (i : Nat) : stageF p 0 i = narrNodeOf p i := by
  unfold stageF; split_ifs <;> first | rfl | omega

theorem stageF_succ_ne (p : ParsedSig) (k : Nat) (hk : k < 5) (i : Nat) (hi : i ≠ carriedN k) :
    stageF p (k + 1) i = stageF p k i := by
  interval_cases k <;> simp only [carriedN] at hi <;> unfold stageF <;> split_ifs <;> first | rfl | omega

theorem stageF_succ_eq (p : ParsedSig) (k : Nat) (hk : k < 5) :
    stageF p (k + 1) (carriedN k) =
      BitVec.ofNat 129 (((stageF p k (carriedN k)).toNat % 2 ^ 128) / carryP k) := by
  interval_cases k <;> simp [stageF, carriedN, ccNode, carryP]

theorem stageF_five (p : ParsedSig) {i : Nat} (hi : i < 181) : stageF p 5 i = narrNodeOf (packView p) i := by
  rw [narrNodeOf_packView p hi]; unfold stageF; split_ifs <;> first | rfl | omega

/-- **Prologue** (words `0..37`): on any `NARR` contents `NarrSigAt s p`, `pack_sig` reaches word `38` with the wire
    view of `packView p` in `NARR`. -/
theorem ps_pre (s : MachineState) (hpc : s.pc = pcP 0) (hsp : SpOK (s.getReg .x2)) (p : ParsedSig)
    (hnarr : NarrSigAt s p) :
    ∃ u, Steps signImage s PRE_STEPS PRE_CYCLES u ∧ u.pc = pcP 38 ∧ NarrWireAt u (packView p) ∧ PreFrame s u := by
  obtain ⟨u0, hs0, hpc0, hfr0, hm0⟩ := ps_pre0 s hpc hsp
  have hn0 : ∀ i < N_NARR, NarrAt u0 i (stageF p 0 i) := by
    intro i hi
    rw [stageF_zero]
    obtain ⟨e0, e8, e16⟩ := hnarr i hi
    have hlt : ∀ k, k < 32 → (narrW i k).toNat < 0x46a0 := fun k hk => by
      rw [narrW_toNat hi hk]; unfold N_NARR at hi; omega
    exact ⟨by rw [hm0 _ (hlt 0 (by norm_num)), e0], by rw [hm0 _ (hlt 8 (by norm_num)), e8],
      by rw [hm0 _ (hlt 16 (by norm_num)), e16]⟩
  obtain ⟨u1, hs1, hpc1, hn1, hfr1⟩ := ps_div_node s hsp 2 144 53614 (by norm_num) (by unfold N_NARR; norm_num)
    (by norm_num) (by norm_num) psBlk2 psBlk4 psBlk7 0xf5cff0ef#32 0x440000ef#32 0xf2cff0ef#32 0x1ff75c#21 0x440#21 0x1ff72c#21 rfl rfl (by decide)
    rfl rfl (by decide) rfl rfl (by decide) _ _ (stageF_succ_ne p 0 (by norm_num)) (stageF_succ_eq p 0 (by norm_num))
    u0 hpc0 hfr0 hn0
  obtain ⟨u2, hs2, hpc2, hn2, hfr2⟩ := ps_div_node s hsp 9 153 53614 (by norm_num) (by unfold N_NARR; norm_num)
    (by norm_num) (by norm_num) psBlk9 psBlk11 psBlk14 0xf40ff0ef#32 0x424000ef#32 0xf10ff0ef#32 0x1ff740#21 0x424#21 0x1ff710#21 rfl rfl (by decide)
    rfl rfl (by decide) rfl rfl (by decide) _ _ (stageF_succ_ne p 1 (by norm_num)) (stageF_succ_eq p 1 (by norm_num))
    u1 hpc1 hfr1 hn1
  obtain ⟨u3, hs3, hpc3, hn3, hfr3⟩ := ps_div_node s hsp 16 162 52989 (by norm_num) (by unfold N_NARR; norm_num)
    (by norm_num) (by norm_num) psBlk16 psBlk18 psBlk21 0xf24ff0ef#32 0x408000ef#32 0xef4ff0ef#32 0x1ff724#21 0x408#21 0x1ff6f4#21 rfl rfl (by decide)
    rfl rfl (by decide) rfl rfl (by decide) _ _ (stageF_succ_ne p 2 (by norm_num)) (stageF_succ_eq p 2 (by norm_num))
    u2 hpc2 hfr2 hn2
  obtain ⟨u4, hs4, hpc4, hn4, hfr4⟩ := ps_div_node s hsp 23 172 52989 (by norm_num) (by unfold N_NARR; norm_num)
    (by norm_num) (by norm_num) psBlk23 psBlk25 psBlk28 0xf08ff0ef#32 0x3ec000ef#32 0xed8ff0ef#32 0x1ff708#21 0x3ec#21 0x1ff6d8#21 rfl rfl (by decide)
    rfl rfl (by decide) rfl rfl (by decide) _ _ (stageF_succ_ne p 3 (by norm_num)) (stageF_succ_eq p 3 (by norm_num))
    u3 hpc3 hfr3 hn3
  obtain ⟨u5, hs5, hpc5, hn5, hfr5⟩ := ps_div_node s hsp 30 173 71203 (by norm_num) (by unfold N_NARR; norm_num)
    (by norm_num) (by norm_num) psBlk30 psBlk32 psBlk35 0xeecff0ef#32 0x3d0000ef#32 0xebcff0ef#32 0x1ff6ec#21 0x3d0#21 0x1ff6bc#21 rfl rfl (by decide)
    rfl rfl (by decide) rfl rfl (by decide) _ _ (stageF_succ_ne p 4 (by norm_num)) (stageF_succ_eq p 4 (by norm_num))
    u4 hpc4 hfr4 hn4
  have hn5' : ∀ i < N_NARR, NarrAt u5 i (narrNodeOf (packView p) i) := fun i hi => by
    rw [← stageF_five p (show i < 181 from hi)]; exact hn5 i hi
  -- `call swap_carried_narr`
  obtain ⟨v0, hs6, hpc6, hra6, hr6, hm6⟩ := jal_call codeAt_ps 37 0x32c000ef#32 0x32c#21 rfl rfl
    AutoLayout.SG_PC_swap_carried_narr (by decide) u5 hpc5
  have hfr6 := hfr5.step hsp (c := [.x1]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  have h16 := spP_toNat hsp
  have hsp0 : (v0.getReg .x2).toNat = (s.getReg .x2).toNat - 16 := by rw [hfr6.sp, h16]
  have hal := hsp.1
  have hlo := hsp.2.1
  have hhi := hsp.2.2
  obtain ⟨v, k, c, hs7, hk, hc, hpc7, hsw, hmem, hr7⟩ := swapCarriedNarr_spec codeAt_swapCarriedNarr_sign
    codeAt_swapNarrPair_after_sign (by decide) v0 hpc6 (by rw [hsp0]; omega) (by rw [hsp0]; omega)
    (by rw [hsp0]; omega)
  have hnotnarr : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x46a0 ≤ a.toNat) →
      ∀ i k, (k = 0 ∨ k = 8 ∨ k = 16) → carryNarrSwap i ≠ i → a ≠ narrW i k := by
    intro a ha i k hk hi he
    obtain ⟨h1, h2⟩ := ps_moved hi
    have := congrArg BitVec.toNat he
    rw [narrW_toNat (by unfold N_NARR; omega) (by omega)] at this; omega
  refine ⟨v, Steps.of_eq ((((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans (hs6.trans hs7))
    (by unfold PRE_STEPS; omega) (by unfold PRE_CYCLES; omega), by rw [hpc7, hra6, pcP_even (by omega)], ?_, ?_⟩
  · intro i hi
    have hci := carryNarrSwap_lt (show i < 181 from hi)
    obtain ⟨e0, e8, e16⟩ := hn5' (carryNarrSwap i) hci
    exact ⟨by rw [hsw i 0 hi (by norm_num), hm6]; exact e0, by rw [hsw i 8 hi (by norm_num), hm6]; exact e8,
      by rw [hsw i 16 hi (by norm_num), hm6]; exact e16⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr7 .x2 (by decide)]; exact hfr6.sp
    · rw [hmem _ (Or.inr (le_of_eq (by rw [hfr6.sp]))) (hnotnarr _ (Or.inr (by rw [h16]; omega))), hfr6.ra]
    · exact hfr6.regs.trans hr7 (fun _ h => h) (by decide)
    · intro a h1 h2
      rw [hmem a (by rw [hsp0]; omega) (hnotnarr a h1), hfr6.mem a h1 h2]

/-- The virtual entry state for the body: the caller's `ra`/`sp`, the memory and other registers of `u`. -/
def virt (s u : MachineState) : MachineState := (u.setReg .x2 (s.getReg .x2)).setReg .x1 (s.getReg .x1)

theorem virt_getMem (s u : MachineState) (a : Word) : (virt s u).getMem a = u.getMem a := by
  unfold virt; rw [MachineState.getMem_setReg, MachineState.getMem_setReg]

theorem virt_x1 (s u : MachineState) : (virt s u).getReg .x1 = s.getReg .x1 := by
  unfold virt; rw [MachineState.getReg_setReg_eq (by decide)]

theorem virt_x2 (s u : MachineState) : (virt s u).getReg .x2 = s.getReg .x2 := by
  unfold virt; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), MachineState.getReg_setReg_eq (by decide)]

theorem virt_reg (s u : MachineState) {r : Reg} (h1 : r ≠ .x1) (h2 : r ≠ .x2) : (virt s u).getReg r = u.getReg r := by
  unfold virt
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2)]

theorem spP_virt (s u : MachineState) : spP (virt s u) = spP s := by unfold spP; rw [virt_x2]

theorem PreFrame.virt {s u : MachineState} (h : PreFrame s u) : PsFrame (virt s u) u where
  sp := by rw [spP_virt]; exact h.sp
  ra := by rw [spP_virt, virt_x1]; exact h.ra
  regs := fun r hr => by
    have h1 : r ≠ .x1 := fun e => hr (by subst e; decide)
    have h2 : r ≠ .x2 := fun e => hr (by subst e; decide)
    rw [virt_reg s u h1 h2]
  mem := fun a _ => (virt_getMem s u a).symm

/-! ### Phase 0: zeroing `[LIMBS, WBUF_END)` (`2,499` steps) -/

def ZeroInv (s0 : MachineState) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 8 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (624 - k) ∧
  (∀ j < k, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) ∧ PsFrame s0 u

theorem ps_zero_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (k : Nat) (hk : k < 624) (u : MachineState)
    (hpc : u.pc = pcP 41) (hinv : ZeroInv s0 k u) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = (if k + 1 = 624 then pcP 45 else pcP 41) ∧ ZeroInv s0 (k + 1) v := by
  obtain ⟨h5, h6, hz, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (0x4800 + 8 * k)).toNat = 0x4800 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
  have hobl : psS41.res.obligs u := by
    simp only [Result.obligs, psS41.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
    exact accessValid_of_nat _ 8 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega)
  have hst := symRun_reloc psS41 psI41 (CodeAt.sub codeAt_ps 41 4 (by decide)) u hpc hobl
  set v := psS41.res.st.toState u (psS41.res.pc.eval u + (pcP 41 - 0x1000#64)) with hv
  have hr : RegsPreserved [.x5, .x6] u v := SymState.regsPreserved psP41 u _
  have hm : ∀ a, v.getMem a = if a = BitVec.ofNat 64 (0x4800 + 8 * k) then 0#64 else u.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, psS41.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero]
  have hk1bv : BitVec.ofNat 64 (624 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (624 - (k + 1)) := by
    rw [show 624 - k = (624 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS41.res, E.eval, CmpOp.eval, BinOp.eval, h6, hk1bv]
    by_cases h0 : k + 1 = 624
    · rw [if_pos h0, show 624 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (624 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS41.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 0x4800 + 8 * k + 8 = 0x4800 + 8 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS41.res, RegFile.get, E.eval, BinOp.eval, h6, hk1bv]
  · intro j hj
    rw [hm]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl]
    · rw [if_neg (fun h => hjk (by have := congrArg BitVec.toNat h; rw [hA, bv_ofNat_toNat_of_lt (by omega)] at this; omega))]
      exact hz j (by omega)
  · exact hfr.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr (fun a ha => by
      rw [hm, if_neg]; intro he; rw [he] at ha
      have := ha (0x4800, 0x5b80) (by simp [psRegions]); dsimp only at this; rw [hA] at this; omega)

theorem ps_zero_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) :
    ∀ m k, k + m = 624 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 41 → ZeroInv s0 k u →
      ∃ v, Steps signImage u (4 * m) (4 * m) v ∧ v.pc = pcP 45 ∧ ZeroInv s0 624 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_zero_iter s0 hsp k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 624 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem ps_q0 (s0 u : MachineState) (hpc : u.pc = pcP 38) (hsp : SpOK (s0.getReg .x2)) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 2499 2499 t ∧ t.pc = pcP 45 ∧
      (∀ j < 624, t.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) ∧ PsFrame s0 t := by
  have hst0 := symRun_reloc psS38 psI38 (CodeAt.sub codeAt_ps 38 3 (by decide)) u hpc trivial
  set u0 := psS38.res.st.toState u (psS38.res.pc.eval u + (pcP 38 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcP 41 := by simp only [hu0, SymState.toState_pc, psS38.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x6] u u0 := SymState.regsPreserved psP38 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM38 u _
  have hinv0 : ZeroInv s0 0 u0 := by
    refine ⟨?_, ?_, fun j hj => by omega, hfr.step hsp (c := [.x5, .x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS38.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS38.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, ⟨_, _, hz, hfr1⟩⟩ := ps_zero_loop s0 hsp 624 0 rfl (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hz, hfr1⟩

/-! ### Phase 1: Horner over the `180` hi digits (`1 + 180 × 335 + 4` steps) -/

/-- `WBUF` dwords `0..367` are zero. -/
def WbufZero (u : MachineState) : Prop := ∀ k < 368, u.getMem (wbufW k) = 0#64

theorem hcount_lt {i : Nat} (hi : i < 181) (hR : i ≠ 12) : hcount i < 180 := by
  unfold hcount; split_ifs <;> omega

/-- The hi digit `pack_sig` computes for node `i ≠ 12` from `nd`: `nd / 2^(64 + nb)` (`i < 176`), else
    `lo1 / 2^41` (carried). -/
def hdigit (i : Nat) (nd : Node) : Nat :=
  if i < 176 then nd.toNat / 2 ^ (64 + wireNb0 i) else (nodeLo1 nd).toNat / 2 ^ 41

/-- The radix `pack_sig` loads for node `i ≠ 12`. -/
def hdrRad (i : Nat) : Nat := if i < 13 then 141 else if i < 176 then 67 else carryRHi (i - 176)

/-- Steps / cycles from `pcP 50` to `pcP 76`. -/
def hdrK (i : Nat) : Nat := if i < 176 then 16 else if i = 180 then 6 else 9
def hdrC (i : Nat) : Nat := if i < 176 then 19 else if i = 180 then 6 else 9

theorem lo1_div41 (x : Node) (hx : x.toNat < 2 ^ 128) : (nodeLo1 x).toNat / 2 ^ 41 = x.toNat / 2 ^ 105 := by
  rw [nodeLo1_toNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hx)), Nat.div_div_eq_div_mul,
    ← pow_add]

/-- The `SMALL` hi digit of wire node `i ≠ 12` (`SMALL` digit `4 + hcount i`) is `hdigit i (wireNodeOf p i)`. -/
theorem smallDigit_wire (p : ParsedSig) (hp : Encodable p) {i : Nat} (hi : i < 181) (hR : i ≠ 12) :
    (smallDigits p).getD (4 + hcount i) 0 = hdigit i (wireNodeOf p i) := by
  have hhc := hcount_lt hi hR
  rw [smallDigits_getD p (by omega)]
  unfold smallDigitAt hdigit
  rw [dif_neg (show ¬ (4 + hcount i < D_LAYERS) by unfold D_LAYERS; omega)]
  by_cases h12 : i < 12
  · have hc : hcount i = i := by unfold hcount; rw [if_pos (by omega)]
    rw [dif_pos (show 4 + hcount i < 16 by omega), if_pos (show i < 176 by omega)]
    have e : wireNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by
      rw [wireNodeOf_lo p (by omega)]; unfold narrNodeOf; rw [dif_pos h12]
    have hk : 4 + hcount i - 4 = i := by omega
    simp only [hk]
    rw [e, show 64 + wireNb0 i = 121 by unfold wireNb0; split_ifs <;> omega]
  · have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
    rw [dif_neg (show ¬ (4 + hcount i < 16) by omega)]
    by_cases h141 : i < 141
    · rw [dif_pos (show 4 + hcount i < 144 by omega), if_pos (show i < 176 by omega)]
      have e : wireNodeOf p i = p.chains ⟨i - 13, by unfold CHAIN_SLOTS; omega⟩ := by
        rw [wireNodeOf_lo p h141]; unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_pos h141]
      have hk : 4 + hcount i - 16 = i - 13 := by omega
      simp only [hk]
      rw [e, show 64 + wireNb0 i = 122 by unfold wireNb0; split_ifs <;> omega]
    · rw [dif_neg (show ¬ (4 + hcount i < 144) by omega), wireNodeOf_merkle p (by omega) hi]
      have hk : 4 + hcount i - 144 = i - 141 := by omega
      by_cases h176 : i < 176
      · rw [dif_pos (show 4 + hcount i < 179 by omega), if_pos h176]
        simp only [hk]
        rw [show 64 + wireNb0 i = 121 by unfold wireNb0; split_ifs <;> omega]
      · rw [dif_neg (show ¬ (4 + hcount i < 179) by omega), dif_pos (show 4 + hcount i < 184 by omega),
          if_neg h176]
        simp only [hk]
        have hx : (p.merkle (carrySwapFin ⟨i - 141, by unfold MERKLE_SLOTS; omega⟩)).toNat < 2 ^ 128 := by
          have h := hp.2.2.2 (carrySwapFin ⟨i - 141, by unfold MERKLE_SLOTS; omega⟩)
          unfold InMerkleWire at h
          simp only [carrySwapFin, carrySwapIdx_invol] at h
          rw [if_neg (by unfold N_WIRE_MERKLE_PLAIN; omega)] at h
          unfold InCarryRem CARRY_WIRE_LO at h
          have h83 := carryRHi_le (i - 141 - N_WIRE_MERKLE_PLAIN)
          calc _ < _ := h
            _ ≤ 83 * 2 ^ 105 := Nat.mul_le_mul_right _ h83
            _ < 2 ^ 128 := by norm_num
        rw [lo1_div41 _ hx]

theorem hdrRad_eq {i : Nat} (hi : i < 181) (hR : i ≠ 12) : hdrRad i = smallRadices.getD (4 + hcount i) 0 := by
  rw [smallRadices_getD_hi (hcount_lt hi hR)]
  have hc : hcount i = if i < 12 then i else i - 1 := by unfold hcount; split_ifs <;> omega
  rw [hc]; unfold hiRad hdrRad
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem hbge_pc (i t : Nat) (hi : i < 2 ^ 63) (ht : t < 2 ^ 63) (a b : Word) :
    (if BitVec.slt (BitVec.ofNat 64 i) (BitVec.ofNat 64 t) then b else a) = (if t ≤ i then a else b) := by
  rw [bv_ofNat_slt hi ht]
  by_cases h : t ≤ i
  · simp [h, show ¬ i < t by omega]
  · simp [h, show i < t by omega]

/-- `pcP 50 → pcP 76`: the radix (`a0`) and hi digit (`a1`) of node `i ≠ 12` from its `lo1` / `hi` registers. -/
theorem ps_hor_dr (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (i : Nat) (hi : i < 181) (hR : i ≠ 12)
    (nd : Node) (u : MachineState) (hpc : u.pc = pcP 50) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h15 : u.getReg .x15 = nodeLo1 nd) (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u (hdrK i) (hdrC i) v ∧ v.pc = pcP 76 ∧
      v.getReg .x10 = BitVec.ofNat 64 (hdrRad i) ∧ v.getReg .x11 = BitVec.ofNat 64 (hdigit i nd) ∧
      v.getReg .x9 = BitVec.ofNat 64 i ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS50 psI50 (CodeAt.sub codeAt_ps 50 2 (by decide)) u hpc trivial
  set u0 := psS50.res.st.toState u (psS50.res.pc.eval u + (pcP 50 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP50 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM50 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  have hu0x15 : u0.getReg .x15 = nodeLo1 nd := by rw [hr0 .x15 (by decide), h15]
  have hu0x16 : u0.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) := by rw [hr0 .x16 (by decide), h16]
  have hu0pc : u0.pc = (if 176 ≤ i then pcP 66 else pcP 52) := by
    simp only [hu0, SymState.toState_pc, psS50.res, E.eval, CmpOp.eval, BinOp.eval, h9]
    rw [show (176#64 : Word) = BitVec.ofNat 64 176 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : 176 ≤ i
    · simp only [if_pos h, show ¬ (i < 176) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · simp only [if_neg h, show i < 176 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
  by_cases h176 : i < 176
  · rw [if_neg (by omega)] at hu0pc
    have hst1 := symRun_reloc psS52 psI52 (CodeAt.sub codeAt_ps 52 14 (by decide)) u0 hu0pc trivial
    set u1 := psS52.res.st.toState u0 (psS52.res.pc.eval u0 + (pcP 52 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] u0 u1 := SymState.regsPreserved psP52 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM52 u0 _
    have hnb : wireNb0 i = 57 ∨ wireNb0 i = 58 ∨ wireNb0 i = 41 := by unfold wireNb0; split_ifs <;> simp
    have hsh1 : (BitVec.ofNat 64 (wireNb0 i)).toNat % 64 = wireNb0 i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : (64#64 : Word) - BitVec.ofNat 64 (wireNb0 i) = BitVec.ofNat 64 (64 - wireNb0 i) := by
      rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl]; exact bv_ofNat_sub (by omega) (by norm_num)
    have hsh2 : (BitVec.ofNat 64 (64 - wireNb0 i)).toNat % 64 = 64 - wireNb0 i := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    refine ⟨u1, Steps.of_eq (hst0.trans hst1) (by unfold hdrK; rw [if_pos h176]; try rfl)
      (by unfold hdrC; rw [if_pos h176]; try rfl), ?_, ?_, ?_, ?_, fun a => by rw [hm1, hm0], ?_⟩
    · simp only [hu1, SymState.toState_pc, psS52.res, E.eval]; decide
    · simp only [hu1, SymState.toState_getReg, psS52.res, RegFile.get, E.eval, hu0x9]
      rw [sltu13_eval i (by omega)]
      unfold hdrRad
      by_cases h13 : i < 13
      · simp only [h13, ↓reduceIte]; decide
      · simp only [h13, h176, ↓reduceIte]; decide
    · simp only [hu1, SymState.toState_getReg, psS52.res, RegFile.get, E.eval, hu0x9]
      rw [kindNb_eval i (by omega), hu0x15, hu0x16]
      simp only [BinOp.eval, hsh1, hsub, hsh2]
      rw [hiDigit_regs _ _ hnb]
      unfold hdigit; rw [if_pos h176]
    · rw [hr1 .x9 (by decide), hu0x9]
    · exact hfr0.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  · rw [if_pos (by omega)] at hu0pc
    have hst1 := symRun_reloc psS66 psI66 (CodeAt.sub codeAt_ps 66 3 (by decide)) u0 hu0pc trivial
    set u1 := psS66.res.st.toState u0 (psS66.res.pc.eval u0 + (pcP 66 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x5, .x11] u0 u1 := SymState.regsPreserved psP66 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM66 u0 _
    have hfr1 := hfr0.step hsp (c := [.x5, .x11]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hu0x9]
    have hu1x11 : u1.getReg .x11 = BitVec.ofNat 64 (hdigit i nd) := by
      unfold hdigit; rw [if_neg h176]
      simp only [hu1, SymState.toState_getReg, psS66.res, RegFile.get, E.eval, BinOp.eval, hu0x15]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (nodeLo1 nd).isLt)]
      rfl
    have hu1pc : u1.pc = (if i = 180 then pcP 75 else pcP 69) := by
      simp only [hu1, SymState.toState_pc, psS66.res, E.eval, CmpOp.eval, hu0x9]
      by_cases h : i = 180
      · subst h; decide
      · have hne : BitVec.ofNat 64 i ≠ 180#64 := by
          intro he; have := congrArg BitVec.toNat he
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
        simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
    -- the final radix load(s) (`a0` only) and `j ps_hor_mul`
    have hfin : ∀ (w : MachineState) (b k : Nat) (r : Nat), Steps signImage u1 k k w → w.pc = pcP 76 →
        psS50.res.steps + psS66.res.steps + k = hdrK i → psS50.res.cycles + psS66.res.cycles + k = hdrC i →
        w.getReg .x10 = BitVec.ofNat 64 r → r = hdrRad i →
        RegsPreserved [.x5, .x10] u1 w → (∀ a, w.getMem a = u1.getMem a) →
        ∃ v, Steps signImage u (hdrK i) (hdrC i) v ∧ v.pc = pcP 76 ∧
          v.getReg .x10 = BitVec.ofNat 64 (hdrRad i) ∧ v.getReg .x11 = BitVec.ofNat 64 (hdigit i nd) ∧
          v.getReg .x9 = BitVec.ofNat 64 i ∧ (∀ a, v.getMem a = u.getMem a) ∧ PsFrame s0 v := by
      intro w b k r hs hpcw hk hc h10 hr hrw hmw
      refine ⟨w, Steps.of_eq ((hst0.trans hst1).trans hs) hk hc, hpcw, by rw [h10, hr],
        by rw [hrw .x11 (by decide), hu1x11], by rw [hrw .x9 (by decide), hu1x9],
        fun a => by rw [hmw, hm1, hm0], hfr1.step hsp (c := [.x5, .x10]) (by decide) (by decide) hrw (fun a _ => hmw a)⟩
    by_cases h180 : i = 180
    · rw [if_pos h180] at hu1pc
      have hst2 := symRun_reloc psS75 psI75 (CodeAt.sub codeAt_ps 75 1 (by decide)) u1 hu1pc trivial
      set u2 := psS75.res.st.toState u1 (psS75.res.pc.eval u1 + (pcP 75 - 0x1000#64)) with hu2
      have hr2 : RegsPreserved [.x10] u1 u2 := SymState.regsPreserved psP75 u1 _
      have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM75 u1 _
      exact hfin u2 0 _ 62 hst2 (by simp only [hu2, SymState.toState_pc, psS75.res, E.eval]; decide)
        (by unfold hdrK; rw [if_neg h176, if_pos h180]; rfl) (by unfold hdrC; rw [if_neg h176, if_pos h180]; rfl)
        (by simp only [hu2, SymState.toState_getReg, psS75.res, RegFile.get, E.eval] <;> try rfl)
        (by unfold hdrRad; rw [if_neg (by omega), if_neg h176, h180]; rfl) (hr2.mono (by decide)) hm2
    · rw [if_neg h180] at hu1pc
      have hst2 := symRun_reloc psS69 psI69 (CodeAt.sub codeAt_ps 69 2 (by decide)) u1 hu1pc trivial
      set u2 := psS69.res.st.toState u1 (psS69.res.pc.eval u1 + (pcP 69 - 0x1000#64)) with hu2
      have hr2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved psP69 u1 _
      have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM69 u1 _
      have hu2pc : u2.pc = (if 178 ≤ i then pcP 73 else pcP 71) := by
        simp only [hu2, SymState.toState_pc, psS69.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
        rw [show (178#64 : Word) = BitVec.ofNat 64 178 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
        by_cases h : 178 ≤ i
        · simp only [if_pos h, show ¬ (i < 178) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
        · simp only [if_neg h, show i < 178 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          decide
      have hK : hdrK i = 9 := by unfold hdrK; rw [if_neg h176, if_neg h180]
      have hC : hdrC i = 9 := by unfold hdrC; rw [if_neg h176, if_neg h180]
      by_cases h178 : 178 ≤ i
      · rw [if_pos h178] at hu2pc
        have hst3 := symRun_reloc psS73 psI73 (CodeAt.sub codeAt_ps 73 2 (by decide)) u2 hu2pc trivial
        set u3 := psS73.res.st.toState u2 (psS73.res.pc.eval u2 + (pcP 73 - 0x1000#64)) with hu3
        have hr3 : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved psP73 u2 _
        have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM73 u2 _
        exact hfin u3 0 _ 83 (hst2.trans hst3) (by simp only [hu3, SymState.toState_pc, psS73.res, E.eval]; decide)
          (by rw [hK]; rfl) (by rw [hC]; rfl)
          (by simp only [hu3, SymState.toState_getReg, psS73.res, RegFile.get, E.eval] <;> try rfl)
          (by unfold hdrRad; rw [if_neg (by omega), if_neg h176]
              rcases (show i - 176 = 2 ∨ i - 176 = 3 by omega) with h | h <;> rw [h] <;> rfl)
          ((hr2.sigCat hr3).mono (by decide)) (fun a => by rw [hm3, hm2])
      · rw [if_neg h178] at hu2pc
        have hst3 := symRun_reloc psS71 psI71 (CodeAt.sub codeAt_ps 71 2 (by decide)) u2 hu2pc trivial
        set u3 := psS71.res.st.toState u2 (psS71.res.pc.eval u2 + (pcP 71 - 0x1000#64)) with hu3
        have hr3 : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved psP71 u2 _
        have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psM71 u2 _
        exact hfin u3 0 _ 82 (hst2.trans hst3) (by simp only [hu3, SymState.toState_pc, psS71.res, E.eval]; decide)
          (by rw [hK]; rfl) (by rw [hC]; rfl)
          (by simp only [hu3, SymState.toState_getReg, psS71.res, RegFile.get, E.eval] <;> try rfl)
          (by unfold hdrRad; rw [if_neg (by omega), if_neg h176]
              rcases (show i - 176 = 0 ∨ i - 176 = 1 by omega) with h | h <;> rw [h] <;> rfl)
          ((hr2.sigCat hr3).mono (by decide)) (fun a => by rw [hm3, hm2])

theorem smallRadices_getD_le {d : Nat} (hd : d < 184) : smallRadices.getD d 0 ≤ 2 ^ 23 := by
  by_cases h4 : d < 4
  · rw [smallRadices_getD_lo h4]; exact htMaxCtr_le d
  · rw [show d = 4 + (d - 4) by omega, smallRadices_getD_hi (by omega)]
    unfold hiRad; split_ifs <;> first | exact le_trans (carryRHi_le _) (by norm_num) | norm_num

/-- One Horner step `acc ← acc · r_d + x_d` keeps the limb vector exact (no carry out). -/
theorem horner_step (p : ParsedSig) (hp : Encodable p) {d : Nat} (hd : d < 184) {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls)
    (hval : FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (d + 1)) ((smallDigits p).drop (d + 1))) :
    (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1.length = N_LIMBS ∧
    FracCodec.LimbsOK (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 ∧
    FracCodec.ofLimbs (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).1 =
      FracCodec.encode (smallRadices.drop d) ((smallDigits p).drop d) := by
  have hv := valid_smallDigits hp
  obtain ⟨_, hlt⟩ := (valid_iff_getD _ _).mp hv
  have hxr : (smallDigits p).getD d 0 < smallRadices.getD d 0 := hlt d (by rw [smallDigits_length]; omega)
  have hr := smallRadices_getD_le hd
  have hrD : smallRadices.getD d 0 ≤ 2 ^ 32 := le_trans hr (by norm_num)
  have hxc : (smallDigits p).getD d 0 < 2 ^ 32 := by omega
  obtain ⟨hok', _⟩ := FracCodec.mulAddLimbs32_ok hrD hok hxc
  have hspec := FracCodec.mulAddLimbs32_spec (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)
  have henc := encode_drop_succ (rs := smallRadices) (xs := smallDigits p) (i := d)
    (by rw [smallRadices_length]; omega) (by rw [smallDigits_length]; omega)
  have hbound := encode_drop_lt hv smallRadices_pos d
  have hP : smallRadices.prod < 2 ^ (32 * ls.length) := by
    rw [hlen]; unfold N_LIMBS
    exact lt_trans smallRadices_prod_lt (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hE : FracCodec.ofLimbs ls * smallRadices.getD d 0 + (smallDigits p).getD d 0 =
      FracCodec.encode (smallRadices.drop d) ((smallDigits p).drop d) := by rw [henc, hval]; ring
  rw [hE] at hspec
  have hc0 : (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).2 = 0 := by
    rcases Nat.eq_zero_or_pos (FracCodec.mulAddLimbs32 (smallRadices.getD d 0) ls ((smallDigits p).getD d 0)).2
      with h | h
    · exact h
    · exfalso
      have h1 := Nat.le_mul_of_pos_right (2 ^ (32 * ls.length)) h
      omega
  refine ⟨by rw [FracCodec.length_mulAddLimbs32, hlen], hok', ?_⟩
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hspec
  exact hspec

/-- Horner invariant at the loop head (`pcP 46`, `s1 = i`): the limbs hold the encoding of the digits after
    node `i`'s. -/
def HorInv (s0 : MachineState) (p : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (4 + hcount (i + 1)))
      ((smallDigits p).drop (4 + hcount (i + 1)))) ∧
  WbufZero u ∧ PsFrame s0 u

/-- Steps / cycles of Horner iteration `i` (`R` = node `12` only decrements). -/
def hcost (i : Nat) : Nat := if i = 12 then 4 else if i < 176 then 338 else if i = 180 then 328 else 331
def hcostc (i : Nat) : Nat := if i = 12 then 4 else if i < 176 then 455 else if i = 180 then 442 else 445

theorem ps_hor_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrWireAt s0 p) (i : Nat) (hi : i ≤ 180) (u : MachineState) (hpc : u.pc = pcP 46)
    (hinv : HorInv s0 p i u) :
    ∃ v, Steps signImage u (hcost i) (hcostc i) v ∧ v.pc = (if 1 ≤ i then pcP 46 else pcP 79) ∧
      v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (4 + hcount i)) ((smallDigits p).drop (4 + hcount i))) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have hst0 := symRun_reloc psS46 psI46 (CodeAt.sub codeAt_ps 46 2 (by decide)) u hpc trivial
  set u0 := psS46.res.st.toState u (psS46.res.pc.eval u + (pcP 46 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5] u u0 := SymState.regsPreserved psP46 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM46 u _
  have hfr0 := hfr.step hsp (c := [.x5]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hu0pc : u0.pc = (if i = 12 then pcP 77 else pcP 48) := by
    simp only [hu0, SymState.toState_pc, psS46.res, E.eval, CmpOp.eval, h9]
    by_cases h : i = 12
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 12#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  have hu0x9 : u0.getReg .x9 = BitVec.ofNat 64 i := by rw [hr0 .x9 (by decide), h9]
  -- the common tail `addi s1, s1, -1; bgez s1, ps_hor`
  have htail : ∀ w : MachineState, w.pc = pcP 77 → w.getReg .x9 = BitVec.ofNat 64 i → PsFrame s0 w →
      ∃ v, Steps signImage w 2 2 v ∧ v.pc = (if 1 ≤ i then pcP 46 else pcP 79) ∧
        v.getReg .x9 = BitVec.ofNat 64 i + 0xffffffffffffffff#64 ∧ (∀ a, v.getMem a = w.getMem a) ∧
        PsFrame s0 v := by
    intro w hwpc hw9 hwfr
    have hst := symRun_reloc psS77 psI77 (CodeAt.sub codeAt_ps 77 2 (by decide)) w hwpc trivial
    set v := psS77.res.st.toState w (psS77.res.pc.eval w + (pcP 77 - 0x1000#64)) with hv
    have hr : RegsPreserved [.x9] w v := SymState.regsPreserved psP77 w _
    have hm : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil psM77 w _
    refine ⟨v, hst, ?_, ?_, hm, hwfr.step hsp (c := [.x9]) (by decide) (by decide) hr (fun a _ => hm a)⟩
    · simp only [hv, SymState.toState_pc, psS77.res, E.eval, CmpOp.eval, BinOp.eval, hw9]
      by_cases h1 : 1 ≤ i
      · rw [if_pos h1, show i = (i - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
          show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
        simp only [show ¬ (i - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
      · rw [if_neg h1, show i = 0 by omega]; decide
    · simp only [hv, SymState.toState_getReg, psS77.res, RegFile.get, E.eval, BinOp.eval, hw9]
  by_cases hR : i = 12
  · rw [if_pos hR] at hu0pc
    obtain ⟨v, hs1, hpc1, hx9, hm1, hfr1⟩ := htail u0 hu0pc hu0x9 hfr0
    refine ⟨v, Steps.of_eq (hst0.trans hs1) (by rw [hR]; try rfl) (by rw [hR]; try rfl), hpc1, hx9,
      ⟨ls, hlen, hok, LimbsAt.of_getMem' (LimbsAt.of_getMem' hla hm0) hm1, ?_⟩,
      fun k hk => by rw [hm1, hm0]; exact hwz k hk, hfr1⟩
    rw [hval, hR]; try rfl
  · rw [if_neg hR] at hu0pc
    have hi' : i < 181 := by omega
    have hst1 := symRun_reloc psS48 psI48 (CodeAt.sub codeAt_ps 48 1 (by decide)) u0 hu0pc trivial
    set u1 := psS48.res.st.toState u0 (psS48.res.pc.eval u0 + (pcP 48 - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved psP48 u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil psM48 u0 _
    have hu1pc : u1.pc = pcP 49 := by simp only [hu1, SymState.toState_pc, psS48.res, E.eval]; decide
    have hfr1 := hfr0.step hsp (c := [.x10]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    obtain ⟨u2, hs2, hpc2, h14, h15, h16, hr2, hm2, hfr2⟩ := ps_call_rsn s0 hsp 49 0xea4ff0ef#32 0x1ff6a4#21 rfl rfl
      (by decide) (by norm_num) u1 hu1pc hfr1 i (by unfold N_NARR; omega)
      (by simp only [hu1, SymState.toState_getReg, psS48.res, RegFile.get, E.eval, hu0x9]) (wireNodeOf p i)
      (hfr1.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
    have hu2x9 : u2.getReg .x9 = BitVec.ofNat 64 i := by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hu0x9]
    obtain ⟨u3, hst3, hu3pc, hrad, hdig, hu3x9, hm3, hfr3⟩ :=
      ps_hor_dr s0 hsp i hi' hR (wireNodeOf p i) u2 hpc2 hu2x9 h15 h16 hfr2
    rw [hdrRad_eq hi' hR] at hrad
    rw [← smallDigit_wire p hp hi' hR] at hdig
    have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
    have hhc := hcount_lt hi' hR
    obtain ⟨u4, hs4, hpc4, hla4, hr4, hm4, hfr4⟩ := ps_call_muladd s0 hsp 76 0xe51ff0ef#32 0x1ffe50#21 rfl rfl
      (by decide) (by norm_num) u3 hu3pc hfr3 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
      (lt_of_lt_of_le (hsx.2 (4 + hcount i) (by rw [smallDigits_length]; omega))
        (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
      (fun j hj => by rw [getWord32_congr hm3, getWord32_congr hm2, getWord32_congr hm1, getWord32_congr hm0]
                      exact hla j hj) hrad hdig
    have hu4x9 : u4.getReg .x9 = BitVec.ofNat 64 i := by rw [hr4 .x9 (by decide), hu3x9]
    obtain ⟨v, hs5, hpc5, hx9, hm5, hfr5⟩ := htail u4 hpc4 hu4x9 hfr4
    obtain ⟨hlen', hok', hval'⟩ := horner_step p hp (d := 4 + hcount i) (by omega) hlen hok
      (by rw [hval, hcount_succ hR, Nat.add_assoc])
    refine ⟨v, Steps.of_eq ((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hs5))
      (by unfold hcost hdrK; rw [if_neg hR]; split_ifs <;> first | omega | rfl)
      (by unfold hcostc hdrC; rw [if_neg hR]; split_ifs <;> first | omega | rfl), hpc5, hx9,
      ⟨_, hlen', hok', LimbsAt.of_getMem' hla4 hm5, hval'⟩, ?_, hfr5⟩
    intro k hk
    rw [hm5, hm4 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm3, hm2, hm1, hm0]; exact hwz k hk

/-- Total steps / cycles of Horner iterations `i, i - 1, …, 0`. -/
def hsum : Nat → Nat
  | 0 => hcost 0
  | i + 1 => hcost (i + 1) + hsum i

def hsumc : Nat → Nat
  | 0 => hcostc 0
  | i + 1 => hcostc (i + 1) + hsumc i

theorem ps_hor_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrWireAt s0 p) :
    ∀ i, i ≤ 180 → ∀ u : MachineState, u.pc = pcP 46 → HorInv s0 p i u →
      ∃ v, Steps signImage u (hsum i) (hsumc i) v ∧ v.pc = pcP 79 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
          FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4)) ∧
        WbufZero v ∧ PsFrame s0 v := by
  intro i
  induction i with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, hls, hwz, hfr⟩ := ps_hor_iter s0 hsp p hp hnarr 0 (by norm_num) u hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, hs, hpc1, hls, hwz, hfr⟩
  | succ i ih =>
    intro hi u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_hor_iter s0 hsp p hp hnarr (i + 1) hi u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, hs.trans hs2, hpc2, hres⟩

set_option maxRecDepth 100000 in
theorem hsum_180 : hsum 180 = 60806 ∧ hsumc 180 = 81851 := by decide +kernel

theorem limbsAt_zero {u : MachineState} (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) :
    LimbsAt u (List.replicate 38 0) := by
  intro i hi
  unfold N_LIMBS at hi
  have hal : alignToDword (limbA i) = BitVec.ofNat 64 (0x4800 + 8 * (i / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, limbA_toNat (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hx : ∀ q, extractWord32 0#64 q = 0#32 := by
    intro q; apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [extractWord32_getLsbD]; simp
  have hg : (List.replicate 38 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  rw [hg]
  simp only [MachineState.getWord32, hal, hz (i / 2) (by omega), hx]
  rfl

theorem ps_q1 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrWireAt s0 p) (u : MachineState) (hpc : u.pc = pcP 45)
    (hz : ∀ j < 624, u.getMem (BitVec.ofNat 64 (0x4800 + 8 * j)) = 0#64) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 60807 81852 v ∧ v.pc = pcP 79 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS45 psI45 (CodeAt.sub codeAt_ps 45 1 (by decide)) u hpc trivial
  set u0 := psS45.res.st.toState u (psS45.res.pc.eval u + (pcP 45 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP45 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM45 u _
  have hu0pc : u0.pc = pcP 46 := by simp only [hu0, SymState.toState_pc, psS45.res, E.eval]; decide
  have hinv : HorInv s0 p 180 u0 := by
    refine ⟨?_, ⟨List.replicate 38 0, by simp [N_LIMBS], fun l hl => ?_,
      LimbsAt.of_getMem' (limbsAt_zero hz) hm0, ?_⟩, fun k hk => ?_,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS45.res, RegFile.get, E.eval] <;> try rfl
    · rw [List.eq_of_mem_replicate hl]; norm_num
    · rw [show 4 + hcount (180 + 1) = 184 from rfl, List.drop_eq_nil_of_le (by rw [smallRadices_length]),
        FracCodec.encode_nil_left]
      simp [FracCodec.ofLimbs]
    · rw [hm0, show wbufW k = BitVec.ofNat 64 (0x4800 + 8 * (256 + k)) by unfold wbufW; congr 1; omega]
      exact hz (256 + k) (by omega)
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_hor_loop s0 hsp p hp hnarr 180 le_rfl u0 hu0pc hinv
  rw [hsum_180.1, hsum_180.2] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### Phase 2: Horner over the four counters (`1 + 4 × 321` steps) -/

theorem hp_radix_addr' (l : Nat) :
    (BitVec.ofNat 64 l <<< 7) + 11328#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 := by
  rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add,
    show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add,
    show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  rw [show l * 2 ^ 7 + 11328 = 0x2c00 + 128 * l + 64 by omega]

theorem ctr_addr (l : Nat) : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
  rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
  rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]

def CtrInvP (s0 : MachineState) (p : ParsedSig) (l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
  (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
    FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop (l + 1)) ((smallDigits p).drop (l + 1))) ∧
  WbufZero u ∧ PsFrame s0 u

theorem ps_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = pcP 80) (hinv : CtrInvP s0 p l u) :
    ∃ v, Steps signImage u 321 435 v ∧ v.pc = (if 1 ≤ l then pcP 80 else pcP 93) ∧
      v.getReg .x9 = BitVec.ofNat 64 l + 0xffffffffffffffff#64 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop l) ((smallDigits p).drop l)) ∧
      WbufZero v ∧ PsFrame s0 v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr⟩ := hinv
  have hp6 := HtParamsTableAt.radix (hfr.htParams hsp ht) hl
  have h7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hA7 : (BitVec.ofNat 64 l <<< 7) + 11328#64 = BitVec.ofNat 64 (11328 + 128 * l) := by
    rw [bv_ofNat_shl, show (11328#64 : Word) = BitVec.ofNat 64 11328 from rfl, bv_ofNat_add]
    rw [show l * 2 ^ 7 + 11328 = 11328 + 128 * l by omega]
  have hobl : psS80.res.obligs u := by
    simp only [Result.obligs, psS80.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h9, h7, h3]
    rw [ctr_addr, hA7]
    exact ⟨accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega) (by rw [ctrW_toNat hl]; omega),
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst0 := symRun_reloc psS80 psI80 (CodeAt.sub codeAt_ps 80 10 (by decide)) u hpc hobl
  set u0 := psS80.res.st.toState u (psS80.res.pc.eval u + (pcP 80 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11] u u0 := SymState.regsPreserved psP80 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM80 u _
  have hu0pc : u0.pc = pcP 90 := by simp only [hu0, SymState.toState_pc, psS80.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (smallRadices.getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS80.res, RegFile.get, E.eval, BinOp.eval, h9, h7]
    rw [hp_radix_addr' l, hp6, smallRadices_getD_lo hl]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD l 0) := by
    simp only [hu0, SymState.toState_getReg, psS80.res, RegFile.get, E.eval, BinOp.eval, h9, h3]
    rw [ctr_addr, hfr.keep hsp (Or.inl (by rw [ctrW_toNat hl]; omega)), hctrs ⟨l, by unfold D_LAYERS; omega⟩,
      smallDigits_getD_lo p hl]
  have hfr0 := hfr.step hsp (c := [.x5, .x6, .x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  have hsx := (valid_iff_getD _ _).mp (valid_smallDigits hp)
  obtain ⟨u1, hs1, hpc1, hla1, hr1, hm1, hfr1⟩ := ps_call_muladd s0 hsp 90 0xe19ff0ef#32 0x1ffe18#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 _ _ (le_trans (smallRadices_getD_le (by omega)) (by norm_num))
    (lt_of_lt_of_le (hsx.2 l (by rw [smallDigits_length]; omega))
      (le_trans (smallRadices_getD_le (by omega)) (by norm_num))) ls hlen hok
    (fun j hj => by rw [getWord32_congr hm0]; exact hla j hj) hu0a0 hu0a1
  have hst2 := symRun_reloc psS91 psI91 (CodeAt.sub codeAt_ps 91 2 (by decide)) u1 hpc1 trivial
  set v := psS91.res.st.toState u1 (psS91.res.pc.eval u1 + (pcP 91 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved psP91 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM91 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  obtain ⟨hlen', hok', hval'⟩ := horner_step p hp (d := l) (by omega) hlen hok hval
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ⟨_, hlen', hok', LimbsAt.of_getMem' hla1 hm2, hval'⟩, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS91.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    by_cases h1 : 1 ≤ l
    · rw [if_pos h1, show l = (l - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega),
        show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by norm_num)]
      simp only [show ¬ (l - 1 < 0) by omega, decide_false, Bool.not_false, ↓reduceIte]; decide
    · rw [if_neg h1, show l = 0 by omega]; decide
  · simp only [hv, SymState.toState_getReg, psS91.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
  · intro k hk
    rw [hm2, hm1 _ (Or.inr (by rw [wbufW_toNat (by omega)]; omega)), hm0]; exact hwz k hk
  · exact hfr1.step hsp (c := [.x9]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem ps_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0) :
    ∀ l, l < 4 → ∀ u : MachineState, u.pc = pcP 80 → CtrInvP s0 p l u →
      ∃ v, Steps signImage u (321 * (l + 1)) (435 * (l + 1)) v ∧ v.pc = pcP 93 ∧
        (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
          FracCodec.ofLimbs ls = smallOf p) ∧ WbufZero v ∧ PsFrame s0 v := by
  intro l
  induction l with
  | zero =>
    intro _ u hpc hinv
    obtain ⟨v, hs, hpc1, _, ⟨ls, hl1, hl2, hl3, hl4⟩, hwz, hfr⟩ := ps_ctr_iter s0 hsp p hp hctrs ht 0 (by norm_num) u
      hpc hinv
    rw [if_neg (by norm_num)] at hpc1
    exact ⟨v, by simpa using hs, hpc1, ⟨ls, hl1, hl2, hl3, by rw [hl4]; rfl⟩, hwz, hfr⟩
  | succ l ih =>
    intro hl u hpc hinv
    obtain ⟨w, hs, hpc1, hx9, hls, hwz, hfr⟩ := ps_ctr_iter s0 hsp p hp hctrs ht (l + 1) hl u hpc hinv
    rw [if_pos (by omega)] at hpc1
    obtain ⟨v, hs2, hpc2, hres⟩ := ih (by omega) w hpc1 ⟨by rw [hx9, bv_ofNat_add_neg1 (by omega)], hls, hwz, hfr⟩
    exact ⟨v, Steps.of_eq (hs.trans hs2) (by ring) (by ring), hpc2, hres⟩

theorem ps_q2 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (hctrs : ∀ l : Fin D_LAYERS, s0.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) (ht : HtParamsTableAt s0)
    (u : MachineState) (hpc : u.pc = pcP 79)
    (hls : ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt u ls ∧
      FracCodec.ofLimbs ls = FracCodec.encode (smallRadices.drop 4) ((smallDigits p).drop 4))
    (hwz : WbufZero u) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 1285 1741 v ∧ v.pc = pcP 93 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = smallOf p) ∧ WbufZero v ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS79 psI79 (CodeAt.sub codeAt_ps 79 1 (by decide)) u hpc trivial
  set u0 := psS79.res.st.toState u (psS79.res.pc.eval u + (pcP 79 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9] u u0 := SymState.regsPreserved psP79 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM79 u _
  have hu0pc : u0.pc = pcP 80 := by simp only [hu0, SymState.toState_pc, psS79.res, E.eval]; decide
  obtain ⟨ls, hl1, hl2, hl3, hl4⟩ := hls
  have hinv0 : CtrInvP s0 p 3 u0 := by
    refine ⟨?_, ⟨ls, hl1, hl2, LimbsAt.of_getMem' hl3 hm0, by rw [hl4]⟩, fun k hk => by rw [hm0]; exact hwz k hk,
      hfr.step hsp (c := [.x9]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    simp only [hu0, SymState.toState_getReg, psS79.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, hres⟩ := ps_ctr_loop s0 hsp p hp hctrs ht 3 (by norm_num) u0 hu0pc hinv0
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hres⟩

/-! ### `WBUF` bit-level store lemmas -/

theorem wbuf_align32 {j : Nat} (hj : j < 736) :
    alignToDword (BitVec.ofNat 64 (0x5000 + 4 * j)) = wbufW (j / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), wbufW_toNat (by omega)]; omega

theorem wbuf_bo32 {j : Nat} (hj : j < 736) : byteOffset (BitVec.ofNat 64 (0x5000 + 4 * j)) / 4 = j % 2 := by
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem wbuf_align8 {k : Nat} (hk : k < 2944) : alignToDword (BitVec.ofNat 64 (0x5000 + k)) = wbufW (k / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), wbufW_toNat (by omega)]; omega

theorem wbuf_bo8 {k : Nat} (hk : k < 2944) : byteOffset (BitVec.ofNat 64 (0x5000 + k)) = k % 8 := by
  rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem wbufBit_setWord32 (s : MachineState) {j : Nat} (hj : j < 736) (v : BitVec 32) {b : Nat} (hb : b < 23552) :
    WbufBit (s.setWord32 (BitVec.ofNat 64 (0x5000 + 4 * j)) v) b =
      if b / 32 = j then v.getLsbD (b % 32) else WbufBit s b := by
  unfold WbufBit
  simp only [MachineState.setWord32, wbuf_align32 hj, wbuf_bo32 hj]
  by_cases hd : b / 64 = j / 2
  · rw [hd, MachineState.getMem_setMem_eq, replaceWord32_getLsbD _ _ _ (by omega) _ (by omega)]
    by_cases hbj : b / 32 = j
    · rw [if_pos hbj, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hbj, if_neg (by omega)]
  · rw [MachineState.getMem_setMem_ne (fun h => hd (wbufW_inj (by omega) (by omega) h)), if_neg (by omega)]

theorem wbuf_getByte_bit (s : MachineState) {k r : Nat} (hk : k < 2944) (hr : r < 8) :
    (s.getByte (BitVec.ofNat 64 (0x5000 + k))).getLsbD r = WbufBit s (8 * k + r) := by
  unfold WbufBit
  simp only [MachineState.getByte, extractByte_getLsbD, wbuf_align8 hk, wbuf_bo8 hk, hr, decide_true,
    Bool.true_and]
  rw [show (8 * k + r) / 64 = k / 8 by omega, show (8 * k + r) % 64 = k % 8 * 8 + r by omega]

/-! ### Phase 3: `LIMBS → WBUF` (`231` steps) -/

def LcpInvP (s0 : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (37 - k) ∧ LimbsAt u ls ∧
  (∀ b < 23552, WbufBit u b = (if b < 32 * k then (FracCodec.ofLimbs ls).testBit b else false)) ∧ PsFrame s0 u

theorem limb_bit {ls : List Nat} (hok : FracCodec.LimbsOK ls) {u : MachineState} (hla : LimbsAt u ls) {k : Nat}
    (hk : k < 38) (r : Nat) (hr : r < 32) :
    (u.getWord32 (limbA k)).getLsbD r = (FracCodec.ofLimbs ls).testBit (32 * k + r) := by
  rw [← BitVec.testBit_toNat, hla k (by unfold N_LIMBS; omega), ofLimbs_getD ls hok k, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp [hr, Nat.add_comm]

/-- One limb copy `lwu t3, 0(t0); sw t3, 0(t1)` from `LIMBS[k]` to `WBUF + 4k` (code index `idx`). -/
theorem ps_limb_copy (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls)
    (k : Nat) (hk : k < 38) (idx : Nat) (hidx1 : psLit[idx]? = some 0x0002ee03#32)
    (hidx2 : psLit[idx + 1]? = some 0x01c32023#32) (u : MachineState) (hpc : u.pc = pcP idx)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k))
    (hla : LimbsAt u ls)
    (hwb : ∀ b < 23552, WbufBit u b = (if b < 32 * k then (FracCodec.ofLimbs ls).testBit b else false))
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 2 2 v ∧ v.pc = pcP (idx + 2) ∧ RegsPreserved [.x28] u v ∧ LimbsAt v ls ∧
      (∀ b < 23552, WbufBit v b = (if b < 32 * (k + 1) then (FracCodec.ofLimbs ls).testBit b else false)) ∧
      PsFrame s0 v := by
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_ps idx 0x0002ee03#32 (rd := .x28) (rs := .x5) hidx1 rfl
    (by decide) u hpc (by rw [h5]; exact limbA_valid (i := k) (by omega))
  have hA : (BitVec.ofNat 64 (0x5000 + 4 * k)).toNat = 0x5000 + 4 * k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sw codeAt_ps (idx + 1) 0x01c32023#32 (rs1 := .x6) (rs2 := .x28) hidx2 rfl
    u1 hpc1 (by rw [hr1 .x6 (by decide), h6]
                exact accessValid_of_nat _ 4 (by rw [hA]; unfold MEMORY_BYTES; omega) (by rw [hA]; omega))
  have hu1x6 : u1.getReg .x6 = BitVec.ofNat 64 (0x5000 + 4 * k) := by rw [hr1 .x6 (by decide), h6]
  have hword : (u1.getReg .x28).truncate 32 = u.getWord32 (limbA k) := by rw [hx28, trunc32_zext32, h5]; rfl
  have hfar : ∀ a : Word, (a.toNat < 0x5000 + 4 * k - (0x5000 + 4 * k) % 8 ∨
      0x5000 + 4 * k - (0x5000 + 4 * k) % 8 + 8 ≤ a.toNat) → u2.getMem a = u.getMem a := by
    intro a ha
    rw [hm2, hu1x6, getMem_setWord32_ne _ _ _ _ (by intro h; rw [h, alignToDword_toNat, hA] at ha; omega), hm1]
  refine ⟨u2, Steps.of_eq (hs1.trans hs2) rfl rfl, hpc2, (RegsPreserved.sigCat hr1 hr2).mono (by decide), ?_, ?_, ?_⟩
  · intro i hi
    unfold N_LIMBS at hi
    unfold MachineState.getWord32
    rw [hfar _ (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
    exact hla i (by unfold N_LIMBS; omega)
  · intro b hb
    have e : WbufBit u2 b = WbufBit (u.setWord32 (BitVec.ofNat 64 (0x5000 + 4 * k)) (u.getWord32 (limbA k))) b := by
      unfold WbufBit; rw [hm2, hu1x6, hword, setWord32_congr hm1]
    rw [e, wbufBit_setWord32 _ (by omega) _ hb]
    by_cases hbk : b / 32 = k
    · rw [if_pos hbk, if_pos (by omega), limb_bit hok hla (by omega) _ (by omega)]; congr 1; omega
    · rw [if_neg hbk, hwb b hb]
      by_cases hlt : b < 32 * k
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    exact hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hu1x6]; exact setWord32_frame _ _ _ (lo := 0x4800) (hi := 0x5b80) (by rw [hA]; omega)
        (by rw [hA]; omega) (by norm_num) (by norm_num) a (by
          have := ha (0x4800, 0x5b80) (by simp [psRegions]); simpa using this))

theorem ps_lcp_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls)
    (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcP 97) (hinv : LcpInvP s0 ls k u) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = (if k + 1 = 37 then pcP 103 else pcP 97) ∧ LcpInvP s0 ls (k + 1) v := by
  obtain ⟨h5, h6, h7, hla, hwb, hfr⟩ := hinv
  obtain ⟨u2, hs2, hpc2, hr2, hla2, hwb2, hfr2⟩ := ps_limb_copy s0 hsp ls hok k (by omega) 97 rfl rfl u hpc h5 h6
    hla hwb hfr
  have hst3 := symRun_reloc psS99 psI99 (CodeAt.sub codeAt_ps 99 4 (by decide)) u2 hpc2 trivial
  set v := psS99.res.st.toState u2 (psS99.res.pc.eval u2 + (pcP 99 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved psP99 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM99 u2 _
  have hk1bv : BitVec.ofNat 64 (37 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (37 - (k + 1)) := by
    rw [show 37 - k = (37 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq (hs2.trans hst3) rfl rfl, ?_, ?_, ?_, ?_, LimbsAt.of_getMem' hla2 hm3,
    fun b hb => by unfold WbufBit; rw [hm3]; exact hwb2 b hb,
    hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS99.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 37 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (37 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS99.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS99.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by decide), h6]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x5000 + 4 * k + 4 = 0x5000 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, psS99.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by decide), h7, hk1bv]

theorem ps_lcp_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ m k, k + m = 37 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 97 → LcpInvP s0 ls k u →
      ∃ v, Steps signImage u (6 * m) (6 * m) v ∧ v.pc = pcP 103 ∧ LcpInvP s0 ls 37 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_lcp_iter s0 hsp ls hok k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 37 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem ps_q3 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hp : Encodable p)
    (u : MachineState) (hpc : u.pc = pcP 93) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hla : LimbsAt u ls) (hval : FracCodec.ofLimbs ls = smallOf p) (hwz : WbufZero u)
    (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 231 231 v ∧ v.pc = pcP 108 ∧ v.getReg .x9 = BitVec.ofNat 64 0 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos 0) ∧ v.getReg .x19 = BitVec.ofNat 64 181 ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos 0 then sigBit p b else false)) ∧ PsFrame s0 v := by
  have hst0 := symRun_reloc psS93 psI93 (CodeAt.sub codeAt_ps 93 4 (by decide)) u hpc trivial
  set u0 := psS93.res.st.toState u (psS93.res.pc.eval u + (pcP 93 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP93 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM93 u _
  have hu0pc : u0.pc = pcP 97 := by simp only [hu0, SymState.toState_pc, psS93.res, E.eval]; decide
  have hinv0 : LcpInvP s0 ls 0 u0 := by
    refine ⟨?_, ?_, ?_, LimbsAt.of_getMem' hla hm0, fun b hb => ?_,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS93.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS93.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS93.res, RegFile.get, E.eval] <;> try rfl
    · unfold WbufBit; rw [hm0, hwz (b / 64) (by omega)]; simp
  obtain ⟨u1, hs1, hpc1, h5, h6, _, hla1, hwb1, hfr1⟩ := ps_lcp_loop s0 hsp ls hok 37 0 rfl (by norm_num) u0 hu0pc hinv0
  obtain ⟨u2, hs2, hpc2, hr2, hla2, hwb2, hfr2⟩ := ps_limb_copy s0 hsp ls hok 37 (by omega) 103 rfl rfl u1 hpc1 h5 h6
    hla1 hwb1 hfr1
  have hst4 := symRun_reloc psS105 psI105 (CodeAt.sub codeAt_ps 105 3 (by decide)) u2 hpc2 trivial
  set v := psS105.res.st.toState u2 (psS105.res.pc.eval u2 + (pcP 105 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x9, .x18, .x19] u2 v := SymState.regsPreserved psP105 u2 _
  have hm4 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM105 u2 _
  have hsmall := smallOf_lt hp
  refine ⟨v, Steps.of_eq (((hst0.trans hs1).trans hs2).trans hst4) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    hfr2.step hsp (c := [.x9, .x18, .x19]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS105.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS105.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS105.res, RegFile.get, E.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, psS105.res, RegFile.get, E.eval] <;> try rfl
  · intro b hb
    unfold WbufBit; rw [hm4]
    have := hwb2 b hb; unfold WbufBit at this; rw [this, wirePos_0, hval]
    by_cases hlt : b < 1187
    · rw [if_pos (by omega), if_pos hlt, sigBit_small p hlt]
    · rw [if_neg hlt]
      by_cases h2 : b < 32 * (37 + 1)
      · rw [if_pos h2]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hsmall (Nat.pow_le_pow_right (by decide) (by omega)))
      · rw [if_neg h2]

/-! ### Phase 4: the `181`-node raw-stream walk (`180 × 67 + 62` steps) -/

/-- One `put_bits` of a correct field extends the `WBUF` prefix invariant. -/
theorem wbuf_put_step {u v : MachineState} (p : ParsedSig) (pos n : Nat) (w : Word)
    (hput : ∀ b, b < 2 ^ 20 → WbufBit v b =
      (WbufBit u b || (decide (pos ≤ b) && decide (b < pos + n) && w.getLsbD (b - pos))))
    (hinv : ∀ b < 23552, WbufBit u b = (if b < pos then sigBit p b else false))
    (hw : ∀ j < n, w.getLsbD j = sigBit p (pos + j)) :
    ∀ b < 23552, WbufBit v b = (if b < pos + n then sigBit p b else false) := by
  intro b hb
  rw [hput b (by omega), hinv b hb]
  by_cases h1 : b < pos
  · simp [h1, show b < pos + n by omega]
  · by_cases h2 : b < pos + n
    · rw [hw (b - pos) (by omega), show pos + (b - pos) = b by omega]
      simp [h1, h2, show pos ≤ b by omega]
    · simp [h1, h2]

def PWalkInv (s0 : MachineState) (p : ParsedSig) (i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 181 ∧
  (∀ b < 23552, WbufBit u b = (if b < wirePos i then sigBit p b else false)) ∧ PsFrame s0 u

theorem ps_walk_pre (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrWireAt s0 p)
    (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcP 108) (hinv : PWalkInv s0 p i u) :
    ∃ v, Steps signImage u 35 35 v ∧ v.pc = (if i = 12 then pcP 130 else pcP 116) ∧
      v.getReg .x15 = nodeLo1 (wireNodeOf p i) ∧
      v.getReg .x9 = BitVec.ofNat 64 i ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
      v.getReg .x19 = BitVec.ofNat 64 181 ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos i + 64 then sigBit p b else false)) ∧ PsFrame s0 v := by
  obtain ⟨h9, h18, h19, hwb, hfr⟩ := hinv
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hp1 := wirePos_succ hi
  have hw := wireW_ge i
  have hst0 := symRun_reloc psS108 psI108 (CodeAt.sub codeAt_ps 108 1 (by decide)) u hpc trivial
  set u0 := psS108.res.st.toState u (psS108.res.pc.eval u + (pcP 108 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved psP108 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM108 u _
  have hu0pc : u0.pc = pcP 109 := by simp only [hu0, SymState.toState_pc, psS108.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, h14, h15, h16, hr1, hm1, hfr1⟩ := ps_call_rsn s0 hsp 109 0xdb4ff0ef#32 0x1ff5b4#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, psS108.res, RegFile.get, E.eval, h9]) (wireNodeOf p i)
    (hfr0.narr hsp (by unfold N_NARR; omega) (hnarr i (by unfold N_NARR; omega)))
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos i) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc psS110 psI110 (CodeAt.sub codeAt_ps 110 3 (by decide)) u1 hpc1 trivial
  set u2 := psS110.res.st.toState u1 (psS110.res.pc.eval u1 + (pcP 110 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x10, .x11, .x12] u1 u2 := SymState.regsPreserved psP110 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil psM110 u1 _
  have hu2pc : u2.pc = pcP 113 := by simp only [hu2, SymState.toState_pc, psS110.res, E.eval]; decide
  have hfr2 := hfr1.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, hput, hr3, hfr3⟩ := ps_call_putbits s0 hsp 113 0xdedff0ef#32 0x1ffdec#21 rfl rfl
    (by decide) (by norm_num) u2 hu2pc hfr2 (wirePos i) 64 (nodeLo0 (wireNodeOf p i)) (by omega) (by norm_num) le_rfl
    (by simp only [hu2, SymState.toState_getReg, psS110.res, RegFile.get, E.eval, hu1x18])
    (by simp only [hu2, SymState.toState_getReg, psS110.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, psS110.res, RegFile.get, E.eval, h14])
  have hst4 := symRun_reloc psS114 psI114 (CodeAt.sub codeAt_ps 114 2 (by decide)) u3 hpc3 trivial
  set v := psS114.res.st.toState u3 (psS114.res.pc.eval u3 + (pcP 114 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x5] u3 v := SymState.regsPreserved psP114 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil psM114 u3 _
  have hu3 : RegsPreserved [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] u1 u3 :=
    (RegsPreserved.sigCat hr2 hr3).mono (by decide)
  have hu3x9 : u3.getReg .x9 = BitVec.ofNat 64 i := by
    rw [hu3 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hwb3 := wbuf_put_step p (wirePos i) 64 (nodeLo0 (wireNodeOf p i)) hput
    (fun b hb => by unfold WbufBit; rw [hm2, hm1, hm0]; exact hwb b hb)
    (fun j hj => by rw [nodeLo0_getLsbD _ hj, sigBit_wire p hi (by omega)])
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4) rfl rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, hfr3.step hsp (c := [.x5]) (by decide) (by decide) hr4 (fun a _ => hm4 a)⟩
  · simp only [hv, SymState.toState_pc, psS114.res, E.eval, CmpOp.eval, hu3x9]
    by_cases h : i = 12
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 12#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · rw [hr4 .x15 (by decide), hu3 .x15 (by decide), h15]
  · rw [hr4 .x9 (by decide), hu3x9]
  · rw [hr4 .x18 (by decide), hu3 .x18 (by decide), hu1x18]
  · rw [hr4 .x19 (by decide), hu3 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19]
  · intro b hb; unfold WbufBit; rw [hm4]; exact hwb3 b hb

/-- `sltiu t2, s1, 176; xori t2, t2, 1; slli t2, t2, 4` is the carried-width adjustment `16 · [i ≥ 176]`. -/
theorem carryAdj_eval (i : Nat) (hi : i < 2 ^ 63) :
    BinOp.eval .sll (BinOp.eval .xor (BinOp.eval .sltu (BitVec.ofNat 64 i) 176#64) 1#64) 4#64 =
      BitVec.ofNat 64 (if i < 176 then 0 else 16) := by
  simp only [BinOp.eval]
  rw [show (176#64 : Word) = BitVec.ofNat 64 176 from rfl, bv_ult_ofNat (by omega) (by norm_num)]
  by_cases h : i < 176
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true]; decide

theorem ps_walk_lo (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (i : Nat) (hi : i < 181)
    (hR : i ≠ 12) (u : MachineState) (hpc : u.pc = pcP 116) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h15 : u.getReg .x15 = nodeLo1 (wireNodeOf p i)) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hwb : ∀ b < 23552, WbufBit u b = (if b < wirePos i + 64 then sigBit p b else false)) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 34 34 v ∧ v.pc = pcP 135 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos (i + 1) then sigBit p b else false)) ∧ PsFrame s0 v := by
  have hw1 : wirePos (i + 1) = wirePos i + 64 + wireNb i := by
    rw [wirePos_succ hi]; unfold wireW; rw [if_neg hR]; omega
  have hnb := wireNb_cases i
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hst0 := symRun_reloc psS116 psI116 (CodeAt.sub codeAt_ps 116 10 (by decide)) u hpc trivial
  set u0 := psS116.res.st.toState u (psS116.res.pc.eval u + (pcP 116 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] u u0 := SymState.regsPreserved psP116 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM116 u _
  have hu0pc : u0.pc = pcP 126 := by simp only [hu0, SymState.toState_pc, psS116.res, E.eval]; decide
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, psS116.res, RegFile.get, E.eval, h9]
    rw [kindNb_eval i (by omega), carryAdj_eval i (by omega)]
    simp only [BinOp.eval]
    rw [bv_ofNat_sub (by unfold wireNb0; split_ifs <;> omega) (by unfold wireNb0; split_ifs <;> omega), ← wireNb_eq]
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 126 0xdb9ff0ef#32 0x1ffdb8#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x5, .x6, .x7, .x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireNb i) (nodeLo1 (wireNodeOf p i)) (by omega) (by omega) (by omega)
    (by simp only [hu0, SymState.toState_getReg, psS116.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    hu0x11
    (by simp only [hu0, SymState.toState_getReg, psS116.res, RegFile.get, E.eval, h15])
  have hwb1 := wbuf_put_step p (wirePos i + 64) (wireNb i) (nodeLo1 (wireNodeOf p i)) hput
    (fun b hb => by unfold WbufBit; rw [hm0]; exact hwb b hb)
    (fun j hj => by
      rw [nodeLo1_getLsbD _ (by omega), Nat.add_assoc,
        sigBit_wire p hi (by unfold wireW; rw [if_neg hR]; omega)])
  have hst2 := symRun_reloc psS127 psI127 (CodeAt.sub codeAt_ps 127 3 (by decide)) u1 hpc1 trivial
  set v := psS127.res.st.toState u1 (psS127.res.pc.eval u1 + (pcP 127 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved psP127 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM127 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), ?_,
    hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS127.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS127.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18, hr1 .x11 (by decide), hu0x11, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw1]
    congr 1; omega
  · intro b hb; unfold WbufBit; rw [hm2]; have := hwb1 b hb; unfold WbufBit at this; rw [this, hw1]

theorem ps_walk_r (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 130) (h15 : u.getReg .x15 = nodeLo1 (wireNodeOf p 12))
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 12))
    (hwb : ∀ b < 23552, WbufBit u b = (if b < wirePos 12 + 64 then sigBit p b else false)) (hfr : PsFrame s0 u) :
    ∃ v, Steps signImage u 25 25 v ∧ v.pc = pcP 135 ∧ v.getReg .x18 = BitVec.ofNat 64 (wirePos (12 + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29] u v ∧
      (∀ b < 23552, WbufBit v b = (if b < wirePos (12 + 1) then sigBit p b else false)) ∧ PsFrame s0 v := by
  have hw12 : wirePos 12 = 2639 := rfl
  have hw13 : wirePos (12 + 1) = wirePos 12 + 64 + 33 := rfl
  have hst0 := symRun_reloc psS130 psI130 (CodeAt.sub codeAt_ps 130 3 (by decide)) u hpc trivial
  set u0 := psS130.res.st.toState u (psS130.res.pc.eval u + (pcP 130 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11, .x12] u u0 := SymState.regsPreserved psP130 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM130 u _
  have hu0pc : u0.pc = pcP 133 := by simp only [hu0, SymState.toState_pc, psS130.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hput, hr1, hfr1⟩ := ps_call_putbits s0 hsp 133 0xd9dff0ef#32 0x1ffd9c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x11, .x12]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos 12 + 64) 33 (nodeLo1 (wireNodeOf p 12)) (by omega) (by norm_num) (by norm_num)
    (by simp only [hu0, SymState.toState_getReg, psS130.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu0, SymState.toState_getReg, psS130.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu0, SymState.toState_getReg, psS130.res, RegFile.get, E.eval, h15])
  have hwb1 := wbuf_put_step p (wirePos 12 + 64) 33 (nodeLo1 (wireNodeOf p 12)) hput
    (fun b hb => by unfold WbufBit; rw [hm0]; exact hwb b hb)
    (fun j hj => by
      rw [nodeLo1_getLsbD _ (by omega), Nat.add_assoc,
        sigBit_wire p (by norm_num) (by unfold wireW; rw [if_pos rfl]; omega)])
  have hst2 := symRun_reloc psS134 psI134 (CodeAt.sub codeAt_ps 134 1 (by decide)) u1 hpc1 trivial
  set v := psS134.res.st.toState u1 (psS134.res.pc.eval u1 + (pcP 134 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x18] u1 v := SymState.regsPreserved psP134 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil psM134 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), ?_,
    hfr1.step hsp (c := [.x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, psS134.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, psS134.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18, show (97#64 : Word) = BitVec.ofNat 64 97 from rfl,
      bv_ofNat_add, show wirePos 12 + 97 = wirePos (12 + 1) from rfl]
  · intro b hb; unfold WbufBit; rw [hm2]; have := hwb1 b hb; unfold WbufBit at this; rw [this, hw13]

def pwcost (i : Nat) : Nat := if i = 12 then 62 else 71

theorem ps_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrWireAt s0 p)
    (i : Nat) (hi : i < 181) (u : MachineState) (hpc : u.pc = pcP 108) (hinv : PWalkInv s0 p i u) :
    ∃ v, Steps signImage u (pwcost i) (pwcost i) v ∧ v.pc = (if i + 1 < 181 then pcP 108 else pcP 137) ∧
      PWalkInv s0 p (i + 1) v := by
  obtain ⟨u1, hs1, hpc1, h15, h9, h18, h19, hwb, hfr1⟩ := ps_walk_pre s0 hsp p hnarr i hi u hpc hinv
  have hmid : ∃ u2 k, Steps signImage u1 k k u2 ∧ k + 37 = pwcost i ∧ u2.pc = pcP 135 ∧
      u2.getReg .x9 = BitVec.ofNat 64 i ∧ u2.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      u2.getReg .x19 = BitVec.ofNat 64 181 ∧
      (∀ b < 23552, WbufBit u2 b = (if b < wirePos (i + 1) then sigBit p b else false)) ∧ PsFrame s0 u2 := by
    by_cases hR : i = 12
    · subst hR
      rw [if_pos rfl] at hpc1
      obtain ⟨u2, hs2, hpc2, h18', hr2, hwb2, hfr2⟩ := ps_walk_r s0 hsp p u1 hpc1 h15 h18 hwb hfr1
      exact ⟨u2, 25, hs2, by simp [pwcost], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hwb2, hfr2⟩
    · rw [if_neg hR] at hpc1
      obtain ⟨u2, hs2, hpc2, h18', hr2, hwb2, hfr2⟩ := ps_walk_lo s0 hsp p i hi hR u1 hpc1 h9 h15 h18 hwb hfr1
      exact ⟨u2, 34, hs2, by simp [pwcost, hR], hpc2, by rw [hr2 .x9 (by decide), h9], h18',
        by rw [hr2 .x19 (by decide), h19], hwb2, hfr2⟩
  obtain ⟨u2, k, hs2, hk, hpc2, h9', h18', h19', hwb2, hfr2⟩ := hmid
  have hst3 := symRun_reloc psS135 psI135 (CodeAt.sub codeAt_ps 135 2 (by decide)) u2 hpc2 trivial
  set v := psS135.res.st.toState u2 (psS135.res.pc.eval u2 + (pcP 135 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x9] u2 v := SymState.regsPreserved psP135 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM135 u2 _
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) (by rw [← hk]; show 35 + k + 2 = k + 37; omega)
    (by rw [← hk]; show 35 + k + 2 = k + 37; omega), ?_, ?_, ?_, ?_,
    ?_, hfr2.step hsp (c := [.x9]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
  · simp only [hv, SymState.toState_pc, psS135.res, E.eval, CmpOp.eval, BinOp.eval, h9', h19']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 181
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, psS135.res, RegFile.get, E.eval, BinOp.eval, h9']
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hr3 .x18 (by decide), h18']
  · rw [hr3 .x19 (by decide), h19']
  · intro b hb; unfold WbufBit; rw [hm3]; exact hwb2 b hb

def pwsum : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => pwcost k + pwsum (k + 1) m

theorem ps_walk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrWireAt s0 p) :
    ∀ m i, i + m = 181 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 108 → PWalkInv s0 p i u →
      ∃ v, Steps signImage u (pwsum i m) (pwsum i m) v ∧ v.pc = pcP 137 ∧ PWalkInv s0 p 181 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_walk_iter s0 hsp p hnarr i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 181 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [pwsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxRecDepth 100000 in
theorem pwsum_walk : pwsum 0 181 = 12842 := by decide +kernel

theorem ps_q4 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (hnarr : NarrWireAt s0 p)
    (u : MachineState) (hpc : u.pc = pcP 108) (hinv : PWalkInv s0 p 0 u) :
    ∃ v, Steps signImage u 12842 12842 v ∧ v.pc = pcP 137 ∧ (∀ b < 23552, WbufBit v b = sigBit p b) ∧
      PsFrame s0 v := by
  obtain ⟨v, hs, hpc1, ⟨_, _, _, hwb, hfr⟩⟩ := ps_walk_loop s0 hsp p hnarr 181 0 rfl (by norm_num) u hpc hinv
  rw [pwsum_walk] at hs
  refine ⟨v, hs, hpc1, fun b hb => ?_, hfr⟩
  rw [hwb b hb, wirePos_181]
  split_ifs with h
  · rfl
  · exact (sigBit_pad p (by omega)).symm

/-! ### Phase 5: `WBUF → SIG` (`4 + 2,899 × 6` steps), epilogue -/

def CpInv (s0 base : MachineState) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x5000 + k) ∧ u.getReg .x6 = BitVec.ofNat 64 (80 + k) ∧
  u.getReg .x7 = BitVec.ofNat 64 (2889 - k) ∧
  (∀ j < k, u.getByte (BitVec.ofNat 64 (80 + j)) = base.getByte (BitVec.ofNat 64 (0x5000 + j))) ∧
  (∀ a : Word, (a.toNat < 80 ∨ 2984 ≤ a.toNat) → u.getMem a = base.getMem a) ∧ PsFrame s0 u

theorem trunc8_zext8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (lt_trans b.isLt (by norm_num)), Nat.mod_eq_of_lt b.isLt]

theorem sig_byte_ne {i j : Nat} (hi : i < 2889) (hj : j < 2889) (h : i ≠ j) :
    (BitVec.ofNat 64 (80 + i) : Word) ≠ BitVec.ofNat 64 (80 + j) := by
  intro he; have := congrArg BitVec.toNat he
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega

theorem ps_cp_iter (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (k : Nat) (hk : k < 2889)
    (u : MachineState) (hpc : u.pc = pcP 141) (hinv : CpInv s0 base k u) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = (if k + 1 = 2889 then pcP 147 else pcP 141) ∧ CpInv s0 base (k + 1) v := by
  obtain ⟨h5, h6, h7, hb, hfar, hfr⟩ := hinv
  have hA : (BitVec.ofNat 64 (0x5000 + k)).toNat = 0x5000 + k := bv_ofNat_toNat_of_lt (by omega)
  have hB : (BitVec.ofNat 64 (80 + k)).toNat = 80 + k := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lbu codeAt_ps 141 0x0002ce03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact accessValid_of_nat _ 1 (by rw [hA]; unfold MEMORY_BYTES; omega) (by omega))
  have hsrc : u.getByte (BitVec.ofNat 64 (0x5000 + k)) = base.getByte (BitVec.ofNat 64 (0x5000 + k)) := by
    unfold MachineState.getByte
    rw [hfar _ (Or.inr (by rw [alignToDword_toNat, hA]; omega))]
  have hse : u1.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (80 + k) := by
    rw [hr1 .x6 (by decide), h6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨u2, hs2, hpc2, hm2, hr2⟩ := step_sb codeAt_ps 142 0x01c30023#32 (rs1 := .x6) (rs2 := .x28) (off := 0#12)
    rfl rfl u1 hpc1 (by rw [hse]; exact accessValid_of_nat _ 1 (by rw [hB]; unfold MEMORY_BYTES; omega) (by omega))
  have hval : (u1.getReg .x28).truncate 8 = base.getByte (BitVec.ofNat 64 (0x5000 + k)) := by
    rw [hx28, trunc8_zext8, h5, hsrc]
  have hst3 := symRun_reloc psS143 psI143 (CodeAt.sub codeAt_ps 143 4 (by decide)) u2 hpc2 trivial
  set v := psS143.res.st.toState u2 (psS143.res.pc.eval u2 + (pcP 143 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x5, .x6, .x7] u2 v := SymState.regsPreserved psP143 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil psM143 u2 _
  have hk1bv : BitVec.ofNat 64 (2889 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2889 - (k + 1)) := by
    rw [show 2889 - k = (2889 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hmem : ∀ a, v.getMem a = (u.setByte (BitVec.ofNat 64 (80 + k)) (base.getByte (BitVec.ofNat 64 (0x5000 + k)))).getMem a := by
    intro a; rw [hm3, hm2, hse, hval, setByte_congr hm1]
  refine ⟨v, Steps.of_eq ((hs1.trans hs2).trans hst3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, psS143.res, E.eval, CmpOp.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : k + 1 = 2889
    · rw [if_pos h0, show 2889 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (2889 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, psS143.res, RegFile.get, E.eval, BinOp.eval, hr2 .x5 (by simp),
      hr1 .x5 (by decide), h5]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · simp only [hv, SymState.toState_getReg, psS143.res, RegFile.get, E.eval, BinOp.eval, hr2 .x6 (by simp),
      hr1 .x6 (by decide), h6]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · simp only [hv, SymState.toState_getReg, psS143.res, RegFile.get, E.eval, BinOp.eval, hr2 .x7 (by simp),
      hr1 .x7 (by decide), h7, hk1bv]
  · intro j hj
    rw [getByte_congr hmem]
    by_cases hjk : j = k
    · subst hjk; rw [getByte_setByte_eq]
    · rw [getByte_setByte_ne _ _ _ _ (sig_byte_ne (by omega) (by omega) hjk)]; exact hb j (by omega)
  · intro a ha
    rw [hmem, setByte_frame _ _ _ (lo := 80) (hi := 2984) (by rw [hB]; omega) (by rw [hB]; omega) (by norm_num)
      (by norm_num) a ha]
    exact hfar a ha
  · have hfr1 := hfr.step hsp (c := [.x28]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
    have hfr2 := hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a ha => by
      rw [hm2, hse]; exact setByte_frame _ _ _ (lo := 80) (hi := 2984) (by rw [hB]; omega) (by rw [hB]; omega)
        (by norm_num) (by norm_num) a (by have := ha (80, 2984) (by simp [psRegions]); simpa using this))
    exact hfr2.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr3 (fun a _ => hm3 a)

theorem ps_cp_loop (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) :
    ∀ m k, k + m = 2889 → 1 ≤ m → ∀ u : MachineState, u.pc = pcP 141 → CpInv s0 base k u →
      ∃ v, Steps signImage u (6 * m) (6 * m) v ∧ v.pc = pcP 147 ∧ CpInv s0 base 2889 v := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := ps_cp_iter s0 base hsp k (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = 2889 := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem spP_add16 (s0 : MachineState) : spP s0 + 16#64 = s0.getReg .x2 := by
  unfold spP; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `pack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def packSigClob : List Reg := [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x28, .x29]

theorem ps_q5 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (p : ParsedSig) (u : MachineState)
    (hpc : u.pc = pcP 137) (hwb : ∀ b < 23552, WbufBit u b = sigBit p b) (hfr : PsFrame s0 u) :
    ∃ t, Steps signImage u 17341 17341 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig p ∧ RegsPreserved packSigClob s0 t ∧
      MemEqOutside (psMem (s0.getReg .x2)) s0 t := by
  have h16 := spP_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hst0 := symRun_reloc psS137 psI137 (CodeAt.sub codeAt_ps 137 4 (by decide)) u hpc trivial
  set u0 := psS137.res.st.toState u (psS137.res.pc.eval u + (pcP 137 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved psP137 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil psM137 u _
  have hu0pc : u0.pc = pcP 141 := by simp only [hu0, SymState.toState_pc, psS137.res, E.eval]; decide
  have hinv0 : CpInv s0 u 0 u0 := by
    refine ⟨?_, ?_, ?_, fun j hj => by omega, fun a _ => hm0 a,
      hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, psS137.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS137.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, psS137.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨u1, hs1, hpc1, ⟨_, _, _, hb1, _, hfr1⟩⟩ := ps_cp_loop s0 u hsp 2889 0 rfl (by norm_num) u0 hu0pc hinv0
  have hobl : psS147.res.obligs u1 := by
    simp only [Result.obligs, psS147.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [hfr1.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst2 := symRun_reloc psS147 psI147 (CodeAt.sub codeAt_ps 147 2 (by decide)) u1 hpc1 hobl
  set w := psS147.res.st.toState u1 (psS147.res.pc.eval u1 + (pcP 147 - 0x1000#64)) with hw
  have hwpc : w.pc = pcP 149 := by simp only [hw, SymState.toState_pc, psS147.res, E.eval]; decide
  have hr2 : RegsPreserved [.x1, .x2] u1 w := SymState.regsPreserved psP147 u1 _
  have hm2 : ∀ a, w.getMem a = u1.getMem a := SymState.memEq_of_nil psM147 u1 _
  have hw1 : w.getReg .x1 = s0.getReg .x1 := by
    simp only [hw, SymState.toState_getReg, psS147.res, RegFile.get, E.eval]; rw [hfr1.sp, hfr1.ra]
  have hw2 : w.getReg .x2 = s0.getReg .x2 := by
    simp only [hw, SymState.toState_getReg, psS147.res, RegFile.get, E.eval, BinOp.eval]; rw [hfr1.sp, spP_add16]
  have hret := Steps.of_ret codeAt_ps 149 rfl w hwpc
  refine ⟨_, Steps.of_eq ((((hst0.trans hs1).trans hst2)).trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hw1]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' : i < 23112 := by unfold S_BYTES at hi; omega
    rw [readBuffer_getLsbD _ 80 S_BYTES i hi, getLsbD_encodeSig p i hi]
    unfold MachineState.getByte; rw [MachineState.getMem_setPC, hm2]
    have := hb1 (i / 8) (by omega); unfold MachineState.getByte at this; rw [this]
    have hbit := wbuf_getByte_bit u (k := i / 8) (r := i % 8) (by omega) (Nat.mod_lt _ (by norm_num))
    unfold MachineState.getByte at hbit
    rw [hbit, show 8 * (i / 8) + i % 8 = i by omega, hwb i (by omega)]
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases e1 : r = .x1
    · subst e1; exact hw1
    · by_cases e2 : r = .x2
      · subst e2; exact hw2
      · rw [hr2 r (by simp [e1, e2])]
        apply hfr1.regs r
        show r ∉ Reg.x1 :: Reg.x2 :: packSigClob
        simp only [List.mem_cons, not_or]; exact ⟨e1, e2, hr⟩
  · intro a ha; rw [MachineState.getMem_setPC, hm2]; exact hfr1.mem a ha

/-! ### `pack_sig` ↔ `encodeSig ∘ carryCompress` -/

def PS_STEPS : Nat := PRE_STEPS + 2499 + 60807 + 1285 + 231 + 12842 + 17341
def PS_CYCLES : Nat := PRE_CYCLES + 2499 + 81852 + 1741 + 231 + 12842 + 17341

/-- Memory `pack_sig` may change: `psMem sp`, `NARR`, and the `32` bytes below `sp` (its own and
    `swap_carried_narr`'s stack slots). -/
def psMemF (sp : Word) : List (Nat × Nat) := psRegions ++ [(0x3000, 0x46a0), (sp.toNat - 32, sp.toNat)]

/-- **`pack_sig` spec** (sign image, called with `ra` and an `SpOK` stack): with the `181` nodes of a full
    (`EncodableFull`) `p` in `NARR` (canonical order), its counters at `CTRS[1..4]` and `HT_PARAMS` initialised,
    `pack_sig` divides the five carried nodes, swaps them to the wire tail and returns to `ra` with
    `readBuffer t 80 2889 = encodeSig (carryCompress p)`. Only `psMemF sp` and `packSigClob` change. -/
theorem packSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig)
    (hp : EncodableFull p) (hnarr : NarrSigAt s p)
    (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s PS_STEPS PS_CYCLES t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig (carryCompress p) ∧ RegsPreserved packSigClob s t ∧
      MemEqOutside (psMemF (s.getReg .x2)) s t := by
  obtain ⟨u, hs0, hpc0, hnw, hpre⟩ := ps_pre s (by rw [hpc]; decide) hsp p hnarr
  rw [packView_full hp] at hnw
  have hq : Encodable (carryCompress p) := encodable_carryCompress hp
  have hsp0 : SpOK ((virt s u).getReg .x2) := by rw [virt_x2]; exact hsp
  have hfr : PsFrame (virt s u) u := hpre.virt
  have hnarr0 : NarrWireAt (virt s u) (carryCompress p) := fun i hi => psNarr_congr (virt_getMem s u) (hnw i hi)
  have hlo := hsp.2.1
  have hfar : ∀ a : Word, a.toNat < 0x3000 → (virt s u).getMem a = s.getMem a := fun a ha => by
    rw [virt_getMem]; exact hpre.mem a (Or.inl ha) (Or.inl (by omega))
  have hctrs0 : ∀ l : Fin D_LAYERS, (virt s u).getMem (ctrW l.val) = BitVec.ofNat 64 ((carryCompress p).ctrsHt l) :=
    fun l => by
      have hl := l.isLt; unfold D_LAYERS at hl
      rw [hfar _ (by unfold ctrW; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hctrs l
  have ht0 : HtParamsTableAt (virt s u) := htParams_of_getMem ht (fun a h1 h2 => hfar a (by omega))
  obtain ⟨t0, hs1, hpc1, hz0, hfr0⟩ := ps_q0 (virt s u) u hpc0 hsp0 hfr
  obtain ⟨t1, hs2, hpc2, hls1, hwz1, hfr1⟩ := ps_q1 _ hsp0 _ hq hnarr0 t0 hpc1 hz0 hfr0
  obtain ⟨t2, hs3, hpc3, ⟨ls, hlen, hok, hla, hval⟩, hwz, hfr2⟩ := ps_q2 _ hsp0 _ hq hctrs0 ht0 t1 hpc2 hls1 hwz1 hfr1
  obtain ⟨t3, hs4, hpc4, h9, h18, h19, hwb3, hfr3⟩ := ps_q3 _ hsp0 _ hq t2 hpc3 ls hlen hok hla hval hwz hfr2
  obtain ⟨t4, hs5, hpc5, hwb4, hfr4⟩ := ps_q4 _ hsp0 _ hnarr0 t3 hpc4 ⟨h9, h18, h19, hwb3, hfr3⟩
  obtain ⟨t, hs6, hpc6, hbuf, hregs, hmem⟩ := ps_q5 _ hsp0 _ t4 hpc5 hwb4 hfr4
  refine ⟨t, Steps.of_eq (hs0.trans (((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hs6))
    (by unfold PS_STEPS; omega) (by unfold PS_CYCLES; omega), by rw [hpc6, virt_x1], hbuf, ?_, ?_⟩
  · intro r hr
    rw [hregs r hr]
    by_cases e1 : r = .x1
    · subst e1; exact virt_x1 s u
    by_cases e2 : r = .x2
    · subst e2; exact virt_x2 s u
    rw [virt_reg s u e1 e2]
    apply hpre.regs r
    intro hm; apply hr; revert e1 e2 hm; cases r <;> decide
  · intro a ha
    have h1 := ha (0x3000, 0x46a0) (by simp [psMemF])
    have h2 := ha ((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat) (by simp [psMemF])
    dsimp only at h1 h2
    rw [hmem a (fun rng hrng => by
      rw [virt_x2] at hrng
      simp only [psMem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with h | h
      · exact ha rng (by simp [psMemF, h])
      · subst h; dsimp only; omega), virt_getMem]
    exact hpre.mem a h1 h2

end ShrincsGolfCandidate.Bgs4.Machine.SigPack
