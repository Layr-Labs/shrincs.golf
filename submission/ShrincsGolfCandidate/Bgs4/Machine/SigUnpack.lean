import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,881 B` `unpack_sig` ↔ `Scheme.decodeSig` (`SigUnpack.lean`)

`unpackSig_spec`: verify's `unpack_sig` (`119` insns at `VR_PC_unpack_sig`; word `2` jumps over the old pad check,
`PAD_BITS = 0`) copies `SMALL` into the `37` limbs (`36` `SIG` words, limb `36` = `get_bits(1152, 31)`), peels the
`4` counters (`divmod_limbs` by `htWireRadix l = 0x6251d`, stored at `CTRS[1 + l]`), `3` chunks of `150⁴` + `1`
digit (`150`) and `33` chunks of `69⁵` + `1` digit (`69`) (`179` hi digits into `HIDIG`), rejects a nonzero final
quotient, and walks the wire nodes `0..178` into `NARR` (`get_bits` from bit `1183`: `13 × 121 | R 97 | 125 × 122 |
40 × 121`, + `write_sig_node`). Word `113` jumps to the appended stub `vf179` (verify words `991..1005` at
`VR_PC_vf179`), which reads the `105`-bit gate-carry node `179` (Merkle slot `40`) into
`NARR[179] = gcSplice w 0` and returns through `us_ret` (word `116`). It returns `a0 = 1` iff
`decodeSig sig = none`; otherwise `a0 = 0`, `NarrSigAt t (gcSpliceSig p 0)` and the counters of `p`.
Exact cost on the accept path: `27,522` steps / `37,908` cycles.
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

def usLit : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x0140006f#32, 0xa1650513#32, 0x00200593#32, 0xf75ff0ef#32, 0x1a061a63#32, 0x05000293#32, 0x00005337#32, 0x80030313#32,
  0x02400393#32, 0x0002ee03#32, 0x01c32023#32, 0x00428293#32, 0x00430313#32, 0xfff38393#32, 0xfe0396e3#32, 0x48000513#32, 0x01f00593#32, 0xf3dff0ef#32,
  0x00005337#32, 0x89030313#32, 0x00c32023#32, 0x00000493#32, 0x00062537#32, 0x51d50513#32, 0xf5dff0ef#32, 0x00349293#32, 0x00001337#32, 0x006282b3#32,
  0x34a2bc23#32, 0x00148493#32, 0x00400293#32, 0xfc54cee3#32, 0x000054b7#32, 0x90048493#32, 0x00300913#32, 0x09600993#32, 0x00400a13#32, 0x1e2ccab7#32,
  0x310a8a93#32, 0x000a8513#32, 0xf1dff0ef#32, 0x00098293#32, 0x000a0393#32, 0x02557333#32, 0x00648023#32, 0x02555533#32, 0x00148493#32, 0xfff38393#32,
  0xfe0396e3#32, 0xfff90913#32, 0xfc091ae3#32, 0x00098513#32, 0xeedff0ef#32, 0x00a48023#32, 0x00148493#32, 0x04500293#32, 0x00598e63#32, 0x02100913#32,
  0x04500993#32, 0x00500a13#32, 0x5d394ab7#32, 0x975a8a93#32, 0xfa5ff06f#32, 0x000052b7#32, 0x80028293#32, 0x02500313#32, 0x00000393#32, 0x0002ee03#32,
  0x01c3e3b3#32, 0x00428293#32, 0xfff30313#32, 0xfe0318e3#32, 0x0a039263#32, 0x00000493#32, 0x49f00913#32, 0x000059b7#32, 0x90098993#32, 0x0b300a13#32,
  0x00090513#32, 0x04000593#32, 0xe41ff0ef#32, 0x00060713#32, 0x00d00293#32, 0x04548463#32, 0x08b4b293#32, 0x00d4b313#32, 0x03928a93#32, 0x406a8ab3#32,
  0x04090513#32, 0x000a8593#32, 0xe19ff0ef#32, 0x0009c283#32, 0x00198993#32, 0x01529333#32, 0x006667b3#32, 0x04000393#32, 0x415383b3#32, 0x0072d833#32,
  0x01590933#32, 0x04090913#32, 0x01c0006f#32, 0x04090513#32, 0x02100593#32, 0xde5ff0ef#32, 0x00060793#32, 0x00000813#32, 0x06190913#32, 0x00048513#32,
  0xbb1ff0ef#32, 0x00148493#32, 0xf944c0e3#32, 0x0e40006f#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x01010113#32, 0x00008067#32
]

def usB0 : List (BitVec 32) := (usLit.drop 0).take 3
shrincs_block usS0 := symRun {} usB0 0x1000#64 7
theorem usI0 : allPcIndep usB0 = true := rfl
theorem usP0 : regFilePreserved [.x2] usS0.res.st.regs = true := rfl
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
theorem usP23 : regFilePreserved [.x9] usS23.res.st.regs = true := rfl
theorem usM23 : usS23.res.st.mem = [] := rfl
def usB24 : List (BitVec 32) := (usLit.drop 24).take 2
shrincs_block usS24 := symRun {} usB24 0x1000#64 6
theorem usI24 : allPcIndep usB24 = true := rfl
theorem usP24 : regFilePreserved [.x10] usS24.res.st.regs = true := rfl
theorem usM24 : usS24.res.st.mem = [] := rfl
def usB27 : List (BitVec 32) := (usLit.drop 27).take 7
shrincs_block usS27 := symRun {} usB27 0x1000#64 11
theorem usI27 : allPcIndep usB27 = true := rfl
theorem usP27 : regFilePreserved [.x5, .x6, .x9] usS27.res.st.regs = true := rfl
def usB34 : List (BitVec 32) := (usLit.drop 34).take 7
shrincs_block usS34 := symRun {} usB34 0x1000#64 11
theorem usI34 : allPcIndep usB34 = true := rfl
theorem usP34 : regFilePreserved [.x9, .x18, .x19, .x20, .x21] usS34.res.st.regs = true := rfl
theorem usM34 : usS34.res.st.mem = [] := rfl
def usB41 : List (BitVec 32) := (usLit.drop 41).take 1
shrincs_block usS41 := symRun {} usB41 0x1000#64 5
theorem usI41 : allPcIndep usB41 = true := rfl
theorem usP41 : regFilePreserved [.x10] usS41.res.st.regs = true := rfl
theorem usM41 : usS41.res.st.mem = [] := rfl
def usB43 : List (BitVec 32) := (usLit.drop 43).take 2
shrincs_block usS43 := symRun {} usB43 0x1000#64 6
theorem usI43 : allPcIndep usB43 = true := rfl
theorem usP43 : regFilePreserved [.x5, .x7] usS43.res.st.regs = true := rfl
theorem usM43 : usS43.res.st.mem = [] := rfl
def usB45 : List (BitVec 32) := (usLit.drop 45).take 1
shrincs_block usS45 := symRun {} usB45 0x1000#64 5
theorem usI45 : allPcIndep usB45 = true := rfl
theorem usP45 : regFilePreserved [.x6] usS45.res.st.regs = true := rfl
theorem usM45 : usS45.res.st.mem = [] := rfl
def usB47 : List (BitVec 32) := (usLit.drop 47).take 4
shrincs_block usS47 := symRun {} usB47 0x1000#64 8
theorem usI47 : allPcIndep usB47 = true := rfl
theorem usP47 : regFilePreserved [.x7, .x9, .x10] usS47.res.st.regs = true := rfl
theorem usM47 : usS47.res.st.mem = [] := rfl
def usB51 : List (BitVec 32) := (usLit.drop 51).take 2
shrincs_block usS51 := symRun {} usB51 0x1000#64 6
theorem usI51 : allPcIndep usB51 = true := rfl
theorem usP51 : regFilePreserved [.x18] usS51.res.st.regs = true := rfl
theorem usM51 : usS51.res.st.mem = [] := rfl
def usB53 : List (BitVec 32) := (usLit.drop 53).take 1
shrincs_block usS53 := symRun {} usB53 0x1000#64 5
theorem usI53 : allPcIndep usB53 = true := rfl
theorem usP53 : regFilePreserved [.x10] usS53.res.st.regs = true := rfl
theorem usM53 : usS53.res.st.mem = [] := rfl
def usB56 : List (BitVec 32) := (usLit.drop 56).take 3
shrincs_block usS56 := symRun {} usB56 0x1000#64 7
theorem usI56 : allPcIndep usB56 = true := rfl
theorem usP56 : regFilePreserved [.x5, .x9] usS56.res.st.regs = true := rfl
theorem usM56 : usS56.res.st.mem = [] := rfl
def usB59 : List (BitVec 32) := (usLit.drop 59).take 6
shrincs_block usS59 := symRun {} usB59 0x1000#64 10
theorem usI59 : allPcIndep usB59 = true := rfl
theorem usP59 : regFilePreserved [.x18, .x19, .x20, .x21] usS59.res.st.regs = true := rfl
theorem usM59 : usS59.res.st.mem = [] := rfl
def usB65 : List (BitVec 32) := (usLit.drop 65).take 4
shrincs_block usS65 := symRun {} usB65 0x1000#64 8
theorem usI65 : allPcIndep usB65 = true := rfl
theorem usP65 : regFilePreserved [.x5, .x6, .x7] usS65.res.st.regs = true := rfl
theorem usM65 : usS65.res.st.mem = [] := rfl
def usB70 : List (BitVec 32) := (usLit.drop 70).take 4
shrincs_block usS70 := symRun {} usB70 0x1000#64 8
theorem usI70 : allPcIndep usB70 = true := rfl
theorem usP70 : regFilePreserved [.x5, .x6, .x7] usS70.res.st.regs = true := rfl
theorem usM70 : usS70.res.st.mem = [] := rfl
def usB74 : List (BitVec 32) := (usLit.drop 74).take 1
shrincs_block usS74 := symRun {} usB74 0x1000#64 5
theorem usI74 : allPcIndep usB74 = true := rfl
theorem usP74 : regFilePreserved [] usS74.res.st.regs = true := rfl
theorem usM74 : usS74.res.st.mem = [] := rfl
def usB75 : List (BitVec 32) := (usLit.drop 75).take 5
shrincs_block usS75 := symRun {} usB75 0x1000#64 9
theorem usI75 : allPcIndep usB75 = true := rfl
theorem usP75 : regFilePreserved [.x9, .x18, .x19, .x20] usS75.res.st.regs = true := rfl
theorem usM75 : usS75.res.st.mem = [] := rfl
def usB80 : List (BitVec 32) := (usLit.drop 80).take 2
shrincs_block usS80 := symRun {} usB80 0x1000#64 6
theorem usI80 : allPcIndep usB80 = true := rfl
theorem usP80 : regFilePreserved [.x10, .x11] usS80.res.st.regs = true := rfl
theorem usM80 : usS80.res.st.mem = [] := rfl
def usB83 : List (BitVec 32) := (usLit.drop 83).take 3
shrincs_block usS83 := symRun {} usB83 0x1000#64 7
theorem usI83 : allPcIndep usB83 = true := rfl
theorem usP83 : regFilePreserved [.x5, .x14] usS83.res.st.regs = true := rfl
theorem usM83 : usS83.res.st.mem = [] := rfl
def usB86 : List (BitVec 32) := (usLit.drop 86).take 6
shrincs_block usS86 := symRun {} usB86 0x1000#64 10
theorem usI86 : allPcIndep usB86 = true := rfl
theorem usP86 : regFilePreserved [.x5, .x6, .x10, .x11, .x21] usS86.res.st.regs = true := rfl
theorem usM86 : usS86.res.st.mem = [] := rfl
def usB94 : List (BitVec 32) := (usLit.drop 94).take 9
shrincs_block usS94 := symRun {} usB94 0x1000#64 13
theorem usI94 : allPcIndep usB94 = true := rfl
theorem usP94 : regFilePreserved [.x6, .x7, .x15, .x16, .x18, .x19] usS94.res.st.regs = true := rfl
theorem usM94 : usS94.res.st.mem = [] := rfl
def usB103 : List (BitVec 32) := (usLit.drop 103).take 2
shrincs_block usS103 := symRun {} usB103 0x1000#64 6
theorem usI103 : allPcIndep usB103 = true := rfl
theorem usP103 : regFilePreserved [.x10, .x11] usS103.res.st.regs = true := rfl
theorem usM103 : usS103.res.st.mem = [] := rfl
def usB106 : List (BitVec 32) := (usLit.drop 106).take 3
shrincs_block usS106 := symRun {} usB106 0x1000#64 7
theorem usI106 : allPcIndep usB106 = true := rfl
theorem usP106 : regFilePreserved [.x15, .x16, .x18] usS106.res.st.regs = true := rfl
theorem usM106 : usS106.res.st.mem = [] := rfl
def usB109 : List (BitVec 32) := (usLit.drop 109).take 1
shrincs_block usS109 := symRun {} usB109 0x1000#64 5
theorem usI109 : allPcIndep usB109 = true := rfl
theorem usP109 : regFilePreserved [.x10] usS109.res.st.regs = true := rfl
theorem usM109 : usS109.res.st.mem = [] := rfl
def usB111 : List (BitVec 32) := (usLit.drop 111).take 2
shrincs_block usS111 := symRun {} usB111 0x1000#64 6
theorem usI111 : allPcIndep usB111 = true := rfl
theorem usP111 : regFilePreserved [.x9] usS111.res.st.regs = true := rfl
theorem usM111 : usS111.res.st.mem = [] := rfl
def usB113 : List (BitVec 32) := (usLit.drop 113).take 1
shrincs_block usS113 := symRun {} usB113 0x1000#64 5
theorem usI113 : allPcIndep usB113 = true := rfl
theorem usP113 : regFilePreserved [] usS113.res.st.regs = true := rfl
theorem usM113 : usS113.res.st.mem = [] := rfl
def usB115 : List (BitVec 32) := (usLit.drop 115).take 3
shrincs_block usS115 := symRun {} usB115 0x1000#64 7
theorem usI115 : allPcIndep usB115 = true := rfl
theorem usP115 : regFilePreserved [.x1, .x2, .x10] usS115.res.st.regs = true := rfl
theorem usM115 : usS115.res.st.mem = [] := rfl
def usB116 : List (BitVec 32) := (usLit.drop 116).take 2
shrincs_block usS116 := symRun {} usB116 0x1000#64 6
theorem usI116 : allPcIndep usB116 = true := rfl
theorem usP116 : regFilePreserved [.x1, .x2] usS116.res.st.regs = true := rfl
theorem usM116 : usS116.res.st.mem = [] := rfl


set_option maxRecDepth 100000 in
theorem usCode_eq : unpackSigCode = usLit := rfl

abbrev US : Word := AutoLayout.VR_PC_unpack_sig
abbrev pcU (k : Nat) : Word := US + BitVec.ofNat 64 (4 * k)

theorem codeAt_us : CodeAt verifyImage US usLit := usCode_eq ▸ codeAt_unpackSig_verify

/-- Appended `vf179` stub (verify words `991..1005` at `VR_PC_vf179 = 0x1f7c#64`). -/
def vfLit : List (BitVec 32) :=
  [0x00090513#32, 0x03000593#32, 0xcd9ff0ef#32, 0x01061713#32, 0x03090513#32,
   0x03900593#32, 0xcc9ff0ef#32, 0x0009c283#32, 0x03929313#32, 0x006667b3#32,
   0x0072d813#32, 0x00048513#32, 0xa91ff0ef#32, 0x00000513#32, 0xef1ff06f#32]
def vfB0 : List (BitVec 32) := (vfLit.drop 0).take 2
shrincs_block vfS0 := symRun {} vfB0 0x1000#64 6
theorem vfI0 : allPcIndep vfB0 = true := rfl
theorem vfP0 : regFilePreserved [.x10, .x11] vfS0.res.st.regs = true := rfl
theorem vfM0 : vfS0.res.st.mem = [] := rfl
def vfB3 : List (BitVec 32) := (vfLit.drop 3).take 3
shrincs_block vfS3 := symRun {} vfB3 0x1000#64 7
theorem vfI3 : allPcIndep vfB3 = true := rfl
theorem vfP3 : regFilePreserved [.x10, .x11, .x14] vfS3.res.st.regs = true := rfl
theorem vfM3 : vfS3.res.st.mem = [] := rfl
def vfB8 : List (BitVec 32) := (vfLit.drop 8).take 4
shrincs_block vfS8 := symRun {} vfB8 0x1000#64 8
theorem vfI8 : allPcIndep vfB8 = true := rfl
theorem vfP8 : regFilePreserved [.x6, .x10, .x15, .x16] vfS8.res.st.regs = true := rfl
theorem vfM8 : vfS8.res.st.mem = [] := rfl
def vfB13 : List (BitVec 32) := (vfLit.drop 13).take 2
shrincs_block vfS13 := symRun {} vfB13 0x1000#64 6
theorem vfI13 : allPcIndep vfB13 = true := rfl
theorem vfP13 : regFilePreserved [.x10] vfS13.res.st.regs = true := rfl
theorem vfM13 : vfS13.res.st.mem = [] := rfl

abbrev VF : Word := AutoLayout.VR_PC_vf179
abbrev pcV (k : Nat) : Word := VF + BitVec.ofNat 64 (4 * k)

set_option maxRecDepth 100000 in
theorem codeAt_vf : CodeAt verifyImage VF vfLit := CodeAt.of_take (by decide) (by decide) (by decide) rfl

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

/-! ### Phase 0: prologue (`3` steps; word `2` jumps over the dead pad check to word `7`) -/

theorem us_p0 (s : MachineState) (hpc : s.pc = pcU 0) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = pcU 7 ∧ UsFrame s t := by
  have h16 := spU_toNat hsp
  have hspl := hsp.2.1
  have hsph := hsp.2.2
  have hspa := hsp.1
  have hobl : usS0.res.obligs s := by
    simp only [Result.obligs, usS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    unfold spU at h16
    exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega)
  have hst0 := symRun_reloc usS0 usI0 (CodeAt.sub codeAt_us 0 3 (by decide)) s hpc hobl
  set u0 := usS0.res.st.toState s (usS0.res.pc.eval s + (pcU 0 - 0x1000#64)) with hu0
  have hu0r : RegsPreserved [.x2] s u0 := SymState.regsPreserved usP0 s _
  have hu0x2 : u0.getReg .x2 = spU s := by
    simp only [hu0, SymState.toState_getReg, usS0.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  have hu0m : ∀ a, u0.getMem a = if a = spU s then s.getReg .x1 else s.getMem a := by
    intro a; simp only [hu0, SymState.toState_getMem, usS0.res, memEval, Addr.eval, E.eval] <;> try rfl
  refine ⟨u0, Steps.of_eq hst0 rfl rfl, ?_, ⟨hu0x2, ?_, hu0r.mono (by decide), ?_⟩⟩
  · simp only [hu0, SymState.toState_pc, usS0.res, E.eval]; decide
  · rw [hu0m, if_pos rfl]
  · intro a ha
    rw [hu0m, if_neg]
    intro he; rw [he] at ha
    have := ha ((s.getReg .x2).toNat - 16, (s.getReg .x2).toNat) (by simp [usMem])
    rw [h16] at this; omega

/-! ### Call helpers (`call` + callee + return to `pcU (idx + 1)`) -/

theorem pcU_toNat {k : Nat} (hk : k < 1000) : (pcU k).toNat = 0x1cd4 + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (US : Word).toNat = 0x1cd4 from rfl]; omega

theorem pcU_even {k : Nat} (hk : k < 1000) : pcU k &&& ~~~1#64 = pcU k :=
  and_not1_of_even (by rw [pcU_toNat hk]; omega)

theorem pcV_toNat {k : Nat} (hk : k < 100) : (pcV k).toNat = 0x1f7c + 4 * k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (VF : Word).toNat = 0x1f7c from rfl]; omega

theorem pcV_even {k : Nat} (hk : k < 100) : pcV k &&& ~~~1#64 = pcV k :=
  and_not1_of_even (by rw [pcV_toNat hk]; omega)

theorem us_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : usLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 119)
    (u : MachineState) (hpc : u.pc = pcU idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 23048) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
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
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_divmod_limbs) (hidx : idx < 119)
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
    (htgt : pcU idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 119)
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

theorem vf_call_getbits (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : vfLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcV idx + signExtend21 off = AutoLayout.VR_PC_get_bits) (hidx : idx < 15)
    (u : MachineState) (hpc : u.pc = pcV idx) (hfr : UsFrame s0 u) (pos n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (hpn : pos + n ≤ 23048) (ha0 : u.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : u.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ v, Steps verifyImage u 16 16 v ∧ v.pc = pcV (idx + 1) ∧ v.getReg .x12 = BitVec.ofNat 64 (sigWin sig pos n) ∧
      RegsPreserved (.x1 :: getBitsClob) u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_vf idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hx12, hr1, hm1⟩ := getBits_spec codeAt_getBits_verify v0 hpc0 pos n (by omega) hn1 hn
    (by rw [hr0 .x10 (by decide), ha0]) (by rw [hr0 .x11 (by decide), ha1])
  rw [getBits_sigWin (hfr0.sigBits hsp hsig) hn (by unfold S_BYTES; omega)] at hx12
  exact ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcV_even (by omega)], hx12,
    RegsPreserved.sigCat hr0 hr1, fun a => (hm1 a).trans (hm0 a),
    hfr0.step hsp (c := getBitsClob) (by decide) (by decide) hr1 (fun a _ => hm1 a)⟩

theorem vf_call_wsn (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (idx : Nat) (w : BitVec 32)
    (off : BitVec 21) (hw : vfLit[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : pcV idx + signExtend21 off = AutoLayout.VR_PC_write_sig_node) (hidx : idx < 15)
    (u : MachineState) (hpc : u.pc = pcV idx) (hfr : UsFrame s0 u) (i : Nat) (hi : i < N_NARR)
    (ha0 : u.getReg .x10 = BitVec.ofNat 64 i) (nd : Node) (h14 : u.getReg .x14 = nodeLo0 nd)
    (h15 : u.getReg .x15 = nodeLo1 nd) (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ v, Steps verifyImage u 8 8 v ∧ v.pc = pcV (idx + 1) ∧ NarrAt v i nd ∧
      (∀ j nd', j < N_NARR → j ≠ i → NarrAt u j nd' → NarrAt v j nd') ∧
      RegsPreserved (.x1 :: writeSigNodeClob) u v ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * i ∨ 0x3000 + 32 * i + 24 ≤ a.toNat) → v.getMem a = u.getMem a) ∧
      UsFrame s0 v := by
  obtain ⟨v0, hs0, hpc0, hra0, hr0, hm0⟩ := jal_call codeAt_vf idx w off hw hdec _ htgt u hpc
  have hfr0 := hfr.step hsp (c := [.x1]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨v, hs1, hpc1, hn1, hoth, hm1, hr1⟩ := writeSigNode_narr codeAt_writeSigNode_verify v0 hpc0 i hi
    (by rw [hr0 .x10 (by decide), ha0]) nd (by rw [hr0 .x14 (by decide), h14])
    (by rw [hr0 .x15 (by decide), h15]) (by rw [hr0 .x16 (by decide), h16])
  refine ⟨v, Steps.of_eq (hs0.trans hs1) rfl rfl, by rw [hpc1, hra0, pcV_even (by omega)], hn1, ?_,
    RegsPreserved.sigCat hr0 hr1, fun a ha => (hm1 a ha).trans (hm0 a), ?_⟩
  · intro j nd' hj hne ⟨e0, e8, e16⟩
    exact hoth j nd' hj hne ⟨by rw [hm0, e0], by rw [hm0, e8], by rw [hm0, e16]⟩
  · unfold N_NARR at hi
    exact hfr0.step hsp (c := writeSigNodeClob) (by decide) (by decide) hr1 (fun a ha => hm1 a (by
      have := ha (0x3000, 0x4680) (by simp [usRegions]); dsimp only at this; omega))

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
    ∃ v, Steps verifyImage u 242 242 v ∧ v.pc = pcU 24 ∧ v.getReg .x9 = 0#64 ∧
      LimbsAt v (limbsOfNat 37 (sig.toNat % 2 ^ 1183)) ∧ UsFrame s0 v := by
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
    rfl rfl (by decide) (by norm_num) u2 hu2pc hfr2 1152 31 (by norm_num) (by norm_num) (by norm_num)
    (by simp only [hu2, SymState.toState_getReg, usS17.res, RegFile.get, E.eval] <;> try rfl)
    (by simp only [hu2, SymState.toState_getReg, usS17.res, RegFile.get, E.eval] <;> try rfl)
  have hst4 := symRun_reloc usS20 usI20 (CodeAt.sub codeAt_us 20 2 (by decide)) u3 hpc3 trivial
  set u4 := usS20.res.st.toState u3 (usS20.res.pc.eval u3 + (pcU 20 - 0x1000#64)) with hu4
  have hr4 : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved usP20 u3 _
  have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usM20 u3 _
  have hu4pc : u4.pc = pcU 22 := by simp only [hu4, SymState.toState_pc, usS20.res, E.eval]; decide
  have hu4x6 : u4.getReg .x6 = limbA 36 := by
    simp only [hu4, SymState.toState_getReg, usS20.res, RegFile.get, E.eval] <;> try rfl
  have hu4x12 : u4.getReg .x12 = BitVec.ofNat 64 (sigWin sig 1152 31) := by rw [hr4 .x12 (by decide), hx12]
  obtain ⟨u5, hs5, hpc5, hm5, hr5⟩ := step_sw codeAt_us 22 0x00c32023#32 (rs1 := .x6) (rs2 := .x12) rfl rfl u4 hu4pc
    (by rw [hu4x6]; exact limbA_valid (by omega))
  have hst6 := symRun_reloc usS23 usI23 (CodeAt.sub codeAt_us 23 1 (by decide)) u5 hpc5 trivial
  set v := usS23.res.st.toState u5 (usS23.res.pc.eval u5 + (pcU 23 - 0x1000#64)) with hv
  have hr6 : RegsPreserved [.x9] u5 v := SymState.regsPreserved usP23 u5 _
  have hm6 : ∀ a, v.getMem a = u5.getMem a := SymState.memEq_of_nil usM23 u5 _
  refine ⟨v, Steps.of_eq ((((((hst0.trans hs1).trans hst2).trans hs3).trans hst4).trans hs5).trans hst6) rfl rfl,
    ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS23.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS23.res, RegFile.get, E.eval] <;> try rfl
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
    exact hfr5.step hsp (c := [.x9]) (by decide) (by decide) hr6 (fun a _ => hm6 a)

/-! ### Phase 2: the four counters (`4 × 349` steps) -/

def CtrInv (s0 : MachineState) (V l : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 l ∧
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

theorem us_ctr_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V l : Nat)
    (hl : l < 4) (u : MachineState) (hpc : u.pc = pcU 24) (hinv : CtrInv s0 V l u) :
    ∃ v, Steps verifyImage u 349 571 v ∧ v.pc = (if l + 1 < 4 then pcU 24 else pcU 34) ∧
      CtrInv s0 V (l + 1) v := by
  obtain ⟨h9, ⟨ls, hlen, hok, hla, hval⟩, hctr, hfr⟩ := hinv
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  -- the counter radix is the constant `lui a0, 0x62; addi a0, a0, 0x51d` (`htWireRadix l = 0x6251d`): no table
  -- access
  have hst0 := symRun_reloc usS24 usI24 (CodeAt.sub codeAt_us 24 2 (by decide)) u hpc trivial
  set u0 := usS24.res.st.toState u (usS24.res.pc.eval u + (pcU 24 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = pcU 26 := by simp only [hu0, SymState.toState_pc, usS24.res, E.eval]; decide
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP24 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM24 u _
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (htWireRadix l) := by
    simp only [hu0, SymState.toState_getReg, usS24.res, RegFile.get, E.eval]; rw [htWireRadix_eq]
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 26 0xf5dff0ef#32 0x1fff5c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (htWireRadix l) (htWireRadix_pos l)
    (by rw [htWireRadix_eq]; norm_num) ls hlen hok (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi)
    hu0a0
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 l := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hC : (BitVec.ofNat 64 l <<< 3) + 4952#64 = ctrW l := by
    rw [bv_ofNat_shl, show (4952#64 : Word) = BitVec.ofNat 64 4952 from rfl, bv_ofNat_add]; unfold ctrW
    rw [show l * 2 ^ 3 + 4952 = 0x1358 + 8 * l by omega]
  have hobl2 : usS27.res.obligs u1 := by
    simp only [Result.obligs, usS27.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1x9, h3]
    rw [hC]; exact accessValid_of_nat _ 8 (by rw [ctrW_toNat hl]; unfold MEMORY_BYTES; omega)
      (by rw [ctrW_toNat hl]; omega)
  have hst2 := symRun_reloc usS27 usI27 (CodeAt.sub codeAt_us 27 7 (by decide)) u1 hpc1 hobl2
  set v := usS27.res.st.toState u1 (usS27.res.pc.eval u1 + (pcU 27 - 0x1000#64)) with hv
  have hvr : RegsPreserved [.x5, .x6, .x9] u1 v := SymState.regsPreserved usP27 u1 _
  have hm2' : ∀ a, v.getMem a = if a = ctrW l then u1.getReg .x10 else u1.getMem a := by
    intro a; simp only [hv, SymState.toState_getMem, usS27.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1x9, h3]
    rw [hC]
  have hvm' : ∀ a : Word, (a.toNat < 0x1358 ∨ 0x1378 ≤ a.toNat) → v.getMem a = u1.getMem a := by
    intro a ha; rw [hm2', if_neg]; intro he; rw [he, ctrW_toNat hl] at ha; omega
  have hD0 := htWireRadix_pos l
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS27.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : l + 1 < 4
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS27.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 (by rw [htWireRadix_eq]; norm_num) hok).1,
      LimbsAt.of_getMem hla1 (fun a h1 h2 => hvm' a (Or.inr (by omega))), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul]; rfl
  · intro k hk
    by_cases hkl : k = l
    · subst hkl; rw [hm2', if_pos rfl, ha1, hrm, hval]
    · rw [hm2', if_neg (fun he => hkl (by
        have := congrArg BitVec.toNat he; rw [ctrW_toNat (by omega), ctrW_toNat hl] at this; omega)),
        hm1 _ (Or.inl (by rw [ctrW_toNat (by omega)]; omega)), hm0]
      exact hctr k (by omega)
  · exact hfr1.step hsp (c := [.x5, .x6, .x9]) (by decide) (by decide) hvr (fun a ha => hvm' a (by
      have := ha (0x1358, 0x1378) (by simp [usRegions]); dsimp only at this; omega))

theorem us_ctr_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (ht : HtParamsTableAt s0) (V : Nat) :
    ∀ m l, l + m = 4 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 24 → CtrInv s0 V l u →
      ∃ v, Steps verifyImage u (349 * m) (571 * m) v ∧ v.pc = pcU 34 ∧ CtrInv s0 V 4 v := by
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

/-! ### Phase 3: `3` chunks of `150⁴` + `1` digit (`150`), then `33` chunks of `69⁵` + `1` digit (`69`) -/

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
  ∀ l < 4, u.getMem (ctrW l) = BitVec.ofNat 64 ((V / ctrProd l) % htWireRadix l)

/-- Chunk-loop invariant of a group (base `B`, first digit `j0`, width `w`, `N` chunks, prefix product `P0`) after
    `k` chunks. -/
def ChunkInv (s0 : MachineState) (V B j0 w N P0 k : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 (0x4900 + j0 + w * k) ∧ u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧
  u.getReg .x19 = BitVec.ofNat 64 B ∧ u.getReg .x20 = BitVec.ofNat 64 w ∧
  u.getReg .x21 = BitVec.ofNat 64 (B ^ w) ∧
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
  u.getReg .x18 = BitVec.ofNat 64 (N - k) ∧ u.getReg .x19 = BitVec.ofNat 64 B ∧
  u.getReg .x20 = BitVec.ofNat 64 w ∧ u.getReg .x21 = BitVec.ofNat 64 (B ^ w) ∧
  LimbsAt u ls ∧ HidigAt u V (j0 + w * k + m) ∧ CtrsAt u V ∧ UsFrame s0 u

/-- Slot digits: `hdig V (4k + m)` is digit `m` of chunk `k` of `V / CTRP` (base `150`). -/
theorem hdig_chunk0 (V k m : Nat) (hk : k < 3) (hm : m < 4) :
    hdig V (0 + 4 * k + m) = ((V / (CTRP * 150 ^ (4 * k))) % 150 ^ 4 / 150 ^ m) % 150 := by
  rw [chunkDigit _ _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, hdig_g0 V (by omega)]
  congr 4; omega

/-- Chain / Merkle digits: `hdig V (13 + 5k + m)` is digit `m` of chunk `k` of `V / (CTRP · 150¹³)` (base `69`). -/
theorem hdig_chunk1 (V k m : Nat) (hm : m < 5) :
    hdig V (13 + 5 * k + m) = ((V / (CTRP * 150 ^ 13 * 69 ^ (5 * k))) % 69 ^ 5 / 69 ^ m) % 69 := by
  rw [chunkDigit _ _ _ _ hm, Nat.div_div_eq_div_mul, Nat.mul_assoc (CTRP * 150 ^ 13), ← pow_add,
    hdig_g1 V (by omega)]
  congr 4; omega

theorem chunkD_val0 : (506250000 : Nat) = 150 ^ 4 := by norm_num
theorem chunkD_val1 : (1564031349 : Nat) = 69 ^ 5 := by norm_num

theorem us_split_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V B j0 w N P0 k c m : Nat) (ls : List Nat)
    (hB1 : 1 < B) (hB256 : B ≤ 256) (hw0 : 0 < w) (hBw : B ^ w ≤ 2 ^ 32) (hBN : j0 + w * N ≤ 179)
    (hk : k < N) (hm : m < w)
    (hc : c = (V / (P0 * B ^ (w * k))) % B ^ w)
    (hdig_eq : hdig V (j0 + w * k + m) = (c / B ^ m) % B)
    (u : MachineState) (hpc : u.pc = pcU 45) (hinv : SplitInv s0 V B j0 w N k c m ls u) :
    ∃ v, Steps verifyImage u 6 12 v ∧ v.pc = (if m + 1 = w then pcU 51 else pcU 45) ∧
      SplitInv s0 V B j0 w N k c (m + 1) ls v := by
  obtain ⟨h5, h7, h10, h9, h18, h19, h20, h21, hla, hhd, hct, hfr⟩ := hinv
  have hBpow : B ^ w < 2 ^ 64 := lt_of_le_of_lt hBw (by norm_num)
  have hc_lt : c < B ^ w := by rw [hc]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hcm : c / B ^ m < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hc_lt hBpow)
  have hB64 : B < 2 ^ 64 := by omega
  have hB0 : 0 < B := by omega
  have hwm : w - m < 2 ^ 64 := by
    have : w < 2 ^ 64 := lt_of_le_of_lt (Nat.lt_pow_self hB1).le (by omega)
    omega
  have hmod256 : (c / B ^ m) % B < 256 := lt_of_lt_of_le (Nat.mod_lt _ hB0) hB256
  have hj_lt : j0 + w * k + m < 180 := by
    have : w * k + m < w * N := by
      calc w * k + m < w * k + w := by omega
      _ = w * (k + 1) := by ring
      _ ≤ w * N := Nat.mul_le_mul_left w hk
    omega
  have hst0 := symRun_reloc usS45 usI45 (CodeAt.sub codeAt_us 45 1 (by decide)) u hpc trivial
  set u0 := usS45.res.st.toState u (usS45.res.pc.eval u + (pcU 45 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x6] u u0 := SymState.regsPreserved usP45 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM45 u _
  have hu0pc : u0.pc = pcU 46 := by simp only [hu0, SymState.toState_pc, usS45.res, E.eval]; decide
  have hu0x6 : u0.getReg .x6 = BitVec.ofNat 64 ((c / B ^ m) % B) := by
    simp only [hu0, SymState.toState_getReg, usS45.res, RegFile.get, E.eval, BinOp.eval, h10, h5]
    exact rv64_remu_ofNat' _ _ hcm hB0 hB64
  have hu0x9 : u0.getReg .x9 = hidigA (j0 + w * k + m) := by
    rw [hr0 .x9 (by decide), h9]; unfold hidigA; congr 1; omega
  obtain ⟨u1, hs1, hpc1, hm1, hr1⟩ := step_sb codeAt_us 46 0x00648023#32 (rs1 := .x9) (rs2 := .x6) (off := 0#12)
    rfl rfl u0 hu0pc (by
      rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse0 : u0.getReg .x9 + signExtend12 0#12 = hidigA (j0 + w * k + m) := by
    rw [hu0x9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst2 := symRun_reloc usS47 usI47 (CodeAt.sub codeAt_us 47 4 (by decide)) u1 hpc1 trivial
  set v := usS47.res.st.toState u1 (usS47.res.pc.eval u1 + (pcU 47 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x7, .x9, .x10] u1 v := SymState.regsPreserved usP47 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM47 u1 _
  have hu1 : ∀ r, r ∉ [Reg.x6] → u1.getReg r = u.getReg r := fun r hr => (hr1 r (by simp)).trans (hr0 r hr)
  have hm1' : ∀ a : Word, (a.toNat < 0x4900 ∨ 0x49b8 ≤ a.toNat) → u1.getMem a = u.getMem a := by
    intro a ha; rw [hm1, hse0, hidig_store_frame (by omega) _ _ a ha, hm0]
  have hk1bv : BitVec.ofNat 64 (w - m) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (w - (m + 1)) := by
    rw [show w - m = (w - (m + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS47.res, E.eval, CmpOp.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
    by_cases h0 : m + 1 = w
    · rw [if_pos h0, show w - (m + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (w - (m + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr2 .x5 (by decide), hu1 .x5 (by decide), h5]
  · simp only [hv, SymState.toState_getReg, usS47.res, RegFile.get, E.eval, BinOp.eval, hu1 .x7 (by decide), h7, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS47.res, RegFile.get, E.eval, BinOp.eval, hu1 .x10 (by decide), h10,
      hu1 .x5 (by decide), h5]
    rw [rv64_divu_ofNat' _ _ hcm hB0 hB64, Nat.div_div_eq_div_mul, ← pow_succ]
  · simp only [hv, SymState.toState_getReg, usS47.res, RegFile.get, E.eval, BinOp.eval, hu1 .x9 (by decide), h9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  · rw [hr2 .x18 (by decide), hu1 .x18 (by decide), h18]
  · rw [hr2 .x19 (by decide), hu1 .x19 (by decide), h19]
  · rw [hr2 .x20 (by decide), hu1 .x20 (by decide), h20]
  · rw [hr2 .x21 (by decide), hu1 .x21 (by decide), h21]
  · exact LimbsAt.of_getMem hla (fun a h1 h2 => (hm2 a).trans (hm1' a (Or.inl (by omega))))
  · intro j hj
    rw [getByte_congr hm2, getByte_congr hm1, hse0]
    by_cases hjm : j = j0 + w * k + m
    · subst hjm
      rw [getByte_setByte_eq, hu0x6, bv_truncate8_ofNat_toNat hmod256]
      exact hdig_eq.symm
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hjm), getByte_congr hm0]
      exact hhd j (by omega)
  · intro l hl
    rw [hm2, hm1' _ (Or.inl (by rw [ctrW_toNat hl]; omega))]; exact hct l hl
  · have hfr0 := hfr.step hsp (c := [.x6]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
    have hfr1 := hfr0.step hsp (c := []) (by decide) (by decide) hr1 (fun a ha => by
      rw [hm1, hse0]; exact hidig_store_frame (by omega) _ _ a (by
        have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
    exact hfr1.step hsp (c := [.x7, .x9, .x10]) (by decide) (by decide) hr2 (fun a _ => hm2 a)

theorem us_split_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V B j0 w N P0 k c : Nat) (ls : List Nat)
    (hB1 : 1 < B) (hB256 : B ≤ 256) (hw0 : 0 < w) (hBw : B ^ w ≤ 2 ^ 32) (hBN : j0 + w * N ≤ 179) (hk : k < N)
    (hc : c = (V / (P0 * B ^ (w * k))) % B ^ w)
    (hdig_eq : ∀ m < w, hdig V (j0 + w * k + m) = (c / B ^ m) % B) :
    ∀ n m, m + n = w → 1 ≤ n → ∀ u : MachineState, u.pc = pcU 45 → SplitInv s0 V B j0 w N k c m ls u →
      ∃ v, Steps verifyImage u (6 * n) (12 * n) v ∧ v.pc = pcU 51 ∧ SplitInv s0 V B j0 w N k c w ls v := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro m hmn _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_split_iter s0 hsp V B j0 w N P0 k c m ls hB1 hB256 hw0 hBw hBN hk
      (by omega) hc (hdig_eq m (by omega)) u hpc hinv
    by_cases hn0 : n = 0
    · subst hn0
      have hmw : m + 1 = w := by omega
      rw [if_pos hmw] at hpc1; rw [hmw] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (m + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem us_chunk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V B j0 w N P0 k : Nat)
    (hB1 : 1 < B) (hB256 : B ≤ 256) (hw0 : 0 < w) (hBw : B ^ w ≤ 2 ^ 32) (hBN : j0 + w * N ≤ 179)
    (hN2 : N < 2 ^ 64) (hk : k < N)
    (hdig_eq : ∀ m < w, hdig V (j0 + w * k + m) = ((V / (P0 * B ^ (w * k))) % B ^ w / B ^ m) % B)
    (u : MachineState) (hpc : u.pc = pcU 41) (hinv : ChunkInv s0 V B j0 w N P0 k u) :
    ∃ v, Steps verifyImage u (345 + 6 * w) (567 + 12 * w) v ∧
      v.pc = (if k + 1 = N then pcU 53 else pcU 41) ∧
      ChunkInv s0 V B j0 w N P0 (k + 1) v := by
  obtain ⟨h9, h18, h19, h20, h21, ⟨ls, hlen, hok, hla, hval⟩, hhd, hct, hfr⟩ := hinv
  have hD0 : 0 < B ^ w := Nat.pow_pos (by omega)
  have hst0 := symRun_reloc usS41 usI41 (CodeAt.sub codeAt_us 41 1 (by decide)) u hpc trivial
  set u0 := usS41.res.st.toState u (usS41.res.pc.eval u + (pcU 41 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP41 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM41 u _
  have hu0pc : u0.pc = pcU 42 := by simp only [hu0, SymState.toState_pc, usS41.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (B ^ w) := by
    simp only [hu0, SymState.toState_getReg, usS41.res, RegFile.get, E.eval, h21]
  have hfr0 := hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hla1, ha1, hr1, hm1, hfr1⟩ := us_call_divmod s0 hsp 42 0xf1dff0ef#32 0x1fff1c#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc hfr0 (B ^ w) hD0 hBw ls hlen hok
    (fun i hi => by rw [getWord32_congr hm0]; exact hla i hi) hu0a0
  have hst2 := symRun_reloc usS43 usI43 (CodeAt.sub codeAt_us 43 2 (by decide)) u1 hpc1 trivial
  set u2 := usS43.res.st.toState u1 (usS43.res.pc.eval u1 + (pcU 43 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x5, .x7] u1 u2 := SymState.regsPreserved usP43 u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil usM43 u1 _
  have hu2pc : u2.pc = pcU 45 := by simp only [hu2, SymState.toState_pc, usS43.res, E.eval]; decide
  obtain ⟨hq, hrm⟩ := FracCodec.divModLimbs32_spec hD0 ls
  set c := (V / (P0 * B ^ (w * k))) % B ^ w with hc
  have hu1_19 : u1.getReg .x19 = BitVec.ofNat 64 B := by rw [hr1 .x19 (by decide), hr0 .x19 (by decide), h19]
  have hu1_20 : u1.getReg .x20 = BitVec.ofNat 64 w := by rw [hr1 .x20 (by decide), hr0 .x20 (by decide), h20]
  have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 (B ^ w) := by rw [hr1 .x21 (by decide), hr0 .x21 (by decide), h21]
  have hsplit : SplitInv s0 V B j0 w N k c 0 (FracCodec.divModLimbs32 (B ^ w) ls).1 u2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_getReg, usS43.res, RegFile.get, E.eval, hu1_19]
    · simp only [hu2, SymState.toState_getReg, usS43.res, RegFile.get, E.eval, hu1_20, Nat.sub_zero]
    · rw [hr2 .x10 (by decide), ha1, hrm, hval, pow_zero, Nat.div_one]
    · rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hr0 .x9 (by decide), h9]; simp only [Nat.add_zero]
    · rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
    · rw [hr2 .x19 (by decide), hu1_19]
    · rw [hr2 .x20 (by decide), hu1_20]
    · rw [hr2 .x21 (by decide), hu1_21]
    · exact LimbsAt.of_getMem hla1 (fun a _ _ => hm2 a)
    · intro j hj
      rw [getByte_congr hm2]; unfold MachineState.getByte
      have hwk : w * k ≤ w * N := Nat.mul_le_mul_left w (by omega)
      rw [hm1 _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd j (by omega); unfold MachineState.getByte at this; rw [← this, hm0]
    · intro l hl; rw [hm2, hm1 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm0]; exact hct l hl
    · exact hfr1.step hsp (c := [.x5, .x7]) (by decide) (by decide) hr2 (fun a _ => hm2 a)
  obtain ⟨u3, hs3, hpc3, h35, h37, h310, h39, h318, h319, h320, h321, hla3, hhd3, hct3, hfr3⟩ :=
    us_split_loop s0 hsp V B j0 w N P0 k c _ hB1 hB256 hw0 hBw hBN hk rfl hdig_eq w 0 (Nat.zero_add w) hw0 u2 hu2pc hsplit
  have hst4 := symRun_reloc usS51 usI51 (CodeAt.sub codeAt_us 51 2 (by decide)) u3 hpc3 trivial
  set v := usS51.res.st.toState u3 (usS51.res.pc.eval u3 + (pcU 51 - 0x1000#64)) with hv
  have hr4 : RegsPreserved [.x18] u3 v := SymState.regsPreserved usP51 u3 _
  have hm4 : ∀ a, v.getMem a = u3.getMem a := SymState.memEq_of_nil usM51 u3 _
  have hk1bv : BitVec.ofNat 64 (N - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (N - (k + 1)) := by
    rw [show N - k = (N - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  refine ⟨v, Steps.of_eq ((((hst0.trans hs1).trans hst2).trans hs3).trans hst4)
    (by rw [show usS41.res.steps = 1 by rfl, show usS43.res.steps = 2 by rfl, show usS51.res.steps = 2 by rfl]; ring)
    (by rw [show usS41.res.cycles = 1 by rfl, show usS43.res.cycles = 2 by rfl, show usS51.res.cycles = 2 by rfl]; ring), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS51.res, E.eval, CmpOp.eval, BinOp.eval, h318, hk1bv]
    by_cases h0 : k + 1 = N
    · rw [if_pos h0, show N - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (N - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · rw [hr4 .x9 (by decide), h39, show 0x4900 + j0 + w * k + w = 0x4900 + j0 + w * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS51.res, RegFile.get, E.eval, BinOp.eval, h318, hk1bv]
  · rw [hr4 .x19 (by decide), h319]
  · rw [hr4 .x20 (by decide), h320]
  · rw [hr4 .x21 (by decide), h321]
  · refine ⟨_, by rw [FracCodec.length_divModLimbs32, hlen],
      (FracCodec.divModLimbs32_ok hD0 hBw hok).1, LimbsAt.of_getMem hla3 (fun a _ _ => hm4 a), ?_⟩
    rw [hq, hval, Nat.div_div_eq_div_mul, Nat.mul_assoc P0 (B ^ (w * k)) (B ^ w), ← pow_add,
      show w * k + w = w * (k + 1) by ring]
  · intro j hj; rw [getByte_congr hm4]
    exact hhd3 j (by rw [show w * (k + 1) = w * k + w by ring] at hj; omega)
  · intro l hl; rw [hm4]; exact hct3 l hl
  · exact hfr3.step hsp (c := [.x18]) (by decide) (by decide) hr4 (fun a _ => hm4 a)

theorem us_chunk_loop (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V B j0 w N P0 : Nat)
    (hB1 : 1 < B) (hB256 : B ≤ 256) (hw0 : 0 < w) (hBw : B ^ w ≤ 2 ^ 32) (hBN : j0 + w * N ≤ 179) (hN2 : N < 2 ^ 64)
    (hdig_eq : ∀ k < N, ∀ m < w, hdig V (j0 + w * k + m) = ((V / (P0 * B ^ (w * k))) % B ^ w / B ^ m) % B) :
    ∀ m k, k + m = N → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 41 → ChunkInv s0 V B j0 w N P0 k u →
      ∃ v, Steps verifyImage u ((345 + 6 * w) * m) ((567 + 12 * w) * m) v ∧ v.pc = pcU 53 ∧
        ChunkInv s0 V B j0 w N P0 N v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hkm _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_chunk_iter s0 hsp V B j0 w N P0 k hB1 hB256 hw0 hBw hBN hN2 (by omega)
      (hdig_eq k (by omega)) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : k + 1 = N := by omega
      rw [if_pos hk] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa using hs1, hpc1, hinv1⟩
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (k + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hs1.trans hs2) (by ring) (by ring), hpc2, hinv2⟩

theorem hiProd_179 : hiProd 179 = 150 ^ 13 * 69 ^ 166 := by unfold hiProd; rw [if_neg (by norm_num)]

/-- Phases 3a + 3b: `usB34`, `3` chunks of `150⁴` + leftover digit `12`, then `33` chunks of `69⁵` + leftover digit
    `178` (`14,185` steps / `23,683` cycles). -/
theorem us_chunks (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (V : Nat) (u : MachineState)
    (hpc : u.pc = pcU 34) (hinv : CtrInv s0 V 4 u) :
    ∃ v, Steps verifyImage u 14185 23683 v ∧ v.pc = pcU 65 ∧
      (∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt v ls ∧
        FracCodec.ofLimbs ls = V / smallRadices.prod) ∧
      HidigAt v V 179 ∧ CtrsAt v V ∧ UsFrame s0 v := by
  obtain ⟨_, ⟨ls2, hlen2, hok2, hla2, hval2⟩, hctr2, hfr2⟩ := hinv
  have hst3 := symRun_reloc usS34 usI34 (CodeAt.sub codeAt_us 34 7 (by decide)) u hpc trivial
  set t3 := usS34.res.st.toState u (usS34.res.pc.eval u + (pcU 34 - 0x1000#64)) with ht3
  have hr3 : RegsPreserved [.x9, .x18, .x19, .x20, .x21] u t3 := SymState.regsPreserved usP34 u _
  have hm3 : ∀ a, t3.getMem a = u.getMem a := SymState.memEq_of_nil usM34 u _
  have hpc3 : t3.pc = pcU 41 := by simp only [ht3, SymState.toState_pc, usS34.res, E.eval]; decide
  have hinv3 : ChunkInv s0 V 150 0 4 3 CTRP 0 t3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨ls2, hlen2, hok2, LimbsAt.of_getMem hla2 (fun a _ _ => hm3 a), ?_⟩,
      fun j hj => by omega, fun l hl => by rw [hm3]; exact hctr2 l hl,
      hfr2.step hsp (c := [.x9, .x18, .x19, .x20, .x21]) (by decide) (by decide) hr3 (fun a _ => hm3 a)⟩
    · simp only [ht3, SymState.toState_getReg, usS34.res, RegFile.get, E.eval] <;> try rfl
    · simp only [ht3, SymState.toState_getReg, usS34.res, RegFile.get, E.eval] <;> try rfl
    · simp only [ht3, SymState.toState_getReg, usS34.res, RegFile.get, E.eval] <;> try rfl
    · simp only [ht3, SymState.toState_getReg, usS34.res, RegFile.get, E.eval] <;> try rfl
    · simp only [ht3, SymState.toState_getReg, usS34.res, RegFile.get, E.eval] <;> try rfl
    · rw [hval2]; simp [CTRP]
  obtain ⟨t4, hs4, hpc4, ⟨h49, _, h419, _, _, ⟨ls4, hlen4, hok4, hla4, hval4⟩, hhd4, hct4, hfr4⟩⟩ :=
    us_chunk_loop s0 hsp V 150 0 4 3 CTRP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun k hk m hm => hdig_chunk0 V k m hk hm) 3 0 rfl (by norm_num) t3 hpc3 hinv3
  -- leftover digit 12 (`divmod 150` -> `HIDIG[12]`)
  have hst4a := symRun_reloc usS53 usI53 (CodeAt.sub codeAt_us 53 1 (by decide)) t4 hpc4 trivial
  set t4a := usS53.res.st.toState t4 (usS53.res.pc.eval t4 + (pcU 53 - 0x1000#64)) with ht4a
  have hr4a : RegsPreserved [.x10] t4 t4a := SymState.regsPreserved usP53 t4 _
  have hm4a : ∀ a, t4a.getMem a = t4.getMem a := SymState.memEq_of_nil usM53 t4 _
  have hpc4a : t4a.pc = pcU 54 := by simp only [ht4a, SymState.toState_pc, usS53.res, E.eval]; decide
  have ht4a10 : t4a.getReg .x10 = BitVec.ofNat 64 150 := by
    simp only [ht4a, SymState.toState_getReg, usS53.res, RegFile.get, E.eval, h419]
  have hfr4a := hfr4.step hsp (c := [.x10]) (by decide) (by decide) hr4a (fun a _ => hm4a a)
  obtain ⟨t4b, hs4b, hpc4b, hla4b, ha4b, hr4b, hm4b, hfr4b⟩ := us_call_divmod s0 hsp 54 0xeedff0ef#32 0x1ffeec#21
    rfl rfl (by decide) (by norm_num) t4a hpc4a hfr4a 150 (by norm_num) (by norm_num) ls4 hlen4 hok4
    (fun i hi => by rw [getWord32_congr hm4a]; exact hla4 i hi) ht4a10
  have ht4bx9 : t4b.getReg .x9 = hidigA 12 := by
    rw [hr4b .x9 (by decide), hr4a .x9 (by decide), h49]; unfold hidigA; congr 1
  have ht4b19 : t4b.getReg .x19 = BitVec.ofNat 64 150 := by
    rw [hr4b .x19 (by decide), hr4a .x19 (by decide), h419]
  obtain ⟨t4c, hs4c, hpc4c, hm4c, hr4c⟩ := step_sb codeAt_us 55 0x00a48023#32 (rs1 := .x9) (rs2 := .x10) (off := 0#12)
    rfl rfl t4b hpc4b (by
      rw [ht4bx9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse4b : t4b.getReg .x9 + signExtend12 0#12 = hidigA 12 := by
    rw [ht4bx9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hfr4c := hfr4b.step hsp (c := []) (by decide) (by decide) hr4c (fun a ha => by
    rw [hm4c, hse4b]; exact hidig_store_frame (by omega) _ _ a (by
      have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
  have hst5a := symRun_reloc usS56 usI56 (CodeAt.sub codeAt_us 56 3 (by decide)) t4c hpc4c trivial
  set t5a := usS56.res.st.toState t4c (usS56.res.pc.eval t4c + (pcU 56 - 0x1000#64)) with ht5a
  have hr5a : RegsPreserved [.x5, .x9] t4c t5a := SymState.regsPreserved usP56 t4c _
  have hm5a : ∀ a, t5a.getMem a = t4c.getMem a := SymState.memEq_of_nil usM56 t4c _
  have hpc5a : t5a.pc = pcU 59 := by
    have h19c : t4c.getReg .x19 = BitVec.ofNat 64 150 := by rw [hr4c .x19 (by simp), ht4b19]
    simp only [ht5a, SymState.toState_pc, usS56.res, E.eval, CmpOp.eval, h19c]
    decide
  have hfr5a := hfr4c.step hsp (c := [.x5, .x9]) (by decide) (by decide) hr5a (fun a _ => hm5a a)
  have hst5 := symRun_reloc usS59 usI59 (CodeAt.sub codeAt_us 59 6 (by decide)) t5a hpc5a trivial
  set t5 := usS59.res.st.toState t5a (usS59.res.pc.eval t5a + (pcU 59 - 0x1000#64)) with ht5
  have hr5 : RegsPreserved [.x18, .x19, .x20, .x21] t5a t5 := SymState.regsPreserved usP59 t5a _
  have hm5 : ∀ a, t5.getMem a = t5a.getMem a := SymState.memEq_of_nil usM59 t5a _
  have hpc5 : t5.pc = pcU 41 := by simp only [ht5, SymState.toState_pc, usS59.res, E.eval]; decide
  obtain ⟨hq4, hrm4⟩ := FracCodec.divModLimbs32_spec (by norm_num : 0 < 150) ls4
  have hinv5 : ChunkInv s0 V 69 13 5 33 (CTRP * 150 ^ 13) 0 t5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, by rw [FracCodec.length_divModLimbs32, hlen4],
      (FracCodec.divModLimbs32_ok (by norm_num) (by norm_num) hok4).1,
      LimbsAt.of_getMem hla4b (fun a h1 h2 => by
        rw [hm5, hm5a, hm4c, hse4b, hidig_store_frame (by omega) _ _ a (Or.inl (by omega))]), ?_⟩, ?_, ?_,
      hfr5a.step hsp (c := [.x18, .x19, .x20, .x21]) (by decide) (by decide) hr5 (fun a _ => hm5 a)⟩
    · rw [hr5 .x9 (by decide)]
      simp only [ht5a, SymState.toState_getReg, usS56.res, RegFile.get, E.eval, BinOp.eval,
        hr4c .x9 (by decide), ht4bx9, hidigA, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    · simp only [ht5, SymState.toState_getReg, usS59.res, RegFile.get, E.eval] <;> try rfl
    · simp only [ht5, SymState.toState_getReg, usS59.res, RegFile.get, E.eval] <;> try rfl
    · simp only [ht5, SymState.toState_getReg, usS59.res, RegFile.get, E.eval] <;> try rfl
    · simp only [ht5, SymState.toState_getReg, usS59.res, RegFile.get, E.eval] <;> try rfl
    · rw [hq4, hval4, Nat.div_div_eq_div_mul, Nat.mul_assoc]; simp [show 150 ^ 12 * 150 = 150 ^ 13 by ring]
    · intro j hj
      rw [getByte_congr hm5, getByte_congr hm5a, getByte_congr hm4c, hse4b]
      by_cases hj12 : j = 12
      · subst hj12
        rw [getByte_setByte_eq, ha4b, hrm4, hval4,
          bv_truncate8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by positivity)) (by norm_num)),
          hdig_g0 V (by norm_num)]
      · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hj12)]
        unfold MachineState.getByte
        rw [hm4b _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
        have := hhd4 j (by omega); unfold MachineState.getByte at this; rw [← this, hm4a]
    · intro l hl
      rw [hm5, hm5a, hm4c, hse4b, hidig_store_frame (by omega) _ _ _ (Or.inl (by rw [ctrW_toNat hl]; omega)),
        hm4b _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm4a]
      exact hct4 l hl
  obtain ⟨t6, hs6, hpc6, ⟨h69, _, h619, _, _, ⟨ls6, hlen6, hok6, hla6, hval6⟩, hhd6, hct6, hfr6⟩⟩ :=
    us_chunk_loop s0 hsp V 69 13 5 33 (CTRP * 150 ^ 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun k _ m hm => hdig_chunk1 V k m hm) 33 0 rfl (by norm_num) t5 hpc5 hinv5
  -- leftover digit 178 (`divmod 69` -> `HIDIG[178]`)
  have hst6a := symRun_reloc usS53 usI53 (CodeAt.sub codeAt_us 53 1 (by decide)) t6 hpc6 trivial
  set t6a := usS53.res.st.toState t6 (usS53.res.pc.eval t6 + (pcU 53 - 0x1000#64)) with ht6a
  have hr6a : RegsPreserved [.x10] t6 t6a := SymState.regsPreserved usP53 t6 _
  have hm6a : ∀ a, t6a.getMem a = t6.getMem a := SymState.memEq_of_nil usM53 t6 _
  have hpc6a : t6a.pc = pcU 54 := by simp only [ht6a, SymState.toState_pc, usS53.res, E.eval]; decide
  have ht6a10 : t6a.getReg .x10 = BitVec.ofNat 64 69 := by
    simp only [ht6a, SymState.toState_getReg, usS53.res, RegFile.get, E.eval, h619]
  have hfr6a := hfr6.step hsp (c := [.x10]) (by decide) (by decide) hr6a (fun a _ => hm6a a)
  obtain ⟨t6b, hs6b, hpc6b, hla6b, ha6b, hr6b, hm6b, hfr6b⟩ := us_call_divmod s0 hsp 54 0xeedff0ef#32 0x1ffeec#21
    rfl rfl (by decide) (by norm_num) t6a hpc6a hfr6a 69 (by norm_num) (by norm_num) ls6 hlen6 hok6
    (fun i hi => by rw [getWord32_congr hm6a]; exact hla6 i hi) ht6a10
  have ht6bx9 : t6b.getReg .x9 = hidigA 178 := by
    rw [hr6b .x9 (by decide), hr6a .x9 (by decide), h69]; unfold hidigA; congr 1
  have ht6b19 : t6b.getReg .x19 = BitVec.ofNat 64 69 := by
    rw [hr6b .x19 (by decide), hr6a .x19 (by decide), h619]
  obtain ⟨t6c, hs6c, hpc6c, hm6c, hr6c⟩ := step_sb codeAt_us 55 0x00a48023#32 (rs1 := .x9) (rs2 := .x10) (off := 0#12)
    rfl rfl t6b hpc6b (by
      rw [ht6bx9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega) (by omega))
  have hse6b : t6b.getReg .x9 + signExtend12 0#12 = hidigA 178 := by
    rw [ht6bx9, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hfr6c := hfr6b.step hsp (c := []) (by decide) (by decide) hr6c (fun a ha => by
    rw [hm6c, hse6b]; exact hidig_store_frame (by omega) _ _ a (by
      have := ha (0x4800, 0x49b8) (by simp [usRegions]); dsimp only at this; omega))
  have hst7 := symRun_reloc usS56 usI56 (CodeAt.sub codeAt_us 56 3 (by decide)) t6c hpc6c trivial
  set v := usS56.res.st.toState t6c (usS56.res.pc.eval t6c + (pcU 56 - 0x1000#64)) with hv
  have hr7 : RegsPreserved [.x5, .x9] t6c v := SymState.regsPreserved usP56 t6c _
  have hm7 : ∀ a, v.getMem a = t6c.getMem a := SymState.memEq_of_nil usM56 t6c _
  have hpc7 : v.pc = pcU 65 := by
    have h19c : t6c.getReg .x19 = BitVec.ofNat 64 69 := by rw [hr6c .x19 (by simp), ht6b19]
    simp only [hv, SymState.toState_pc, usS56.res, E.eval, CmpOp.eval, h19c]
    decide
  obtain ⟨hq6, hrm6⟩ := FracCodec.divModLimbs32_spec (by norm_num : 0 < 69) ls6
  refine ⟨v, Steps.of_eq (hst3.trans hs4 |>.trans hst4a |>.trans hs4b |>.trans hs4c |>.trans hst5a |>.trans hst5 |>.trans
    hs6 |>.trans hst6a |>.trans hs6b |>.trans hs6c |>.trans hst7) rfl rfl, hpc7,
    ⟨_, by rw [FracCodec.length_divModLimbs32, hlen6],
      (FracCodec.divModLimbs32_ok (by norm_num) (by norm_num) hok6).1,
      LimbsAt.of_getMem hla6b (fun a h1 h2 => by
        rw [hm7, hm6c, hse6b, hidig_store_frame (by omega) _ _ a (Or.inl (by omega))]), ?_⟩,
    ?_, ?_, hfr6c.step hsp (c := [.x5, .x9]) (by decide) (by decide) hr7 (fun a _ => hm7 a)⟩
  · rw [hq6, hval6, smallRadices_prod, hiProd_179, Nat.div_div_eq_div_mul, Nat.mul_assoc, Nat.mul_assoc,
      show 69 ^ (5 * 33) * 69 = 69 ^ 166 by ring]
  · intro j hj
    rw [getByte_congr hm7, getByte_congr hm6c, hse6b]
    by_cases hj178 : j = 178
    · subst hj178
      rw [getByte_setByte_eq, ha6b, hrm6, hval6,
        bv_truncate8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by positivity)) (by norm_num)),
        hdig_g1 V (by norm_num)]
    · rw [getByte_setByte_ne _ _ _ _ (hidigA_ne (by omega) (by omega) hj178)]
      unfold MachineState.getByte
      rw [hm6b _ (Or.inr (by rw [alignToDword_toNat, hidigA_toNat (by omega)]; omega))]
      have := hhd6 j (by omega); unfold MachineState.getByte at this; rw [← this, hm6a]
  · intro l hl
    rw [hm7, hm6c, hse6b, hidig_store_frame (by omega) _ _ _ (Or.inl (by rw [ctrW_toNat hl]; omega)),
      hm6b _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hm6a]
    exact hct6 l hl

/-! ### Phase 4: zero final quotient (`190` steps) -/

def ZqInv (s0 base : MachineState) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k) ∧ u.getReg .x6 = BitVec.ofNat 64 (37 - k) ∧
  (u.getReg .x7 = 0#64 ↔ ∀ i < k, ls.getD i 0 = 0) ∧ (∀ a, u.getMem a = base.getMem a) ∧ UsFrame s0 u

theorem us_zq_iter (s0 base : MachineState) (hsp : SpOK (s0.getReg .x2)) (ls : List Nat) (hla : LimbsAt base ls)
    (k : Nat) (hk : k < 37) (u : MachineState) (hpc : u.pc = pcU 69) (hinv : ZqInv s0 base ls k u) :
    ∃ v, Steps verifyImage u 5 5 v ∧ v.pc = (if k + 1 = 37 then pcU 74 else pcU 69) ∧
      ZqInv s0 base ls (k + 1) v ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v := by
  obtain ⟨h5, h6, h7, hmb, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, hx28, hr1, hm1⟩ := step_lwu codeAt_us 69 0x0002ee03#32 (rd := .x28) (rs := .x5) rfl rfl
    (by decide) u hpc (by rw [h5]; exact limbA_valid (i := k) (by omega))
  have hst2 := symRun_reloc usS70 usI70 (CodeAt.sub codeAt_us 70 4 (by decide)) u1 hpc1 trivial
  set v := usS70.res.st.toState u1 (usS70.res.pc.eval u1 + (pcU 70 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x6, .x7] u1 v := SymState.regsPreserved usP70 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM70 u1 _
  have hk1bv : BitVec.ofNat 64 (37 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (37 - (k + 1)) := by
    rw [show 37 - k = (37 - (k + 1)) + 1 by omega, bv_ofNat_add_neg1 (by omega)]
  have hlimb : (u.getWord32 (limbA k)).toNat = ls.getD k 0 := by
    rw [getWord32_congr hmb]; exact hla k (by unfold N_LIMBS; omega)
  refine ⟨v, Steps.of_eq (hs1.trans hst2) rfl rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, RegsPreserved.sigCat hr1 hr2 |>.mono
    (by decide)⟩
  · simp only [hv, SymState.toState_pc, usS70.res, E.eval, CmpOp.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
    by_cases h0 : k + 1 = 37
    · rw [if_pos h0, show 37 - (k + 1) = 0 by omega]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    · have hne : BitVec.ofNat 64 (37 - (k + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]; decide
  · simp only [hv, SymState.toState_getReg, usS70.res, RegFile.get, E.eval, BinOp.eval, hr1 .x5 (by decide), h5]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 0x4800 + 4 * k + 4 = 0x4800 + 4 * (k + 1) by ring]
  · simp only [hv, SymState.toState_getReg, usS70.res, RegFile.get, E.eval, BinOp.eval, hr1 .x6 (by decide), h6, hk1bv]
  · simp only [hv, SymState.toState_getReg, usS70.res, RegFile.get, E.eval, BinOp.eval, hr1 .x7 (by decide), hx28]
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
    ∀ m k, k + m = 37 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 69 → ZqInv s0 base ls k u →
      ∃ v, Steps verifyImage u (5 * m) (5 * m) v ∧ v.pc = pcU 74 ∧ ZqInv s0 base ls 37 v ∧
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
    (u : MachineState) (hpc : u.pc = pcU 65) (hla : LimbsAt u ls) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 190 190 v ∧ v.pc = (if FracCodec.ofLimbs ls = 0 then pcU 75 else pcU 115) ∧
      (∀ a, v.getMem a = u.getMem a) ∧ RegsPreserved [.x5, .x6, .x7, .x28] u v ∧ UsFrame s0 v := by
  have hst0 := symRun_reloc usS65 usI65 (CodeAt.sub codeAt_us 65 4 (by decide)) u hpc trivial
  set u0 := usS65.res.st.toState u (usS65.res.pc.eval u + (pcU 65 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x7] u u0 := SymState.regsPreserved usP65 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM65 u _
  have hu0pc : u0.pc = pcU 69 := by simp only [hu0, SymState.toState_pc, usS65.res, E.eval]; decide
  have hinv0 : ZqInv s0 u ls 0 u0 := by
    refine ⟨?_, ?_, ?_, hm0, hfr.step hsp (c := [.x5, .x6, .x7]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS65.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS65.res, RegFile.get, E.eval] <;> try rfl
    · have hx7 : u0.getReg .x7 = 0#64 := by
        simp only [hu0, SymState.toState_getReg, usS65.res, RegFile.get, E.eval] <;> try rfl
      rw [hx7]; exact ⟨fun _ i hi => by omega, fun _ => rfl⟩
  obtain ⟨u1, hs1, hpc1, ⟨_, _, h7, hmb, hfr1⟩, hr1⟩ := us_zq_loop s0 u hsp ls hla 37 0 rfl (by norm_num) u0 hu0pc hinv0
  have hst2 := symRun_reloc usS74 usI74 (CodeAt.sub codeAt_us 74 1 (by decide)) u1 hpc1 trivial
  set v := usS74.res.st.toState u1 (usS74.res.pc.eval u1 + (pcU 74 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [] u1 v := SymState.regsPreserved usP74 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM74 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, fun a => (hm2 a).trans (hmb a),
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide),
    hfr1.step hsp (c := []) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  have hz : FracCodec.ofLimbs ls = 0 ↔ u1.getReg .x7 = 0#64 := by
    rw [ofLimbs_eq_zero_iff, h7, hlen]; rfl
  by_cases h0 : FracCodec.ofLimbs ls = 0
  · have hx : u1.getReg .x7 = 0#64 := hz.mp h0
    simp only [hv, SymState.toState_pc, usS74.res, E.eval, CmpOp.eval, hx, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, if_pos h0]; decide
  · have hne : u1.getReg .x7 ≠ 0#64 := fun h => h0 (hz.mpr h)
    simp only [hv, SymState.toState_pc, usS74.res, E.eval, CmpOp.eval, bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
    decide

/-! ### Phase 5: the `179`-node wire walk (`5 + 178 × 64 + 53` steps) -/

/-- Wire node `i` rebuilt from the signature bits and the decoded hi digits (`R` = node `13` is raw; node `179` is
    the `105`-bit gate-carry slot, its wire value). -/
def wireNode (sig : Bytes S_BYTES) (V i : Nat) : Node :=
  if i < 13 then slotOfParts (sig.extractLsb' (wirePos i) 121) (hdig V i)
  else if i = 13 then (sig.extractLsb' 2756 97).setWidth 129
  else if i < 139 then chainOfParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1))
  else if i < 179 then merkleOfParts (sig.extractLsb' (wirePos i) 121) (hdig V (i - 1))
  else ofParts (sig.extractLsb' (wirePos i) 105) (hdig V (i - 1))

def WalkInv (s0 : MachineState) (sig : Bytes S_BYTES) (V i : Nat) (u : MachineState) : Prop :=
  u.getReg .x9 = BitVec.ofNat 64 i ∧ u.getReg .x18 = BitVec.ofNat 64 (wirePos i) ∧
  u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i) ∧ u.getReg .x20 = BitVec.ofNat 64 179 ∧
  HidigAt u V 179 ∧ CtrsAt u V ∧ (∀ k < i, NarrAt u k (wireNode sig V k)) ∧ UsFrame s0 u

/-- Registers the walk prefix may clobber. -/
def walkClobPre : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29]

theorem us_walk_pre (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcU 80)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = (if i = 13 then pcU 103 else pcU 86) ∧
      v.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos i) 64) ∧
      RegsPreserved walkClobPre u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hp1 := wirePos_succ (by omega : i < 180)
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hw := wireW_ge i
  have hst0 := symRun_reloc usS80 usI80 (CodeAt.sub codeAt_us 80 2 (by decide)) u hpc trivial
  set u0 := usS80.res.st.toState u (usS80.res.pc.eval u + (pcU 80 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP80 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM80 u _
  have hu0pc : u0.pc = pcU 82 := by simp only [hu0, SymState.toState_pc, usS80.res, E.eval]; decide
  have hu0a0 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i) := by
    simp only [hu0, SymState.toState_getReg, usS80.res, RegFile.get, E.eval, h18]
  have hu0a1 : u0.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hu0, SymState.toState_getReg, usS80.res, RegFile.get, E.eval] <;> try rfl
  have hfr0 := hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 82 0xe41ff0ef#32 0x1ffe40#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc hfr0 (wirePos i) 64 (by norm_num) le_rfl (by omega) hu0a0 hu0a1
  have hst2 := symRun_reloc usS83 usI83 (CodeAt.sub codeAt_us 83 3 (by decide)) u1 hpc1 trivial
  set v := usS83.res.st.toState u1 (usS83.res.pc.eval u1 + (pcU 83 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x5, .x14] u1 v := SymState.regsPreserved usP83 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM83 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_,
    (((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide)), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step hsp (c := [.x5, .x14]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS83.res, E.eval, CmpOp.eval, hu1x9]
    by_cases h : i = 13
    · subst h; decide
    · have hne : BitVec.ofNat 64 i ≠ 13#64 := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, if_neg h]; decide
  · simp only [hv, SymState.toState_getReg, usS83.res, RegFile.get, E.eval, hx12]

/-- Registers the `R` section may clobber. -/
def walkClobR : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x28, .x29]

theorem us_walk_r (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (u : MachineState) (hpc : u.pc = pcU 103)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos 13)) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 21 21 v ∧ v.pc = pcU 109 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos 13 + 64) 33) ∧ v.getReg .x16 = 0#64 ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (13 + 1)) ∧
      RegsPreserved walkClobR u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hw13 : wirePos 13 = 2756 := rfl
  have hst0 := symRun_reloc usS103 usI103 (CodeAt.sub codeAt_us 103 2 (by decide)) u hpc trivial
  set u0 := usS103.res.st.toState u (usS103.res.pc.eval u + (pcU 103 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10, .x11] u u0 := SymState.regsPreserved usP103 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM103 u _
  have hu0pc : u0.pc = pcU 105 := by simp only [hu0, SymState.toState_pc, usS103.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 105 0xde5ff0ef#32 0x1ffde4#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr0 (fun a _ => hm0 a)) (wirePos 13 + 64) 33
    (by norm_num) (by norm_num) (by omega)
    (by simp only [hu0, SymState.toState_getReg, usS103.res, RegFile.get, E.eval, BinOp.eval, h18]
        rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add])
    (by simp only [hu0, SymState.toState_getReg, usS103.res, RegFile.get, E.eval] <;> try rfl)
  have hu1x18 : u1.getReg .x18 = BitVec.ofNat 64 (wirePos 13) := by
    rw [hr1 .x18 (by decide), hr0 .x18 (by decide), h18]
  have hst2 := symRun_reloc usS106 usI106 (CodeAt.sub codeAt_us 106 3 (by decide)) u1 hpc1 trivial
  set v := usS106.res.st.toState u1 (usS106.res.pc.eval u1 + (pcU 106 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x15, .x16, .x18] u1 v := SymState.regsPreserved usP106 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM106 u1 _
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_,
    ((RegsPreserved.sigCat hr0 hr1).sigCat hr2).mono (by decide), fun a => ((hm2 a).trans (hm1 a)).trans (hm0 a),
    hfr1.step hsp (c := [.x15, .x16, .x18]) (by decide) (by decide) hr2 (fun a _ => hm2 a)⟩
  · simp only [hv, SymState.toState_pc, usS106.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS106.res, RegFile.get, E.eval, hx12]
  · simp only [hv, SymState.toState_getReg, usS106.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl
  · simp only [hv, SymState.toState_getReg, usS106.res, RegFile.get, E.eval, BinOp.eval, hu1x18]
    rw [show (97#64 : Word) = BitVec.ofNat 64 97 from rfl, bv_ofNat_add, show wirePos 13 + 97 = wirePos (13 + 1) from rfl]

/-- Registers the FRAC-node middle section may clobber (`a4`, `s1`, `s4` are kept). -/
def walkClobMid : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x15, .x16, .x18, .x19, .x21, .x28, .x29]

theorem us_walk_lo (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 179) (hR : i ≠ 13) (u : MachineState) (hpc : u.pc = pcU 86)
    (h9 : u.getReg .x9 = BitVec.ofNat 64 i) (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos i))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount i)) (hhd : HidigAt u V 179) (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 32 32 v ∧ v.pc = pcU 109 ∧
      v.getReg .x15 = BitVec.ofNat 64 (sigWin sig (wirePos i + 64) (wireNb i)) |||
        (BitVec.ofNat 64 (hdig V (hcount i)) <<< wireNb i) ∧
      v.getReg .x16 = BitVec.ofNat 64 (hdig V (hcount i)) >>> (64 - wireNb i) ∧
      v.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)) ∧
      v.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1)) ∧
      RegsPreserved walkClobMid u v ∧ (∀ a, v.getMem a = u.getMem a) ∧ UsFrame s0 v := by
  have hnb := wireNb_cases i
  have hw : wirePos (i + 1) = wirePos i + wireNb i + 64 := by
    rw [wirePos_succ (by omega), wireW_of_ne hR (by omega)]; omega
  have hp2 := wirePos_le (i := i + 1) (by omega)
  have hhc : hcount i < 179 := by unfold hcount; split_ifs <;> omega
  have hst0 := symRun_reloc usS86 usI86 (CodeAt.sub codeAt_us 86 6 (by decide)) u hpc trivial
  set u0 := usS86.res.st.toState u (usS86.res.pc.eval u + (pcU 86 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10, .x11, .x21] u u0 := SymState.regsPreserved usP86 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM86 u _
  have hu0pc : u0.pc = pcU 92 := by simp only [hu0, SymState.toState_pc, usS86.res, E.eval]; decide
  have hu0x21 : u0.getReg .x21 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS86.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega)
  have hu0x11 : u0.getReg .x11 = BitVec.ofNat 64 (wireNb i) := by
    simp only [hu0, SymState.toState_getReg, usS86.res, RegFile.get, E.eval, h9]; exact kindNb_eval i (by omega)
  have hu0x10 : u0.getReg .x10 = BitVec.ofNat 64 (wirePos i + 64) := by
    simp only [hu0, SymState.toState_getReg, usS86.res, RegFile.get, E.eval, BinOp.eval, h18]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
  obtain ⟨u1, hs1, hpc1, hx12, hr1, hm1, hfr1⟩ := us_call_getbits s0 hsp sig hsig 92 0xe19ff0ef#32 0x1ffe18#21
    rfl rfl (by decide) (by norm_num) u0 hu0pc
    (hfr.step hsp (c := [.x5, .x6, .x10, .x11, .x21]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    (wirePos i + 64) (wireNb i) (by omega) (by omega) (by omega) hu0x10 hu0x11
  have hu1x19 : u1.getReg .x19 = hidigA (hcount i) := by rw [hr1 .x19 (by decide), hr0 .x19 (by decide), h19]; rfl
  obtain ⟨u2, hs2, hpc2, hx5, hr2, hm2⟩ := step_lbu codeAt_us 93 0x0009c283#32 (rd := .x5) (rs := .x19) rfl rfl
    (by decide) u1 hpc1 (by
      rw [hu1x19]; exact accessValid_of_nat _ 1 (by rw [hidigA_toNat (by omega)]; unfold MEMORY_BYTES; omega)
        (by omega))
  have hd : u2.getReg .x5 = BitVec.ofNat 64 (hdig V (hcount i)) := by
    rw [hx5, hu1x19]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
      bv_ofNat_toNat_of_lt (lt_trans (hdig_lt150 _ _) (by norm_num)), getByte_congr hm1, getByte_congr hm0]
    exact hhd (hcount i) hhc
  have hst3 := symRun_reloc usS94 usI94 (CodeAt.sub codeAt_us 94 9 (by decide)) u2 hpc2 trivial
  set v := usS94.res.st.toState u2 (usS94.res.pc.eval u2 + (pcU 94 - 0x1000#64)) with hv
  have hr3 : RegsPreserved [.x6, .x7, .x15, .x16, .x18, .x19] u2 v := SymState.regsPreserved usP94 u2 _
  have hm3 : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil usM94 u2 _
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
  · simp only [hv, SymState.toState_pc, usS94.res, E.eval]; decide
  · simp only [hv, SymState.toState_getReg, usS94.res, RegFile.get, E.eval, BinOp.eval, hu2x12, hd, hu2x21, hsh]
  · simp only [hv, SymState.toState_getReg, usS94.res, RegFile.get, E.eval, BinOp.eval, hd, hu2x21, hsub, hsh2]
  · simp only [hv, SymState.toState_getReg, usS94.res, RegFile.get, E.eval, BinOp.eval, hu2x21]
    rw [hr2 .x18 (by decide), hr1 .x18 (by decide), hr0 .x18 (by decide), h18, bv_ofNat_add,
      show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add, hw]
  · simp only [hv, SymState.toState_getReg, usS94.res, RegFile.get, E.eval, BinOp.eval]
    rw [hr2 .x19 (by decide), hr1 .x19 (by decide), hr0 .x19 (by decide), h19,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hcount_succ hR, Nat.add_assoc]

theorem us_walk_join (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (V i : Nat)
    (hi : i < 179) (u : MachineState) (hpc : u.pc = pcU 109) (h9 : u.getReg .x9 = BitVec.ofNat 64 i)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (wirePos (i + 1)))
    (h19 : u.getReg .x19 = BitVec.ofNat 64 (0x4900 + hcount (i + 1))) (h20 : u.getReg .x20 = BitVec.ofNat 64 179)
    (hhd : HidigAt u V 179) (hct : CtrsAt u V) (hn : ∀ k < i, NarrAt u k (wireNode sig V k)) (hfr : UsFrame s0 u)
    (h14 : u.getReg .x14 = nodeLo0 (wireNode sig V i)) (h15 : u.getReg .x15 = nodeLo1 (wireNode sig V i))
    (h16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (wireNode sig V i))) :
    ∃ v, Steps verifyImage u 11 11 v ∧ v.pc = (if i + 1 < 179 then pcU 80 else pcU 113) ∧
      WalkInv s0 sig V (i + 1) v := by
  have hst0 := symRun_reloc usS109 usI109 (CodeAt.sub codeAt_us 109 1 (by decide)) u hpc trivial
  set u0 := usS109.res.st.toState u (usS109.res.pc.eval u + (pcU 109 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x10] u u0 := SymState.regsPreserved usP109 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM109 u _
  have hu0pc : u0.pc = pcU 110 := by simp only [hu0, SymState.toState_pc, usS109.res, E.eval]; decide
  obtain ⟨u1, hs1, hpc1, hnar, hoth, hr1, hm1, hfr1⟩ := us_call_wsn s0 hsp 110 0xbb1ff0ef#32 0x1ffbb0#21 rfl rfl
    (by decide) (by norm_num) u0 hu0pc (hfr.step hsp (c := [.x10]) (by decide) (by decide) hr0 (fun a _ => hm0 a))
    i (by unfold N_NARR; omega)
    (by simp only [hu0, SymState.toState_getReg, usS109.res, RegFile.get, E.eval, h9]) (wireNode sig V i)
    (by rw [hr0 .x14 (by decide), h14]) (by rw [hr0 .x15 (by decide), h15]) (by rw [hr0 .x16 (by decide), h16])
  have hst2 := symRun_reloc usS111 usI111 (CodeAt.sub codeAt_us 111 2 (by decide)) u1 hpc1 trivial
  set v := usS111.res.st.toState u1 (usS111.res.pc.eval u1 + (pcU 111 - 0x1000#64)) with hv
  have hr2 : RegsPreserved [.x9] u1 v := SymState.regsPreserved usP111 u1 _
  have hm2 : ∀ a, v.getMem a = u1.getMem a := SymState.memEq_of_nil usM111 u1 _
  have hu1x9 : u1.getReg .x9 = BitVec.ofNat 64 i := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), h9]
  have hu1x20 : u1.getReg .x20 = BitVec.ofNat 64 179 := by rw [hr1 .x20 (by decide), hr0 .x20 (by decide), h20]
  have hfar : ∀ a : Word, (a.toNat < 0x3000 ∨ 0x4680 ≤ a.toNat) → v.getMem a = u.getMem a := by
    intro a ha; rw [hm2, hm1 a (by omega), hm0]
  refine ⟨v, Steps.of_eq ((hst0.trans hs1).trans hst2) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv, SymState.toState_pc, usS111.res, E.eval, CmpOp.eval, BinOp.eval, hu1x9, hu1x20]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_slt (by omega) (by norm_num)]
    by_cases h : i + 1 < 179
    · simp only [h, decide_true, ↓reduceIte]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [hv, SymState.toState_getReg, usS111.res, RegFile.get, E.eval, BinOp.eval, hu1x9]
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
def wcost (i : Nat) : Nat := if i = 13 then 53 else 64

theorem us_walk_iter (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V i : Nat) (hi : i < 179) (u : MachineState) (hpc : u.pc = pcU 80)
    (hinv : WalkInv s0 sig V i u) :
    ∃ v, Steps verifyImage u (wcost i) (wcost i) v ∧ v.pc = (if i + 1 < 179 then pcU 80 else pcU 113) ∧
      WalkInv s0 sig V (i + 1) v := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  obtain ⟨u1, hs1, hpc1, h14, hr1, hm1, hfr1⟩ := us_walk_pre s0 hsp sig hsig i hi u hpc h9 h18 hfr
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
    obtain ⟨v, hs3, hpc3, hinv⟩ := us_walk_join s0 hsp sig V 13 hi u2 hpc2
      (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), h9]) h18'
      (by rw [hr2 .x19 (by decide), hr1 .x19 (by decide), h19, show hcount (13 + 1) = hcount 13 from rfl])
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
      by_cases h13 : i < 13
      · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 121) (hdig V i) := by
          unfold wireNode; rw [if_pos h13]
        have hnb : wireNb i = 57 := by unfold wireNb; rw [if_pos (by omega)]
        have hc : hcount i = i := by unfold hcount; rw [if_pos (by omega)]
        obtain ⟨r0, r1, r2⟩ := node121_regs sig (wirePos i) (hdig V i) (lt_trans (hdig_lt150 _ _) (by norm_num))
        rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
      · by_cases h139 : i < 139
        · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 122) (hdig V (i - 1)) := by
            unfold wireNode; rw [if_neg h13, if_neg hR, if_pos h139]
          have hnb : wireNb i = 58 := by unfold wireNb; rw [if_neg (by omega), if_pos h139]
          have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
          have hd : hdig V (i - 1) < 128 := by
            have := hdig_lt V (i - 1); unfold hiRad at this; rw [if_neg (by omega)] at this; omega
          obtain ⟨r0, r1, r2⟩ := node122_regs sig (wirePos i) (hdig V (i - 1)) hd
          rw [hnode, r0, r1, r2, hr2 .x14 (by decide), h14, h15, h16, hnb, hc]; exact ⟨rfl, rfl, rfl⟩
        · have hnode : wireNode sig V i = ofParts (sig.extractLsb' (wirePos i) 121) (hdig V (i - 1)) := by
            unfold wireNode; rw [if_neg h13, if_neg hR, if_neg h139, if_pos hi]
          have hnb : wireNb i = 57 := by unfold wireNb; rw [if_neg (by omega), if_neg h139]
          have hc : hcount i = i - 1 := by unfold hcount; rw [if_neg (by omega)]
          obtain ⟨r0, r1, r2⟩ := node121_regs sig (wirePos i) (hdig V (i - 1)) (lt_trans (hdig_lt150 _ _) (by norm_num))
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
    ∀ m i, i + m = 179 → 1 ≤ m → ∀ u : MachineState, u.pc = pcU 80 → WalkInv s0 sig V i u →
      ∃ v, Steps verifyImage u (wsum i m) (wsum i m) v ∧ v.pc = pcU 113 ∧ WalkInv s0 sig V 179 v := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i him _ u hpc hinv
    obtain ⟨w1, hs1, hpc1, hinv1⟩ := us_walk_iter s0 hsp sig hsig V i (by omega) u hpc hinv
    by_cases hm0 : m = 0
    · subst hm0
      have hk : i + 1 = 179 := by omega
      rw [if_neg (by omega)] at hpc1; rw [hk] at hinv1
      exact ⟨w1, by simpa [wsum] using hs1, hpc1, hinv1⟩
    · rw [if_pos (by omega)] at hpc1
      obtain ⟨w2, hs2, hpc2, hinv2⟩ := ih (i + 1) (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, hs1.trans hs2, hpc2, hinv2⟩

set_option maxRecDepth 100000 in
theorem wsum_walk : wsum 0 179 = 11445 := by decide +kernel

theorem us_walk (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES) (hsig : SigBitsAt s0 sig)
    (V : Nat) (u : MachineState) (hpc : u.pc = pcU 75) (hhd : HidigAt u V 179) (hct : CtrsAt u V)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 11450 11450 v ∧ v.pc = pcU 113 ∧ WalkInv s0 sig V 179 v := by
  have hst0 := symRun_reloc usS75 usI75 (CodeAt.sub codeAt_us 75 5 (by decide)) u hpc trivial
  set u0 := usS75.res.st.toState u (usS75.res.pc.eval u + (pcU 75 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x9, .x18, .x19, .x20] u u0 := SymState.regsPreserved usP75 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM75 u _
  have hu0pc : u0.pc = pcU 80 := by simp only [hu0, SymState.toState_pc, usS75.res, E.eval]; decide
  have hinv0 : WalkInv s0 sig V 0 u0 := by
    refine ⟨?_, ?_, ?_, ?_, fun j hj => by unfold MachineState.getByte; rw [hm0]; exact hhd j hj,
      fun l hl => by rw [hm0]; exact hct l hl, fun k hk => by omega,
      hfr.step hsp (c := [.x9, .x18, .x19, .x20]) (by decide) (by decide) hr0 (fun a _ => hm0 a)⟩
    · simp only [hu0, SymState.toState_getReg, usS75.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS75.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS75.res, RegFile.get, E.eval] <;> try rfl
    · simp only [hu0, SymState.toState_getReg, usS75.res, RegFile.get, E.eval] <;> try rfl
  obtain ⟨v, hs1, hpc1, hinv1⟩ :=
    us_walk_loop s0 hsp sig hsig V 179 0 rfl (by norm_num) u0 hu0pc hinv0
  rw [wsum_walk] at hs1
  exact ⟨v, Steps.of_eq (hst0.trans hs1) rfl rfl, hpc1, hinv1⟩

/-! ### Epilogues -/

theorem spU_add16 (s0 : MachineState) : spU s0 + 16#64 = s0.getReg .x2 := by
  unfold spU; rw [BitVec.add_assoc, show (0xfffffffffffffff0#64 : Word) + 16#64 = 0#64 by decide, BitVec.add_zero]

/-- Registers `unpack_sig` clobbers (as seen by its caller; `ra`, `sp` are restored). -/
def unpackSigClob : List Reg :=
  [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x18, .x19, .x20, .x21, .x28, .x29]

theorem us_epi (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hfr : UsFrame s0 u)
    {start len : Nat} {fuel : Nat} {r : Result} (hrun : symRun {} ((usLit.drop start).take len) 0x1000#64 fuel = some r)
    (hind : allPcIndep ((usLit.drop start).take len) = true) (hlen : start + len ≤ usLit.length)
    (hpc : u.pc = pcU start) (hpcr : r.pc.eval u + (pcU start - 0x1000#64) = pcU 118)
    (hobl : r.obligs u ↔ accessValid (u.getReg .x2) 8 = true)
    (hx1 : (r.st.toState u (pcU 118)).getReg .x1 = u.getMem (u.getReg .x2))
    (hx2 : (r.st.toState u (pcU 118)).getReg .x2 = u.getReg .x2 + 16#64)
    (hpres : regFilePreserved [.x1, .x2, .x10] r.st.regs = true) (hmem : r.st.mem = []) :
    ∃ v, Steps verifyImage u (r.steps + 1) (r.cycles + 1) v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      v.getReg .x10 = (r.st.toState u (pcU 118)).getReg .x10 ∧ v.getReg .x1 = s0.getReg .x1 ∧
      v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have h16 := spU_toNat hsp
  have hspl := hsp.2.1
  have hspa := hsp.1
  have hsph := hsp.2.2
  have hob : r.obligs u := hobl.mpr (by
    rw [hfr.sp]; exact accessValid_of_nat _ 8 (by rw [h16]; omega) (by rw [h16]; omega))
  have hst := symRun_reloc hrun hind (CodeAt.sub codeAt_us start len hlen) u hpc hob
  rw [hpcr] at hst
  set w := r.st.toState u (pcU 118) with hw
  have hret := Steps.of_ret codeAt_us 118 rfl w (by rw [hw, SymState.toState_pc])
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

`unpack_sig` walks nodes `0..178` (`addi s4, zero, 179`); word `113` jumps to the appended `vf179` (`vfLit`,
verify words `991..1005` at `VR_PC_vf179`), which reads `48` bits at `wirePos 179` into `a4 = bits << 16`, then
`57` bits plus the hi digit `HIDIG[178]` into `a5` / `a6`, writes `NARR[179]` and returns through `us_ret` (word
`116`) with `a0 = 0`. So `NARR[179] = gcSplice w 0` for the decoded slot-`40` wire value `w`; `vgate` (verify word
`27`) ORs the carried `H_msg` gate bits in later. -/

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

/-- Steps of the accept tail: `j vf179` (`1`) + `vf179` (`52`) + epilogue (`3`). -/
def US_TAIL : Nat := 56

theorem wireNode_179 (sig : Bytes S_BYTES) (V : Nat) :
    wireNode sig V 179 = ofParts (sig.extractLsb' (wirePos 179) 105) (hdig V 178) := by
  unfold wireNode; rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]

set_option maxHeartbeats 1000000 in
/-- Accept tail from word `113` after the walk over nodes `0..178`: `vf179` writes
    `NARR[179] = gcSplice (wireNode sig V 179) 0`, then the epilogue returns `a0 = 0`. -/
theorem us_tail179 (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s0 sig) (V : Nat) (u : MachineState) (hpc : u.pc = pcU 113)
    (hinv : WalkInv s0 sig V 179 u) :
    ∃ t, Steps verifyImage u US_TAIL US_TAIL t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x1 = s0.getReg .x1 ∧ t.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 t ∧
      MemEqOutside (usMem (s0.getReg .x2)) s0 t ∧ CtrsAt t V ∧
      (∀ k < 179, NarrAt t k (wireNode sig V k)) ∧ NarrAt t 179 (gcSplice (wireNode sig V 179) 0) := by
  obtain ⟨h9, h18, h19, h20, hhd, hct, hn, hfr⟩ := hinv
  -- w113: `j vf179`
  have hst0 := symRun_reloc usS113 usI113 (CodeAt.sub codeAt_us 113 1 (by decide)) u hpc trivial
  set u0 := usS113.res.st.toState u (usS113.res.pc.eval u + (pcU 113 - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [] u u0 := SymState.regsPreserved usP113 u _
  have hm0 : ∀ a, u0.getMem a = u.getMem a := SymState.memEq_of_nil usM113 u _
  have hu0pc : u0.pc = pcV 0 := by simp only [hu0, SymState.toState_pc, usS113.res, E.eval]; decide
  have hfr0 := hfr.step hsp (c := []) (by decide) (by decide) hr0 (fun a _ => hm0 a)
  -- vf[0..1]: `a0 = s2`, `a1 = 48`
  have hst1 := symRun_reloc vfS0 vfI0 (CodeAt.sub codeAt_vf 0 2 (by decide)) u0 hu0pc trivial
  set u1 := vfS0.res.st.toState u0 (vfS0.res.pc.eval u0 + (pcV 0 - 0x1000#64)) with hu1
  have hr1 : RegsPreserved [.x10, .x11] u0 u1 := SymState.regsPreserved vfP0 u0 _
  have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil vfM0 u0 _
  have hu1pc : u1.pc = pcV 2 := by simp only [hu1, SymState.toState_pc, vfS0.res, E.eval]; decide
  have hfr1 := hfr0.step hsp (c := [.x10, .x11]) (by decide) (by decide) hr1 (fun a _ => hm1 a)
  have hu0x18 : u0.getReg .x18 = BitVec.ofNat 64 (wirePos 179) := (hr0 .x18 (by decide)).trans h18
  -- vf[2]: `get_bits(wirePos 179, 48)`
  obtain ⟨u2, hs2, hpc2, hx12a, hr2, hm2, hfr2⟩ := vf_call_getbits s0 hsp sig hsig 2 0xcd9ff0ef#32 0x1ffcd8#21
    rfl rfl (by decide) (by norm_num) u1 hu1pc hfr1 (wirePos 179) 48 (by norm_num) (by norm_num) (by decide)
    (by simp only [hu1, SymState.toState_getReg, vfS0.res, RegFile.get, E.eval, hu0x18])
    (by simp only [hu1, SymState.toState_getReg, vfS0.res, RegFile.get, E.eval] <;> try rfl)
  have hu2x18 : u2.getReg .x18 = BitVec.ofNat 64 (wirePos 179) :=
    (hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hu0x18)
  -- vf[3..5]: `a4 = a2 << 16`, `a0 = s2 + 48`, `a1 = 57`
  have hst3 := symRun_reloc vfS3 vfI3 (CodeAt.sub codeAt_vf 3 3 (by decide)) u2 hpc2 trivial
  set u3 := vfS3.res.st.toState u2 (vfS3.res.pc.eval u2 + (pcV 3 - 0x1000#64)) with hu3
  have hr3 : RegsPreserved [.x10, .x11, .x14] u2 u3 := SymState.regsPreserved vfP3 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil vfM3 u2 _
  have hu3pc : u3.pc = pcV 6 := by simp only [hu3, SymState.toState_pc, vfS3.res, E.eval]; decide
  have hfr3 := hfr2.step hsp (c := [.x10, .x11, .x14]) (by decide) (by decide) hr3 (fun a _ => hm3 a)
  have hu3x14 : u3.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos 179) 48) <<< 16 := by
    simp only [hu3, SymState.toState_getReg, vfS3.res, RegFile.get, E.eval, BinOp.eval, hx12a]
    rfl
  have hr03 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29] u0 u3 :=
    ((RegsPreserved.sigCat hr1 hr2).sigCat hr3).mono (by decide)
  -- vf[6]: `get_bits(wirePos 179 + 48, 57)`
  obtain ⟨u4, hs4, hpc4, hx12b, hr4, hm4, hfr4⟩ := vf_call_getbits s0 hsp sig hsig 6 0xcc9ff0ef#32 0x1ffcc8#21
    rfl rfl (by decide) (by norm_num) u3 hu3pc hfr3 (wirePos 179 + 48) 57 (by norm_num) (by norm_num) (by decide)
    (by simp only [hu3, SymState.toState_getReg, vfS3.res, RegFile.get, E.eval, BinOp.eval, hu2x18]
        rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add])
    (by simp only [hu3, SymState.toState_getReg, vfS3.res, RegFile.get, E.eval] <;> try rfl)
  have hr04 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x28, .x29] u0 u4 :=
    (hr03.sigCat hr4).mono (by decide)
  have hm04 : ∀ a, u4.getMem a = u0.getMem a := fun a =>
    (hm4 a).trans ((hm3 a).trans ((hm2 a).trans (hm1 a)))
  have hu4x19 : u4.getReg .x19 = hidigA 178 := by
    rw [hr04 .x19 (by decide), hr0 .x19 (by decide), h19]; rfl
  have hu4x14 : u4.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos 179) 48) <<< 16 :=
    (hr4 .x14 (by decide)).trans hu3x14
  -- vf[7]: `lbu t0, 0(s3)` (the slot-`40` hi digit `HIDIG[178]`)
  obtain ⟨u5, hs5, hpc5, hx5, hr5, hm5⟩ := step_lbu codeAt_vf 7 0x0009c283#32 (rd := .x5) (rs := .x19)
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
    exact hhd 178 (by norm_num)
  have hd128 : hdig V 178 < 128 := by
    have := hdig_lt V 178; unfold hiRad at this; rw [if_neg (by norm_num)] at this; omega
  -- vf[8..11]: `t1 = t0 << 57`, `a5 = a2 | t1`, `a6 = t0 >> 7`, `a0 = s1`
  have hst6 := symRun_reloc vfS8 vfI8 (CodeAt.sub codeAt_vf 8 4 (by decide)) u5 hpc5 trivial
  set u6 := vfS8.res.st.toState u5 (vfS8.res.pc.eval u5 + (pcV 8 - 0x1000#64)) with hu6
  have hr6 : RegsPreserved [.x6, .x10, .x15, .x16] u5 u6 := SymState.regsPreserved vfP8 u5 _
  have hm6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil vfM8 u5 _
  have hu6pc : u6.pc = pcV 12 := by simp only [hu6, SymState.toState_pc, vfS8.res, E.eval]; decide
  have hfr6 := hfr5.step hsp (c := [.x6, .x10, .x15, .x16]) (by decide) (by decide) hr6 (fun a _ => hm6 a)
  have hu5x12 : u5.getReg .x12 = BitVec.ofNat 64 (sigWin sig (wirePos 179 + 48) 57) :=
    (hr5 .x12 (by decide)).trans hx12b
  have hu5x9 : u5.getReg .x9 = BitVec.ofNat 64 179 :=
    (hr5 .x9 (by decide)).trans ((hr04 .x9 (by decide)).trans ((hr0 .x9 (by decide)).trans h9))
  have hu6x15 : u6.getReg .x15 =
      BitVec.ofNat 64 (sigWin sig (wirePos 179 + 48) 57) ||| (BitVec.ofNat 64 (hdig V 178) <<< 57) := by
    simp only [hu6, SymState.toState_getReg, vfS8.res, RegFile.get, E.eval, BinOp.eval, hu5x12, hd]
    rfl
  have hu6x16 : u6.getReg .x16 = BitVec.ofNat 64 (hdig V 178) >>> 7 := by
    simp only [hu6, SymState.toState_getReg, vfS8.res, RegFile.get, E.eval, BinOp.eval, hd]
    rfl
  have hu6x10 : u6.getReg .x10 = BitVec.ofNat 64 179 := by
    simp only [hu6, SymState.toState_getReg, vfS8.res, RegFile.get, E.eval, BinOp.eval, hu5x9] <;> try rfl
  have hu6x14 : u6.getReg .x14 = BitVec.ofNat 64 (sigWin sig (wirePos 179) 48) <<< 16 :=
    (hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans hu4x14)
  -- vf[12]: `write_sig_node(179)`
  have hr := node105gc_regs sig (wirePos 179) (hdig V 178) hd128
  have hwn := wireNode_179 sig V
  obtain ⟨u7, hs7, hpc7, hnar, hoth, hr7, hm7, hfr7⟩ := vf_call_wsn s0 hsp 12 0xa91ff0ef#32 0x1ffa90#21 rfl rfl
    (by decide) (by norm_num) u6 hu6pc hfr6 179 (by unfold N_NARR; norm_num) hu6x10
    (gcSplice (wireNode sig V 179) 0) (by rw [hu6x14, hwn, hr.1]) (by rw [hu6x15, hwn, hr.2.1])
    (by rw [hu6x16, hwn, hr.2.2])
  -- vf[13..14]: `a0 = 0`, `j us_ret` (`pcU 116`)
  have hst8 := symRun_reloc vfS13 vfI13 (CodeAt.sub codeAt_vf 13 2 (by decide)) u7 hpc7 trivial
  set u8 := vfS13.res.st.toState u7 (vfS13.res.pc.eval u7 + (pcV 13 - 0x1000#64)) with hu8
  have hr8 : RegsPreserved [.x10] u7 u8 := SymState.regsPreserved vfP13 u7 _
  have hm8 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil vfM13 u7 _
  have hu8pc : u8.pc = pcU 116 := by simp only [hu8, SymState.toState_pc, vfS13.res, E.eval]; decide
  have hfr8 := hfr7.step hsp (c := [.x10]) (by decide) (by decide) hr8 (fun a _ => hm8 a)
  obtain ⟨t, hs9, hpc9, hx10, hx1, hx2, hr9, hm9⟩ := us_epi s0 hsp u8 hfr8 usS116 usI116 (by decide) hu8pc
    (by simp only [usS116.res, E.eval]; decide)
    (by simp only [Result.obligs, usS116.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS116.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS116.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
    (by decide) usM116
  have hmem6 : ∀ a, u6.getMem a = u.getMem a := fun a => by rw [hm6, hm5, hm04, hm0]
  have hmemT : ∀ a, t.getMem a = u7.getMem a := fun a => by rw [hm9, hm8]
  refine ⟨t, Steps.of_eq (((((((((hst0.trans hst1).trans hs2).trans hst3).trans hs4).trans hs5).trans hst6).trans
      hs7).trans hst8).trans hs9) rfl rfl, hpc9, ?_, hx1, hx2, hr9,
    fun a ha => (hm9 a).trans (hfr8.mem a ha), fun l hl => ?_, fun k hk => ?_, ?_⟩
  · rw [hx10]; simp only [SymState.toState_getReg, usS116.res, RegFile.get, E.eval]
    simp only [hu8, SymState.toState_getReg, vfS13.res, RegFile.get, E.eval] <;> try rfl
  · rw [hmemT, hm7 _ (Or.inl (by rw [ctrW_toNat hl]; omega)), hmem6]; exact hct l hl
  · obtain ⟨e0, e8, e16⟩ := hn k hk
    obtain ⟨f0, f8, f16⟩ := hoth k _ (by unfold N_NARR; omega) (by omega)
      ⟨by rw [hmem6, e0], by rw [hmem6, e8], by rw [hmem6, e16]⟩
    exact ⟨by rw [hmemT, f0], by rw [hmemT, f8], by rw [hmemT, f16]⟩
  · obtain ⟨f0, f8, f16⟩ := hnar
    exact ⟨by rw [hmemT, f0], by rw [hmemT, f8], by rw [hmemT, f16]⟩

theorem us_ret_fail (s0 : MachineState) (hsp : SpOK (s0.getReg .x2)) (u : MachineState) (hpc : u.pc = pcU 115)
    (hfr : UsFrame s0 u) :
    ∃ v, Steps verifyImage u 4 4 v ∧ v.pc = s0.getReg .x1 &&& ~~~1#64 ∧ v.getReg .x10 = 1#64 ∧
      v.getReg .x1 = s0.getReg .x1 ∧ v.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved usClob s0 v ∧
      (∀ a, v.getMem a = u.getMem a) := by
  obtain ⟨v, hs1, hpc1, hx10, hx1, hx2, hr1, hm1⟩ := us_epi s0 hsp u hfr usS115 usI115 (by decide) hpc
    (by simp only [usS115.res, E.eval]; decide)
    (by simp only [Result.obligs, usS115.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS115.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero])
    (by simp only [SymState.toState_getReg, usS115.res, RegFile.get, E.eval, BinOp.eval] <;> try rfl)
    (by decide) usM115
  refine ⟨v, Steps.of_eq hs1 rfl rfl, hpc1, ?_, hx1, hx2, hr1, hm1⟩
  rw [hx10]; simp only [SymState.toState_getReg, usS115.res, RegFile.get, E.eval] <;> try rfl

/-! ### `decodeSig` bridge -/

theorem extract0_toNat (sig : Bytes S_BYTES) : (sig.extractLsb' 0 1183).toNat = sig.toNat % 2 ^ 1183 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem decodeSig_big {sig : Bytes S_BYTES} (h : smallRadices.prod ≤ sig.toNat % 2 ^ 1183) :
    decodeSig sig = none := by
  unfold decodeSig; rw [extract0_toNat, FracCodec.decodeChecked_eq_none.mpr h]

/-- A successful decode is exactly what `unpack_sig` computes: `SMALL` canonical, `NARR` holds `wireNode` (node
    `179` = the gate-carry slot's wire value) and the counters are the low `SMALL` digits. -/
theorem decodeSig_wire {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.toNat % 2 ^ 1183 < smallRadices.prod ∧
    (∀ i < 180, narrNodeOf p i = wireNode sig (sig.toNat % 2 ^ 1183) i) ∧
    (∀ l : Fin D_LAYERS, p.ctrsHt l = ((sig.toNat % 2 ^ 1183) / ctrProd l.val) % htWireRadix l.val) := by
  obtain ⟨ds, hds, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨ds', hds', hgc⟩ := decodeSig_merkle_gc h
  have hdd : ds' = ds := Option.some.inj (hds'.symm.trans hds)
  subst hdd
  rw [extract0_toNat] at hds
  set V := sig.toNat % 2 ^ 1183 with hV
  have hlt : V < smallRadices.prod := by
    by_contra hge
    rw [FracCodec.decodeChecked_eq_none.mpr (by omega)] at hds; cases hds
  have hdsE : ds' = FracCodec.decode smallRadices V := by
    unfold FracCodec.decodeChecked at hds; rw [if_pos hlt] at hds; exact (Option.some.inj hds).symm
  subst hdsE
  refine ⟨hlt, ?_, ?_⟩
  · intro i hi
    unfold wireNode
    by_cases h13 : i < 13
    · rw [if_pos h13]
      have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by unfold narrNodeOf; rw [dif_pos h13]
      rw [e, hs1]
      show slotOfParts (sig.extractLsb' (1183 + 121 * i) 121) ((FracCodec.decode smallRadices V).getD (4 + i) 0) = _
      rw [decode_small_hi V (by omega)]
      unfold wirePos; rw [if_pos (by omega)]
    · by_cases hR : i = 13
      · subst hR
        rw [if_neg h13, if_pos rfl, show narrNodeOf p 13 = p.r.setWidth 129 from narrNodeOf_R p, hr]
      · rw [if_neg h13, if_neg hR]
        by_cases h139 : i < 139
        · rw [if_pos h139]
          have hw : wirePos i = 2853 + 122 * (i - 14) := by unfold wirePos; rw [if_neg (by omega), if_pos h139]
          have e : narrNodeOf p i = p.chains ⟨i - 14, by unfold CHAIN_SLOTS; omega⟩ := by
            unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_pos h139]
          rw [e, hch]
          show chainOfParts (sig.extractLsb' (2853 + 122 * (i - 14)) 122)
            ((FracCodec.decode smallRadices V).getD (17 + (i - 14)) 0) = _
          rw [show 17 + (i - 14) = 4 + (i - 1) by omega, decode_small_hi V (by omega), hw]
        · rw [if_neg h139]
          have hw : wirePos i = 18103 + 121 * (i - 139) := by
            unfold wirePos; rw [if_neg (by omega), if_neg h139, if_pos hi]
          by_cases h179 : i < 179
          · rw [if_pos h179]
            have e : narrNodeOf p i = p.merkle ⟨i - 139, by unfold MERKLE_SLOTS; omega⟩ := by
              unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_neg h139, dif_pos hi]
            have hk : i - 139 ≠ GC_SLOT := by unfold GC_SLOT; omega
            rw [e, hmk]
            show ofParts (sig.extractLsb' (18103 + 121 * (i - 139)) (merkleLoBits (i - 139)))
              ((FracCodec.decode smallRadices V).getD (142 + (i - 139)) 0) = _
            rw [merkleLoBits_of_ne hk, show 142 + (i - 139) = 4 + (i - 1) by omega, decode_small_hi V (by omega), hw]
          · rw [if_neg h179]
            have h179' : i = 179 := by omega
            subst h179'
            have e : narrNodeOf p 179 = p.merkle ⟨GC_SLOT, by decide⟩ := by
              unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_neg h139, dif_pos hi]; rfl
            rw [e, hgc, show (182 : Nat) = 4 + 178 from rfl, decode_small_hi V (by norm_num)]
            rfl
  · intro l
    rw [hc l, decode_small_lo V (by have := l.isLt; unfold D_LAYERS at this; omega)]

/-! ### `unpack_sig` ↔ `decodeSig` -/

/-- Steps / cycles of `unpack_sig` on the accept path (reject path `SMALL ≥ ∏`: `16,020 / 26,406`). -/
def US_STEPS : Nat := 27522
def US_CYCLES : Nat := 37908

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

set_option maxHeartbeats 400000 in
/-- **`unpack_sig` spec** (verify image, called with `ra` and an `SpOK` stack): with the signature bits at
    `SIG = 80` and `HT_PARAMS` initialised, `unpack_sig` returns to `ra` with `a0 = 1` iff `decodeSig sig = none`;
    on `decodeSig sig = some p` it returns `a0 = 0`, `NarrSigAt t (gcSpliceSig p 0)` (node `179` = the gate-carry
    slot's wire value shifted up by the `16` carried bits, still zero) and `CTRS[1 + l] = p.ctrsHt l`, in exactly
    `27,522` steps / `37,908` cycles (always `≤`). Only `usMem sp` (`CTRS[1..4]`, `NARR`, `LIMBS`/`HIDIG`, its
    `16`-byte stack slot) and `unpackSigClob` change. -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) (ht : HtParamsTableAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧
        NarrSigAt t (gcSpliceSig p 0) ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l)) := by
  set V := sig.toNat % 2 ^ 1183 with hV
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
  have hV1183 : V < 2 ^ 1183 := Nat.mod_lt _ (by positivity)
  have hinv2 : CtrInv s V 0 t1 := by
    refine ⟨h9, ⟨limbsOfNat 37 V, limbsOfNat_length 37 V, limbsOfNat_ok 37 V, hl1, ?_⟩, fun k hk => by omega,
      hfr1⟩
    rw [limbsOfNat_ofLimbs, Nat.mod_eq_of_lt (lt_trans hV1183 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]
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
    obtain ⟨t7, hs7, hpc7, hinv7⟩ := us_walk s hsp sig hsig V t6 hpc6
      (fun j hj => by rw [getByte_congr hm6]; exact hhd5 j hj) (fun l hl => by rw [hm6]; exact hct5 l hl) hfr6
    obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hmem8, hct8, hn8, h179⟩ :=
      us_tail179 s hsp sig hsig V t7 hpc7 hinv7
    have hlt := hzero.mp hz
    have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs7 |>.trans hs8
    refine ⟨t, US_STEPS, US_CYCLES, Steps.of_eq hall rfl rfl, le_rfl, le_rfl, hpc8, hregs t hx1 hx2 hr8,
      hmem8, ?_, ?_⟩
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
      · rw [narrNodeOf_gcSpliceSig]
        by_cases h179' : i = 179
        · subst h179'
          rw [if_pos rfl, hwire 179 (by norm_num)]
          exact h179
        · rw [if_neg h179', hwire i (by unfold N_NARR at hi; omega)]
          exact hn8 i (by unfold N_NARR at hi; omega)
      · rw [hct8 l.val (by have := l.isLt; unfold D_LAYERS at this; omega), hctrs l]
  · rw [if_neg hz] at hpc6
    obtain ⟨t, hs8, hpc8, hx10, hx1, hx2, hr8, hm8⟩ := us_ret_fail s hsp t6 hpc6 hfr6
    have hnone : decodeSig sig = none := decodeSig_big (by have := mt hzero.mpr hz; omega)
    have hall := (hs0.trans hs1).trans hs2 |>.trans hs5 |>.trans hs6 |>.trans hs8
    refine ⟨t, 16020, 26406, Steps.of_eq hall rfl rfl, by unfold US_STEPS; norm_num, by unfold US_CYCLES; norm_num,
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
