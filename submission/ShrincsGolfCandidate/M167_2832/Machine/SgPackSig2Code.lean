import ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2Tail

/-!
# `M167_2832` Compact `pack_sig` (98 insns): Code, Blocks, Record Helper & Byte Loop (`SgPackSig2Code.lean`)

The routine keeps the Horner value as 161 byte limbs directly in the signature buffer at `0xaa2`;
records of nodes, carries and `r97` share the local helper `rec` (link `t6`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def CODE_pack_sig2 : List (BitVec 32) := [
  0xfb010113#32, 0x308002ef#32, 0x05000513#32, 0x00002a37#32, 0xa00a0993#32, 0x05898913#32, 0x00000493#32, 0x00700413#32,
  0x08500a93#32, 0x0aa00b13#32, 0x00001bb7#32, 0xa92b8b93#32, 0x13800fef#32, 0x0386d293#32, 0x0354fc63#32, 0x0012f313#32,
  0x0074f393#32, 0x00731333#32, 0x00039463#32, 0x00000f13#32, 0x006f6f33#32, 0x0034d393#32, 0x017383b3#32, 0x01e38023#32,
  0x0012d293#32, 0x010a3303#32, 0x00731313#32, 0x0062e2b3#32, 0x00593023#32, 0x020a0a13#32, 0x00890913#32, 0x00148493#32,
  0xfb64e8e3#32, 0x05e9b423#32, 0x00001a37#32, 0x090a0a13#32, 0x02098913#32, 0x04898493#32, 0x00500413#32, 0x0cc00fef#32,
  0x0286d293#32, 0x00593023#32, 0x010a0a13#32, 0x00890913#32, 0xfe9966e3#32, 0xf80a0a13#32, 0x00300413#32, 0x0ac00fef#32,
  0x0186d293#32, 0x1ff2f293#32, 0x0459b823#32, 0x010a3283#32, 0x0059b023#32, 0x018a3283#32, 0x0059b423#32, 0x020a3283#32,
  0x0059b823#32, 0x028a3283#32, 0x0059bc23#32, 0x5a098493#32, 0x01000937#32, 0xac090913#32, 0x0b1b8a93#32, 0x00000693#32,
  0x0004b383#32, 0x010b8293#32, 0x0002ce03#32, 0x02de0e33#32, 0x007e0e33#32, 0x01c28023#32, 0x008e5393#32, 0x00128293#32,
  0xff52e4e3#32, 0xff848493#32, 0x0334ec63#32, 0x413482b3#32, 0x04300693#32, 0x48000313#32, 0xfc62f4e3#32, 0x00169693#32,
  0x08000313#32, 0xfa62fee3#32, 0x00768693#32, 0x05800313#32, 0xfa62f8e3#32, 0x012282b3#32, 0x0002b683#32, 0xfa5ff06f#32,
  0x05000293#32, 0x1e00006f#32, 0x000a3583#32, 0x00800613#32, 0xa94ff0ef#32, 0x008a3683#32, 0x00068593#32, 0x00040613#32,
  0xa84ff0ef#32, 0x000f8067#32
]

theorem CODE_pack_sig2_length : CODE_pack_sig2.length = 98 := rfl

structure PackSig2Code (image : Image) : Prop where
  slb : CodeAt image SG_PC_store_le_bytes CODE_store_le_bytes
  ps  : CodeAt image SG_PC_pack_sig CODE_pack_sig2
  milli : CodeAt image SgMilli.SG_PC_milli SgMilli.CODE_milli

/-! ### Straight-line blocks (indices into `CODE_pack_sig2`) -/

def psI  : List (BitVec 32) := (CODE_pack_sig2.drop 2).take 10
def psN1 : List (BitVec 32) := (CODE_pack_sig2.drop 13).take 2
def psN2 : List (BitVec 32) := (CODE_pack_sig2.drop 15).take 4
def psN3 : List (BitVec 32) := (CODE_pack_sig2.drop 19).take 1
def psN4 : List (BitVec 32) := (CODE_pack_sig2.drop 20).take 3
def psN5 : List (BitVec 32) := (CODE_pack_sig2.drop 24).take 4
def psN6 : List (BitVec 32) := (CODE_pack_sig2.drop 28).take 5
def psN7 : List (BitVec 32) := (CODE_pack_sig2.drop 33).take 6
def psC1 : List (BitVec 32) := (CODE_pack_sig2.drop 40).take 5
def psC2 : List (BitVec 32) := (CODE_pack_sig2.drop 45).take 2
def psC3 : List (BitVec 32) := (CODE_pack_sig2.drop 48).take 3
def psK0 : List (BitVec 32) := (CODE_pack_sig2.drop 51).take 2
def psK1 : List (BitVec 32) := (CODE_pack_sig2.drop 53).take 2
def psK2 : List (BitVec 32) := (CODE_pack_sig2.drop 55).take 2
def psK3 : List (BitVec 32) := (CODE_pack_sig2.drop 57).take 2
def psS  : List (BitVec 32) := (CODE_pack_sig2.drop 59).take 5
def psH1 : List (BitVec 32) := (CODE_pack_sig2.drop 64).take 2
def psB1 : List (BitVec 32) := (CODE_pack_sig2.drop 67).take 2
def psB2 : List (BitVec 32) := (CODE_pack_sig2.drop 70).take 3
def psH2 : List (BitVec 32) := (CODE_pack_sig2.drop 73).take 2
def psH3 : List (BitVec 32) := (CODE_pack_sig2.drop 75).take 4
def psH4 : List (BitVec 32) := (CODE_pack_sig2.drop 79).take 3
def psH5 : List (BitVec 32) := (CODE_pack_sig2.drop 82).take 3
def psH6 : List (BitVec 32) := (CODE_pack_sig2.drop 85).take 3
def psR1 : List (BitVec 32) := (CODE_pack_sig2.drop 90).take 2
def psR2 : List (BitVec 32) := (CODE_pack_sig2.drop 93).take 3

shrincs_block psISym  := symRun {} psI  0x1000#64 12
shrincs_block psN1Sym := symRun {} psN1 0x1000#64 4
shrincs_block psN2Sym := symRun {} psN2 0x1000#64 6
shrincs_block psN3Sym := symRun {} psN3 0x1000#64 3
shrincs_block psN4Sym := symRun {} psN4 0x1000#64 5
shrincs_block psN5Sym := symRun {} psN5 0x1000#64 6
shrincs_block psN6Sym := symRun {} psN6 0x1000#64 7
shrincs_block psN7Sym := symRun {} psN7 0x1000#64 8
shrincs_block psC1Sym := symRun {} psC1 0x1000#64 7
shrincs_block psC2Sym := symRun {} psC2 0x1000#64 4
shrincs_block psC3Sym := symRun {} psC3 0x1000#64 5
shrincs_block psK0Sym := symRun {} psK0 0x1000#64 4
shrincs_block psK1Sym := symRun {} psK1 0x1000#64 4
shrincs_block psK2Sym := symRun {} psK2 0x1000#64 4
shrincs_block psK3Sym := symRun {} psK3 0x1000#64 4
shrincs_block psSSym  := symRun {} psS  0x1000#64 7
shrincs_block psH1Sym := symRun {} psH1 0x1000#64 4
shrincs_block psB1Sym := symRun {} psB1 0x1000#64 4
shrincs_block psB2Sym := symRun {} psB2 0x1000#64 5
shrincs_block psH2Sym := symRun {} psH2 0x1000#64 4
shrincs_block psH3Sym := symRun {} psH3 0x1000#64 6
shrincs_block psH4Sym := symRun {} psH4 0x1000#64 5
shrincs_block psH5Sym := symRun {} psH5 0x1000#64 5
shrincs_block psH6Sym := symRun {} psH6 0x1000#64 5
shrincs_block psR1Sym := symRun {} psR1 0x1000#64 4
shrincs_block psR2Sym := symRun {} psR2 0x1000#64 5

theorem psIndepI  : allPcIndep psI  = true := rfl
theorem psIndepN1 : allPcIndep psN1 = true := rfl
theorem psIndepN2 : allPcIndep psN2 = true := rfl
theorem psIndepN3 : allPcIndep psN3 = true := rfl
theorem psIndepN4 : allPcIndep psN4 = true := rfl
theorem psIndepN5 : allPcIndep psN5 = true := rfl
theorem psIndepN6 : allPcIndep psN6 = true := rfl
theorem psIndepN7 : allPcIndep psN7 = true := rfl
theorem psIndepC1 : allPcIndep psC1 = true := rfl
theorem psIndepC2 : allPcIndep psC2 = true := rfl
theorem psIndepC3 : allPcIndep psC3 = true := rfl
theorem psIndepK0 : allPcIndep psK0 = true := rfl
theorem psIndepK1 : allPcIndep psK1 = true := rfl
theorem psIndepK2 : allPcIndep psK2 = true := rfl
theorem psIndepK3 : allPcIndep psK3 = true := rfl
theorem psIndepS  : allPcIndep psS  = true := rfl
theorem psIndepH1 : allPcIndep psH1 = true := rfl
theorem psIndepB1 : allPcIndep psB1 = true := rfl
theorem psIndepB2 : allPcIndep psB2 = true := rfl
theorem psIndepH2 : allPcIndep psH2 = true := rfl
theorem psIndepH3 : allPcIndep psH3 = true := rfl
theorem psIndepH4 : allPcIndep psH4 = true := rfl
theorem psIndepH5 : allPcIndep psH5 = true := rfl
theorem psIndepH6 : allPcIndep psH6 = true := rfl
theorem psIndepR1 : allPcIndep psR1 = true := rfl
theorem psIndepR2 : allPcIndep psR2 = true := rfl

theorem psPresI  : regFilePreserved [.x8, .x9, .x10, .x18, .x19, .x20, .x21, .x22, .x23] psISym.res.st.regs = true := rfl
theorem psPresN1 : regFilePreserved [.x5] psN1Sym.res.st.regs = true := rfl
theorem psPresN2 : regFilePreserved [.x6, .x7] psN2Sym.res.st.regs = true := rfl
theorem psPresN3 : regFilePreserved [.x30] psN3Sym.res.st.regs = true := rfl
theorem psPresN4 : regFilePreserved [.x7, .x30] psN4Sym.res.st.regs = true := rfl
theorem psPresN5 : regFilePreserved [.x5, .x6] psN5Sym.res.st.regs = true := rfl
theorem psPresN6 : regFilePreserved [.x9, .x18, .x20] psN6Sym.res.st.regs = true := rfl
theorem psPresN7 : regFilePreserved [.x8, .x9, .x18, .x20] psN7Sym.res.st.regs = true := rfl
theorem psPresC1 : regFilePreserved [.x5, .x18, .x20] psC1Sym.res.st.regs = true := rfl
theorem psPresC2 : regFilePreserved [.x8, .x20] psC2Sym.res.st.regs = true := rfl
theorem psPresC3 : regFilePreserved [.x5] psC3Sym.res.st.regs = true := rfl
theorem psPresK0 : regFilePreserved [.x5] psK0Sym.res.st.regs = true := rfl
theorem psPresK1 : regFilePreserved [.x5] psK1Sym.res.st.regs = true := rfl
theorem psPresK2 : regFilePreserved [.x5] psK2Sym.res.st.regs = true := rfl
theorem psPresK3 : regFilePreserved [.x5] psK3Sym.res.st.regs = true := rfl
theorem psPresS  : regFilePreserved [.x9, .x13, .x18, .x21] psSSym.res.st.regs = true := rfl
theorem psPresH1 : regFilePreserved [.x5, .x7] psH1Sym.res.st.regs = true := rfl
theorem psPresB1 : regFilePreserved [.x28] psB1Sym.res.st.regs = true := rfl
theorem psPresB2 : regFilePreserved [.x5, .x7] psB2Sym.res.st.regs = true := rfl
theorem psPresH2 : regFilePreserved [.x9] psH2Sym.res.st.regs = true := rfl
theorem psPresH3 : regFilePreserved [.x5, .x6, .x13] psH3Sym.res.st.regs = true := rfl
theorem psPresH4 : regFilePreserved [.x6, .x13] psH4Sym.res.st.regs = true := rfl
theorem psPresH5 : regFilePreserved [.x6, .x13] psH5Sym.res.st.regs = true := rfl
theorem psPresH6 : regFilePreserved [.x5, .x13] psH6Sym.res.st.regs = true := rfl
theorem psPresR1 : regFilePreserved [.x11, .x12] psR1Sym.res.st.regs = true := rfl
theorem psPresR2 : regFilePreserved [.x11, .x12, .x13] psR2Sym.res.st.regs = true := rfl

theorem psMemI  : psISym.res.st.mem = [] := rfl
theorem psMemN1 : psN1Sym.res.st.mem = [] := rfl
theorem psMemN2 : psN2Sym.res.st.mem = [] := rfl
theorem psMemN3 : psN3Sym.res.st.mem = [] := rfl
theorem psMemN4 : psN4Sym.res.st.mem = [] := rfl
theorem psMemN5 : psN5Sym.res.st.mem = [] := rfl
theorem psMemC2 : psC2Sym.res.st.mem = [] := rfl
theorem psMemS  : psSSym.res.st.mem = [] := rfl
theorem psMemH1 : psH1Sym.res.st.mem = [] := rfl
theorem psMemB1 : psB1Sym.res.st.mem = [] := rfl
theorem psMemB2 : psB2Sym.res.st.mem = [] := rfl
theorem psMemH2 : psH2Sym.res.st.mem = [] := rfl
theorem psMemH3 : psH3Sym.res.st.mem = [] := rfl
theorem psMemH4 : psH4Sym.res.st.mem = [] := rfl
theorem psMemH5 : psH5Sym.res.st.mem = [] := rfl
theorem psMemH6 : psH6Sym.res.st.mem = [] := rfl
theorem psMemR1 : psR1Sym.res.st.mem = [] := rfl
theorem psMemR2 : psR2Sym.res.st.mem = [] := rfl


end ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2
