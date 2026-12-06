import ShrincsGolfCandidate.F5_2871.Machine.Rv
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalIndex
import ShrincsGolfCandidate.Caps2833.Images

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 600000
def ins : Instruction := .base (.SB .x13 .x15 0xfff)
def immediate : Word := signExtend12 0xfff
theorem immediate_eq : immediate=18446744073709551615#64 := by decide +kernel
theorem decode : decodeInstruction 0xfef68fa3#32=some ins := by rfl
def target (s : MachineState) := s.getReg .x13+immediate
def result (s : MachineState) := (s.setByte (target s) ((s.getReg .x15).truncate 8)).setPC (s.pc+4)
theorem step (s : MachineState) (access : accessValid (target s) 1=true) :
    ordinaryStep s ins=some (result s) := by
  rw [classify_sound (i:=ins) (m:=.store .b .x13 .x15 immediate) rfl]
  change (if accessValid (target s) 1 then some (result s) else none)=_
  rw [access];rfl
theorem run {im : Image} {pc : Word} (h : CodeAt im pc [0xfef68fa3#32]) (s : MachineState) (p : s.pc=pc) (buf : Word) (b : BitVec 8)
    (addr : target s=buf) (byte : (s.getReg .x15).truncate 8=b) (valid : accessValid buf 1=true) :
    let t:=(s.setByte buf b).setPC (s.pc+4)
    Steps im s 1 1 t := by
  have f : fetch im s=some ins := (h.fetch s p).trans decode
  have z:=step s (addr ▸ valid)
  unfold result at z
  rw [addr,byte] at z
  exact Steps.step f z (.refl _)
#print axioms run
#print axioms step
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalRegisters
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem load16 {im : Image} {pc : Word} (code : CodeAt im pc [0x01013683#32])
    (s : MachineState) (p : s.pc=pc) (v : Word) (read : s.getMem (s.getReg .x2+16)=v)
    (ok : accessValid (s.getReg .x2+16) 8=true) :
    Steps im s 1 1 ((s.setReg .x13 v).setPC (pc+4)) := by
  let i : Instruction:=.base (.LD .x13 .x2 16)
  have f : fetch im s=some i := (code.fetch s p).trans rfl
  have z : ordinaryStep s i=some ((s.setReg .x13 v).setPC (pc+4)) := by
    rw [classify_sound (i:=i) (m:=.load .d .x13 .x2 16) rfl]
    change (if accessValid (s.getReg .x2+16) 8 then some ((s.setReg .x13 (s.getMem (s.getReg .x2+16))).setPC (s.pc+4)) else none)=_
    rw [ok,read,p];rfl
  exact Steps.step f z (.refl _)

theorem load8 {im : Image} {pc : Word} (code : CodeAt im pc [0x00813503#32])
    (s : MachineState) (p : s.pc=pc) (v : Word) (read : s.getMem (s.getReg .x2+8)=v)
    (ok : accessValid (s.getReg .x2+8) 8=true) :
    Steps im s 1 1 ((s.setReg .x10 v).setPC (pc+4)) := by
  let i : Instruction:=.base (.LD .x10 .x2 8)
  have f : fetch im s=some i := (code.fetch s p).trans rfl
  have z : ordinaryStep s i=some ((s.setReg .x10 v).setPC (pc+4)) := by
    rw [classify_sound (i:=i) (m:=.load .d .x10 .x2 8) rfl]
    change (if accessValid (s.getReg .x2+8) 8 then some ((s.setReg .x10 (s.getMem (s.getReg .x2+8))).setPC (s.pc+4)) else none)=_
    rw [ok,read,p];rfl
  exact Steps.step f z (.refl _)

theorem add {im : Image} {pc : Word} (code : CodeAt im pc [0x00a686b3#32])
    (s : MachineState) (p : s.pc=pc) (v : Word) (val : s.getReg .x13+s.getReg .x10=v) :
    Steps im s 1 1 ((s.setReg .x13 v).setPC (pc+4)) := by
  let i : Instruction:=.base (.ADD .x13 .x13 .x10)
  have f : fetch im s=some i := (code.fetch s p).trans rfl
  have z : ordinaryStep s i=some ((s.setReg .x13 v).setPC (pc+4)) := by
    rw [classify_sound (i:=i) (m:=.alu .x13 .add (.reg .x13) (.reg .x10)) rfl]
    change some ((s.setReg .x13 (s.getReg .x13+s.getReg .x10)).setPC (s.pc+4))=_
    rw [val,p]
  exact Steps.step f z (.refl _)

theorem finalVal (buf : Word) (j : Nat) :
    (buf+BitVec.ofNat 64 (j+1))+FinalByte.immediate=buf+BitVec.ofNat 64 j := by
  rw [FinalByte.immediate_eq];exact FinalIndex.index buf j

#print axioms add
#print axioms finalVal
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalRegisters
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open RiscvZkvm.Rv64 ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

theorem small_sext (k : Nat) (small : k<2048) :
    (BitVec.ofNat 32 k).signExtend 64=BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have ms : (BitVec.ofNat 32 k).msb=false := by simp [BitVec.msb_eq_decide];omega
  simp only [BitVec.toNat_signExtend,ms,Bool.false_eq_true,if_false,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem half_sum (lo hi : Nat) (l : lo<128) (h : hi<128) :
    (BinOp.w .srl).eval (BitVec.ofNat 64 lo+BitVec.ofNat 64 hi+1) 1 =
    BitVec.ofNat 64 ((lo+hi+1)/2) := by
  have small : lo+hi+1<256 := by omega
  have mid : ((BitVec.ofNat 64 lo+BitVec.ofNat 64 hi+1).truncate 32 >>> 1) =
      BitVec.ofNat 32 ((lo+hi+1)/2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow,show (1:Word).toNat=1 from rfl]
    omega
  change (((_ : Word).truncate 32 >>> 1).signExtend 64)=_
  rw [mid,small_sext _ (by omega)]

theorem word_sub_small (m k : Nat) (inside : k≤m) (small : m<2048) :
    (BinOp.w .sub).eval (BitVec.ofNat 64 m) (BitVec.ofNat 64 k)=BitVec.ofNat 64 (m-k) := by
  have sub : (BitVec.ofNat 64 m).truncate 32-(BitVec.ofNat 64 k).truncate 32=BitVec.ofNat 32 (m-k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  change ((_ - _ : BitVec 32).signExtend 64)=_
  rw [sub,small_sext _ (by omega)]

theorem small_nonnegative (m : Nat) (small : m<2048) :
    (BitVec.ofNat 64 m).slt (0:Word)=false := by
  simp [BitVec.slt,BitVec.toInt,BitVec.msb_eq_decide,BitVec.toNat_ofNat] <;> omega
#print axioms half_sum
#print axioms small_nonnegative
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section

namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def rom (i : Nat) : BitVec 32 :=
  .ofNat 32 ((signCodeChunks.getD (i/64) 0) >>> (32*(i%64)))

def window (start n : Nat) := (List.range n).map fun i => rom (start+i)

theorem codeAt (start : Nat) (ws : List (BitVec 32)) (inside : start+ws.length≤3329)
    (wordsMatch : ∀ i : Fin ws.length, ws[i]=rom (start+i.val)) :
    CodeAt signImage (.ofNat 64 (4096+4*start)) ws := by
  have hn : (BitVec.ofNat 64 (4096+4*start)).toNat=4096+4*start := Nat.mod_eq_of_lt (by omega)
  have length := signCode_length
  have span : (signCode.drop start).take ws.length=ws := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop]; omega
    · intro i hi h
      rw [List.getElem_take,List.getElem_drop]
      simp only [signCode_literal,sectionWords_getElem]
      exact (wordsMatch ⟨i,h⟩).symm
  unfold CodeAt
  rw [hn,show (4096+4*start-4096)/4=start by omega]
  exact ⟨by omega,by omega,by omega,span ▸ List.take_prefix ws.length (signCode.drop start)⟩

theorem window_at (start n : Nat) (inside : start+n≤3329) :
    CodeAt signImage (.ofNat 64 (4096+4*start)) (window start n) := by
  apply codeAt
  · simpa [window] using inside
  · intro i
    change ((List.range n).map (fun i => rom (start+i)))[i.val]=_
    rw [List.getElem_map,List.getElem_range]

end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code
end

section

namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def rom (i : Nat) : BitVec 32 :=
  .ofNat 32 ((verifyCodeChunks.getD (i/64) 0) >>> (32*(i%64)))

def window (start n : Nat) := (List.range n).map fun i => rom (start+i)

theorem codeAt (start : Nat) (ws : List (BitVec 32)) (inside : start+ws.length≤2376)
    (wordsMatch : ∀ i : Fin ws.length, ws[i]=rom (start+i.val)) :
    CodeAt verifyImage (.ofNat 64 (4096+4*start)) ws := by
  have hn : (BitVec.ofNat 64 (4096+4*start)).toNat=4096+4*start := Nat.mod_eq_of_lt (by omega)
  have length := verifyCode_length
  have span : (verifyCode.drop start).take ws.length=ws := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop]; omega
    · intro i hi h
      rw [List.getElem_take,List.getElem_drop]
      simp only [verifyCode_literal,sectionWords_getElem]
      exact (wordsMatch ⟨i,h⟩).symm
  unfold CodeAt
  rw [hn,show (4096+4*start-4096)/4=start by omega]
  exact ⟨by omega,by omega,by omega,span ▸ List.take_prefix ws.length (verifyCode.drop start)⟩

theorem window_at (start n : Nat) (inside : start+n≤2376) :
    CodeAt verifyImage (.ofNat 64 (4096+4*start)) (window start n) := by
  apply codeAt
  · simpa [window] using inside
  · intro i
    change ((List.range n).map (fun i => rom (start+i)))[i.val]=_
    rw [List.getElem_map,List.getElem_range]

end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code
end
