import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigitLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRoundHead

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeTable
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigit

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def leafAddr (r : Nat) : Word := digest + BitVec.ofNat 64 (24 + r)
def ownerAddr (r : Nat) : Word := digest + BitVec.ofNat 64 (12 + r)

def leafWord (w : Word) (r : Nat) : Word :=
  (w >>> (4 * r)) &&& (if r = 11 then 7#64 else 15#64)

private def registers (r : Fin 12) : RegFile :=
  { RegFile.init with
    r12 := .c (BitVec.ofNat 64 r.val)
    r13 := .c (digest + 24#64)
    r14 := .c (digest + 12#64)
    r15 := .c (digest + 36#64)
    r17 := .c 0xfdf084#64
    r5 := .c rankBase
    r6 := .c 11#64
    r7 := .c 170#64
    r28 := .c 0xfdf150#64
    r10 := .c 34#64
    r30 := .c 5#64 }

private def initial (r : Fin 12) : SymState := ⟨registers r, [], []⟩

/-- Fixed pointers and constants live across all twelve rounds. -/
structure RoundRegs (s : MachineState) (r : Fin 12) : Prop where
  round : s.getReg .x12 = BitVec.ofNat 64 r.val
  leaves : s.getReg .x13 = digest + 24#64
  owners : s.getReg .x14 = digest + 12#64
  digits : s.getReg .x15 = digest + 36#64
  weights : s.getReg .x17 = 0xfdf084#64
  ranks : s.getReg .x5 = rankBase
  last : s.getReg .x6 = 11#64
  shapeStride : s.getReg .x7 = 170#64
  ways : s.getReg .x28 = 0xfdf150#64
  countStride : s.getReg .x10 = 34#64
  guardedRound : s.getReg .x30 = 5#64

private theorem init_eq (s : MachineState) (r : Fin 12) (hp : s.pc = 0x1c2c#64)
    (hr : RoundRegs s r) : (initial r).toState s 0x1c2c#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext reg
  cases reg <;> first | rfl | exact hr.round.symm | exact hr.leaves.symm |
    exact hr.owners.symm | exact hr.digits.symm | exact hr.weights.symm |
    exact hr.ranks.symm | exact hr.last.symm | exact hr.shapeStride.symm |
    exact hr.ways.symm | exact hr.countStride.symm | exact hr.guardedRound.symm

shrincs_block round0 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 0)
shrincs_block round1 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 1)
shrincs_block round2 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 2)
shrincs_block round3 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 3)
shrincs_block round4 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 4)
shrincs_block round5 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 5)
shrincs_block round6 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 6)
shrincs_block round7 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 7)
shrincs_block round8 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 8)
shrincs_block round9 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 9)
shrincs_block round10 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 10)
shrincs_block round11 := pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial 11)


def result (r : Fin 12) : Result :=
  ![round0.res, round1.res, round2.res, round3.res, round4.res, round5.res, round6.res, round7.res, round8.res, round9.res, round10.res, round11.res] r

private theorem run_eq (r : Fin 12) :
    pathRun {} verifyImage 0x1ccc#64 40 0x1c2c#64 (initial r) = some (result r) := by
  fin_cases r
  · exact round0
  · exact round1
  · exact round2
  · exact round3
  · exact round4
  · exact round5
  · exact round6
  · exact round7
  · exact round8
  · exact round9
  · exact round10
  · exact round11

private theorem obligations (r : Fin 12) :
    (result r).st.obl = [] := by fin_cases r <;> rfl

theorem cycles (r : Fin 12) : (result r).cycles ≤ 45 := by fin_cases r <;> decide

theorem steps (s : MachineState) (r : Fin 12) (hp : s.pc = 0x1c2c#64) (hr : RoundRegs s r) :
    Steps verifyImage s (result r).steps (result r).cycles ((result r).toState s) := by
  have hh := (pathRun_sound {} verifyImage 0x1ccc#64 s 40 0x1c2c#64 (initial r)
     (result r) (run_eq r) (by rw [obligations]; simp)).1
  rwa [init_eq s r hp hr] at hh

abbrev headerClobbers : List Reg := [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x31]

theorem regs (s : MachineState) (r : Fin 12) (hr : RoundRegs s r) :
    RegsPreserved headerClobbers s ((result r).toState s) := by
  intro reg hn
  cases reg <;> simp [headerClobbers] at hn <;> fin_cases r <;>
    first | exact hr.round.symm | exact hr.leaves.symm | exact hr.owners.symm |
      exact hr.digits.symm | exact hr.weights.symm | exact hr.ranks.symm |
      exact hr.last.symm | exact hr.shapeStride.symm | exact hr.ways.symm |
      exact hr.countStride.symm | exact hr.guardedRound.symm | rfl

theorem pc (s : MachineState) (r : Fin 12) : ((result r).toState s).pc = 0x1ccc#64 := by
  fin_cases r <;> rfl

theorem fields (s : MachineState) (r : Fin 12) (value : Nat) (hv : value < 2353)
    (ha : rankAt s r.val = BitVec.ofNat 32 value) (hr : RodataAt verifyImage s) :
    Fields ((result r).toState s) r.val 0 (weight (shape r.val)) value := by
  have hv' := sign_extend_small value (by omega)
  have hweight := load_weight s hr (shape r.val)
  have hw : (s.getByte (BitVec.ofNat 64 (weightBase + (shape r.val).val))).zeroExtend 64 =
      BitVec.ofNat 64 (weight (shape r.val)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hweight]
  have hsum : ((result r).toState s).getReg .x8 =
      (s.getByte (BitVec.ofNat 64 (weightBase + (shape r.val).val))).zeroExtend 64 := by
    fin_cases r <;> rfl
  have hRank : ((result r).toState s).getReg .x18 = (rankAt s r.val).signExtend 64 := by
    fin_cases r <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, hsum.trans hw, hRank.trans (by rw [ha, hv'])⟩ <;>
    fin_cases r <;> rfl

theorem leaf_reg (s : MachineState) (r : Fin 12) :
    ((result r).toState s).getReg .x9 = leafWord (s.getReg .x11) r.val := by
  fin_cases r <;> rfl

theorem stores (s : MachineState) (r : Fin 12) (a : Word) :
    ((result r).toState s).getMem a =
      ((s.setByte (leafAddr r.val) ((leafWord (s.getReg .x11) r.val).truncate 8)).setByte
        (ownerAddr r.val) ((s.getReg .x29).truncate 8)).getMem a := by
  rw [Result.toState_getMem]
  fin_cases r <;>
    simp (config := {decide := true}) [result, round0.res, round1.res, round2.res, round3.res,
      round4.res, round5.res, round6.res, round7.res, round8.res, round9.res, round10.res, round11.res,
      Result.toState, SymState.toState, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge, leafAddr, ownerAddr, leafWord,
      MachineState.setByte, MachineState.setMem, MachineState.getMem, beq_iff_eq,
      VerifyAccBgsDecodeEntry.digest, alignToDword, byteOffset]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRoundHead
