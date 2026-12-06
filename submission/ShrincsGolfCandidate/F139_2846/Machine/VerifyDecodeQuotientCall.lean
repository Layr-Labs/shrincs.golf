import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotient
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientCall

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotient (wireAddr shiftBits ReadAt)

set_option maxRecDepth 8000

structure At (s : MachineState) (i : Nat) : Prop where
  pc : s.pc = 0x15dc#64
  sp : s.getReg .x2 = stack
  high : s.getReg .x21 = BitVec.ofNat 64 (0xfdf0d0 + 8 * i)
  cap : s.getReg .x22 = BitVec.ofNat 64 (0xfdf100 + 16 * i)
  remaining : s.getReg .x23 = BitVec.ofNat 64 (6 - i)
  shift : s.getReg .x24 = BitVec.ofNat 64 (21536 + 96 * i)
  wire : s.getReg .x25 = BitVec.ofNat 64 (2692 + 12 * i)
  output : s.getReg .x26 = BitVec.ofNat 64 (0x2f20 + 16 * i)
  maskLo : s.getReg .x27 = 3064#64
  maskHi : s.getReg .x19 = 8589934584#64
  mask32 : s.getReg .x20 = 0xffffffff#64

shrincs_block setupBlock := symRun {} verify_block_15a8 0x15a8#64 14
shrincs_block nextBlock := symRun {} verify_block_15dc 0x15dc#64 3
shrincs_block callBlock := symRun {} verify_block_15e4 0x15e4#64 6

theorem setup (s : MachineState) (hpc : s.pc = 0x15a8#64) (hsp : s.getReg .x2 = stack)
    (h18 : s.getReg .x18 = 0xa60#64) (h19 : s.getReg .x19 = 8589934584#64)
    (h20 : s.getReg .x20 = 0xffffffff#64) :
    ∃ t, Steps verifyImage s 13 13 t ∧ At t 0 ∧ t.getReg .x9 = s.getReg .x10 ∧
      t.mem = s.mem ∧ RegsPreserved [.x9, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s t := by
  let t := setupBlock.res.toState s
  have hp : t.getReg .x27 = 3064#64 := by
    change s.getReg .x18 + 408#64 = _
    rw [h18]
    rfl
  exact ⟨t, symRun_sound setupBlock codeAt_verify_block_15a8 s hpc
    (by simp [setupBlock.res, Result.obligs, Oblig.all]),
    ⟨rfl, hsp, rfl, rfl, rfl, rfl, rfl, rfl, hp, h19, h20⟩, rfl, rfl,
    SymState.regsPreserved (st := setupBlock.res.st) rfl s _⟩

private theorem next (s : MachineState) (i : Nat) (hi : i ≤ 5) (hs : At s i) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = (if i = 5 then 0x1690#64 else 0x15e4#64) ∧
      t.getReg .x23 = BitVec.ofNat 64 (5 - i) ∧
      t.mem = s.mem ∧ RegsPreserved [.x23] s t := by
  let t := nextBlock.res.toState s
  have hr : t.getReg .x23 = BitVec.ofNat 64 (5 - i) := by
    change s.getReg .x23 + (-1#64) = _
    rw [hs.remaining]
    interval_cases i <;> rfl
  refine ⟨t, symRun_sound nextBlock codeAt_verify_block_15dc s hs.pc
    (by simp [nextBlock.res, Result.obligs, Oblig.all]), ?_, hr, rfl,
    SymState.regsPreserved (st := nextBlock.res.st) rfl s _⟩
  simp only [t, Result.toState_pc, nextBlock.res, E.eval, CmpOp.eval, BinOp.eval, hs.remaining]
  interval_cases i <;> rfl

theorem done (s : MachineState) (hs : At s 5) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = 0x1690#64 ∧
      t.mem = s.mem ∧ RegsPreserved [.x23] s t := by
  obtain ⟨t, hst, hp, _, hm, hr⟩ := next s 5 (by decide) hs
  exact ⟨t, hst, hp, hm, hr⟩

abbrev callClobbers : List Reg := [.x1, .x10, .x11, .x12, .x23]

theorem call (s : MachineState) (i : Fin 5) (hs : At s i.val)
    (hro : RodataAt verifyImage s) :
    ∃ t, Steps verifyImage s 7 7 t ∧ t.pc = verify_pc_tail_pop ∧
      t.getReg .x1 = 0x15f8#64 ∧ t.getReg .x10 = limbs ∧ t.getReg .x11 = count ∧
      t.getReg .x12 = BitVec.ofNat 64 (highCap i) ∧
      t.getReg .x23 = BitVec.ofNat 64 (5 - i.val) ∧
      t.mem = s.mem ∧ RegsPreserved callClobbers s t := by
  obtain ⟨u, hsu, huPc, hu23, huMem, huReg⟩ := next s i.val (by omega) hs
  rw [if_neg (by omega : i.val ≠ 5)] at huPc
  let t := callBlock.res.toState u
  have hu21 : u.getReg .x21 = highAddr i := (huReg .x21 (by decide)).trans hs.high
  have huSp := (huReg .x2 (by decide)).trans hs.sp
  have ho : callBlock.res.obligs u := by
    simp only [callBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu21,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    fin_cases i <;> decide
  have hut := symRun_sound callBlock codeAt_verify_block_15e4 u huPc ho
  have htu : RegsPreserved [.x1, .x10, .x11, .x12] u t :=
    SymState.regsPreserved (st := callBlock.res.st) rfl u _
  refine ⟨t, hsu.trans hut, rfl, rfl, ?_, ?_, ?_, (htu .x23 (by decide)).trans hu23, huMem, ?_⟩
  · change u.getReg .x2 + 184#64 = _
    rw [huSp]
  · change u.getReg .x2 + 4#64 = _
    rw [huSp]
  · have hm : alignToDword (highAddr i) = highAddr i ∧ (highAddr i).toNat % 8 = 0 := by
      fin_cases i <;> decide
    have hu := hro.of_getMem_eq (fun a => congrFun huMem a)
    have h := highCap_get u hu i
    change (extractWord32 (u.getMem (u.getReg .x21)) 0).signExtend 64 = _
    rw [hu21]
    unfold MachineState.getWord32 at h
    rw [hm.1, show byteOffset (highAddr i) / 4 = 0 by fin_cases i <;> decide] at h
    exact h
  · exact huReg.trans htu (by simp [callClobbers]) (by simp [callClobbers])

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotientCall
