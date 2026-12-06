import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRead

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

private def addressCode := verify_block_14c8.take 2
private def shiftCode := verify_block_14c8.drop 3

shrincs_block address := symRun {} addressCode 0x14c8#64 3
shrincs_block shiftByte := symRun {} shiftCode 0x14d4#64 5

private theorem codeAtAddress : CodeAt verifyImage 0x14c8#64 addressCode :=
  verify_codeAt_slice 306 2 (by rw [verifyCode_length]; decide)
private theorem codeAtShift : CodeAt verifyImage 0x14d4#64 shiftCode :=
  verify_codeAt_slice 309 4 (by rw [verifyCode_length]; decide)

def appendByte (acc : Word) (b : Byte) : Word := (acc <<< 8) ||| b.zeroExtend 64

abbrev readClobbers : List Reg := [.x14, .x17, .x5]

/-- Load the selected wire byte, append it to the partial word, and
    decrement the index. The all-ones index ends the inner loop. -/
theorem read (s : MachineState) (p acc : Word) (i : Nat) (hi : i < 4)
    (hpc : s.pc = 0x14c8#64)
    (hp : s.getReg .x16 = p) (hacc : s.getReg .x14 = acc)
    (hiReg : s.getReg .x17 = BitVec.ofNat 64 i) (hEnd : s.getReg .x11 = -1#64)
    (hm : s.getReg .x20 = 0xffffffff#64)
    (hv : accessValid (p + BitVec.ofNat 64 i) 1 = true) :
    ∃ t, Steps verifyImage s 7 7 t ∧
      t.pc = (if i = 0 then 0x14e4#64 else 0x14c8#64) ∧
      t.getReg .x14 = appendByte acc (s.getByte (p + BitVec.ofNat 64 i)) ∧
      t.getReg .x17 = BitVec.ofNat 64 i - 1#64 ∧ t.mem = s.mem ∧
      RegsPreserved readClobbers s t := by
  let addr := p + BitVec.ofNat 64 i
  let u := address.res.toState s
  have hsu := symRun_sound address codeAtAddress s hpc (by simp [Result.obligs, address.res, Oblig.all])
  have huAddr : u.getReg .x5 = addr := by
    change s.getReg .x16 + (s.getReg .x17 &&& s.getReg .x20) = _
    have he : BitVec.ofNat 64 i &&& 0xffffffff#64 = BitVec.ofNat 64 i := by
      interval_cases i <;> rfl
    rw [hp, hiReg, hm, he]
  have hf : fetch verifyImage u = some (.base (.LBU .x5 .x5 0#12)) :=
    (CodeAt.fetch_at codeAt_verify_block_14c8 2 _ rfl u rfl).trans rfl
  let v := (u.setReg .x5 ((u.getByte addr).zeroExtend 64)).setPC 0x14d4#64
  have huv : Steps verifyImage u 1 1 v := by
    have h := Steps.of_lbu hf (by simpa only [huAddr, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero] using hv)
    simpa only [huAddr, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
      show u.pc + 4#64 = 0x14d4#64 from rfl] using h
  have hvRegs : RegsPreserved [.x5] s v := by
    have huRegs : RegsPreserved [.x5] s u :=
      SymState.regsPreserved (st := address.res.st) rfl s _
    have hvSet : RegsPreserved [.x5] u (u.setReg .x5 ((u.getByte addr).zeroExtend 64)) :=
      setReg_regsPreserved (by simp) _ _
    exact (huRegs.trans hvSet (fun _ x => x) (fun _ x => x)).trans
      (setPC_regsPreserved [.x5] _ _) (fun _ x => x) (fun _ x => x)
  let t := shiftByte.res.toState v
  have hvt := symRun_sound shiftByte codeAtShift v rfl (by simp [Result.obligs, shiftByte.res, Oblig.all])
  have htIndex : t.getReg .x17 = BitVec.ofNat 64 i - 1#64 := by
    change v.getReg .x17 + (-1#64) = _
    have hvIndex := (hvRegs .x17 (by decide)).trans hiReg
    rw [hvIndex, BitVec.sub_eq_add_neg]
  refine ⟨t, (hsu.trans huv).trans hvt, ?_, ?_, htIndex, rfl, ?_⟩
  · have hvEnd := (hvRegs .x11 (by decide)).trans hEnd
    have hvIndex := (hvRegs .x17 (by decide)).trans hiReg
    change (shiftByte.res.toState v).pc = _
    rw [Result.toState_pc]
    simp only [shiftByte.res, E.eval, BinOp.eval, CmpOp.eval, hvEnd, hvIndex]
    interval_cases i <;> rfl
  · change (v.getReg .x14 <<< 8) ||| v.getReg .x5 = _
    have hvAcc := (hvRegs .x14 (by decide)).trans hacc
    rw [hvAcc]
    rfl
  · have hre : RegsPreserved readClobbers v t :=
      SymState.regsPreserved (st := shiftByte.res.st) rfl v _
    exact hvRegs.trans hre (by intro r h; simp [readClobbers] at h ⊢; tauto) (fun _ h => h)

/-- The four byte loop is stated with its exact byte order, independently
    of the wire buffer and of the destination of the loaded word. -/
theorem readFour (s : MachineState) (p : Word)
    (hpc : s.pc = 0x14c8#64) (hp : s.getReg .x16 = p)
    (hacc : s.getReg .x14 = 0#64) (hi : s.getReg .x17 = 3#64)
    (hEnd : s.getReg .x11 = -1#64) (hm : s.getReg .x20 = 0xffffffff#64)
    (hv : ∀ i : Fin 4, accessValid (p + BitVec.ofNat 64 i.val) 1 = true) :
    ∃ t, Steps verifyImage s 28 28 t ∧ t.pc = 0x14e4#64 ∧ t.mem = s.mem ∧ RegsPreserved readClobbers s t ∧
      t.getReg .x14 = appendByte (appendByte (appendByte (appendByte 0#64 (s.getByte (p + 3#64)))
        (s.getByte (p + 2#64))) (s.getByte (p + 1#64))) (s.getByte p) := by
  obtain ⟨s3, hs3, hs3Pc, hs3Acc, hs3I, hs3Mem, hs3Reg⟩ :=
    read s p 0#64 3 (by decide) hpc hp hacc hi hEnd hm (hv 3)
  obtain ⟨s2, hs2, hs2Pc, hs2Acc, hs2I, hs2Mem, hs2Reg⟩ :=
    read s3 p _ 2 (by decide) hs3Pc ((hs3Reg _ (by decide)).trans hp) hs3Acc hs3I
      ((hs3Reg _ (by decide)).trans hEnd) ((hs3Reg _ (by decide)).trans hm) (hv 2)
  have hReg2 := hs3Reg.trans hs2Reg (fun _ h => h) (fun _ h => h) (c := readClobbers)
  obtain ⟨s1, hs1, hs1Pc, hs1Acc, hs1I, hs1Mem, hs1Reg⟩ :=
    read s2 p _ 1 (by decide) hs2Pc ((hReg2 _ (by decide)).trans hp) hs2Acc hs2I
      ((hReg2 _ (by decide)).trans hEnd) ((hReg2 _ (by decide)).trans hm) (hv 1)
  have hReg1 := hReg2.trans hs1Reg (fun _ h => h) (fun _ h => h) (c := readClobbers)
  obtain ⟨t, ht, htPc, htAcc, _, htMem, htReg⟩ :=
    read s1 p _ 0 (by decide) hs1Pc ((hReg1 _ (by decide)).trans hp) hs1Acc hs1I
      ((hReg1 _ (by decide)).trans hEnd) ((hReg1 _ (by decide)).trans hm) (hv 0)
  refine ⟨t, ((hs3.trans hs2).trans hs1).trans ht, htPc, htMem.trans (hs1Mem.trans (hs2Mem.trans hs3Mem)),
    hReg1.trans htReg (fun _ h => h) (fun _ h => h), ?_⟩
  simpa only [MachineState.getByte, MachineState.getMem, hs1Mem, hs2Mem, hs3Mem,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using htAcc

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRead
