import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailStep

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTailLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

shrincs_block headBlock := symRun {} verify_block_28a4 0x28a4#64 3

private theorem load (s : MachineState) (p : Word) (hp : s.getReg .x15 = p)
    (hv : accessValid p 4 = true) (hpc : s.pc = 0x28ac#64) :
    Steps verifyImage s 1 1 ((s.setReg .x16 ((s.getWord32 p).zeroExtend 64)).setPC 0x28b0#64) := by
  have hf : fetch verifyImage s = some (.base (.LWU .x16 .x15 0#12)) :=
    (CodeAt.fetch_at codeAt_verify_block_28ac 0 _ rfl s hpc).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (show classify (.base (.LWU .x16 .x15 0#12)) =
    some (.load .wu .x16 .x15 0#64) from rfl)]
  simp [Micro.exec, LoadKind.read, LoadKind.width, hp, hv, hpc]

private theorem store (s : MachineState) (p : Word) (hp : s.getReg .x15 = p)
    (hv : accessValid p 4 = true) (hpc : s.pc = 0x28c0#64) :
    Steps verifyImage s 1 1 ((s.setWord32 p ((s.getReg .x16).truncate 32)).setPC 0x28c4#64) := by
  have hf : fetch verifyImage s = some (.base (.SW .x15 .x16 0#12)) :=
    (CodeAt.fetch_at codeAt_verify_block_28ac 5 _ rfl s hpc).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (show classify (.base (.SW .x15 .x16 0#12)) =
    some (.store .w .x15 .x16 0#64) from rfl)]
  simp [Micro.exec, StoreKind.write, StoreKind.width, hp, hv, hpc]

theorem head (s : MachineState) (hpc : s.pc = 0x28a4#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧
      t.pc = (if s.getReg .x14 = 0#64 then 0x28d0#64 else 0x28ac#64) ∧
      t.getReg .x15 = s.getReg .x15 - 4#64 ∧ RegsPreserved [.x15] s t ∧
      t.mem = s.mem := by
  let t := headBlock.res.toState s
  have ho : headBlock.res.obligs s := by simp [Result.obligs, headBlock.res, Oblig.all]
  refine ⟨t, symRun_sound headBlock codeAt_verify_block_28a4 s hpc ho,
    ?_, ?_, SymState.regsPreserved (st := headBlock.res.st) rfl s _, rfl⟩
  · simp [t, headBlock.res, E.eval, CmpOp.eval, beq_iff_eq]
  · change s.getReg .x15 + (-4#64) = _
    exact (BitVec.sub_eq_add_neg ..).symm

abbrev loopClobbers : List Reg := [.x13, .x14, .x15, .x16, .x17]

/-- One successful pass consumes the preceding limb in memory and updates
    the carry, quotient word, pointer and remaining count. -/
theorem step (s : MachineState) (p : Word) (radix carry : Nat) (remaining : Word)
    (hpc : s.pc = 0x28a4#64) (hp : s.getReg .x15 = p + 4#64)
    (hr : 0 < radix) (hb : radix < 2 ^ 31) (hcarry : carry < radix)
    (hD : s.getReg .x12 = BitVec.ofNat 64 radix) (hC : s.getReg .x13 = BitVec.ofNat 64 carry)
    (hCount : s.getReg .x14 = remaining) (hNonzero : remaining ≠ 0#64)
    (hv : accessValid p 4 = true) :
    let wide := carry * 2 ^ 32 + (s.getWord32 p).toNat
    ∃ t, Steps verifyImage s 11 17 t ∧ t.pc = 0x28a4#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (wide % radix) ∧
      t.getReg .x14 = remaining - 1#64 ∧ t.getReg .x15 = p ∧
      RegsPreserved loopClobbers s t ∧
      t.mem = (s.setWord32 p (BitVec.ofNat 32 (wide / radix))).mem := by
  obtain ⟨u, hsu, huPc, huPtr, huRegs, huMem⟩ := head s hpc
  rw [hCount, if_neg hNonzero] at huPc
  rw [hp, BitVec.add_sub_cancel] at huPtr
  have huDigit : u.getWord32 p = s.getWord32 p := by
    simp only [MachineState.getWord32, MachineState.getMem, huMem]
  let v := (u.setReg .x16 ((u.getWord32 p).zeroExtend 64)).setPC 0x28b0#64
  have huv := load u p huPtr hv huPc
  have hvRegs : RegsPreserved [.x16] u v := by
    intro r hr
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
    intro he
    apply hr
    simp [he]
  have hvMem : v.mem = u.mem := rfl
  obtain ⟨w, hvw, hwPc, hwWide, hwQ, hwQlt, hwProduct, hwRegs, hwMem⟩ :=
    VerifyTailStep.divide v radix carry (s.getWord32 p) hr hb hcarry rfl
      ((hvRegs _ (by decide)).trans ((huRegs _ (by decide)).trans hC))
      ((hvRegs _ (by decide)).trans ((huRegs _ (by decide)).trans hD)) (by
        change (u.getWord32 p).zeroExtend 64 = _
        rw [huDigit])
  have hwPtr : w.getReg .x15 = p := (hwRegs _ (by decide)).trans ((hvRegs _ (by decide)).trans huPtr)
  let x := (w.setWord32 p ((w.getReg .x16).truncate 32)).setPC 0x28c4#64
  have hwx := store w p hwPtr hv hwPc
  let wide := carry * 2 ^ 32 + (s.getWord32 p).toNat
  have hn : wide < 2 ^ 64 := by have := (s.getWord32 p).isLt; dsimp [wide]; omega
  have hxRegs : RegsPreserved [] w x := fun _ _ => rfl
  obtain ⟨t, hxt, htPc, htCarry, htCount, htRegs, htMem⟩ :=
    VerifyTailStep.next x wide radix hr hb hn rfl
      ((hxRegs _ (by decide)).trans hwWide) ((hxRegs _ (by decide)).trans hwProduct)
  refine ⟨t, (((hsu.trans huv).trans hvw).trans hwx).trans hxt, htPc, htCarry, ?_, ?_, ?_, ?_⟩
  · rw [htCount, hxRegs _ (by decide), hwRegs _ (by decide), hvRegs _ (by decide),
      huRegs _ (by decide), hCount]
  · rw [htRegs _ (by decide), hxRegs _ (by decide), hwPtr]
  · intro r hr
    have huNot : r ∉ ([.x15] : List Reg) := by
      intro h
      apply hr
      simp only [loopClobbers, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto
    have hvNot : r ∉ ([.x16] : List Reg) := by
      intro h
      apply hr
      simp only [loopClobbers, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto
    have hwNot : r ∉ ([.x13, .x16, .x17] : List Reg) := by
      intro h; apply hr; simp only [loopClobbers, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto
    have htNot : r ∉ ([.x13, .x14] : List Reg) := by
      intro h; apply hr; simp only [loopClobbers, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto
    rw [htRegs r htNot, hxRegs _ (by simp), hwRegs r hwNot, hvRegs r hvNot, huRegs r huNot]
  · have hm : w.mem = s.mem := by
      funext a
      exact (hwMem a).trans (congrFun (hvMem.trans huMem) a)
    funext a
    rw [show t.mem a = x.mem a from htMem a]
    simp only [x, MachineState.setPC, MachineState.setWord32, MachineState.setMem, MachineState.getMem,
      hwQ, hm]
    have hQL : (carry * 2 ^ 32 + (s.getWord32 p).toNat) / radix < 2 ^ 64 := by omega
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hwQlt, Nat.mod_eq_of_lt hQL]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTailLoop
