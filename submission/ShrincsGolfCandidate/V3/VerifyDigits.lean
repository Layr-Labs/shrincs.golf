import ShrincsGolfCandidate.V3.CarryCheck

namespace ShrincsGolfCandidate.V3.VerifyDigits

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignCommon Rv
open ShrincsGolfCandidate.R2a.Digits

set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Half

def addr (j : Nat) : Word := BitVec.ofNat 64 (0x2320 + 8*j)
theorem addr_toNat (j : Nat) (bound : j ≤ 22) : (addr j).toNat = 0x2320 + 8*j :=
  word_toNat_of_lt _ (by omega)

abbrev frameRegs := CarryScan.keepRegs

end Half

structure DigitCheckHead (s : MachineState) (layer : Fin 4) (lo hi : Word) : Prop where
  pc : s.pc = 0x19b4
  lowValue : s.getReg .x14 = lo
  highValue : s.getReg .x15 = hi
  radix : s.getReg .x19 = BitVec.ofNat 64 (htW layer)
  lowCount : s.getReg .x21 = BitVec.ofNat 64 (htLLo layer)
  highCount : s.getReg .x22 = BitVec.ofNat 64 (htLHiC layer)
  lowRadix : s.getMem 0x10050 = BitVec.ofNat 64 (htR layer)
  payloadLimit : s.getMem 0x10058 = BitVec.ofNat 64 (2^htP layer)
  sumLimit : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum layer)

def CheckFrame (s t : MachineState) : Prop :=
  (∀ r ∈ Half.frameRegs, t.getReg r = s.getReg r) ∧
  ∀ a : Word, (a.toNat < 0x2320 ∨ 0x23d8 ≤ a.toNat) ∧ a.toNat ≠ 0x10060 → t.getMem a = s.getMem a

shrincs_block skipLimits := pathRun {} Images.verifyImage 0x19b4 2 0x19b4 SymState.init

theorem digits_check {s : MachineState} {layer : Fin 4} {lo hi : Word}
    (st : DigitCheckHead s layer lo hi) (gp : s.getReg .x3 = 0x2200) :
    ∃ k c t, k ≤ 218 ∧ c ≤ 358 ∧ Steps Images.verifyImage s k c t ∧
      t.pc = (if wotsValidC layer lo hi then 0x1a08 else 0x1c8c) ∧ CheckFrame s t ∧
      t.getMem 0x10060 = BitVec.ofNat 64 (payloadC layer lo hi) ∧
      (wotsValidC layer lo hi = true → ∀ j : Fin (htL layer),
        t.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigitC layer lo hi j)) := by
  let u := skipLimits.res.toState s
  have move : Steps Images.verifyImage s 0 0 u :=
    RvCommon.path_steps skipLimits trivial (RvCommon.init_entry s st.pc)
  let f := CarryScan.result .verify layer
  let v := f.toState u
  obtain ⟨run,nf,cf,pv,raw,memV,regsV⟩ :=
    CarryScan.scan .verify layer u rfl st.radix st.lowCount st.highCount gp
  have loReg : u.getReg .x14 = lo := st.lowValue
  have hiReg : u.getReg .x15 = hi := st.highValue
  rw [loReg,hiReg] at raw
  have params : CarryScan.Params layer v :=
    ⟨(regsV _ (by decide)).trans st.radix,(regsV _ (by decide)).trans st.sumLimit,
    (memV _ (by decide) (by decide)).trans st.lowRadix,(memV _ (by decide) (by decide)).trans st.payloadLimit⟩
  let g := CarryScan.guardResult .verify layer
  let w := g.toState v
  obtain ⟨check,ng,cg,pw,memW,regsW,payload,digits⟩ := CarryScan.guard .verify layer lo hi v pv raw params
  change f.steps ≤ 195 at nf
  change f.cycles ≤ 330 at cf
  change g.steps ≤ 21 at ng
  change g.cycles ≤ 26 at cg
  have moveReg (r : Reg) : u.getReg r = s.getReg r := by cases r <;> rfl
  have moveMem (a : Word) : u.getMem a = s.getMem a := rfl
  have frame : CheckFrame s w := by
    refine ⟨fun r hr => (regsW r hr).trans ((regsV r hr).trans (moveReg r)),?_⟩
    intro a away
    have e : BitVec.ofNat 64 a.toNat = a := BitVec.ofNat_toNat 64 a
    have hb := htL_le_23 layer
    have eq := (memW a.toNat a.isLt (by unfold CarryScan.guardWrites CarryScan.lastAddr; omega)).trans
      (memV a.toNat a.isLt (by omega))
    exact (show w.getMem a = u.getMem a by simpa only [e] using eq).trans (moveMem a)
  have trace := (move.trans run).trans check
  by_cases acc : wotsValidC layer lo hi = true
  · have jump := CarryScan.jumpSteps .verify w (pw.trans (if_pos acc))
    refine ⟨_,_,_,?_,?_,trace.trans jump,(if_pos acc).symm,?_,payload rfl,digits⟩
    · change 0 + f.steps + g.steps + 1 ≤ 218; omega
    · change 0 + f.cycles + g.cycles + 1 ≤ 358; omega
    · exact ⟨frame.1,frame.2⟩
  · refine ⟨_,_,w,?_,?_,trace,(pw.trans (if_neg acc)).trans (if_neg acc).symm,frame,payload rfl,digits⟩
    · change 0 + f.steps + g.steps ≤ 218; omega
    · change 0 + f.cycles + g.cycles ≤ 358; omega

end ShrincsGolfCandidate.V3.VerifyDigits
