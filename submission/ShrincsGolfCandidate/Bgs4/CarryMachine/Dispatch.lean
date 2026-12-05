import ShrincsGolfCandidate.Bgs4.CarryMachine.GateData
import ShrincsGolfCandidate.Bgs4.CarryMachine.Layouts

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.Dispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4 Machine.Rv Machine.Base Machine.BuildTree
open CarryMachine.Images CarryMachine.GateData
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev PC (i : Nat) : Word := 0x39b8#64 + BitVec.ofNat 64 (4*i)
theorem codeAt : CodeAt signImage (PC 0) dispatchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
shrincs_block prepSym := symRun {} (dispatchCode.take 2) 0x1000#64 6

def target (l : Nat) : Word := if l = 3 then 0x38bc#64 else Machine.AutoLayout.SG_PC_ht_build_tree

theorem dispatch (l : Nat) (hl : l < 4) (s : MachineState) (hpc : s.pc = PC 0)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 l) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = target l ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hs := symRun_reloc prepSym (show allPcIndep (dispatchCode.take 2) = true from rfl)
    (CodeAt.sub codeAt 0 2 (by decide)) s hpc trivial
  set u := prepSym.res.st.toState s (prepSym.res.pc.eval s+(PC 0-0x1000#64))
  have hr : RegsPreserved [.x5] s u :=
    SymState.regsPreserved (show regFilePreserved [.x5] prepSym.res.st.regs = true from rfl) s _
  have hm : ∀ a, u.getMem a = s.getMem a :=
    SymState.memEq_of_nil (show prepSym.res.st.mem = [] from rfl) s _
  have hpu : u.pc = if l = 3 then PC 3 else PC 2 := by
    simp only [u,SymState.toState_pc,prepSym.res,E.eval,CmpOp.eval,h9]
    interval_cases l <;> decide
  by_cases he : l = 3
  · rw [if_pos he] at hpu
    have hf : fetch signImage u = some (.base (.JAL .x0 0x1ffef8#21)) := by
      rw [CodeAt.fetch_at codeAt 3 _ (show dispatchCode[3]? = some 0xef9ff06f#32 from rfl) u hpu]; rfl
    have hj := Steps.of_j0 hf
    rw [hpu,show PC 3+signExtend21 0x1ffef8#21 = 0x38bc#64 by decide] at hj
    exact ⟨_,Steps.of_eq (hs.trans hj) rfl rfl,by simp only [target,he,if_true,if_false]; rfl,hr,hm⟩
  · rw [if_neg he] at hpu
    have hf : fetch signImage u = some (.base (.JAL .x0 0x1fe7ec#21)) := by
      rw [CodeAt.fetch_at codeAt 2 _ (show dispatchCode[2]? = some 0xfecfe06f#32 from rfl) u hpu]; rfl
    have hj := Steps.of_j0 hf
    rw [hpu,show PC 2+signExtend21 0x1fe7ec#21 = Machine.AutoLayout.SG_PC_ht_build_tree by decide] at hj
    exact ⟨_,Steps.of_eq (hs.trans hj) rfl rfl,by simp only [target,he,if_true,if_false]; rfl,hr,hm⟩

end ShrincsGolfCandidate.Bgs4.CarryMachine.Dispatch
