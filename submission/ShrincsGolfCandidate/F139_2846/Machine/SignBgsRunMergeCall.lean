import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMergeCall

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot nodeSlot_valid)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

private def init : SymState :=
  { SymState.init with regs :=
    ((RegFile.init.set .x22 (.c 24#64)).set .x23 (.c (nodeSlot 0))).set .x24 (.c digest) }

shrincs_block call := pathRun {} signImage sign_pc_merge_c 17 0x3094#64 init

abbrev enterClobbers : List Reg :=
  [.x1, .x10, .x11, .x12, .x13, .x14, .x19, .x22, .x23, .x24]

private theorem header (r o d i : Nat) (hr : r < 12) (ho : o < 256) (hd : d < 4)
    (hi : i < 8) :
    (BitVec.ofNat 64 i <<< 23) ||| w0BgsMerge r o d 0 = w0BgsMerge r o d i := by
  have ha : 16 + 256 * r + 4096 * o + 1048576 * d < 2 ^ 23 := by omega
  rw [BitVec.or_comm]
  unfold w0BgsMerge
  rw [Nat.mod_eq_of_lt (by omega : r < 16), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt (by omega : d < 8),
    Nat.mod_eq_of_lt (by omega : i < 16)]
  have he := bv_or_shift_eq_add (b := i) (k := 23) ha (by decide) (by omega)
  simpa only [Nat.zero_mod, Nat.mul_zero, Nat.add_zero, Nat.mul_comm (2 ^ 23) i, show 2 ^ 8 = (256 : Nat) by decide,
    show 2 ^ 12 = (4096 : Nat) by decide, show 2 ^ 20 = (1048576 : Nat) by decide] using he

/-- Marshal consecutive in-place tree children for the level merge and
execute exactly its one-block oracle request. -/
theorem merge_pair (s : MachineState) (r o d i : Nat) (ta : Word) (l rr : NodeC)
    (hr : r < 12) (ho : o < 256) (hd : d < 4) (hi : i < 8)
    (hpc : s.pc = 0x3094#64)
    (hChild : s.getReg .x8 = BitVec.ofNat 64 (2 * i))
    (hIdx : s.getReg .x9 = BitVec.ofNat 64 i)
    (hStride : s.getReg .x22 = 24#64)
    (hNodes : s.getReg .x23 = nodeSlot 0)
    (hDP : s.getReg .x24 = digest) (hPos : s.getMem digest = ta)
    (hHead : s.getReg .x18 = w0BgsMerge r o d 0)
    (hLeft : SlotAt s (nodeSlot (2 * i)) l)
    (hRight : SlotAt s (nodeSlot (2 * i + 1)) rr) :
    SimRun signImage s (qQuery (reqBgsMerge r o d i ta l rr)) 41
      (fun t ans c => t.pc = 0x30d4#64 ∧ AnswerAt t ans ∧
        t.getReg .x19 = BitVec.ofNat 64 i ∧ t.getReg .x22 = 24#64 ∧
        t.getReg .x23 = nodeSlot 0 ∧ t.getReg .x24 = digest ∧
        RegsPreserved (enterClobbers ++ VerifyMergeChain.clobbers) s t ∧
        MemEqOutside hashFrame s t ∧ c = ⟨41, 176, 1, 1⟩) := by
  let u := call.res.toState s
  have hinit : init.toState s 0x3094#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext reg
    cases reg <;> first | rfl | exact hStride.symm | exact hNodes.symm | exact hDP.symm
  have hs := (pathRun_sound {} signImage sign_pc_merge_c s 17 0x3094#64 init
    call.res call (by simp [call.res])).1
  rw [hinit] at hs
  have hpa : u.getReg .x12 = nodeSlot (2 * i) := by
    simp only [u, Result.toState_getReg, call.res, RegFile.get, E.eval, BinOp.eval, hChild]
    interval_cases i <;> rfl
  have hpb : u.getReg .x13 = nodeSlot (2 * i + 1) := by
    simp only [u, Result.toState_getReg, call.res, RegFile.get, E.eval, BinOp.eval, hChild]
    interval_cases i <;> rfl
  have hhdr : u.getReg .x10 = w0BgsMerge r o d i := by
    have he : u.getReg .x10 = (BitVec.ofNat 64 i <<< 23) ||| s.getReg .x18 := by
      simp only [u, Result.toState_getReg, call.res, RegFile.get, E.eval, BinOp.eval, hIdx]
      interval_cases i <;> rfl
    rw [he, hHead, header r o d i hr ho hd hi]
  have hidx : u.getReg .x19 = BitVec.ofNat 64 i := by
    simp only [u, Result.toState_getReg, call.res, RegFile.get, E.eval, BinOp.eval, hIdx]
    interval_cases i <;> rfl
  have hmerge := SignBgsRunQueries.internal_merge u (nodeSlot (2 * i)) (nodeSlot (2 * i + 1)) ta
    r o d i l rr rfl (nodeSlot_valid _ (by omega)) (nodeSlot_valid _ (by omega))
    hpa hpb hLeft hRight hhdr hPos
  refine (SimRun.steps_then hs hmerge).conseq le_rfl ?_
  rintro t a c ⟨c', ⟨hp, ha, hregs, hm, rfl⟩, _, rfl⟩ _
  have huRegs : RegsPreserved enterClobbers s u :=
    Base.SymState.regsPreserved (st := call.res.st) rfl s _
  have hret : u.getReg .x1 &&& ~~~1#64 = 0x30d4#64 := by
    simp only [u, Result.toState_getReg, call.res, RegFile.get, E.eval, BinOp.eval]
    decide
  exact ⟨hp.trans hret, ha, (hregs .x19 (by decide)).trans hidx, hregs .x22 (by decide),
    hregs .x23 (by decide), hregs .x24 (by decide),
    huRegs.trans hregs (fun _ x => List.mem_append.mpr (.inl x))
      (fun _ x => List.mem_append.mpr (.inr x)), hm, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMergeCall
