import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
import ShrincsGolfCandidate.F139_2846.Machine.VerifyMergeOrder

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsCalls

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 8000

structure ChainArgs (s : MachineState) (p : Fin 3) (ret hdr stride ta : Word)
    (skip count : Nat) (node : NodeC) : Prop where
  pc : s.pc = verify_pc_chain
  sp : s.getReg .x2 = stack
  returnAddr : s.getReg .x1 = ret
  dst : s.getReg .x10 = output p
  src : s.getReg .x11 = input p
  header : s.getReg .x12 = hdr
  tree : s.getReg .x13 = ta
  strideWord : s.getReg .x14 = stride
  start : s.getReg .x15 = BitVec.ofNat 64 skip
  stop : s.getReg .x16 = BitVec.ofNat 64 (skip + count)
  slot : SlotAt s (input p) node

theorem call_chain {s : MachineState} {p : Fin 3} {ret hdr stride ta : Word}
    {skip count : Nat} {node : NodeC} (args : ChainArgs s p ret hdr stride ta skip count node)
    (hret : ret &&& ~~~1#64 = ret) (hn : skip + count ≤ 70)
    (hh : hdr.toNat + stride.toNat * (skip + count) < 2 ^ 60) :
    SimRun verifyImage s (VerifyBgsRound.chain
      (fun i => VerifyChainQuery.request (header hdr stride i) ta) skip node count) (28 + 35 * count)
      (fun t a c => t.pc = ret ∧ SlotAt t (output p) a ∧
        RegsPreserved VerifyAccBgsChain.clobbers s t ∧ MemEqOutside VerifyAccBgsChain.ranges s t ∧
        c.cycles ≤ 31 + 173 * count ∧ c.blocks = count ∧ c.calls = count) := by
  refine (VerifyAccBgsChain.run s p skip count node hdr stride ta args.pc args.sp args.src
    args.dst args.header args.tree args.strideWord args.start args.stop hn hh args.slot).conseq le_rfl ?_
  rintro t a c ⟨hp, hs, hr, hm, rfl⟩ _
  refine ⟨by rwa [args.returnAddr, hret] at hp, hs, hr, hm, ?_, rfl, rfl⟩
  change (if count = 0 then 10 else 31) + 173 * count ≤ _
  split <;> omega

structure MergeArgs (s : MachineState) (ret hdr ta : Word) (a b : NodeC) (flip : Bool) : Prop where
  pc : s.pc = verify_pc_merge_c
  sp : s.getReg .x2 = stack
  returnAddr : s.getReg .x1 = ret
  header : s.getReg .x10 = hdr
  tree : s.getReg .x11 = ta
  leftPtr : s.getReg .x12 = left
  rightPtr : s.getReg .x13 = right
  side : s.getReg .x14 = if flip then 1#64 else 0#64
  leftNode : SlotAt s left a
  rightNode : SlotAt s right b

abbrev mergeRanges :=
  VerifyMergeOrder.slotRanges left right ++ [(0x1000, 0x1040), (0x1180, 0x11a0)]

theorem merge_frame {s t : MachineState}
    (h : MemEqOutside mergeRanges s t) :
    MemEqOutside bodyRanges s t := by
  apply h.mono
  intro a ha r hr
  have hw := ha (stack.toNat + 112, stack.toNat + 184) (by simp [bodyRanges, ranges])
  simp only [VerifyMergeOrder.slotRanges, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · change a.toNat < 0xfdedd0 ∨ 0xfdee18 ≤ a.toNat at hw
    change a.toNat < 0xfdede8 ∨ 0xfdee00 ≤ a.toNat
    omega
  · change a.toNat < 0xfdedd0 ∨ 0xfdee18 ≤ a.toNat at hw
    change a.toNat < 0xfdedd0 ∨ 0xfdede8 ≤ a.toNat
    omega
  · exact ha _ (by simp [bodyRanges, ranges])
  · exact ha _ (by simp [bodyRanges, ranges])

theorem call_merge {s : MachineState} {ret hdr ta : Word} {a b : NodeC} {flip : Bool}
    (args : MergeArgs s ret hdr ta a b flip) (hret : ret &&& ~~~1#64 = ret)
    (hh : hdr.toNat < 2 ^ 60) :
    SimRun verifyImage s (qQuery (VerifyMergeChain.request hdr ta
      (if flip then b else a) (if flip then a else b))) 38
      (fun t ans c => t.pc = ret ∧ AnswerAt t ans ∧
        RegsPreserved VerifyMergeChain.clobbers s t ∧ MemEqOutside mergeRanges s t ∧
        c.cycles ≤ 167 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  refine (VerifyMergeOrder.merge s left right hdr ta a b flip args.pc
    (by unfold SlotValid; decide) (by unfold SlotValid; decide)
    (by unfold VerifyMergeOrder.Separate; decide) args.leftPtr args.rightPtr args.leftNode
    args.rightNode args.header args.tree hh args.side).conseq le_rfl ?_
  rintro t ans c ⟨hp, ha, hr, hm, rfl⟩ _
  exact ⟨by rwa [args.returnAddr, hret] at hp, ha, hr, hm, by cases flip <;> decide, rfl, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsCalls
