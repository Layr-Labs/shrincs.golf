import ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsEntry
import ShrincsGolfCandidate.F139_2846.Machine.VerifyMergeOrder

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (reg_mem_of_subset)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev stack : Word := VerifyStart.stack - 288#64
abbrev firstSlot : Word := stack + 160#64
abbrev secondSlot : Word := stack + 136#64

abbrev firstRanges : List (Nat × Nat) :=
  VerifyMergeOrder.slotRanges firstSlot secondSlot ++ [(0x1000, 0x1040), (0x1180, 0x11a0)]

abbrev firstClobbers : List Reg :=
  [.x1, .x2, .x5, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
    .x23, .x28, .x29, .x30, .x31]

private def argsState : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c stack) }

shrincs_block firstArgs := symRunAux { noAlias := true } verify_block_21a8 0x21a8#64 23 argsState

private theorem first_header (u : Fin 32) :
    ((BinOp.eval (.w .srl) (BitVec.ofNat 64 u.val) 1#64) <<< 12) + 0x414#64 =
      w0BgsTopMerge 4 (u.val / 2) := by
  have := u.isLt
  interval_cases u.val <;> decide

private theorem first_side (u : Fin 32) :
    BitVec.ofNat 64 u.val &&& 1#64 = if u.val % 2 = 0 then 0#64 else 1#64 := by
  have := u.isLt
  interval_cases u.val <;> decide

/-- Combine the final BGS round's root and the signature's owner-tree sibling. -/
theorem first (s : MachineState) (u : Fin 32) (tree : Word) (cur sib : NodeC)
    (hpc : s.pc = 0x21a8#64) (hsp : s.getReg .x2 = stack)
    (hptr : s.getMem (stack + 88#64) = VerifyBgsEntry.decoded)
    (hpos : s.getMem VerifyBgsEntry.decoded = tree)
    (hu : (s.getWord32 (VerifyBgsEntry.decoded + 8#64)).signExtend 64 = BitVec.ofNat 64 u.val)
    (hsib : SlotAt s (WireSlots.chainAddr 49) sib)
    (h0 : s.getReg .x27 = (chainSlot cur).1)
    (h1 : s.getReg .x23 = (chainSlot cur).2.1)
    (h2 : s.getReg .x24 = (chainSlot cur).2.2) :
    SimRun verifyImage s (qQuery (reqBgsTopMerge4 (u.val / 2) tree
      (ordered u.val cur sib).1 (ordered u.val cur sib).2)) 60 (fun t a c =>
      t.pc = 0x2200#64 ∧ AnswerAt t a ∧
      t.getReg .x9 = BitVec.ofNat 64 u.val ∧ t.getReg .x23 = VerifyBgsEntry.decoded ∧
      t.getReg .x2 = stack ∧ MemEqOutside firstRanges s t ∧
      RegsPreserved firstClobbers s t ∧ c.cycles ≤ 189 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  let v := firstArgs.res.toState s
  have he : argsState.toState s 0x21a8#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  change s.getMem 16641464#64 = VerifyBgsEntry.decoded at hptr
  have ho : ∀ o ∈ firstArgs.res.st.obl, o.holds s := by
    simp (config := {decide := true}) [firstArgs.res, Oblig.holds, E.eval, Addr.eval, hptr]
  have hs := (symRunAux_sound { noAlias := true } verifyImage s verify_block_21a8 0x21a8#64 23 argsState
    firstArgs.res firstArgs codeAt_verify_block_21a8 ho).1
  rw [he] at hs
  have hm : MemEqOutside (VerifyMergeOrder.slotRanges firstSlot secondSlot) s v := by
    apply SymState.memEqOutside
    intro kv hk p hp
    have hl := hp (firstSlot.toNat, firstSlot.toNat + 24) (by simp)
    have hr := hp (secondSlot.toNat, secondSlot.toNat + 24) (by simp)
    simp only [firstArgs.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> intro he
    all_goals
      first | (rw [he] at hl; simp only [Addr.eval] at hl; exact hl.elim (by decide) (by decide)) |
        (rw [he] at hr; simp only [Addr.eval] at hr; exact hr.elim (by decide) (by decide))
  have hv : SlotAt v firstSlot cur := ⟨h0, h1, h2⟩
  have hv' : SlotAt v secondSlot sib := hsib
  have hword : v.getReg .x9 = BitVec.ofNat 64 u.val := by
    change (extractWord32 (s.getMem (s.getMem 16641464#64 + 8#64)) 0).signExtend 64 = _
    rw [hptr]
    exact hu
  have hHeader : v.getReg .x10 = w0BgsTopMerge 4 (u.val / 2) := by
    change ((BinOp.eval (.w .srl) (v.getReg .x9) 1#64) <<< 12) + 0x414#64 = _
    rw [hword, first_header]
  have hTree : v.getReg .x11 = tree := by
    change s.getMem (s.getMem 16641464#64) = _
    rw [hptr, hpos]
  let flip := decide (u.val % 2 ≠ 0)
  have hFlip : v.getReg .x14 = if flip then 1#64 else 0#64 := by
    change v.getReg .x9 &&& 1#64 = _
    rw [hword, first_side]
    by_cases h : u.val % 2 = 0 <;> simp [flip, h]
  have hlim : (w0BgsTopMerge 4 (u.val / 2)).toNat < 2 ^ 60 := by
    unfold w0BgsTopMerge
    simp only [BitVec.toNat_ofNat]
    omega
  have hq : VerifyMergeChain.request (w0BgsTopMerge 4 (u.val / 2)) tree
      (if flip then sib else cur) (if flip then cur else sib) =
    reqBgsTopMerge4 (u.val / 2) tree (ordered u.val cur sib).1 (ordered u.val cur sib).2 := by
    by_cases h : u.val % 2 = 0 <;> simp [flip, h, ordered, VerifyMergeChain.request, reqBgsTopMerge4]
  have hr := VerifyMergeOrder.merge v firstSlot secondSlot (w0BgsTopMerge 4 (u.val / 2))
    tree cur sib flip rfl (by unfold SlotValid; decide) (by unfold SlotValid; decide)
    (by unfold VerifyMergeOrder.Separate; decide) rfl rfl hv hv' hHeader hTree hlim hFlip
  rw [hq] at hr
  refine (SimRun.steps_then hs hr).conseq (by decide) ?_
  rintro t a c ⟨_, ⟨htPc, htAns, htRegs, htMem, rfl⟩, _, rfl⟩ _
  refine ⟨htPc.trans (by change 0x2200#64 &&& ~~~1#64 = 0x2200#64; decide),
    htAns, (htRegs .x9 (by decide)).trans hword, ?_,
    (htRegs .x2 (by decide)).trans rfl, ?_, ?_, ?_, rfl, rfl⟩
  · exact (htRegs .x23 (by decide)).trans hptr
  · exact (hm.mono (by intro p hp r hr; exact hp r (List.mem_append.mpr (Or.inl hr)))).trans htMem
  · exact (SymState.regsPreserved (st := firstArgs.res.st) (clob := firstClobbers) rfl s _).trans htRegs
      (fun _ h => h) (fun _ h => reg_mem_of_subset (by decide) h)
  · cases flip <;> decide

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTop
