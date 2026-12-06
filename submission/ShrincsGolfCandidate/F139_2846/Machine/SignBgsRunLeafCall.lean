import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafCall

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (chainSlot)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

abbrev guardSlot : Word := 0xfff228#64
abbrev childSlot : Word := 0xfff240#64
abbrev frame : List (Nat × Nat) := [(0xfff228, 0xfff240)]

private def init : SymState :=
  { SymState.init with regs := { RegFile.init with r2 := .c treeStack, r24 := .c digest } }

shrincs_block call := pathRun {} signImage sign_pc_merge_c 10 0x2e24#64 init

private abbrev callClobbers : List Reg := [.x1, .x2, .x10, .x11, .x12, .x13, .x24]

private theorem prefixFrame (s : MachineState) : MemEqOutside frame s (call.res.toState s) := by
  apply SymState.memEqOutside s
  intro kv hk a ha he
  have hc : call.res.st.mem.all (fun kv => kv.1.base.isNone &&
      decide (0xfff228 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0xfff240)) = true := rfl
  have hh := List.all_eq_true.mp hc kv hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hn := Option.isNone_iff_eq_none.mp hh.1
  have he' : a = kv.1.off := by simpa [Addr.eval, hn] using he
  have h := ha (0xfff228, 0xfff240) (by simp [frame])
  rw [he'] at h
  omega

/-- At the shared guarded/guardless leaf path, marshal the two ordered
nodes, execute the leaf compression, and return to the leaf-answer stores. -/
theorem hash_leaf (s : MachineState) (ta : Word) (r o l : Nat) (guard child : NodeC)
    (href : s.pc = 0x2e24#64) (hsp : s.getReg .x2 = treeStack)
    (hd : s.getReg .x24 = digest) (hta : s.getMem digest = ta)
    (hh : s.getReg .x25 + 8#64 = w0BgsLeaf r o l)
    (hg0 : s.getReg .x14 = (chainSlot guard).1)
    (hg1 : s.getReg .x13 = (chainSlot guard).2.1)
    (hg2 : s.getReg .x12 = (chainSlot guard).2.2)
    (hc : SlotAt s childSlot child) :
    SimRun signImage s (qQuery (reqBgsLeaf r o l ta guard child)) 34 (fun t ans c =>
      t.pc = 0x2e48#64 ∧ AnswerAt t ans ∧ t.getReg .x2 = treeStack ∧
        t.getReg .x24 = digest ∧
        RegsPreserved (callClobbers ++ VerifyMergeChain.clobbers) s t ∧
        MemEqOutside (frame ++ hashFrame) s t ∧ c = ⟨34, 163, 1, 1⟩) := by
  let u := call.res.toState s
  have hInit : init.toState s 0x2e24#64 = s := by
    refine MachineState.ext' ?_ rfl rfl href.symm rfl rfl rfl rfl
    funext reg
    cases reg <;> first | rfl | exact hsp.symm | exact hd.symm
  have hs := (pathRun_sound {} signImage sign_pc_merge_c s 10 0x2e24#64 init
    call.res call (by simp [call.res])).1
  rw [hInit] at hs
  have hsteps : Steps signImage s 9 9 u := hs
  have hg : SlotAt u guardSlot guard := ⟨hg0, hg1, hg2⟩
  have hChild : SlotAt u childSlot child := by
    obtain ⟨h0, h1, h2⟩ := hc
    exact ⟨(prefixFrame s _ (by simp (config := {decide := true}))).trans h0,
      (prefixFrame s _ (by simp (config := {decide := true}))).trans h1,
      (prefixFrame s _ (by simp (config := {decide := true}))).trans h2⟩
  have hCall := SignBgsRunQueries.leaf_merge u guardSlot childSlot ta r o l guard child rfl
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    rfl rfl hg hChild hh hta
  refine (SimRun.steps_then hsteps hCall).conseq le_rfl ?_
  rintro t ans c ⟨c', hp, _, rfl⟩ _
  obtain ⟨htpc, htAns, htRegs, htFrame, rfl⟩ := hp
  have hRegs : RegsPreserved callClobbers s u :=
    Base.SymState.regsPreserved (st := call.res.st) rfl s _
  have hret : u.getReg .x1 = 0x2e48#64 := rfl
  have hre : u.getReg .x1 &&& ~~~1#64 = 0x2e48#64 := by rw [hret]; decide
  refine ⟨htpc.trans hre,
    htAns, htRegs .x2 (by decide), htRegs .x24 (by decide), ?_, (prefixFrame s).append htFrame, rfl⟩
  exact hRegs.trans htRegs (fun _ h => List.mem_append.mpr (.inl h))
    (fun _ h => List.mem_append.mpr (.inr h))

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafCall
