import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChain
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChainSetup
import ShrincsGolfCandidate.F139_2846.Machine.SignChainReturn

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChainCall

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (reg_mem_of_subset)
open ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter (Args saved callerClobbers dispatch)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChain (guardStride edgeStride)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

open private guard_step edge_step guard_small edge_small from
  ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChain

abbrev frame (p q : Word) : List (Nat × Nat) :=
  SignBgsRunChainSetup.frame ++ SignChainLoop.workRanges p ++ [(q.toNat, q.toNat + 24)]

structure Returned (s t : MachineState) (p q : Word) (x : NodeC) : Prop where
  pc : t.pc = (s.getReg .x1 &&& ~~~1#64)
  slot : SlotAt t q x
  regs : RegsPreserved callerClobbers s t
  mem : MemEqOutside (frame p q) s t

def Post (s t : MachineState) (p q : Word) (x : NodeC) (length : Nat) (c : ExecCost) : Prop :=
  Returned s t p q x ∧ c.blocks = length ∧ c.calls = length ∧
    c.cycles ≤ 31 + 173 * length

private theorem run (s : MachineState) (p q ta stride : Word) (hdr : Nat → Word)
    (start stop : Nat) (node : NodeC) (hp : SlotValid p) (hq : SlotValid q)
    (hsep : treeStack.toNat ≤ p.toNat) (hle : start ≤ stop) (hstop : stop ≤ 12)
    (hpc : s.pc = sign_pc_chain)
    (harg : Args s p q treeStack (hdr 0) stride ta start stop node)
    (hstep : ∀ i ≤ stop, hdr i = hdr 0 + stride * BitVec.ofNat 64 i)
    (hsmall : ∀ i, (hdr i).toNat < 2 ^ 60) :
    SimRun signImage s (VerifyBgsRound.chain (fun i => SignChainQuery.request (hdr i) ta)
      start node (stop - start)) (28 + 35 * (stop - start))
      (fun t x c => Post s t p q x (stop - start) c) := by
  obtain ⟨u, hsu, huPc, huArgs, huP, huQ, huReg, huMem⟩ :=
    dispatch s p q treeStack (hdr 0) stride ta start stop node hpc (by omega) hle harg
  by_cases h : start = stop
  · subst stop
    rw [Nat.sub_self]
    have huPc' : u.pc = 0x32e0#64 := by simpa only [if_true] using huPc
    obtain ⟨t, hut, htPc, htSlot, htReg, htMem⟩ :=
      SignChainReturn.copy u p q node hp hq huPc' huP huQ huArgs.slot
    refine (SimRun.of_steps_val node (hsu.trans hut)).conseq (by decide) ?_
    rintro w x c ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨by rw [htPc, huReg .x1 (by decide)], htSlot,
      huReg.trans htReg (fun _ h => reg_mem_of_subset (by decide) h)
        (fun _ h => reg_mem_of_subset (by decide) h), ?_⟩, rfl, rfl, by decide⟩
    intro a ha
    exact (htMem a (fun rg hrg => ha rg (by simp [frame, hrg]))).trans
      (by simp only [MachineState.getMem, huMem])
  · have hh (i : Nat) (hi : i < stop) : hdr i + stride = hdr (i + 1) := by
      rw [hstep i (by omega), hstep (i + 1) (by omega), ← bv_ofNat_add i 1,
        BitVec.mul_add, BitVec.add_assoc]
      simp
    have huPc' : u.pc = 0x320c#64 := by simpa only [if_neg h] using huPc
    obtain ⟨v, huv, hvPc, hvState, hvSp, hvSave, hvReg, hvMem⟩ :=
      SignBgsRunChainSetup.prepare u p q (hdr 0) stride ta start stop node hp hsep
        (by omega) hstop huPc' huArgs huP
    rw [← hstep start hle] at hvState
    have hLoop := SignChainLoop.loop p ta stride hdr (stop - start) start node v hp (by omega)
      (fun i _ h₂ => hsmall i) (fun i _ h₂ => hh i (by omega))
      (by simpa only [if_neg (show stop - start ≠ 0 by omega)] using hvPc) hvState
    have hDone := hLoop.then_steps_var (M := 9)
      (Q := fun t x c => Returned s t p q x ∧ c = ⟨35 * (stop - start) + 9,
        173 * (stop - start) + 9, stop - start, stop - start⟩) (by
      rintro w x c ⟨hwPc, hwSlot, hwReg, hwMem, rfl⟩ _
      have hkeep := hwMem (saved treeStack) (by
        intro rg hrg
        simp only [SignChainLoop.workRanges, List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl
        · exact Or.inr (by decide)
        · exact Or.inr (by decide)
        · exact Or.inl (lt_of_lt_of_le (by decide : (saved treeStack).toNat < treeStack.toNat) hsep))
      obtain ⟨y, hwy, hyPc, hySp, hySave, hyReg, hyMem⟩ := SignChainReturn.restore w treeStack
        (s.getReg .x8) (by decide) hwPc ((hwReg .x2 (by decide)).trans hvSp)
        (hkeep.trans (hvSave.trans (huReg .x8 (by decide))))
      have hyP : y.getReg .x17 = p :=
        (hyReg .x17 (by decide)).trans ((hwReg .x17 (by decide)).trans hvState.ptr)
      have hyQ : y.getReg .x6 = q :=
        (hyReg .x6 (by decide)).trans ((hwReg .x6 (by decide)).trans ((hvReg .x6 (by decide)).trans huQ))
      obtain ⟨t, hyt, htPc, htSlot, htReg, htMem⟩ := SignChainReturn.copy y p q x hp hq
        hyPc hyP hyQ (by simpa only [SlotAt, hyMem] using hwSlot)
      have hyRa : y.getReg .x1 = s.getReg .x1 :=
        (hyReg .x1 (by decide)).trans ((hwReg .x1 (by decide)).trans
          ((hvReg .x1 (by decide)).trans (huReg .x1 (by decide))))
      have hRegs : RegsPreserved callerClobbers s t := by
        intro r hr
        have htc : r ∉ [.x10, .x11, .x12] := fun hm => hr (reg_mem_of_subset (by decide) hm)
        rw [htReg r htc]
        by_cases h₂ : r = .x2
        · subst r
          exact hySp.trans harg.stack.symm
        by_cases h₈ : r = .x8
        · subst r
          exact hySave
        have hyc : r ∉ [.x2, .x8] := by simp [h₂, h₈]
        have hwc : r ∉ SignChainLoop.clobbers := by simp at hr ⊢; tauto
        have hvc : r ∉ SignBgsRunChainSetup.clobbers := by simp at hr ⊢; tauto
        have huc : r ∉ [.x6, .x17] := fun hm => hr (reg_mem_of_subset (by decide) hm)
        rw [hyReg r hyc, hwReg r hwc, hvReg r hvc, huReg r huc]
      have hMem : MemEqOutside (frame p q) s t := by
        intro a ha
        have h' : MemEqOutside [(q.toNat, q.toNat + 24)] w t :=
          fun b hb => (htMem b hb).trans (hyMem b)
        have hm := (hvMem.append hwMem).append h'
        exact (hm a ha).trans (by simp only [MachineState.getMem, huMem])
      exact ⟨9, 9, t, le_rfl, hwy.trans hyt, ⟨htPc.trans (congrArg (· &&& ~~~1#64) hyRa),
        htSlot, hRegs, hMem⟩, rfl⟩)
    refine (SimRun.steps_then (hsu.trans huv) hDone).conseq (by omega) ?_
    rintro t x c ⟨d, ⟨ht, rfl⟩, _, rfl⟩ _
    exact ⟨ht, by simp [ExecCost.add], by simp [ExecCost.add], by simp [ExecCost.add]; omega⟩

theorem call_guard (s : MachineState) (p q ta : Word) (r o l start stop : Nat) (node : NodeC)
    (hp : SlotValid p) (hq : SlotValid q) (hsep : treeStack.toNat ≤ p.toNat)
    (hle : start ≤ stop) (hstop : stop ≤ 12) (hpc : s.pc = sign_pc_chain)
    (harg : Args s p q treeStack (w0BgsGuard r o l 0) guardStride ta start stop node) :
    SimRun signImage s (VerifyBgsRound.chain (fun i => reqBgsGuard r o l i ta)
      start node (stop - start)) (28 + 35 * (stop - start))
      (fun t x c => Post s t p q x (stop - start) c) :=
  run s p q ta guardStride (w0BgsGuard r o l) start stop node hp hq hsep hle hstop hpc harg
    (fun i hi => guard_step r o l i (by omega)) (guard_small r o l)

theorem call_edge (s : MachineState) (p q ta : Word) (r o d i start stop : Nat) (node : NodeC)
    (hp : SlotValid p) (hq : SlotValid q) (hsep : treeStack.toNat ≤ p.toNat)
    (hle : start ≤ stop) (hstop : stop ≤ 12) (hpc : s.pc = sign_pc_chain)
    (harg : Args s p q treeStack (w0BgsEdge r o d i 0) edgeStride ta start stop node) :
    SimRun signImage s (VerifyBgsRound.chain (fun k => reqBgsEdge r o d i k ta)
      start node (stop - start)) (28 + 35 * (stop - start))
      (fun t x c => Post s t p q x (stop - start) c) :=
  run s p q ta edgeStride (w0BgsEdge r o d i) start stop node hp hq hsep hle hstop hpc harg
    (fun k hk => edge_step r o d i k (by omega)) (edge_small r o d i)

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChainCall
