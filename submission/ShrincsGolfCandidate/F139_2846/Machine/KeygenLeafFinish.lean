import ShrincsGolfCandidate.F139_2846.Machine.KeygenCompress
import ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafEndpoint
import ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafFrame
import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafFinish

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafEndpoint
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 8000

abbrev savedClobbers : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]
abbrev clobbers : List Reg := KeygenTreeBase.callClobbers ++ savedClobbers

shrincs_block compressCall := symRun {} keygen_block_1280 0x1280#64 5

private theorem compression_slots (s : MachineState) (ends : Fin 20 → NodeC)
    (h : ∀ i : Fin 20, EndpointAt s i.val (ends i)) :
    ∀ i : Fin 48, 0 < i.val → ∀ hi : i.val < 41,
      s.getMem (0x11a0#64 + BitVec.ofNat 64 (8 * i.val)) =
        let c : Fin 20 := ⟨(i.val - 1) / 2, by omega⟩
        let w := wotsSlotWords (ends c)
        if (i.val - 1) % 2 = 0 then w.1 else w.2 := by
  intro i hi hMax
  let c : Fin 20 := ⟨(i.val - 1) / 2, by omega⟩
  have hBase : (0x11a0#64 : Word) = BitVec.ofNat 64 0x11a0 := rfl
  change _ = if (i.val - 1) % 2 = 0 then (nodeCWords (ends c)).1 else (nodeCWords (ends c)).2
  split
  · rename_i hEven
    rw [hBase, bv_ofNat_add]
    have hAddr : 0x11a0 + 8 * i.val = 0x11a8 + 16 * c.val := by dsimp [c]; omega
    rw [hAddr]
    exact (h c).1
  · rename_i hOdd
    rw [hBase, bv_ofNat_add]
    have hAddr : 0x11a0 + 8 * i.val = 0x11a8 + 16 * c.val + 8 := by dsimp [c]; omega
    rw [hAddr, ← bv_ofNat_add]
    exact (h c).2

/-- Compress the accumulated endpoints, convert the result to NodeM, and
    return from the WOTS leaf call while retaining the raw HASH answer. -/
theorem run (s caller : MachineState) (p : Word) (lf : Nat) (ends : Fin 20 → NodeC)
    (hp : KeygenLeafFrame.StackValid p) (hl : lf < 256)
    (hpc : s.pc = 0x1280#64) (h : LoopRegs s p lf 20 (wotsOverflowMask ends))
    (hEnds : ∀ i : Fin 20, EndpointAt s i.val (ends i)) (hSave : KeygenLeafFrame.SavedAt s p caller) :
    SimRun keygenImage s (qQuery (reqWotsCompress 20 (by decide) 3 lf 0 ends)) 78
      (fun t ans c =>
        t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = p + 688#64 ∧
        AnswerAt t ans ∧ t.getReg .x10 = (merkleWords ans).1 ∧
        t.getReg .x11 = (merkleWords ans).2 ∧ RegsPreserved clobbers s t ∧
        (∀ j : Fin 11, t.getReg (KeygenLeafFrame.savedReg j) = caller.getReg (KeygenLeafFrame.savedReg j)) ∧
        MemEqOutside [(0x1180, 0x11a0), (0x11a0, 0x1320)] s t ∧ c = ⟨78, 866, 6, 1⟩) := by
  let u := compressCall.res.toState s
  have ho : compressCall.res.obligs s := by simp [Result.obligs, compressCall.res, Oblig.all]
  have hCall : Steps keygenImage s 4 4 u :=
    symRun_sound compressCall codeAt_keygen_block_1280 s hpc ho
  have hCallRegs : RegsPreserved [.x1, .x10, .x11] s u :=
    Base.SymState.regsPreserved (st := compressCall.res.st) rfl s _
  have hRun := KeygenCompress.hash_endpoints u lf hl ends rfl h.leaf h.bits
    (compression_slots u ends (fun i => hEnds i))
  have hTail := hRun.then_steps_var (M := 34)
    (Q := fun t ans c => t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = p + 688#64 ∧
      AnswerAt t ans ∧ t.getReg .x10 = (merkleWords ans).1 ∧ t.getReg .x11 = (merkleWords ans).2 ∧
      RegsPreserved clobbers s t ∧
      (∀ j : Fin 11, t.getReg (KeygenLeafFrame.savedReg j) = caller.getReg (KeygenLeafFrame.savedReg j)) ∧
      MemEqOutside [(0x1180, 0x11a0), (0x11a0, 0x1320)] s t ∧ c = ⟨74, 862, 6, 1⟩) (by
    rintro v ans c ⟨hvPc, hv0, hv1, hv2, hv3, hvReg, hvMem, rfl⟩ _
    have hvPc' : v.pc = 0x1290#64 := by
      have huRa : u.getReg .x1 = 0x1290#64 := rfl
      rw [hvPc, huRa]
      decide
    have hvAns : AnswerAt v ans := ⟨hv0, hv1, hv2, hv3⟩
    obtain ⟨w, hwSteps, hwPc, hw0, hw1, hwReg, hwMem⟩ := leaf_words v ans hvPc' hvAns
    have hwSp := (hwReg .x2 (by decide)).trans ((hvReg .x2 (by decide)).trans h.stack)
    have hwSave : KeygenLeafFrame.SavedAt w p caller := by
      intro i
      rw [hwMem, hvMem _ (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have hLow := hp.1
        have hHi := hp.2.2
        have hi := i.isLt
        unfold MEMORY_BYTES at hHi
        rcases hr with rfl | rfl <;> right <;>
          simp only [Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega)]
      exact hSave i
    obtain ⟨t, htSteps, htPc, htSp, htSave, htReg, htMem⟩ :=
      KeygenLeafFrame.finish w caller p hp hwPc hwSp hwSave
    have htAns : AnswerAt t ans := by simpa only [AnswerAt, htMem, hwMem] using hvAns
    refine ⟨34, 43, t, le_rfl, hwSteps.trans htSteps, htPc, htSp, htAns,
      (htReg .x10 (by decide)).trans hw0, (htReg .x11 (by decide)).trans hw1, ?_, htSave, ?_, rfl⟩
    · exact hCallRegs.trans (hvReg.trans (hwReg.trans htReg
        (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => reg_mem_of_subset (by decide) x))
        (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => x))
        (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => x)
    · intro a ha
      rw [htMem, hwMem, hvMem _ (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> apply ha <;> simp)]
      rfl)
  refine (SimRun.steps_then hCall hTail).conseq le_rfl ?_
  rintro t ans c ⟨_, ⟨htPc, htSp, htAns, ht0, ht1, htReg, htSave, htMem, rfl⟩, _, rfl⟩ _
  exact ⟨htPc, htSp, htAns, ht0, ht1, htReg, htSave, htMem, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafFinish
