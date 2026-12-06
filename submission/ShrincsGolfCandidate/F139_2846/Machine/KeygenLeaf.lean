import ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedWrapper
import ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafFinish

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenLeaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeIdeal

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

private theorem widenFrame {s t : MachineState} {rs : List (Nat × Nat)} (sp : Nat)
    (h : MemEqOutside rs s t)
    (hb : ∀ r ∈ rs, (0x1000 ≤ r.1 ∧ r.2 ≤ 0x1320) ∨ (sp - 736 ≤ r.1 ∧ r.2 ≤ sp)) :
    MemEqOutside (frame sp 0) s t := by
  apply h.mono
  intro w hw r hr
  rcases hb r hr with hh | hh
  · have := hw (0x1000, 0x1320) (by simp [frame])
    simp only [Prod.fst, Prod.snd] at this
    omega
  · have := hw (sp - 736, sp) (by simp [frame])
    simp only [Prod.fst, Prod.snd] at this
    omega

private theorem callerRegs {s t : MachineState}
    (hsp : t.getReg .x2 = s.getReg .x2)
    (hs : ∀ i : Fin 11, t.getReg (KeygenLeafFrame.savedReg i) = s.getReg (KeygenLeafFrame.savedReg i))
    (hr : RegsPreserved KeygenLeafFinish.clobbers s t) : RegsPreserved callClobbers s t := by
  intro r h
  by_cases hm : r ∈ KeygenLeafFinish.savedClobbers
  · simp only [KeygenLeafFinish.savedClobbers, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs 10
    · exact hsp
    · exact hs 9
    · exact hs 8
    · exact hs 7
    · exact hs 6
    · exact hs 5
    · exact hs 4
    · exact hs 3
    · exact hs 2
    · exact hs 1
    · exact hs 0
  · exact hr r (by simpa only [KeygenLeafFinish.clobbers, List.mem_append, not_or] using And.intro h hm)

/-- Run the keygen WOTS leaf from prologue through the endpoint compression
    and the return to its XMSS caller. -/
theorem run : LeafRun := by
  intro s seed lf sp hl hSpLow hSpHigh hAlign hpc hsp hLf hSeed0 hSeed1
  let p := BitVec.ofNat 64 (sp - 688)
  let w := BitVec.ofNat 64 (sp - 720)
  have hspBound := bigStack_lt sp hSpHigh
  have hp : p.toNat = sp - 688 := bv_ofNat_toNat_of_lt (by omega)
  have hw : w.toNat = sp - 720 := bv_ofNat_toNat_of_lt (by omega)
  have hLeafFrame : KeygenLeafFrame.StackValid p := by
    unfold KeygenLeafFrame.StackValid
    rw [hp]
    omega
  have hChainFrame : KeygenChainSetup.StackValid p := by
    unfold KeygenChainSetup.StackValid
    rw [hp]
    omega
  have hSeedFrame : KeygenSeedWrapper.StackValid w := by
    unfold KeygenSeedWrapper.StackValid
    rw [hw]
    omega
  have hParent : p + 688#64 = BitVec.ofNat 64 sp := by
    rw [show (688#64 : Word) = BitVec.ofNat 64 688 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hStack : w + 32#64 = p := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hArray : w + 80#64 = p + 48#64 := by
    rw [← hStack, BitVec.add_assoc]
    rfl
  obtain ⟨u, hEnter, huPc, huRa, huSp, huLf, huLfKeep, huArg, huPtr, huSaved, huReg, huMem⟩ :=
    KeygenLeafFrame.enter s p hLeafFrame (hsp.trans hParent.symm) hpc
  have huMem' := widenFrame sp huMem (fun r hr => by
    rcases List.mem_singleton.mp hr with rfl
    right; simp only [Prod.fst, Prod.snd, hp]; omega)
  have huSeed (a : Word) (ha : a.toNat < 0x1000) : u.getMem a = s.getMem a := by
    apply huMem'
    intro r hr
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> left <;> simp <;> omega
  have hSeeds := KeygenSeedWrapper.run u w seed lf hSeedFrame hl huPc (huSp.trans hStack.symm)
    (huLf.trans hLf) (huArg.trans hArray.symm)
    ((huSeed _ (by decide)).trans hSeed0) ((huSeed _ (by decide)).trans hSeed1)
  have hRun := hSeeds.bind_accumulate (ideal₂ := fun a => do
      let ends ← KeygenIdeal.endpoints lf a.1 a.2 20 0
      qQuery (reqWotsCompress 20 (by decide) 3 lf 0 ends)) (m₂ := 49909)
      (P := fun t a c => Post s sp 0 t a c ∧ c.cycles + 17 ≤ 250000) (by
    rintro v ⟨pairs, ext⟩ c ⟨hvPc, hvReg, hvMem, hvSeeds, rfl⟩ _
    have hvPc' : v.pc = 0x11c0#64 := by rw [hvPc, huRa]; rfl
    have hvSp := (hvReg .x2 (by decide)).trans huSp
    obtain ⟨x, hxSteps, hxPc, hxLoop, hxRegs, hxMem⟩ :=
      KeygenLeafEndpoint.init v p lf hl hvPc' hvSp
        ((hvReg .x8 (by decide)).trans (huLfKeep.trans hLf))
        ((hvReg .x19 (by decide)).trans huPtr)
    have hxSeeds : KeygenLeafLoop.SeedsAt x p pairs ext := by
      intro i
      simpa only [KeygenSeedMix.seedHalf, seedNodeCFromPairExt, KeygenChainStep.SlotAt, hxMem,
        hArray, Nat.zero_add, KeygenLeafEndpoint.seedAddress, BitVec.add_assoc,
        show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add] using hvSeeds i
    have hEnds := KeygenLeafLoop.loop p lf 0 20 x 0#64 pairs ext hChainFrame
      (by rw [hp]; omega) (by decide) (by simpa using hxPc) hxLoop hxSeeds
    have hEnd := hEnds.bind_accumulate
      (ideal₂ := fun ends => qQuery (reqWotsCompress 20 (by decide) 3 lf 0#64 ends)) (m₂ := 78)
      (P := fun t a c => Post s sp 0 t a c ∧ c.cycles + 11 + 2484 + 17 ≤ 250000 ∧
        c.blocks ≤ 1386) (by
      rintro y ends d ⟨hyPc, hyLoop, hyAt, hyReg, hyMem, rfl⟩ _
      rw [KeygenLeafLoop.maskAfter_zero] at hyLoop
      have hyAt' : ∀ i : Fin 20, KeygenLeafEndpoint.EndpointAt y i.val (ends i) := by
        simpa only [Nat.zero_add] using hyAt
      have hySaved : KeygenLeafFrame.SavedAt y p s := by
        intro j
        have hj := j.isLt
        have hh := hSpHigh
        unfold MEMORY_BYTES at hh
        have hAddr : (p + BitVec.ofNat 64 (600 + 8 * j.val)).toNat = sp - 688 + 600 + 8 * j.val := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hp]
          omega
        rw [hyMem _ (by
          intro r hr
          simp only [KeygenLeafLoop.frame, KeygenChain.frame, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> right <;> simp only [Prod.snd, hAddr, hp] <;> omega),
          hxMem, hvMem _ (by
            intro r hr
            simp only [KeygenSeedWrapper.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> right <;> simp only [Prod.snd, hAddr, hw] <;> omega)]
        exact huSaved j
      refine (KeygenLeafFinish.run y s p lf ends hLeafFrame hl hyPc hyLoop hyAt' hySaved).conseq le_rfl ?_
      rintro t a f ⟨htPc, htSp, htAns, ht0, ht1, htReg, htSave, htMem, rfl⟩ _
      have hReg : RegsPreserved KeygenLeafFinish.clobbers s t := by
        intro r hr
        have h₁ : r ∉ [.x1, .x2, .x8, .x11, .x19] := fun hm =>
          hr (reg_mem_of_subset (by decide) hm)
        have h₂ : r ∉ KeygenSeedWrapper.clobbers := fun hm => hr (reg_mem_of_subset (by decide) hm)
        have h₃ : r ∉ [.x9, .x10, .x11, .x20, .x21, .x22, .x23, .x24, .x25] := fun hm =>
          hr (reg_mem_of_subset (by decide) hm)
        have h₄ : r ∉ KeygenLeafLoop.chainClobbers := fun hm => hr (reg_mem_of_subset (by decide) hm)
        rw [htReg r hr, hyReg r h₄, hxRegs r h₃, hvReg r h₂, huReg r h₁]
      have hMem : MemEqOutside (frame sp 0) s t := by
        intro b hb
        rw [(widenFrame sp htMem (by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> left <;> decide)) b hb,
          (widenFrame sp hyMem (by
            intro r hr
            simp only [KeygenLeafLoop.frame, KeygenChain.frame, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · left; decide
            · left; decide
            · right; simp only [Prod.fst, Prod.snd, hp]; omega
            · left; decide)) b hb, hxMem,
          (widenFrame sp hvMem (by
            intro r hr
            simp only [KeygenSeedWrapper.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · left; decide
            · right; simp only [Prod.fst, Prod.snd, hw]; omega)) b hb, huMem' b hb]
      exact ⟨⟨htPc, htAns, ht0, ht1, callerRegs (htSp.trans (hParent.trans hsp.symm)) htSave hReg,
        hMem, by decide, by decide⟩, by decide, by decide⟩)
    refine (SimRun.steps_then hxSteps hEnd).conseq (by decide) ?_
    rintro t a cc ⟨d, ⟨hPost, hCy, hBlocks⟩, _, rfl⟩ _
    exact ⟨⟨hPost.pc, hPost.answer, hPost.low, hPost.high, hPost.regs, hPost.mem,
      by
        have := hPost.cycles_le
        change 2484 + (11 + d.cycles) ≤ 260000
        omega,
      by
        change 11 + (0 + d.blocks) ≤ 1397
        omega⟩,
      by simpa [ExecCost.add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hCy⟩)
  have hFinal := SimRun.steps_then hEnter hRun
  have hIdeal : leafAnswer seed lf =
      (KeygenSeedWrapper.seedAnswers seed lf >>= fun a => do
        let ends ← KeygenIdeal.endpoints lf a.1 a.2 20 0
        qQuery (reqWotsCompress 20 (by decide) 3 lf 0 ends)) := by
    simp only [leafAnswer, KeygenSeedWrapper.seedAnswers, bind_assoc, pure_bind]
  rw [hIdeal]
  refine hFinal.conseq (by decide) ?_
  rintro t a c ⟨d, ⟨hPost, hCy⟩, _, rfl⟩ _
  refine ⟨⟨hPost.pc, hPost.answer, hPost.low, hPost.high, hPost.regs, hPost.mem, ?_, ?_⟩, ?_⟩
  · change 17 + d.cycles ≤ 260000
    omega
  · simpa [ExecCost.add] using hPost.blocks_le
  · simpa [ExecCost.add, Nat.add_comm] using hCy

end ShrincsGolfCandidate.F139_2846.Machine.KeygenLeaf
