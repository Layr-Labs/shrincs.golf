import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestLayers
import ShrincsGolfCandidate.Bgs4.Machine.WidthOwner
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestOwner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof
open private bgsBuildOwnerMem bgsBuildOwnerClob sigOutsidePreserved_of_bgsTree from ShrincsGolfCandidate.Bgs4.Machine.SignProof
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
def Owner (ownerSteps ownerCycles : Nat) : Prop :=
∀ (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
        (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
        (rNextPtr : Word) (s : MachineState),
      pos < 2 ^ 37 → layer < BGS_R → owner < BGS_T →
      (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt rNextPtr rs s ∧
        (rNextPtr = ADDR_RNEXT ∨ rNextPtr = ADDR_RCUR)) →
      (rNext = none → rNextPtr = 0#64) →
      (∀ tl, targetLeaf = some tl → tl < BGS_T ∧ sigBase + 7 ≤ TOTAL_NODES ∧
        (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧
          ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (d j).val) ∧
        (∀ idx, sigBase ≤ idx → idx < sigBase + 7 →
          (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) = false)) →
      s.pc = SG_PC_bgs_build_owner →
      s.getReg .x2 = SP_INIT →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
      s.getReg .x18 = rNextPtr →
      s.getReg .x19 = (match targetLeaf with | none => 0xffffffffffffffff#64 | some tl => BitVec.ofNat 64 tl) →
      s.getReg .x20 = BitVec.ofNat 64 sigBase →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      CCapTableAt s →
      WidthLift.Run WidthImages.signImage s (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) ownerSteps
        (fun t res cost =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          RegsPreserved bgsBuildOwnerClob s t ∧
          MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem) s t ∧
          (targetLeaf = none → SigOutsidePreserved 0 0 s t) ∧
          (∀ tl, targetLeaf = some tl →
            res.2.length = 7 ∧
            SigOutsidePreserved sigBase (sigBase + 7) s t ∧
            (∀ j (hj : j < res.2.length), SigNodeAt t (sigBase + j) res.2[j])) ∧
          cost.steps ≤ ownerSteps ∧ cost.cycles ≤ ownerCycles)
variable [WidthLift.Gate WidthHooks.signMirror 0x1b68#64]
 [WidthLift.Gate WidthHooks.signMirror 0x1c78#64] [WidthLift.Gate WidthHooks.signMirror 0x1e38#64]
 [WidthLift.Gate WidthHooks.signMirror (SG_PC_run_chain+92#64)]
theorem build : Owner BgsOwnerBase.bgsBuildOwnerMaxSteps BgsOwnerBase.bgsBuildOwnerMaxCycles := fun skSeed pos layer owner sigBase rNext targetLeaf cw rNextPtr s
      _ hlayer _ hrn hrn0 htgt hpc hsp hs0 hs1 hs2 hs3 hs4 hsk0 hsk1 hccap => by
    have hbo := WidthOwner.bgsBuildOwner_spec skSeed pos layer owner sigBase rNext targetLeaf cw rNextPtr s
      (by unfold BGS_R at hlayer; omega)
      (fun rs hrs => by
        obtain ⟨hlen, hrb, hptr⟩ := hrn rs hrs
        refine ⟨hlen, fun i hi => ?_, hptr⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact hrb.2 i hi)
      hrn0 htgt hpc
      (by rw [hsp]; decide)
      (by rw [hsp]; decide)
      (by rw [hsp]; decide)
      hs0 hs1 hs2 hs3 hs4 ⟨hsk0, hsk1⟩ hccap
    refine hbo.conseq le_rfl ?_
    rintro t res cost ⟨htpc, ht14, ht15, ht16, hregs, hma, hnone, hsome, hst, hcy⟩ _
    refine ⟨htpc, ht14, ht15, ht16, hregs, ?_,
      fun hn => sigOutsidePreserved_of_bgsTree (hnone hn),
      fun tl htl => by
        obtain ⟨hlen, hreg, hsaved⟩ := hsome tl htl
        refine ⟨hlen, sigOutsidePreserved_of_bgsTree hreg, fun j hj => ?_⟩
        have h := hsaved j hj
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h,
      hst, hcy⟩
    have hsp_nat : (s.getReg .x2).toNat = MEMORY_BYTES := by rw [hsp]; decide
    intro a hal _ hout
    refine hma a hal (fun r' hr' => ?_)
    simp only [BgsOwnerBase.bgsBuildOwnerMem, BgsOwnerBase.bgsBuildOwnerScratchMem,
      hsp_nat, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hout (0x0050, 0x0c00) (by simp)
    · exact hout (MEMORY_BYTES - 128, MEMORY_BYTES) (by simp [bgsBuildOwnerMem])
    · exact hout (0x1000, 0x1040) (by simp [bgsBuildOwnerMem])
    · exact hout (0x1200, 0x1220) (by simp [bgsBuildOwnerMem])
    · have h := hout (0x1600, 0x1740) (by simp [bgsBuildOwnerMem]); omega
    · exact hout (0x2a00, 0x2a10) (by simp [bgsBuildOwnerMem])

#print axioms build
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestOwner
