import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestEnd
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestBegin
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestOwner
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestQuery
import ShrincsGolfCandidate.Bgs4.Machine.WidthMeter
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof CodebookHelpers
open private bgsBuildOwnerMem htParams_of_aligned ctrTable_of_aligned from ShrincsGolfCandidate.Bgs4.Machine.SignProof
open WidthSignForestContract
set_option maxRecDepth 13000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
variable [g : WidthLift.Gate WidthHooks.signMirror 0x1264#64]
include g

theorem of_owner (build : WidthSignForestOwner.Owner BgsOwnerBase.bgsBuildOwnerMaxSteps BgsOwnerBase.bgsBuildOwnerMaxCycles) : Contract := by
  intro sk msg raw s0 ready s gd ans ctr decode bound pc fc dig regs mem
  obtain ⟨s8,pre,b⟩ := WidthSignForestBegin.enter sk msg raw s0 ready s gd ans ctr decode bound pc fc dig regs mem
  let skSeed := skSeedOf sk
  let r := raw.extractLsb' 0 128
  let O := BgsOwnerBase.bgsBuildOwnerMaxSteps
  let C := BgsOwnerBase.bgsBuildOwnerMaxCycles
  have layers := WidthSignForestLayers.run O C build skSeed r ans gd decode BGS_R none [] s8
    (by decide) le_rfl (by simp) b.pc b.sp b.pos b.row b.next b.base b.cur b.leaves b.ccap b.dp b.ranks
    (fun _ h => nomatch h) b.stored b.flags
  have both : WidthLift.Run WidthImages.signImage s (bgsSignFtsM skSeed gd)
      (101+((BGS_T*(O+15)+1010)*BGS_R+10000))
      (fun t x c => End skSeed r ctr gd t x ∧ c.cycles≤160000000) := by
    unfold bgsSignFtsM
    refine (WidthLift.Run.steps_then pre (WidthLift.Run.bind layers (m₂:=10000) (P₂:=fun _ _ _ t x c => End skSeed r ctr gd t x ∧ c.cycles≤20000) ?_)).conseq le_rfl ?_
    · rintro t ⟨roots,ns⟩ _ ⟨htpc,ht18,ht22,len,buf,stored,flags,rg,frame,_,_⟩ _
      exact WidthSignForestEnd.finish skSeed r ctr gd roots ns t htpc ht18 ht22 len buf stored flags
        ((rg .x4 (by decide)).trans b.pos) ((rg .x2 (by decide)).trans b.sp)
        (htParams_of_aligned b.ht frame (by
          intro q hq
          simp only [WidthSignForestLayers.ranges,bgsBuildOwnerMem,MEMORY_BYTES,List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
        (ctrTable_of_aligned (by decide) b.counters frame (by
          intro q hq
          simp only [WidthSignForestLayers.ranges,bgsBuildOwnerMem,MEMORY_BYTES,List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
    · rintro t x c ⟨d,⟨_,_,c1,c2,⟨_,_,_,_,_,_,_,_,_,_,hcost⟩,_,⟨ht,hk⟩,_,rfl⟩,_,rfl⟩ _
      refine ⟨ht,?_⟩
      have small : (BGS_T*(C+15)+1010)*BGS_R≤159000000 := by decide
      simp only [WidthLift.plain,ExecCost.add]
      omega
  have actual := both.realize_cycles (K:=160000000) (by intro _ _ _ h _;exact h.2)
  rw [WidthSignForestQuery.trans_sign] at actual
  refine actual.conseq (by decide) ?_
  rintro t x cost ⟨⟨_,hx,_⟩,_,hc⟩ _
  exact ⟨hx,le_trans hc (by decide)⟩
#print axioms of_owner
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestRun
