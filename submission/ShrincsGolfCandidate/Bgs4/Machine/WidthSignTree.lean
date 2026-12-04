import ShrincsGolfCandidate.Bgs4.Machine.WidthSignHtState
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildTree
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildTyped
import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorLayout
import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorInstances
import ShrincsGolfCandidate.Bgs4.Machine.WidthMeter

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof
open private htBuildTreeClob htBuildTreeMem htHeight_le_10 HighMemEqOutside sigOutsidePreserved_of_buildTree from ShrincsGolfCandidate.Bgs4.Machine.SignProof
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
variable [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+148#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+496#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+740#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_run_chain+92#64)]
theorem tree
    (skSeed : BitVec 128) (l tree leaf sigBase : Nat) (vf : Nat → Nat) (s : MachineState)
    (hl : l < D_LAYERS) (htree : tree<2^htTreeBits l) (hleaf : leaf < 2 ^ htHeight l) (hsb : sigBase + htL l + htHeight l ≤ TOTAL_NODES)
    (hpc : s.pc = SG_PC_ht_build_tree)
    (hsp : s.getReg .x2 = SP_INIT)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 l)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 (htHeight l))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL l))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW l - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hvf : ∀ ci < htL l, vf ci ≤ htW l - 1 ∧ (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hhiZ : ∀ idx, sigBase ≤ idx → idx < sigBase + htL l + htHeight l →
      (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) = false) :
    SimRun WidthImages.signImage s (WidthProjected.run (treehashM skSeed l tree (some leaf) (some vf) (htHeight l) 0))
      WidthSignHt.treeLimit
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        res.2.1.length = htHeight l ∧
        res.2.2.length = htL l ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved htBuildTreeClob s t ∧
        HighMemEqOutside htBuildTreeMem s t ∧
        SigOutsidePreserved sigBase (sigBase + htL l + htHeight l) s t ∧
        (∀ j (hj : j < res.2.2.length), SigNodeAt t (sigBase + j) res.2.2[j]) ∧
        (∀ j (hj : j < res.2.1.length), SigNodeAt t (sigBase + htL l + j) res.2.1[j]) ∧
        cost.steps ≤ WidthSignHt.treeLimit ∧
        cost.cycles ≤ WidthSignHt.treeLimit) := by
  have hst_le : BuildTree.htBuildTreeMaxSteps (htHeight l) ≤ BuildTree.htBuildTreeMaxSteps 10 := by
    unfold D_LAYERS at hl; interval_cases l <;> decide
  have hcy_le : BuildTree.htBuildTreeMaxCycles (htHeight l) ≤ BuildTree.htBuildTreeMaxCycles 10 := by
    unfold D_LAYERS at hl; interval_cases l <;> decide
  have hbt := WidthBuild.tree WidthHooks.mirrorBuildTree
    skSeed l tree (htHeight l) sigBase (some leaf) (some vf)
    (by unfold D_LAYERS at hl; omega)
    (by unfold D_LAYERS at hl; interval_cases l <;> decide)
    (htHeight_le_10 l)
    (fun tl h => by injection h with h; subst h; exact hleaf)
    s hpc
    (by rw [hsp]; decide)
    (by rw [hsp]; decide)
    (by rw [hsp]; decide)
    hs1 hs2 hs3 hs4 hs5 hs10 hs11 hsk0 hsk1
    (fun tl h => by
      injection h with h; subst h
      exact ⟨hsb, fun idx hlo hhi _ => hhiZ idx hlo hhi, vf, rfl, hvf⟩)
  have real := hbt.realize_cycles (K:=BuildTree.htBuildTreeMaxCycles 10) (by
    rintro t a d ⟨_,_,_,_,_,_,_,_,hc⟩ _; exact hc.trans hcy_le)
  have typed := WidthBuild.trans_tree skSeed ⟨l,hl⟩ ⟨tree,htree⟩ leaf vf (fun ci hi => (hvf ci hi).1)
  rw [typed] at real
  refine real.conseq le_rfl ?_
  rintro t res cost ⟨⟨d,htpc,ht14,ht15,ht16,hregs,hmf,hsome,_,_⟩,hstReal,hcyReal⟩ _
  obtain ⟨hlen1, hlen2, hch, hau⟩ := hsome leaf rfl
  refine ⟨htpc, hlen1, hlen2, ht14, ht15, ht16, hregs, ?_, sigOutsidePreserved_of_buildTree hmf.2.2,
    fun j hj => by
      have h := hch j (by omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h,
    fun j hj => by
      have h := hau j (by omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h,
    hstReal,hcyReal⟩
  intro a hal hge hle hout
  have hmem_eq : BuildTree.htBuildTreeMem (s.getReg .x2) = htBuildTreeMem := by
    rw [hsp]; rfl
  exact hmf.1 a hal hge hle (by rwa [hmem_eq])
#print axioms tree
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignTree
