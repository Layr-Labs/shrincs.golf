import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildFields
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildPairLoop
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildLeafHash
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
open ShrincsGolf Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Scheme Rv Base Images BuildTree
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open private bv_reloc_idx hbtIndepLeafInit hbtPresLeafInit hbtMemNilLeafInit htL_ge_1 htL_le_23 htW_sub1_le_79 from ShrincsGolfCandidate.Bgs4.Machine.BuildTree

theorem leaf {image : Image} [WidthLift.Mirror image] {base rcBase wsnBase : Word} [WidthLift.Gate image (base+148#64)] [WidthLift.Gate image (base+496#64)] [WidthLift.Gate image (base+740#64)] [WidthLift.Gate image (rcBase+92#64)]
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (skSeed : BitVec 128) (layer tree leaf sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sp : Word)
    (hl : layer < 16) (hlf : leaf < 4096)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x2e00 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 9))
    (hsp : s.getReg .x2 = sp - 48#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hsave : targetLeaf = some leaf →
      sigBase + htL layer ≤ TOTAL_NODES ∧
      SigHiZeroRange sigBase (sigBase + htL layer) s ∧
      ∃ vf, saveV = some vf ∧ ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
        (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    WidthLift.Run (WidthLift.physical image) s
      (leafM skSeed layer tree leaf (leafSaveV targetLeaf saveV leaf)) 38000
      (fun t res cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 133) ∧
        res.2.length = (if targetLeaf = some leaf then htL layer else 0) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x22 = BitVec.ofNat 64 leaf ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved hbtBodyClob s t ∧
        HighMemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
        (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
        SigPreservedOutside sigBase (sigBase + htL layer) s t ∧
        (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx < sigBase ∨ sigBase + htL layer ≤ idx) → SigSlotEq s t idx) ∧
        (targetLeaf = some leaf → ∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.getD ci 0)) ∧
        cost.steps ≤ 38000 ∧ cost.cycles ≤ 287000) := by
  have hL1 : 1 ≤ htL layer := htL_ge_1 layer
  have hL2 : htL layer ≤ 23 := htL_le_23 layer
  have hms : htW layer - 1 ≤ 79 := htW_sub1_le_79 layer
  have hnp : 1 ≤ (htL layer + 1) / 2 ∧ (htL layer + 1) / 2 ≤ 12 := by omega
  have hsubInit := HtBuildTreeLayout.seg0_sub lay 9 2 (by decide)
  have hstInit := symRun_reloc hbtSymLeafInit hbtIndepLeafInit hsubInit s hpc trivial
  have hinit_steps : hbtSymLeafInit.res.steps = 2 := rfl
  have hinit_cyc : hbtSymLeafInit.res.cycles = 2 := rfl
  set s1 := hbtSymLeafInit.res.st.toState s (hbtSymLeafInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [s1, SymState.toState_pc, hbtSymLeafInit.res, E.eval]; exact bv_reloc_idx base 9 2
  have hregsInit : RegsPreserved [.x24, .x25] s s1 := SymState.regsPreserved hbtPresLeafInit s _
  have hmemInit : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilLeafInit s _
  have hpairs := pairLoop lay skSeed layer tree leaf (htL layer) (htW layer - 1) sigBase targetLeaf saveV sp
    hl hlf hL1 hL2 hms htl_lt hsp_al hsp_lo hsp_hi ((htL layer + 1) / 2) 0 [] [] s1 (by omega)
    (by rw [if_neg (by omega)]; rfl) (by simp)
    (by rw [if_neg (by omega)]; exact hpc1)
    (by rw [hregsInit .x2 (by decide), hsp]) (by rw [hregsInit .x9 (by decide), hs1])
    (by rw [hregsInit .x18 (by decide), hs2]) (by rw [hregsInit .x20 (by decide), hs4])
    (by rw [hregsInit .x21 (by decide), hs5]) (by rw [hregsInit .x22 (by decide), hs6])
    (by simp [s1, hbtSymLeafInit.res, RegFile.get, E.eval])
    (by simp [s1, hbtSymLeafInit.res, RegFile.get, E.eval, hiMaskOf])
    (by rw [hregsInit .x26 (by decide), hs10]) (by rw [hregsInit .x27 (by decide), hs11])
    (by rw [hmemInit, hsk0]) (by rw [hmemInit, hsk1]) (by intro i hi; cases hi)
    (fun h => by
      obtain ⟨hsb, hhz, vf, hvf, hdigs⟩ := hsave h
      refine ⟨hsb, fun ci _ hci => ?_, (fun ci hci => by cases hci), vf, hvf, fun ci hci =>
        ⟨(hdigs ci hci).1, by unfold MachineState.getByte; rw [hmemInit]; exact (hdigs ci hci).2⟩⟩
      unfold MachineState.getByte; rw [hmemInit]; exact hhz (sigBase + ci) (by omega) (by omega) (by omega))
  unfold leafM
  dsimp only
  refine (WidthLift.Run.bind (WidthLift.Mirror.steps_then (Steps.of_eq hstInit hinit_steps hinit_cyc) hpairs)
    (fun s2 pRes c1 ⟨c1', ⟨hs2_pc, hlen1, hlen2, hs2_25, hs2_ebuf, hregsP, hhighP, hnoneP, hsigP, hslotP, hsvP, hstP, hcyP⟩, _, _⟩ _ => by
      have hlh := leafHash lay layer tree leaf (htL layer) pRes.1 hl hlf hL1 hL2 hlen1 s2 hs2_pc
        (by rw [hregsP .x9 (by decide), hregsInit .x9 (by decide), hs1])
        (by rw [hregsP .x18 (by decide), hregsInit .x18 (by decide), hs2])
        (by rw [hregsP .x22 (by decide), hregsInit .x22 (by decide), hs6])
        hs2_25
        (by rw [hregsP .x26 (by decide), hregsInit .x26 (by decide), hs10])
        hs2_ebuf
      exact hlh.map (fun a => (ansNode a, pRes.2)))).conseq (m₂ := 38000) (by omega) ?_
  rintro t res c ⟨s2, pRes, c1, c2, ⟨c1', ⟨_, _, hlen2, _, _, hregsP, hhighP, hnoneP, hsigP, hslotP, hsvP, hstP, hcyP⟩, _, rfl⟩, _,
    ⟨a, ⟨htpc, h14, h15, h16, h24, h25, hregsL, hmemL, hstL, hcyL⟩, rfl⟩, _, rfl⟩ _
  have hlowL : ∀ addr : Word, addr.toNat < 0x1000 → t.getMem addr = s2.getMem addr := fun addr ha =>
    hmemL addr (fun r hr => by left; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
  refine ⟨htpc, hlen2, h14, h15, h16,
    by rw [hregsL .x22 (by decide), hregsP .x22 (by decide), hregsInit .x22 (by decide), hs6],
    h24, h25,
    ((hregsInit.mono (by decide)).trans (hregsP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsL.mono (by decide)) (fun _ h => h) (fun _ h => h),
    ((HighMemEqOutside.of_eq hmemInit).trans (hhighP.mono (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0x1000, 0x1180), by simp, le_rfl, by omega⟩
      · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
      · exact ⟨(0x2800, 0x2970), by simp, le_rfl, le_rfl⟩
      · exact ⟨(0x2a00, 0x2a10), by simp, le_rfl, le_rfl⟩
      · exact ⟨(sp.toNat - 8, sp.toNat), by simp, le_rfl, le_rfl⟩))).trans
      ((HighMemEqOutside.of_memEqOutside hmemL).mono (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨(0x1000, 0x1180), by simp, le_rfl, le_rfl⟩
        · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩)),
    fun hn addr ha => by rw [hlowL addr ha, hnoneP hn addr ha, hmemInit addr],
    ((SigPreservedOutside.of_low_eq (fun addr _ => hmemInit addr)).trans hsigP).trans (SigPreservedOutside.of_low_eq hlowL),
    fun idx hidx hout => ((SigSlotEq.of_eq hmemInit idx).trans (hslotP idx hidx hout)).trans
      (SigSlotEq.of_memEqOutside hmemL (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide) hidx),
    fun h ci hci => (SigSlotEq.of_memEqOutside hmemL (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)
      (by obtain ⟨hsb, _, _⟩ := hsave h; omega)).sigNodeAt (hsvP h ci hci),
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega⟩

#print axioms leaf
end ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
