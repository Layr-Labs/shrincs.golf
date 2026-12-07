import ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignBody
import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignLayer

/-!
# Compact HT Sign Single-Layer Composition (`GolfHtSignLayer.lean`)

Proves `ghs_one_layer_spec` for `CODE_golf_ht_sign` (`165` insns at `SG_PC_ht_sign = 0x2d04#64`),
composing `ghs_auth0_hwots0_spec`, `ghs_grind_chk_spec`, `ghs_grind_hit_spec`, and
`ghs_body_l012_spec` / `ghs_body_l3_spec` into an exact lockstep `SimRun` refinement of
`Scheme.signHtLayerM skSeed l3Heap gd ly curL curR` within `hsLayerStepBound ly` / `hsLayerCycBound ly`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignLayer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignAuth0
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignLayer
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignHelpers
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignTail
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignBody

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Clobber Set & Memory Footprint for One Compact HT Layer -/

/-- Registers modified by one iteration of `CODE_golf_ht_sign`: preserves `.x2` (`sp176`) and `.x19` (`s3 = 0x1000`). -/
def ghsLayerClob : List Reg :=
  .x8 :: .x9 :: .x18 :: .x20 :: .x21 :: .x22 :: .x23 :: .x24 :: .x25 :: .x26 :: .x27 :: callerClob

/-- Memory ranges written by one iteration of `CODE_golf_ht_sign` (disjoint from saved slots at `[sp176 + 64, sp176 + 168)`). -/
def ghsLayerRange (ly : Nat) (sp176 : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060),
   (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8),
   (0x10a0 + 16 * ly, 0x10b0 + 16 * ly),
   (0x1260, 0x1318),
   (0x1360, 0x1378),
   (0x1600, 0x1780),
   (0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
   (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1)),
   (0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)),
   (0x5c600, 0x5cac0),
   (sp176.toNat - 768, sp176.toNat + 56)]

private theorem ghsl_m0  (ly : Nat) (sp176 : Word) : (0x1000, 0x1060) ∈ ghsLayerRange ly sp176 := List.mem_cons_self ..
private theorem ghsl_m1  (ly : Nat) (sp176 : Word) : (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8) ∈ ghsLayerRange ly sp176 := List.mem_cons_of_mem _ (List.mem_cons_self ..)
private theorem ghsl_m2  (ly : Nat) (sp176 : Word) : (0x10a0 + 16 * ly, 0x10b0 + 16 * ly) ∈ ghsLayerRange ly sp176 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
private theorem ghsl_m3  (ly : Nat) (sp176 : Word) : (0x1260, 0x1318) ∈ ghsLayerRange ly sp176 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
private theorem ghsl_m4  (ly : Nat) (sp176 : Word) : (0x1360, 0x1378) ∈ ghsLayerRange ly sp176 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
private theorem ghsl_m5  (ly : Nat) (sp176 : Word) : (0x1600, 0x1780) ∈ ghsLayerRange ly sp176 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
private theorem ghsl_m6  (ly : Nat) (sp176 : Word) : (0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24) ∈ ghsLayerRange ly sp176 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
private theorem ghsl_m7  (ly : Nat) (sp176 : Word) : (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1)) ∈ ghsLayerRange ly sp176 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
private theorem ghsl_m8  (ly : Nat) (sp176 : Word) : (0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)) ∈ ghsLayerRange ly sp176 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
private theorem ghsl_m9  (ly : Nat) (sp176 : Word) : (0x5c600, 0x5cac0) ∈ ghsLayerRange ly sp176 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
private theorem ghsl_m10 (ly : Nat) (sp176 : Word) : (sp176.toNat - 768, sp176.toNat + 56) ∈ ghsLayerRange ly sp176 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))

private theorem hw_ghs_prep (ly : Nat) (sp176 : Word) :
    ∀ r ∈ ghsAuthPrepRange ly sp176, ∃ r' ∈ ghsLayerRange ly sp176, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr; simp only [ghsAuthPrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, ghsl_m0 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m2 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m4 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m5 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m10 ly sp176, by omega, by omega⟩

private theorem hw_ghs_grind (ly : Nat) (sp176 : Word) :
    ∀ r ∈ hsGrindMemRange, ∃ r' ∈ ghsLayerRange ly sp176, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr; simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact ⟨_, ghsl_m0 ly sp176, by omega, by omega⟩

private theorem hw_ghs_hit (ly : Nat) (sp176 : Word) :
    ∀ r ∈ [(sp176.toNat - 112, sp176.toNat), (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8), (0x1260, 0x1318)],
      ∃ r' ∈ ghsLayerRange ly sp176, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, ghsl_m10 ly sp176, by omega, by omega⟩
  · exact ⟨_, ghsl_m1 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m3 ly sp176, le_rfl, le_rfl⟩

private theorem hw_ghs_body (ly : Nat) (sp176 : Word) :
    ∀ r ∈ ghsBodyRange ly sp176, ∃ r' ∈ ghsLayerRange ly sp176, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr; simp only [ghsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, ghsl_m0 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m5 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m6 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m7 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m8 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m9 ly sp176, le_rfl, le_rfl⟩
  · exact ⟨_, ghsl_m10 ly sp176, le_rfl, le_rfl⟩

/-! ### Full Single-Layer Specification -/

theorem ghs_one_layer_spec {image : Image} (hc : GolfHtSignCode image)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest)
    (ly : Nat) (curL curR : Node) (sp176 : Word)
    (hly : ly < 4)
    (hL3Lt : ∀ j < 512, ((l3Heap.level 0).getD j 0).toNat < 2 ^ 128)
    (hsp8 : sp176.toNat % 8 = 0) (hspLo : 0x100000 + 768 ≤ sp176.toNat) (hspHi : sp176.toNat + 176 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x60#64)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 419) (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (hsp : s.getReg .x2 = sp176)
    (h19 : s.getReg .x19 = 0x1000#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (ghsPosRem gd ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hcur : ghsCurPair s sp176 curL curR) :
    SimRun image s (signHtLayerM skSeed l3Heap gd ly curL curR) (hsLayerStepBound ly)
      (fun t res c =>
        RegsPreserved ghsLayerClob s t ∧
        MemEqOutside (ghsLayerRange ly sp176) s t ∧
        (match res with
         | none => t.pc = SG_PC_ht_sign + 0x270#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
         | some (ctr, a0Rem, s1Nd, restChs, midAuth, nextL, nextR) =>
           ctr < htMaxCtr ly ∧
           t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
           t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
           t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
           NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd ∧
           NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs ∧
           NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth ∧
           (ly < 3 →
             t.pc = SG_PC_ht_sign + 0x60#64 ∧
             t.getReg .x20 = BitVec.ofNat 64 (ly + 1) ∧
             t.getReg .x21 = BitVec.ofNat 64 (ghsPosRem gd (ly + 1)) ∧
             t.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * (ly + 1)) ∧
             ghsCurPair t sp176 nextL nextR) ∧
           (ly = 3 →
             t.pc = SG_PC_ht_sign + 0x270#64 ∧
             t.getReg .x10 = 0xffffffffffffffff#64)) ∧
        c.steps ≤ hsLayerStepBound ly ∧
        c.cycles ≤ hsLayerCycBound ly) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set tree := htTree ly gd.posNat
  set lf := gd.htLeafAt ly
  have hlfLt : lf < htN ly := gd_htLeafAt_lt gd hly
  have hN_le : htN ly ≤ 992 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hlf1024 : lf < 1024 := by omega
  have hmaxPos : 0 < htMaxCtr ly := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hlyBnd : 26000 + ((40 + (htMaxCtr ly - 1) * 50) + (50020 + hsBodyStepBound ly)) ≤ hsLayerStepBound ly ∧
      182000 + ((56 + (htMaxCtr ly - 1) * (66 + ORACLE_QUERY_RISCV_CYCLES)) + (50020 + hsBodyCycBound ly)) ≤ hsLayerCycBound ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hw_prep := hw_ghs_prep ly sp176
  have hw_grind := hw_ghs_grind ly sp176
  have hw_hit := hw_ghs_hit ly sp176
  let auth0Comp : OracleComp HashSpec Node :=
    if ly = 3 then pure (l3Heap.auth0 lf)
    else do let (raw, _) ← htLeafM skSeed ly tree (lf ^^^ 1) none; pure (merkleNodeOf raw)
  have hprep := ghs_auth0_hwots0_spec hc skSeed l3Heap gd ly curL curR sp176 hly hL3Lt
    hsp8 (by omega) hspHi s hpc hro hsk hl3 hsp h19 h20 h21 h27 hcur
  have hsignEq : signHtLayerM skSeed l3Heap gd ly curL curR =
      ((do
        let auth0 ← auth0Comp
        let ans0 ← hQuery (wireHWots ly tree lf 0 curL curR)
        pure (auth0, ans0)) >>= fun pair => do
        let auth0 := pair.1
        let ans0 := pair.2
        let (a0Rem, targetT) := auth0Strip ly auth0
        let found ← searchLoopCont (fun ctr => wireHWots ly tree lf ctr curL curR) (decodeHWotsTarget ly targetT) (htMaxCtr ly - 1) 0 ans0
        match found with
        | none => pure none
        | some (ctr, wdigs) =>
          if ly < 3 then do
            let h := htHeight ly
            let half := 2 ^ (h - 1)
            let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (h - 1) 0
            let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (h - 1) half
            let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
            let layerChs := (if lf < half then lCh else rCh).getD []
            let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
            pure (some (ctr, a0Rem, s1Nd, restChs, layerAuth.drop 1, lTop, rTop))
          else do
            let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
            let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
            pure (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node)))) := by
    have hmc : htMaxCtr ly = (htMaxCtr ly - 1) + 1 := by omega
    unfold signHtLayerM; dsimp only [auth0Comp]
    conv_lhs => rw [hmc]
    split_ifs <;> simp only [searchLoop_succ_eq, bind_assoc, pure_bind] <;> rfl
  rw [hsignEq]
  have hbind1 := hprep.bind
    (ideal₂ := fun pair => do
      let auth0 := pair.1
      let ans0 := pair.2
      let (a0Rem, targetT) := auth0Strip ly auth0
      let found ← searchLoopCont (fun ctr => wireHWots ly tree lf ctr curL curR) (decodeHWotsTarget ly targetT) (htMaxCtr ly - 1) 0 ans0
      match found with
      | none => pure none
      | some (ctr, wdigs) =>
        if ly < 3 then do
          let h := htHeight ly
          let half := 2 ^ (h - 1)
          let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (h - 1) 0
          let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (h - 1) half
          let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
          let layerChs := (if lf < half then lCh else rCh).getD []
          let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
          pure (some (ctr, a0Rem, s1Nd, restChs, layerAuth.drop 1, lTop, rTop))
        else do
          let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
          let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
          pure (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node))))
    (m₂ := (40 + (htMaxCtr ly - 1) * 50) + (50020 + hsBodyStepBound ly))
    (P₂ := fun _ _ _ t res c2 =>
      RegsPreserved ghsLayerClob s t ∧
      MemEqOutside (ghsLayerRange ly sp176) s t ∧
      (match res with
       | none => t.pc = SG_PC_ht_sign + 0x270#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
       | some (ctr, a0Rem, s1Nd, restChs, midAuth, nextL, nextR) =>
         ctr < htMaxCtr ly ∧
         t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
         t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
         t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
         NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd ∧
         NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs ∧
         NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth ∧
         (ly < 3 →
           t.pc = SG_PC_ht_sign + 0x60#64 ∧
           t.getReg .x20 = BitVec.ofNat 64 (ly + 1) ∧
           t.getReg .x21 = BitVec.ofNat 64 (ghsPosRem gd (ly + 1)) ∧
           t.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * (ly + 1)) ∧
           ghsCurPair t sp176 nextL nextR) ∧
         (ly = 3 →
           t.pc = SG_PC_ht_sign + 0x270#64 ∧
           t.getReg .x10 = 0xffffffffffffffff#64)) ∧
      c2.steps ≤ (40 + (htMaxCtr ly - 1) * 50) + (50020 + hsBodyStepBound ly) ∧
      c2.cycles ≤ (56 + (htMaxCtr ly - 1) * (66 + ORACLE_QUERY_RISCV_CYCLES)) + (50020 + hsBodyCycBound ly))
    (fun s1 pair _ hP1 _ => by
      rcases pair with ⟨auth0, ans0⟩
      obtain ⟨hs1pc, hs1_8, hs1_9, hs1_18, hs1_13, hs1_14, hs1_15, hs1_16, hs1_17,
        hs1_21, hs1_22, hs1_23, hs1_24, hs1_25, hs1_26,
        hs1pr, hs1m, hs1Auth0, hs1Cr0, hs1Cr8, hs1Tail, hs1h0, hs1h8, hs1h16, _, _, _⟩ := hP1
      set a0Rem := (auth0Strip ly auth0).1
      set targetT := (auth0Strip ly auth0).2
      have htgtLt : targetT < htCarryT ly := auth0Strip_carry_lt ly auth0
      have hs1ro : RodataAt s1 := hro.of_memEqOutside hs1m (fun r hr => by
        simp only [ghsAuthPrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
      have hs1_2  : s1.getReg .x2  = sp176 := (hs1pr .x2 (by decide)).trans hsp
      have hs1_19 : s1.getReg .x19 = 0x1000#64 := (hs1pr .x19 (by decide)).trans h19
      have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 ly := (hs1pr .x20 (by decide)).trans h20
      have hs1_27 : s1.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hs1pr .x27 (by decide)).trans h27
      have hgr := ghs_grind_chk_spec hc ly tree lf targetT curL curR hly hlf1024 htgtLt
        (htMaxCtr ly - 1) 0 (by omega) ans0 s1 hs1pc hs1ro hs1_8 hs1_9 hs1_18
        hs1_13 hs1_14 hs1_15 hs1_16 hs1_17 hs1_19 hs1_20 hs1_27 hs1Tail hs1h0 hs1h8 hs1h16
      have hbind2 := hgr.bind
        (ideal₂ := fun found =>
          match found with
          | none => pure none
          | some (ctr, wdigs) =>
            if ly < 3 then do
              let h := htHeight ly
              let half := 2 ^ (h - 1)
              let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (h - 1) 0
              let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (h - 1) half
              let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
              let layerChs := (if lf < half then lCh else rCh).getD []
              let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
              pure (some (ctr, a0Rem, s1Nd, restChs, layerAuth.drop 1, lTop, rTop))
            else do
              let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
              let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
              pure (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node))))
        (m₂ := 50020 + hsBodyStepBound ly)
        (P₂ := fun _ _ _ t res c3 =>
          RegsPreserved ghsLayerClob s t ∧
          MemEqOutside (ghsLayerRange ly sp176) s t ∧
          (match res with
           | none => t.pc = SG_PC_ht_sign + 0x270#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
           | some (ctr, a0Rem', s1Nd, restChs, midAuth, nextL, nextR) =>
             ctr < htMaxCtr ly ∧
             t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
             t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem' % 2 ^ 64) ∧
             t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem' / 2 ^ 64) ∧
             NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd ∧
             NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs ∧
             NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth ∧
             (ly < 3 →
               t.pc = SG_PC_ht_sign + 0x60#64 ∧
               t.getReg .x20 = BitVec.ofNat 64 (ly + 1) ∧
               t.getReg .x21 = BitVec.ofNat 64 (ghsPosRem gd (ly + 1)) ∧
               t.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * (ly + 1)) ∧
               ghsCurPair t sp176 nextL nextR) ∧
             (ly = 3 →
               t.pc = SG_PC_ht_sign + 0x270#64 ∧
               t.getReg .x10 = 0xffffffffffffffff#64)) ∧
          c3.steps ≤ 50020 + hsBodyStepBound ly ∧
          c3.cycles ≤ 50020 + hsBodyCycBound ly)
        (fun s2 found _ hP2 _ => by
          obtain ⟨hs2pr1, hs2m1, hs2match, _, _⟩ := hP2
          have hs2pr_s : RegsPreserved ghsLayerClob s s2 :=
            (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
          have hs2m_s : MemEqOutside (ghsLayerRange ly sp176) s s2 :=
            (hs1m.sgWeaken hw_prep).trans (hs2m1.sgWeaken hw_grind)
          cases found with
          | none =>
            obtain ⟨hs2pc, hs2_10⟩ := hs2match
            refine (SimRun.of_steps_val none (Steps.refl s2)).conseq (by omega) ?_
            rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
            exact ⟨hs2pr_s, hs2m_s, ⟨hs2pc, hs2_10⟩, by dsimp only; omega, by dsimp only; omega⟩
          | some fw =>
            rcases fw with ⟨ctr, wdigs⟩
            obtain ⟨hs2pc, hctrLt, hs2_18, rk, hrk, hwdEq, hs2_11, hs2_12⟩ := hs2match
            have hs2m_all : MemEqOutside (ghsAuthPrepRange ly sp176) s s2 :=
              hs1m.trans (hs2m1.sgWeaken (fun r hr => by
                simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl <;> exact ⟨(0x1000, 0x1060), by simp [ghsAuthPrepRange], by omega, by omega⟩))
            have hs2ro : RodataAt s2 := hro.of_memEqOutside hs2m_all (fun r hr => by
              simp only [ghsAuthPrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            have hs2dpA : Dp0TableAt s2 ADDR_DP0_A 11 43 419 := hdpA.of_memEqOutside hs2m_all (by decide) (by decide) (by simp [ADDR_DP0_A, MEMORY_BYTES]) (fun r hr => by
              simp only [ghsAuthPrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_DP0_A]; try omega))
            have hs2dpB : Dp0TableAt s2 ADDR_DP0_B 11 53 471 := hdpB.of_memEqOutside hs2m_all (by decide) (by decide) (by simp [ADDR_DP0_B, MEMORY_BYTES]) (fun r hr => by
              simp only [ghsAuthPrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_DP0_B]; try omega))
            have hs2cum : CumATableAt s2 := hcum.of_memEqOutside hs2m_all (fun r hr => by
              simp only [ghsAuthPrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            obtain ⟨stH, cycH, s3, hstH, hstHLe, hcycHLe, hs3pc, hs3pr2, hs3m2, hs3Ctr, hs3Digs, _, hs3S1i⟩ :=
              ghs_grind_hit_spec hc ly ctr rk sp176 hly hrk hsp8 (by omega) (by omega) s2 hs2pc
                hs2ro hs2dpA hs2dpB hs2cum ((hs2pr1 .x2 (by decide)).trans hs1_2) hs2_11 hs2_12 hs2_18
                ((hs2pr1 .x19 (by decide)).trans hs1_19) ((hs2pr1 .x20 (by decide)).trans hs1_20)
            rw [hwdEq] at hs3Digs hs3S1i
            have hs3_r1 : RegsPreserved hsGrindClob s1 s3 := hs2pr1.sgComp (hs3pr2.sgWeaken (by decide))
            have hs3pr_s : RegsPreserved ghsLayerClob s s3 := hs2pr_s.sgComp (hs3pr2.sgWeaken (by decide))
            have hs3m_s : MemEqOutside (ghsLayerRange ly sp176) s s3 := hs2m_s.trans (hs3m2.sgWeaken hw_hit)
            have hs3ro : RodataAt s3 := hs2ro.of_memEqOutside hs3m2 (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
            have hs3sk : SkSeedInMem s3 skSeed :=
              (hsk.of_memEqOutside hs2m_all
                (fun r hr => by simp only [ghsAuthPrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
                (fun r hr => by simp only [ghsAuthPrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)).of_memEqOutside hs3m2
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
            have hctrN : (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)).toNat = 0x1070 + 8 * ly := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega
            have hcr0N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)).toNat = 0x10a0 + 16 * ly := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
            have hcr8N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64).toNat = 0x10a8 + 16 * ly := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
            have hs3cr : s3.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
                s3.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) := by
              have hdisj : ∀ a : Nat, a = 0x10a0 + 16 * ly ∨ a = 0x10a8 + 16 * ly →
                  (∀ r ∈ hsGrindMemRange, a < r.1 ∨ r.2 ≤ a) ∧
                  (∀ r ∈ [(sp176.toNat - 112, sp176.toNat), (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8), (0x1260, 0x1318)], a < r.1 ∨ r.2 ≤ a) := by
                intro a ha; constructor
                · intro r hr; simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
                · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega
              exact ⟨(hs3m2 _ (by rw [hcr0N]; exact (hdisj _ (Or.inl rfl)).2)).trans ((hs2m1 _ (by rw [hcr0N]; exact (hdisj _ (Or.inl rfl)).1)).trans hs1Cr0),
                     (hs3m2 _ (by rw [hcr8N]; exact (hdisj _ (Or.inr rfl)).2)).trans ((hs2m1 _ (by rw [hcr8N]; exact (hdisj _ (Or.inr rfl)).1)).trans hs1Cr8)⟩
            have hdigB : ∀ c < htL ly, wotsNat wdigs c ≤ htW ly - 1 := by
              intro c hc'
              have hv := unrankWots_validX hrk; rw [hwdEq] at hv
              have hc22 : c < 22 := lt_of_lt_of_le hc' (htL_le_22 ly)
              have hlt := hv.1.1 ⟨c, hc22⟩
              unfold wotsNat; simp only [hc22, ↓reduceDIte]; omega
            have hbodyDisj : ∀ a : Nat, 0x1060 ≤ a → a < 0x1600 →
                ∀ r ∈ ghsBodyRange ly sp176, a < r.1 ∨ r.2 ≤ a := fun a ha1 ha2 r hr => by
              simp only [ghsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            dsimp only
            by_cases hly3 : ly < 3
            · rw [if_pos hly3]
              have hs3pc' : s3.pc = SG_PC_ht_sign + 0x190#64 := by rw [hs3pc, if_neg (by omega)]
              have hs3a0 : NodeAt s3 ADDR_AUTH0 auth0 :=
                ((hs1Auth0 hly3).of_memEqOutside hs2m1
                  (fun r hr => by simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; simp [ADDR_AUTH0]; try omega))
                  (fun r hr => by simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; simp [ADDR_AUTH0]; try omega))
                  (fun r hr => by simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; simp [ADDR_AUTH0]; try omega))).of_memEqOutside hs3m2
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp [ADDR_AUTH0]; try omega))
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp [ADDR_AUTH0]; try omega))
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp [ADDR_AUTH0]; try omega))
              have hbody := SimRun.steps_then hstH
                (ghs_body_l012_spec hc skSeed ly tree lf wdigs auth0 sp176 hly3 hlfLt hdigB
                  hsp8 hspLo hspHi s3 hs3pc' hs3ro hs3sk hs3Digs hs3S1i hs3a0
                  ((hs3_r1 .x2 (by decide)).trans hs1_2) ((hs3_r1 .x19 (by decide)).trans hs1_19)
                  ((hs3_r1 .x20 (by decide)).trans hs1_20) ((hs3_r1 .x21 (by decide)).trans hs1_21)
                  ((hs3_r1 .x22 (by decide)).trans hs1_22) ((hs3_r1 .x23 (by decide)).trans hs1_23)
                  ((hs3_r1 .x24 (by decide)).trans hs1_24) ((hs3_r1 .x25 (by decide)).trans hs1_25)
                  ((hs3_r1 .x26 (by decide)).trans hs1_26) ((hs3_r1 .x27 (by decide)).trans hs1_27))
              have hrew : (do
                  let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (htHeight ly - 1) 0
                  let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (htHeight ly - 1) (2 ^ (htHeight ly - 1))
                  let layerAuth := (if lf < 2 ^ (htHeight ly - 1) then lAuth else rAuth) ++ [if lf < 2 ^ (htHeight ly - 1) then rTop else lTop]
                  let layerChs := (if lf < 2 ^ (htHeight ly - 1) then lCh else rCh).getD []
                  let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
                  pure (some (ctr, a0Rem, s1Nd, restChs, layerAuth.drop 1, lTop, rTop))) =
                ((do
                  let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (htHeight ly - 1) 0
                  let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (htHeight ly - 1) (2 ^ (htHeight ly - 1))
                  let layerAuth := (if lf < 2 ^ (htHeight ly - 1) then lAuth else rAuth) ++ [if lf < 2 ^ (htHeight ly - 1) then rTop else lTop]
                  let layerChs := (if lf < 2 ^ (htHeight ly - 1) then lCh else rCh).getD []
                  let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
                  pure (s1Nd, restChs, layerAuth.drop 1, lTop, rTop)) >>= fun p =>
                  pure (some (ctr, a0Rem, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2))) := by
                simp only [bind_assoc, pure_bind]
              rw [hrew]
              have hmb := hbody.bind
                (ideal₂ := fun p => pure (some (ctr, a0Rem, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)))
                (m₂ := 0)
                (P₂ := fun t _ _ t' res c' => t' = t ∧ res = _ ∧ c' = ExecCost.zero)
                (fun t p _ _ _ => (SimRun.of_steps_val _ (Steps.refl t)).conseq le_rfl
                  (fun _ _ _ ⟨ht', hres, hc'⟩ _ => ⟨ht', hres, hc'⟩))
              have hposNxt : htTree ly gd.posNat = ghsPosRem gd (ly + 1) := (ghsPosRem_step gd ly hly).2.2 hly3
              apply hmb.conseq (by omega)
              rintro t' res c ⟨t, p, c1, c2, ⟨c1', ⟨htpc, ht20, ht27, htpr3, htm3, htS1, htChs, htMk, htCur, hst1, hcyc1⟩, _, rfl⟩, _,
                ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
              exact ⟨hs3pr_s.sgComp (htpr3.sgWeaken (by decide)),
                hs3m_s.trans (htm3.sgWeaken (hw_ghs_body ly sp176)),
                ⟨hctrLt,
                 (htm3 _ (by rw [hctrN]; exact hbodyDisj _ (by omega) (by omega))).trans hs3Ctr,
                 (htm3 _ (by rw [hcr0N]; exact hbodyDisj _ (by omega) (by omega))).trans hs3cr.1,
                 (htm3 _ (by rw [hcr8N]; exact hbodyDisj _ (by omega) (by omega))).trans hs3cr.2,
                 htS1, htChs, htMk,
                 fun _ => ⟨htpc, ht20,
                   by rw [htpr3 .x21 (by decide), hs3_r1 .x21 (by decide), hs1_21, hposNxt],
                   ht27, htCur⟩,
                 fun h => by omega⟩,
                by dsimp only [ExecCost.add, ExecCost.zero] at *; omega,
                by dsimp only [ExecCost.add, ExecCost.zero] at *; omega⟩
            · have hlyEq3 : ly = 3 := by omega
              subst hlyEq3
              rw [if_neg hly3]
              have hs3pc' : s3.pc = SG_PC_ht_sign + 0x184#64 := by rw [hs3pc, if_pos rfl]
              have hs3l3 : L3HeapInMem s3 l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
                have h2p : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9)
                have hml3 : hsLayerMerkleLen 3 = 7 := rfl
                ((hl3.2 lv hlv).2 idx hidx).of_memEqOutside hs3m_s
                  (fun r hr => by simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, htChainNarrOff, htMerkleNarrOff, hml3, htL]; omega))
                  (fun r hr => by simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, htChainNarrOff, htMerkleNarrOff, hml3, htL]; omega))
                  (fun r hr => by simp only [ghsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, htChainNarrOff, htMerkleNarrOff, hml3, htL]; omega))⟩⟩
              have hlf512 : lf < 512 := lt_trans hlfLt (by decide)
              have h9Gt : htL 3 < (s3.getReg .x9).toNat := by
                rw [hs3_r1 .x9 (by decide), hs1_9]
                have hult := ghs_l3_hdr_gt_htL lf curL curR hlf1024
                simp only [BitVec.ult, decide_eq_true_eq, htL, BitVec.toNat_ofNat] at hult
                exact hult
              have hbody := SimRun.steps_then hstH
                (ghs_body_l3_spec hc skSeed l3Heap lf wdigs sp176 hlf512 hdigB hsp8 hspLo hspHi s3 hs3pc'
                  hs3ro hs3sk hs3l3 hs3Digs hs3S1i
                  ((hs3_r1 .x2 (by decide)).trans hs1_2) h9Gt
                  ((hs3_r1 .x19 (by decide)).trans hs1_19) ((hs3_r1 .x20 (by decide)).trans hs1_20)
                  ((hs3_r1 .x22 (by decide)).trans hs1_22) ((hs3_r1 .x25 (by decide)).trans hs1_25)
                  ((hs3_r1 .x27 (by decide)).trans hs1_27))
              have hrew : (do
                  let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
                  let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
                  pure (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node)))) =
                ((do
                  let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
                  let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
                  pure (s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node))) >>= fun p =>
                  pure (some (ctr, a0Rem, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2))) := by
                simp only [bind_assoc, pure_bind]
              rw [hrew]
              have hmb := hbody.bind
                (ideal₂ := fun p => pure (some (ctr, a0Rem, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)))
                (m₂ := 0)
                (P₂ := fun t _ _ t' res c' => t' = t ∧ res = _ ∧ c' = ExecCost.zero)
                (fun t p _ _ _ => (SimRun.of_steps_val _ (Steps.refl t)).conseq le_rfl
                  (fun _ _ _ ⟨ht', hres, hc'⟩ _ => ⟨ht', hres, hc'⟩))
              apply hmb.conseq (by omega)
              rintro t' res c ⟨t, p, c1, c2, ⟨c1', ⟨htpc, ht10, htpr3, htm3, htS1, htChs, htMk, hst1, hcyc1⟩, _, rfl⟩, _,
                ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
              exact ⟨hs3pr_s.sgComp (htpr3.sgWeaken (by decide)),
                hs3m_s.trans (htm3.sgWeaken (hw_ghs_body 3 sp176)),
                ⟨hctrLt,
                 (htm3 _ (by rw [hctrN]; exact hbodyDisj _ (by omega) (by omega))).trans hs3Ctr,
                 (htm3 _ (by rw [hcr0N]; exact hbodyDisj _ (by omega) (by omega))).trans hs3cr.1,
                 (htm3 _ (by rw [hcr8N]; exact hbodyDisj _ (by omega) (by omega))).trans hs3cr.2,
                 htS1, htChs, htMk, fun h => by omega, fun _ => ⟨htpc, ht10⟩⟩,
                by dsimp only [ExecCost.add, ExecCost.zero] at *; omega,
                by dsimp only [ExecCost.add, ExecCost.zero] at *; omega⟩)
      apply hbind2.conseq (by omega)
      rintro t res c ⟨_, found, c1, c2, ⟨_, _, _, hst1, hcyc1⟩, _, ⟨htpr, htm, htmatch, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨htpr, htm, htmatch,
        by dsimp only [ExecCost.add] at *; omega,
        by dsimp only [ExecCost.add] at *; omega⟩)
  apply hbind1.conseq (by omega)
  rintro t res c ⟨_, pair, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hst1, hcyc1⟩, _,
    ⟨htpr, htm, htmatch, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨htpr, htm, htmatch,
    by dsimp only [ExecCost.add] at *; omega,
    by dsimp only [ExecCost.add] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignLayer
