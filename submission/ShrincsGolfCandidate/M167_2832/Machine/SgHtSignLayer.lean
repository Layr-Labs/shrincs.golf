import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignAuth0
import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody

/-!
# `M167_2832` Single HT Layer Signing Specification (`SgHtSignLayer.lean`)

Proves `hs_one_layer_spec` (`21..236` of `CODE_ht_sign`, with `CODE_unrank_chk`), matching
`Scheme.signHtLayerM skSeed l3Heap gd ly curL curR` for `ly ∈ 0..3`: the `auth0` sibling and carry
split (`SgHtSignAuth0`), the PIS-2 skip-rule search `WotsSkip.searchLoopSkip` with budget
`WotsSkip.SKIP_K` (`SgHtSignGrind`), then the subtree / skip-leaf body (`SgHtSignBody`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtSignLayer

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
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignAuth0
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def hsBrL3 : List (BitVec 32) := (CODE_ht_sign.drop 132).take 2
shrincs_block hsBrL3Sym := symRun {} hsBrL3 0x1000#64 5
private theorem hsIndepBrL3 : allPcIndep hsBrL3 = true := rfl
private theorem hsPresBrL3  : regFilePreserved [.x5] hsBrL3Sym.res.st.regs = true := rfl
private theorem hsMemBrL3   : hsBrL3Sym.res.st.mem = [] := rfl

def hsLayerClob : List Reg :=
  .x8 :: .x9 :: .x18 :: .x19 :: .x21 :: .x22 :: .x23 :: .x24 :: .x25 :: .x26 :: .x27 :: callerClob

def hsLayerRange (ly : Nat) (sp192 : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060),
   (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8),
   (0x10a0 + 16 * ly, 0x10b0 + 16 * ly),
   (0x1260, 0x1320),
   (0x1360, 0x1378),
   (0x1600, 0x1780),
   (0x2000 + 32 * (1 + 2 * ly), 0x2000 + 32 * (2 + 2 * ly) + 24),
   (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 2)),
   (0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)),
   (0x5c600, 0x5cac0),
   (sp192.toNat - 768, sp192.toNat),
   (sp192.toNat + 104, sp192.toNat + 176)]

/-- Per-layer step bound: `auth0` prep `30,000` + grind `2 + R·52 + 7·HS_HIT` + body. Holds at the
2828 row and at every 2827 / 2826 candidate row (largest counters `789700 / 880034 / 3158797`). -/
def hsLayerStepBound (ly : Nat) : Nat :=
  match ly with | 0 => 60000000 | 1 => 70000000 | 2 => 77000000 | _ => 70000000

/-- Per-layer cycle bound: `auth0` prep + grind `2 + R·(68 + ORACLE) + 14·HS_HIT` + body. -/
def hsLayerCycBound (ly : Nat) : Nat :=
  match ly with | 0 => 273000000 | 1 => 312000000 | 2 => 331000000 | _ => 258000000

private theorem hsl_m0  (ly : Nat) (sp192 : Word) : (0x1000, 0x1060) ∈ hsLayerRange ly sp192 := List.mem_cons_self ..
private theorem hsl_m1  (ly : Nat) (sp192 : Word) : (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_self ..)
private theorem hsl_m2  (ly : Nat) (sp192 : Word) : (0x10a0 + 16 * ly, 0x10b0 + 16 * ly) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
private theorem hsl_m3  (ly : Nat) (sp192 : Word) : (0x1260, 0x1320) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
private theorem hsl_m4  (ly : Nat) (sp192 : Word) : (0x1360, 0x1378) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
private theorem hsl_m5  (ly : Nat) (sp192 : Word) : (0x1600, 0x1780) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
private theorem hsl_m6  (ly : Nat) (sp192 : Word) : (0x2000 + 32 * (1 + 2 * ly), 0x2000 + 32 * (2 + 2 * ly) + 24) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
private theorem hsl_m7  (ly : Nat) (sp192 : Word) : (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 2)) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
private theorem hsl_m8  (ly : Nat) (sp192 : Word) : (0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
private theorem hsl_m9  (ly : Nat) (sp192 : Word) : (0x5c600, 0x5cac0) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))
private theorem hsl_m10 (ly : Nat) (sp192 : Word) : (sp192.toNat - 768, sp192.toNat) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))
private theorem hsl_m11 (ly : Nat) (sp192 : Word) : (sp192.toNat + 104, sp192.toNat + 176) ∈ hsLayerRange ly sp192 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))

private theorem hw_body_layer (ly : Nat) (sp192 : Word) :
    ∀ r ∈ hsBodyRange ly sp192, ∃ r' ∈ hsLayerRange ly sp192, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr
  simp only [hsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hsl_m0 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m5 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m6 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m7 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m8 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m9 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m10 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m11 ly sp192, le_rfl, by omega⟩

private theorem hw_prep_layer (ly : Nat) (sp192 : Word) :
    ∀ r ∈ hsAuth0PrepRange ly sp192, ∃ r' ∈ hsLayerRange ly sp192, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr; simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hsl_m0 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m2 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m4 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m5 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m10 ly sp192, by omega, le_rfl⟩
  · exact ⟨_, hsl_m11 ly sp192, by omega, le_rfl⟩

private theorem hw_grind_layer (ly : Nat) (sp192 : Word) :
    ∀ r ∈ hsGrindMemRange ly sp192, ∃ r' ∈ hsLayerRange ly sp192, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr; simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hsl_m0 ly sp192, by omega, by omega⟩
  · exact ⟨_, hsl_m0 ly sp192, by omega, by omega⟩
  · exact ⟨_, hsl_m1 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m3 ly sp192, le_rfl, le_rfl⟩
  · exact ⟨_, hsl_m10 ly sp192, by omega, le_rfl⟩
  · exact ⟨_, hsl_m11 ly sp192, by omega, le_rfl⟩

theorem hs_one_layer_spec {image : Image} (hc : HtSignCode image)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (carry : Word)
    (ly : Nat) (curL curR : Node) (sp192 : Word)
    (hly : ly < 4)
    (hL3Lt : ∀ j < 422, ((l3Heap.level 0).getD j 0).toNat < 2 ^ 128)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 + 768 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ CKPT_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x54#64)
    (hro : RodataAt s) (hck : CkptAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hgd : DecodedHMsgAt s gd carry)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 (htV 0)) (hdpB : Dp0TableAt s ADDR_DP0_B 10 65 (htV 2))
    (hcum : CumATableAt s)
    (hsp : s.getReg .x2 = sp192) (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (hcur : hsCurPair s sp192 curL curR) :
    SimRun image s (signHtLayerM skSeed l3Heap gd ly curL curR) (hsLayerStepBound ly)
      (fun t res c =>
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerRange ly sp192) s t ∧
        (match res with
         | none => t.pc = SG_PC_ht_sign + 0x348#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
         | some (ctr, a0Rem, s1Nd, restChs, midAuth, nextL, nextR) =>
           t.pc = SG_PC_ht_sign + 0x338#64 ∧
           ctr < htMaxCtr ly ∧
           t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
           t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
           t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
           NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly))) s1Nd.1 ∧
           NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (2 + 2 * ly))) s1Nd.2 ∧
           NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 2) restChs ∧
           NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth ∧
           (ly < 3 → hsCurPair t sp192 nextL nextR)) ∧
        c.steps ≤ hsLayerStepBound ly ∧
        c.cycles ≤ hsLayerCycBound ly) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hckLo : CKPT_LO = 0xfff580 := rfl
  set base := SG_PC_ht_sign
  set tree := htTree ly gd.posNat
  set lf := gd.htLeafAt ly
  have hlfLt : lf < htN ly := gd_htLeafAt_lt gd hly
  have hN_le : htN ly ≤ 1024 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hlf1024 : lf < 1024 := by omega
  have hmaxPos : 0 < htMaxCtr ly := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hlyBnd :
      34000 + (2 + htMaxCtr ly * 52 + (WotsSkip.SKIP_K + 1) * HS_HIT + (2 + hsBodyStepBound ly)) ≤
        hsLayerStepBound ly ∧
      222600 + (2 + htMaxCtr ly * (68 + ORACLE_QUERY_RISCV_CYCLES) + (WotsSkip.SKIP_K + 1) * HS_HIT +
        (2 + hsBodyCycBound ly)) ≤ hsLayerCycBound ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hw_prep := hw_prep_layer ly sp192
  have hw_grind := hw_grind_layer ly sp192
  have hprep := hs_auth0_prep_spec hc skSeed l3Heap gd carry ly curL curR sp192 hly hL3Lt
    hsp8 (by omega) (by omega) s hpc hro hsk hl3 hgd hsp h20 hcur.1 hcur.2
  have hsignEq : signHtLayerM skSeed l3Heap gd ly curL curR =
      ((if ly = 3 then pure (l3Heap.auth0 lf)
        else do let (raw, _) ← htLeafM skSeed ly tree (lf ^^^ 1) none; pure (merkleNodeOf (htLeafExtra ly) raw)) >>= fun auth0 => do
        let (a0Rem, targetT) := auth0Strip ly auth0
        let found ← WotsSkip.searchLoopSkip (fun ctr => wireHWots ly tree lf ctr curL curR)
          (decodeHWotsTarget ly targetT) (WotsSkip.skipOK ly) (htMaxCtr ly) 0 WotsSkip.SKIP_K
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
    unfold signHtLayerM; dsimp only; split_ifs <;> simp only [bind_assoc, pure_bind] <;> rfl
  rw [hsignEq]
  have hbind1 := hprep.bind
    (ideal₂ := fun auth0 => do
      let (a0Rem, targetT) := auth0Strip ly auth0
      let found ← WotsSkip.searchLoopSkip (fun ctr => wireHWots ly tree lf ctr curL curR)
        (decodeHWotsTarget ly targetT) (WotsSkip.skipOK ly) (htMaxCtr ly) 0 WotsSkip.SKIP_K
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
          pure (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, 0, 0)))
    (m₂ := 2 + htMaxCtr ly * 52 + (WotsSkip.SKIP_K + 1) * HS_HIT + (2 + hsBodyStepBound ly))
    (P₂ := fun _ _ _ t res c2 =>
      RegsPreserved hsLayerClob s t ∧
      MemEqOutside (hsLayerRange ly sp192) s t ∧
      (match res with
       | none => t.pc = base + 0x348#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
       | some (ctr, a0Rem, s1Nd, restChs, midAuth, nextL, nextR) =>
         t.pc = base + 0x338#64 ∧ ctr < htMaxCtr ly ∧
         t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
         t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
         t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
         NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly))) s1Nd.1 ∧
         NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (2 + 2 * ly))) s1Nd.2 ∧
         NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 2) restChs ∧
         NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth ∧
         (ly < 3 → hsCurPair t sp192 nextL nextR)) ∧
      c2.steps ≤ 2 + htMaxCtr ly * 52 + (WotsSkip.SKIP_K + 1) * HS_HIT + (2 + hsBodyStepBound ly) ∧
      c2.cycles ≤ 2 + htMaxCtr ly * (68 + ORACLE_QUERY_RISCV_CYCLES) + (WotsSkip.SKIP_K + 1) * HS_HIT +
        (2 + hsBodyCycBound ly))
    (fun s1 auth0 _ hP1 _ => by
      obtain ⟨hs1pc, _, hs1_8, hs1_9, hs1_18, hs1_19, hs1_21, hs1_22, hs1_23, hs1_24, hs1_25, hs1_26, hs1_27,
        hs1pr, hs1m, hs1Auth0, hs1Cr0, hs1Cr8, hs1Tail, hs1m152, hs1m168, _, _⟩ := hP1
      set a0Rem := (auth0Strip ly auth0).1
      set targetT := (auth0Strip ly auth0).2
      have htgtLt : targetT < htCarryT ly := auth0Strip_carry_lt ly auth0
      have hs1m_l : MemEqOutside (hsLayerRange ly sp192) s s1 := hs1m.sgWeaken hw_prep
      have hdisjL : ∀ a : Nat, (a < 0x1000 ∨ (0x10e0 ≤ a ∧ a < 0x1260) ∨ (0x10000 ≤ a ∧ a < 0x5c600) ∨
          (sp192.toNat ≤ a ∧ a < sp192.toNat + 104) ∨ RODATA_LO ≤ a) →
          ∀ r ∈ hsLayerRange ly sp192, a < r.1 ∨ r.2 ≤ a := fun a ha r hr => by
        have hch : 55 ≤ htChainNarrOff ly ∧ htChainNarrOff ly + htL ly - 2 ≤ 133 := by
          rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        have hmk : 137 ≤ htMerkleNarrOff ly ∧ htMerkleNarrOff ly + hsLayerMerkleLen ly ≤ 170 := by
          rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hs1ro : RodataAt s1 := hro.of_memEqOutside hs1m (fun r hr => by
        simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      have hs1ck : CkptAt s1 := hck.of_memEqOutside hs1m (fun r hr => by
        simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      have hs1dpA : Dp0TableAt s1 ADDR_DP0_A 11 43 (htV 0) := hdpA.of_memEqOutside hs1m (by decide) (by decide)
        (by simp [ADDR_DP0_A, MEMORY_BYTES]) (fun r hr => by
          simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_DP0_A]; try omega))
      have hs1dpB : Dp0TableAt s1 ADDR_DP0_B 10 65 (htV 2) := hdpB.of_memEqOutside hs1m (by decide) (by decide)
        (by simp [ADDR_DP0_B, MEMORY_BYTES]) (fun r hr => by
          simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_DP0_B]; try omega))
      have hs1cum : CumATableAt s1 := hcum.of_memEqOutside hs1m (fun r hr => by
        simp only [hsAuth0PrepRange, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      have hs1_2 : s1.getReg .x2 = sp192 := (hs1pr .x2 (by decide)).trans hsp
      have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 ly := (hs1pr .x20 (by decide)).trans h20
      have hgr := hs_grind_loop_spec hc ly tree lf targetT curL curR sp192 hly hlf1024 htgtLt
        hsp8 (by omega) hspHi (htMaxCtr ly) 0 WotsSkip.SKIP_K (by omega) (by decide) s1
        (by rw [if_neg (by omega)]; exact hs1pc)
        hs1ro hs1ck hs1dpA hs1dpB hs1cum hs1Tail hs1_2 hs1_8 hs1_9 hs1_18 hs1_19 hs1_20 hs1_25 hs1_26 hs1_27
        hs1m152 hs1m168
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
              pure (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, 0, 0)))
        (m₂ := 2 + hsBodyStepBound ly)
        (P₂ := fun _ _ _ t res c3 =>
          RegsPreserved hsLayerClob s t ∧
          MemEqOutside (hsLayerRange ly sp192) s t ∧
          (match res with
           | none => t.pc = base + 0x348#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
           | some (ctr, a0Rem', s1Nd, restChs, midAuth, nextL, nextR) =>
             t.pc = base + 0x338#64 ∧ ctr < htMaxCtr ly ∧
             t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
             t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem' % 2 ^ 64) ∧
             t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem' / 2 ^ 64) ∧
             NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + 2 * ly))) s1Nd.1 ∧
             NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (2 + 2 * ly))) s1Nd.2 ∧
             NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 2) restChs ∧
             NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth ∧
             (ly < 3 → hsCurPair t sp192 nextL nextR)) ∧
          c3.steps ≤ 2 + hsBodyStepBound ly ∧
          c3.cycles ≤ 2 + hsBodyCycBound ly)
        (fun s2 found _ hP2 _ => by
          obtain ⟨hs2pr1, hs2m1, hs2match, _, _⟩ := hP2
          have hs2pr_s : RegsPreserved hsLayerClob s s2 :=
            (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
          have hs2m_s : MemEqOutside (hsLayerRange ly sp192) s s2 :=
            hs1m_l.trans (hs2m1.sgWeaken hw_grind)
          cases found with
          | none =>
            obtain ⟨hs2pc, hs2_10⟩ := (hsGrindRes_none ly s2).mp hs2match
            refine (SimRun.of_steps_val none (Steps.refl s2)).conseq (by omega) ?_
            rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
            exact ⟨hs2pr_s, hs2m_s, ⟨hs2pc, hs2_10⟩, by dsimp only; omega, by dsimp only; omega⟩
          | some fw =>
            rcases fw with ⟨ctr, wdigs⟩
            obtain ⟨hs2pc, hctrLt, hs2_18, hs2ctr, ⟨rk, hrk, hwdEq⟩, hs2Digs, hs2S1i0, hs2S1i1⟩ :=
              (hsGrindRes_some ly s2 ctr wdigs).mp hs2match
            have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 ly := (hs2pr1 .x20 (by decide)).trans hs1_20
            have hstBr := symRun_reloc hsBrL3Sym hsIndepBrL3 (CodeAt.sub hc.hs 132 2 (by decide)) s2 hs2pc (by trivial)
            set s4 := hsBrL3Sym.res.st.toState s2 (hsBrL3Sym.res.pc.eval s2 + ((base + 0x210#64) - 0x1000#64))
            have hs4pr2 : RegsPreserved [.x5] s2 s4 := regsPreserved_of_sym hsPresBrL3 s2 _
            have hs4m2 : ∀ a, s4.getMem a = s2.getMem a := SymState.memEq_of_nil hsMemBrL3 s2 _
            have hs4_r1 : ∀ r, r ∉ hsGrindClob → s4.getReg r = s1.getReg r := fun r hr => by
              have h5 : r ≠ .x5 := fun h => hr (h ▸ by decide)
              rw [hs4pr2 r (by simp [h5]), hs2pr1 r hr]
            have hs4pr_s : RegsPreserved hsLayerClob s s4 :=
              hs2pr_s.sgComp (hs4pr2.sgWeaken (by decide))
            have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 ly := (hs4_r1 .x20 (by decide)).trans hs1_20
            have hs4m_s : MemEqOutside (hsLayerRange ly sp192) s s4 := fun a ha => (hs4m2 a).trans (hs2m_s a ha)
            have hs4ro : RodataAt s4 := hro.of_memEqOutside hs4m_s (fun r hr => by
              simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              have hch : htChainNarrOff ly + htL ly - 2 ≤ 133 := by
                rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
              have hmk : htMerkleNarrOff ly + hsLayerMerkleLen ly ≤ 170 := by
                rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
            have hs4sk : SkSeedInMem s4 skSeed :=
              hsk.of_memEqOutside hs4m_s (fun r hr => hdisjL 0x10 (by omega) r hr)
                (fun r hr => hdisjL 0x18 (by omega) r hr)
            have hs4digs : WotsDigsInMem s4 wdigs (htL ly) := fun c hc' => (hs4m2 _).trans (hs2Digs c hc')
            have hs4s1i0 : s4.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly wdigs) :=
              (hs4m2 _).trans hs2S1i0
            have hs4s1i1 : s4.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly wdigs) :=
              (hs4m2 _).trans hs2S1i1
            have hs4ctr : s4.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr :=
              (hs4m2 _).trans hs2ctr
            have hctrN : (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)).toNat = 0x1070 + 8 * ly := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega
            have hcr0N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)).toNat = 0x10a0 + 16 * ly := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
            have hcr8N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64).toNat = 0x10a8 + 16 * ly := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
            have hgdisj : ∀ a : Nat, a = 0x10a0 + 16 * ly ∨ a = 0x10a8 + 16 * ly ∨ (0x1360 ≤ a ∧ a < 0x1378) →
                ∀ r ∈ hsGrindMemRange ly sp192, a < r.1 ∨ r.2 ≤ a := by
              intro a ha r hr; simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hs4cr : s4.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
                s4.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) :=
              ⟨(hs4m2 _).trans ((hs2m1 _ (by rw [hcr0N]; exact hgdisj _ (Or.inl rfl))).trans hs1Cr0),
               (hs4m2 _).trans ((hs2m1 _ (by rw [hcr8N]; exact hgdisj _ (Or.inr (Or.inl rfl)))).trans hs1Cr8)⟩
            have hdigB : ∀ c < htL ly, wotsNat wdigs c ≤ htW ly - 1 := by
              intro c hc'
              have hv := unrankWots_validX hrk; rw [hwdEq] at hv
              have hc22 : c < 22 := lt_of_lt_of_le hc' (htL_le_22 ly)
              have hlt := hv.1.1 ⟨c, hc22⟩
              unfold wotsNat; simp only [hc22, ↓reduceDIte]; omega
            have hbodyDisj : ∀ a : Nat, 0x1060 ≤ a → a < 0x1600 →
                ∀ r ∈ hsBodyRange ly sp192, a < r.1 ∨ r.2 ≤ a := fun a ha1 ha2 r hr => by
              simp only [hsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hs4a0 : NodeAt s4 ADDR_AUTH0 auth0 := by
              have hAN : ∀ off : Nat, off ≤ 16 → (ADDR_AUTH0 + BitVec.ofNat 64 off).toNat = 0x1360 + off :=
                fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_AUTH0]; omega
              have hA0 : ADDR_AUTH0.toNat = 0x1360 := rfl
              refine ⟨(hs4m2 _).trans ((hs2m1 _ (by rw [hA0]; exact hgdisj _ (Or.inr (Or.inr ⟨le_rfl, by omega⟩)))).trans hs1Auth0.1),
                (hs4m2 _).trans ((hs2m1 _ (by rw [hAN 8 (by omega)]; exact hgdisj _ (Or.inr (Or.inr ⟨by omega, by omega⟩)))).trans hs1Auth0.2.1),
                (hs4m2 _).trans ((hs2m1 _ (by rw [hAN 16 (by omega)]; exact hgdisj _ (Or.inr (Or.inr ⟨by omega, by omega⟩)))).trans hs1Auth0.2.2)⟩
            dsimp only
            by_cases hly3 : ly < 3
            · rw [if_pos hly3]
              have hne3 : BitVec.ofNat 64 ly ≠ 3#64 := by
                intro h; have := congrArg BitVec.toNat h
                rw [bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 3 from rfl] at this; omega
              have hs4pc : s4.pc = base + 0x218#64 := by
                rw [SymState.toState_pc]; dsimp only [hsBrL3Sym.res]
                rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_20]; simp [hne3])]
                dsimp only [E.eval]; exact bv_reloc_off base 0x210#64 0x1008#64 0x218#64 (by decide)
              have hbody := SimRun.steps_then hstBr
                (hs_body_l012_spec hc skSeed ly tree lf wdigs auth0 sp192 hly3 hlfLt hdigB
                  hsp8 hspLo (by omega) s4 hs4pc hs4ro hs4sk hs4digs hs4s1i0 hs4s1i1 hs4a0
                  ((hs4_r1 .x2 (by decide)).trans hs1_2) hs4_20
                  ((hs4_r1 .x21 (by decide)).trans hs1_21) ((hs4_r1 .x22 (by decide)).trans hs1_22)
                  ((hs4_r1 .x23 (by decide)).trans hs1_23) ((hs4_r1 .x24 (by decide)).trans hs1_24)
                  ((hs4_r1 .x25 (by decide)).trans hs1_25) ((hs4_r1 .x26 (by decide)).trans hs1_26)
                  ((hs4_r1 .x27 (by decide)).trans hs1_27))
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
                (P₂ := fun t _ _ t' res c' =>
                  t' = t ∧ res = _ ∧ c' = ExecCost.zero)
                (fun t p _ _ _ => (SimRun.of_steps_val _ (Steps.refl t)).conseq le_rfl
                  (fun _ _ _ ⟨ht', hres, hc'⟩ _ => ⟨ht', hres, hc'⟩))
              apply hmb.conseq (by dsimp only [hsBrL3Sym.res]; omega)
              rintro t' res c ⟨t, p, c1, c2, ⟨c1', ⟨htpc, htpr4, htm4, htS1a, htS1b, htChs, htMk, htCur, hst1, hcyc1⟩, _, rfl⟩, _,
                ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
              exact ⟨hs4pr_s.sgComp (htpr4.sgWeaken (by decide)),
                hs4m_s.trans (htm4.sgWeaken (hw_body_layer ly sp192)),
                ⟨htpc, hctrLt,
                 (htm4 _ (by rw [hctrN]; exact hbodyDisj _ (by omega) (by omega))).trans hs4ctr,
                 (htm4 _ (by rw [hcr0N]; exact hbodyDisj _ (by omega) (by omega))).trans hs4cr.1,
                 (htm4 _ (by rw [hcr8N]; exact hbodyDisj _ (by omega) (by omega))).trans hs4cr.2,
                 htS1a, htS1b, htChs, htMk, fun _ => htCur⟩,
                by dsimp only [ExecCost.add, ExecCost.zero, hsBrL3Sym.res] at *; omega,
                by dsimp only [ExecCost.add, ExecCost.zero, hsBrL3Sym.res] at *; omega⟩
            · have hlyEq3 : ly = 3 := by omega
              subst hlyEq3
              rw [if_neg hly3]
              have hs4pc : s4.pc = base + 0x2dc#64 := by
                rw [SymState.toState_pc]; dsimp only [hsBrL3Sym.res]
                rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_20]; decide)]
                dsimp only [E.eval]; exact bv_reloc_off base 0x210#64 0x10cc#64 0x2dc#64 (by decide)
              have hs4l3 : L3HeapInMem s4 l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
                have hidxP : idx < 2 ^ (9 - lv) := lt_of_lt_of_le hidx (l3LvlLen_le_pow lv hlv)
                have h2p : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9)
                have hml3 : hsLayerMerkleLen 3 = 7 := rfl
                ((hl3.2 lv hlv).2 idx hidx).of_memEqOutside hs4m_s
                  (fun r hr => by simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, htChainNarrOff, htMerkleNarrOff, hml3, htL]; omega))
                  (fun r hr => by simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, htChainNarrOff, htMerkleNarrOff, hml3, htL]; omega))
                  (fun r hr => by simp only [hsLayerRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, htChainNarrOff, htMerkleNarrOff, hml3, htL]; omega))⟩⟩
              have hlf422 : lf < 422 := hlfLt
              have hbody := SimRun.steps_then hstBr
                (hs_body_l3_spec hc skSeed l3Heap lf wdigs sp192 hlf422 hdigB hsp8 hspLo (by omega) s4 hs4pc
                  hs4ro hs4sk hs4l3 hs4digs hs4s1i0 hs4s1i1 ((hs4_r1 .x2 (by decide)).trans hs1_2) hs4_20
                  ((hs4_r1 .x22 (by decide)).trans hs1_22) ((hs4_r1 .x25 (by decide)).trans hs1_25)
                  ((hs4_r1 .x27 (by decide)).trans hs1_27))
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
              apply hmb.conseq (by dsimp only [hsBrL3Sym.res]; omega)
              rintro t' res c ⟨t, p, c1, c2, ⟨c1', ⟨htpc, htpr4, htm4, htS1a, htS1b, htChs, htMk, hst1, hcyc1⟩, _, rfl⟩, _,
                ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
              exact ⟨hs4pr_s.sgComp (htpr4.sgWeaken (by decide)),
                hs4m_s.trans (htm4.sgWeaken (hw_body_layer 3 sp192)),
                ⟨htpc, hctrLt,
                 (htm4 _ (by rw [hctrN]; exact hbodyDisj _ (by omega) (by omega))).trans hs4ctr,
                 (htm4 _ (by rw [hcr0N]; exact hbodyDisj _ (by omega) (by omega))).trans hs4cr.1,
                 (htm4 _ (by rw [hcr8N]; exact hbodyDisj _ (by omega) (by omega))).trans hs4cr.2,
                 htS1a, htS1b, htChs, htMk, fun h => by omega⟩,
                by dsimp only [ExecCost.add, ExecCost.zero, hsBrL3Sym.res] at *; omega,
                by dsimp only [ExecCost.add, ExecCost.zero, hsBrL3Sym.res] at *; omega⟩)
      apply hbind2.conseq (by omega)
      rintro t res c ⟨_, found, c1, c2, ⟨_, _, _, hst1, hcyc1⟩, _, ⟨htpr, htm, htmatch, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨htpr, htm, htmatch,
        by dsimp only [ExecCost.add] at *; omega,
        by dsimp only [ExecCost.add] at *; omega⟩)
  apply hbind1.conseq (by omega)
  rintro t res c ⟨_, auth0, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hst1, hcyc1⟩, _,
    ⟨htpr, htm, htmatch, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨htpr, htm, htmatch,
    by dsimp only [ExecCost.add] at *; omega,
    by dsimp only [ExecCost.add] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSignLayer
