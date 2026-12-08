import ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeRec

/-!
# `M167_2832` Recursive HT Subtree Sign Proof (`HtTreeSignProof.lean`)

Proves `htSubtree_spec` (`CODE_ht_subtree`, 88 insns at `SG_PC_ht_subtree = 0x2a10`),
matching `Scheme.htSubtreeM` for HT layers `0..2` (`h ≤ 9`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.HtTreeSignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeRec

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Main Recursive Specification (`h ≤ 9`) -/

theorem htSubtree_spec {image : Image} (hc : HtSubtreeCode image)
    (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node)
    (hly : layer < 3) (htgt : targetLf < htN layer) (hpre_ne : precompSib ≠ targetLf)
    (hpre_lt : precompSib < 1024)
    (hdigB : ∀ c < htL layer, wotsNat digs c ≤ htW layer - 1) :
    ∀ (h : Nat), h ≤ htHeight layer - 1 →
      ∀ (baseIdx : Nat) (sp : Word) (s : MachineState),
        baseIdx + 2 ^ h ≤ 1024 →
        sp.toNat % 8 = 0 →
        0x100000 + 64 * h + 16 ≤ sp.toNat →
        sp.toNat + 40 ≤ 0x1000000 →
        s.pc = SG_PC_ht_subtree →
        s.getReg .x2 = sp →
        s.getReg .x10 = BitVec.ofNat 64 h →
        s.getReg .x11 = BitVec.ofNat 64 baseIdx →
        s.getReg .x20 = BitVec.ofNat 64 layer →
        s.getReg .x21 = BitVec.ofNat 64 tree →
        s.getReg .x22 = BitVec.ofNat 64 targetLf →
        s.getReg .x23 = BitVec.ofNat 64 precompSib →
        s.getReg .x24 = BitVec.ofNat 64 (htN layer) →
        s.getReg .x25 = BitVec.ofNat 64 (htL layer) →
        s.getReg .x26 = BitVec.ofNat 64 (htW layer - 1) →
        SkSeedInMem s skSeed →
        WotsDigsInMem s digs (htL layer) →
        NodeAt s ADDR_AUTH0 precompNode →
        SimRun image s (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h baseIdx)
          (htsStepBound (htW layer - 1) h)
          (fun t res c =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x10 = nodeLo0 res.1 ∧
            t.getReg .x11 = nodeLo1 res.1 ∧
            t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h →
              NodeArrayAt t ADDR_SG_AUTH h res.2.1 ∧
              ∃ chs, res.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
            (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h) →
              res.2.1 = [] ∧ res.2.2 = none) ∧
            RegsPreserved callerClob s t ∧
            MemEqOutside (htsRange sp h (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h))) s t ∧
            c.steps ≤ htsStepBound (htW layer - 1) h ∧
            c.cycles ≤ htsCycBound (htW layer - 1) h) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  have hL_le : htL layer ≤ 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have htgt_lt : targetLf < 1024 := lt_of_lt_of_le htgt (by
    unfold htN; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide)
  have hN : htHeight layer - 1 ≤ 9 := by
    rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  intro h
  induction h with
  | zero =>
    intro _ baseIdx sp s hbase hsp8 hspLo hspHi40 hpc hsp ha0 ha1 h20 h21 h22 h23 h24 h25 h26 hsk hdigs hpre
    exact htSubtree_base_spec hc skSeed layer tree targetLf digs precompSib precompNode
      hly htgt hpre_ne hpre_lt hdigB baseIdx sp s hbase hsp8 hspLo (by omega) hpc hsp ha0 ha1
      h20 h21 h22 h23 h24 h25 h26 hsk hdigs hpre
  | succ h' ih =>
    intro hh baseIdx sp s hbase hsp8 hspLo hspHi40 hpc hsp ha0 ha1 h20 h21 h22 h23 h24 h25 h26 hsk hdigs hpre
    have hspHi : sp.toNat ≤ 0x1000000 := by omega
    have hpow_pos : 1 ≤ 2 ^ h' := Nat.one_le_pow h' 2 (by decide)
    have hpow_le : 2 ^ h' ≤ 512 := by have : 2 ^ h' * 2 ≤ 1024 := (by rw [← Nat.pow_succ]; omega); omega
    have hbase_lt : baseIdx < 1024 := by rw [Nat.pow_succ] at hbase; omega
    set sp64 := sp + 0xffffffffffffffc0#64
    have hsp64_n : sp64.toNat = sp.toNat - 64 := hts_sp64_n sp (by omega) hspHi
    have hsp64_off : ∀ off : Nat, off ≤ 56 → (sp64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
      fun off ho => hts_sp_off sp 64 0xffffffffffffffc0#64 (by omega) hspHi (by decide) off (by omega)
    have hsp64_sub : sp.toNat - (64 * (h' + 1) + 144) ≤ sp.toNat - 64 := by omega
    have hsp32_sub : sp.toNat - (64 * (h' + 1) + 144) ≤ sp.toNat - 32 := by omega
    have hspChild_lo : sp.toNat - (64 * (h' + 1) + 144) ≤ sp64.toNat - (64 * h' + 144) := by omega
    have hspChild_hi : sp64.toNat ≤ sp.toNat := by omega
    have hsp64_gt : ∀ off : Nat, off ≤ 24 → 0x5c800 ≤ (sp64 + BitVec.ofNat 64 off).toNat :=
      fun off ho => by rw [hsp64_off off (by omega)]; omega
    have hauth9_sub : 0x5c600 + 32 * h' + 24 ≤ 0x5c600 + 32 * (h' + 1) := by omega
    have hauth9_lt_ch : 0x5c600 + 32 * h' + 24 ≤ 0x5c800 := by omega
    have hfr_out : ∀ (b : Bool) (off : Nat), off ≤ 56 →
        ∀ r ∈ htsRange sp64 h' b, (sp64 + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (sp64 + BitVec.ofNat 64 off).toNat :=
      fun b off ho r hr => by
        rw [hsp64_off off ho]
        cases b <;> simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
        · rcases hr with rfl | rfl | rfl <;> omega
        · rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
    -- 1. Prologue (`0`, `28..38`) + `jal ht_subtree` (left)
    obtain ⟨s2, hstPro, hs2pc, hs2_2, hs2_8, hs2_9, hs2_10, hs2_11, hs2_18, hs2pr, hs2m,
      hfr0, hfr8, hfr16, hfr24⟩ := hts_rec_pro hc h' baseIdx sp s (by omega) hpow_le hsp8 (by omega) hspHi40 hpc hsp ha0 ha1
    have hjalL := sg_jal hc.hts 35 0xf75ff0ef#32 0x1fff74#21 rfl rfl s2 hs2pc
    set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x1fff74#21)
    have hs3pc : s3.pc = pcBase := by dsimp only [s3, MachineState.setPC]; rw [hs2pc]; decide
    have hs3_ra : s3.getReg .x1 = pcBase + 0x90#64 := by
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs2pc]; decide
    have hs3m : MemEqOutside [(sp.toNat - 64, sp.toNat)] s s3 := fun a ha => by
      dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs2m a ha
    have hs3pr : RegsPreserved (.x2 :: .x8 :: .x9 :: .x18 :: callerClob) s s3 := fun r hr => by
      have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
      have h2 : r ∉ [.x2, .x5, .x8, .x9, .x10, .x11, .x18] := by revert hr; cases r <;> decide
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs2pr r h2]
    have hsk3 : SkSeedInMem s3 skSeed := hsk.of_memEqOutside hs3m
      (fun r hr => by simp at hr; subst hr; omega) (fun r hr => by simp at hr; subst hr; omega)
    have hdigs3 : WotsDigsInMem s3 digs (htL layer) := hdigs.of_memEqOutside hs3m
      (fun c hc' r hr => by simp at hr; subst hr; left; rw [hts_wotsDigs_toNat c (by omega)]; omega)
    have hpre3 : NodeAt s3 ADDR_AUTH0 precompNode := hpre.of_memEqOutside hs3m
      (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 : Word).toNat = 0x1360 from rfl]; omega)
      (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 + 8#64 : Word).toNat = 0x1368 from rfl]; omega)
      (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 + 16#64 : Word).toNat = 0x1370 from rfl]; omega)
    have hrecL := ih (by omega) baseIdx sp64 s3 (by rw [Nat.pow_succ] at hbase; omega)
      (by omega) (by omega) (by omega) hs3pc
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_2])
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_10])
      (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_11])
      ((hs3pr .x20 (by decide)).trans h20) ((hs3pr .x21 (by decide)).trans h21)
      ((hs3pr .x22 (by decide)).trans h22) ((hs3pr .x23 (by decide)).trans h23)
      ((hs3pr .x24 (by decide)).trans h24) ((hs3pr .x25 (by decide)).trans h25)
      ((hs3pr .x26 (by decide)).trans h26) hsk3 hdigs3 hpre3
    simp only [htSubtreeM]
    have hrunL := SimRun.steps_then (hstPro.trans hjalL) hrecL
    have hbindL := hrunL.bind
      (ideal₂ := fun lRes => do
        let rRes ← htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h' (baseIdx + 2 ^ h')
        let raw ← htNodeHashM layer tree (baseIdx / 2 ^ (h' + 1)) h' lRes.1 rRes.1
        let nd := merkleNodeOf (htNodeExtra layer h') raw
        if baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 * 2 ^ h' then
          if targetLf < baseIdx + 2 ^ h' then pure (nd, lRes.2.1 ++ [rRes.1], lRes.2.2)
          else pure (nd, rRes.2.1 ++ [lRes.1], rRes.2.2)
        else pure (nd, [], none))
      (m₂ := htsStepBound (htW layer - 1) h' + 111)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res.1 ∧ t.getReg .x11 = nodeLo1 res.1 ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) →
          NodeArrayAt t ADDR_SG_AUTH (h' + 1) res.2.1 ∧
          ∃ chs, res.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
        (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) → res.2.1 = [] ∧ res.2.2 = none) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s t ∧
        c2.steps ≤ htsStepBound (htW layer - 1) h' + 111 ∧
        c2.cycles ≤ htsCycBound (htW layer - 1) h' + 110 + 2 * ORACLE_QUERY_RISCV_CYCLES)
      (fun s4 lRes _ hP4 _ => by
        obtain ⟨c4', ⟨hs4pc, hl0, hl1, hl2, hlIn0, _, hs4pr3, hs4m3, _, _⟩, _, rfl⟩ := hP4
        have hlIn : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' →
            NodeArrayAt s4 ADDR_SG_AUTH h' lRes.2.1 ∧ HasHtsChains s4 layer lRes.2.2 := hlIn0
        clear hlIn0
        have hs4pc' : s4.pc = pcBase + 0x90#64 := by rw [hs4pc, hs3_ra]; decide
        have hs4_2 : s4.getReg .x2 = sp64 := by
          rw [hs4pr3 .x2 (by decide)]; dsimp only [s3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_2]
        have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (h' + 1) := by
          rw [hs4pr3 .x8 (by decide)]; dsimp only [s3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_8]
        have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 baseIdx := by
          rw [hs4pr3 .x9 (by decide)]; dsimp only [s3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_9]
        have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 (2 ^ h') := by
          rw [hs4pr3 .x18 (by decide)]; dsimp only [s3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_18]
        -- 2. Save lNd (`40..44`) + `jal ht_subtree` (right)
        obtain ⟨s5, hstMid, hs5pc, hs5_10, hs5_11, hs5pr4, hs5m4, hlNd0, hlNd1, hlNd2⟩ :=
          hts_rec_mid hc h' baseIdx lRes.1 sp s4 (by omega) hsp8 (by omega) hspHi hs4pc' hs4_2 hs4_8 hs4_9 hs4_18 hl0 hl1 hl2
        have hjalR := sg_jal hc.hts 41 0xf5dff0ef#32 0x1fff5c#21 rfl rfl s5 hs5pc
        set s6 := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 0x1fff5c#21)
        have hs6pc : s6.pc = pcBase := by dsimp only [s6, MachineState.setPC]; rw [hs5pc]; decide
        have hs6_ra : s6.getReg .x1 = pcBase + 0xa8#64 := by
          dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs5pc]; decide
        have hs6m4 : MemEqOutside [(sp.toNat - 32, sp.toNat)] s4 s6 := fun a ha => by
          dsimp only [s6]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hs5m4 a ha
        have hs6pr3 : RegsPreserved callerClob s3 s6 := fun r hr => by
          have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
          have h5 : r ∉ [.x10, .x11] := by revert hr; cases r <;> decide
          dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hs5pr4 r h5, hs4pr3 r hr]
        obtain ⟨hsk4, hdigs4, hpre4⟩ := hts_preserve_inputs hs4m3 (by omega) hly hsk3 hdigs3 hpre3
        have hrecR := ih (by omega) (baseIdx + 2 ^ h') sp64 s6 (by rw [Nat.pow_succ] at hbase; omega)
          (by omega) (by omega) (by omega) hs6pc
          (by dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5pr4 .x2 (by simp), hs4_2])
          (by dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_10])
          (by dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5_11])
          ((hs6pr3 .x20 (by decide)).trans ((hs3pr .x20 (by decide)).trans h20))
          ((hs6pr3 .x21 (by decide)).trans ((hs3pr .x21 (by decide)).trans h21))
          ((hs6pr3 .x22 (by decide)).trans ((hs3pr .x22 (by decide)).trans h22))
          ((hs6pr3 .x23 (by decide)).trans ((hs3pr .x23 (by decide)).trans h23))
          ((hs6pr3 .x24 (by decide)).trans ((hs3pr .x24 (by decide)).trans h24))
          ((hs6pr3 .x25 (by decide)).trans ((hs3pr .x25 (by decide)).trans h25))
          ((hs6pr3 .x26 (by decide)).trans ((hs3pr .x26 (by decide)).trans h26))
          (hsk4.of_memEqOutside hs6m4 (fun r hr => by simp at hr; subst hr; omega) (fun r hr => by simp at hr; subst hr; omega))
          (hdigs4.of_memEqOutside hs6m4 (fun c hc' r hr => by simp at hr; subst hr; left; rw [hts_wotsDigs_toNat c (by omega)]; omega))
          (hpre4.of_memEqOutside hs6m4
            (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 : Word).toNat = 0x1360 from rfl]; omega)
            (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 + 8#64 : Word).toNat = 0x1368 from rfl]; omega)
            (fun r hr => by simp at hr; subst hr; left; rw [show (ADDR_AUTH0 + 16#64 : Word).toNat = 0x1370 from rfl]; omega))
        have hrunR := SimRun.steps_then (hstMid.trans hjalR) hrecR
        have hbindR := hrunR.bind
          (ideal₂ := fun rRes => do
            let raw ← htNodeHashM layer tree (baseIdx / 2 ^ (h' + 1)) h' lRes.1 rRes.1
            let nd := merkleNodeOf (htNodeExtra layer h') raw
            if baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 * 2 ^ h' then
              if targetLf < baseIdx + 2 ^ h' then pure (nd, lRes.2.1 ++ [rRes.1], lRes.2.2)
              else pure (nd, rRes.2.1 ++ [lRes.1], rRes.2.2)
            else pure (nd, [], none))
          (m₂ := 104)
          (P₂ := fun _ _ _ t res c2 =>
            t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            t.getReg .x10 = nodeLo0 res.1 ∧ t.getReg .x11 = nodeLo1 res.1 ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) →
              NodeArrayAt t ADDR_SG_AUTH (h' + 1) res.2.1 ∧
              ∃ chs, res.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
            (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) → res.2.1 = [] ∧ res.2.2 = none) ∧
            RegsPreserved callerClob s t ∧
            MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s t ∧
            c2.steps ≤ 104 ∧ c2.cycles ≤ 103 + 2 * ORACLE_QUERY_RISCV_CYCLES)
          (fun s7 rRes _ hP7 _ => by
            obtain ⟨c7', ⟨hs7pc, hr0, hr1, hr2, hrIn0, _, hs7pr6, hs7m6, _, _⟩, _, rfl⟩ := hP7
            have hrIn : baseIdx + 2 ^ h' ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' + 2 ^ h' →
                NodeArrayAt s7 ADDR_SG_AUTH h' rRes.2.1 ∧ HasHtsChains s7 layer rRes.2.2 := hrIn0
            clear hrIn0
            have hs7pc' : s7.pc = pcBase + 0xa8#64 := by rw [hs7pc, hs6_ra]; decide
            have hs7pr3 : RegsPreserved callerClob s3 s7 := hs6pr3.sgComp hs7pr6
            have hs7_2 : s7.getReg .x2 = sp64 := by
              rw [hs7pr3 .x2 (by decide)]; dsimp only [s3]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_2]
            have hs7_8 : s7.getReg .x8 = BitVec.ofNat 64 (h' + 1) := by
              rw [hs7pr3 .x8 (by decide)]; dsimp only [s3]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_8]
            have hs7_9 : s7.getReg .x9 = BitVec.ofNat 64 baseIdx := by
              rw [hs7pr3 .x9 (by decide)]; dsimp only [s3]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_9]
            have hs7_18 : s7.getReg .x18 = BitVec.ofNat 64 (2 ^ h') := by
              rw [hs7pr3 .x18 (by decide)]; dsimp only [s3]
              rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_18]
            have hs7_fr : ∀ off : Nat, off ≤ 24 → s7.getMem (sp64 + BitVec.ofNat 64 off) = s2.getMem (sp64 + BitVec.ofNat 64 off) := fun off ho => by
              rw [hs7m6 _ (hfr_out _ off (by omega)), hs6m4 _ (fun r hr => by simp at hr; subst hr; left; rw [hsp64_off off (by omega)]; omega),
                hs4m3 _ (hfr_out _ off (by omega))]; dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
            have hs7m_s : MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s s7 := by
              have h1 : MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s s3 :=
                hs3m.sgWeaken (fun r hr => by
                  simp at hr; subst hr
                  cases decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) <;>
                    exact ⟨(sp.toNat - (64 * (h' + 1) + 144), sp.toNat), by simp [htsRange], hsp64_sub, le_rfl⟩)
              have h2 := hts_range_weaken hs4m3 (sp2 := sp) (h2 := h' + 1)
                (b2 := decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1))) hspChild_lo hspChild_hi (Nat.le_succ h')
                (fun hL => decide_eq_true (by have := of_decide_eq_true hL; rw [Nat.pow_succ]; omega))
              have h3 : MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s4 s6 :=
                hs6m4.sgWeaken (fun r hr => by
                  simp at hr; subst hr
                  cases decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) <;>
                    exact ⟨(sp.toNat - (64 * (h' + 1) + 144), sp.toNat), by simp [htsRange], hsp32_sub, le_rfl⟩)
              have h4 := hts_range_weaken hs7m6 (sp2 := sp) (h2 := h' + 1)
                (b2 := decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1))) hspChild_lo hspChild_hi (Nat.le_succ h')
                (fun hR => decide_eq_true (by have := of_decide_eq_true hR; rw [Nat.pow_succ]; omega))
              exact h1.trans (h2.trans (h3.trans h4))
            have hL7 : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' →
                NodeArrayAt s7 ADDR_SG_AUTH h' lRes.2.1 ∧ HasHtsChains s7 layer lRes.2.2 := fun hL => by
              have hR_false : decide (baseIdx + 2 ^ h' ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' + 2 ^ h') = false :=
                decide_eq_false (by omega)
              have hm6' : MemEqOutside (htsRange sp64 h' false) s6 s7 := by rw [← hR_false]; exact hs7m6
              obtain ⟨hlAuth, chs, hlChEq, hchsLen, hlChMem⟩ := hlIn hL
              refine ⟨(hlAuth.of_memEqOutside hs6m4 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                  simp at hr; subst hr; right; simp [ADDR_SG_AUTH]; omega)).of_memEqOutside hm6'
                (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                  simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl
                  · left; simp [ADDR_SG_AUTH]
                  · left; simp [ADDR_SG_AUTH]
                  · right; simp [ADDR_SG_AUTH]; omega),
                chs, hlChEq, hchsLen, sgChains_of_memEq_hts (fun j hj => (hlChMem j hj).of_memEqOutside hs6m4
                  (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
                  (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
                  (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)) hm6' (by omega) (by omega)⟩
            -- 3. Post-rec auth capture (`46..69`) + header (`70..79`) + `hash_merge_m` (`80`)
            obtain ⟨s9, k9, hk9, hstAuth, hs9pc, hs9pr7, h9_12, h9_13, h9_14, h9_15, h9_16, h9_17, hs9In, hs9Out⟩ :=
              hts_rec_auth hc layer h' baseIdx targetLf lRes.1 rRes.1 lRes.2.1 rRes.2.1 lRes.2.2 rRes.2.2 sp s7
                hly (by omega) hbase htgt_lt hsp8 hspLo hspHi hs7pc' hs7_2 hs7_8 hs7_9 hs7_18
                ((hs7pr3 .x22 (by decide)).trans ((hs3pr .x22 (by decide)).trans h22)) hr0 hr1 hr2
                ⟨(hs7m6 _ (hfr_out _ 32 (by omega))).trans (by dsimp only [s6]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hlNd0),
                 (hs7m6 _ (hfr_out _ 40 (by omega))).trans (by dsimp only [s6]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hlNd1),
                 (hs7m6 _ (hfr_out _ 48 (by omega))).trans (by dsimp only [s6]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hlNd2)⟩
                hL7 hrIn
            obtain ⟨s10, hstHdr, hs10pc, hs10_10, hs10_11, hs10pr9, hs10m9⟩ :=
              hts_rec_hdr hc layer tree h' baseIdx s9 hly (by omega) hbase_lt hs9pc
                ((hs9pr7 .x8 (by decide)).trans hs7_8) ((hs9pr7 .x9 (by decide)).trans hs7_9)
                ((hs9pr7 .x20 (by decide)).trans ((hs7pr3 .x20 (by decide)).trans ((hs3pr .x20 (by decide)).trans h20)))
                ((hs9pr7 .x21 (by decide)).trans ((hs7pr3 .x21 (by decide)).trans ((hs3pr .x21 (by decide)).trans h21)))
            have hjalM := sg_jal hc.hts 76 0xa91fe0ef#32 0x1fea90#21 rfl rfl s10 hs10pc
            set s11 := (s10.setReg .x1 (s10.pc + 4#64)).setPC (s10.pc + signExtend21 0x1fea90#21)
            have hs11pc : s11.pc = SG_PC_hout_nodem + 0x34#64 := by dsimp only [s11, MachineState.setPC]; rw [hs10pc]; decide
            have hs11_ra : s11.getReg .x1 = pcBase + 0x134#64 := by
              dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs10pc]; decide
            have he1 : htNodeExtra layer h' = 1 := htNodeExtra_sub hly (by omega)
            have hhm := RepSpecs.mergeRep_spec (ret := pcBase + 0x134#64) hc.rep hc.htl.hmm s11 hs11pc
              (by rw [hs11_ra]; decide) (off := 0x614#21)
              (fun u hu => by rw [CodeAt.fetch_at hc.hts 77 0x614000ef#32 rfl u hu]; rfl) (by decide)
              KIND_H_HT layer tree (baseIdx / 2 ^ (h' + 1)) h' (by decide) lRes.1 rRes.1
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10_10])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10_11])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x12 (by simp), h9_12])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x13 (by simp), h9_13])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x14 (by simp), h9_14])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x15 (by simp), h9_15])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x16 (by simp), h9_16])
              (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs10pr9 .x17 (by simp), h9_17])
            have hrunM : SimRun image s7 (htNodeHashM layer tree (baseIdx / 2 ^ (h' + 1)) h' lRes.1 rRes.1) (k9 + 69)
                (fun t raw c => t.pc = pcBase + 0x138#64 ∧
                  t.getReg .x10 = nodeLo0 (merkleNodeOf (htNodeExtra layer h') raw) ∧
                  t.getReg .x11 = nodeLo1 (merkleNodeOf (htNodeExtra layer h') raw) ∧
                  t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htNodeExtra layer h') raw)) ∧
                  RegsPreserved (.x1 :: houtNodeC1Clob) s11 t ∧ MemEqOutside hashBufRange s11 t ∧
                  c.steps ≤ k9 + 69 ∧ c.cycles ≤ k9 + 70 + 2 * ORACLE_QUERY_RISCV_CYCLES) := by
              rw [RepSpecs.htNodeHashM_double he1, he1]
              refine (SimRun.steps_then ((hstAuth.trans hstHdr).trans hjalM) hhm).conseq
                (by omega) ?_
              rintro t raw c ⟨c', ⟨h1, h2, h3, h4, h5, h6, rfl⟩, _, rfl⟩ _
              refine ⟨by rw [h1]; decide, h2, h3, h4, h5, h6, ?_, ?_⟩ <;>
                dsimp only [ExecCost.add, htsRHdrSym.res] <;> omega
            have hbindM := hrunM.bind
              (ideal₂ := fun raw =>
                let nd := merkleNodeOf (htNodeExtra layer h') raw
                if baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 * 2 ^ h' then
                  if targetLf < baseIdx + 2 ^ h' then pure (nd, lRes.2.1 ++ [rRes.1], lRes.2.2)
                  else pure (nd, rRes.2.1 ++ [lRes.1], rRes.2.2)
                else pure (nd, [], none))
              (m₂ := 8)
              (P₂ := fun _ _ _ t res c2 =>
                t.pc = s.getReg .x1 &&& ~~~1#64 ∧
                t.getReg .x10 = nodeLo0 res.1 ∧ t.getReg .x11 = nodeLo1 res.1 ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
                (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) →
                  NodeArrayAt t ADDR_SG_AUTH (h' + 1) res.2.1 ∧
                  ∃ chs, res.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
                (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) → res.2.1 = [] ∧ res.2.2 = none) ∧
                RegsPreserved callerClob s t ∧
                MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s t ∧
                c2.steps = 8 ∧ c2.cycles = 8)
              (fun s12 raw _ hP12 _ => by
                obtain ⟨hs12pc', hs12_10, hs12_11, hs12_12, hs12pr11, hs12m11, _, _⟩ := hP12
                have hs12pr0 : RegsPreserved (.x2 :: .x8 :: .x9 :: .x18 :: callerClob) s s12 := fun r hr => by
                  have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
                  have h12 : r ∉ Reg.x1 :: houtNodeC1Clob := by revert hr; cases r <;> decide
                  have h10 : r ∉ [.x5, .x10, .x11] := by revert hr; cases r <;> decide
                  have h9  : r ∉ [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17] := by revert hr; cases r <;> decide
                  have hcc : r ∉ callerClob := by revert hr; cases r <;> decide
                  rw [hs12pr11 r h12]; dsimp only [s11]
                  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm,
                    hs10pr9 r h10, hs9pr7 r h9, hs7pr3 r hcc, hs3pr r hr]
                have hs12_2 : s12.getReg .x2 = sp64 := by
                  rw [hs12pr11 .x2 (by decide)]; dsimp only [s11]
                  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                    hs10pr9 .x2 (by simp), hs9pr7 .x2 (by simp), hs7_2]
                have hs12m9 : MemEqOutside [(0x1000, 0x1060)] s9 s12 := fun a ha => by
                  rw [hs12m11 a ha]; dsimp only [s11]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs10m9 a]
                have hfr12 : ∀ off : Nat, off ≤ 24 → s12.getMem (sp64 + BitVec.ofNat 64 off) = s2.getMem (sp64 + BitVec.ofNat 64 off) := fun off ho => by
                  rw [hs12m9 _ (fun r hr => by simp at hr; subst hr; right; exact Nat.le_trans (by decide) (hsp64_gt off ho))]
                  by_cases hIn : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)
                  · rw [(hs9In hIn).1 _ (fun r hr => by simp at hr; subst hr; right; exact Nat.le_trans hauth9_lt_ch (hsp64_gt off ho)), hs7_fr off ho]
                  · rw [hs9Out hIn, hs7_fr off ho]
                have hfr12_0 : s12.getMem sp64 = s.getReg .x1 := by
                  have h := hfr12 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h.trans hfr0
                obtain ⟨t, hstEp, htpc, h10, h11, h12, htpr, htm12⟩ :=
                  hts_rec_ep hc (htNodeExtra layer h') raw sp s s12 hsp8 (by omega) hspHi40 hsp hs12pc' hs12_2 hs12pr0 hs12_10 hs12_11 hs12_12
                    hfr12_0 ((hfr12 8 (by omega)).trans hfr8) ((hfr12 16 (by omega)).trans hfr16) ((hfr12 24 (by omega)).trans hfr24)
                have hpow_eq : baseIdx + 2 * 2 ^ h' = baseIdx + 2 ^ (h' + 1) := by rw [Nat.pow_succ']
                have hresVal : (if baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 * 2 ^ h' then
                    if targetLf < baseIdx + 2 ^ h' then pure (merkleNodeOf (htNodeExtra layer h') raw, lRes.2.1 ++ [rRes.1], lRes.2.2)
                    else pure (merkleNodeOf (htNodeExtra layer h') raw, rRes.2.1 ++ [lRes.1], rRes.2.2)
                  else pure (merkleNodeOf (htNodeExtra layer h') raw, [], none) : OracleComp HashSpec _) =
                  pure (merkleNodeOf (htNodeExtra layer h') raw,
                    if baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) then
                      if targetLf < baseIdx + 2 ^ h' then lRes.2.1 ++ [rRes.1] else rRes.2.1 ++ [lRes.1]
                    else [],
                    if baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) then
                      if targetLf < baseIdx + 2 ^ h' then lRes.2.2 else rRes.2.2
                    else none) := by
                  rw [hpow_eq]
                  by_cases h1 : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)
                  · by_cases h2 : targetLf < baseIdx + 2 ^ h' <;> simp only [h1, h2, ↓reduceIte, and_self]
                  · simp only [h1, ↓reduceIte]
                rw [hresVal]
                refine (SimRun.of_steps_val _ hstEp).conseq (by omega) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                refine ⟨htpc, h10, h11, h12, ?_, fun hOut => by simp [hOut], htpr, ?_, rfl, rfl⟩
                · intro hIn; obtain ⟨_, hauth9, chs, hchEq, hchsLen, hch9⟩ := hs9In hIn
                  rw [if_pos hIn, if_pos hIn]
                  refine ⟨(hauth9.of_memEqOutside hs12m9 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                      simp at hr; subst hr; left; simp [ADDR_SG_AUTH])).of_memEqOutside (ranges := [])
                      (fun a _ => htm12 a) (by simp [ADDR_SG_AUTH]; omega) (by simp),
                    chs, hchEq, hchsLen, fun j hj => (hch9 j hj).of_memEqOutside
                      (fun a ha => (htm12 a).trans (hs12m9 a ha))
                      (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
                      (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
                      (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)⟩
                · have hs9m7 : MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s7 s9 := by
                    by_cases hIn : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)
                    · rw [decide_eq_true hIn]; intro a ha
                      have hauth := ha (0x5c600, 0x5c600 + 32 * (h' + 1)) (by simp [htsRange])
                      exact (hs9In hIn).1 a (fun r hr => by
                        simp at hr; subst hr
                        rcases hauth with h | h
                        · left; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
                        · right; exact Nat.le_trans hauth9_sub h)
                    · intro a _; exact hs9Out hIn a
                  have hs12m9' : MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s9 s12 :=
                    hs12m9.sgWeaken (fun r hr => by
                      simp at hr; subst hr
                      cases decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) <;>
                        exact ⟨(0x1000, 0x1060), by simp [htsRange], le_rfl, le_rfl⟩)
                  intro a ha; rw [htm12 a]; exact (hs7m_s.trans (hs9m7.trans hs12m9')) a ha)
            apply hbindM.conseq
            · omega
            · rintro t res c ⟨_, raw, c1, c2, ⟨_, _, _, _, _, _, hst1, hcyc1⟩, _,
                ⟨htpc, h10, h11, h12, hin, hout, htpr, htm, hst2, hcyc2⟩, _, rfl⟩ _
              exact ⟨htpc, h10, h11, h12, hin, hout, htpr, htm,
                by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩)
        apply hbindR.conseq
        · omega
        · rintro t res c ⟨_, rRes, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
            ⟨htpc, h10, h11, h12, hin, hout, htpr, htm, hst2, hcyc2⟩, _, rfl⟩ _
          exact ⟨htpc, h10, h11, h12, hin, hout, htpr, htm,
            by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩)
    rw [htsStepBound_succ, htsCycBound_succ]
    apply hbindL.conseq
    · omega
    · rintro t res c ⟨_, lRes, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
        ⟨htpc, h10, h11, h12, hin, hout, htpr, htm, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨htpc, h10, h11, h12, hin, hout, htpr, htm,
        by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.HtTreeSignProof
