import ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

/-!
# `M167_2832` Recursive HT Subtree Sign Helpers (`SgHtSubtreeRec.lean`)

Helpers for `HtTreeSignProof.htSubtree_spec` (`CODE_ht_subtree` + `CODE_sg_hts_entry` + `CODE_sg_rep_sel_hts`):
- `hts_pad_sub_spec`: Method P2 maximal all-pad subtree shortcut (`h' + 1`, `htN layer ≤ baseIdx`).
- `hts_rec_pro`: recursive entry through `CODE_sg_hts_entry` + prologue (`15` steps).
- `hts_rec_mid`, `hts_rec_auth`, `hts_rec_hdr`, `hts_rec_merge_rep`, `hts_rec_ep`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeRec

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
open ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.HtPadSubtreeProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def HasHtsChains (t : MachineState) (layer : Nat) (opt : Option (List Node)) : Prop :=
  ∃ chs, opt = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs

theorem hts_sp64_n (sp : Word) (hspLo : 64 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000) :
    (sp + 0xffffffffffffffc0#64).toNat = sp.toNat - 64 := by
  have h := hts_sp_off sp 64 0xffffffffffffffc0#64 hspLo hspHi (by decide) 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h

theorem hts_dec_h (h' : Nat) (hh : h' < 9) :
    BitVec.ofNat 64 (h' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 h' := by
  have h := bv_add_neg_const (BitVec.ofNat 64 (h' + 1)) 0xffffffffffffffff#64 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by decide)
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.add_sub_cancel] at h; exact h

theorem hts_srl_pow (baseIdx h' : Nat) (hbase : baseIdx < 1024) (hh : h' < 9) :
    BitVec.ofNat 64 baseIdx >>> ((BitVec.ofNat 64 (h' + 1)).toNat % 64) =
      BitVec.ofNat 64 (baseIdx / 2 ^ (h' + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : h' + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : h' + 1 < 64),
    Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]

/-! ### Helper 0: Method P2 Pruned All-Pad Subtree (`h' + 1`, `htN layer ≤ baseIdx`) -/

theorem hts_pad_sub_spec {image : Image} (hc : HtSubtreeCode image)
    (skSeed : BitVec 128) (layer tree targetLf h' baseIdx : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node)
    (hly : layer < 3) (htgt : targetLf < htN layer) (hh : h' + 1 ≤ htHeight layer - 1)
    (hbase : baseIdx + 2 ^ (h' + 1) ≤ 1024) (halign : baseIdx % 2 ^ (h' + 1) = 0)
    (hpad : htN layer ≤ baseIdx)
    (sp : Word) (s : MachineState)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 + 64 * (h' + 1) + 16 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hpc : s.pc = SG_PC_ht_subtree) (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (h' + 1))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 baseIdx)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 layer)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (htN layer))
    (hsk : SkSeedInMem s skSeed) :
    SimRun image s (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (h' + 1) baseIdx)
      (htsStepBound (htW layer - 1) (h' + 1))
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res.1 ∧
        t.getReg .x11 = nodeLo1 res.1 ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) →
          NodeArrayAt t ADDR_SG_AUTH (h' + 1) res.2.1 ∧
          ∃ chs, res.2.2 = some chs ∧ chs.length = htL layer ∧ SgChainsInMem t chs) ∧
        (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) →
          res.2.1 = [] ∧ res.2.2 = none) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htsRange sp (h' + 1) (decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)))) s t ∧
        c.steps ≤ htsStepBound (htW layer - 1) (h' + 1) ∧
        c.cycles ≤ htsCycBound (htW layer - 1) (h' + 1)) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcEnt := SG_PC_hts_entry
  have hW_ge : 41 ≤ htW layer - 1 := by
    unfold htW; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have hN_le : htN layer ≤ 992 := by
    unfold htN; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have hh8 : h' < 8 := by
    by_contra hge
    have hpow : 2 ^ 9 ≤ 2 ^ (h' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [htN, htHeight] at hpad hh; omega)
  have hpow_pos : 1 ≤ 2 ^ (h' + 1) := Nat.one_le_pow (h' + 1) 2 (by decide)
  have hbase_lt : baseIdx < 1024 := by omega
  have hidx_mul : (baseIdx / 2 ^ (h' + 1)) * 2 ^ (h' + 1) = baseIdx :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero halign)
  have hidx_lt : baseIdx / 2 ^ (h' + 1) < 1024 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hbase_lt
  have hnotIn : ¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) := by omega
  have hdecF : decide (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) = false :=
    decide_eq_false hnotIn
  have he_le : htNodeExtra layer h' ≤ 2 := by
    rcases htNodeExtra_cases_lt (by omega : h' < htHeight layer - 1) with h | h <;> omega
  have hne0 : BitVec.ofNat 64 (h' + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; omega
  -- 1. `[0] jal x0, SG_PC_hts_entry` → `bne` taken → `bgeu` taken → `htsEntPadPro` (6) → `jal ht_pad_subtree`
  have hj0 := hts_j hc.hts 0 0x1cc0106f#32 0x11cc#21 rfl rfl s (by rw [hpc]; decide)
  set s0a := s.setPC (s.pc + signExtend21 0x11cc#21)
  have hs0apc : s0a.pc = pcEnt := by dsimp only [s0a, MachineState.setPC]; rw [hpc]; decide
  have hsubE0 : CodeAt image pcEnt htsEntChk0 := by simpa [htsEntChk0] using CodeAt.sub hc.htsEnt 0 1 (by decide)
  have hstE0 := symRun_reloc htsEntChk0Sym htsIndepEntChk0 hsubE0 s0a hs0apc (by trivial)
  set s0b := htsEntChk0Sym.res.st.toState s0a (htsEntChk0Sym.res.pc.eval s0a + (pcEnt - 0x1000#64))
  have hs0bpc : s0b.pc = pcEnt + 8#64 := by
    rw [SymState.toState_pc]; dsimp only [htsEntChk0Sym.res]
    rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, s0a]; rw [MachineState.getReg_setPC, ha0]; simp [hne0])]
    dsimp only [E.eval]; exact bv_reloc_eq pcEnt 0x1008#64 8#64 (by decide)
  have hs0br : ∀ r, s0b.getReg r = s.getReg r := fun r => by
    rw [regsPreserved_of_sym htsPresEntChk0 s0a _ r (by simp)]; dsimp only [s0a]; rw [MachineState.getReg_setPC]
  have hs0bm : ∀ a, s0b.getMem a = s.getMem a := fun a => by
    rw [SymState.memEq_of_nil htsMemEntChk0 s0a _ a]; dsimp only [s0a]; rw [MachineState.getMem_setPC]
  have hstEN := symRun_reloc htsEntChkNSym htsIndepEntChkN (CodeAt.sub hc.htsEnt 2 1 (by decide)) s0b hs0bpc (by trivial)
  set s1 := htsEntChkNSym.res.st.toState s0b (htsEntChkNSym.res.pc.eval s0b + ((pcEnt + 8#64) - 0x1000#64))
  have hs1pc : s1.pc = pcEnt + 0x10#64 := by
    rw [SymState.toState_pc]; dsimp only [htsEntChkNSym.res]
    rw [sgEval_ite_true (by
      dsimp only [CmpOp.eval, E.eval]; rw [hs0br, hs0br, ha1, h24]
      simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : htN layer < 2 ^ 64)]; omega)]
    dsimp only [E.eval]; exact bv_reloc_off pcEnt 8#64 0x1008#64 0x10#64 (by decide)
  have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => (regsPreserved_of_sym htsPresEntChkN s0b _ r (by simp)).trans (hs0br r)
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil htsMemEntChkN s0b _ a).trans (hs0bm a)
  set sp16 := sp + 0xfffffffffffffff0#64
  have hsp16_n : sp16.toNat = sp.toNat - 16 := by
    have h := hts_sp_off sp 16 0xfffffffffffffff0#64 (by omega) hspHi (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hsp16_back : sp16 + 16#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsp16_n, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hstPP := symRun_reloc htsEntPadProSym htsIndepEntPadPro (CodeAt.sub hc.htsEnt 4 6 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, htsEntPadProSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hs1r, hsp]
        have hraw : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := hsp16_n
        exact bgsAccessValid8 (by rw [hraw]; omega) (by rw [hraw]; omega))
  set s2 := htsEntPadProSym.res.st.toState s1 (htsEntPadProSym.res.pc.eval s1 + ((pcEnt + 0x10#64) - 0x1000#64))
  have hs2pc : s2.pc = pcEnt + 0x28#64 := by
    rw [SymState.toState_pc]; dsimp only [htsEntPadProSym.res, E.eval]
    exact bv_reloc_off pcEnt 0x10#64 0x1018#64 0x28#64 (by decide)
  have hs2pr1 : RegsPreserved [.x2, .x10, .x11, .x12, .x13] s1 s2 := regsPreserved_of_sym htsPresEntPadPro s1 _
  have hs2_2 : s2.getReg .x2 = sp16 := by
    rw [SymState.toState_getReg]; dsimp only [htsEntPadProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs1r, hsp]
  have hs2m : MemEqOutside [(sp.toNat - 16, sp.toNat)] s s2 := by
    have hm12 : MemEqOutside [(sp.toNat - 16, sp.toNat)] s1 s2 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [htsEntPadProSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp]; intro heq; subst heq
      have hraw : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := hsp16_n
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hraw] at h; omega)
    exact fun a ha => (hm12 a ha).trans (hs1m a)
  have hs2_ra : s2.getMem sp16 = s.getReg .x1 := by
    rw [SymState.toState_getMem]; dsimp only [htsEntPadProSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp])]
    exact hs1r .x1
  have hjal := sg_jal hc.htsEnt 10 0xee1fd0ef#32 0x1fdee0#21 rfl rfl s2 hs2pc
  set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x1fdee0#21)
  have hs3pc : s3.pc = SG_PC_hout_nodem + 0x438#64 := by dsimp only [s3, MachineState.setPC]; rw [hs2pc]; decide
  have hs3_ra : s3.getReg .x1 = pcEnt + 0x2c#64 := by
    dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs2pc]; decide
  have hs3m2 : ∀ a, s3.getMem a = s2.getMem a := fun a => by
    dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsk3 : SkSeedInMem s3 skSeed := (hsk.of_memEqOutside hs2m
    (fun r hr => by simp at hr; subst hr; omega) (fun r hr => by simp at hr; subst hr; omega)).of_memEqOutside
    (ranges := []) (fun a _ => hs3m2 a) (by simp) (by simp)
  have hhps := htPadSubtree_spec hc.htl skSeed layer tree h' (baseIdx / 2 ^ (h' + 1))
    (by omega) hh8 (by rw [hidx_mul]; omega) (by omega) sp16 (by omega) (by omega) (by omega) s3 hs3pc
    (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_2])
    (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          SymState.toState_getReg]; dsimp only [htsEntPadProSym.res, RegFile.get, E.eval]; rw [hs1r, h20])
    (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          SymState.toState_getReg]; dsimp only [htsEntPadProSym.res, RegFile.get, E.eval]; rw [hs1r, h21])
    (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          SymState.toState_getReg]; dsimp only [htsEntPadProSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs1r, ha0, hts_dec_h h' (by omega)])
    (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          SymState.toState_getReg]; dsimp only [htsEntPadProSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs1r, ha1, hs1r, ha0, hts_srl_pow baseIdx h' hbase_lt (by omega)])
    hsk3
  have hpreSteps := ((((hj0.trans hstE0).trans hstEN).trans hstPP).trans hjal)
  have hrun1 := SimRun.steps_then hpreSteps hhps
  simp only [htSubtreeM, if_pos hpad]
  have hbind := hrun1.bind
    (ideal₂ := fun raw => pure (merkleNodeOf (htNodeExtra layer h') raw, ([] : List Node), (none : Option (List Node))))
    (m₂ := 3)
    (P₂ := fun _ raw _ t res c2 =>
      res = (merkleNodeOf (htNodeExtra layer h') raw, [], none) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf (htNodeExtra layer h') raw) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf (htNodeExtra layer h') raw) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htNodeExtra layer h') raw)) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (htsRange sp (h' + 1) false) s t ∧
      c2.steps = 3 ∧ c2.cycles = 3)
    (fun s4 raw _ hP4 _ => by
      obtain ⟨c4', ⟨hs4pc, h10, h11, h12, hs4pr3, hs4m3, _, _, _, _⟩, _, rfl⟩ := hP4
      have hs4pc' : s4.pc = pcEnt + 0x2c#64 := by rw [hs4pc, hs3_ra]; decide
      have hs4_2 : s4.getReg .x2 = sp16 := by
        rw [hs4pr3 .x2 (by decide)]; dsimp only [s3]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_2]
      have hstEp := symRun_reloc htsEntPadEpSym htsIndepEntPadEp (CodeAt.sub hc.htsEnt 11 2 (by decide)) s4 hs4pc'
        (by dsimp only [Result.obligs, Oblig.all, htsEntPadEpSym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs4_2, BitVec.add_zero]
            have hraw : (sp + 0xfffffffffffffff0#64).toNat = sp.toNat - 16 := hsp16_n
            exact bgsAccessValid8 (by rw [hraw]; omega) (by rw [hraw]; omega))
      set s5 := htsEntPadEpSym.res.st.toState s4 (htsEntPadEpSym.res.pc.eval s4 + ((pcEnt + 0x2c#64) - 0x1000#64))
      have hs5pc : s5.pc = pcEnt + 0x34#64 := by
        rw [SymState.toState_pc]; dsimp only [htsEntPadEpSym.res, E.eval]
        exact bv_reloc_off pcEnt 0x2c#64 0x1008#64 0x34#64 (by decide)
      have hret := Steps.of_ret hc.htsEnt 13 rfl s5 (by rw [hs5pc])
      have hs5pr4 : RegsPreserved [.x1, .x2] s4 s5 := regsPreserved_of_sym htsPresEntPadEp s4 _
      have hs5m4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil htsMemEntPadEp s4 _
      have hs4_ra : s4.getMem sp16 = s.getReg .x1 :=
        (hs4m3 sp16 (fun r hr => by
          simp only [hpsRange, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> omega)).trans ((hs3m2 sp16).trans hs2_ra)
      have hs4m_s : MemEqOutside (htsRange sp (h' + 1) false) s s4 := fun a ha => by
        have ha_hps : ∀ r ∈ hpsRange sp16, a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => by
          simp only [hpsRange, List.mem_cons, List.not_mem_nil, or_false] at hr
          simp only [htsRange, Bool.false_eq_true, ↓reduceIte] at ha
          rcases hr with rfl | rfl
          · have hst := ha (sp.toNat - (64 * (h' + 1) + 144), sp.toNat) (by simp); rw [hsp16_n]; omega
          · exact ha (0x1000, 0x1060) (by simp)
        rw [hs4m3 a ha_hps, hs3m2 a]
        exact hs2m a (fun r hr => by
          simp at hr; subst hr
          have hst := ha (sp.toNat - (64 * (h' + 1) + 144), sp.toNat) (by simp [htsRange]); omega)
      refine (SimRun.of_steps_val (merkleNodeOf (htNodeExtra layer h') raw, [], none) (hstEp.trans hret)).conseq
        (by dsimp only [htsEntPadEpSym.res]; omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · change s5.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
        exact congrArg (· &&& ~~~1#64) (by
          rw [SymState.toState_getReg]; dsimp only [htsEntPadEpSym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs4_2, hs4_ra])
      · rw [MachineState.getReg_setPC, hs5pr4 .x10 (by simp), h10]
      · rw [MachineState.getReg_setPC, hs5pr4 .x11 (by simp), h11]
      · rw [MachineState.getReg_setPC, hs5pr4 .x12 (by simp), h12]
      · intro r hr; rw [MachineState.getReg_setPC]
        by_cases hr2 : r = .x2
        · subst hr2; rw [SymState.toState_getReg]; dsimp only [htsEntPadEpSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs4_2, hsp16_back, hsp]
        · have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
          rw [hs5pr4 r (by simp [hne1, hr2]), hs4pr3 r hr]; dsimp only [s3]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm]
          have h2 : r ∉ [.x2, .x10, .x11, .x12, .x13] := fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl
            · exact hr2 rfl
            all_goals exact hr (by decide)
          rw [hs2pr1 r h2, hs1r]
      · intro a ha; rw [MachineState.getMem_setPC, hs5m4, hs4m_s a ha])
  have hpow2 : 2 ≤ 2 ^ (h' + 1) := by
    have : 1 ≤ 2 ^ h' := Nat.one_le_pow h' 2 (by decide)
    rw [Nat.pow_succ]; omega
  have hst_ge : 143 ≤ htsStepBound (htW layer - 1) (h' + 1) := by
    unfold htsStepBound htsLeafSteps
    have h1 : 2 * 309 ≤ 2 ^ (h' + 1) * (309 + 22 * (379 + 19 * (htW layer - 1)) + 136) :=
      Nat.mul_le_mul hpow2 (by omega)
    omega
  have hcyc_ge : 148 + (2 + htNodeExtra layer h') * ORACLE_QUERY_RISCV_CYCLES ≤
      htsCycBound (htW layer - 1) (h' + 1) := by
    unfold htsCycBound htsLeafCycles
    have hO := Nat.mul_le_mul_right ORACLE_QUERY_RISCV_CYCLES he_le
    have h1 : 2 * (308 + 9 * ORACLE_QUERY_RISCV_CYCLES + 136 + 3 * ORACLE_QUERY_RISCV_CYCLES) ≤
        2 ^ (h' + 1) * (308 + 22 * (379 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) +
          9 * ORACLE_QUERY_RISCV_CYCLES + 136 + 3 * ORACLE_QUERY_RISCV_CYCLES) :=
      Nat.mul_le_mul hpow2 (by omega)
    rw [Nat.add_mul 2]
    omega
  refine hbind.conseq (m₂ := htsStepBound (htW layer - 1) (h' + 1))
    (by dsimp only [htsEntChk0Sym.res, htsEntChkNSym.res, htsEntPadProSym.res]; omega) ?_
  rintro t res c ⟨_, raw, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hst1, hcyc1, _, _⟩, _, rfl⟩, _,
    ⟨rfl, htpc, h10, h11, h12, htpr, htm, hst2, hcyc2⟩, _, rfl⟩ _
  rw [hdecF]
  exact ⟨htpc, h10, h11, h12, fun h => absurd h hnotIn, fun _ => ⟨rfl, rfl⟩, htpr, htm,
    by dsimp only [ExecCost.add, htsEntChk0Sym.res, htsEntChkNSym.res, htsEntPadProSym.res] at *; omega,
    by dsimp only [ExecCost.add, htsEntChk0Sym.res, htsEntChkNSym.res, htsEntPadProSym.res] at *; omega⟩

/-! ### Helper 1: Recursive Entry & Prologue (`0`, `SG_PC_hts_entry[0,2,3]`, `28..38`) -/

theorem hts_rec_pro {image : Image} (hc : HtSubtreeCode image)
    (layer h' baseIdx : Nat) (sp : Word) (s : MachineState)
    (hly : layer < 3) (hreal : baseIdx < htN layer)
    (hh : h' < 9) (hpow_le : 2 ^ h' ≤ 512)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hpc : s.pc = SG_PC_ht_subtree)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (h' + 1))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 baseIdx)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (htN layer)) :
    let sp64 := sp + 0xffffffffffffffc0#64
    ∃ s2 : MachineState,
      Steps image s 15 15 s2 ∧
      s2.pc = SG_PC_ht_subtree + 0x9c#64 ∧
      s2.getReg .x2 = sp64 ∧
      s2.getReg .x8 = BitVec.ofNat 64 (h' + 1) ∧
      s2.getReg .x9 = BitVec.ofNat 64 baseIdx ∧
      s2.getReg .x10 = BitVec.ofNat 64 h' ∧
      s2.getReg .x11 = BitVec.ofNat 64 baseIdx ∧
      s2.getReg .x18 = BitVec.ofNat 64 (2 ^ h') ∧
      RegsPreserved [.x2, .x5, .x8, .x9, .x10, .x11, .x18] s s2 ∧
      MemEqOutside [(sp.toNat - 64, sp.toNat)] s s2 ∧
      s2.getMem sp64 = s.getReg .x1 ∧
      s2.getMem (sp64 + 8#64) = s.getReg .x8 ∧
      s2.getMem (sp64 + 16#64) = s.getReg .x9 ∧
      s2.getMem (sp64 + 24#64) = s.getReg .x18 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  set pcEnt := SG_PC_hts_entry
  set sp64 := sp + 0xffffffffffffffc0#64
  have hN_le : htN layer ≤ 992 := by
    unfold htN; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have hsp64_n : sp64.toNat = sp.toNat - 64 := hts_sp64_n sp (by omega) hspHi
  have hsp64_off : ∀ off : Nat, off ≤ 56 → (sp64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hts_sp_off sp 64 0xffffffffffffffc0#64 (by omega) hspHi (by decide) off (by omega)
  have hsp_m40 : sp + 0xffffffffffffffd8#64 = sp64 + 24#64 := by dsimp only [sp64]; rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have hsp_m48 : sp + 0xffffffffffffffd0#64 = sp64 + 16#64 := by dsimp only [sp64]; rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have hsp_m56 : sp + 0xffffffffffffffc8#64 = sp64 + 8#64  := by dsimp only [sp64]; rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have hsp_m64 : sp + 0xffffffffffffffc0#64 = sp64         := rfl
  have hne0 : BitVec.ofNat 64 (h' + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; omega
  -- Entry dispatch (`4` steps): `0x2a10 → 0x3c40 (bne taken) → 0x3c48 (bgeu not taken) → 0x3c4c → 0x2a80`
  have hj0 := hts_j hc.hts 0 0x1cc0106f#32 0x11cc#21 rfl rfl s (by rw [hpc]; decide)
  set s0a := s.setPC (s.pc + signExtend21 0x11cc#21)
  have hs0apc : s0a.pc = pcEnt := by dsimp only [s0a, MachineState.setPC]; rw [hpc]; decide
  have hsubE0 : CodeAt image pcEnt htsEntChk0 := by simpa [htsEntChk0] using CodeAt.sub hc.htsEnt 0 1 (by decide)
  have hstE0 := symRun_reloc htsEntChk0Sym htsIndepEntChk0 hsubE0 s0a hs0apc (by trivial)
  set s0b := htsEntChk0Sym.res.st.toState s0a (htsEntChk0Sym.res.pc.eval s0a + (pcEnt - 0x1000#64))
  have hs0bpc : s0b.pc = pcEnt + 8#64 := by
    rw [SymState.toState_pc]; dsimp only [htsEntChk0Sym.res]
    rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, s0a]; rw [MachineState.getReg_setPC, ha0]; simp [hne0])]
    dsimp only [E.eval]; exact bv_reloc_eq pcEnt 0x1008#64 8#64 (by decide)
  have hs0br : ∀ r, s0b.getReg r = s.getReg r := fun r => by
    rw [regsPreserved_of_sym htsPresEntChk0 s0a _ r (by simp)]; dsimp only [s0a]; rw [MachineState.getReg_setPC]
  have hs0bm : ∀ a, s0b.getMem a = s.getMem a := fun a => by
    rw [SymState.memEq_of_nil htsMemEntChk0 s0a _ a]; dsimp only [s0a]; rw [MachineState.getMem_setPC]
  have hstEN := symRun_reloc htsEntChkNSym htsIndepEntChkN (CodeAt.sub hc.htsEnt 2 1 (by decide)) s0b hs0bpc (by trivial)
  set s0c := htsEntChkNSym.res.st.toState s0b (htsEntChkNSym.res.pc.eval s0b + ((pcEnt + 8#64) - 0x1000#64))
  have hs0cpc : s0c.pc = pcEnt + 0xc#64 := by
    rw [SymState.toState_pc]; dsimp only [htsEntChkNSym.res]
    rw [sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval]; rw [hs0br, hs0br, ha1, h24]
      simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : htN layer < 2 ^ 64)]; omega)]
    dsimp only [E.eval]; exact bv_reloc_off pcEnt 8#64 0x1004#64 0xc#64 (by decide)
  have hj1 := hts_j hc.htsEnt 3 0xe99fe06f#32 0x1fee98#21 rfl rfl s0c hs0cpc
  set s1 := s0c.setPC (s0c.pc + signExtend21 0x1fee98#21)
  have hs1pc : s1.pc = pcBase + 0x70#64 := by dsimp only [s1, MachineState.setPC]; rw [hs0cpc]; decide
  have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, regsPreserved_of_sym htsPresEntChkN s0b _ r (by simp), hs0br]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, SymState.memEq_of_nil htsMemEntChkN s0b _ a, hs0bm]
  have hstE : Steps image s 4 4 s1 := Steps.of_eq (((hj0.trans hstE0).trans hstEN).trans hj1)
    (by dsimp only [htsEntChk0Sym.res, htsEntChkNSym.res]) (by dsimp only [htsEntChk0Sym.res, htsEntChkNSym.res])
  have hstRP := symRun_reloc htsRProSym htsIndepRPro (CodeAt.sub hc.hts 28 11 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, htsRProSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hs1r, hsp, hsp_m40, hsp_m48, hsp_m56, hsp_m64]
        refine ⟨bgsAccessValid8 (by rw [hsp64_off 24 (by omega)]; omega) (by rw [hsp64_off 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 16 (by omega)]; omega) (by rw [hsp64_off 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 8 (by omega)]; omega) (by rw [hsp64_off 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_n]; omega) (by rw [hsp64_n]; omega)⟩)
  set s2 := htsRProSym.res.st.toState s1 (htsRProSym.res.pc.eval s1 + ((pcBase + 0x70#64) - 0x1000#64))
  have hs2pc : s2.pc = pcBase + 0x9c#64 := by
    rw [SymState.toState_pc]; dsimp only [htsRProSym.res, E.eval]
    exact bv_reloc_off pcBase 0x70#64 0x102c#64 0x9c#64 (by decide)
  have hs2pr1 : RegsPreserved [.x2, .x5, .x8, .x9, .x10, .x11, .x18] s1 s2 := regsPreserved_of_sym htsPresRPro s1 _
  have hs2m1 : MemEqOutside [(sp.toNat - 64, sp.toNat)] s1 s2 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [htsRProSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp]
      (first | rw [hsp_m40] | rw [hsp_m48] | rw [hsp_m56] | rw [hsp_m64]); intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hsp64_off 24 (by omega)] at h | rw [hsp64_off 16 (by omega)] at h
               | rw [hsp64_off 8 (by omega)] at h | rw [hsp64_n] at h)
        omega))
  have hdec_h := hts_dec_h h' hh
  have hhalf_bv : (1#64 : Word) <<< ((BitVec.ofNat 64 h').toNat % 64) = BitVec.ofNat 64 (2 ^ h') := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (1#64 : Word).toNat = 1 from rfl,
      bv_ofNat_toNat_of_lt (by omega : h' < 2 ^ 64), Nat.mod_eq_of_lt (by omega : h' < 64),
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega : 2 ^ h' < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : 2 ^ h' < 2 ^ 64)]
  have hne64 := sg_bv_add_ne sp64
  refine ⟨s2, Steps.of_eq (hstE.trans hstRP) (by dsimp only [htsRProSym.res]) (by dsimp only [htsRProSym.res]), hs2pc,
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs1r, hsp],
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval]; rw [hs1r, ha0],
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval]; rw [hs1r, ha1],
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs1r, ha0, hdec_h],
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval]; rw [hs1r, ha1],
    by rw [SymState.toState_getReg]; dsimp only [htsRProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs1r, ha0, hdec_h, hhalf_bv],
    fun r hr => (hs2pr1 r hr).trans (hs1r r), fun a ha => (hs2m1 a ha).trans (hs1m a), ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_getMem]; dsimp only [htsRProSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m40]; have h := hne64 0#64 24#64 (by decide); rw [BitVec.add_zero] at h; exact h),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m48]; have h := hne64 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m56]; have h := hne64 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m64])]; exact hs1r .x1
  · rw [SymState.toState_getMem]; dsimp only [htsRProSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m40]; exact hne64 8#64 24#64 (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m48]; exact hne64 8#64 16#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m56])]; exact hs1r .x8
  · rw [SymState.toState_getMem]; dsimp only [htsRProSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m40]; exact hne64 16#64 24#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m48])]; exact hs1r .x9
  · rw [SymState.toState_getMem]; dsimp only [htsRProSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs1r, hsp, hsp_m40])]; exact hs1r .x18

/-! ### Helper 2: Save Left Node & Setup Right Call (`40..44`) -/

theorem hts_rec_mid {image : Image} (hc : HtSubtreeCode image)
    (h' baseIdx : Nat) (lNd : Node) (sp : Word) (s4 : MachineState)
    (hh : h' < 9) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hpc : s4.pc = SG_PC_ht_subtree + 0xa0#64)
    (h2 : s4.getReg .x2 = sp + 0xffffffffffffffc0#64)
    (h8 : s4.getReg .x8 = BitVec.ofNat 64 (h' + 1))
    (h9 : s4.getReg .x9 = BitVec.ofNat 64 baseIdx)
    (h18 : s4.getReg .x18 = BitVec.ofNat 64 (2 ^ h'))
    (hl0 : s4.getReg .x10 = nodeLo0 lNd) (hl1 : s4.getReg .x11 = nodeLo1 lNd)
    (hl2 : s4.getReg .x12 = BitVec.ofNat 64 (nodeHiBit lNd)) :
    let sp64 := sp + 0xffffffffffffffc0#64
    ∃ s5 : MachineState,
      Steps image s4 5 5 s5 ∧
      s5.pc = SG_PC_ht_subtree + 0xb4#64 ∧
      s5.getReg .x10 = BitVec.ofNat 64 h' ∧
      s5.getReg .x11 = BitVec.ofNat 64 (baseIdx + 2 ^ h') ∧
      RegsPreserved [.x10, .x11] s4 s5 ∧
      MemEqOutside [(sp.toNat - 32, sp.toNat)] s4 s5 ∧
      s5.getMem (sp64 + 32#64) = nodeLo0 lNd ∧
      s5.getMem (sp64 + 40#64) = nodeLo1 lNd ∧
      s5.getMem (sp64 + 48#64) = BitVec.ofNat 64 (nodeHiBit lNd) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  set sp64 := sp + 0xffffffffffffffc0#64
  have hsp64_off : ∀ off : Nat, off ≤ 56 → (sp64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hts_sp_off sp 64 0xffffffffffffffc0#64 (by omega) hspHi (by decide) off (by omega)
  have hstMid := symRun_reloc htsRMidSym htsIndepRMid (CodeAt.sub hc.hts 40 5 (by decide)) s4 hpc
    (by dsimp only [Result.obligs, Oblig.all, htsRMidSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h2]
        refine ⟨bgsAccessValid8 (by rw [hsp64_off 48 (by omega)]; omega) (by rw [hsp64_off 48 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 40 (by omega)]; omega) (by rw [hsp64_off 40 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 32 (by omega)]; omega) (by rw [hsp64_off 32 (by omega)]; omega)⟩)
  set s5 := htsRMidSym.res.st.toState s4 (htsRMidSym.res.pc.eval s4 + ((pcBase + 0xa0#64) - 0x1000#64))
  have hs5pc : s5.pc = pcBase + 0xb4#64 := by
    rw [SymState.toState_pc]; dsimp only [htsRMidSym.res, E.eval]
    exact bv_reloc_off pcBase 0xa0#64 0x1014#64 0xb4#64 (by decide)
  have hs5pr4 : RegsPreserved [.x10, .x11] s4 s5 := regsPreserved_of_sym htsPresRMid s4 _
  have hs5m4 : MemEqOutside [(sp.toNat - 32, sp.toNat)] s4 s5 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [htsRMidSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [h2]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        dsimp only at h
        (first | rw [hsp64_off 48 (by omega)] at h | rw [hsp64_off 40 (by omega)] at h
               | rw [hsp64_off 32 (by omega)] at h)
        omega))
  have hne64 := sg_bv_add_ne sp64
  refine ⟨s5, Steps.of_eq hstMid (by dsimp only [htsRMidSym.res]) (by dsimp only [htsRMidSym.res]), hs5pc,
    by rw [SymState.toState_getReg]; dsimp only [htsRMidSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h8, hts_dec_h h' hh],
    by rw [SymState.toState_getReg]; dsimp only [htsRMidSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h9, h18, bv_ofNat_add],
    hs5pr4, hs5m4, ?_, ?_, ?_⟩
  · rw [SymState.toState_getMem]; dsimp only [htsRMidSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h2]; exact hne64 32#64 48#64 (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h2]; exact hne64 32#64 40#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h2])]; exact hl0
  · rw [SymState.toState_getMem]; dsimp only [htsRMidSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h2]; exact hne64 40#64 48#64 (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h2])]; exact hl1
  · rw [SymState.toState_getMem]; dsimp only [htsRMidSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h2])]; exact hl2

/-! ### Helper 3: Post-Recursion Load & Auth-Path Capture (`46..69`) -/

theorem hts_rec_auth {image : Image} (hc : HtSubtreeCode image)
    (layer h' baseIdx targetLf : Nat) (lNd rNd : Node)
    (lAuth rAuth : List Node) (lCh rCh : Option (List Node))
    (sp : Word) (s7 : MachineState)
    (hly : layer < 3) (hh : h' < 9) (hbase : baseIdx + 2 ^ (h' + 1) ≤ 1024) (htgt : targetLf < 1024)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 + 64 * (h' + 1) + 16 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hpc : s7.pc = SG_PC_ht_subtree + 0xb8#64)
    (h2 : s7.getReg .x2 = sp + 0xffffffffffffffc0#64)
    (h8 : s7.getReg .x8 = BitVec.ofNat 64 (h' + 1))
    (h9 : s7.getReg .x9 = BitVec.ofNat 64 baseIdx)
    (h18 : s7.getReg .x18 = BitVec.ofNat 64 (2 ^ h'))
    (h22 : s7.getReg .x22 = BitVec.ofNat 64 targetLf)
    (hr0 : s7.getReg .x10 = nodeLo0 rNd) (hr1 : s7.getReg .x11 = nodeLo1 rNd)
    (hr2 : s7.getReg .x12 = BitVec.ofNat 64 (nodeHiBit rNd))
    (hlNd : s7.getMem (sp + 0xffffffffffffffc0#64 + 32#64) = nodeLo0 lNd ∧
            s7.getMem (sp + 0xffffffffffffffc0#64 + 40#64) = nodeLo1 lNd ∧
            s7.getMem (sp + 0xffffffffffffffc0#64 + 48#64) = BitVec.ofNat 64 (nodeHiBit lNd))
    (hL7 : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' →
            NodeArrayAt s7 ADDR_SG_AUTH h' lAuth ∧ HasHtsChains s7 layer lCh)
    (hR7 : baseIdx + 2 ^ h' ≤ targetLf ∧ targetLf < baseIdx + 2 ^ h' + 2 ^ h' →
            NodeArrayAt s7 ADDR_SG_AUTH h' rAuth ∧ HasHtsChains s7 layer rCh) :
    ∃ s9 : MachineState, ∃ k9 : Nat, k9 ≤ 21 ∧
      Steps image s7 k9 k9 s9 ∧
      s9.pc = SG_PC_ht_subtree + 0x118#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17] s7 s9 ∧
      s9.getReg .x12 = nodeLo0 lNd ∧ s9.getReg .x13 = nodeLo1 lNd ∧
      s9.getReg .x14 = BitVec.ofNat 64 (nodeHiBit lNd) ∧
      s9.getReg .x15 = nodeLo0 rNd ∧ s9.getReg .x16 = nodeLo1 rNd ∧
      s9.getReg .x17 = BitVec.ofNat 64 (nodeHiBit rNd) ∧
      (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) →
        MemEqOutside [(0x5c600 + 32 * h', 0x5c600 + 32 * h' + 24)] s7 s9 ∧
        NodeArrayAt s9 ADDR_SG_AUTH (h' + 1)
          (if targetLf < baseIdx + 2 ^ h' then lAuth ++ [rNd] else rAuth ++ [lNd]) ∧
        HasHtsChains s9 layer (if targetLf < baseIdx + 2 ^ h' then lCh else rCh)) ∧
      (¬ (baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1)) →
        ∀ a, s9.getMem a = s7.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  set sp64 := sp + 0xffffffffffffffc0#64
  have hpow_pos : 1 ≤ 2 ^ h' := Nat.one_le_pow h' 2 (by decide)
  have hL_le : htL layer ≤ 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have hpow_le : 2 ^ h' ≤ 512 := by have : 2 ^ h' * 2 ≤ 1024 := (by rw [← Nat.pow_succ]; omega); omega
  have hbase_lt : baseIdx < 1024 := by rw [Nat.pow_succ] at hbase; omega
  have hsp64_off : ∀ off : Nat, off ≤ 56 → (sp64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hts_sp_off sp 64 0xffffffffffffffc0#64 (by omega) hspHi (by decide) off (by omega)
  have hstPost := symRun_reloc htsRPostSym htsIndepRPost (CodeAt.sub hc.hts 46 7 (by decide)) s7 hpc
    (by dsimp only [Result.obligs, Oblig.all, htsRPostSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h2]
        refine ⟨bgsAccessValid8 (by rw [hsp64_off 48 (by omega)]; omega) (by rw [hsp64_off 48 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 40 (by omega)]; omega) (by rw [hsp64_off 40 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 32 (by omega)]; omega) (by rw [hsp64_off 32 (by omega)]; omega)⟩)
  set s8 := htsRPostSym.res.st.toState s7 (htsRPostSym.res.pc.eval s7 + ((pcBase + 0xb8#64) - 0x1000#64))
  have hs8pr7 : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] s7 s8 := regsPreserved_of_sym htsPresRPost s7 _
  have hs8m7 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil htsMemRPost s7 _
  have hs8_nodes : s8.getReg .x12 = nodeLo0 lNd ∧ s8.getReg .x13 = nodeLo1 lNd ∧
      s8.getReg .x14 = BitVec.ofNat 64 (nodeHiBit lNd) ∧
      s8.getReg .x15 = nodeLo0 rNd ∧ s8.getReg .x16 = nodeLo1 rNd ∧
      s8.getReg .x17 = BitVec.ofNat 64 (nodeHiBit rNd) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h2, hlNd.1]
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h2, hlNd.2.1]
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [h2, hlNd.2.2]
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval]; exact hr0
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval]; exact hr1
    · rw [SymState.toState_getReg]; dsimp only [htsRPostSym.res, RegFile.get, E.eval]; exact hr2
  by_cases hltLo : targetLf < baseIdx
  · have hs8pc : s8.pc = pcBase + 0x118#64 := by
      rw [SymState.toState_pc]; dsimp only [htsRPostSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval]; rw [h22, h9]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off pcBase 0xb8#64 0x1060#64 0x118#64 (by decide)
    exact ⟨s8, 7, by omega, Steps.of_eq hstPost (by dsimp only [htsRPostSym.res]) (by dsimp only [htsRPostSym.res]),
      hs8pc, hs8pr7.sgWeaken (by decide), hs8_nodes.1, hs8_nodes.2.1, hs8_nodes.2.2.1,
      hs8_nodes.2.2.2.1, hs8_nodes.2.2.2.2.1, hs8_nodes.2.2.2.2.2,
      fun h => absurd h (by omega), fun _ => hs8m7⟩
  · have hs8pc : s8.pc = pcBase + 0xd4#64 := by
      rw [SymState.toState_pc]; dsimp only [htsRPostSym.res]
      rw [sgEval_ite_false (by
        dsimp only [CmpOp.eval, E.eval]; rw [h22, h9]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64)]; omega)]
      dsimp only [E.eval]; exact bv_reloc_off pcBase 0xb8#64 0x101c#64 0xd4#64 (by decide)
    have hstHi := symRun_reloc htsRHiChkSym htsIndepRHiChk (CodeAt.sub hc.hts 53 3 (by decide)) s8 hs8pc (by trivial)
    set s8a := htsRHiChkSym.res.st.toState s8 (htsRHiChkSym.res.pc.eval s8 + ((pcBase + 0xd4#64) - 0x1000#64))
    have hs8apr : RegsPreserved [.x5] s8 s8a := regsPreserved_of_sym htsPresRHiChk s8 _
    have hs8am : ∀ a, s8a.getMem a = s7.getMem a := fun a => (SymState.memEq_of_nil htsMemRHiChk s8 _ a).trans (hs8m7 a)
    have h2half_bv : BitVec.ofNat 64 baseIdx + (BitVec.ofNat 64 (2 ^ h') <<< 1) =
        BitVec.ofNat 64 (baseIdx + 2 ^ (h' + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : baseIdx < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 2 ^ h' < 2 ^ 64), Nat.shiftLeft_eq, Nat.pow_succ 2 h',
        Nat.mod_eq_of_lt (by omega : 2 ^ h' * 2 ^ 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : baseIdx + 2 ^ h' * 2 ^ 1 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : baseIdx + 2 ^ h' * 2 < 2 ^ 64)]; ring
    by_cases hgeHi : baseIdx + 2 ^ (h' + 1) ≤ targetLf
    · have hs8apc : s8a.pc = pcBase + 0x118#64 := by
        rw [SymState.toState_pc]; dsimp only [htsRHiChkSym.res]
        rw [sgEval_ite_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [sg_sh_1, hs8pr7 .x22 (by simp), h22, hs8pr7 .x9 (by simp), h9,
            hs8pr7 .x18 (by simp), h18, h2half_bv]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : baseIdx + 2 ^ (h' + 1) < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off pcBase 0xd4#64 0x1044#64 0x118#64 (by decide)
      exact ⟨s8a, 10, by omega, Steps.of_eq (hstPost.trans hstHi)
          (by dsimp only [htsRPostSym.res, htsRHiChkSym.res]) (by dsimp only [htsRPostSym.res, htsRHiChkSym.res]),
        hs8apc, (hs8pr7.sgWeaken (by decide)).sgComp (hs8apr.sgWeaken (by decide)),
        (hs8apr .x12 (by simp)).trans hs8_nodes.1, (hs8apr .x13 (by simp)).trans hs8_nodes.2.1,
        (hs8apr .x14 (by simp)).trans hs8_nodes.2.2.1, (hs8apr .x15 (by simp)).trans hs8_nodes.2.2.2.1,
        (hs8apr .x16 (by simp)).trans hs8_nodes.2.2.2.2.1, (hs8apr .x17 (by simp)).trans hs8_nodes.2.2.2.2.2,
        fun h => absurd h (by omega), fun _ => hs8am⟩
    · have hIn : baseIdx ≤ targetLf ∧ targetLf < baseIdx + 2 ^ (h' + 1) := by omega
      have hs8apc : s8a.pc = pcBase + 0xe0#64 := by
        rw [SymState.toState_pc]; dsimp only [htsRHiChkSym.res]
        rw [sgEval_ite_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]
          rw [sg_sh_1, hs8pr7 .x22 (by simp), h22, hs8pr7 .x9 (by simp), h9,
            hs8pr7 .x18 (by simp), h18, h2half_bv]
          simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : baseIdx + 2 ^ (h' + 1) < 2 ^ 64)]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off pcBase 0xd4#64 0x100c#64 0xe0#64 (by decide)
      have hstAC := symRun_reloc htsRAuthCSym htsIndepRAuthC (CodeAt.sub hc.hts 56 7 (by decide)) s8a hs8apc (by trivial)
      set s8b := htsRAuthCSym.res.st.toState s8a (htsRAuthCSym.res.pc.eval s8a + ((pcBase + 0xe0#64) - 0x1000#64))
      have hs8bpr : RegsPreserved [.x5, .x6, .x7] s8a s8b := regsPreserved_of_sym htsPresRAuthC s8a _
      have hs8bm : ∀ a, s8b.getMem a = s7.getMem a := fun a => (SymState.memEq_of_nil htsMemRAuthC s8a _ a).trans (hs8am a)
      have hs8b_6 : s8b.getReg .x6 = ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h') := by
        rw [SymState.toState_getReg]; dsimp only [htsRAuthCSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [sg_sh_5, hs8apr .x8 (by simp), hs8pr7 .x8 (by simp), h8, hts_dec_h h' hh, BitVec.add_comm]
        exact hts_auth_addr h' (by omega)
      have hneAuth := sg_bv_add_ne (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h'))
      have hbaseHalf : BitVec.ofNat 64 baseIdx + BitVec.ofNat 64 (2 ^ h') =
          BitVec.ofNat 64 (baseIdx + 2 ^ h') := bv_ofNat_add _ _
      by_cases hLeft : targetLf < baseIdx + 2 ^ h'
      · have hs8bpc : s8b.pc = pcBase + 0xfc#64 := by
          rw [SymState.toState_pc]; dsimp only [htsRAuthCSym.res]
          rw [sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]
            rw [hs8apr .x22 (by simp), hs8pr7 .x22 (by simp), h22,
              hs8apr .x9 (by simp), hs8pr7 .x9 (by simp), h9,
              hs8apr .x18 (by simp), hs8pr7 .x18 (by simp), h18, hbaseHalf]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
              bv_ofNat_toNat_of_lt (by omega : baseIdx + 2 ^ h' < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off pcBase 0xe0#64 0x101c#64 0xfc#64 (by decide)
        have hstSt := symRun_reloc htsRStRSym htsIndepRStR (CodeAt.sub hc.hts 63 3 (by decide)) s8b hs8bpc
          (by dsimp only [Result.obligs, Oblig.all, htsRStRSym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs8b_6]
              refine ⟨bgsAccessValid8 (by rw [hts_auth_toNat h' 16 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 16 (by omega) (by omega)]; omega),
                      bgsAccessValid8 (by rw [hts_auth_toNat h' 8 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 8 (by omega) (by omega)]; omega),
                      bgsAccessValid8 (by rw [hts_auth_toNat h' 0 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 0 (by omega) (by omega)]; omega)⟩)
        set s8c := htsRStRSym.res.st.toState s8b (htsRStRSym.res.pc.eval s8b + ((pcBase + 0xfc#64) - 0x1000#64))
        have hs8cpc : s8c.pc = pcBase + 0x108#64 := by
          rw [SymState.toState_pc]; dsimp only [htsRStRSym.res, E.eval]
          exact bv_reloc_off pcBase 0xfc#64 0x100c#64 0x108#64 (by decide)
        have hj := hts_j hc.hts 66 0x0100006f#32 0x10#21 rfl rfl s8c hs8cpc
        set s9 := s8c.setPC (s8c.pc + signExtend21 0x10#21)
        have hs9pc : s9.pc = pcBase + 0x118#64 := by dsimp only [s9, MachineState.setPC]; rw [hs8cpc]; decide
        have hs9m7 : MemEqOutside [(0x5c600 + 32 * h', 0x5c600 + 32 * h' + 24)] s7 s9 := by
          have hm : MemEqOutside [(0x5c600 + 32 * h', 0x5c600 + 32 * h' + 24)] s8b s8c := by
            apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [htsRStRSym.res] at hkv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;> (
              dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; intro heq; subst heq
              rcases ha _ (List.mem_cons_self ..) with h | h <;> (
                dsimp only at h
                (first | rw [hts_auth_toNat h' 16 (by omega) (by omega)] at h
                       | rw [hts_auth_toNat h' 8 (by omega) (by omega)] at h
                       | rw [hts_auth_toNat h' 0 (by omega) (by omega)] at h)
                omega))
          intro a ha; dsimp only [s9]; rw [MachineState.getMem_setPC, hm a ha, hs8bm a]
        have hs9_nd : NodeAt s9 (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h')) rNd := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [s9]; rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [htsRStRSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; have h := hneAuth 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
                sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; have h := hneAuth 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6, BitVec.add_zero])]
            exact (hs8bpr .x15 (by simp)).trans ((hs8apr .x15 (by simp)).trans hs8_nodes.2.2.2.1)
          · dsimp only [s9]; rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [htsRStRSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; exact hneAuth 8#64 16#64 (by decide)),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6])]
            exact (hs8bpr .x16 (by simp)).trans ((hs8apr .x16 (by simp)).trans hs8_nodes.2.2.2.2.1)
          · dsimp only [s9]; rw [MachineState.getMem_setPC, SymState.toState_getMem]; dsimp only [htsRStRSym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6])]
            exact (hs8bpr .x17 (by simp)).trans ((hs8apr .x17 (by simp)).trans hs8_nodes.2.2.2.2.2)
        have hs9pr8 : RegsPreserved [.x5, .x6, .x7] s8 s9 := fun r hr => by
          dsimp only [s9]; rw [MachineState.getReg_setPC]
          exact (regsPreserved_of_sym htsPresRStR s8b _ r (by simp)).trans
            ((hs8bpr r hr).trans (hs8apr r (by revert hr; cases r <;> decide)))
        obtain ⟨hlAuth, chs, hlChEq, hchsLen, hlChMem⟩ := hL7 ⟨by omega, hLeft⟩
        have hauth9 : NodeArrayAt s9 ADDR_SG_AUTH (h' + 1) (lAuth ++ [rNd]) :=
          nodeArrayAt_append
            (hlAuth.of_memEqOutside hs9m7 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
              simp at hr; subst hr; right; simp [ADDR_SG_AUTH]))
            (nodeArrayAt_singleton (by simpa using hs9_nd))
        have hch9 : SgChainsInMem s9 chs := fun j hj => (hlChMem j hj).of_memEqOutside hs9m7
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
        exact ⟨s9, 21, le_rfl, Steps.of_eq ((((hstPost.trans hstHi).trans hstAC).trans hstSt).trans hj)
            (by dsimp only [htsRPostSym.res, htsRHiChkSym.res, htsRAuthCSym.res, htsRStRSym.res])
            (by dsimp only [htsRPostSym.res, htsRHiChkSym.res, htsRAuthCSym.res, htsRStRSym.res]),
          hs9pc, (hs8pr7.sgWeaken (by decide)).sgComp (hs9pr8.sgWeaken (by decide)),
          (hs9pr8 .x12 (by simp)).trans hs8_nodes.1, (hs9pr8 .x13 (by simp)).trans hs8_nodes.2.1,
          (hs9pr8 .x14 (by simp)).trans hs8_nodes.2.2.1, (hs9pr8 .x15 (by simp)).trans hs8_nodes.2.2.2.1,
          (hs9pr8 .x16 (by simp)).trans hs8_nodes.2.2.2.2.1, (hs9pr8 .x17 (by simp)).trans hs8_nodes.2.2.2.2.2,
          fun _ => ⟨hs9m7, by rw [if_pos hLeft]; exact hauth9, ⟨chs, by rw [if_pos hLeft]; exact hlChEq, hchsLen, hch9⟩⟩,
          fun h => absurd hIn h⟩
      · have hs8bpc : s8b.pc = pcBase + 0x10c#64 := by
          rw [SymState.toState_pc]; dsimp only [htsRAuthCSym.res]
          rw [sgEval_ite_true (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]
            rw [hs8apr .x22 (by simp), hs8pr7 .x22 (by simp), h22,
              hs8apr .x9 (by simp), hs8pr7 .x9 (by simp), h9,
              hs8apr .x18 (by simp), hs8pr7 .x18 (by simp), h18, hbaseHalf]
            simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : targetLf < 2 ^ 64),
              bv_ofNat_toNat_of_lt (by omega : baseIdx + 2 ^ h' < 2 ^ 64)]; omega)]
          dsimp only [E.eval]; exact bv_reloc_off pcBase 0xe0#64 0x102c#64 0x10c#64 (by decide)
        have hstSt := symRun_reloc htsRStLSym htsIndepRStL (CodeAt.sub hc.hts 67 3 (by decide)) s8b hs8bpc
          (by dsimp only [Result.obligs, Oblig.all, htsRStLSym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs8b_6]
              refine ⟨bgsAccessValid8 (by rw [hts_auth_toNat h' 16 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 16 (by omega) (by omega)]; omega),
                      bgsAccessValid8 (by rw [hts_auth_toNat h' 8 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 8 (by omega) (by omega)]; omega),
                      bgsAccessValid8 (by rw [hts_auth_toNat h' 0 (by omega) (by omega)]; omega)
                                      (by rw [hts_auth_toNat h' 0 (by omega) (by omega)]; omega)⟩)
        set s9 := htsRStLSym.res.st.toState s8b (htsRStLSym.res.pc.eval s8b + ((pcBase + 0x10c#64) - 0x1000#64))
        have hs9pc : s9.pc = pcBase + 0x118#64 := by
          rw [SymState.toState_pc]; dsimp only [htsRStLSym.res, E.eval]
          exact bv_reloc_off pcBase 0x10c#64 0x100c#64 0x118#64 (by decide)
        have hs9m7 : MemEqOutside [(0x5c600 + 32 * h', 0x5c600 + 32 * h' + 24)] s7 s9 := by
          have hm : MemEqOutside [(0x5c600 + 32 * h', 0x5c600 + 32 * h' + 24)] s8b s9 := by
            apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [htsRStLSym.res] at hkv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl | rfl <;> (
              dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; intro heq; subst heq
              rcases ha _ (List.mem_cons_self ..) with h | h <;> (
                dsimp only at h
                (first | rw [hts_auth_toNat h' 16 (by omega) (by omega)] at h
                       | rw [hts_auth_toNat h' 8 (by omega) (by omega)] at h
                       | rw [hts_auth_toNat h' 0 (by omega) (by omega)] at h)
                omega))
          intro a ha; rw [hm a ha, hs8bm a]
        have hs9_nd : NodeAt s9 (ADDR_SG_AUTH + BitVec.ofNat 64 (32 * h')) lNd := by
          refine ⟨?_, ?_, ?_⟩
          · rw [SymState.toState_getMem]; dsimp only [htsRStLSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; have h := hneAuth 0#64 16#64 (by decide); rw [BitVec.add_zero] at h; exact h),
                sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; have h := hneAuth 0#64 8#64 (by decide); rw [BitVec.add_zero] at h; exact h),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6, BitVec.add_zero])]
            exact (hs8bpr .x12 (by simp)).trans ((hs8apr .x12 (by simp)).trans hs8_nodes.1)
          · rw [SymState.toState_getMem]; dsimp only [htsRStLSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6]; exact hneAuth 8#64 16#64 (by decide)),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6])]
            exact (hs8bpr .x13 (by simp)).trans ((hs8apr .x13 (by simp)).trans hs8_nodes.2.1)
          · rw [SymState.toState_getMem]; dsimp only [htsRStLSym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs8b_6])]
            exact (hs8bpr .x14 (by simp)).trans ((hs8apr .x14 (by simp)).trans hs8_nodes.2.2.1)
        have hs9pr8 : RegsPreserved [.x5, .x6, .x7] s8 s9 := fun r hr =>
          (regsPreserved_of_sym htsPresRStL s8b _ r (by simp)).trans
            ((hs8bpr r hr).trans (hs8apr r (by revert hr; cases r <;> decide)))
        obtain ⟨hrAuth, chs, hrChEq, hchsLen, hrChMem⟩ := hR7 ⟨by omega, by rw [Nat.pow_succ] at hIn; omega⟩
        have hauth9 : NodeArrayAt s9 ADDR_SG_AUTH (h' + 1) (rAuth ++ [lNd]) :=
          nodeArrayAt_append
            (hrAuth.of_memEqOutside hs9m7 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
              simp at hr; subst hr; right; simp [ADDR_SG_AUTH]))
            (nodeArrayAt_singleton (by simpa using hs9_nd))
        have hch9 : SgChainsInMem s9 chs := fun j hj => (hrChMem j hj).of_memEqOutside hs9m7
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          (fun r hr => by simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
        exact ⟨s9, 20, by omega, Steps.of_eq (((hstPost.trans hstHi).trans hstAC).trans hstSt)
            (by dsimp only [htsRPostSym.res, htsRHiChkSym.res, htsRAuthCSym.res, htsRStLSym.res])
            (by dsimp only [htsRPostSym.res, htsRHiChkSym.res, htsRAuthCSym.res, htsRStLSym.res]),
          hs9pc, (hs8pr7.sgWeaken (by decide)).sgComp (hs9pr8.sgWeaken (by decide)),
          (hs9pr8 .x12 (by simp)).trans hs8_nodes.1, (hs9pr8 .x13 (by simp)).trans hs8_nodes.2.1,
          (hs9pr8 .x14 (by simp)).trans hs8_nodes.2.2.1, (hs9pr8 .x15 (by simp)).trans hs8_nodes.2.2.2.1,
          (hs9pr8 .x16 (by simp)).trans hs8_nodes.2.2.2.2.1, (hs9pr8 .x17 (by simp)).trans hs8_nodes.2.2.2.2.2,
          fun _ => ⟨hs9m7, by rw [if_neg hLeft]; exact hauth9, ⟨chs, by rw [if_neg hLeft]; exact hrChEq, hchsLen, hch9⟩⟩,
          fun h => absurd hIn h⟩

/-! ### Helper 4: Header Packing (`70..79`), Merge + `CODE_sg_rep_sel_hts` (`80..81`), & Epilogue (`82..87`) -/

theorem hts_rec_hdr {image : Image} (hc : HtSubtreeCode image)
    (layer tree h' baseIdx : Nat) (s9 : MachineState)
    (hly : layer < 3) (hh : h' < 9) (hbase : baseIdx < 1024)
    (hpc : s9.pc = SG_PC_ht_subtree + 0x118#64)
    (h8 : s9.getReg .x8 = BitVec.ofNat 64 (h' + 1))
    (h9 : s9.getReg .x9 = BitVec.ofNat 64 baseIdx)
    (h20 : s9.getReg .x20 = BitVec.ofNat 64 layer)
    (h21 : s9.getReg .x21 = BitVec.ofNat 64 tree) :
    ∃ s10 : MachineState,
      Steps image s9 10 10 s10 ∧
      s10.pc = SG_PC_ht_subtree + 0x140#64 ∧
      s10.getReg .x10 = packHdr0 0 KIND_H_HT layer (baseIdx / 2 ^ (h' + 1)) h' 0 0 ∧
      s10.getReg .x11 = BitVec.ofNat 64 tree ∧
      RegsPreserved [.x5, .x10, .x11] s9 s10 ∧
      (∀ a, s10.getMem a = s9.getMem a) := by
  set pcBase := SG_PC_ht_subtree
  have hstHdr := symRun_reloc htsRHdrSym htsIndepRHdr (CodeAt.sub hc.hts 70 10 (by decide)) s9 hpc (by trivial)
  set s10 := htsRHdrSym.res.st.toState s9 (htsRHdrSym.res.pc.eval s9 + ((pcBase + 0x118#64) - 0x1000#64))
  have hs10pc : s10.pc = pcBase + 0x140#64 := by
    rw [SymState.toState_pc]; dsimp only [htsRHdrSym.res, E.eval]
    exact bv_reloc_off pcBase 0x118#64 0x1028#64 0x140#64 (by decide)
  have hidx_lt : baseIdx / 2 ^ (h' + 1) < 1024 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hbase
  refine ⟨s10, Steps.of_eq hstHdr (by dsimp only [htsRHdrSym.res]) (by dsimp only [htsRHdrSym.res]), hs10pc, ?_, ?_,
    regsPreserved_of_sym htsPresRHdr s9 _, SymState.memEq_of_nil htsMemRHdr s9 _⟩
  · rw [SymState.toState_getReg]; dsimp only [htsRHdrSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sg_sh_12, sg_sh_16, sg_sh_28, h20, h9, h8, hts_srl_pow baseIdx h' hbase hh, hts_dec_h h' hh]
    exact hts_packHdr0_hHt layer (baseIdx / 2 ^ (h' + 1)) h' hly hidx_lt (by omega)
  · rw [SymState.toState_getReg]; dsimp only [htsRHdrSym.res, RegFile.get, E.eval]; exact h21

private theorem hts_and1_add5 (layer : Nat) (hly : layer < 3) :
    (BitVec.ofNat 64 layer &&& 1#64) + 5#64 = BitVec.ofNat 64 (5 + layer % 2) := by
  rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide

/-- Merge (`[80] jal hash_merge_m`) + dynamic `e ∈ {1, 2}` repeat dispatch (`[81] jal SG_PC_rep_sel_hts`). -/
theorem hts_rec_merge_rep {image : Image} (hc : HtSubtreeCode image)
    (layer tree h' idx : Nat) (lNd rNd : Node) (s10 : MachineState)
    (hly : layer < 3) (hh : h' < htHeight layer - 1)
    (hpc : s10.pc = SG_PC_ht_subtree + 0x140#64)
    (h8 : s10.getReg .x8 = BitVec.ofNat 64 (h' + 1))
    (h20 : s10.getReg .x20 = BitVec.ofNat 64 layer)
    (h10 : s10.getReg .x10 = packHdr0 0 KIND_H_HT layer idx h' 0 0)
    (h11 : s10.getReg .x11 = BitVec.ofNat 64 tree)
    (h12 : s10.getReg .x12 = nodeLo0 lNd)
    (h13 : s10.getReg .x13 = nodeLo1 lNd)
    (h14 : s10.getReg .x14 = BitVec.ofNat 64 (nodeHiBit lNd))
    (h15 : s10.getReg .x15 = nodeLo0 rNd)
    (h16 : s10.getReg .x16 = nodeLo1 rNd)
    (h17 : s10.getReg .x17 = BitVec.ofNat 64 (nodeHiBit rNd)) :
    SimRun image s10 (htNodeHashM layer tree idx h' lNd rNd) 75
      (fun t raw c =>
        t.pc = SG_PC_ht_subtree + 0x148#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf (htNodeExtra layer h') raw) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf (htNodeExtra layer h') raw) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htNodeExtra layer h') raw)) ∧
        RegsPreserved (.x1 :: houtNodeC1Clob) s10 t ∧
        MemEqOutside hashBufRange s10 t ∧
        c.steps ≤ 75 ∧ c.cycles ≤ 76 + 3 * ORACLE_QUERY_RISCV_CYCLES) := by
  set pcBase := SG_PC_ht_subtree
  set pcSel := SG_PC_rep_sel_hts
  have hh9 : h' < 9 := by
    rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [htHeight] at hh; omega)
  have he_cases := htNodeExtra_cases_lt hh
  have he_ite := htNodeExtra_eq_ite hh
  have he_le : htNodeExtra layer h' ≤ 2 := by rcases he_cases with h | h <;> omega
  have hjalM := sg_jal hc.hts 80 0xb91fe0ef#32 0x1feb90#21 rfl rfl s10 hpc
  set s11 := (s10.setReg .x1 (s10.pc + 4#64)).setPC (s10.pc + signExtend21 0x1feb90#21)
  have hs11pc : s11.pc = SG_PC_hout_nodem + 0x34#64 := by dsimp only [s11, MachineState.setPC]; rw [hpc]; decide
  have hs11_ra : s11.getReg .x1 = pcBase + 0x144#64 := by
    dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
  have hmerge := hashMergeM_spec_buf hc.htl.hmm s11 hs11pc KIND_H_HT layer tree idx h' lNd rNd
    (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h10])
    (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h11])
    (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h12])
    (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h13])
    (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h14])
    (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h15])
    (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h16])
    (by dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h17])
  rw [htNodeHashM_repExtra hh]
  have hrun1 := SimRun.steps_then hjalM hmerge
  have hbind := hrun1.bind
    (ideal₂ := repExtraM (htNodeExtra layer h') (wireHRep layer tree idx h'))
    (m₂ := 54)
    (P₂ := fun u _ _ t ans c =>
      t.pc = pcBase + 0x148#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf (htNodeExtra layer h') ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf (htNodeExtra layer h') ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htNodeExtra layer h') ans)) ∧
      RegsPreserved (.x1 :: houtNodeC1Clob) u t ∧
      MemEqOutside (repRange ADDR_HBUF) u t ∧
      c.steps ≤ 54 ∧ c.cycles ≤ 56 + 2 * ORACLE_QUERY_RISCV_CYCLES)
    (fun u x _ hu _ => by
      obtain ⟨c', ⟨hupc, hm0, hm8, hm16, hm24, hur11, _, hu10, hu12, hb0, hb8, _⟩, _, rfl⟩ := hu
      have hupc' : u.pc = pcBase + 0x144#64 := by rw [hupc, hs11_ra]; decide
      have hu8 : u.getReg .x8 = BitVec.ofNat 64 (h' + 1) := by
        rw [hur11 .x8 (by decide)]; dsimp only [s11]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h8]
      have hu20 : u.getReg .x20 = BitVec.ofNat 64 layer := by
        rw [hur11 .x20 (by decide)]; dsimp only [s11]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h20]
      have hjalR := sg_jal hc.hts 81 0x0c0010ef#32 0x10c0#21 rfl rfl u hupc'
      set v0 := (u.setReg .x1 (u.pc + 4#64)).setPC (u.pc + signExtend21 0x10c0#21)
      have hv0pc : v0.pc = pcSel := by dsimp only [v0, MachineState.setPC]; rw [hupc']; decide
      have hv0_ra : v0.getReg .x1 = pcBase + 0x148#64 := by
        dsimp only [v0]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hupc']; decide
      have hv0_8 : v0.getReg .x8 = BitVec.ofNat 64 (h' + 1) := by
        dsimp only [v0]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu8]
      have hv0_20 : v0.getReg .x20 = BitVec.ofNat 64 layer := by
        dsimp only [v0]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu20]
      have hsubS : CodeAt image pcSel htsRepSel := by simpa [htsRepSel] using CodeAt.sub hc.htsRep 0 4 (by decide)
      have hstS := symRun_reloc htsRepSelSym htsIndepRepSel hsubS v0 hv0pc (by trivial)
      set v1 := htsRepSelSym.res.st.toState v0 (htsRepSelSym.res.pc.eval v0 + (pcSel - 0x1000#64))
      have hv1pr : RegsPreserved [.x5, .x6] v0 v1 := regsPreserved_of_sym htsPresRepSel v0 _
      have hv1m : ∀ a, v1.getMem a = u.getMem a := fun a => by
        rw [SymState.memEq_of_nil htsMemRepSel v0 _ a]; dsimp only [v0]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hv1r : RegsPreserved [.x1, .x5, .x6] u v1 := fun r hr => by
        have h1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self)
        rw [hv1pr r (by revert hr; cases r <;> decide)]; dsimp only [v0]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm]
      have hcmp : BitVec.ult (v0.getReg .x8 + 0xffffffffffffffff#64) ((v0.getReg .x20 &&& 1#64) + 5#64) =
          decide (h' < 5 + layer % 2) := by
        rw [hv0_8, hts_dec_h h' hh9, hv0_20, hts_and1_add5 layer hly]
        simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : h' < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : 5 + layer % 2 < 2 ^ 64)]
      have hdisp : ∃ (k : Nat) (w : MachineState), k ≤ 6 ∧
          Steps image u k k w ∧
          w.pc = (if htNodeExtra layer h' = 1 then SG_PC_rep_nodem else SG_PC_rep_nodem_e2) ∧
          w.getReg .x1 = pcBase + 0x148#64 ∧
          RegsPreserved [.x1, .x5, .x6] u w ∧
          (∀ a, w.getMem a = u.getMem a) := by
        by_cases hlt5 : h' < 5 + layer % 2
        · have he1 : htNodeExtra layer h' = 1 := by rw [he_ite, if_pos hlt5]
          have hv1pc : v1.pc = SG_PC_rep_nodem := by
            rw [SymState.toState_pc]; dsimp only [htsRepSelSym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hcmp]; simp [hlt5])]
            dsimp only [E.eval]; decide
          refine ⟨5, v1, by omega, Steps.of_eq (hjalR.trans hstS) (by dsimp only [htsRepSelSym.res])
            (by dsimp only [htsRepSelSym.res]), by rw [if_pos he1, hv1pc],
            (hv1pr .x1 (by simp)).trans hv0_ra, hv1r, hv1m⟩
        · have he2 : htNodeExtra layer h' = 2 := by rw [he_ite, if_neg hlt5]
          have hv1pc : v1.pc = pcSel + 0x10#64 := by
            rw [SymState.toState_pc]; dsimp only [htsRepSelSym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hcmp]; simp [hlt5])]
            dsimp only [E.eval]; exact bv_reloc_eq pcSel 0x1010#64 0x10#64 (by decide)
          have hj2 := hts_j hc.htsRep 4 0xe3dff06f#32 0x1ffe3c#21 rfl rfl v1 hv1pc
          set v2 := v1.setPC (v1.pc + signExtend21 0x1ffe3c#21)
          have hv2pc : v2.pc = SG_PC_rep_nodem_e2 := by dsimp only [v2, MachineState.setPC]; rw [hv1pc]; decide
          refine ⟨6, v2, le_rfl, Steps.of_eq ((hjalR.trans hstS).trans hj2)
            (by dsimp only [htsRepSelSym.res]) (by dsimp only [htsRepSelSym.res]),
            by rw [if_neg (by omega), hv2pc],
            by dsimp only [v2]; rw [MachineState.getReg_setPC, hv1pr .x1 (by simp), hv0_ra],
            fun r hr => by dsimp only [v2]; rw [MachineState.getReg_setPC, hv1r r hr],
            fun a => by dsimp only [v2]; rw [MachineState.getMem_setPC, hv1m a]⟩
      obtain ⟨k, w, hk, hstW, hwpc, hw1, hwr, hwm⟩ := hdisp
      have hsel := bufRepSel_spec hc.rep1 hc.rep2 (htNodeExtra layer h') he_cases u w k hstW hwpc
        ADDR_HBUF (Or.inl rfl) hwr hwm KIND_H_HT layer tree idx h' _ (by decide) x hu10 hu12 hb0 hb8 hm0 hm8 hm16 hm24
      have hO := Nat.mul_le_mul_right ORACLE_QUERY_RISCV_CYCLES he_le
      refine hsel.conseq (by omega) ?_
      rintro t ans c ⟨h1, h2, h3, h4, hpr, hm, hst', hcyc', _, _⟩ _
      refine ⟨by rw [h1, hw1]; decide, h2, h3, h4, hpr, hm, by omega, ?_⟩
      rw [Nat.add_mul 13 ORACLE_QUERY_RISCV_CYCLES, Nat.mul_comm ORACLE_QUERY_RISCV_CYCLES] at hcyc'; omega)
  refine hbind.conseq (by omega) ?_
  rintro t ans c ⟨u, x, c1, c2, ⟨c1', ⟨_, _, _, _, _, hur11, hm11, _, _, _, _, rfl⟩, _, rfl⟩, _,
    ⟨h1, h2, h3, h4, hpr, hm, hst2, hcyc2⟩, _, rfl⟩ _
  refine ⟨h1, h2, h3, h4, fun r hr => ?_, fun a ha => ?_,
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  · have hne1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self)
    rw [hpr r hr, hur11 r (fun h => hr (List.mem_cons_of_mem _ h))]
    dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm]
  · rw [hm a (repRange_hbuf ha), hm11 a ha]
    dsimp only [s11]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem hts_rec_ep {image : Image} (hc : HtSubtreeCode image)
    (e : Nat) (raw : BitVec 256) (sp : Word) (s0 s14 : MachineState)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hsp0 : s0.getReg .x2 = sp)
    (hs14pc' : s14.pc = SG_PC_ht_subtree + 0x148#64)
    (hs14_2 : s14.getReg .x2 = sp + 0xffffffffffffffc0#64)
    (hpr : RegsPreserved (.x2 :: .x8 :: .x9 :: .x18 :: callerClob) s0 s14)
    (h10 : s14.getReg .x10 = nodeLo0 (merkleNodeOf e raw))
    (h11 : s14.getReg .x11 = nodeLo1 (merkleNodeOf e raw))
    (h12 : s14.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e raw)))
    (hfr0 : s14.getMem (sp + 0xffffffffffffffc0#64) = s0.getReg .x1)
    (hfr8 : s14.getMem (sp + 0xffffffffffffffc0#64 + 8#64) = s0.getReg .x8)
    (hfr16 : s14.getMem (sp + 0xffffffffffffffc0#64 + 16#64) = s0.getReg .x9)
    (hfr24 : s14.getMem (sp + 0xffffffffffffffc0#64 + 24#64) = s0.getReg .x18) :
    ∃ t : MachineState,
      Steps image s14 6 6 t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf e raw) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf e raw) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e raw)) ∧
      RegsPreserved callerClob s0 t ∧
      (∀ a, t.getMem a = s14.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set pcBase := SG_PC_ht_subtree
  set sp64 := sp + 0xffffffffffffffc0#64
  have hsp64_n : sp64.toNat = sp.toNat - 64 := hts_sp64_n sp (by omega) hspHi
  have hsp64_off : ∀ off : Nat, off ≤ 56 → (sp64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off :=
    fun off ho => hts_sp_off sp 64 0xffffffffffffffc0#64 (by omega) hspHi (by decide) off (by omega)
  have hsp64_back : sp64 + 64#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsp64_n, show (64#64 : Word).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hstEp := symRun_reloc htsREpSym htsIndepREp (CodeAt.sub hc.hts 82 5 (by decide)) s14 hs14pc'
    (by dsimp only [Result.obligs, Oblig.all, htsREpSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs14_2]
        refine ⟨bgsAccessValid8 (by rw [hsp64_off 24 (by omega)]; omega) (by rw [hsp64_off 24 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 16 (by omega)]; omega) (by rw [hsp64_off 16 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 8 (by omega)]; omega) (by rw [hsp64_off 8 (by omega)]; omega),
                bgsAccessValid8 (by rw [hsp64_off 0 (by omega)]; omega) (by rw [hsp64_off 0 (by omega)]; omega)⟩)
  set s15 := htsREpSym.res.st.toState s14 (htsREpSym.res.pc.eval s14 + ((pcBase + 0x148#64) - 0x1000#64))
  have hs15pc : s15.pc = pcBase + 0x15c#64 := by
    rw [SymState.toState_pc]; dsimp only [htsREpSym.res, E.eval]
    exact bv_reloc_off pcBase 0x148#64 0x1014#64 0x15c#64 (by decide)
  have hret := Steps.of_ret hc.hts 87 rfl s15 (by rw [hs15pc])
  have hs15pr14 : RegsPreserved [.x1, .x2, .x8, .x9, .x18] s14 s15 := regsPreserved_of_sym htsPresREp s14 _
  have hs15m14 : ∀ a, s15.getMem a = s14.getMem a := SymState.memEq_of_nil htsMemREp s14 _
  refine ⟨s15.setPC (s15.getReg .x1 &&& ~~~1#64), Steps.of_eq (hstEp.trans hret)
      (by dsimp only [htsREpSym.res]) (by dsimp only [htsREpSym.res]), ?_, ?_, ?_, ?_, ?_,
    fun a => by rw [MachineState.getMem_setPC, hs15m14 a]⟩
  · change s15.getReg .x1 &&& ~~~1#64 = s0.getReg .x1 &&& ~~~1#64
    exact congrArg (· &&& ~~~1#64) (by
      rw [SymState.toState_getReg]; dsimp only [htsREpSym.res, RegFile.get, E.eval, Addr.eval]
      rw [hs14_2, hfr0])
  · rw [MachineState.getReg_setPC, hs15pr14 .x10 (by simp), h10]
  · rw [MachineState.getReg_setPC, hs15pr14 .x11 (by simp), h11]
  · rw [MachineState.getReg_setPC, hs15pr14 .x12 (by simp), h12]
  · intro r hr; rw [MachineState.getReg_setPC]
    by_cases h2 : r = .x2
    · subst h2; rw [SymState.toState_getReg]; dsimp only [htsREpSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs14_2, hsp64_back, hsp0]
    · by_cases h8 : r = .x8
      · subst h8; rw [SymState.toState_getReg]; dsimp only [htsREpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hs14_2, hfr8]
      · by_cases h9 : r = .x9
        · subst h9; rw [SymState.toState_getReg]; dsimp only [htsREpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [hs14_2, hfr16]
        · by_cases h18 : r = .x18
          · subst h18; rw [SymState.toState_getReg]; dsimp only [htsREpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
            rw [hs14_2, hfr24]
          · have h15 : r ∉ [.x1, .x2, .x8, .x9, .x18] := by revert hr h2 h8 h9 h18; cases r <;> decide
            have h0 : r ∉ Reg.x2 :: .x8 :: .x9 :: .x18 :: callerClob := by revert hr h2 h8 h9 h18; cases r <;> decide
            rw [hs15pr14 r h15, hpr r h0]

end ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeRec
