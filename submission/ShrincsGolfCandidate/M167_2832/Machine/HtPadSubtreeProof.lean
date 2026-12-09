import ShrincsGolfCandidate.M167_2832.Machine.RepSpecs

/-!
# `M167_2832` Method P2 Pruned All-Pad Subtree Proof (`HtPadSubtreeProof.lean`)

Proves `htPadSubtree_spec` for `CODE_ht_pad_subtree` (54 insns at `baseHnm + 0x438#64`),
shared by BOTH `signImage` (`0x1740`) and `keygenImage` (`0x1494`) via `HtLeafCode`.
Computes `Scheme.htPadSubtreeM skSeed layer tree h idx`:
1. Single PRF query `wirePrfHt layer tree (idx * 2^(h+1)) 0 skSeed` → `(s0, s1)`.
2. `htNodeHashM layer tree idx h s0 s1` (`hash_merge_m` + `rep1` if `h < 5 + layer%2` else `rep2`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.HtPadSubtreeProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.RepSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def hpsPreBlk : List (BitVec 32) := CODE_ht_pad_subtree.take 29
private def hpsMidBlk : List (BitVec 32) := (CODE_ht_pad_subtree.drop 30).take 14
private def hpsBrBlk  : List (BitVec 32) := (CODE_ht_pad_subtree.drop 45).take 3
private def hpsEpBlk  : List (BitVec 32) := (CODE_ht_pad_subtree.drop 51).take 2

shrincs_block hpsPreSym := symRun { noAlias := true } hpsPreBlk 0x1000#64 34
shrincs_block hpsMidSym := symRun {} hpsMidBlk 0x1000#64 18
shrincs_block hpsBrSym  := symRun {} hpsBrBlk  0x1000#64 6
shrincs_block hpsEpSym  := symRun {} hpsEpBlk  0x1000#64 6

private theorem hpsIndepPre : allPcIndep hpsPreBlk = true := rfl
private theorem hpsIndepMid : allPcIndep hpsMidBlk = true := rfl
private theorem hpsIndepBr  : allPcIndep hpsBrBlk  = true := rfl
private theorem hpsIndepEp  : allPcIndep hpsEpBlk  = true := rfl

private def hpsMidClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

private theorem hpsPresPre : regFilePreserved (.x2 :: callerClob) hpsPreSym.res.st.regs = true := rfl
private theorem hpsPresMid : regFilePreserved hpsMidClob hpsMidSym.res.st.regs = true := rfl
private theorem hpsPresBr  : regFilePreserved [.x5] hpsBrSym.res.st.regs = true := rfl
private theorem hpsPresEp  : regFilePreserved [.x1, .x2] hpsEpSym.res.st.regs = true := rfl

private theorem hpsMemMid : hpsMidSym.res.st.mem = [] := rfl
private theorem hpsMemBr  : hpsBrSym.res.st.mem  = [] := rfl
private theorem hpsMemEp  : hpsEpSym.res.st.mem  = [] := rfl

def hpsRange (sp : Word) : List (Nat × Nat) :=
  [(sp.toNat - 16, sp.toNat), (0x1000, 0x1060)]

private theorem packHdr0_hHt (layer idx h : Nat) (hly : layer < 16) (hidx : idx < 4096) (hh : h < 32) :
    ((512#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 h <<< 28) =
      packHdr0 0 KIND_H_HT layer idx h 0 0 := by
  have h1 := packHdr0_or_fields 0 KIND_H_HT layer idx h 0 (by decide) (by decide) hly hidx hh (by decide)
  simpa [KIND_H_HT] using h1

private theorem hps_shl_base (idx h : Nat) (hh : h < 8) (hidx : idx < 4096) (hb : idx * 2 ^ (h + 1) < 4096) :
    BitVec.ofNat 64 idx <<< ((BitVec.ofNat 64 h + 1#64).toNat % 64) =
      BitVec.ofNat 64 (idx * 2 ^ (h + 1)) := by
  have hh1 : (BitVec.ofNat 64 h + 1#64).toNat % 64 = h + 1 := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega : h + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [hh1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : idx < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : idx * 2 ^ (h + 1) < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

private theorem htNodeHashM_eq_rep1 (layer tree idx h : Nat) (l r : Node)
    (he : htNodeExtra layer h = 1) :
    htNodeHashM layer tree idx h l r =
      (hQuery (wireCircuit 1 le_rfl KIND_H_HT layer tree idx h 0 [l, r]) >>= fun x =>
        hQuery (wireRep KIND_H_HT layer tree idx h 0 x)) := by
  simp [htNodeHashM, wireH, wireHRep, he, repHashM, repStepsM, bind_pure]

private theorem htNodeHashM_eq_rep2 (layer tree idx h : Nat) (l r : Node)
    (he : htNodeExtra layer h = 2) :
    htNodeHashM layer tree idx h l r =
      (hQuery (wireCircuit 1 le_rfl KIND_H_HT layer tree idx h 0 [l, r]) >>= fun x =>
        hQuery (wireRep KIND_H_HT layer tree idx h 0 x) >>= fun y =>
          hQuery (wireRep KIND_H_HT layer tree idx h 1 y)) := by
  simp [htNodeHashM, wireH, wireHRep, he, repHashM, repStepsM, bind_pure]

private theorem htNodeExtra_eq_ite (layer h : Nat) (hly : layer < 4) (hh : h < 8) :
    htNodeExtra layer h = if h < 5 + layer % 2 then 1 else 2 := by
  rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;>
    (simp [htNodeExtra, htHeight]; omega)

private theorem hps_sp_sub16 (sp : Word) (hLo : 0x50000 ≤ sp.toNat) (hHi : sp.toNat ≤ 0x1000000) :
    sp + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (sp.toNat - 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : sp.toNat - 16 < 2 ^ 64),
    show (0xfffffffffffffff0#64 : Word).toNat = 2 ^ 64 - 16 from rfl]
  omega

private theorem hps_sp_add16 (sp : Word) (hLo : 0x50000 ≤ sp.toNat) (hHi : sp.toNat ≤ 0x1000000) :
    BitVec.ofNat 64 (sp.toNat - 16) + 16#64 = sp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (16#64 : Word).toNat = 16 from rfl,
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem hps_subPre {image : Image} {baseHnm : Word} (hc : HtLeafCode image baseHnm)
    (a b : Nat) (hab : a + b ≤ 48) :
    CodeAt image (baseHnm + 0x438#64 + BitVec.ofNat 64 (4 * a)) ((CODE_ht_pad_subtree.drop a).take b) := by
  have h1 := CodeAt.sub hc.hpsPre a b (by simp [CODE_ht_pad_subtree]; omega)
  have heq : ((CODE_ht_pad_subtree.take 48).drop a).take b = (CODE_ht_pad_subtree.drop a).take b := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rwa [heq] at h1

private theorem hps_ep_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm) (e : Nat) (raw : BitVec 256)
    (sp ra : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (v : MachineState)
    (hvpc : v.pc = baseHnm + 0x438#64 + BitVec.ofNat 64 (4 * 51))
    (hvsp : v.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16))
    (hvra : v.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = ra)
    (hv10 : v.getReg .x10 = nodeLo0 (merkleNodeOf e raw))
    (hv11 : v.getReg .x11 = nodeLo1 (merkleNodeOf e raw))
    (hv12 : v.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e raw))) :
    ∃ t : MachineState, Steps image v 3 3 t ∧
      t.pc = ra &&& ~~~1#64 ∧
      t.getReg .x2 = sp ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf e raw) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf e raw) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e raw)) ∧
      RegsPreserved [.x1, .x2] v t ∧
      (∀ a, t.getMem a = v.getMem a) := by
  set base := baseHnm + 0x438#64 with hbasePC
  have hsp16_toNat : (BitVec.ofNat 64 (sp.toNat - 16)).toNat = sp.toNat - 16 := bv_ofNat_toNat_of_lt (by omega)
  have hsp16_val : accessValid (BitVec.ofNat 64 (sp.toNat - 16)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hsp16_toNat]; unfold MEMORY_BYTES; omega) (by rw [hsp16_toNat]; omega)
  have hsubE : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) hpsEpBlk := by
    have h1 := CodeAt.sub hc.hpsPost 0 2 (by decide)
    simpa [hpsEpBlk, hbasePC] using h1
  have hoblE : hpsEpSym.res.obligs v := by
    dsimp only [Result.obligs, hpsEpSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    rw [hvsp, BitVec.add_zero]; exact hsp16_val
  have hstE := symRun_reloc hpsEpSym hpsIndepEp hsubE v hvpc hoblE
  set v1 := hpsEpSym.res.st.toState v (hpsEpSym.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with hv1
  have hv1pc : v1.pc = baseHnm + 0x438#64 + BitVec.ofNat 64 (4 * 51) + BitVec.ofNat 64 (4 * 2) := by
    rw [hv1, SymState.toState_pc]; dsimp only [hpsEpSym.res, E.eval]
    rw [hbasePC]; exact bv_reloc_eq (baseHnm + 0x438#64 + BitVec.ofNat 64 (4 * 51)) _ _ rfl
  have hret := Steps.of_ret hc.hpsPost 2 (by decide) v1 hv1pc
  have hregE : RegsPreserved [.x1, .x2] v v1 := SymState.regsPreserved hpsPresEp v _
  have hmemE : ∀ a, v1.getMem a = v.getMem a := SymState.memEq_of_nil hpsMemEp v _
  refine ⟨_, Steps.of_eq (hstE.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change v1.getReg .x1 &&& ~~~1#64 = _
    rw [hv1, SymState.toState_getReg]; dsimp only [hpsEpSym.res, RegFile.get, E.eval, Addr.eval]
    rw [hvsp, hvra]
  · rw [MachineState.getReg_setPC, hv1, SymState.toState_getReg]
    dsimp only [hpsEpSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hvsp, hps_sp_add16 sp hspLo hspHi]
  · rw [MachineState.getReg_setPC, hregE .x10 (by decide), hv10]
  · rw [MachineState.getReg_setPC, hregE .x11 (by decide), hv11]
  · rw [MachineState.getReg_setPC, hregE .x12 (by decide), hv12]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregE r hr
  · intro a; rw [MachineState.getMem_setPC]; exact hmemE a

private theorem hps_prf_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128) (layer tree h idx : Nat)
    (hly : layer < 4) (hh : h < 8) (hbase : idx * 2 ^ (h + 1) < 4096) (hidx : idx < 4096)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = baseHnm + 0x438#64)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 layer)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 h)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 idx)
    (hsk : SkSeedInMem s skSeed) :
    SimRun image s (hQuery (wirePrfHt layer tree (idx * 2 ^ (h + 1)) 0 skSeed)) 30
      (fun u2 prf c =>
        u2.pc = baseHnm + 0x438#64 + BitVec.ofNat 64 (4 * 30) ∧
        u2.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16) ∧
        u2.getReg .x12 = ADDR_HOUT ∧
        u2.getReg .x28 = BitVec.ofNat 64 idx ∧
        u2.getReg .x29 = BitVec.ofNat 64 tree ∧
        u2.getReg .x30 = BitVec.ofNat 64 layer ∧
        u2.getReg .x31 = BitVec.ofNat 64 h ∧
        u2.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = s.getReg .x1 ∧
        u2.getMem ADDR_HOUT = prf.extractLsb' 0 64 ∧
        u2.getMem (ADDR_HOUT + 8#64) = prf.extractLsb' 64 64 ∧
        u2.getMem (ADDR_HOUT + 16#64) = prf.extractLsb' 128 64 ∧
        u2.getMem (ADDR_HOUT + 24#64) = prf.extractLsb' 192 64 ∧
        RegsPreserved (.x2 :: callerClob) s u2 ∧
        MemEqOutside (hpsRange sp) s u2 ∧
        c = ⟨30, 29 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  set base := baseHnm + 0x438#64 with hbasePC
  have hsp16 := hps_sp_sub16 sp hspLo hspHi
  have hsp16_toNat : (BitVec.ofNat 64 (sp.toNat - 16)).toNat = sp.toNat - 16 := bv_ofNat_toNat_of_lt (by omega)
  have hsp16_val : accessValid (BitVec.ofNat 64 (sp.toNat - 16)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hsp16_toNat]; unfold MEMORY_BYTES; omega) (by rw [hsp16_toNat]; omega)
  have hneSp : ∀ c : Word, c.toNat < 0x1060 → c ≠ BitVec.ofNat 64 (sp.toNat - 16) := fun c hc heq => by
    have := congrArg BitVec.toNat heq; rw [hsp16_toNat] at this; omega
  have hsub1 : CodeAt image base hpsPreBlk := by simpa [hpsPreBlk, hbasePC] using hps_subPre hc 0 29 (by decide)
  have hobl1 : hpsPreSym.res.obligs s := by
    simp [Result.obligs, hpsPreSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsp, hsp16, hsp16_val, hneSp 0x10#64 (by decide), hneSp 0x18#64 (by decide)]
  have hst1 := symRun_reloc hpsPreSym hpsIndepPre hsub1 s hpc hobl1
  set u1 := hpsPreSym.res.st.toState s (hpsPreSym.res.pc.eval s + (base - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 29) := by
    rw [hu1, SymState.toState_pc]; dsimp only [hpsPreSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hreg1 : RegsPreserved (.x2 :: callerClob) s u1 := SymState.regsPreserved hpsPresPre s _
  have hmem1 : MemEqOutside (hpsRange sp) s u1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have hA := ha (sp.toNat - 16, sp.toNat) (by simp [hpsRange])
    have hB := ha (0x1000, 0x1060) (by simp [hpsRange])
    dsimp only [hpsPreSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have htn := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval, BinOp.eval] at htn;
       first
       | (rw [hsp, hsp16, hsp16_toNat] at htn; omega)
       | (rw [htn] at hB; revert hB; decide))
  have hu1_sp : u1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16) := by
    rw [hu1, SymState.toState_getReg]; dsimp only [hpsPreSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp, hsp16]
  have hu1_ra : u1.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = s.getReg .x1 := by
    rw [hu1, SymState.toState_getMem]
    simp only [hpsPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, hsp16,
      (hneSp 0x1038#64 (by decide)).symm, (hneSp 0x1030#64 (by decide)).symm,
      (hneSp 0x1028#64 (by decide)).symm, (hneSp 0x1020#64 (by decide)).symm,
      (hneSp 0x1018#64 (by decide)).symm, (hneSp 0x1010#64 (by decide)).symm,
      (hneSp 0x1008#64 (by decide)).symm, (hneSp 0x1000#64 (by decide)).symm, ↓reduceIte]
  have hu1_t3 : u1.getReg .x28 = BitVec.ofNat 64 idx := by
    rw [hu1, SymState.toState_getReg]; dsimp only [hpsPreSym.res, RegFile.get, E.eval, BinOp.eval]; rw [ha3]
  have hu1_t4 : u1.getReg .x29 = BitVec.ofNat 64 tree := by
    rw [hu1, SymState.toState_getReg]; dsimp only [hpsPreSym.res, RegFile.get, E.eval, BinOp.eval]; rw [ha1]
  have hu1_t5 : u1.getReg .x30 = BitVec.ofNat 64 layer := by
    rw [hu1, SymState.toState_getReg]; dsimp only [hpsPreSym.res, RegFile.get, E.eval, BinOp.eval]; rw [ha0]
  have hu1_t6 : u1.getReg .x31 = BitVec.ofNat 64 h := by
    rw [hu1, SymState.toState_getReg]; dsimp only [hpsPreSym.res, RegFile.get, E.eval, BinOp.eval]; rw [ha2]
  have hu1_5  : u1.getReg .x5  = 0#64      := by rw [hu1, SymState.toState_getReg]; rfl
  have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by rw [hu1, SymState.toState_getReg]; rfl
  have hu1_11 : u1.getReg .x11 = 64#64     := by rw [hu1, SymState.toState_getReg]; rfl
  have hu1_12 : u1.getReg .x12 = ADDR_HOUT := by rw [hu1, SymState.toState_getReg]; rfl
  have hf_ec1 : fetch image u1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hc.hpsPre 29 0x00000073#32 rfl u1 hu1pc, decode_ecall]
  have hv_ec1 : hashArgumentsValid u1 = true :=
    hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq_ec1 : hashInput u1 = wirePrfHt layer tree (idx * 2 ^ (h + 1)) 0 skSeed := by
    unfold wirePrfHt
    apply hashInput_eq_mkQuery u1 ADDR_HBUF 1 le_rfl _ hu1_10 hu1_11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu1, SymState.toState_getMem]
      simp only [hpsPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, BitVec.add_zero,
        BitVec.reduceEq, ↓reduceIte, ha0, ha2, ha3, show (12#64 : Word).toNat % 64 = 12 from rfl,
        show (16#64 : Word).toNat % 64 = 16 from rfl]
      rw [hps_shl_base idx h hh hidx hbase]
      simpa using packHdr0_prfHt layer (idx * 2 ^ (h + 1)) 0 (by omega) hbase (by decide)
    · rw [hu1, SymState.toState_getMem, show (ADDR_HBUF : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 from by decide]
      dsimp only [hpsPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval]
      simp only [BitVec.reduceEq, ↓reduceIte, ha1]; rfl
    · rw [hu1, SymState.toState_getMem, show (ADDR_HBUF : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 from by decide]
      dsimp only [hpsPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval]
      simp only [BitVec.reduceEq, ↓reduceIte]; exact hsk.1
    · rw [hu1, SymState.toState_getMem, show (ADDR_HBUF : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 from by decide]
      dsimp only [hpsPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval]
      simp only [BitVec.reduceEq, ↓reduceIte]; exact hsk.2
    · rw [hu1, SymState.toState_getMem, show (ADDR_HBUF : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 from by decide]
      dsimp only [hpsPreSym.res, memEval, Addr.eval, E.eval]; simp only [BitVec.reduceEq, ↓reduceIte]; rfl
    · rw [hu1, SymState.toState_getMem, show (ADDR_HBUF : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 from by decide]
      dsimp only [hpsPreSym.res, memEval, Addr.eval, E.eval]; simp only [BitVec.reduceEq, ↓reduceIte]; rfl
    · rw [hu1, SymState.toState_getMem, show (ADDR_HBUF : Word) + BitVec.ofNat 64 (8 * 6) = 0x1030#64 from by decide]
      dsimp only [hpsPreSym.res, memEval, Addr.eval, E.eval]; simp only [BitVec.reduceEq, ↓reduceIte]; rfl
    · rw [hu1, SymState.toState_getMem, show (ADDR_HBUF : Word) + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from by decide]
      dsimp only [hpsPreSym.res, memEval, Addr.eval, E.eval]; simp only [BitVec.reduceEq, ↓reduceIte]; rfl
  refine (SimRun.steps_then hst1 (SimRun.of_hash hf_ec1 hu1_5 hv_ec1 hq_ec1)).conseq (by decide) ?_
  rintro u2 prf c ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hwo := writeHash_getMem_words u1 prf; rw [hu1_12] at hwo
  have hbl1 : (wirePrfHt layer tree (idx * 2 ^ (h + 1)) 0 skSeed).blocks = 1 :=
    blocks_wirePrfHt layer tree (idx * 2 ^ (h + 1)) 0 skSeed
  refine ⟨by rw [writeHash_pc, hu1pc, hbasePC, BitVec.add_assoc]; exact congrArg (baseHnm + 0x438#64 + ·) (by decide),
    by rw [writeHash_getReg, hu1_sp], by rw [writeHash_getReg, hu1_12],
    by rw [writeHash_getReg, hu1_t3], by rw [writeHash_getReg, hu1_t4],
    by rw [writeHash_getReg, hu1_t5], by rw [writeHash_getReg, hu1_t6],
    by rw [writeHash_getMem_ne u1 prf _ (by rw [hu1_12]; exact (hneSp 0x1040#64 (by decide)).symm)
          (by rw [hu1_12]; exact (hneSp 0x1048#64 (by decide)).symm)
          (by rw [hu1_12]; exact (hneSp 0x1050#64 (by decide)).symm)
          (by rw [hu1_12]; exact (hneSp 0x1058#64 (by decide)).symm), hu1_ra],
    hwo.1, hwo.2.1, hwo.2.2.1, hwo.2.2.2,
    fun r hr => (writeHash_getReg u1 prf r).trans (hreg1 r hr),
    fun a ha => by
      have hB := ha (0x1000, 0x1060) (by simp [hpsRange])
      rw [writeHash_getMem_ne u1 prf a (by rw [hu1_12]; rintro rfl; revert hB; decide)
        (by rw [hu1_12]; rintro rfl; revert hB; decide) (by rw [hu1_12]; rintro rfl; revert hB; decide)
        (by rw [hu1_12]; rintro rfl; revert hB; decide), hmem1 a ha],
    by simp only [ExecCost.add, hpsPreSym.res, hbl1]; rfl⟩

private theorem hps_node_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (layer tree h idx : Nat) (prf : BitVec 256)
    (hly : layer < 4) (hh : h < 8) (hidx : idx < 4096)
    (sp ra : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (u2 : MachineState)
    (hu2pc : u2.pc = baseHnm + 0x438#64 + BitVec.ofNat 64 (4 * 30))
    (hu2sp : u2.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16))
    (hu2_12 : u2.getReg .x12 = ADDR_HOUT)
    (hu2_t3 : u2.getReg .x28 = BitVec.ofNat 64 idx)
    (hu2_t4 : u2.getReg .x29 = BitVec.ofNat 64 tree)
    (hu2_t5 : u2.getReg .x30 = BitVec.ofNat 64 layer)
    (hu2_t6 : u2.getReg .x31 = BitVec.ofNat 64 h)
    (hu2_ra : u2.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = ra)
    (hwo0 : u2.getMem ADDR_HOUT = prf.extractLsb' 0 64)
    (hwo8 : u2.getMem (ADDR_HOUT + 8#64) = prf.extractLsb' 64 64)
    (hwo16 : u2.getMem (ADDR_HOUT + 16#64) = prf.extractLsb' 128 64)
    (hwo24 : u2.getMem (ADDR_HOUT + 24#64) = prf.extractLsb' 192 64) :
    let e := htNodeExtra layer h
    SimRun image u2 (htNodeHashM layer tree idx h (seedNode (prf.extractLsb' 0 128)) (seedNode (prf.extractLsb' 128 128))) 99
      (fun t raw c =>
        t.pc = ra &&& ~~~1#64 ∧
        t.getReg .x2 = sp ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf e raw) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf e raw) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e raw)) ∧
        RegsPreserved (.x2 :: callerClob) u2 t ∧
        MemEqOutside hashBufRange u2 t ∧
        c.steps ≤ 99 ∧
        c.cycles ≤ 105 + (1 + e) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 1 + e ∧
        c.calls = 1 + e) := by
  intro e
  set base := baseHnm + 0x438#64 with hbasePC
  set s0 := seedNode (prf.extractLsb' 0 128)
  set s1 := seedNode (prf.extractLsb' 128 128)
  have hsp16_toNat : (BitVec.ofNat 64 (sp.toNat - 16)).toNat = sp.toNat - 16 := bv_ofNat_toNat_of_lt (by omega)
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) hpsMidBlk := by
    simpa [hpsMidBlk, hbasePC] using hps_subPre hc 30 14 (by decide)
  have hobl2 : hpsMidSym.res.obligs u2 := by
    simp [Result.obligs, hpsMidSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_12,
      ADDR_HOUT, accessValid, rangeValid, MEMORY_BYTES]
  have hst2 := symRun_reloc hpsMidSym hpsIndepMid hsub2 u2 hu2pc hobl2
  set u3 := hpsMidSym.res.st.toState u2 (hpsMidSym.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 44) := by
    rw [hu3, SymState.toState_pc]; dsimp only [hpsMidSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg2 : RegsPreserved hpsMidClob u2 u3 := SymState.regsPreserved hpsPresMid u2 _
  have hmem2 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil hpsMemMid u2 _
  have hf_hmm : fetch image u3 = some (.base (.JAL .x1 0x1ffb4c#21)) := by
    rw [CodeAt.fetch_at hc.hpsPre 44 0xb4dff0ef#32 rfl u3 hu3pc]; rfl
  have hstJ := Steps.of_jal_ra hf_hmm
  set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x1ffb4c#21) with hu4
  have hu4pc : u4.pc = baseHnm + 0x34#64 := by
    change u3.pc + signExtend21 0x1ffb4c#21 = baseHnm + 0x34#64
    rw [hu3pc, hbasePC, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide)
  have hu4_ra : u4.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 45) := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 44) + 4#64 = BitVec.ofNat 64 (4 * 45) from by decide]
    exact bv_ret_align hc.hpsPre 45
  have hs0p := seedNode_parts (prf.extractLsb' 0 128)
  have hs1p := seedNode_parts (prf.extractLsb' 128 128)
  have hex_lo0 : prf.extractLsb' 0 64 = (prf.extractLsb' 0 128).extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb', hi, show i < 128 by omega]
  have hex_lo1 : prf.extractLsb' 64 64 = (prf.extractLsb' 0 128).extractLsb' 64 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb', hi, show 64 + i < 128 by omega]
  have hex_hi0 : prf.extractLsb' 128 64 = (prf.extractLsb' 128 128).extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb', hi, show i < 128 by omega]
  have hex_hi1 : prf.extractLsb' 192 64 = (prf.extractLsb' 128 128).extractLsb' 64 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]
  have hu4_10 : u4.getReg .x10 = packHdr0 0 KIND_H_HT layer idx h 0 0 := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu3, SymState.toState_getReg]
    dsimp only [hpsMidSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu2_t3, hu2_t5, hu2_t6, show (12#64 : Word).toNat % 64 = 12 from rfl,
      show (16#64 : Word).toNat % 64 = 16 from rfl, show (28#64 : Word).toNat % 64 = 28 from rfl]
    exact packHdr0_hHt layer idx h (by omega) hidx (by omega)
  have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 tree := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu3, SymState.toState_getReg]; dsimp only [hpsMidSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu2_t4]
  have hu4_12 : u4.getReg .x12 = nodeLo0 s0 := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu3, SymState.toState_getReg]; dsimp only [hpsMidSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hu2_12, hwo0, hex_lo0]; exact hs0p.1.symm
  have hu4_13 : u4.getReg .x13 = nodeLo1 s0 := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu3, SymState.toState_getReg]; dsimp only [hpsMidSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hu2_12, hwo8, hex_lo1]; exact hs0p.2.1.symm
  have hu4_14 : u4.getReg .x14 = BitVec.ofNat 64 (nodeHiBit s0) := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu3, SymState.toState_getReg, hs0p.2.2]; rfl
  have hu4_15 : u4.getReg .x15 = nodeLo0 s1 := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu3, SymState.toState_getReg]; dsimp only [hpsMidSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hu2_12, hwo16, hex_hi0]; exact hs1p.1.symm
  have hu4_16 : u4.getReg .x16 = nodeLo1 s1 := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu3, SymState.toState_getReg]; dsimp only [hpsMidSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hu2_12, hwo24, hex_hi1]; exact hs1p.2.1.symm
  have hu4_17 : u4.getReg .x17 = BitVec.ofNat 64 (nodeHiBit s1) := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu3, SymState.toState_getReg, hs1p.2.2]; rfl
  have hmerge := hashMergeM_spec_buf hc.hmm u4 hu4pc KIND_H_HT layer tree idx h s0 s1
    hu4_10 hu4_11 hu4_12 hu4_13 hu4_14 hu4_15 hu4_16 hu4_17
  have hrunM := SimRun.steps_then (hst2.trans hstJ) hmerge
  have heIte := htNodeExtra_eq_ite layer h hly hh
  have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) hpsBrBlk := by
    simpa [hpsBrBlk, hbasePC] using hps_subPre hc 45 3 (by decide)
  by_cases hlt : h < 5 + layer % 2
  · have he1 : e = 1 := by dsimp only [e]; rw [heIte, if_pos hlt]
    rw [htNodeHashM_eq_rep1 layer tree idx h s0 s1 he1]
    obtain ⟨rep1Base, hrep1, hrep1J⟩ := hc.hpsRep1
    have hbindR := hrunM.bind (ideal₂ := fun x => hQuery (wireRep KIND_H_HT layer tree idx h 0 x)) (m₂ := 42)
      (P₂ := fun u5 x _ t raw c2 =>
        t.pc = ra &&& ~~~1#64 ∧ t.getReg .x2 = sp ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf e raw) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf e raw) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e raw)) ∧
        RegsPreserved (.x2 :: callerClob) u2 t ∧ MemEqOutside hashBufRange u2 t ∧
        c2.steps ≤ 42 ∧ c2.cycles ≤ 44 + ORACLE_QUERY_RISCV_CYCLES ∧ c2.blocks = 1 ∧ c2.calls = 1)
      (fun u5 x _ hu5 _ => by
        obtain ⟨c', ⟨hu5pc, hm0, hm8, hm16, hm24, hregM, hmemM, h10, h12, hb0, hb8, rfl⟩, _, rfl⟩ := hu5
        rw [hu4_ra] at hu5pc
        have hstBr := symRun_reloc hpsBrSym hpsIndepBr hsubBr u5 hu5pc (by simp [Result.obligs, hpsBrSym.res, Oblig.all])
        set u6 := hpsBrSym.res.st.toState u5 (hpsBrSym.res.pc.eval u5 + ((base + BitVec.ofNat 64 (4 * 45)) - 0x1000#64)) with hu6
        have hu5_t5 : u5.getReg .x30 = BitVec.ofNat 64 layer := by
          rw [hregM .x30 (by decide), hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hreg2 .x30 (by decide), hu2_t5]
        have hu5_t6 : u5.getReg .x31 = BitVec.ofNat 64 h := by
          rw [hregM .x31 (by decide), hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hreg2 .x31 (by decide), hu2_t6]
        have hcond : (BitVec.ofNat 64 h).ult ((BitVec.ofNat 64 layer &&& 1#64) + 5#64) = true := by
          rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;>
            rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 by omega) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | decide
        have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 50) := by
          rw [hu6, SymState.toState_pc]; dsimp only [hpsBrSym.res, E.eval, CmpOp.eval, BinOp.eval]
          simp only [hu5_t5, hu5_t6, hcond, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        have hregBr : RegsPreserved [.x5] u5 u6 := SymState.regsPreserved hpsPresBr u5 _
        have hmemBr : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil hpsMemBr u5 _
        obtain ⟨off, hfj, htgt⟩ := hrep1J u6 (by rw [hu6pc, hbasePC])
        have hrep := rep1Jal_spec hrep1 u6 hfj htgt ADDR_HBUF (Or.inl rfl)
          KIND_H_HT layer tree idx h _ (by decide) x
          ((hregBr .x10 (by decide)).trans h10) ((hregBr .x12 (by decide)).trans h12)
          ((hmemBr _).trans hb0) ((hmemBr _).trans hb8)
          ((hmemBr _).trans hm0) ((hmemBr _).trans hm8) ((hmemBr _).trans hm16) ((hmemBr _).trans hm24)
        refine SimRun.then_exists_steps (SimRun.steps_then hstBr hrep) (k := 3)
          (fun v raw _ hv _ => by
            obtain ⟨c'', ⟨hvpc, hv10, hv11, hv12, hregR, hmemR, hstR, hcycR, hblkR, hcalR⟩, _, rfl⟩ := hv
            have hvpc' : v.pc = baseHnm + 0x438#64 + BitVec.ofNat 64 (4 * 51) := by
              rw [hvpc, hu6pc, hbasePC, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 50) + 4#64 = BitVec.ofNat 64 (4 * 51) from by decide]
              exact bv_ret_align hc.hpsPre 51
            have hreg_u2_v : RegsPreserved callerClob u2 v := fun r hr => by
              rw [hregR r (fun h => hr (by simp only [List.mem_cons, houtNodeC1Clob, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
                hregBr r (fun h => hr (by simp at h; subst h; decide)),
                hregM r (fun h => hr (by simp only [hashMergeMClob, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
                hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide)),
                hreg2 r (fun h => hr (by simp only [hpsMidClob, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))]
            have hmem_u2_v : MemEqOutside hashBufRange u2 v := fun a ha => by
              rw [hmemR a (repRange_hbuf ha), hmemBr a, hmemM a ha, hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2 a]
            have hv_ra : v.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = ra := by
              rw [hmem_u2_v _ (fun r hr => by simp [hashBufRange] at hr; subst hr; right; rw [hsp16_toNat]; omega), hu2_ra]
            obtain ⟨t, hstE, h1, hspT, h2, h3, h4, htr, htm⟩ := hps_ep_spec hc e raw sp ra hsp8 hspLo hspHi v hvpc'
              ((hreg_u2_v .x2 (by decide)).trans hu2sp) hv_ra
              (by rw [he1]; exact hv10) (by rw [he1]; exact hv11) (by rw [he1]; exact hv12)
            exact ⟨t, 3, 3, le_rfl, hstE, h1, hspT, h2, h3, h4,
              fun r hr => (htr r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact List.mem_cons_of_mem _ (by decide); exact List.mem_cons_self))).trans (hreg_u2_v r (fun h => hr (List.mem_cons_of_mem _ h))),
              fun a ha => (htm a).trans (hmem_u2_v a ha),
              by simp only [ExecCost.add, hpsBrSym.res]; omega,
              by simp only [ExecCost.add, hpsBrSym.res]; omega,
              by simp only [ExecCost.add, hblkR], by simp only [ExecCost.add, hcalR]⟩))
    refine hbindR.conseq (by decide) ?_
    rintro t raw c ⟨u5, x, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
      ⟨h1, hspT, h2, h3, h4, hr, hm, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    exact ⟨h1, hspT, h2, h3, h4, hr, hm,
      by simp only [ExecCost.add, hpsMidSym.res]; omega,
      by simp only [ExecCost.add, hpsMidSym.res, he1]; omega,
      by simp only [ExecCost.add, hblk2, he1],
      by simp only [ExecCost.add, hcal2, he1]⟩
  · have he2 : e = 2 := by dsimp only [e]; rw [heIte, if_neg hlt]
    rw [htNodeHashM_eq_rep2 layer tree idx h s0 s1 he2]
    obtain ⟨rep2Base, hrep2, hrep2J⟩ := hc.hpsRep2
    have hbindR := hrunM.bind (ideal₂ := fun x =>
        hQuery (wireRep KIND_H_HT layer tree idx h 0 x) >>= fun y =>
          hQuery (wireRep KIND_H_HT layer tree idx h 1 y)) (m₂ := 56)
      (P₂ := fun u5 x _ t raw c2 =>
        t.pc = ra &&& ~~~1#64 ∧ t.getReg .x2 = sp ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf e raw) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf e raw) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e raw)) ∧
        RegsPreserved (.x2 :: callerClob) u2 t ∧ MemEqOutside hashBufRange u2 t ∧
        c2.steps ≤ 56 ∧ c2.cycles ≤ 57 + 2 * ORACLE_QUERY_RISCV_CYCLES ∧ c2.blocks = 2 ∧ c2.calls = 2)
      (fun u5 x _ hu5 _ => by
        obtain ⟨c', ⟨hu5pc, hm0, hm8, hm16, hm24, hregM, hmemM, h10, h12, hb0, hb8, rfl⟩, _, rfl⟩ := hu5
        rw [hu4_ra] at hu5pc
        have hstBr := symRun_reloc hpsBrSym hpsIndepBr hsubBr u5 hu5pc (by simp [Result.obligs, hpsBrSym.res, Oblig.all])
        set u6 := hpsBrSym.res.st.toState u5 (hpsBrSym.res.pc.eval u5 + ((base + BitVec.ofNat 64 (4 * 45)) - 0x1000#64)) with hu6
        have hu5_t5 : u5.getReg .x30 = BitVec.ofNat 64 layer := by
          rw [hregM .x30 (by decide), hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hreg2 .x30 (by decide), hu2_t5]
        have hu5_t6 : u5.getReg .x31 = BitVec.ofNat 64 h := by
          rw [hregM .x31 (by decide), hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hreg2 .x31 (by decide), hu2_t6]
        have hcond : (BitVec.ofNat 64 h).ult ((BitVec.ofNat 64 layer &&& 1#64) + 5#64) = false := by
          rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;>
            rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 by omega) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | decide
        have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 48) := by
          rw [hu6, SymState.toState_pc]; dsimp only [hpsBrSym.res, E.eval, CmpOp.eval, BinOp.eval]
          simp only [hu5_t5, hu5_t6, hcond, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        have hregBr : RegsPreserved [.x5] u5 u6 := SymState.regsPreserved hpsPresBr u5 _
        have hmemBr : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil hpsMemBr u5 _
        obtain ⟨off, hfj, htgt⟩ := hrep2J u6 (by rw [hu6pc, hbasePC])
        have hrep := rep2Jal_spec hrep2 u6 hfj htgt ADDR_HBUF (Or.inl rfl)
          KIND_H_HT layer tree idx h _ (by decide) x
          ((hregBr .x10 (by decide)).trans h10) ((hregBr .x12 (by decide)).trans h12)
          ((hmemBr _).trans hb0) ((hmemBr _).trans hb8)
          ((hmemBr _).trans hm0) ((hmemBr _).trans hm8) ((hmemBr _).trans hm16) ((hmemBr _).trans hm24)
        refine SimRun.then_exists_steps (SimRun.steps_then hstBr hrep) (k := 4)
          (fun v raw _ hv _ => by
            obtain ⟨c'', ⟨hvpc, hv10, hv11, hv12, hregR, hmemR, rfl⟩, _, rfl⟩ := hv
            have hvpc' : v.pc = baseHnm + 0x438#64 + BitVec.ofNat 64 (4 * 49) := by
              rw [hvpc, hu6pc, hbasePC, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 48) + 4#64 = BitVec.ofNat 64 (4 * 49) from by decide]
              exact bv_ret_align hc.hpsPre 49
            have hfj2 : fetch image v = some (.base (.JAL .x0 8#21)) := by
              rw [CodeAt.fetch_at hc.hpsMid 0 0x0080006f#32 rfl v (by simpa using hvpc')]; rfl
            have hstJ2 := Steps.of_j hfj2
            set v0 := v.setPC (v.pc + signExtend21 8#21) with hv0
            have hv0pc : v0.pc = baseHnm + 0x438#64 + BitVec.ofNat 64 (4 * 51) := by
              change v.pc + signExtend21 8#21 = baseHnm + 0x438#64 + BitVec.ofNat 64 (4 * 51)
              rw [hvpc', BitVec.add_assoc]; exact congrArg (baseHnm + 0x438#64 + ·) (by decide)
            have hreg_u2_v0 : RegsPreserved callerClob u2 v0 := fun r hr => by
              rw [hv0, MachineState.getReg_setPC,
                hregR r (fun h => hr (by simp only [List.mem_cons, houtNodeC1Clob, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
                hregBr r (fun h => hr (by simp at h; subst h; decide)),
                hregM r (fun h => hr (by simp only [hashMergeMClob, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
                hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide)),
                hreg2 r (fun h => hr (by simp only [hpsMidClob, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))]
            have hmem_u2_v0 : MemEqOutside hashBufRange u2 v0 := fun a ha => by
              rw [hv0, MachineState.getMem_setPC, hmemR a (repRange_hbuf ha), hmemBr a, hmemM a ha, hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2 a]
            have hv0_ra : v0.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = ra := by
              rw [hmem_u2_v0 _ (fun r hr => by simp [hashBufRange] at hr; subst hr; right; rw [hsp16_toNat]; omega), hu2_ra]
            obtain ⟨t, hstE, h1, hspT, h2, h3, h4, htr, htm⟩ := hps_ep_spec hc e raw sp ra hsp8 hspLo hspHi v0 hv0pc
              ((hreg_u2_v0 .x2 (by decide)).trans hu2sp) hv0_ra
              (by rw [hv0, MachineState.getReg_setPC, he2]; exact hv10)
              (by rw [hv0, MachineState.getReg_setPC, he2]; exact hv11)
              (by rw [hv0, MachineState.getReg_setPC, he2]; exact hv12)
            exact ⟨t, 4, 4, le_rfl, Steps.of_eq (hstJ2.trans hstE) rfl rfl, h1, hspT, h2, h3, h4,
              fun r hr => (htr r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl; exact List.mem_cons_of_mem _ (by decide); exact List.mem_cons_self))).trans (hreg_u2_v0 r (fun h => hr (List.mem_cons_of_mem _ h))),
              fun a ha => (htm a).trans (hmem_u2_v0 a ha),
              by simp only [ExecCost.add, hpsBrSym.res]; omega,
              by simp only [ExecCost.add, hpsBrSym.res]; omega,
              by simp only [ExecCost.add], by simp only [ExecCost.add]⟩))
    refine hbindR.conseq (by decide) ?_
    rintro t raw c ⟨u5, x, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
      ⟨h1, hspT, h2, h3, h4, hr, hm, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    exact ⟨h1, hspT, h2, h3, h4, hr, hm,
      by simp only [ExecCost.add, hpsMidSym.res]; omega,
      by simp only [ExecCost.add, hpsMidSym.res, he2]; omega,
      by simp only [ExecCost.add, hblk2, he2],
      by simp only [ExecCost.add, hcal2, he2]⟩

theorem htPadSubtree_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128) (layer tree h idx : Nat)
    (hly : layer < 4) (hh : h < 8) (hbase : idx * 2 ^ (h + 1) < 4096) (hidx : idx < 4096)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = baseHnm + 0x438#64)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 layer)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 h)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 idx)
    (hsk : SkSeedInMem s skSeed) :
    let e := htNodeExtra layer h
    SimRun image s (htPadSubtreeM skSeed layer tree h idx) 130
      (fun t raw c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf e raw) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf e raw) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e raw)) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (hpsRange sp) s t ∧
        c.steps ≤ 130 ∧
        c.cycles ≤ 135 + (2 + e) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 2 + e ∧
        c.calls = 2 + e) := by
  intro e
  unfold htPadSubtreeM
  have h1 := hps_prf_spec hc skSeed layer tree h idx hly hh hbase hidx sp hsp8 hspLo hspHi s hpc hsp ha0 ha1 ha2 ha3 hsk
  have hbind := h1.bind (ideal₂ := fun prf =>
      htNodeHashM layer tree idx h (seedNode (prf.extractLsb' 0 128)) (seedNode (prf.extractLsb' 128 128))) (m₂ := 99)
    (fun u2 prf _ hu2 _ => by
      obtain ⟨h2pc, h2sp, h2_12, h2t3, h2t4, h2t5, h2t6, h2ra, hwo0, hwo8, hwo16, hwo24, _, _, _⟩ := hu2
      exact hps_node_spec hc layer tree h idx prf hly hh hidx sp (s.getReg .x1) hsp8 hspLo hspHi u2
        h2pc h2sp h2_12 h2t3 h2t4 h2t5 h2t6 h2ra hwo0 hwo8 hwo16 hwo24)
  refine hbind.conseq (by decide) ?_
  rintro t raw c ⟨u2, prf, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, hreg1, hmem1, rfl⟩, _,
    ⟨h1pc, hspT, h10, h11, h12, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
  refine ⟨h1pc, h10, h11, h12, fun r hr => ?_, fun a ha => ?_,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add, e, Nat.add_mul, Nat.one_mul] at hcyc2 ⊢; omega,
    by simp only [ExecCost.add, hblk2]; omega,
    by simp only [ExecCost.add, hcal2]; omega⟩
  · by_cases hr2 : r = .x2
    · subst hr2; rw [hspT, hsp]
    · rw [hreg2 r (by simp [hr2, hr]), hreg1 r (by simp [hr2, hr])]
  · have hB := ha (0x1000, 0x1060) (by simp [hpsRange])
    rw [hmem2 a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact hB), hmem1 a ha]

end ShrincsGolfCandidate.M167_2832.Machine.HtPadSubtreeProof
