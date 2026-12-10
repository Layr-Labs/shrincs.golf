import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.Hash

/-! # `run_fold`, `fold_go`, `fold_buf`, `fold_ok`: proofs of the statements in `FoldSpec.lean`, for any image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldK foldA foldM FoldOK midOrder midRank)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_run_chain
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Blocks -/

private def rfHead : List (BitVec 32) := CODE_run_fold.take 5
private def rfHeadKg : List (BitVec 32) := [0x01c6d293#32, 0x00c6d313#32, 0x00137313#32, 0x01230393#32, 0xae72e2e3#32]
private def rfSel : List (BitVec 32) := (CODE_run_fold.drop 5).take 1
private def rfIni : List (BitVec 32) := (CODE_run_fold.drop 6).take 5
private def rfPair : List (BitVec 32) := (CODE_run_fold.drop 11).take 17
private def rfBeq : List (BitVec 32) := (CODE_run_fold.drop 28).take 1
private def rfSet : List (BitVec 32) := (CODE_run_fold.drop 29).take 21
private def rfPix0 : List (BitVec 32) := (CODE_run_fold.drop 50).take 4
private def rfPix1 : List (BitVec 32) := (CODE_run_fold.drop 54).take 2
private def rfPix1b : List (BitVec 32) := (CODE_run_fold.drop 56).take 3
private def rfPix2a : List (BitVec 32) := (CODE_run_fold.drop 59).take 7
private def rfPix2p : List (BitVec 32) := (CODE_run_fold.drop 66).take 2
private def rfPix2m : List (BitVec 32) := (CODE_run_fold.drop 68).take 1
private def rfAddr : List (BitVec 32) := (CODE_run_fold.drop 69).take 5
private def rfPre : List (BitVec 32) := (CODE_run_fold.drop 74).take 8
private def rfPost : List (BitVec 32) := (CODE_run_fold.drop 83).take 12
private def rfReload : List (BitVec 32) := (CODE_run_fold.drop 95).take 1
private def rfEnd : List (BitVec 32) := (CODE_run_fold.drop 96).take 2
private def rfFin : List (BitVec 32) := (CODE_run_fold.drop 98).take 3

shrincs_block rfHeadS := symRun {} rfHead 0x1000#64 8
shrincs_block rfHeadKgS := symRun {} rfHeadKg 0x1000#64 8
shrincs_block rfSelS := symRun {} rfSel 0x1000#64 4
shrincs_block rfIniS := symRun {} rfIni 0x1000#64 8
shrincs_block rfPairS := symRun { noAlias := true } rfPair 0x1000#64 20
shrincs_block rfBeqS := symRun {} rfBeq 0x1000#64 4
shrincs_block rfSetS := symRun {} rfSet 0x1000#64 28
shrincs_block rfPix0S := symRun {} rfPix0 0x1000#64 8
shrincs_block rfPix1S := symRun {} rfPix1 0x1000#64 4
shrincs_block rfPix1bS := symRun {} rfPix1b 0x1000#64 6
shrincs_block rfPix2aS := symRun {} rfPix2a 0x1000#64 10
shrincs_block rfPix2pS := symRun {} rfPix2p 0x1000#64 4
shrincs_block rfPix2mS := symRun {} rfPix2m 0x1000#64 4
shrincs_block rfAddrS := symRun {} rfAddr 0x1000#64 8
shrincs_block rfPreS := symRun {} rfPre 0x1000#64 12
shrincs_block rfPostS := symRun {} rfPost 0x1000#64 16
shrincs_block rfReloadS := symRun {} rfReload 0x1000#64 4
shrincs_block rfEndS := symRun {} rfEnd 0x1000#64 4
shrincs_block rfFinS := symRun {} rfFin 0x1000#64 6

private def fbBody : List (BitVec 32) := CODE_fold_buf.take 5
shrincs_block fbS := symRun {} fbBody 0x1000#64 10

private def foB0 : List (BitVec 32) := CODE_fold_ok.take 10
private def foB1 : List (BitVec 32) := (CODE_fold_ok.drop 10).take 7
private def foB2 : List (BitVec 32) := (CODE_fold_ok.drop 17).take 5
private def foNo : List (BitVec 32) := (CODE_fold_ok.drop 22).take 1
shrincs_block foB0S := symRun {} foB0 0x1000#64 16
shrincs_block foB1S := symRun {} foB1 0x1000#64 10
shrincs_block foB2S := symRun {} foB2 0x1000#64 8
shrincs_block foNoS := symRun {} foNo 0x1000#64 4

/-! ### `jal x0` step, `fold_go`, `fold_buf` -/

private theorem jal0_step {image : Image} {b tgt : Word} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt image b [w]) (hd : decodeInstruction w = some (.base (.JAL .x0 off))) (ht : b + signExtend21 off = tgt)
    (s : MachineState) (hpc : s.pc = b) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = tgt ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; simp), hd]
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := rfl
  refine ⟨_, Steps.of_eq (Steps.step hf hs (Steps.refl _)) rfl rfl, ?_, fun r => MachineState.getReg_setPC .., fun a => MachineState.getMem_setPC ..⟩
  change s.pc + signExtend21 off = tgt
  rw [hpc, ht]

theorem foldGo_of {image : Image} {b rc : Word} (h : FoldAt image b rc) : FoldGo image b rc := by
  intro s hpc
  obtain ⟨w, off, hc, hd, hrc⟩ := h.go
  exact jal0_step hc hd hrc s hpc

theorem foldBuf_of {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_buf) : FoldBuf image b := by
  intro s L hpc hgp h3 h22 h10
  have hst := symRun_reloc fbS (by rfl) (show CodeAt image b fbBody by simpa [fbBody] using CodeAt.sub hc 0 5 (by decide)) s hpc (by simp [Result.obligs, fbS.res, Oblig.all])
  set u := fbS.res.st.toState s (fbS.res.pc.eval s + (b - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 5) := by
    simp only [hu, SymState.toState_pc, fbS.res, E.eval]; exact bv_reloc_eq b _ _ rfl
  have hreg : RegsPreserved [.x5, .x6, .x10, .x24] s u := SymState.regsPreserved rfl s _
  refine ⟨_, Steps.of_eq (hst.trans (Steps.of_ret hc 5 rfl u hupc)) rfl rfl, ?_, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbS.res, RegFile.get, E.eval, BinOp.eval, h10, hgp]
    interval_cases L <;> decide
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbS.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> rfl
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hreg r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

/-! ### `fold_ok` -/

private theorem foNat (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 18 ∧ foldM l = 9 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 19 ∧ foldM l = 10 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

/-- Exact closed form for `midout_1blk` `FoldOK` (`m = 9` and `m = 10`). -/
private theorem foldOK_iff (l : Nat) (ds : List Nat) (hl : l < 4) :
    FoldOK l ds ↔
      foldM l ≤ ds.getD (foldA l) 0 + ds.getD (foldA l + 1) 0 ∨
        (foldM l / 2 ≤ ds.getD (foldA l) 0 + (ds.getD (foldA l + 2) 0 + (1 - foldM l % 2)) / 2 ∧
         foldM l - foldM l / 2 ≤ ds.getD (foldA l + 1) 0 + (ds.getD (foldA l + 2) 0 + foldM l % 2) / 2) := by
  have hN := foNat l hl
  unfold FoldOK
  generalize ds.getD (foldA l) 0 = d0
  generalize ds.getD (foldA l + 1) 0 = d1
  generalize ds.getD (foldA l + 2) 0 = d2
  rcases hN with ⟨-, -, hm, -, -⟩ | ⟨-, -, hm, -, -⟩ <;> rw [hm]
  · constructor
    · intro h
      by_cases hsum : 9 ≤ d0 + d1
      · exact Or.inl hsum
      · right
        constructor
        · by_contra hL
          have := h d0 (by omega)
          unfold midRank at this; dsimp only at this; split_ifs at this <;> omega
        · by_contra hR
          have := h (8 - d1) (by omega)
          unfold midRank at this; dsimp only at this; split_ifs at this <;> omega
    · intro h p hp
      interval_cases p <;> unfold midRank <;> dsimp only <;> split_ifs <;> omega
  · constructor
    · intro h
      by_cases hsum : 10 ≤ d0 + d1
      · exact Or.inl hsum
      · right
        constructor
        · by_contra hL
          have := h d0 (by omega)
          unfold midRank at this; dsimp only at this; split_ifs at this <;> omega
        · by_contra hR
          have := h (9 - d1) (by omega)
          unfold midRank at this; dsimp only at this; split_ifs at this <;> omega
    · intro h p hp
      have h' : 10 ≤ d0 + d1 ∨ (5 ≤ d0 + (d2 + 1) / 2 ∧ 5 ≤ d1 + d2 / 2) := by simpa using h
      interval_cases p <;>
        simp only [show midRank 10 0 = 8 from rfl, show midRank 10 1 = 6 from rfl,
          show midRank 10 2 = 4 from rfl, show midRank 10 3 = 2 from rfl,
          show midRank 10 4 = 0 from rfl, show midRank 10 5 = 1 from rfl,
          show midRank 10 6 = 3 from rfl, show midRank 10 7 = 5 from rfl,
          show midRank 10 8 = 7 from rfl, show midRank 10 9 = 9 from rfl] <;>
        omega

private theorem bv_shr1_ofNat {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow, pow_one,
    bv_ofNat_toNat_of_lt (by omega)]

private theorem foldOk_direct {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) :
    ∀ (s : MachineState) (l : Nat) (ds : List Nat), s.pc = b → s.getReg .x3 = 0x1000#64 → l < 4 → s.getReg .x10 = BitVec.ofNat 64 (htL l) → WDigs s ds (htL l) → (∀ c < htL l, ds.getD c 0 < 2 ^ 62) →
      ∃ t k, k ≤ 25 ∧ Steps image s k k t ∧ (t.getReg .x10 = if FoldOK l ds then 3#64 else 0#64) ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro s l ds hpc hgp hl h10 hw hds
  have hN := foNat l hl
  set d0 := ds.getD (foldA l) 0
  set d1 := ds.getD (foldA l + 1) 0
  set d2 := ds.getD (foldA l + 2) 0
  have hd0 : d0 < 2 ^ 62 := hds (foldA l) (by omega)
  have hd1 : d1 < 2 ^ 62 := hds (foldA l + 1) (by omega)
  have hd2 : d2 < 2 ^ 62 := hds (foldA l + 2) (by omega)
  have a0 : (BitVec.ofNat 64 (htL l) <<< ((3#64 : Word).toNat % 64)) + 0x1000#64 + 584#64 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * foldA l) := by
    clear * - hl; interval_cases l <;> decide
  have a1 : (BitVec.ofNat 64 (htL l) <<< ((3#64 : Word).toNat % 64)) + 0x1000#64 + 592#64 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (foldA l + 1)) := by
    clear * - hl; interval_cases l <;> decide
  have a2 : (BitVec.ofNat 64 (htL l) <<< ((3#64 : Word).toNat % 64)) + 0x1000#64 + 600#64 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (foldA l + 2)) := by
    clear * - hl; interval_cases l <;> decide
  have hm0 : s.getMem ((BitVec.ofNat 64 (htL l) <<< ((3#64 : Word).toNat % 64)) + 0x1000#64 + 584#64) = BitVec.ofNat 64 d0 := by
    rw [a0]; exact hw (foldA l) (by omega)
  have hm1 : s.getMem ((BitVec.ofNat 64 (htL l) <<< ((3#64 : Word).toNat % 64)) + 0x1000#64 + 592#64) = BitVec.ofNat 64 d1 := by
    rw [a1]; exact hw (foldA l + 1) (by omega)
  have hm2 : s.getMem ((BitVec.ofNat 64 (htL l) <<< ((3#64 : Word).toNat % 64)) + 0x1000#64 + 600#64) = BitVec.ofNat 64 d2 := by
    rw [a2]; exact hw (foldA l + 2) (by omega)
  have hM : ((BitVec.ofNat 64 (htL l) + 0xfffffffffffffffe#64) >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (foldM l) := by
    clear * - hl; interval_cases l <;> decide
  have hst0 := symRun_reloc foB0S (by rfl) (show CodeAt image b foB0 by simpa [foB0] using CodeAt.sub hc 0 10 (by decide)) s hpc (by
    simp only [Result.obligs, foB0S.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h10, hgp]
    clear * - hl; interval_cases l <;> decide)
  set u := foB0S.res.st.toState s (foB0S.res.pc.eval s + (b - 0x1000#64)) with hu
  have hur : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (foldM l) := by
    simp only [hu, SymState.toState_getReg, foB0S.res, RegFile.get, E.eval, BinOp.eval, h10]; exact hM
  have u7 : u.getReg .x7 = BitVec.ofNat 64 d0 := by
    simp only [hu, SymState.toState_getReg, foB0S.res, RegFile.get, E.eval, BinOp.eval, h10, hgp]; exact hm0
  have u28 : u.getReg .x28 = BitVec.ofNat 64 d1 := by
    simp only [hu, SymState.toState_getReg, foB0S.res, RegFile.get, E.eval, BinOp.eval, h10, hgp]; exact hm1
  have u29 : u.getReg .x29 = BitVec.ofNat 64 d2 := by
    simp only [hu, SymState.toState_getReg, foB0S.res, RegFile.get, E.eval, BinOp.eval, h10, hgp]; exact hm2
  have u10 : u.getReg .x10 = 3#64 := rfl
  have hsum_cmp : (!BitVec.ult (BitVec.ofNat 64 d0 + BitVec.ofNat 64 d1) (BitVec.ofNat 64 (foldM l))) = decide (foldM l ≤ d0 + d1) := by
    rw [← BitVec.ofNat_add, BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h : foldM l ≤ d0 + d1 <;> simp [h, Nat.not_lt.mpr, Nat.not_le.mpr] <;> omega
  by_cases hsum : foldM l ≤ d0 + d1
  · have hupc : u.pc = b + BitVec.ofNat 64 (4 * 23) := by
      simp only [hu, SymState.toState_pc, foB0S.res, E.eval, BinOp.eval, CmpOp.eval, h10, hgp, hm0, hm1, hM, hsum_cmp, decide_eq_true hsum, ↓reduceIte]
      exact bv_reloc_eq b _ _ rfl
    refine ⟨_, 11, by omega, Steps.of_eq (hst0.trans (Steps.of_ret hc 23 rfl u hupc)) rfl rfl, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
    · rw [MachineState.getReg_setPC, u10, if_pos ((foldOK_iff l ds hl).mpr (Or.inl hsum))]
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [hur .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact (hur.mono (by decide)) r hr
    · rw [MachineState.getMem_setPC]; exact hum a
  · have hupc : u.pc = b + BitVec.ofNat 64 (4 * 10) := by
      simp only [hu, SymState.toState_pc, foB0S.res, E.eval, BinOp.eval, CmpOp.eval, h10, hgp, hm0, hm1, hM, hsum_cmp, decide_eq_false hsum]
      rw [if_neg Bool.false_ne_true]; exact bv_reloc_eq b _ _ rfl
    have hst1 := symRun_reloc foB1S (by rfl) (show CodeAt image _ foB1 by simpa [foB1] using CodeAt.sub hc 10 7 (by decide)) u hupc (by simp [Result.obligs, foB1S.res, Oblig.all])
    set v := foB1S.res.st.toState u (foB1S.res.pc.eval u + ((b + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hv
    have hvr : RegsPreserved [.x5, .x30, .x31] u v := SymState.regsPreserved rfl u _
    have hvm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    have hodd : (BitVec.ofNat 64 (foldM l) &&& 1#64 : Word) = BitVec.ofNat 64 (foldM l % 2) := by
      clear * - hl; interval_cases l <;> decide
    have heven : ((BitVec.ofNat 64 (foldM l) &&& 1#64) ^^^ 1#64 : Word) = BitVec.ofNat 64 (1 - foldM l % 2) := by
      clear * - hl; interval_cases l <;> decide
    have hhalf : (BitVec.ofNat 64 (foldM l) >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (foldM l / 2) := by
      clear * - hl; interval_cases l <;> decide
    have hlhs1 : BitVec.ofNat 64 d0 + (BitVec.ofNat 64 d2 + BitVec.ofNat 64 (1 - foldM l % 2)) >>> ((1#64 : Word).toNat % 64) =
        BitVec.ofNat 64 (d0 + (d2 + (1 - foldM l % 2)) / 2) := by
      rw [← BitVec.ofNat_add, bv_shr1_ofNat (by omega), ← BitVec.ofNat_add]
    have hcmp1 : BitVec.ult (BitVec.ofNat 64 (d0 + (d2 + (1 - foldM l % 2)) / 2)) (BitVec.ofNat 64 (foldM l / 2)) =
        decide (d0 + (d2 + (1 - foldM l % 2)) / 2 < foldM l / 2) := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hL : d0 + (d2 + (1 - foldM l % 2)) / 2 < foldM l / 2
    · have hvpc : v.pc = b + BitVec.ofNat 64 (4 * 22) := by
        simp only [hv, SymState.toState_pc, foB1S.res, E.eval, BinOp.eval, CmpOp.eval, u6, u7, u29, heven, hhalf, hlhs1, hcmp1, decide_eq_true hL, ↓reduceIte]
        exact bv_reloc_off b _ _ _ rfl
      have hstN := symRun_reloc foNoS (by rfl) (show CodeAt image _ foNo by simpa [foNo] using CodeAt.sub hc 22 1 (by decide)) v hvpc (by simp [Result.obligs, foNoS.res, Oblig.all])
      set w := foNoS.res.st.toState v (foNoS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hw_st
      have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 23) := by
        simp only [hw_st, SymState.toState_pc, foNoS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
      have hwr : RegsPreserved [.x10] v w := SymState.regsPreserved rfl v _
      have hwm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
      have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31] s w :=
        (hur.trans hvr (by decide) (by decide)).trans hwr (fun _ h => h) (by decide)
      refine ⟨_, 19, by omega, Steps.of_eq (((hst0.trans hst1).trans hstN).trans (Steps.of_ret hc 23 rfl w hwpc)) rfl rfl, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
      · rw [MachineState.getReg_setPC, if_neg (by rw [foldOK_iff l ds hl]; omega)]
        simp only [hw_st, SymState.toState_getReg, foNoS.res, RegFile.get, E.eval]
      · change w.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)]
      · rw [MachineState.getReg_setPC]; exact hall r hr
      · rw [MachineState.getMem_setPC, hwm, hvm, hum]
    · have hvpc : v.pc = b + BitVec.ofNat 64 (4 * 17) := by
        simp only [hv, SymState.toState_pc, foB1S.res, E.eval, BinOp.eval, CmpOp.eval, u6, u7, u29, heven, hhalf, hlhs1, hcmp1, decide_eq_false hL]
        rw [if_neg Bool.false_ne_true]; exact bv_reloc_off b _ _ _ rfl
      have v5 : v.getReg .x5 = BitVec.ofNat 64 (foldM l % 2) := by
        simp only [hv, SymState.toState_getReg, foB1S.res, RegFile.get, E.eval, BinOp.eval, u6]; exact hodd
      have v6 : v.getReg .x6 = BitVec.ofNat 64 (foldM l) := by rw [hvr .x6 (by decide), u6]
      have v28 : v.getReg .x28 = BitVec.ofNat 64 d1 := by rw [hvr .x28 (by decide), u28]
      have v29 : v.getReg .x29 = BitVec.ofNat 64 d2 := by rw [hvr .x29 (by decide), u29]
      have v30 : v.getReg .x30 = BitVec.ofNat 64 (foldM l / 2) := by
        simp only [hv, SymState.toState_getReg, foB1S.res, RegFile.get, E.eval, BinOp.eval, u6]; exact hhalf
      have v10 : v.getReg .x10 = 3#64 := by rw [hvr .x10 (by decide), u10]
      have hst2 := symRun_reloc foB2S (by rfl) (show CodeAt image _ foB2 by simpa [foB2] using CodeAt.sub hc 17 5 (by decide)) v hvpc (by simp [Result.obligs, foB2S.res, Oblig.all])
      set w := foB2S.res.st.toState v (foB2S.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hw_st
      have hwr : RegsPreserved [.x30, .x31] v w := SymState.regsPreserved rfl v _
      have hwm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
      have hsub : (BitVec.ofNat 64 (foldM l) - BitVec.ofNat 64 (foldM l / 2) : Word) = BitVec.ofNat 64 (foldM l - foldM l / 2) := by
        clear * - hl; interval_cases l <;> decide
      have hlhs2 : BitVec.ofNat 64 d1 + (BitVec.ofNat 64 d2 + BitVec.ofNat 64 (foldM l % 2)) >>> ((1#64 : Word).toNat % 64) =
          BitVec.ofNat 64 (d1 + (d2 + foldM l % 2) / 2) := by
        rw [← BitVec.ofNat_add, bv_shr1_ofNat (by omega), ← BitVec.ofNat_add]
      have hcmp2 : (!BitVec.ult (BitVec.ofNat 64 (d1 + (d2 + foldM l % 2) / 2)) (BitVec.ofNat 64 (foldM l - foldM l / 2))) =
          decide (foldM l - foldM l / 2 ≤ d1 + (d2 + foldM l % 2) / 2) := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
        by_cases h : foldM l - foldM l / 2 ≤ d1 + (d2 + foldM l % 2) / 2 <;> simp [h, Nat.not_lt.mpr, Nat.not_le.mpr] <;> omega
      have hsw : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31] s w :=
        (hur.trans hvr (by decide) (by decide)).trans hwr (fun _ h => h) (by decide)
      by_cases hR : foldM l - foldM l / 2 ≤ d1 + (d2 + foldM l % 2) / 2
      · have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 23) := by
          simp only [hw_st, SymState.toState_pc, foB2S.res, E.eval, BinOp.eval, CmpOp.eval, v5, v6, v28, v29, v30, hsub, hlhs2, hcmp2, decide_eq_true hR, ↓reduceIte]
          exact bv_reloc_off b _ _ _ rfl
        refine ⟨_, 23, by omega, Steps.of_eq (((hst0.trans hst1).trans hst2).trans (Steps.of_ret hc 23 rfl w hwpc)) rfl rfl, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
        · rw [MachineState.getReg_setPC, hwr .x10 (by decide), v10, if_pos ((foldOK_iff l ds hl).mpr (Or.inr ⟨by omega, hR⟩))]
        · change w.getReg .x1 &&& ~~~1#64 = _; rw [hsw .x1 (by decide)]
        · rw [MachineState.getReg_setPC]; exact hsw r hr
        · rw [MachineState.getMem_setPC, hwm, hvm, hum]
      · have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 22) := by
          simp only [hw_st, SymState.toState_pc, foB2S.res, E.eval, BinOp.eval, CmpOp.eval, v5, v6, v28, v29, v30, hsub, hlhs2, hcmp2, decide_eq_false hR]
          rw [if_neg Bool.false_ne_true]; exact bv_reloc_off b _ _ _ rfl
        have hstN := symRun_reloc foNoS (by rfl) (show CodeAt image _ foNo by simpa [foNo] using CodeAt.sub hc 22 1 (by decide)) w hwpc (by simp [Result.obligs, foNoS.res, Oblig.all])
        set z := foNoS.res.st.toState w (foNoS.res.pc.eval w + ((b + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hz
        have hzpc : z.pc = b + BitVec.ofNat 64 (4 * 23) := by
          simp only [hz, SymState.toState_pc, foNoS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
        have hzr : RegsPreserved [.x10] w z := SymState.regsPreserved rfl w _
        have hzm : ∀ a, z.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
        have hall : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31] s z :=
          hsw.trans hzr (fun _ h => h) (by decide)
        refine ⟨_, 24, by omega, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hstN).trans (Steps.of_ret hc 23 rfl z hzpc)) rfl rfl, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
        · rw [MachineState.getReg_setPC, if_neg (by rw [foldOK_iff l ds hl]; omega)]
          simp only [hz, SymState.toState_getReg, foNoS.res, RegFile.get, E.eval]
        · change z.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)]
        · rw [MachineState.getReg_setPC]; exact hall r hr
        · rw [MachineState.getMem_setPC, hzm, hwm, hvm, hum]

theorem foldOk_of {image : Image} {b : Word} (hc : CodeAt image b CODE_fold_ok) : FoldOk image b := by
  intro s l ds hpc hgp hl h10 hw hds
  obtain ⟨t, k, hk, hst, hres, htpc, hreg, hmem⟩ := foldOk_direct hc s l ds hpc hgp hl h10 hw hds
  exact ⟨t, k, by omega, hst, hres, htpc, hreg, hmem⟩

theorem foldOk_jump {image : Image} {b b' : Word} {w : BitVec 32} {off : BitVec 21}
    (hj : CodeAt image b [w]) (hd : decodeInstruction w = some (.base (.JAL .x0 off))) (ht : b + signExtend21 off = b')
    (hc : CodeAt image b' CODE_fold_ok) : FoldOk image b := by
  intro s l ds hpc hgp hl h10 hw hds
  obtain ⟨u, hst0, hupc, hur, hum⟩ := jal0_step hj hd ht s hpc
  obtain ⟨t, k, hk, hst, hres, htpc, hreg, hmem⟩ := foldOk_direct hc u l ds hupc (by rw [hur, hgp]) hl (by rw [hur, h10]) (fun c hc' => by rw [hum]; exact hw c hc') hds
  exact ⟨t, 1 + k, by omega, hst0.trans hst, hres, by rw [htpc, hur], fun r hr => (hreg r hr).trans (hur r), fun a => (hmem a).trans (hum a)⟩

/-! ### The pair blocks -/

/-- One pair block. -/
private def PB (s : MachineState) (tree : Nat) (es : List Node) (p : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

private theorem PB.frame {s t : MachineState} {tree : Nat} {es : List Node} {p : Nat} (h : PB s tree es p)
    (hm : ∀ d, d = 0 ∨ d = 16 ∨ d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64 → t.getMem (BitVec.ofNat 64 (pairA p + d)) = s.getMem (BitVec.ofNat 64 (pairA p + d))) : PB t tree es p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hm 0 (by omega)).trans h0, (hm 16 (by omega)).trans h1, (hm 40 (by omega)).trans h2, (hm 48 (by omega)).trans h3, (hm 56 (by omega)).trans h4, (hm 64 (by omega)).trans h5⟩

private theorem hiMask_bit (es : List Node) (i : Nat) : hiMaskOf es / 2 ^ i % 2 = nodeHiBit (es.getD i 0) := by
  by_cases h : i < es.length
  · rw [hiMaskOf_bit es h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

private theorem hiMask_pair (es : List Node) (p : Nat) : hiMaskOf es / 4 ^ p % 4 = nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2 := by
  have h0 := hiMask_bit es (2 * p)
  have h1 := hiMask_bit es (2 * p + 1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
  rw [show (4 : Nat) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
  simp only [pairOf]; omega

private theorem pair_bits {m : Nat} (hm : m < 2 ^ 64) : ((BitVec.ofNat 64 m &&& 3#64) <<< 41 : Word) = BitVec.ofNat 64 (m % 4 * 2 ^ 41) := by
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 64 m &&& 3#64).toNat = m % 4 := by
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hm]; exact Nat.and_two_pow_sub_one_eq_mod m 2
  rw [BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

/-- Words 5..101 of `CODE_run_fold` at `b + 4 * k` (shared between `CODE_run_fold` and `CODE_KG_run_fold`). -/
def RunFoldTail (image : Image) (b : Word) : Prop :=
  ∀ (k len : Nat), 5 ≤ k → k + len ≤ 102 → CodeAt image (b + BitVec.ofNat 64 (4 * k)) ((CODE_run_fold.drop k).take len)

theorem RunFoldTail.of_code {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) : RunFoldTail image b :=
  fun k len _ h => CodeAt.sub hc k len h

theorem RunFoldTail.ret {image : Image} {b : Word} (hc : RunFoldTail image b) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 101)) :
    Steps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) :=
  Steps.of_ret (hc 101 1 (by decide) (by decide)) 0 rfl s (by rw [hpc, Nat.mul_zero, BitVec.add_zero])

private theorem pair_step {image : Image} {b : Word} (hc : RunFoldTail image b) (tree : Nat) (es : List Node) (hes : es.length < 64) (p k : Nat) (hp : p < 10) (hk : k < 10) (s : MachineState)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 11)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (pairA p)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (k + 1)) (h30 : s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p)) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (hm : ∀ i, i = 2 * p ∨ i = 2 * p + 1 → s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) :
    ∃ t, Steps image s 17 17 t ∧ PB t tree es p ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, pairA p + 72)] s t ∧
      t.getReg .x7 = BitVec.ofNat 64 (pairA (p + 1)) ∧ t.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * (p + 1)) ∧ t.getReg .x29 = BitVec.ofNat 64 k ∧
      t.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ (p + 1)) ∧ t.pc = b + BitVec.ofNat 64 (4 * if k = 0 then 28 else 11) := by
  have hH : hiMaskOf es / 4 ^ p < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hst := symRun_reloc rfPairS (by rfl) (show CodeAt image _ rfPair by simpa [rfPair] using hc 11 17 (by decide) (by decide)) s hpc (by
    simp only [Result.obligs, rfPairS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7, h28, pairA]
    interval_cases p <;> decide)
  have hdec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := bv_add_neg_one (by omega)
  have m0 := hm (2 * p) (by omega)
  have m1 := hm (2 * p + 1) (by omega)
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := hiMask_pair es p
    have e0 := pair_bits hH
    rw [hb] at e0
    simp only [PB, pairOf] at e0 ⊢
    generalize es.getD (2 * p) 0 = A at *
    generalize es.getD (2 * p + 1) 0 = B at *
    generalize hiMaskOf es / 4 ^ p = H at *
    simp only [SymState.toState_getMem, rfPairS.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28, h30, h14]
    interval_cases p <;> simp [pairA] at m0 m1 e0 ⊢ <;> simp_all
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [rfPairS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    simp only [pairA] at h0 h7
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rintro rfl; simp only [Addr.eval, E.eval, h7, BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega)
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h7, pairA]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h28]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h29]; exact hdec
  · simp only [SymState.toState_getReg, rfPairS.res, RegFile.get, E.eval, BinOp.eval, h30]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 _) >>> 2).toNat = _
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hH, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ p)) (by positivity)) hH)]
  · simp only [SymState.toState_pc, rfPairS.res, E.eval, BinOp.eval, h29, hdec, CmpOp.eval]
    interval_cases k <;> exact bv_reloc_off b _ _ _ rfl

private theorem pair_loop {image : Image} {b : Word} (hc : RunFoldTail image b) (tree M : Nat) (es : List Node) (hes : es.length < 64) (hM : M ≤ 10) :
    ∀ (k p : Nat) (s : MachineState), p + (k + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 11) → s.getReg .x7 = BitVec.ofNat 64 (pairA p) → s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p) →
      s.getReg .x29 = BitVec.ofNat 64 (k + 1) → s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p) → s.getReg .x14 = BitVec.ofNat 64 tree →
      (∀ i < 2 * M, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) →
      ∃ t, Steps image s (17 * (k + 1)) (17 * (k + 1)) t ∧ (∀ q, p ≤ q → q < M → PB t tree es q) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, 0x3bd0)] s t ∧
        t.pc = b + BitVec.ofNat 64 (4 * 28) := by
  intro k
  induction k with
  | zero =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨t, hst, hpb, hr, hme, -, -, -, -, hpt⟩ := pair_step hc tree es hes p 0 (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    refine ⟨t, hst, fun q h1 h2 => by obtain rfl : q = p := by omega
                                      exact hpb, hr, hme.mono ?_, hpt⟩
    intro a ha rng hrng
    have h0 := ha _ (List.mem_singleton.2 rfl)
    rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega
  | succ k ih =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨u, hst, hpb, hr, hme, g7, g28, g29, g30, hpu⟩ := pair_step hc tree es hes p (k + 1) (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    rw [if_neg (by omega)] at hpu
    have hlow : ∀ i < 2 * M, ∀ d, d = 0x1610 ∨ d = 0x1618 → u.getMem (BitVec.ofNat 64 (d + 16 * i)) = s.getMem (BitVec.ofNat 64 (d + 16 * i)) := fun i hi d hd =>
      hme _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [pairA]; omega)
    obtain ⟨t, hst', hpb', hr', hme', hpt⟩ := ih (p + 1) u (by omega) hpu g7 g28 g29 g30 (by rw [hr .x14 (by decide), h14])
      (fun i hi => by rw [hlow i hi _ (Or.inl rfl), hlow i hi _ (Or.inr rfl)]; exact hm i hi)
    refine ⟨t, Steps.of_eq (hst.trans hst') (by ring) (by ring), fun q h1 h2 => ?_, hr.trans hr' (by decide) (by decide), ?_, hpt⟩
    · by_cases h : q = p
      · subst h
        exact hpb.frame fun d hd => hme' _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      · exact hpb' q (by omega) h2
    · refine (hme.mono ?_).trans (hme'.mono ?_) <;>
        (intro a ha rng hrng
         have h0 := ha _ (List.mem_singleton.2 rfl)
         rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega)

/-! ### The steps of an absorbing chain -/

private theorem fold_node (ans : BitVec 256) :
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (rv64_remu (ans.extractLsb' 128 64) 140#64 <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = rv64_remu (ans.extractLsb' 128 64) 140#64 >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)

private theorem fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

/-- Header of a step: the stored top bits of the pair, the top bit of the node, and the fixed part. -/
private theorem fold_hdr (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  rw [hm, fold_bits _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)

/-- Registers and pair blocks at the head of the loop (word 51), `n` steps before the end. -/
private structure LoopSt (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node) : Prop where
  h7 : s.getReg .x7 = 1#64 <<< 33
  h11 : s.getReg .x11 = 64#64
  h12 : s.getReg .x12 = ADDR_HOUT
  h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  h14 : s.getReg .x14 = 140#64
  h15 : 0 < n → s.getReg .x15 = BitVec.ofNat 64 ((htW l - 2 - st) % foldM l)
  h16 : s.getReg .x16 = BitVec.ofNat 64 n
  h17 : s.getReg .x17 = BitVec.ofNat 64 (4 * foldM l + (c - foldA l))
  node : NodeRegs s .x28 .x29 .x30 x
  blk : ∀ p < foldM l, PB s tree es p

/-- Registers that the loop changes. -/
private def lpClob : List Reg := [.x5, .x6, .x10, .x13, .x15, .x16, .x28, .x29, .x30, .x31]
/-- Memory that a chain changes. -/
private abbrev foldRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x3900, 0x3bd0)]

private theorem k_next {l st : Nat} (hl : l < 4) (h : st + 1 ≤ htW l - 2) :
    let k := (htW l - 2 - st) % foldM l
    (k = 0 → (htW l - 2 - (st + 1)) % foldM l = foldM l - 1) ∧
    (k ≠ 0 → (htW l - 2 - (st + 1)) % foldM l = k - 1) := by
  dsimp only
  rcases foNat l hl with ⟨-, -, h1, h2, -⟩ | ⟨-, -, h1, h2, -⟩ <;> rw [h2] at h <;> rw [h1, h2] <;> omega

private theorem x17_parts (l c : Nat) (hl : l < 4) (h1 : foldA l ≤ c) (h2 : c < htL l) :
    (BitVec.ofNat 64 (4 * foldM l + (c - foldA l)) &&& 3#64 : Word) = BitVec.ofNat 64 (c - foldA l) ∧
    (BitVec.ofNat 64 (4 * foldM l + (c - foldA l)) >>> ((2#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (foldM l) := by
  interval_cases l <;> (simp only [foldA, htL, foldK] at h1 h2; interval_cases c <;> decide)

private theorem midOrder_bv (m k : Nat) (hm : m = 9 ∨ m = 10) (hk : k < m) :
    let x5 : Word := (BitVec.ofNat 64 k ^^^ BitVec.ofNat 64 m) &&& 1#64
    let base : Word := (BitVec.ofNat 64 m + 0xffffffffffffffff#64) >>> ((1#64 : Word).toNat % 64)
    let off : Word := (BitVec.ofNat 64 k + 1#64) >>> ((1#64 : Word).toNat % 64)
    (if x5 == 0#64 then base - off else base + off) = BitVec.ofNat 64 (midOrder m k) := by
  rcases hm with rfl | rfl <;> interval_cases k <;> decide

/-- Words 51..69: compute pair index `foldIx l c st` into `x10`. -/
private theorem rf_pix {image : Image} {b : Word} (hc : RunFoldTail image b) (l c st : Nat) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 50))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 ((htW l - 2 - st) % foldM l))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (4 * foldM l + (c - foldA l))) :
    ∃ u k, k ≤ foldStep l c - 29 ∧ Steps image s k k u ∧ u.pc = b + BitVec.ofNat 64 (4 * 69) ∧
      u.getReg .x10 = BitVec.ofNat 64 (foldIx l c st) ∧ RegsPreserved [.x5, .x6, .x10, .x31] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have hN := foNat l hl
  have hm910 : foldM l = 9 ∨ foldM l = 10 := by omega
  have hxp := x17_parts l c hl hcA hcL
  set k := (htW l - 2 - st) % foldM l with hk_def
  have hk : k < foldM l := Nat.mod_lt _ (by omega)
  have hst0 := symRun_reloc rfPix0S (by rfl) (show CodeAt image _ rfPix0 by simpa [rfPix0] using hc 50 4 (by decide) (by decide)) s hpc (by simp [Result.obligs, rfPix0S.res, Oblig.all])
  set u0 := rfPix0S.res.st.toState s (rfPix0S.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 50)) - 0x1000#64)) with hu0
  have hr0 : RegsPreserved [.x5, .x6, .x10] s u0 := SymState.regsPreserved rfl s _
  have hm0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u0_5 : u0.getReg .x5 = BitVec.ofNat 64 (c - foldA l) := by
    simp only [hu0, SymState.toState_getReg, rfPix0S.res, RegFile.get, E.eval, BinOp.eval, h17]; exact hxp.1
  have u0_6 : u0.getReg .x6 = BitVec.ofNat 64 (foldM l) := by
    simp only [hu0, SymState.toState_getReg, rfPix0S.res, RegFile.get, E.eval, BinOp.eval, h17]; exact hxp.2
  have u0_10 : u0.getReg .x10 = BitVec.ofNat 64 k := by
    simp only [hu0, SymState.toState_getReg, rfPix0S.res, RegFile.get, E.eval, h15]
  by_cases hj0 : c = foldA l
  · have hpc0 : u0.pc = b + BitVec.ofNat 64 (4 * 69) := by
      simp only [hu0, SymState.toState_pc, rfPix0S.res, E.eval, BinOp.eval, CmpOp.eval, h17]
      rw [hxp.1, hj0, Nat.sub_self]
      simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_off b _ _ _ rfl
    refine ⟨u0, 4, by unfold foldStep; simp [hj0], hst0, hpc0, ?_, hr0.mono (by decide), hm0⟩
    rw [u0_10]; unfold foldIx; dsimp only; rw [if_pos hj0]
  · have hj0ne : (BitVec.ofNat 64 (c - foldA l) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
    have hpc0 : u0.pc = b + BitVec.ofNat 64 (4 * 54) := by
      simp only [hu0, SymState.toState_pc, rfPix0S.res, E.eval, BinOp.eval, CmpOp.eval, h17, hxp.1, hj0ne]
      rw [if_neg Bool.false_ne_true]; exact bv_reloc_off b _ _ _ rfl
    have hst1 := symRun_reloc rfPix1S (by rfl) (show CodeAt image _ rfPix1 by simpa [rfPix1] using hc 54 2 (by decide) (by decide)) u0 hpc0 (by simp [Result.obligs, rfPix1S.res, Oblig.all])
    set u1 := rfPix1S.res.st.toState u0 (rfPix1S.res.pc.eval u0 + ((b + BitVec.ofNat 64 (4 * 54)) - 0x1000#64)) with hu1
    have hr1 : RegsPreserved [.x31] u0 u1 := SymState.regsPreserved rfl u0 _
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
    by_cases hj1 : c = foldA l + 1
    · have hj1eq : c - foldA l = 1 := by omega
      have hpc1 : u1.pc = b + BitVec.ofNat 64 (4 * 56) := by
        simp only [hu1, SymState.toState_pc, rfPix1S.res, E.eval, CmpOp.eval, u0_5, hj1eq,
          show (BitVec.ofNat 64 1 != 1#64) = false from rfl]
        rw [if_neg Bool.false_ne_true]; exact bv_reloc_off b _ _ _ rfl
      have hst1b := symRun_reloc rfPix1bS (by rfl) (show CodeAt image _ rfPix1b by simpa [rfPix1b] using hc 56 3 (by decide) (by decide)) u1 hpc1 (by simp [Result.obligs, rfPix1bS.res, Oblig.all])
      set u2 := rfPix1bS.res.st.toState u1 (rfPix1bS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 56)) - 0x1000#64)) with hu2
      have hr1b : RegsPreserved [.x10] u1 u2 := SymState.regsPreserved rfl u1 _
      have hm1b : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
      have hpc2 : u2.pc = b + BitVec.ofNat 64 (4 * 69) := by
        simp only [hu2, SymState.toState_pc, rfPix1bS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
      refine ⟨u2, 9, by unfold foldStep; simp [hj0, hj1], Steps.of_eq ((hst0.trans hst1).trans hst1b) rfl rfl, hpc2, ?_,
        (hr0.trans hr1 (by decide) (by decide)).trans hr1b (fun _ h => h) (by decide), fun a => (hm1b a).trans ((hm1 a).trans (hm0 a))⟩
      simp only [hu2, SymState.toState_getReg, rfPix1bS.res, RegFile.get, E.eval, BinOp.eval, hr1 .x6 (by decide), hr1 .x15 (by decide), hr0 .x15 (by decide), u0_6, h15]
      unfold foldIx; dsimp only; rw [if_neg hj0, if_pos hj1, ← hk_def]
      rcases hm910 with hm | hm <;> (rw [hm] at hk ⊢; interval_cases k <;> decide)
    · have hj2 : c - foldA l = 2 := by omega
      have hpc1 : u1.pc = b + BitVec.ofNat 64 (4 * 59) := by
        simp only [hu1, SymState.toState_pc, rfPix1S.res, E.eval, CmpOp.eval, u0_5, hj2,
          show (BitVec.ofNat 64 2 != 1#64) = true from rfl, ↓reduceIte]
        exact bv_reloc_off b _ _ _ rfl
      have hst2a := symRun_reloc rfPix2aS (by rfl) (show CodeAt image _ rfPix2a by simpa [rfPix2a] using hc 59 7 (by decide) (by decide)) u1 hpc1 (by simp [Result.obligs, rfPix2aS.res, Oblig.all])
      set u2 := rfPix2aS.res.st.toState u1 (rfPix2aS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 59)) - 0x1000#64)) with hu2
      have hr2a : RegsPreserved [.x5, .x6, .x31] u1 u2 := SymState.regsPreserved rfl u1 _
      have hm2a : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
      have u1_6 : u1.getReg .x6 = BitVec.ofNat 64 (foldM l) := (hr1 .x6 (by decide)).trans u0_6
      have u1_15 : u1.getReg .x15 = BitVec.ofNat 64 k := ((hr1 .x15 (by decide)).trans (hr0 .x15 (by decide))).trans h15
      have u2_6 : u2.getReg .x6 = (BitVec.ofNat 64 (foldM l) + 0xffffffffffffffff#64) >>> ((1#64 : Word).toNat % 64) := by
        simp only [hu2, SymState.toState_getReg, rfPix2aS.res, RegFile.get, E.eval, BinOp.eval, u1_6]
      have u2_31 : u2.getReg .x31 = (BitVec.ofNat 64 k + 1#64) >>> ((1#64 : Word).toNat % 64) := by
        simp only [hu2, SymState.toState_getReg, rfPix2aS.res, RegFile.get, E.eval, BinOp.eval, u1_15]
      have hmid := midOrder_bv (foldM l) k hm910 hk
      dsimp only at hmid
      have hsu2 : RegsPreserved [.x5, .x6, .x10, .x31] s u2 :=
        (hr0.trans hr1 (by decide) (by decide)).trans hr2a (fun _ h => h) (by decide)
      by_cases hpar : ((BitVec.ofNat 64 k ^^^ BitVec.ofNat 64 (foldM l)) &&& 1#64) == 0#64
      · have hpc2 : u2.pc = b + BitVec.ofNat 64 (4 * 68) := by
          simp only [hu2, SymState.toState_pc, rfPix2aS.res, E.eval, BinOp.eval, CmpOp.eval, u1_6, u1_15, if_pos hpar]
          exact bv_reloc_off b _ _ _ rfl
        have hst2m := symRun_reloc rfPix2mS (by rfl) (show CodeAt image _ rfPix2m by simpa [rfPix2m] using hc 68 1 (by decide) (by decide)) u2 hpc2 (by simp [Result.obligs, rfPix2mS.res, Oblig.all])
        set u3 := rfPix2mS.res.st.toState u2 (rfPix2mS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 68)) - 0x1000#64)) with hu3
        have hr2m : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved rfl u2 _
        have hm2m : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
        have hpc3 : u3.pc = b + BitVec.ofNat 64 (4 * 69) := by
          simp only [hu3, SymState.toState_pc, rfPix2mS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
        refine ⟨u3, 14, by unfold foldStep; rw [if_neg hj0, if_neg hj1]; omega, Steps.of_eq (((hst0.trans hst1).trans hst2a).trans hst2m) rfl rfl, hpc3, ?_,
          hsu2.trans hr2m (fun _ h => h) (by decide), fun a => (hm2m a).trans ((hm2a a).trans ((hm1 a).trans (hm0 a)))⟩
        simp only [hu3, SymState.toState_getReg, rfPix2mS.res, RegFile.get, E.eval, BinOp.eval, u2_6, u2_31]
        unfold foldIx; dsimp only; rw [if_neg hj0, if_neg hj1, ← hk_def]
        rw [if_pos hpar] at hmid; exact hmid
      · have hpc2 : u2.pc = b + BitVec.ofNat 64 (4 * 66) := by
          simp only [hu2, SymState.toState_pc, rfPix2aS.res, E.eval, BinOp.eval, CmpOp.eval, u1_6, u1_15, if_neg hpar]
          exact bv_reloc_off b _ _ _ rfl
        have hst2p := symRun_reloc rfPix2pS (by rfl) (show CodeAt image _ rfPix2p by simpa [rfPix2p] using hc 66 2 (by decide) (by decide)) u2 hpc2 (by simp [Result.obligs, rfPix2pS.res, Oblig.all])
        set u3 := rfPix2pS.res.st.toState u2 (rfPix2pS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 66)) - 0x1000#64)) with hu3
        have hr2p : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved rfl u2 _
        have hm2p : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
        have hpc3 : u3.pc = b + BitVec.ofNat 64 (4 * 69) := by
          simp only [hu3, SymState.toState_pc, rfPix2pS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
        refine ⟨u3, 15, by unfold foldStep; simp [hj0, hj1], Steps.of_eq (((hst0.trans hst1).trans hst2a).trans hst2p) rfl rfl, hpc3, ?_,
          hsu2.trans hr2p (fun _ h => h) (by decide), fun a => (hm2p a).trans ((hm2a a).trans ((hm1 a).trans (hm0 a)))⟩
        simp only [hu3, SymState.toState_getReg, rfPix2pS.res, RegFile.get, E.eval, BinOp.eval, u2_6, u2_31]
        unfold foldIx; dsimp only; rw [if_neg hj0, if_neg hj1, ← hk_def]
        rw [if_neg hpar] at hmid; exact hmid

/-- After the hash call (word 84): next node, next header, next `k`. -/
private theorem fold_post {image : Image} {b : Word} (hc : RunFoldTail image b) (l tree lf c st n : Nat) (es : List Node) (ans : BitVec 256)
    (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 83)) (h7 : s.getReg .x7 = 1#64 <<< 33)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0) (h14 : s.getReg .x14 = 140#64)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 ((htW l - 2 - st) % foldM l)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (n + 1))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (4 * foldM l + (c - foldA l)))
    (hw0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64) (hw1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) (hw2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hblk : ∀ p < foldM l, PB s tree es p) :
    ∃ t k cy, k ≤ 15 ∧ cy ≤ 18 ∧ Steps image s k cy t ∧ LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 98 else 50) ∧
      RegsPreserved lpClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := foNat l hl
  set k0 := (htW l - 2 - st) % foldM l with hk0_def
  have hk0 : k0 < foldM l := Nat.mod_lt _ (by omega)
  have hst1 := symRun_reloc rfPostS (by rfl) (show CodeAt image _ rfPost by simpa [rfPost] using hc 83 12 (by decide) (by decide)) s hpc (by
    simp only [Result.obligs, rfPostS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12, ADDR_HOUT]; decide)
  set u := rfPostS.res.st.toState s (rfPostS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 83)) - 0x1000#64)) with hu
  have hur : RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u13 : u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0 := by
    simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h13, h7]
    exact packHdr0_add_step KIND_F_HT l lf c st (by omega)
  have u16 : u.getReg .x16 = BitVec.ofNat 64 n := by
    simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h16]
    exact bv_add_neg_one (by omega)
  have unode : NodeRegs u .x28 .x29 .x30 (chainNodeOf ans) := by
    obtain ⟨e0, e1, e2⟩ := fold_node ans
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu, SymState.toState_getReg, rfPostS.res, RegFile.get, E.eval, BinOp.eval, h12, h14, hw0, hw1, hw2]
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
  -- reload `x15 = foldM l` if `k0 = 0`
  have hmid : ∃ v k, k ≤ 1 ∧ Steps image u k k v ∧ v.pc = b + BitVec.ofNat 64 (4 * 96) ∧ RegsPreserved [.x15] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧
      v.getReg .x15 = BitVec.ofNat 64 (if k0 = 0 then foldM l else k0) := by
    by_cases h0 : k0 = 0
    · have hupc : u.pc = b + BitVec.ofNat 64 (4 * 95) := by
        simp only [hu, SymState.toState_pc, rfPostS.res, E.eval, h15, h0, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
      have hst2 := symRun_reloc rfReloadS (by rfl) (show CodeAt image _ rfReload by simpa [rfReload] using hc 95 1 (by decide) (by decide)) u hupc (by simp [Result.obligs, rfReloadS.res, Oblig.all])
      refine ⟨_, 1, le_rfl, hst2, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _, ?_⟩
      · simp only [SymState.toState_pc, rfReloadS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
      · simp only [SymState.toState_getReg, rfReloadS.res, RegFile.get, E.eval, BinOp.eval, hur .x17 (by decide), h17, h0, if_true]
        exact (x17_parts l c hl hcA hcL).2
    · refine ⟨u, 0, by omega, Steps.refl u, ?_, RegsPreserved.refl _ _, fun _ => rfl, ?_⟩
      · have hne : BitVec.ofNat 64 k0 ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
        simp only [hu, SymState.toState_pc, rfPostS.res, E.eval, h15, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl
      · rw [hur .x15 (by decide), h15, if_neg h0]
  obtain ⟨v, k, hk, hstv, hvpc, hvr, hvm, v15⟩ := hmid
  have hst3 := symRun_reloc rfEndS (by rfl) (show CodeAt image _ rfEnd by simpa [rfEnd] using hc 96 2 (by decide) (by decide)) v hvpc (by simp [Result.obligs, rfEndS.res, Oblig.all])
  set t := rfEndS.res.st.toState v (rfEndS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 96)) - 0x1000#64)) with ht
  have htr : RegsPreserved [.x15] v t := SymState.regsPreserved rfl v _
  have htm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hut : RegsPreserved [.x15] u t := hvr.trans htr (fun _ h => h) (fun _ h => h)
  have hall : RegsPreserved lpClob s t := hur.trans hut (by decide) (by decide)
  have hmem : ∀ a, t.getMem a = s.getMem a := fun a => by rw [htm, hvm, hum]
  refine ⟨t, 12 + k + 2, 15 + k + 2, by omega, by omega, (hst1.trans hstv).trans hst3, ⟨?_, ?_, ?_, ?_, ?_, fun hn => ?_, ?_, ?_, ?_, ?_⟩, ?_, hall, hmem⟩
  · rw [hall .x7 (by decide), h7]
  · rw [hall .x11 (by decide), h11]
  · rw [hall .x12 (by decide), h12]
  · rw [hut .x13 (by decide), u13]
  · rw [hall .x14 (by decide), h14]
  · simp only [ht, SymState.toState_getReg, rfEndS.res, RegFile.get, E.eval, BinOp.eval, v15]
    have hx := k_next hl (show st + 1 ≤ htW l - 2 by omega)
    by_cases h0 : k0 = 0
    · rw [if_pos h0, hx.1 h0]
      have : foldM l = (foldM l - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact bv_add_neg_one (by omega)
    · rw [if_neg h0, hx.2 h0]
      have : k0 = (k0 - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact bv_add_neg_one (by omega)
  · rw [hut .x16 (by decide), u16]
  · rw [hall .x17 (by decide), h17]
  · exact ⟨by rw [hut .x28 (by decide)]; exact unode.1, by rw [hut .x29 (by decide)]; exact unode.2.1, by rw [hut .x30 (by decide)]; exact unode.2.2⟩
  · exact fun p hp => (hblk p hp).frame fun d _ => hmem _
  · simp only [ht, SymState.toState_pc, rfEndS.res, E.eval, hvr .x16 (by decide), u16, CmpOp.eval]
    by_cases h0 : n = 0
    · subst h0; exact bv_reloc_off b _ _ _ rfl
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne, if_pos hne, if_neg h0]; exact bv_reloc_off b _ _ _ rfl

private theorem fold_step {image : Image} {b : Word} (hc : RunFoldTail image b) (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 50)) (h : LoopSt s l tree lf c st (n + 1) x es) :
    SimRun image s (hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))) (foldStep l c) fun t ans k =>
      LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 98 else 50) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k (foldStepC l c) 1 := by
  have hN := foNat l hl
  have hpM : foldIx l c st < foldM l := foldIx_lt_m (by omega) c st
  have hp : foldIx l c st < 10 := by omega
  have h15 := h.h15 (by omega)
  obtain ⟨u0, kp, hkp, hst0, hu0pc, hu010, hu0r, hu0m⟩ := rf_pix hc l c st hl hcA hcL s hpc h15 h.h17
  have hstA := symRun_reloc rfAddrS (by rfl) (show CodeAt image _ rfAddr by simpa [rfAddr] using hc 69 5 (by decide) (by decide)) u0 hu0pc (by simp [Result.obligs, rfAddrS.res, Oblig.all])
  set u1 := rfAddrS.res.st.toState u0 (rfAddrS.res.pc.eval u0 + ((b + BitVec.ofNat 64 (4 * 69)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 74) := by
    simp only [hu1, SymState.toState_pc, rfAddrS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  have hu1r : RegsPreserved [.x10, .x31] u0 u1 := SymState.regsPreserved rfl u0 _
  have hu1m : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  have hu110 : u1.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by
    simp only [hu1, SymState.toState_getReg, rfAddrS.res, RegFile.get, E.eval, BinOp.eval, hu010]
    generalize foldIx l c st = p at hp
    clear * - hp
    interval_cases p <;> decide
  have hsu1 : RegsPreserved [.x5, .x6, .x10, .x31] s u1 := hu0r.trans hu1r (fun _ h => h) (by decide)
  have hsu1m : ∀ a, u1.getMem a = s.getMem a := fun a => (hu1m a).trans (hu0m a)
  have hB : PB u1 tree es (foldIx l c st) := (h.blk _ hpM).frame fun d _ => hsu1m _
  generalize hP : pairOf es (foldIx l c st) = P at *
  have hst1 := symRun_reloc rfPreS (by rfl) (show CodeAt image _ rfPre by simpa [rfPre] using hc 74 8 (by decide) (by decide)) u1 hu1pc (by
    simp only [Result.obligs, rfPreS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu110, pairA]
    generalize foldIx l c st = p at hp
    clear * - hp
    interval_cases p <;> decide)
  set u := rfPreS.res.st.toState u1 (rfPreS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 74)) - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 82) := by
    simp only [hu, SymState.toState_pc, rfPreS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  have hur : RegsPreserved [.x5, .x6, .x31] u1 u := SymState.regsPreserved rfl u1 _
  have hsu : RegsPreserved [.x5, .x6, .x10, .x31] s u := hsu1.trans hur (fun _ h => h) (by decide)
  -- what the block writes
  have hne : ∀ a : Nat, a < 2 ^ 64 → a ≠ pairA (foldIx l c st) + 8 → a ≠ pairA (foldIx l c st) + 24 → a ≠ pairA (foldIx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = u1.getMem (BitVec.ofNat 64 a) := by
    intro a ha e1 e2 e3
    rw [hu, SymState.toState_getMem]
    refine memEval_eq_of_ne u1 _ _ fun kv hkv => ?_
    simp only [rfPreS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, hu110, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at this e1 e2 e3; omega)
  have hmo : MemEqOutside foldRng s u := fun a ha => by
    have h1 := ha (0x3900, 0x3bd0) (by simp)
    have := hne a.toNat a.isLt (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega)
    simpa [hsu1m] using this
  have hf : fetch image u = some (.base .ECALL) := by rw [CodeAt.fetch_at (hc 82 1 (by decide) (by decide)) 0 0x00000073#32 rfl u (by rw [hupc, Nat.mul_zero, BitVec.add_zero]), decode_ecall]
  have u5 : u.getReg .x5 = 0#64 := rfl
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by rw [hur .x10 (by decide), hu110]
  have u11 : u.getReg .x11 = 64#64 := by rw [hsu .x11 (by decide), h.h11]
  have u12 : u.getReg .x12 = ADDR_HOUT := by rw [hsu .x12 (by decide), h.h12]
  have eN : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8)).toNat = pairA (foldIx l c st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ ADDR_HOUT 1 u10 u11 u12 le_rfl (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega) (by decide) (by decide)
  have u13 : u1.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0 := (hsu1 .x13 (by decide)).trans h.h13
  have u28 : u1.getReg .x28 = nodeLo0 x := (hsu1 .x28 (by decide)).trans h.node.1
  have u29 : u1.getReg .x29 = nodeLo1 x := (hsu1 .x29 (by decide)).trans h.node.2.1
  have u30 : u1.getReg .x30 = BitVec.ofNat 64 (nodeHiBit x) := (hsu1 .x30 (by decide)).trans h.node.2.2
  have hq : hashInput u = wireFold l tree lf c st x P := by
    unfold wireFold wireCircuit
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ u10 u11 (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA]; omega)
    have hk : ∀ a, a < 2 ^ 63 → a ≠ pairA (foldIx l c st) + 8 → a ≠ pairA (foldIx l c st) + 24 → a ≠ pairA (foldIx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = u1.getMem (BitVec.ofNat 64 a) := fun a ha => hne a (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB
    rw [hP] at b0 b2 b3 b4 b5
    intro j hj
    rw [← BitVec.ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos rfl, ← fold_hdr]
      rw [← b0, ← u30, ← u13]
      have e8 : u1.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (foldIx l c st)) := by
        rw [hu110]; generalize foldIx l c st = p at hp; clear * - hp; interval_cases p <;> decide
      simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, e8, hu110]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp
    · exact (hk (pairA (foldIx l c st) + 16) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b1
    · simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, hu110, u28, u29]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, hu110, u28, u29]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · exact (hk (pairA (foldIx l c st) + 40) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b2
    · exact (hk (pairA (foldIx l c st) + 48) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b3
    · exact (hk (pairA (foldIx l c st) + 56) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b4
    · exact (hk (pairA (foldIx l c st) + 64) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b5
  have hhash := SimRun.of_hash hf u5 hv hq
  have hfs : 33 ≤ foldStep l c := by unfold foldStep; split_ifs <;> omega
  have hstep_rel : foldStep l c + 5 = foldStepC l c := by unfold foldStep foldStepC; split_ifs <;> omega
  refine ((SimRun.steps_then ((hst0.trans hstA).trans hst1) hhash).then_steps_var (M := 15) ?_).conseq (by simp only [rfAddrS.res, rfPreS.res]; omega) fun t a k hp _ => hp
  rintro _ ans k ⟨k', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [u12] at hw
  have hwo : ∀ a : Word, a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat → (writeHash u ans).getMem a = u.getMem a := fun a ha => by
    apply writeHash_getMem_ne u ans a <;> (rw [u12]; rintro rfl; revert ha; decide)
  obtain ⟨t, k, cy, hk, hcy, hst2, hL, hpt, hrt, hmt⟩ := fold_post hc l tree lf c st n es ans hl hcA hcL hst (writeHash u ans) (by rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl)
    (by rw [writeHash_getReg, hsu .x7 (by decide), h.h7]) (by rw [writeHash_getReg, u11]) (by rw [writeHash_getReg, u12])
    (by rw [writeHash_getReg, hsu .x13 (by decide), h.h13]) (by rw [writeHash_getReg, hsu .x14 (by decide), h.h14])
    (by rw [writeHash_getReg, hsu .x15 (by decide), h15]) (by rw [writeHash_getReg, hsu .x16 (by decide), h.h16]) (by rw [writeHash_getReg, hsu .x17 (by decide), h.h17])
    hw.1 hw.2.1 hw.2.2.1
    (fun q hq => (h.blk q hq).frame fun d hd => by
      have e : (BitVec.ofNat 64 (pairA q + d)).toNat = pairA q + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
      rw [hwo _ (by rw [e]; simp only [pairA]; omega)]
      rw [hne _ (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega), hsu1m])
  refine ⟨k, cy, t, hk, hst2, hL, hpt, ?_, fun a ha => ?_, ?_⟩
  · exact hsu.trans ((writeHash_regsPreserved lpClob u ans).trans hrt (fun _ h => h) (fun _ h => h)) (by decide) (fun _ h => h)
  · have h1 := ha (0x1000, 0x1060) (by simp)
    rw [hmt, hwo a (by omega), hmo a ha]
  · simp only [Cost, ExecCost.add, wireFold, wireCircuit, mkQuery_blocks, rfAddrS.res, rfPreS.res]; omega

private theorem fold_loop {image : Image} {b : Word} (hc : RunFoldTail image b) (l tree lf c : Nat) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) :
    ∀ (n st : Nat) (x : Node) (s : MachineState), st + n ≤ htW l - 1 → s.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 98 else 50) → LoopSt s l tree lf c st n x es →
      SimRun image s (foldChainM l tree lf c es st n x) (foldStep l c * n) fun t y k =>
        NodeRegs t .x28 .x29 .x30 y ∧ (∀ p < foldM l, PB t tree es p) ∧ t.pc = b + BitVec.ofNat 64 (4 * 98) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k (foldStepC l c * n) n := by
  intro n
  induction n with
  | zero =>
    intro st x s _ hpc h
    refine (SimRun.of_steps_val x (Steps.refl s)).conseq (by omega) ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    exact ⟨h.node, h.blk, hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [Cost]⟩
  | succ n ih =>
    intro st x s hst hpc h
    rw [if_neg (by omega)] at hpc
    refine ((fold_step hc l tree lf c st n x es hl hcA hcL hst s hpc h).bind fun u ans k hu _ => ih (st + 1) (chainNodeOf ans) u (by omega) hu.2.1 hu.1).conseq (by rw [Nat.mul_add]; omega) ?_
    rintro t y k ⟨u, ans, k1, k2, ⟨-, -, hr1, hm1, hk1⟩, -, ⟨hn, hb, hp, hr2, hm2, hk2⟩, -, rfl⟩ _
    refine ⟨hn, hb, hp, hr1.trans hr2 (fun _ h => h) (fun _ h => h), hm1.trans hm2, ?_⟩
    simp only [Cost, ExecCost.add] at *; constructor
    · have := hk1.1; have := hk2.1; rw [Nat.mul_add ORACLE_QUERY_RISCV_CYCLES, Nat.mul_succ]; omega
    · omega

/-! ### `run_fold` -/

private theorem hdr_toNat (K l lf c : Nat) : (packHdr0 0 K l lf c 0 0).toNat = (K % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (lf % 4096) * 2 ^ 16 + (c % 32) * 2 ^ 28 := by
  unfold packHdr0
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_chain (K l lf c : Nat) (hc : c < 32) : (packHdr0 0 K l lf c 0 0 >>> 28 : Word) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_layer (K l lf c : Nat) : ((packHdr0 0 K l lf c 0 0 >>> 12) &&& 1#64 : Word) = BitVec.ofNat 64 (l % 2) := by
  apply BitVec.eq_of_toNat_eq
  have e : (1#64 : Word).toNat = 2 ^ 1 - 1 := rfl
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem rf_head {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (s : MachineState) (l lf c : Nat) (hl : l < 4) (hcL : c < 32) (hpc : s.pc = b)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = b + BitVec.ofNat 64 (4 * if c < foldA l then 102 else 5) ∧ RegsPreserved [.x5, .x6, .x7] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 c ∧ u.getReg .x6 = BitVec.ofNat 64 (l % 2) ∧ u.getReg .x7 = BitVec.ofNat 64 (foldA l) := by
  have hN := foNat l hl
  have hst := symRun_reloc rfHeadS (by rfl) (show CodeAt image b rfHead by simpa [rfHead] using CodeAt.sub hc 0 5 (by decide)) s hpc (by simp [Result.obligs, rfHeadS.res, Oblig.all])
  have e5 := hdr_chain KIND_F_HT l lf c hcL
  have e6 := hdr_layer KIND_F_HT l lf c
  have e7 : (BitVec.ofNat 64 (l % 2) + 18#64 : Word) = BitVec.ofNat 64 (foldA l) := by
    clear * - hl; interval_cases l <;> decide
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rfHeadS.res, E.eval, BinOp.eval, h13]
    change (if CmpOp.ltu.eval (packHdr0 0 KIND_F_HT l lf c 0 0 >>> 28) (((packHdr0 0 KIND_F_HT l lf c 0 0 >>> 12) &&& 1#64) + 18#64) then _ else _) + _ = _
    rw [e5, e6, e7]
    simp only [CmpOp.eval, BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show foldA l < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : c < foldA l
    · simp only [if_pos h]; exact bv_reloc_eq b _ _ rfl
    · simp only [if_neg h]; exact bv_reloc_eq b _ _ rfl
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e5
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e6
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact (congrArg (· + 18#64) e6).trans e7

private theorem rf_head_kg {image : Image} {b : Word} (hc : CodeAt image b rfHeadKg) (s : MachineState) (l lf c : Nat) (hl : l < 4) (hcL : c < 32) (hpc : s.pc = b)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = (if c < foldA l then b - 1292#64 else b + BitVec.ofNat 64 (4 * 5)) ∧ RegsPreserved [.x5, .x6, .x7] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 c ∧ u.getReg .x6 = BitVec.ofNat 64 (l % 2) ∧ u.getReg .x7 = BitVec.ofNat 64 (foldA l) := by
  have hN := foNat l hl
  have hst := symRun_reloc rfHeadKgS (by rfl) hc s hpc (by simp [Result.obligs, rfHeadKgS.res, Oblig.all])
  have e5 := hdr_chain KIND_F_HT l lf c hcL
  have e6 := hdr_layer KIND_F_HT l lf c
  have e7 : (BitVec.ofNat 64 (l % 2) + 18#64 : Word) = BitVec.ofNat 64 (foldA l) := by
    clear * - hl; interval_cases l <;> decide
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rfHeadKgS.res, E.eval, BinOp.eval, h13]
    change (if CmpOp.ltu.eval (packHdr0 0 KIND_F_HT l lf c 0 0 >>> 28) (((packHdr0 0 KIND_F_HT l lf c 0 0 >>> 12) &&& 1#64) + 18#64) then _ else _) + _ = _
    rw [e5, e6, e7]
    simp only [CmpOp.eval, BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show foldA l < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : c < foldA l
    · simp only [if_pos h]; bv_omega
    · simp only [if_neg h]; exact bv_reloc_eq b _ _ rfl
  · simp only [SymState.toState_getReg, rfHeadKgS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e5
  · simp only [SymState.toState_getReg, rfHeadKgS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e6
  · simp only [SymState.toState_getReg, rfHeadKgS.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact (congrArg (· + 18#64) e6).trans e7

/-- To word 28, with the pair blocks in place. -/
private theorem rf_pairs {image : Image} {b : Word} (hc : RunFoldTail image b) (s : MachineState) (l tree c : Nat) (es : List Node) (hl : l < 4) (hcL : c < 32) (hes : es.length = foldA l)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 5)) (h5 : s.getReg .x5 = BitVec.ofNat 64 c) (h6 : s.getReg .x6 = BitVec.ofNat 64 (l % 2)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (foldA l))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 tree) (hE : if c = foldA l then EndsIn s l es else PairBlk s l tree es) :
    ∃ u k, k + 35 ≤ foldC l c - 1 ∧ Steps image s k k u ∧ u.pc = b + BitVec.ofNat 64 (4 * 28) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s u ∧ MemEqOutside foldRng s u ∧ ∀ p < foldM l, PB u tree es p := by
  have hN := foNat l hl
  have hst := symRun_reloc rfSelS (by rfl) (show CodeAt image _ rfSel by simpa [rfSel] using hc 5 1 (by decide) (by decide)) s hpc (by simp [Result.obligs, rfSelS.res, Oblig.all])
  set u := rfSelS.res.st.toState s (rfSelS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hu
  have hur : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h : c = foldA l
  · rw [if_pos h] at hE
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 6) := by
      simp only [hu, SymState.toState_pc, rfSelS.res, E.eval, h5, h7, h, CmpOp.eval, bne_self_eq_false, Bool.false_eq_true, if_false]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc rfIniS (by rfl) (show CodeAt image _ rfIni by simpa [rfIni] using hc 6 5 (by decide) (by decide)) u hupc (by simp [Result.obligs, rfIniS.res, Oblig.all])
    set v := rfIniS.res.st.toState u (rfIniS.res.pc.eval u + ((b + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hv
    have hvr : RegsPreserved [.x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
    have hvm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    obtain ⟨t, hst3, hpb, hr, hme, hpt⟩ := pair_loop hc tree (foldM l) es (by omega) (by omega) (foldM l - 1) 0 v (by omega)
      (by simp only [hv, SymState.toState_pc, rfIniS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval]; rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval])
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval, BinOp.eval, hur .x6 (by decide), h6]
          clear * - hl; interval_cases l <;> decide)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval, BinOp.eval, hur .x24 (by decide), hE.hi, pow_zero, Nat.div_one])
      (by rw [hvr .x14 (by decide), hur .x14 (by decide), h14])
      (fun i hi => by rw [hvm, hum, hvm, hum]; exact hE.mem i hi)
    refine ⟨t, 1 + 5 + 17 * (foldM l - 1 + 1), by rw [foldC, if_pos h]; omega, (hst.trans hst2).trans hst3, hpt, ?_, fun a ha => ?_, fun p hp => hpb p (by omega) hp⟩
    · exact (hur.trans hvr (c := [.x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans hr (by decide) (by decide)
    · have h1 := ha (0x3900, 0x3bd0) (by simp)
      rw [hme a (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; exact h1), hvm, hum]
  · rw [if_neg h] at hE
    have hne : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 (foldA l) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
    refine ⟨u, 1, by rw [foldC, if_neg h], hst, ?_, hur.mono (by decide), fun a _ => hum a, fun p hp => PB.frame (hE p hp) fun d _ => hum _⟩
    simp only [hu, SymState.toState_pc, rfSelS.res, E.eval, h5, h7, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl

private theorem rfSet_x17 (l c : Nat) (hl : l < 4) (h1 : foldA l ≤ c) (h2 : c < htL l) :
    (((BitVec.ofNat 64 (l % 2) + 9#64) <<< ((2#64 : Word).toNat % 64)) ||| (BitVec.ofNat 64 c - (BitVec.ofNat 64 (l % 2) + 18#64)) : Word) =
      BitVec.ofNat 64 (4 * foldM l + (c - foldA l)) := by
  interval_cases l <;> (simp only [foldA, htL, foldK] at h1 h2; interval_cases c <;> decide)

private theorem rfSet_k (l c st : Nat) (hl : l < 4) (h1 : foldA l ≤ c) (h2 : c < htL l) (hst : st ≤ htW l - 2) :
    rv64_remu (((0#64 - BitVec.ofNat 64 (l % 2)) &&& 18446744073709551605#64) + 52#64 - BitVec.ofNat 64 st)
      ((((BitVec.ofNat 64 (l % 2) + 9#64) <<< ((2#64 : Word).toNat % 64)) ||| (BitVec.ofNat 64 c - (BitVec.ofNat 64 (l % 2) + 18#64))) >>> ((2#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 ((htW l - 2 - st) % foldM l) := by
  have hN := foNat l hl
  have e1 : (((0#64 - BitVec.ofNat 64 (l % 2)) &&& 18446744073709551605#64) + 52#64 : Word) = BitVec.ofNat 64 (htW l - 2) := by
    clear * - hl; interval_cases l <;> decide
  have e2 : ((((BitVec.ofNat 64 (l % 2) + 9#64) <<< ((2#64 : Word).toNat % 64)) ||| (BitVec.ofNat 64 c - (BitVec.ofNat 64 (l % 2) + 18#64))) >>> ((2#64 : Word).toNat % 64) : Word) =
      BitVec.ofNat 64 (foldM l) := by
    rw [rfSet_x17 l c hl h1 h2]; exact (x17_parts l c hl h1 h2).2
  have hne : BitVec.ofNat 64 (foldM l) ≠ 0#64 := by
    clear * - hl; interval_cases l <;> decide
  rw [e1, e2, bv_ofNat_sub hst (by omega)]
  apply BitVec.eq_of_toNat_eq
  have hlt : (htW l - 2 - st) % foldM l < foldM l := Nat.mod_lt _ (by omega)
  rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]

private theorem runFoldHigh_after_head {image : Image} {b : Word} (hc : RunFoldTail image b) :
    ∀ (s u : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node),
      Steps image s 5 5 u → u.pc = b + BitVec.ofNat 64 (4 * 5) → RegsPreserved [.x5, .x6, .x7] s u → (∀ a, u.getMem a = s.getMem a) →
      u.getReg .x5 = BitVec.ofNat 64 c → u.getReg .x6 = BitVec.ofNat 64 (l % 2) → u.getReg .x7 = BitVec.ofNat 64 (foldA l) →
      s.getReg .x3 = 0x1000#64 → l < 4 → foldA l ≤ c → c < htL l → st + n ≤ htW l - 1 → es.length = foldA l →
      ChainArgs s l tree lf c st n x → (if c = foldA l then EndsIn s l es else PairBlk s l tree es) →
      SimRun image s (foldChainM l tree lf c es st n x) (foldC l c - 1 + foldStep l c * n) fun t y k =>
        NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3900, 0x3bd0)] ∧ Cost k (foldC l c - 1 + foldStepC l c * n) n := by
  intro s u l tree lf c st n x es hst1 hupc hur hum u5 u6 u7 hgp hl hcA hcL hst hes ha hE
  have hN := foNat l hl
  obtain ⟨v, k, hk, hst2, hvpc, hvr, hvm, hvb⟩ := rf_pairs hc u l tree c es hl (by omega) hes hupc u5 u6 u7 (by rw [hur .x14 (by decide), ha.tree]) (by
    split_ifs at hE ⊢
    · exact ⟨fun i hi => by rw [hum, hum]; exact hE.mem i hi, by rw [hur .x24 (by decide)]; exact hE.hi⟩
    · exact fun p hp => PB.frame (hE p hp) fun d _ => hum _)
  have hsv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s v := hur.trans hvr (by decide) (by decide)
  have hmv : MemEqOutside foldRng s v := fun a ha => by rw [hvm a ha, hum]
  have v5 : v.getReg .x5 = BitVec.ofNat 64 c := by rw [hvr .x5 (by decide), u5]
  have v6 : v.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hvr .x6 (by decide), u6]
  have hst3 := symRun_reloc rfBeqS (by rfl) (show CodeAt image _ rfBeq by simpa [rfBeq] using hc 28 1 (by decide) (by decide)) v hvpc (by simp [Result.obligs, rfBeqS.res, Oblig.all])
  set w := rfBeqS.res.st.toState v (rfBeqS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hw
  have hwr : RegsPreserved [] v w := SymState.regsPreserved rfl v _
  have hwm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hsw : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s w := hsv.trans hwr (fun _ h => h) (by decide)
  have hmw : MemEqOutside foldRng s w := fun a ha => by rw [hwm, hmv a ha]
  by_cases h0 : n = 0
  · subst h0
    have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 101) := by
      simp only [hw, SymState.toState_pc, rfBeqS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
    refine (SimRun.of_steps_val x (((hst1.trans hst2).trans hst3).trans (hc.ret w hwpc))).conseq (by simp only [rfBeqS.res]; omega) ?_
    rintro t y k' ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [MachineState.getMem_setPC, hwm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC, hsw .x10 (by decide)]; exact ha.node.1
    · rw [MachineState.getReg_setPC, hsw .x11 (by decide)]; exact ha.node.2.1
    · rw [MachineState.getReg_setPC, hsw .x12 (by decide)]; exact ha.node.2.2
    · change w.getReg .x1 &&& ~~~1#64 = _; rw [hsw .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact (hsw.mono (by decide)) r hr
    · rw [MachineState.getMem_setPC]; exact hmw a ha
    · simp only [Cost, rfBeqS.res]; omega
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
    have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 29) := by
      simp only [hw, SymState.toState_pc, rfBeqS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval, beq_iff_eq, if_neg hne]; exact bv_reloc_off b _ _ _ rfl
    have hst4 := symRun_reloc rfSetS (by rfl) (show CodeAt image _ rfSet by simpa [rfSet] using hc 29 21 (by decide) (by decide)) w hwpc (by simp [Result.obligs, rfSetS.res, Oblig.all])
    set z := rfSetS.res.st.toState w (rfSetS.res.pc.eval w + ((b + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hz
    have hzr : RegsPreserved leafClob w z := SymState.regsPreserved rfl w _
    have hzm : ∀ a, z.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have w5 : w.getReg .x5 = BitVec.ofNat 64 c := by rw [hwr .x5 (by decide), v5]
    have w6 : w.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hwr .x6 (by decide), v6]
    have w15 : w.getReg .x15 = BitVec.ofNat 64 st := by rw [hsw .x15 (by decide), ha.st]
    have hL : LoopSt z l tree lf c st n x es := by
      refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [hzm, hwm]⟩
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]; rfl
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, hsw .x3 (by decide), hgp, ADDR_HOUT]; rfl
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
        rw [hsw .x13 (by decide), ha.hdr]; exact packHdr0_or_step KIND_F_HT l lf c st (by omega)
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
        exact rfSet_k l c st hl hcA hcL (by omega)
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
        rw [hsw .x16 (by decide), ha.n]
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
        exact rfSet_x17 l c hl hcA hcL
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
        rw [hsw .x10 (by decide)]; exact ha.node.1
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
        rw [hsw .x11 (by decide)]; exact ha.node.2.1
      · simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
        rw [hsw .x12 (by decide)]; exact ha.node.2.2
    have hrun := fold_loop hc l tree lf c es hl hcA hcL n st x z hst (by
      rw [if_neg h0]; simp only [hz, SymState.toState_pc, rfSetS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl) hL
    refine ((SimRun.steps_then (((hst1.trans hst2).trans hst3).trans hst4) hrun).then_steps_var (M := 4) (Q := fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3900, 0x3bd0)] ∧ Cost k (foldC l c - 1 + foldStepC l c * n) n) ?_).conseq
      (by simp only [rfBeqS.res, rfSetS.res]; omega) fun t a k hp _ => hp
    rintro t y _ ⟨k', ⟨tn, tb, tpc, tr, tm, tk⟩, -, rfl⟩ -
    have hst5 := symRun_reloc rfFinS (by rfl) (show CodeAt image _ rfFin by simpa [rfFin] using hc 98 3 (by decide) (by decide)) t tpc (by simp [Result.obligs, rfFinS.res, Oblig.all])
    set f := rfFinS.res.st.toState t (rfFinS.res.pc.eval t + ((b + BitVec.ofNat 64 (4 * 98)) - 0x1000#64)) with hf
    have hfpc : f.pc = b + BitVec.ofNat 64 (4 * 101) := by
      simp only [hf, SymState.toState_pc, rfFinS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hfr : RegsPreserved [.x10, .x11, .x12] t f := SymState.regsPreserved rfl t _
    have hfm : ∀ a, f.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    have hall : RegsPreserved leafClob s f :=
      ((hsw.trans hzr (c := leafClob) (by decide) (fun _ h => h)).trans tr (c := leafClob) (fun _ h => h) (by decide)).trans hfr (fun _ h => h) (by decide)
    refine ⟨4, 4, _, le_rfl, hst5.trans (hc.ret f hfpc), ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (tb p hp) fun d _ => by rw [MachineState.getMem_setPC, hfm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.1
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.2.1
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.2.2
    · change f.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hall r hr
    · rw [MachineState.getMem_setPC, hfm, tm a ha, hzm, hmw a ha]
    · simp only [Cost, ExecCost.add, rfBeqS.res, rfSetS.res, Nat.zero_add, Nat.add_zero] at tk ⊢; omega

private theorem runFoldHigh_direct {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) :
    ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node), s.pc = b → s.getReg .x3 = 0x1000#64 → l < 4 → foldA l ≤ c → c < htL l → st + n ≤ htW l - 1 → es.length = foldA l →
      ChainArgs s l tree lf c st n x → (if c = foldA l then EndsIn s l es else PairBlk s l tree es) →
      SimRun image s (foldChainM l tree lf c es st n x) (foldC l c - 1 + foldStep l c * n) fun t y k =>
        NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3900, 0x3bd0)] ∧ Cost k (foldC l c - 1 + foldStepC l c * n) n := by
  intro s l tree lf c st n x es hpc hgp hl hcA hcL hst hes ha hE
  obtain ⟨u, hst1, hupc, hur, hum, u5, u6, u7⟩ := rf_head hc s l lf c hl (by have := foNat l hl; omega) hpc ha.hdr
  rw [if_neg (by omega)] at hupc
  exact runFoldHigh_after_head (RunFoldTail.of_code hc) s u l tree lf c st n x es hst1 hupc hur hum u5 u6 u7 hgp hl hcA hcL hst hes ha hE

theorem runFoldHigh_kg_of {image : Image} {b : Word} (hh : CodeAt image b rfHeadKg) (ht : RunFoldTail image b) : RunFoldHigh image b := by
  intro s l tree lf c st n x es hpc hgp hl hcA hcL hst hes ha hE
  obtain ⟨u, hst1, hupc, hur, hum, u5, u6, u7⟩ := rf_head_kg hh s l lf c hl (by have := foNat l hl; omega) hpc ha.hdr
  rw [if_neg (by omega)] at hupc
  refine (runFoldHigh_after_head ht s u l tree lf c st n x es hst1 hupc hur hum u5 u6 u7 hgp hl hcA hcL hst hes ha hE).conseq (by omega) ?_
  rintro t y k ⟨hn, hb, hr, hk⟩ _
  exact ⟨hn, hb, hr, by simp only [Cost] at hk ⊢; omega⟩

theorem runFoldLow_kg_of {image : Image} {b rc : Word} (hh : CodeAt image b rfHeadKg) (hrc : b - 1292#64 = rc) (hch : CodeAt image rc CODE_run_chain) : RunFoldLow image b := by
  intro s l tree lf c st n x hpc hgp hl hcA hst ha
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, -, -, -⟩ := rf_head_kg hh s l lf c hl (by omega) hpc ha.hdr
  rw [if_pos hcA, hrc] at hupc
  have hrun := runChain_spec hch u hupc ((hur .x3 (by decide)).trans hgp) KIND_F_HT l lf c tree st n false x hst (by rw [hur .x10 (by decide)]; exact ha.node.1) (by rw [hur .x11 (by decide)]; exact ha.node.2.1)
    (by rw [hur .x12 (by decide)]; exact ha.node.2.2) (by rw [hur .x13 (by decide), ha.hdr]) (by rw [hur .x14 (by decide), ha.tree]) (by rw [hur .x15 (by decide), ha.st])
    (by rw [hur .x16 (by decide), ha.n]) (by rw [hur .x17 (by decide), ha.z]; rfl)
  rw [chainIdeal_eq_htChainM] at hrun
  refine (SimRun.steps_then hst1 hrun).conseq (by omega) ?_
  rintro t y _ ⟨k, ⟨tpc, t0, t1, t2, tr, tm, -, tcy, tb, -⟩, -, rfl⟩ -
  refine ⟨⟨t0, t1, t2⟩, ⟨by rw [tpc, hur .x1 (by decide)], hur.trans tr (by decide) (by decide), fun a ha => by rw [tm a ha, hum]⟩, ?_⟩
  simp only [Cost, ExecCost.add, tb, Nat.zero_add]
  have e : (21 + ORACLE_QUERY_RISCV_CYCLES) * n = 21 * n + ORACLE_QUERY_RISCV_CYCLES * n := by ring
  rw [e] at tcy
  generalize ORACLE_QUERY_RISCV_CYCLES * n = q at *
  omega

theorem runFoldHigh_of {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) : RunFoldHigh image b := by
  intro s l tree lf c st n x es hpc hgp hl hcA hcL hst hes ha hE
  refine (runFoldHigh_direct hc s l tree lf c st n x es hpc hgp hl hcA hcL hst hes ha hE).conseq (by omega) ?_
  rintro t y k ⟨hn, hb, hr, hk⟩ _
  exact ⟨hn, hb, hr, by simp only [Cost] at hk ⊢; omega⟩

theorem runFoldHigh_jump {image : Image} {b b' : Word} {w : BitVec 32} {off : BitVec 21}
    (hj : CodeAt image b [w]) (hd : decodeInstruction w = some (.base (.JAL .x0 off))) (ht : b + signExtend21 off = b')
    (hc : CodeAt image b' CODE_run_fold) : RunFoldHigh image b := by
  intro s l tree lf c st n x es hpc hgp hl hcA hcL hst hes ha hE
  obtain ⟨u, hst0, hupc, hur, hum⟩ := jal0_step hj hd ht s hpc
  have ha' : ChainArgs u l tree lf c st n x := ⟨⟨(hur _).trans ha.node.1, (hur _).trans ha.node.2.1, (hur _).trans ha.node.2.2⟩,
    (hur _).trans ha.hdr, (hur _).trans ha.tree, (hur _).trans ha.st, (hur _).trans ha.n, (hur _).trans ha.z⟩
  have hE' : if c = foldA l then EndsIn u l es else PairBlk u l tree es := by
    split_ifs at hE ⊢
    · exact ⟨fun i hi => by rw [hum, hum]; exact hE.mem i hi, (hur _).trans hE.hi⟩
    · exact fun p hp => PB.frame (hE p hp) fun d _ => hum _
  have hrun := runFoldHigh_direct hc u l tree lf c st n x es hupc ((hur .x3).trans hgp) hl hcA hcL hst hes ha' hE'
  have hpos : 1 ≤ foldC l c := by unfold foldC; split_ifs <;> omega
  refine (SimRun.steps_then hst0 hrun).conseq (by omega) ?_
  rintro t y _ ⟨k, ⟨hn, hb, ⟨htpc, htr, htm⟩, hk⟩, -, rfl⟩ -
  refine ⟨hn, hb, ⟨htpc.trans (congrArg (· &&& ~~~1#64) (hur .x1)), fun r hr => (htr r hr).trans (hur r), fun a ha => (htm a ha).trans (hum a)⟩, ?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add] at hk ⊢; omega

/-- An ordinary chain (direct entry). -/
private theorem runFoldLow_direct {image : Image} {b rc : Word} (h : FoldAt image b rc) :
    ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node), s.pc = b → s.getReg .x3 = 0x1000#64 → l < 4 → c < foldA l → st + n < 128 → ChainArgs s l tree lf c st n x →
      SimRun image s (htChainM l tree lf c st n x) (32 + 19 * n) fun t y k =>
        NodeRegs t .x10 .x11 .x12 y ∧ Ret s t leafClob [(0x1000, 0x1060)] ∧ Cost k (32 + 21 * n) n := by
  intro s l tree lf c st n x hpc hgp hl hcA hst ha
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, -, -, -⟩ := rf_head h.fold s l lf c hl (by omega) hpc ha.hdr
  rw [if_pos hcA] at hupc
  obtain ⟨v, hst2, hvpc, hvr, hvm⟩ := foldGo_of h u hupc
  have hsv : RegsPreserved [.x5, .x6, .x7] s v := fun r hr => by rw [hvr, hur r hr]
  have hrun := runChain_spec h.chain v hvpc ((hsv .x3 (by decide)).trans hgp) KIND_F_HT l lf c tree st n false x hst (by rw [hsv .x10 (by decide)]; exact ha.node.1) (by rw [hsv .x11 (by decide)]; exact ha.node.2.1)
    (by rw [hsv .x12 (by decide)]; exact ha.node.2.2) (by rw [hsv .x13 (by decide), ha.hdr]) (by rw [hsv .x14 (by decide), ha.tree]) (by rw [hsv .x15 (by decide), ha.st])
    (by rw [hsv .x16 (by decide), ha.n]) (by rw [hsv .x17 (by decide), ha.z]; rfl)
  rw [chainIdeal_eq_htChainM] at hrun
  refine (SimRun.steps_then (hst1.trans hst2) hrun).conseq (by omega) ?_
  rintro t y _ ⟨k, ⟨tpc, t0, t1, t2, tr, tm, -, tcy, tb, -⟩, -, rfl⟩ -
  refine ⟨⟨t0, t1, t2⟩, ⟨by rw [tpc, hsv .x1 (by decide)], hsv.trans tr (by decide) (by decide), fun a ha => by rw [tm a ha, hvm, hum]⟩, ?_⟩
  simp only [Cost, ExecCost.add, tb, Nat.zero_add]
  have e : (21 + ORACLE_QUERY_RISCV_CYCLES) * n = 21 * n + ORACLE_QUERY_RISCV_CYCLES * n := by ring
  rw [e] at tcy
  generalize ORACLE_QUERY_RISCV_CYCLES * n = q at *
  omega

/-- An ordinary chain. -/
theorem runFoldLow_of {image : Image} {b rc : Word} (h : FoldAt image b rc) : RunFoldLow image b := by
  intro s l tree lf c st n x hpc hgp hl hcA hst ha
  refine (runFoldLow_direct h s l tree lf c st n x hpc hgp hl hcA hst ha).conseq (by omega) ?_
  rintro t y k ⟨hn, hr, hk⟩ _
  exact ⟨hn, hr, by simp only [Cost] at hk ⊢; omega⟩

theorem runFoldLow_jump {image : Image} {b b' rc : Word} {w : BitVec 32} {off : BitVec 21}
    (hj : CodeAt image b [w]) (hd : decodeInstruction w = some (.base (.JAL .x0 off))) (ht : b + signExtend21 off = b')
    (h : FoldAt image b' rc) : RunFoldLow image b := by
  intro s l tree lf c st n x hpc hgp hl hcA hst ha
  obtain ⟨u, hst0, hupc, hur, hum⟩ := jal0_step hj hd ht s hpc
  have ha' : ChainArgs u l tree lf c st n x := ⟨⟨(hur _).trans ha.node.1, (hur _).trans ha.node.2.1, (hur _).trans ha.node.2.2⟩,
    (hur _).trans ha.hdr, (hur _).trans ha.tree, (hur _).trans ha.st, (hur _).trans ha.n, (hur _).trans ha.z⟩
  refine (SimRun.steps_then hst0 (runFoldLow_direct h u l tree lf c st n x hupc ((hur .x3).trans hgp) hl hcA hst ha')).conseq (by omega) ?_
  rintro t y _ ⟨k, ⟨hn, ⟨htpc, htr, htm⟩, hk⟩, -, rfl⟩ -
  refine ⟨hn, ⟨htpc.trans (congrArg (· &&& ~~~1#64) (hur .x1)), fun r hr => (htr r hr).trans (hur r), fun a ha => (htm a ha).trans (hum a)⟩, ?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add] at hk ⊢; omega

end ShrincsGolfCandidate.S2769.Machine
