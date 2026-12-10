import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.FoldRun

/-! # Sign-only `run_fold` with `run_chain` right behind it (no `fold_go`): `RunFoldLow`. Copy of the needed parts of `FoldRun.lean`. -/

namespace ShrincsGolfCandidate.S2769.Machine.FRS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- `run_fold` at `b` and `run_chain` right behind it at `rc` (word 79). -/
structure FoldAtS (image : Image) (b rc : Word) : Prop where
  fold : CodeAt image b CODE_run_fold
  hrc : rc = b + 0x13c#64
  chain : CodeAt image rc CODE_run_chain

private def rfHead : List (BitVec 32) := CODE_run_fold.take 5
shrincs_block rfHeadS := symRun {} rfHead 0x1000#64 8

private theorem foNat (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 14 ∧ foldM l = 7 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 15 ∧ foldM l = 8 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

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
    ∃ u, Steps image s 5 5 u ∧ u.pc = b + BitVec.ofNat 64 (4 * if c < foldA l then 79 else 5) ∧ RegsPreserved [.x5, .x6, .x7] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 c ∧ u.getReg .x6 = BitVec.ofNat 64 (l % 2) ∧ u.getReg .x7 = BitVec.ofNat 64 (foldA l) := by
  have hN := foNat l hl
  have hst := symRun_reloc rfHeadS (by rfl) (show CodeAt image b rfHead by simpa [rfHead] using CodeAt.sub hc 0 5 (by decide)) s hpc (by simp [Result.obligs, rfHeadS.res, Oblig.all])
  have e5 := hdr_chain KIND_F_HT l lf c hcL
  have e6 := hdr_layer KIND_F_HT l lf c
  have e7 : (BitVec.ofNat 64 (l % 2) + 14#64 : Word) = BitVec.ofNat 64 (foldA l) := by
    clear * - hl; interval_cases l <;> decide
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rfHeadS.res, E.eval, BinOp.eval, h13]
    change (if CmpOp.ltu.eval (packHdr0 0 KIND_F_HT l lf c 0 0 >>> 28) (((packHdr0 0 KIND_F_HT l lf c 0 0 >>> 12) &&& 1#64) + 14#64) then _ else _) + _ = _
    rw [e5, e6, e7]
    simp only [CmpOp.eval, BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show foldA l < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : c < foldA l
    · simp only [if_pos h]; exact bv_reloc_eq b _ _ rfl
    · simp only [if_neg h]; exact bv_reloc_eq b _ _ rfl
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e5
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e6
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact (congrArg (· + 14#64) e6).trans e7

/-- An ordinary chain. -/
theorem runFoldLow_of {image : Image} {b rc : Word} (h : FoldAtS image b rc) : RunFoldLow image b := by
  intro s l tree lf c st n x hpc hl hcA hst ha
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, -, -, -⟩ := rf_head h.fold s l lf c hl (by omega) hpc ha.hdr
  rw [if_pos hcA] at hupc
  obtain ⟨v, hst2, hvpc, hvr, hvm⟩ : ∃ v, Steps image u 0 0 v ∧ v.pc = rc ∧ (∀ r, v.getReg r = u.getReg r) ∧ ∀ a, v.getMem a = u.getMem a :=
    ⟨u, Steps.refl u, hupc.trans h.hrc.symm, fun _ => rfl, fun _ => rfl⟩
  have hsv : RegsPreserved [.x5, .x6, .x7] s v := fun r hr => by rw [hvr, hur r hr]
  have hrun := runChain_spec h.chain v hvpc KIND_F_HT l lf c tree st n false x hst (by rw [hsv .x10 (by decide)]; exact ha.node.1) (by rw [hsv .x11 (by decide)]; exact ha.node.2.1)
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

end ShrincsGolfCandidate.S2769.Machine.FRS
