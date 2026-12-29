import ShrincsGolfCandidate.Match.Machine.Defs
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBlocks
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
def lpA : List (BitVec 32) := (CODE_leaf_pos.drop 0).take 6
shrincs_block lpASym := symRun {} lpA 0x1000#64 30
theorem leafPos_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_leaf_pos) (s : MachineState) (hpc : s.pc = b) (l lf : Nat)
    (hl : l < 4) (hlf : lf < htN l) (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf) (ha1 : s.getReg .x11 = BitVec.ofNat 64 (htDeep l)) :
    ∃ t, Steps image s 7 7 t ∧ t.getReg .x10 = BitVec.ofNat 64 (leafIdx l lf) ∧ t.getReg .x11 = BitVec.ofNat 64 (shallow l lf) ∧
      Ret s t [.x5, .x10, .x11] [] := by
  have hN : htN l ≤ 992 := by interval_cases l <;> decide
  have hD : htDeep l ≤ 960 ∧ htDeep l % 2 = 0 := by interval_cases l <;> decide
  have st1 := symRun_reloc lpASym rfl (by have h := CodeAt.sub hc 0 6 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc
    (by simp [Result.obligs, lpASym.res, Oblig.all])
  have pc1 : lpASym.res.pc.eval s + (b - 0x1000#64) = b + BitVec.ofNat 64 (4 * 6) := bv_reloc_eq b _ _ (by simp [lpASym.res, E.eval])
  have st2 := Steps.of_ret hc 6 rfl (lpASym.res.st.toState s (lpASym.res.pc.eval s + (b - 0x1000#64))) pc1
  have hult : (BitVec.ofNat 64 lf).ult (BitVec.ofNat 64 (htDeep l)) = decide (lf < htDeep l) := by
    rw [S2795.Machine.VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, st1.trans st2, ?_, ?_, rfl, fun r hr => ?_, fun a _ => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lpASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show leafIdx l lf = lf from if_neg (by omega)]
      simp [h]
    · rw [show leafIdx l lf = htDeep l / 2 + (lf - htDeep l) from if_pos (by omega)]
      have e : (BitVec.ofNat 64 (htDeep l) >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (htDeep l / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (1#64 : Word).toNat % 64 = 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [e, show ((0 : Word) + 18446744073709551615#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes, bv_ofNat_sub (by omega) (by omega)]
      congr 1; omega
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lpASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show shallow l lf = 0 from if_neg (by omega)]
      simp only [h, decide_true, if_true]; decide
    · rw [show shallow l lf = 1 from if_pos (by omega)]
      simp only [h, decide_false, Bool.false_eq_true, if_false]; decide
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := [.x5, .x10, .x11]) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
namespace Leaf9
def lpA : List (BitVec 32) := [0x00b9b2b3#32, 0xfff28293#32, 0x0015d593#32, 0x0055f5b3#32, 0x40b98cb3#32, 0x40500d33#32]
shrincs_block lpASym := symRun {} lpA 0x1000#64 30
theorem leafPos_spec {image : Image} {b : Word} (hc : CodeAt image b lpA) (s : MachineState) (hpc : s.pc = b) (l lf : Nat)
    (hl : l < 4) (hlf : lf < htN l) (ha0 : s.getReg .x19 = BitVec.ofNat 64 lf) (ha1 : s.getReg .x11 = BitVec.ofNat 64 (htDeep l)) :
    ∃ t, Steps image s 6 6 t ∧ t.getReg .x25 = BitVec.ofNat 64 (leafIdx l lf) ∧ t.getReg .x26 = BitVec.ofNat 64 (shallow l lf) ∧
      t.pc = b + 24#64 ∧ RegsPreserved [.x5,.x11,.x25,.x26] s t ∧ (∀ a,t.getMem a = s.getMem a) := by
  have hN : htN l ≤ 992 := by interval_cases l <;> decide
  have hD : htDeep l ≤ 960 ∧ htDeep l % 2 = 0 := by interval_cases l <;> decide
  have st1 := symRun_reloc lpASym rfl hc s hpc
    (by simp [Result.obligs, lpASym.res, Oblig.all])
  have pc1 : lpASym.res.pc.eval s + (b - 0x1000#64) = b + BitVec.ofNat 64 (4 * 6) := bv_reloc_eq b _ _ (by simp [lpASym.res, E.eval])
  have hult : (BitVec.ofNat 64 lf).ult (BitVec.ofNat 64 (htDeep l)) = decide (lf < htDeep l) := by
    rw [S2795.Machine.VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, st1, ?_, ?_, pc1, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, lpASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show leafIdx l lf = lf from if_neg (by omega)]
      simp [h]
    · rw [show leafIdx l lf = htDeep l / 2 + (lf - htDeep l) from if_pos (by omega)]
      have e : (BitVec.ofNat 64 (htDeep l) >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (htDeep l / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (1#64 : Word).toNat % 64 = 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [e, show ((0 : Word) + 18446744073709551615#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes, bv_ofNat_sub (by omega) (by omega)]
      congr 1; omega
  · simp only [SymState.toState_getReg, lpASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show shallow l lf = 0 from if_neg (by omega)]
      simp only [h, decide_true, if_true]; decide
    · rw [show shallow l lf = 1 from if_pos (by omega)]
      simp only [h, decide_false, Bool.false_eq_true, if_false]; decide
end Leaf9
end ShrincsGolfCandidate.S2769.Machine
