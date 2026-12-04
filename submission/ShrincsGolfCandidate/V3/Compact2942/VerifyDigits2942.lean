import ShrincsGolfCandidate.V3.VerifyDigits
import ShrincsGolfCandidate.V3.Compact2942.VerifyTransfer

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyDigits2942
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Digits VerifyDigits
open BigOperators

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private abbrev image := VerifyImage.image

shrincs_block loLimitBranch2942 := symRunAux {} (VerifyImage.code.drop 776) 0x1c20 1 SymState.init
shrincs_block hiLimitBranch2942 := symRunAux {} (VerifyImage.code.drop 777) 0x1c24 1 SymState.init
shrincs_block checkSum2942 := symRunAux {} (VerifyImage.code.drop 801) 0x1c84 1 SymState.init

open private lowCount_le highCount_le radix_le wotsAccept_iff digitSum_parts digitSum_small target_small digitOutside from ShrincsGolfCandidate.V3.VerifyDigits

private theorem cfTrans {s t u : MachineState} (first : CheckFrame s t) (last : CheckFrame t u) :
    CheckFrame s u :=
  ⟨fun r hr => (last.1 r hr).trans (first.1 r hr), fun a h => (last.2 a h).trans (first.2 a h)⟩

theorem digits_check_2942 {s : MachineState} {layer : Fin 4} {lo hi : Word}
    (st : DigitCheckHead s layer lo hi) :
    ∃ k c t, k ≤ 188 ∧ c ≤ 322 ∧ Steps image s k c t ∧
      t.pc = (if wotsAccept layer lo hi then 0x1c88 else 0x2318) ∧ CheckFrame s t ∧
      (wotsAccept layer lo hi = true → ∀ j : Fin (htL layer),
        t.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit layer lo hi j)) := by
  let b := loLimitBranch2942.res.toState s
  have lBranch : Steps image s 1 1 b := block_steps loLimitBranch2942
    (codeAt_drop image 0x1c20 776 rfl (by decide)) trivial (init_entry s st.pc)
  have lPc : b.pc = if lo.toNat < htLimLo layer then 0x1c24 else 0x2318 := by
    change (if !BitVec.ult (s.getReg .x14) (s.getReg .x23) then (0x2318 : Word) else 0x1c24) = _
    rw [st.lowValue, st.lowLimit]
    have hlim : (BitVec.ofNat 64 (htLimLo layer)).toNat = htLimLo layer := Nat.mod_eq_of_lt (htLimLo_lt layer)
    change (if !decide (lo.toNat < (BitVec.ofNat 64 (htLimLo layer)).toNat) then
      (0x2318 : Word) else 0x1c24) = _
    rw [hlim]
    by_cases h : lo.toNat < htLimLo layer <;> simp [h]
  have frameB : CheckFrame s b := ⟨fun r _ => by cases r <;> rfl, fun _ _ => rfl⟩
  by_cases hlo : lo.toNat < htLimLo layer
  · let mid := hiLimitBranch2942.res.toState b
    have hBranch : Steps image b 1 1 mid := block_steps hiLimitBranch2942
      (codeAt_drop image 0x1c24 777 rfl (by decide)) trivial (init_entry b (lPc.trans (if_pos hlo)))
    have hPc : mid.pc = if hi.toNat < htLimHi layer then 0x1c28 else 0x2318 := by
      change (if !BitVec.ult (s.getReg .x15) (s.getReg .x24) then (0x2318 : Word) else 0x1c28) = _
      rw [st.highValue, st.highLimit]
      have hlim : (BitVec.ofNat 64 (htLimHi layer)).toNat = htLimHi layer := Nat.mod_eq_of_lt (htLimHi_lt layer)
      change (if !decide (hi.toNat < (BitVec.ofNat 64 (htLimHi layer)).toNat) then
        (0x2318 : Word) else 0x1c28) = _
      rw [hlim]
      by_cases h : hi.toNat < htLimHi layer <;> simp [h]
    have frameMid : CheckFrame s mid := ⟨fun r _ => by cases r <;> rfl, fun _ _ => rfl⟩
    by_cases hhi : hi.toNat < htLimHi layer
    · let start := startLow.res.toState mid
      have pre0 : Steps Images.verifyImage mid 5 5 start :=
        path_steps startLow trivial (init_entry mid (hPc.trans (if_pos hhi)))
      have startPc : start.pc = 0x1c3c := rfl
      have pre : Steps image mid 5 5 start :=
        (VerifyTransfer.steps_nonreject pre0
          (by rw [hPc.trans (if_pos hhi)]; decide)
          (VerifyTransfer.not_trap_of_pc (by rw [startPc]; decide) (by rw [startPc]; decide) (by rw [startPc]; decide))).1
      have head : Half.Head .low start (htW layer) (htLLo layer) 0 0 0 lo :=
        ⟨rfl, st.radix, st.lowCount, rfl, rfl, rfl, st.lowValue⟩
      have frameStart : CheckFrame s start := ⟨fun r hr => by
        simp only [Half.frameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl,
        fun _ _ => rfl⟩
      let nlo := htLLo layer
      let nhi := htLHi layer
      let w := htW layer
      let slo := ∑ j ∈ Finset.range nlo, baseWDigit w lo.toNat j
      have blo := lowCount_le layer
      have bhi := highCount_le layer
      have bw := radix_le layer
      obtain ⟨afterLo, pathLo0, nextLo, ptrLo, sumLo, regsLo, memLo⟩ :=
        Half.digits_path .low start w nlo 0 0 lo head (htW_pos layer) bw blo (by omega)
      have pathLo : Steps image start (8 * nlo + 1) (14 * nlo + 1) afterLo :=
        (VerifyTransfer.steps_nonreject pathLo0
          (by rw [head.pc]; decide)
          (VerifyTransfer.not_trap_of_pc (by rw [nextLo]; decide) (by rw [nextLo]; decide) (by rw [nextLo]; decide))).1
      have loFrame : CheckFrame start afterLo := ⟨regsLo, fun a out => by
        rw [memLo, if_neg (digitOutside a 0 nlo (by omega) out)]⟩
      let startHi := startHigh.res.toState afterLo
      have prepHi0 : Steps Images.verifyImage afterLo 2 2 startHi :=
        path_steps startHigh trivial (init_entry afterLo nextLo)
      have startHiPc : startHi.pc = 0x1c64 := rfl
      have prepHi : Steps image afterLo 2 2 startHi :=
        (VerifyTransfer.steps_nonreject prepHi0
          (by rw [nextLo]; decide)
          (VerifyTransfer.not_trap_of_pc (by rw [startHiPc]; decide) (by rw [startHiPc]; decide) (by rw [startHiPc]; decide))).1
      have frHi : CheckFrame afterLo startHi := ⟨fun r hr => by
        simp only [Half.frameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl,
        fun _ _ => rfl⟩
      have headHi : Half.Head .high startHi w nhi 0 nlo slo hi :=
        ⟨rfl, (regsLo .x19 (by decide)).trans st.radix,
          (regsLo .x22 (by decide)).trans st.highCount, rfl, by
            change afterLo.getReg .x28 = Half.addr nlo
            simpa only [Nat.zero_add] using ptrLo,
          by
            change afterLo.getReg .x29 = BitVec.ofNat 64 slo
            simpa only [Nat.zero_add] using sumLo,
          (regsLo .x15 (by decide)).trans st.highValue⟩
      obtain ⟨afterHi, pathHi0, nextHi, _, sumHi, regsHi, memHi⟩ :=
        Half.digits_path .high startHi w nhi nlo slo hi headHi (htW_pos layer) bw bhi (by omega)
      have pathHi : Steps image startHi (8 * nhi + 1) (14 * nhi + 1) afterHi :=
        (VerifyTransfer.steps_nonreject pathHi0
          (by rw [headHi.pc]; decide)
          (VerifyTransfer.not_trap_of_pc (by rw [nextHi]; decide) (by rw [nextHi]; decide) (by rw [nextHi]; decide))).1
      have hiFrame : CheckFrame startHi afterHi := ⟨regsHi, fun a out => by
        rw [memHi, if_neg (digitOutside a nlo nhi (by omega) out)]⟩
      let t := checkSum2942.res.toState afterHi
      have final : Steps image afterHi 1 1 t := block_steps checkSum2942
        (codeAt_drop image 0x1c84 801 rfl (by decide)) trivial (init_entry afterHi nextHi)
      have all := (((((lBranch.trans hBranch).trans pre).trans pathLo).trans prepHi).trans pathHi).trans final
      have finFrame : CheckFrame afterHi t := ⟨fun r _ => by cases r <;> rfl, fun _ _ => rfl⟩
      have frame := cfTrans frameStart (cfTrans loFrame (cfTrans frHi (cfTrans hiFrame finFrame)))
      refine ⟨_, _, t, by omega, by omega, all, ?_, frame, ?_⟩
      · have reg : afterHi.getReg .x29 = BitVec.ofNat 64 (digitSum layer lo hi) := by
          rw [sumHi, digitSum_parts]
        have target : afterHi.getReg .x25 = BitVec.ofNat 64 (htTargetSum layer) :=
          ((cfTrans frameStart (cfTrans loFrame (cfTrans frHi hiFrame))).1 .x25 (by decide)).trans st.sumLimit
        change (if afterHi.getReg .x29 != afterHi.getReg .x25 then (0x2318 : Word) else 0x1c88) = _
        rw [reg, target]
        by_cases hit : digitSum layer lo hi = htTargetSum layer
        · rw [hit, if_pos ((wotsAccept_iff _ _ _).mpr ⟨⟨hlo, hhi⟩, hit⟩)]
          simp
        · have hb : ¬ wotsAccept layer lo hi = true := fun h => hit ((wotsAccept_iff _ _ _).mp h).2
          have size := digitSum_small layer lo hi
          have ne := ofNat64_ne (by omega : digitSum layer lo hi < 2 ^ 64) (target_small layer) hit
          rw [if_neg hb]
          simp [ne]
      · intro _ j
        have jBound := j.isLt
        change j.val < nlo + nhi at jBound
        change afterHi.getMem (Half.addr j.val) = _
        rw [memHi]
        by_cases hj : j.val < nlo
        · rw [if_neg (by
            rintro ⟨k, hk, same⟩
            exact Half.addr_injective_small (by omega) (by omega) (by omega) same)]
          change afterLo.getMem (Half.addr j.val) = _
          rw [memLo, if_pos ⟨j.val, hj, by rw [Nat.zero_add]⟩,
            Half.addr_toNat _ (by omega), Half.addr_toNat _ (by omega)]
          rw [show (0x2320 + 8 * j.val - (0x2320 + 8 * 0)) / 8 = j.val by omega]
          rw [extractDigit, if_pos (show j.val < htLLo layer from hj)]
        · rw [if_pos ⟨j.val - nlo, by omega, by rw [show nlo + (j.val - nlo) = j.val by omega]⟩,
            Half.addr_toNat _ (by omega), Half.addr_toNat _ (by omega)]
          rw [show (0x2320 + 8 * j.val - (0x2320 + 8 * nlo)) / 8 = j.val - nlo by omega]
          rw [extractDigit, if_neg (show ¬ j.val < htLLo layer from hj)]
    · have failed : ¬ wotsAccept layer lo hi = true := fun eq => hhi ((wotsAccept_iff _ _ _).mp eq).1.2
      exact ⟨2, 2, mid, by decide, by decide, lBranch.trans hBranch,
        (hPc.trans (if_neg hhi)).trans (if_neg failed).symm, frameMid, fun h => (failed h).elim⟩
  · have failed : ¬ wotsAccept layer lo hi = true := fun eq => hlo ((wotsAccept_iff _ _ _).mp eq).1.1
    exact ⟨1, 1, b, by decide, by decide, lBranch,
      (lPc.trans (if_neg hlo)).trans (if_neg failed).symm, frameB, fun h => (failed h).elim⟩

end ShrincsGolfCandidate.V3.Compact2942.VerifyDigits2942
#print axioms ShrincsGolfCandidate.V3.Compact2942.VerifyDigits2942.digits_check_2942
