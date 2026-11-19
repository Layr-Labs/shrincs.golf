import ShrincsGolfCandidate.ShrincsWotsChecksumRefinement
import ShrincsGolfCandidate.ShrincsLayerPrepare

/-! All compiled WOTS digits equal the reference chain lengths. -/
namespace ShrincsGolfCandidate.ShrincsWotsDigitRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsWotsChecksumRefinement (message)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem steps (s : MachineState) (i : Fin 35) :
    ((ShrincsWotsDecode.prepare.res.toState s).getByte (BitVec.ofNat 64 (16776344+i.val))).toNat =
      SLHDSA.chainStepsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s)) i.val := by
  rw [SLHDSA.chainStepsCore, SLHDSA.chainLengthsCore_eq_wotsFullDigits ShrincsSha2.params_valid]
  change _ = ((SLHDSA.wotsMsgDigitsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s))) ++
    SLHDSA.WotsChecksum.digitsOfBaseW (SLHDSA.WotsChecksum.wotsChecksumValue 16
      (SLHDSA.wotsMsgDigitsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s)))) 16 3).getD i.val 0
  have hlen : (SLHDSA.wotsMsgDigitsCore ShrincsSha2.primitives.core
      (ShrincsBytes.unpack (message s))).length = 32 := SLHDSA.wotsMsgDigitsCore_length _ _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, hlen]
  by_cases hi : i.val < 32
  · rw [if_pos hi, ShrincsWotsReferenceDigits.reference_digits]
    have hd := ShrincsWotsMessageDigits.message_digit s (⟨i.val, hi⟩ : Fin 32)
    rw [hd]
    simp only [ShrincsWotsReferenceDigits.digits, List.getElem?_ofFn, dif_pos hi, Option.getD_some,
      ShrincsWotsMessageDigits.digit, BitVec.toNat_setWidth_of_le (by decide : 4 ≤ 8), message]
  · rw [if_neg hi, ← List.getD_eq_getElem?_getD]
    have h3 : i.val-32 < 3 := by have := i.isLt; omega
    have hd := ShrincsWotsChecksumDigits.checksum_digit s (⟨i.val-32, h3⟩ : Fin 3)
    have ha : 16776376+(i.val-32) = 16776344+i.val := by omega
    rw [ha] at hd
    rw [hd]
    exact ShrincsWotsChecksumRefinement.checksum_digit s ⟨i.val-32, h3⟩

theorem layer_steps (s : MachineState) (layer : Fin 5) (i : Fin 35) :
    (((ShrincsLayerPrepare.result layer).toState s).getByte (BitVec.ofNat 64 (16776344+i.val))).toNat =
      SLHDSA.chainStepsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s)) i.val := by
  rw [ShrincsWotsDigitMemory.bytes_preserved _ _ (ShrincsLayerPrepare.same_digits s layer) i]
  exact steps s i

end ShrincsGolfCandidate.ShrincsWotsDigitRefinement
#print axioms ShrincsGolfCandidate.ShrincsWotsDigitRefinement.layer_steps
