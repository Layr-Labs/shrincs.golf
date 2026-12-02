import ShrincsGolfCandidate.ShrincsLegacyKeygenCompressFrame
import ShrincsGolfCandidate.ShrincsLegacyKeygenImage
import ShrincsGolfCandidate.ShrincsLegacyKeygenCompressHelper
/-! Reusable byte-copy semantics for key-generation compression payload words. -/
namespace ShrincsGolfCandidate.ShrincsLegacyKeygenShiftedWord
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def copyWord (dst src : E) : E :=
  (List.range 8).foldl (fun acc i => .bin (.st .b i) acc (.un (.ld .bu i) src)) dst

def clearWord (dst : E) : E :=
  (List.range 8).foldl (fun acc i => .bin (.st .b i) acc (.c 0)) dst

def shiftedWord (dst stageLo stageHi srcLo srcHi : Word) : E :=
  let lo := copyWord (.ld (.c stageLo)) (.ld (.c srcLo))
  let hi := copyWord (.ld (.c stageHi)) (.ld (.c srcHi))
  let first := (List.range 7).foldl
    (fun acc i => .bin (.st .b i) acc (.un (.ld .bu (i+1)) lo)) (clearWord (.ld (.c dst)))
  .bin (.st .b 7) first (.un (.ld .bu 0) hi)


theorem copyWord_eval (dst src : E) (s : MachineState) :
    (copyWord dst src).eval s = src.eval s := by
  norm_num [copyWord, List.range_succ, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem clearWord_eval (dst : E) (s : MachineState) :
    (clearWord dst).eval s = 0 := by
  norm_num [clearWord, List.range_succ, E.eval, BinOp.eval, StoreKind.merge]
  simp only [replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem shiftedWord_eval (s : MachineState) (dst stageLo stageHi srcLo srcHi : Word) :
    (shiftedWord dst stageLo stageHi srcLo srcHi).eval s =
      (s.getMem srcLo >>> 8) ||| (s.getMem srcHi <<< 56) := by
  norm_num [shiftedWord, List.range_succ, E.eval, copyWord_eval, clearWord_eval,
    BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem frame_expr_data (i : Fin 69) :
    ShrincsLegacyKeygenCompressFrame.frameExpr ⟨i.val+4, by omega⟩ =
      shiftedWord (BitVec.ofNat 64 (16769384+8*i.val))
        (BitVec.ofNat 64 (16768760+8*i.val)) (BitVec.ofNat 64 (16768768+8*i.val))
        (BitVec.ofNat 64 (16770040+8*i.val)) (BitVec.ofNat 64 (16770048+8*i.val)) := by
  fin_cases i <;> rfl

theorem frame_word_data (s : MachineState) (i : Fin 69) :
    (ShrincsLegacyKeygenCompressHelper.frame.res.toState s).getMem (BitVec.ofNat 64 (16769352+8*(i.val+4))) =
      (s.getMem (BitVec.ofNat 64 (16770040+8*i.val)) >>> 8) |||
        (s.getMem (BitVec.ofNat 64 (16770048+8*i.val)) <<< 56) :=
  (ShrincsLegacyKeygenCompressFrame.frame_word_expr s ⟨i.val+4, by omega⟩).trans
    ((congrArg (fun e : E => e.eval s) (frame_expr_data i)).trans (shiftedWord_eval s _ _ _ _ _))

def tailWord (dst stage src : Word) : E :=
  let lo := copyWord (.ld (.c stage)) (.ld (.c src))
  (List.range 7).foldl
    (fun acc i => .bin (.st .b i) acc (.un (.ld .bu (i+1)) lo)) (clearWord (.ld (.c dst)))

theorem tailWord_eval (s : MachineState) (dst stage src : Word) :
    (tailWord dst stage src).eval s = s.getMem src >>> 8 := by
  norm_num [tailWord, List.range_succ, E.eval, copyWord_eval, clearWord_eval,
    BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem frame_expr_last : ShrincsLegacyKeygenCompressFrame.frameExpr ⟨73, by decide⟩ =
    tailWord 16769936#64 16769312#64 16770592#64 := rfl

theorem frame_word_last (s : MachineState) :
    (ShrincsLegacyKeygenCompressHelper.frame.res.toState s).getMem 16769936#64 =
      s.getMem 16770592#64 >>> 8 :=
  (ShrincsLegacyKeygenCompressFrame.frame_word_expr s ⟨73, by decide⟩).trans
    ((congrArg (fun e : E => e.eval s) frame_expr_last).trans (tailWord_eval s _ _ _))

theorem frame_expr_padding (i : Fin 6) :
    ShrincsLegacyKeygenCompressFrame.frameExpr ⟨i.val+74, by omega⟩ =
      clearWord (.ld (.c (BitVec.ofNat 64 (16769352+8*(i.val+74))))) := by
  fin_cases i <;> rfl

theorem frame_word_padding (s : MachineState) (i : Fin 6) :
    (ShrincsLegacyKeygenCompressHelper.frame.res.toState s).getMem
      (BitVec.ofNat 64 (16769352+8*(i.val+74))) = 0 :=
  (ShrincsLegacyKeygenCompressFrame.frame_word_expr s ⟨i.val+74, by omega⟩).trans
    ((congrArg (fun e : E => e.eval s) (frame_expr_padding i)).trans (clearWord_eval _ s))

end ShrincsGolfCandidate.ShrincsLegacyKeygenShiftedWord
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenShiftedWord.shiftedWord_eval

#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenShiftedWord.frame_word_data

#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenShiftedWord.frame_word_last
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenShiftedWord.frame_word_padding
