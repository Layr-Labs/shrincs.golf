import ShrincsGolfCandidate.ShrincsWotsChainHelper

/-! Exact raw hash request assembled by the WOTS chain helper. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainFrame
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsChainHelper
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def low32 (w : Word) : Word := (w.setWidth 32).signExtend 64
def high32 (w : Word) : Word := ((w >>> 32).setWidth 32).signExtend 64

def packedAddress (s : MachineState) : Bytes 10 :=
  (high32 (s.getMem 16777088#64) >>> 15).setWidth 8 ++
  (high32 (s.getMem 16777088#64) >>> 7).setWidth 8 ++
  (((s.getMem 16777064#64).setWidth 32).setWidth 64 |||
    (s.getMem 16777072#64 <<< 3) |||
    (low32 (s.getMem 16777080#64) <<< 39) |||
    (high32 (s.getMem 16777080#64) <<< 42) |||
    (low32 (s.getMem 16777088#64) <<< 51) |||
    (high32 (s.getMem 16777088#64) <<< 57))

def chainQuery (s : MachineState) : Query :=
  ShrincsOracleWire.encode (n := 42) 0
    ((s.getMem 16777104#64 ++ s.getMem 16777096#64) ++ packedAddress s ++
      0x2f2e2d2c2b2a29282726252423222120#128)

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16775640⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16775648⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16775656⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16775664⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word4 :=
  ((readMem {} ⟨none, 16775672⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word5 :=
  ((readMem {} ⟨none, 16775680⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word6 :=
  ((readMem {} ⟨none, 16775688⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word7 :=
  ((readMem {} ⟨none, 16775696⟩ frame.res.st.mem).getD (.c 0, [])).1

private def frameExpr (i : Fin 8) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | 3 => word3.res
  | 4 => word4.res
  | 5 => word5.res
  | 6 => word6.res
  | _ => word7.res

private theorem frame_read (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (16775640+8*i.val)⟩ frame.res.st.mem =
      some (frameExpr i, []) := by
  fin_cases i <;> first
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word0
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word1
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word2
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word3
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word4
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word5
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word6
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word7

theorem frame_word (s : MachineState) (i : Fin 8)
    (hstep : high32 (s.getMem 16777088#64) >>> 7 = 0) :
    (frame.res.toState s).getMem (BitVec.ofNat 64 (16775640+8*i.val)) =
      (chainQuery s).2.extractLsb' (64*i.val) 64 := by
  have h := Result.toState_getMem_of_read frame.res s (frame_read i) (by simp [Oblig.all])
  change (frame.res.toState s).getMem (BitVec.ofNat 64 (16775640+8*i.val)) = (frameExpr i).eval s at h
  rw [h]
  have h15 : high32 (s.getMem 16777088#64) >>> 15 = 0 := by
    rw [show 15 = 7+8 by decide, BitVec.shiftRight_add, hstep]
    rfl
  dsimp only [chainQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress]
  rw [hstep, h15]
  dsimp only [low32, high32]
  fin_cases i <;>
    norm_num [frameExpr, word0.res, word1.res, word2.res, word3.res, word4.res,
      word5.res, word6.res, word7.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
      StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset] <;>
    try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

end ShrincsGolfCandidate.ShrincsWotsChainFrame
#print axioms ShrincsGolfCandidate.ShrincsWotsChainFrame.frame_word
