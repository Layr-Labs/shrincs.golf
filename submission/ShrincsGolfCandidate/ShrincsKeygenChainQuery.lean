import ShrincsGolfCandidate.ShrincsKeygenChainHelper
import ShrincsGolfCandidate.ShrincsRvBytes

/-! Exact raw request encoded by the compiled key-generation WOTS chain helper. -/
namespace ShrincsGolfCandidate.ShrincsKeygenChainQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenChainHelper
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def low32 (w : Word) : Word := (w.setWidth 32).signExtend 64
def high32 (w : Word) : Word := ((w >>> 32).setWidth 32).signExtend 64

def packedAddress (s : MachineState) : Bytes 10 :=
  (high32 (s.getMem 16770640#64) >>> 15).setWidth 8 ++
  (high32 (s.getMem 16770640#64) >>> 7).setWidth 8 ++
  (((s.getMem 16770616#64).setWidth 32).setWidth 64 |||
    (s.getMem 16770624#64 <<< 3) |||
    (low32 (s.getMem 16770632#64) <<< 39) |||
    (high32 (s.getMem 16770632#64) <<< 42) |||
    (low32 (s.getMem 16770640#64) <<< 51) |||
    (high32 (s.getMem 16770640#64) <<< 57))

def chainQuery (s : MachineState) : Query :=
  ShrincsOracleWire.encode (n := 42) 0
    ((s.getMem 16770608#64 ++ s.getMem 16770600#64) ++ packedAddress s ++
      0x2f2e2d2c2b2a29282726252423222120#128)

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16769352⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16769360⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16769368⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16769376⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word4 :=
  ((readMem {} ⟨none, 16769384⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word5 :=
  ((readMem {} ⟨none, 16769392⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word6 :=
  ((readMem {} ⟨none, 16769400⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word7 :=
  ((readMem {} ⟨none, 16769408⟩ frame.res.st.mem).getD (.c 0, [])).1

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
    readMem {} ⟨none, BitVec.ofNat 64 (16769352+8*i.val)⟩ frame.res.st.mem =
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

theorem frame_word (s : MachineState) (i : Fin 8) :
    (frame.res.toState s).getMem (BitVec.ofNat 64 (16769352+8*i.val)) =
      (chainQuery s).2.extractLsb' (64*i.val) 64 := by
  have h := Result.toState_getMem_of_read frame.res s (frame_read i) (by simp [Oblig.all])
  change (frame.res.toState s).getMem (BitVec.ofNat 64 (16769352+8*i.val)) = (frameExpr i).eval s at h
  rw [h]
  dsimp only [chainQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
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

private theorem word_slices (x : BitVec 512) :
    BitVec.ofNat 512 (wordsToNat (List.ofFn fun i : Fin 8 =>
      x.extractLsb' (64 * i.val) 64)) = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  norm_num [List.ofFn_succ, List.ofFn_zero, wordsToNat, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow] at hx ⊢
  omega

theorem frame_query (s : MachineState) : hashInput (frame.res.toState s) = chainQuery s := by
  have words : (frame.res.toState s).readWords 16769352 8 =
      List.ofFn (fun i : Fin 8 => (chainQuery s).2.extractLsb' (64 * i.val) 64) := by
    change [
      (frame.res.toState s).getMem 16769352#64,
      (frame.res.toState s).getMem 16769360#64,
      (frame.res.toState s).getMem 16769368#64,
      (frame.res.toState s).getMem 16769376#64,
      (frame.res.toState s).getMem 16769384#64,
      (frame.res.toState s).getMem 16769392#64,
      (frame.res.toState s).getMem 16769400#64,
      (frame.res.toState s).getMem 16769408#64
    ] = [
      (chainQuery s).2.extractLsb' 0 64,
      (chainQuery s).2.extractLsb' 64 64,
      (chainQuery s).2.extractLsb' 128 64,
      (chainQuery s).2.extractLsb' 192 64,
      (chainQuery s).2.extractLsb' 256 64,
      (chainQuery s).2.extractLsb' 320 64,
      (chainQuery s).2.extractLsb' 384 64,
      (chainQuery s).2.extractLsb' 448 64
    ]
    simp only [List.cons.injEq, and_true]
    exact ⟨frame_word s ⟨0, by decide⟩,
      frame_word s ⟨1, by decide⟩,
      frame_word s ⟨2, by decide⟩,
      frame_word s ⟨3, by decide⟩,
      frame_word s ⟨4, by decide⟩,
      frame_word s ⟨5, by decide⟩,
      frame_word s ⟨6, by decide⟩,
      frame_word s ⟨7, by decide⟩⟩
  rw [hashInput_eq_words (frame.res.toState s) 0 rfl (by decide)
    (by change 16769352 % 8 = 0; decide)]
  change queryOfWords 0 ((frame.res.toState s).readWords 16769352 8) = chainQuery s
  rw [words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = chainQuery s
  rw [word_slices]
  rfl

theorem execute_helper (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+161) (ShrincsKeygenChainHelper.helperEntry.toState s 5036) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (chainQuery s)
      (fun r : Execution => r.charge 460 1) <$>
        execute ShrincsMachine.keygenImage fuel (ShrincsKeygenChainHelper.returned s answer)) := by
  rw [ShrincsKeygenChainHelper.execute_helper, frame_query]

end ShrincsGolfCandidate.ShrincsKeygenChainQuery
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainQuery.frame_query
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainQuery.execute_helper
