import ShrincsGolfCandidate.ShrincsForsParsing
/-!
# First compiled FORS leaf-hash frame

Starting from the decoded digest, this path loads the first FORS secret value
and prepares its hash request. The entry fixes the stack pointer and the two
initial loop counters; digest-derived positions remain symbolic.
-/
namespace ShrincsGolfCandidate.ShrincsVerifyForsLeafFrame
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def entry : SymState :=
  { SymState.init with regs := ((RegFile.init.set .x2 (.c 16776288)).set .x20 (.c 0)).set .x21 (.c 0) }
shrincs_block firstLeaf := pathRun {} ShrincsMachine.verifyImage 0 2000 4596 entry
theorem first_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 4596) 176 176
      (firstLeaf.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 0 s _ _ _ _
    firstLeaf (by simp [firstLeaf.res, Oblig.holds])).1
#print axioms first_steps
shrincs_expr word0 :=
  ((readMem {} ⟨none, 16775640⟩ firstLeaf.res.st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16775648⟩ firstLeaf.res.st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16775656⟩ firstLeaf.res.st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16775664⟩ firstLeaf.res.st.mem).getD (.c 0, [])).1

shrincs_expr word4 :=
  ((readMem {} ⟨none, 16775672⟩ firstLeaf.res.st.mem).getD (.c 0, [])).1

shrincs_expr word5 :=
  ((readMem {} ⟨none, 16775680⟩ firstLeaf.res.st.mem).getD (.c 0, [])).1

shrincs_expr word6 :=
  ((readMem {} ⟨none, 16775688⟩ firstLeaf.res.st.mem).getD (.c 0, [])).1

shrincs_expr word7 :=
  ((readMem {} ⟨none, 16775696⟩ firstLeaf.res.st.mem).getD (.c 0, [])).1

def indexWord (s : MachineState) : Word :=
  ((s.getMem 16776304#64).setWidth 32).signExtend 64

def packedAddress (s : MachineState) : Bytes 10 :=
  (indexWord s >>> 15).setWidth 8 ++ (indexWord s >>> 7).setWidth 8 ++
    ((s.getReg .x8 <<< 3) ||| (3#64 <<< 39) |||
      (((s.getReg .x9).setWidth 32).signExtend 64 <<< 42) ||| (indexWord s <<< 57))

def leafQuery (s : MachineState) : Query :=
  ShrincsOracleWire.encode (n := 42) 0
    ((s.getMem 248#64 ++ s.getMem 240#64) ++ packedAddress s ++
      0x2f2e2d2c2b2a29282726252423222120#128)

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
    readMem {} ⟨none, BitVec.ofNat 64 (16775640 + 8 * i.val)⟩ firstLeaf.res.st.mem =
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

/-- All frame words, including the domain, length, address, leaf, and padding. -/
theorem frame_word (s : MachineState) (i : Fin 8) :
    (firstLeaf.res.toState s).getMem (BitVec.ofNat 64 (16775640 + 8 * i.val)) =
      (leafQuery s).2.extractLsb' (64 * i.val) 64 := by
  have h := Result.toState_getMem_of_read firstLeaf.res s (frame_read i) (by simp [Oblig.all])
  change (firstLeaf.res.toState s).getMem (BitVec.ofNat 64 (16775640 + 8 * i.val)) =
    (frameExpr i).eval s at h
  rw [h]
  dsimp only [leafQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks,
    packedAddress, indexWord]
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

end ShrincsGolfCandidate.ShrincsVerifyForsLeafFrame

#print axioms ShrincsGolfCandidate.ShrincsVerifyForsLeafFrame.frame_word
