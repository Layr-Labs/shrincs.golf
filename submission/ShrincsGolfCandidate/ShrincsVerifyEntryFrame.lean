import ShrincsGolfCandidate.ShrincsMachine
import ShrincsGolfCandidate.ShrincsRvTactic
import ShrincsGolfCandidate.ShrincsRvBytes

/-!
# Compiled verifier entry and message-digest request

The entry execution starts at PC 4096 with the contract's empty-data stack
pointer. All input bytes and other registers remain symbolic.
-/

namespace ShrincsGolfCandidate.ShrincsVerifyEntry
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp OracleSpec

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16777216) }

shrincs_block prepare :=
  pathRun {} ShrincsMachine.verifyImage 0 2000 4096 entry

theorem prepare_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 4096) 595 595
      (prepare.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 0 s _ _ _ _
    prepare (by simp [prepare.res, Oblig.holds])).1

/-- Payload in wire order: randomizer, fixed public seed, public root, message. -/
def payload (s : MachineState) : Bytes 80 :=
  (s.getMem 216 ++ s.getMem 208 ++ s.getMem 200 ++ s.getMem 192) ++
    (s.getMem 168 ++ s.getMem 160) ++
    0x2f2e2d2c2b2a29282726252423222120#128 ++ (s.getMem 232 ++ s.getMem 224)

def digestQuery (s : MachineState) : Query := ShrincsOracleWire.encode 3 (payload s)

/-- The hash frame above the inputs is still zero (fresh stack). -/
def ZeroFrame (s : MachineState) : Prop :=
  ∀ k : Nat, k < 16 → s.getMem (BitVec.ofNat 64 (16776424 + 8 * k)) = 0

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16776424⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16776432⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16776440⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16776448⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word4 :=
  ((readMem {} ⟨none, 16776456⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word5 :=
  ((readMem {} ⟨none, 16776464⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word6 :=
  ((readMem {} ⟨none, 16776472⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word7 :=
  ((readMem {} ⟨none, 16776480⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word8 :=
  ((readMem {} ⟨none, 16776488⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word9 :=
  ((readMem {} ⟨none, 16776496⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word10 :=
  ((readMem {} ⟨none, 16776504⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word11 :=
  ((readMem {} ⟨none, 16776512⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word12 :=
  ((readMem {} ⟨none, 16776520⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word13 :=
  ((readMem {} ⟨none, 16776528⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word14 :=
  ((readMem {} ⟨none, 16776536⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word15 :=
  ((readMem {} ⟨none, 16776544⟩ prepare.res.st.mem).getD (.c 0, [])).1

private def frameExpr (i : Fin 16) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | 3 => word3.res
  | 4 => word4.res
  | 5 => word5.res
  | 6 => word6.res
  | 7 => word7.res
  | 8 => word8.res
  | 9 => word9.res
  | 10 => word10.res
  | 11 => word11.res
  | 12 => word12.res
  | 13 => word13.res
  | 14 => word14.res
  | _ => word15.res

private theorem frame_read (i : Fin 16) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776424 + 8 * i.val)⟩ prepare.res.st.mem =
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
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word8
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word9
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word10
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word11
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word12
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word13
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word14
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word15

/-- Every aligned word in the prepared frame has the specified input bits. -/
theorem prepare_word (s : MachineState) (hz : ZeroFrame s) (i : Fin 16) :
    (prepare.res.toState s).getMem (BitVec.ofNat 64 (16776424 + 8 * i.val)) =
      (digestQuery s).2.extractLsb' (64 * i.val) 64 := by
  have h := Result.toState_getMem_of_read prepare.res s (frame_read i) (by simp [Oblig.all])
  change (prepare.res.toState s).getMem (BitVec.ofNat 64 (16776424 + 8 * i.val)) =
    (frameExpr i).eval s at h
  rw [h]
  have z0 : s.getMem 16776424#64 = 0 := hz 0 (by decide)
  have z1 : s.getMem 16776432#64 = 0 := hz 1 (by decide)
  have z2 : s.getMem 16776440#64 = 0 := hz 2 (by decide)
  have z3 : s.getMem 16776448#64 = 0 := hz 3 (by decide)
  have z4 : s.getMem 16776456#64 = 0 := hz 4 (by decide)
  have z5 : s.getMem 16776464#64 = 0 := hz 5 (by decide)
  have z6 : s.getMem 16776472#64 = 0 := hz 6 (by decide)
  have z7 : s.getMem 16776480#64 = 0 := hz 7 (by decide)
  have z8 : s.getMem 16776488#64 = 0 := hz 8 (by decide)
  have z9 : s.getMem 16776496#64 = 0 := hz 9 (by decide)
  have z10 : s.getMem 16776504#64 = 0 := hz 10 (by decide)
  have z11 : s.getMem 16776512#64 = 0 := hz 11 (by decide)
  have z12 : s.getMem 16776520#64 = 0 := hz 12 (by decide)
  have z13 : s.getMem 16776528#64 = 0 := hz 13 (by decide)
  have z14 : s.getMem 16776536#64 = 0 := hz 14 (by decide)
  have z15 : s.getMem 16776544#64 = 0 := hz 15 (by decide)
  dsimp only [digestQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, payload]
  fin_cases i <;>
    norm_num [frameExpr, word0.res, word1.res, word2.res, word3.res, word4.res, word5.res, word6.res, word7.res, word8.res, word9.res, word10.res, word11.res, word12.res, word13.res, word14.res, word15.res,
      E.eval, BinOp.eval, UnOp.eval, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset] <;>
    try simp only [extractByte, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]

theorem word_slices (x : BitVec 1024) :
    BitVec.ofNat 1024 (wordsToNat (List.ofFn fun i : Fin 16 =>
      x.extractLsb' (64 * i.val) 64)) = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  norm_num [List.ofFn_succ, List.ofFn_zero, wordsToNat, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow] at hx ⊢
  omega


end ShrincsGolfCandidate.ShrincsVerifyEntry

#print axioms ShrincsGolfCandidate.ShrincsVerifyEntry.prepare_word
