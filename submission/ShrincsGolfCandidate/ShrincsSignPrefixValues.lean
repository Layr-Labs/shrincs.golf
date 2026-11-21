import ShrincsGolfCandidate.ShrincsSignLoadedInputs
import ShrincsGolfCandidate.ShrincsSignDigestQuery
import ShrincsGolfCandidate.ShrincsSignMessageHashExecution

/-! Values carried from signing's initial tree through the two prefix hashes. -/
namespace ShrincsGolfCandidate.ShrincsSignPrefixValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignDigestQuery (root randomizer message)
open ShrincsForsAuthStep (currentNode)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

shrincs_expr rootByte0 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x14
shrincs_expr rootByte1 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x28
shrincs_expr rootByte2 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x18
shrincs_expr rootByte3 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x17
shrincs_expr rootByte4 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x9
shrincs_expr rootByte5 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x29
shrincs_expr rootByte6 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x21
shrincs_expr rootByte7 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x6
shrincs_expr rootByte8 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x13
shrincs_expr rootByte9 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x15
shrincs_expr rootByte10 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x30
shrincs_expr rootByte11 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x20
shrincs_expr rootByte12 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x7
shrincs_expr rootByte13 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x8
shrincs_expr rootByte14 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x16
shrincs_expr rootByte15 := ShrincsSignRandomizerFrame.prepare.res.st.regs.get .x19

theorem frame_root (s : MachineState) :
    root (ShrincsSignRandomizerFrame.prepare.res.toState s) = currentNode s := by
  simp only [root, currentNode, Result.toState_getReg]
  rw [rootByte0, rootByte1, rootByte2, rootByte3, rootByte4, rootByte5, rootByte6, rootByte7, rootByte8, rootByte9, rootByte10, rootByte11, rootByte12, rootByte13, rootByte14, rootByte15]
  norm_num [rootByte0.res, rootByte1.res, rootByte2.res, rootByte3.res, rootByte4.res, rootByte5.res, rootByte6.res, rootByte7.res, rootByte8.res, rootByte9.res, rootByte10.res, rootByte11.res, rootByte12.res, rootByte13.res, rootByte14.res, rootByte15.res,
    E.eval, BinOp.eval, UnOp.eval, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  try simp only [extractByte, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp

def afterRandomizer (s : MachineState) (a : BitVec 256) : MachineState :=
  writeHash (ShrincsSignRandomizerFrame.prepare.res.toState s) a

theorem after_memory (s : MachineState) (a : BitVec 256) (addr : Word)
    (h0 : addr ≠ 16776344#64) (h1 : addr ≠ 16776352#64)
    (h2 : addr ≠ 16776360#64) (h3 : addr ≠ 16776368#64) :
    (afterRandomizer s a).getMem addr =
      (ShrincsSignRandomizerFrame.prepare.res.toState s).getMem addr := by
  change ((((ShrincsSignRandomizerFrame.prepare.res.toState s).setMem 16776344#64
    (a.extractLsb' 0 64)).setMem 16776352#64 (a.extractLsb' 64 64)).setMem
    16776360#64 (a.extractLsb' 128 64) |>.setMem
    16776368#64 (a.extractLsb' 192 64)).getMem addr = _
  simp only [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2,
    MachineState.getMem_setMem_ne h1, MachineState.getMem_setMem_ne h0]

theorem after_root (s : MachineState) (a : BitVec 256) :
    root (afterRandomizer s a) = currentNode s := by
  have h : root (afterRandomizer s a) = root (ShrincsSignRandomizerFrame.prepare.res.toState s) := rfl
  exact h.trans (frame_root s)

theorem after_randomizer (s : MachineState) (a : BitVec 256) :
    randomizer (afterRandomizer s a) = a.extractLsb' 0 128 := by
  have hw (i : Fin 2) : (afterRandomizer s a).getMem (BitVec.ofNat 64 (16776344+8*i.val)) =
      a.extractLsb' (64*i.val) 64 := by
    change ((((ShrincsSignRandomizerFrame.prepare.res.toState s).setMem 16776344#64
      (a.extractLsb' 0 64)).setMem 16776352#64 (a.extractLsb' 64 64)).setMem
      16776360#64 (a.extractLsb' 128 64) |>.setMem
      16776368#64 (a.extractLsb' 192 64)).getMem _ = _
    fin_cases i <;> norm_num only [Nat.reduceMul, Nat.reduceAdd] <;>
      simp (disch := decide) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]
  have h0 : (afterRandomizer s a).getMem 16776344#64 = a.extractLsb' 0 64 := hw ⟨0, by decide⟩
  have h1 : (afterRandomizer s a).getMem 16776352#64 = a.extractLsb' 64 64 := hw ⟨1, by decide⟩
  have h := congrArg₂ (fun hi lo : Word => hi ++ lo) h1 h0
  have hx : a.extractLsb' 64 64 ++ a.extractLsb' 0 64 = a.extractLsb' 0 128 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)
  exact h.trans hx

theorem frame_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignRandomizerFrame.prepare.res.toState s).getMem addr = s.getMem addr := by
  apply ShrincsForsAuthInputMemory.preserves_input _ _ s addr ha
  shrincs_eval

theorem after_input (s : MachineState) (a : BitVec 256) (addr : Word) (ha : addr.toNat < 6000) :
    (afterRandomizer s a).getMem addr = s.getMem addr := by
  have ne (n : Word) (hn : 6000 ≤ n.toNat) : addr ≠ n := by
    intro h
    subst addr
    omega
  exact (after_memory s a addr (ne _ (by decide)) (ne _ (by decide))
    (ne _ (by decide)) (ne _ (by decide))).trans (frame_input s addr ha)

theorem after_message (s : MachineState) (a : BitVec 256) :
    message (afterRandomizer s a) = ShrincsSignRandomizerQuery.message s := by
  have h32 := congrArg₂ (fun hi lo : Word => hi ++ lo)
    (after_input s a 216 (by decide)) (after_input s a 208 (by decide))
  have h321 := congrArg₂ BitVec.append h32 (after_input s a 200 (by decide))
  have h := congrArg₂ BitVec.append h321 (after_input s a 192 (by decide))
  exact h

theorem query_after (s : MachineState) (a : BitVec 256) :
    hashInput (ShrincsSignDigestFrame.prepare.res.toState (afterRandomizer s a)) =
      ShrincsRawOracle.request (.publicHash (.hmsg (ShrincsBytes.unpack (a.extractLsb' 0 128))
        ShrincsMachine.publicSeed (ShrincsBytes.unpack (currentNode s))
        (ShrincsBytes.unpack (ShrincsSignRandomizerQuery.message s)).toList)) := by
  have h := congrArg₂ (fun (r : Bytes 16) (rest : Bytes 16 × Message) =>
    ShrincsRawOracle.request (.publicHash (.hmsg (ShrincsBytes.unpack r)
      ShrincsMachine.publicSeed (ShrincsBytes.unpack rest.1) (ShrincsBytes.unpack rest.2).toList)))
    (after_randomizer s a) (congrArg₂ Prod.mk (after_root s a) (after_message s a))
  exact (ShrincsSignDigestQuery.query (afterRandomizer s a)).trans h

theorem digest_query (hash : Hash) (sk : SecretKey) (msg : Message) :
    hashInput (ShrincsSignDigestFrame.prepare.res.toState
      (ShrincsSignMessageHashExecution.randomizer hash (ShrincsSignLoadedInputs.loaded sk msg))) =
      ShrincsRawOracle.request (.publicHash (.hmsg
        (ShrincsBytes.unpack ((hash (ShrincsRawOracle.request
          (.prfmsg (ShrincsCompact.randomizerSeed sk) ShrincsCompact.zeroRandomizer
            (ShrincsBytes.unpack msg).toList))).extractLsb' 0 128))
        ShrincsMachine.publicSeed
        (ShrincsBytes.unpack (currentNode (ShrincsSignRootExecution.result hash
          (ShrincsSignLoadedInputs.loaded sk msg))))
        (ShrincsBytes.unpack msg).toList)) := by
  let s := ShrincsSignRootExecution.result hash (ShrincsSignLoadedInputs.loaded sk msg)
  have hm := (ShrincsSignLoadedInputs.root_message hash (ShrincsSignLoadedInputs.loaded sk msg)).trans
    (ShrincsSignLoadedInputs.loaded_message sk msg)
  have h := congrArg₂ (fun (a : BitVec 256) (m : Message) =>
    ShrincsRawOracle.request (.publicHash (.hmsg (ShrincsBytes.unpack (a.extractLsb' 0 128))
      ShrincsMachine.publicSeed (ShrincsBytes.unpack (currentNode s)) (ShrincsBytes.unpack m).toList)))
    (ShrincsSignLoadedInputs.randomizer_answer hash sk msg) hm
  exact (query_after s (ShrincsSignRandomizerFrame.answer hash s)).trans h

end ShrincsGolfCandidate.ShrincsSignPrefixValues
#print axioms ShrincsGolfCandidate.ShrincsSignPrefixValues.digest_query
