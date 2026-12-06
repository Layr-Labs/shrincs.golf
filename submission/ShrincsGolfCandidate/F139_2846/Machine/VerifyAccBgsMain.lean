import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsPrefix
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsRounds
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTopLoop
import ShrincsGolfCandidate.F139_2846.Machine.RvPath

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsMain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 8000

abbrev htEntry : Word := 0x10fc#64
abbrev htRanges : List (Nat × Nat) :=
  [(VerifyStart.stack.toNat + 16, VerifyStart.stack.toNat + 40)]
abbrev htClobbers : List Reg := [.x9, .x10, .x11, .x12, .x13, .x15]

/-- At the first HT iteration, the child's answer words and the decoded position are live. -/
structure HtEntry (s : MachineState) (pos : Fin BGS_POS) (child : BitVec 256) : Prop where
  pc_eq : s.pc = htEntry
  layer : s.getReg .x9 = 0#64
  child0 : s.getReg .x10 = child.extractLsb' 0 64
  child1 : s.getReg .x11 = child.extractLsb' 64 64
  child2 : s.getReg .x13 = child.extractLsb' 128 64
  child3 : s.getReg .x15 = child.extractLsb' 192 64
  position : s.getMem (VerifyStart.stack + 16#64) = BitVec.ofNat 64 pos.val
  answerPtr : s.getMem (VerifyStart.stack + 24#64) = 0x1180#64
  keyPtr : s.getMem (VerifyStart.stack + 32#64) = 0x1020#64

private def htState : SymState :=
  { SymState.init with regs := ((RegFile.init.set .x2 (.c VerifyStart.stack))
      |>.set .x8 (.c 0x1000#64)).set .x18 (.c 0x1180#64) }

shrincs_block toHt := pathRun {} verifyImage htEntry 13 0x10cc#64 htState

/-- Move from the BGS return to the first hypertree iteration without another hash. -/
theorem enter_ht (s : MachineState) (pos : Fin BGS_POS) (child : BitVec 256)
    (hpc : s.pc = 0x10cc#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hbase : s.getReg .x8 = 0x1000#64) (hptr : s.getReg .x18 = 0x1180#64)
    (hpos : s.getMem VerifyBgsEntry.decoded = BitVec.ofNat 64 pos.val) (ha : AnswerAt s child) :
    ∃ t, Steps verifyImage s 12 12 t ∧ HtEntry t pos child ∧
      MemEqOutside htRanges s t ∧ RegsPreserved htClobbers s t := by
  let t := toHt.res.toState s
  have hStart : htState.toState s 0x10cc#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact hbase.symm | exact hptr.symm
  have ho : ∀ o ∈ toHt.res.st.obl, o.holds s := by simp [toHt.res]
  have hs := (pathRun_sound {} verifyImage htEntry s 13 0x10cc#64 htState
    toHt.res toHt ho).1
  rw [hStart] at hs
  have hf : MemEqOutside htRanges s t := by
    apply SymState.memEqOutside
    intro kv hk p hp
    have hh := hp (VerifyStart.stack.toNat + 16, VerifyStart.stack.toNat + 40) (by simp)
    simp only [toHt.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> intro he <;> rw [he] at hh <;>
      simp only [Addr.eval] at hh <;> exact hh.elim (by decide) (by decide)
  refine ⟨t, hs, ⟨rfl, rfl, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hpos, rfl, rfl⟩, hf, ?_⟩
  have hr := SymState.regsPreserved (clob := [.x2, .x8, .x18] ++ htClobbers)
    (st := toHt.res.st) rfl s htEntry
  intro r hnr
  cases r <;> first | exact hsp.symm | exact hbase.symm | exact hptr.symm |
    exact hr _ (by decide) | exact (hnr (by decide)).elim

private abbrev bgsStack : Word := VerifyStart.stack - 288#64

private def returnState : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c bgsStack) }

shrincs_block returnBgs := symRunAux {} verify_block_2298 0x2298#64 16 returnState

/-- Restore the BGS caller's frame and enter the first hypertree iteration. -/
theorem return_to_ht (s : MachineState) (pos : Fin BGS_POS) (child : BitVec 256)
    (hpc : s.pc = 0x2298#64) (hsp : s.getReg .x2 = bgsStack)
    (hra : s.getMem (bgsStack + 0x118#64) = 0x10cc#64)
    (hbase : s.getMem (bgsStack + 0x110#64) = 0x1000#64)
    (hptr : s.getMem (bgsStack + 0x100#64) = 0x1180#64)
    (hcode : s.getMem (bgsStack + 0xe0#64) = 1#64)
    (hpos : s.getMem VerifyBgsEntry.decoded = BitVec.ofNat 64 pos.val) (ha : AnswerAt s child) :
    ∃ t, Steps verifyImage s 27 27 t ∧ HtEntry t pos child ∧
      t.getReg .x2 = VerifyStart.stack ∧ t.getReg .x22 = 1#64 ∧
      MemEqOutside htRanges s t := by
  let u := returnBgs.res.toState s
  have he : returnState.toState s 0x2298#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  have ho : ∀ o ∈ returnBgs.res.st.obl, o.holds s := by simp [returnBgs.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_2298 0x2298#64 16 returnState
    returnBgs.res returnBgs codeAt_verify_block_2298 ho).1
  rw [he] at hs
  have huPc : u.pc = 0x10cc#64 := by
    change (s.getMem (bgsStack + 0x118#64) &&& ~~~1#64) = _
    rw [hra]
    decide
  obtain ⟨t, hut, htAt, htMem, htRegs⟩ :=
    enter_ht u pos child huPc rfl hbase hptr hpos ha
  exact ⟨t, hs.trans hut, htAt, (htRegs .x2 (by decide)).trans rfl,
    (htRegs .x22 (by decide)).trans hcode, fun a h => htMem a h⟩

/-- From the last BGS round's root, merge the five owner-tree siblings and start the HT loop. -/
theorem top_to_ht (s : MachineState) (d : HMsgDecoded) (cur sib : NodeC) (siblings : Fin 4 → NodeM)
    (hpc : s.pc = 0x21a8#64) (hsp : s.getReg .x2 = bgsStack)
    (hra : s.getMem (bgsStack + 0x118#64) = 0x10cc#64)
    (hbase : s.getMem (bgsStack + 0x110#64) = 0x1000#64)
    (hanswer : s.getMem (bgsStack + 0x100#64) = 0x1180#64)
    (hcode : s.getMem (bgsStack + 0xe0#64) = 1#64)
    (hptr : s.getMem (bgsStack + 88#64) = VerifyBgsEntry.decoded)
    (hpos : s.getMem VerifyBgsEntry.decoded = BitVec.ofNat 64 d.pos.val)
    (hmask : s.getMem (bgsStack + 96#64) = 0x00ffffffffffffff#64)
    (hu : (s.getWord32 (VerifyBgsEntry.decoded + 8#64)).signExtend 64 = BitVec.ofNat 64 d.uInit.val)
    (hSib : VerifyAccBgsTopLoop.SiblingsAt s siblings)
    (hsib : KeygenChainStep.SlotAt s (WireSlots.chainAddr 49) sib)
    (h0 : s.getReg .x27 = (NodeSlots.chainSlot cur).1)
    (h1 : s.getReg .x23 = (NodeSlots.chainSlot cur).2.1)
    (h2 : s.getReg .x24 = (NodeSlots.chainSlot cur).2.2) :
    SimRun verifyImage s (VerifyBgsIdeal.top (BitVec.ofNat 64 d.pos.val) d.uInit sib siblings cur) 298
      (fun t a c => HtEntry t d.pos a ∧ t.getReg .x2 = VerifyStart.stack ∧ t.getReg .x22 = 1#64 ∧
        MemEqOutside (VerifyAccBgsTop.firstRanges ++ htRanges) s t ∧
        c.cycles ≤ 979 ∧ c.blocks = 5 ∧ c.calls = 5) := by
  have hTop := VerifyAccBgsTopLoop.top s d.uInit _ cur sib siblings hpc hsp
    hptr hpos hmask hu hSib hsib h0 h1 h2
  refine hTop.then_steps_var (M := 27) ?_
  rintro t a c ⟨htPc, htAns, htSp, htMem, hcyc, hb, hc⟩ _
  obtain ⟨v, hstep, hv, hvSp, hvCode, hvMem⟩ := return_to_ht t d.pos a htPc htSp
    ((htMem _ (by decide)).trans hra) ((htMem _ (by decide)).trans hbase)
    ((htMem _ (by decide)).trans hanswer) ((htMem _ (by decide)).trans hcode)
    ((htMem _ (by decide)).trans hpos) htAns
  exact ⟨27, 27, v, le_rfl, hstep, hv, hvSp, hvCode, htMem.append hvMem,
    by simp [ExecCost.add]; omega, by simpa [ExecCost.add], by simpa [ExecCost.add]⟩

/-- The state before the hypertree loop's first termination test. -/
structure HtLoopEntry (s : MachineState) (pos : Fin BGS_POS) (child : BitVec 256) : Prop where
  pc_eq : s.pc = 0x10f4#64
  stack : s.getReg .x2 = VerifyStart.stack
  layer : s.getReg .x9 = 0#64
  child0 : s.getReg .x10 = child.extractLsb' 0 64
  child1 : s.getReg .x11 = child.extractLsb' 64 64
  child2 : s.getReg .x13 = child.extractLsb' 128 64
  child3 : s.getReg .x15 = child.extractLsb' 192 64
  answerReg : s.getReg .x18 = 0x1180#64
  mask : s.getReg .x27 = 0xffffffff#64
  position : s.getMem (VerifyStart.stack + 16#64) = BitVec.ofNat 64 pos.val
  answerPtr : s.getMem (VerifyStart.stack + 24#64) = 0x1180#64
  keyPtr : s.getMem (VerifyStart.stack + 32#64) = 0x1020#64

shrincs_block htHeader := symRunAux {} verify_block_10cc 0x10cc#64 11 htState

private theorem return_to_ht_head (s : MachineState) (pos : Fin BGS_POS) (child : BitVec 256)
    (hpc : s.pc = 0x2298#64) (hsp : s.getReg .x2 = bgsStack)
    (hra : s.getMem (bgsStack + 0x118#64) = 0x10cc#64)
    (hbase : s.getMem (bgsStack + 0x110#64) = 0x1000#64)
    (hptr : s.getMem (bgsStack + 0x100#64) = 0x1180#64)
    (hmask : s.getMem (bgsStack + 0xb8#64) = 0xffffffff#64)
    (hpos : s.getMem VerifyBgsEntry.decoded = BitVec.ofNat 64 pos.val) (ha : AnswerAt s child) :
    ∃ t, Steps verifyImage s 25 25 t ∧ HtLoopEntry t pos child ∧ MemEqOutside htRanges s t := by
  let u := returnBgs.res.toState s
  have he : returnState.toState s 0x2298#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm
  have ho : ∀ o ∈ returnBgs.res.st.obl, o.holds s := by simp [returnBgs.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_2298 0x2298#64 16 returnState
    returnBgs.res returnBgs codeAt_verify_block_2298 ho).1
  rw [he] at hs
  have huPc : u.pc = 0x10cc#64 := by
    change (s.getMem (bgsStack + 0x118#64) &&& ~~~1#64) = _
    rw [hra]
    decide
  have hu : htState.toState u 0x10cc#64 = u := by
    refine MachineState.ext' ?_ rfl rfl huPc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hbase.symm | exact hptr.symm
  let t := htHeader.res.toState u
  have ht := (symRunAux_sound {} verifyImage u verify_block_10cc 0x10cc#64 11 htState
    htHeader.res htHeader codeAt_verify_block_10cc (by simp [htHeader.res])).1
  rw [hu] at ht
  refine ⟨t, hs.trans ht, ⟨rfl, rfl, rfl, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
    rfl, hmask, hpos, rfl, rfl⟩, ?_⟩
  apply SymState.memEqOutside u
  intro kv hk p hp
  have hh := hp (VerifyStart.stack.toNat + 16, VerifyStart.stack.toNat + 40) (by simp)
  simp only [htHeader.res, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> intro he <;> rw [he] at hh <;>
    simp only [Addr.eval] at hh <;> exact hh.elim (by decide) (by decide)

/-- Owner-tree simulation with the handoff at the hypertree loop head. -/
theorem top_to_ht_head (s : MachineState) (d : HMsgDecoded) (cur sib : NodeC)
    (siblings : Fin 4 → NodeM)
    (hpc : s.pc = 0x21a8#64) (hsp : s.getReg .x2 = bgsStack)
    (hra : s.getMem (bgsStack + 0x118#64) = 0x10cc#64)
    (hbase : s.getMem (bgsStack + 0x110#64) = 0x1000#64)
    (hanswer : s.getMem (bgsStack + 0x100#64) = 0x1180#64)
    (hsavedMask : s.getMem (bgsStack + 0xb8#64) = 0xffffffff#64)
    (hptr : s.getMem (bgsStack + 88#64) = VerifyBgsEntry.decoded)
    (hpos : s.getMem VerifyBgsEntry.decoded = BitVec.ofNat 64 d.pos.val)
    (hmask : s.getMem (bgsStack + 96#64) = 0x00ffffffffffffff#64)
    (hu : (s.getWord32 (VerifyBgsEntry.decoded + 8#64)).signExtend 64 = BitVec.ofNat 64 d.uInit.val)
    (hSib : VerifyAccBgsTopLoop.SiblingsAt s siblings)
    (hsib : KeygenChainStep.SlotAt s (WireSlots.chainAddr 49) sib)
    (h0 : s.getReg .x27 = (NodeSlots.chainSlot cur).1)
    (h1 : s.getReg .x23 = (NodeSlots.chainSlot cur).2.1)
    (h2 : s.getReg .x24 = (NodeSlots.chainSlot cur).2.2) :
    SimRun verifyImage s (VerifyBgsIdeal.top (BitVec.ofNat 64 d.pos.val) d.uInit sib siblings cur) 296
      (fun t a c => HtLoopEntry t d.pos a ∧
        MemEqOutside (VerifyAccBgsTop.firstRanges ++ htRanges) s t ∧
        c.cycles ≤ 977 ∧ c.blocks = 5 ∧ c.calls = 5) := by
  have hTop := VerifyAccBgsTopLoop.top s d.uInit _ cur sib siblings hpc hsp
    hptr hpos hmask hu hSib hsib h0 h1 h2
  refine hTop.then_steps_var (M := 25) ?_
  rintro t a c ⟨htPc, htAns, htSp, htMem, hcyc, hb, hc⟩ _
  obtain ⟨v, hstep, hv, hvMem⟩ := return_to_ht_head t d.pos a htPc htSp
    ((htMem _ (by decide)).trans hra) ((htMem _ (by decide)).trans hbase)
    ((htMem _ (by decide)).trans hanswer) ((htMem _ (by decide)).trans hsavedMask)
    ((htMem _ (by decide)).trans hpos) htAns
  exact ⟨25, 25, v, le_rfl, hstep, hv, htMem.append hvMem,
    by simp [ExecCost.add]; omega, by simpa [ExecCost.add], by simpa [ExecCost.add]⟩

open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopTrial (KeyAt)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsRounds (RoundEnd)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields (At)
open OracleComp

structure PhaseExit (s : MachineState) (pk : PublicKey) (sig : Sig) (d : HMsgDecoded)
    (payload : Nat) (child : BitVec 256) : Prop extends HtLoopEntry s d.pos child where
  payloadWord : s.getMem (VerifyStart.stack + 8#64) = BitVec.ofNat 64 payload
  savedReturn : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64
  key : KeyAt s pk
  data : RodataAt verifyImage s
  slots : WireSlots.At s (sigParts sig)
  counterBounds : CtrInBounds sig
  payloadBound : payload < BGS_T_MSG

private theorem top_siblings {s : MachineState} {sig : Sig} (h : WireSlots.At s (sigParts sig)) :
    VerifyAccBgsTopLoop.SiblingsAt s sig.uPath := by
  intro j
  fin_cases j <;> exact h.merkles _

abbrev bgsBudget : Nat := 126000

private theorem message_bounded (salt : Salt) (msg : Message) :
    AllQueriesBounded (qQuery (reqHMsgFolded salt msg)) :=
  ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩

attribute [local irreducible] AllQueriesBounded VerifyBgsIdeal.verify WireCodec.decodeSig
set_option maxHeartbeats 2000000

private theorem bgs_phase_run (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (s : MachineState) (a : BitVec 256) (_hv : (WireCodec.decodeSig raw).validTail = true)
    (_ha : hmsgValid a = true) (hpc : s.pc = 0x108c#64) (hAnswer : AnswerAt s a)
    (hsp : s.getReg .x2 = VerifyStart.stack) (hcode : s.getReg .x22 = 1#64)
    (hsaved : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64)
    (hloaded : Loaded s msg pk raw) (hslots : WireSlots.At s (sigParts (WireCodec.decodeSig raw))) :
    let sig := WireCodec.decodeSig raw
    let d := decodeHMsg a
    AllQueriesBounded (VerifyBgsIdeal.verify d sig.toBgsSig) ∧
      SimRun verifyImage s (VerifyBgsIdeal.verify d sig.toBgsSig) bgsBudget
        (fun t child c => PhaseExit t pk sig d (hmsgPayload a) child ∧
          c.cycles ≤ 125000 ∧ c.blocks = 540 ∧ c.calls = 540) := by
  dsimp only
  let sig := WireCodec.decodeSig raw
  let d := decodeHMsg a
  refine ⟨VerifyBgsIdeal.verify_bounded d sig.toBgsSig, ?_⟩
  change SimRun verifyImage s (VerifyBgsIdeal.verify d sig.toBgsSig) _ _
  rw [VerifyAccBgsModel.verify_eq]
  obtain ⟨u, n, cyc, hstep, hn, hcy, huPc, huSaved, huD, huCount, huSize, huBase, hu0, hu1, hu2, huPay, huMem⟩ :=
    VerifyAccBgsPrefix.run s a hpc hsp hcode hAnswer hloaded.data
  have huR : RoundEnd u 12 zeroNodeC := ⟨huPc, huCount, huSize, huBase, hu0, hu1, hu2⟩
  have huSlots := hslots.of_frame huMem (by decide)
  have huRo := rodata_frame huMem (by decide) (by decide) hloaded.data
  have hr := VerifyAccBgsRounds.run u d sig 12 zeroNodeC le_rfl huSaved huR huD huSlots huRo
  have hcount := VerifyAccBgsRounds.round_sum d sig
  have ht := hr.bind (m₂ := 296) (ideal₂ := VerifyBgsIdeal.top (tree d) d.uInit sig.uPath0 sig.uPath)
      (P₂ := fun _ _ _ t child c => PhaseExit t pk sig d (hmsgPayload a) child ∧
        c.cycles ≤ 977 ∧ c.blocks = 5 ∧ c.calls = 5) (by
    rintro v cur cost ⟨hvSave, hvR, hvMem, _, _, _⟩ _
    have hvD := digest_frame huD (body_frame hvMem)
    have hvSlots := huSlots.of_frame hvMem (by decide)
    have htop := top_to_ht_head v d cur sig.uPath0 sig.uPath hvR.pc hvSave.sp hvSave.ret
      hvSave.base hvSave.answer hvSave.mask hvSave.decoded hvD.pos hvSave.lowMask
      (VerifyAccBgsPrefix.initial_owner hvD) (top_siblings hvSlots) (hvSlots.chains 49) hvR.cur0 hvR.cur1 hvR.cur2
    refine htop.conseq le_rfl ?_
    rintro t child c ⟨hht, hMem, hCyc, hb, hc⟩ _
    have hAll := (huMem.append hvMem).append hMem
    refine ⟨⟨hht, ?_, (hAll _ (by decide)).trans hsaved, ?_,
      rodata_frame hAll (by decide) (by decide) hloaded.data, hslots.of_frame hAll (by decide),
      WireCodec.decode_ctr raw, Nat.mod_lt _ (by decide)⟩,
      hCyc, hb, hc⟩
    · exact (hMem _ (by decide)).trans ((hvMem _ (by decide)).trans huPay)
    · exact ⟨(hAll _ (by decide)).trans (hloaded.publicKey 0),
        (hAll _ (by decide)).trans (hloaded.publicKey 1)⟩)
  refine (SimRun.steps_then hstep ht).conseq (by
    change n + (5000 * 12 + 296) ≤ bgsBudget
    simp only [bgsBudget]
    omega) ?_
  rintro t child c ⟨_, ⟨v, cur, c₁, c₂, ⟨_, _, _, hcy₁, hb₁, hc₁⟩, _,
    ⟨htExit, htCy, htB, htC⟩, _, rfl⟩, _, rfl⟩ _
  refine ⟨htExit, ?_, ?_, ?_⟩ <;> simp only [ExecCost.add] <;> omega

/-- The accepted message path supplies the exact BGS oracle trace and the full
    layer-zero hypertree entry state. The folded-message query is charged by
    the caller. -/
theorem bgs_phase_after_message (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (s : MachineState) (a : BitVec 256) (_hv : (WireCodec.decodeSig raw).validTail = true)
    (_ha : hmsgValid a = true) (hpc : s.pc = 0x108c#64) (hAnswer : AnswerAt s a)
    (hsp : s.getReg .x2 = VerifyStart.stack) (hcode : s.getReg .x22 = 1#64)
    (hsaved : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64)
    (hloaded : Loaded s msg pk raw) (hslots : WireSlots.At s (sigParts (WireCodec.decodeSig raw))) :
    let sig := WireCodec.decodeSig raw
    let d := decodeHMsg a
    AllQueriesBounded (VerifyBgsIdeal.verify d sig.toBgsSig) ∧
      SimRun verifyImage s (VerifyBgsIdeal.verify d sig.toBgsSig) bgsBudget
        (fun t child c => PhaseExit t pk sig d (hmsgPayload a) child ∧
          c.cycles ≤ bgsBudget ∧ c.blocks = 540 ∧ c.calls = 540) := by
  dsimp only
  obtain ⟨hb, h⟩ := bgs_phase_run msg pk raw s a _hv _ha hpc hAnswer hsp hcode hsaved hloaded hslots
  refine ⟨hb, h.conseq le_rfl ?_⟩
  rintro t child c ⟨he, hcy, hblk, hcall⟩ _
  exact ⟨he, hcy.trans (by decide), hblk, hcall⟩

/-- Run the folded-message query and its validity check before the accepted
    BGS path, or reach the rejection halt if the message answer fails the check. -/
theorem bgs_phase_spec (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (s : MachineState) (hv : (WireCodec.decodeSig raw).validTail = true)
    (hpc : s.pc = 0x1058#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hc : s.getReg .x22 = 1#64) (hsaved : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64)
    (hload : Loaded s msg pk raw) (hslots : WireSlots.At s (sigParts (WireCodec.decodeSig raw))) :
    let sig := WireCodec.decodeSig raw
    let program := do
      let a ← qQuery (reqHMsgFolded sig.salt msg)
      if hmsgValid a then
        let child ← VerifyBgsIdeal.verify (decodeHMsg a) sig.toBgsSig
        return some (decodeHMsg a, hmsgPayload a, child)
      else return none
    AllQueriesBounded program ∧ SimRun verifyImage s program (70 + bgsBudget)
      (fun t out c => c.cycles ≤ bgsBudget ∧
        match out with
        | some (d, payload, child) => PhaseExit t pk sig d payload child ∧ c.blocks = 541 ∧ c.calls = 541
        | none => fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
            t.getReg .x10 = 1#64 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  dsimp only
  let sig := WireCodec.decodeSig raw
  constructor
  · refine allQueriesBounded_bind (message_bounded sig.salt msg) ?_
    intro a
    split
    · exact allQueriesBounded_bind (VerifyBgsIdeal.verify_bounded (decodeHMsg a) sig.toBgsSig)
        fun _ => allQueriesBounded_pure _
    · exact allQueriesBounded_pure _
  · obtain ⟨hs₀, hs₁, hs₂⟩ := hslots.salt
    have hm := VerifyMessage.checked s sig.salt msg hpc hsp hload.data hc hsaved hs₀ hs₁ hs₂
      (hload.message 0) (hload.message 1) (hload.message 2) (hload.message 3)
    refine hm.bind_accumulate (m₂ := bgsBudget) ?_
    rintro u a c₁ ⟨hcy, hb, hcall, hp⟩ _
    cases hvalid : hmsgValid a with
    | false =>
      simp only [hvalid, Bool.false_eq_true, if_false] at hp ⊢
      refine (SimRun.of_steps_val none (Steps.refl u)).conseq (Nat.zero_le _) ?_
      rintro t val c₂ ⟨rfl, rfl, rfl⟩ _
      exact ⟨by simp only [ExecCost.add, bgsBudget]; omega, hp.1, hp.2.1, hp.2.2,
        by simpa [ExecCost.add], by simpa [ExecCost.add]⟩
    | true =>
      simp only [hvalid, if_true] at hp ⊢
      obtain ⟨huPc, huAnswer, huRegs, huMem⟩ := hp
      have h := (bgs_phase_run msg pk raw u a hv hvalid huPc huAnswer
        ((huRegs _ (by decide)).trans hsp) ((huRegs _ (by decide)).trans hc)
        ((huMem _ (by decide)).trans hsaved) (hload.of_frame huMem (by decide) (by decide) (by decide))
        (hslots.of_frame huMem (by decide))).2
      have hmap := h.map (fun child => some (decodeHMsg a, hmsgPayload a, child))
      rw [map_eq_bind_pure_comp, Function.comp_def] at hmap
      refine hmap.conseq le_rfl ?_
      rintro t val c₂ ⟨child, ⟨hout, hcy₂, hb₂, hc₂⟩, rfl⟩ _
      exact ⟨by simp only [ExecCost.add, bgsBudget]; omega, hout,
        by simp [ExecCost.add, hb, hb₂], by simp [ExecCost.add, hcall, hc₂]⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsMain
