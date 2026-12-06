import ShrincsGolfCandidate.F139_2846.Machine.EntryProof
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers
import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 8000

attribute [local irreducible] signRodataBytes

abbrev stack : Word := 0xfff5e0#64

structure Inputs (s : MachineState) (sk : SecretKey) (msg : Message) : Prop where
  secret : ∀ i : Fin 4, s.getMem (BitVec.ofNat 64 (8 * i.val)) = sk.extractLsb' (64 * i.val) 64
  message : ∀ i : Fin 4, s.getMem (48#64 + BitVec.ofNat 64 (8 * i.val)) = msg.extractLsb' (64 * i.val) 64
  rodata : RodataAt signImage s

private theorem loadWordOutside (s : MachineState) (base addr : Word) (v : Bytes 32)
    (hbase : base.toNat + 32 < 2 ^ 64)
    (hout : addr.toNat < base.toNat ∨ base.toNat + 32 ≤ addr.toNat) :
    (s.writeBytesAsWords base (bytes v)).getMem addr = s.getMem addr := by
  apply getMem_writeBytesAsWords_ne
  intro k hk he
  simp only [bytes, List.length_map, List.length_range] at hk
  have he' := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at he'
  omega

private theorem loadByteOutside (s : MachineState) (base addr : Word) (v : Bytes 32)
    (hbase : base.toNat + 32 < 2 ^ 64)
    (hout : base.toNat + 32 ≤ (alignToDword addr).toNat) :
    (s.writeBytesAsWords base (bytes v)).getByte addr = s.getByte addr := by
  unfold MachineState.getByte
  rw [loadWordOutside s base _ v hbase (Or.inr hout)]

theorem initial (sk : SecretKey) (msg : Message) :
    let s := initialState submission .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = signDataBase ∧ Inputs s sk msg := by
  let base := initialMachine.writeBytesAsWords signDataBase signImage.data
  let k := base.writeBytesAsWords 0#64 (bytes sk)
  let m := k.writeBytesAsWords 48#64 (bytes msg)
  have he : initialState submission .sign (sk, msg) = m.setReg .x2 signDataBase := by
    unfold initialState inputBuffers
    dsimp only [List.foldl, submission, f5Images, f5Layout]
    rw [dataBase_signT, signImageT_write]
  have hdata : dataBase signImage + signImage.data.length ≤ MEMORY_BYTES := by
    rw [dataBase_sign, show signImage.data.length = 2264 from signRodataBytes_length]
    decide
  have hro : RodataAt signImage base := by
    have hr := RodataAt.of_writeBytesAsWords initialMachine signImage hdata
    rwa [dataBase_sign] at hr
  dsimp only
  rw [he]
  refine ⟨?_, rfl, ⟨?_, ?_, ?_⟩⟩
  · change m.pc = _
    rw [show m.pc = k.pc from pc_writeBytesAsWords ..,
      show k.pc = base.pc from pc_writeBytesAsWords ..,
      show base.pc = initialMachine.pc from pc_writeBytesAsWords ..]
    rfl
  · intro i
    change m.getMem _ = _
    rw [loadWordOutside k 48#64 _ msg (by decide) (by fin_cases i <;> decide)]
    simpa only [BitVec.zero_add] using getMem_of_getByte k 0#64 sk (by decide) (by decide)
      (getByte_writeBytesAsWords_bytes base 0#64 sk (by decide) (by decide)) i.val
      (by have := i.isLt; omega)
  · intro i
    exact getMem_of_getByte m 48#64 msg (by decide) (by decide)
      (getByte_writeBytesAsWords_bytes k 48#64 msg (by decide) (by decide)) i.val
      (by have := i.isLt; omega)
  · intro i hi
    let a := BitVec.ofNat 64 (dataBase signImage + i)
    change m.getByte a = _
    have hi' : i < 2264 := by simpa only [signImage, signRodataBytes_length] using hi
    have ha : a.toNat = 0xfff720 + i := by
      dsimp only [a]
      rw [dataBase_sign, bv_ofNat_toNat_of_lt (by omega)]
    have hal : 80 ≤ (alignToDword a).toNat := by
      rw [alignToDword_toNat, ha]
      omega
    rw [loadByteOutside k 48#64 a msg (by decide) hal,
      loadByteOutside base 0#64 a sk (by decide) (by change 32 ≤ _; omega)]
    exact hro i hi

theorem Inputs.of_frame {s t : MachineState} {sk : SecretKey} {msg : Message}
    {ranges : List (Nat × Nat)} (h : Inputs s sk msg) (frame : MemEqOutside ranges s t)
    (low : ∀ r ∈ ranges, 80 ≤ r.1) (high : ∀ r ∈ ranges, r.2 ≤ 0xfff720)
    (aligned : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0) :
    Inputs t sk msg := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [frame _ (fun r hr => Or.inl (lt_of_lt_of_le (by fin_cases i <;> decide) (low r hr)))]
    exact h.secret i
  · intro i
    rw [frame _ (fun r hr => Or.inl (lt_of_lt_of_le (by fin_cases i <;> decide) (low r hr)))]
    exact h.message i
  · intro i hi
    have hi' : i < 2264 := by simpa only [signImage, signRodataBytes_length] using hi
    have ha : (BitVec.ofNat 64 (dataBase signImage + i)).toNat = 0xfff720 + i := by
      rw [dataBase_sign, bv_ofNat_toNat_of_lt (by omega)]
    exact (frame.getByte aligned _ (fun r hr => Or.inr (by rw [ha]; exact le_trans (high r hr) (by omega)))).trans
      (h.rodata i hi)

theorem Inputs.of_mem {s t : MachineState} {sk : SecretKey} {msg : Message}
    (h : Inputs s sk msg) (hm : t.mem = s.mem) : Inputs t sk msg := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; simpa only [MachineState.getMem, hm] using h.secret i
  · intro i; simpa only [MachineState.getMem, hm] using h.message i
  · intro i hi
    simpa only [MachineState.getByte, MachineState.getMem, hm] using h.rodata i hi

private def frameStart : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c signDataBase) }

shrincs_block prfBlock := symRunAux {} sign_block_1010 0x1010#64 36 frameStart

private theorem frameStart_eq (s : MachineState) (hpc : s.pc = 0x1010#64)
    (hsp : s.getReg .x2 = signDataBase) : frameStart.toState s 0x1010#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

abbrev prfFrame : List (Nat × Nat) := [(0x1000, 0x1040), (stack.toNat, signDataBase.toNat)]

structure AfterPrf (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : BitVec 256) (c : ExecCost) : Prop where
  pc : s.pc = 0x10a0#64
  sp : s.getReg .x2 = stack
  savedReturn : s.getMem 0xfff718#64 = 0x1008#64
  answerPointer : s.getReg .x8 = 0x1180#64
  queryPointer : s.getReg .x13 = 0x1000#64
  answer : AnswerAt s a
  inputs : Inputs s sk msg
  cost : c = ⟨38, 167, 1, 1⟩

private theorem prfQuery (s : MachineState) (sk : SecretKey) (msg : Message)
    (hi : Inputs s sk msg) :
    hashInput (prfBlock.res.toState s) = reqPrfMsg (skPrfOf sk) msg := by
  have h2 := hi.secret (2 : Fin 4)
  have h3 := hi.secret (3 : Fin 4)
  have hm0 := hi.message (0 : Fin 4)
  have hm1 := hi.message (1 : Fin 4)
  have hm2 := hi.message (2 : Fin 4)
  have hm3 := hi.message (3 : Fin 4)
  change s.getMem 16#64 = (skPrfOf sk).1 at h2
  change s.getMem 24#64 = (skPrfOf sk).2 at h3
  change s.getMem 48#64 = msg.extractLsb' 0 64 at hm0
  change s.getMem 56#64 = msg.extractLsb' 64 64 at hm1
  change s.getMem 64#64 = msg.extractLsb' 128 64 at hm2
  change s.getMem 72#64 = msg.extractLsb' 192 64 at hm3
  unfold reqPrfMsg
  apply hashInput_eq_qBlock1 _ 0x1000#64 rfl rfl (by decide) (by decide) <;>
    simp (config := {decide := true}) [prfBlock.res, memEval, Addr.eval,
      E.eval, h2, h3, hm0, hm1, hm2, hm3]

private theorem prfFrame_sound (s : MachineState) :
    MemEqOutside prfFrame s (prfBlock.res.toState s) := by
  have hStores : prfBlock.res.st.mem.all (fun kv =>
      kv.1.base.isNone &&
        (decide (0x1000 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0x1040) ||
          decide (stack.toNat ≤ kv.1.off.toNat ∧ kv.1.off.toNat < signDataBase.toNat))) = true := rfl
  apply SymState.memEqOutside
  intro kv hk addr hout he
  have hb := List.all_eq_true.mp hStores kv hk
  have hb' : kv.1.base = none := by simpa using (Bool.and_eq_true _ _).mp hb |>.1
  rw [show kv.1.eval s = kv.1.off by simp [Addr.eval, hb']] at he
  rw [he] at hout
  rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hb).2 with hl | hr
  · have h := hout (0x1000, 0x1040) (by simp [prfFrame])
    have hv := of_decide_eq_true hl
    exact h.elim (Nat.not_lt_of_ge hv.1) (Nat.not_le_of_lt hv.2)
  · have h := hout (stack.toNat, signDataBase.toNat) (by simp [prfFrame])
    have hv := of_decide_eq_true hr
    exact h.elim (Nat.not_lt_of_ge hv.1) (Nat.not_le_of_lt hv.2)

/-- The loader and main prologue issue PRF_MSG and preserve the original inputs. -/
theorem prf (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk, msg))
      (qQuery (reqPrfMsg (skPrfOf sk) msg)) 38 (AfterPrf · sk msg · ·) := by
  obtain ⟨hpc, hsp, hi⟩ := initial sk msg
  obtain ⟨u, hentry, huPc, huRa, huSp, huMem⟩ := EntryProof.enter .sign _ hpc
  have hiu := hi.of_mem huMem
  let v := prfBlock.res.toState u
  have ho : ∀ o ∈ prfBlock.res.st.obl, o.holds u := by simp [prfBlock.res]
  have hs := (symRunAux_sound {} signImage u sign_block_1010 0x1010#64 36 frameStart
    prfBlock.res prfBlock codeAt_sign_block_1010 ho).1
  rw [frameStart_eq u huPc (huSp.trans hsp)] at hs
  have he : fetch signImage v = some (.base .ECALL) :=
    (Base.CodeAt.fetch_at codeAt_sign_block_1010 35 _ rfl v rfl).trans decode_ecall
  have hv := hashArgumentsValid_of v 0x1000#64 0x1180#64 1 rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr := SimRun.steps_then (hentry.trans hs) (SimRun.of_hash he rfl hv (prfQuery u sk msg hiu))
  refine hr.conseq (by decide) ?_
  rintro t a c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  refine ⟨rfl, rfl, ?_, rfl, rfl, writeHash_getMem_words v a, ?_, rfl⟩
  · have hd : v.getReg .x12 = 0x1180#64 := rfl
    rw [writeHash_getMem_ne v a _ (by rw [hd]; decide) (by rw [hd]; decide)
      (by rw [hd]; decide) (by rw [hd]; decide),
      show v.getMem 0xfff718#64 = u.getReg .x1 from rfl, huRa]
  · have hframe := (prfFrame_sound u).append (writeHash_memEqOutside v a 0x1180#64 rfl (by decide))
    exact hiu.of_frame hframe (by decide) (by decide) (by decide)

shrincs_block treeCall := pathRun {} signImage sign_pc_xmss_tree 26 0x10a0#64 SymState.init

structure AtTopTree (s : MachineState) (sk : SecretKey) (msg : Message) (salt : Salt)
    (c : ExecCost) : Prop where
  pc : s.pc = sign_pc_xmss_tree
  sp : s.getReg .x2 = stack
  height : s.getReg .x10 = 8#64
  index : s.getReg .x11 = 1#64
  first : s.getReg .x12 = 0#64
  returnAddr : s.getReg .x1 = 0x1104#64
  savedReturn : s.getMem 0xfff718#64 = 0x1008#64
  saltLow : s.getReg .x19 = saltLo salt
  saltHigh : s.getReg .x20 = saltHi salt
  saltBit : s.getReg .x21 = BitVec.ofNat 64 (saltTop1 salt)
  answerPointer : s.getReg .x8 = 0x1180#64
  failCode : s.getReg .x9 = 1#64
  inputs : Inputs s sk msg
  cost : c = ⟨63, 201, 1, 1⟩

private theorem fixed_remu (w : Word) : rv64_remu w 139#64 = w % 139#64 := rfl

/-- Convert the PRF answer to a radix-139 salt and enter the upfront tree. -/
theorem start (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk, msg))
      ((qQuery (reqPrfMsg (skPrfOf sk) msg)).map saltOf) 63 (AtTopTree · sk msg · ·) := by
  have hrun := (prf sk msg).then_steps_var (M := 25)
    (Q := fun t a cost => AtTopTree t sk msg (saltOf a) cost) (by
      intro s a c h _
      have ho : ∀ o ∈ treeCall.res.st.obl, o.holds s := by
        simp (config := {decide := true}) [treeCall.res, Oblig.holds, E.eval, Addr.eval,
          h.answerPointer, h.queryPointer]
      obtain ⟨hst, _, _⟩ := pathRun_sound {} signImage sign_pc_xmss_tree s 26 0x10a0#64
        SymState.init treeCall.res treeCall ho
      rw [← h.pc, SymState.init_toState] at hst
      let t := treeCall.res.toState s
      obtain ⟨ha0, ha1, ha2, ha3⟩ := h.answer
      have hh := congrArg (fun w : Word × Word × Word => w.2.1) (chainSlot_answer a)
      have hb := congrArg (fun w : Word × Word × Word => w.2.2) (chainSlot_answer a)
      refine ⟨25, 34, t, le_rfl, hst, ⟨rfl, h.sp, rfl, rfl, rfl, rfl, h.savedReturn, ?_, ?_,
        ?_, h.answerPointer, rfl, h.inputs.of_mem rfl, ?_⟩⟩
      · change s.getMem (s.getReg .x13 + 384#64) = _
        rw [h.queryPointer, show (0x1000#64 : Word) + 384#64 = 0x1180#64 from rfl, ha0]
        rfl
      · simpa (config := {decide := true}) [t, treeCall.res, RegFile.get, E.eval, Addr.eval,
          BinOp.eval, h.answerPointer, ha1, ha2, ha3, fixed_remu, digitWord, chainSlot,
          saltOf, saltHi, BitVec.or_comm] using hh.symm
      · simpa (config := {decide := true}) [t, treeCall.res, RegFile.get, E.eval, Addr.eval,
          BinOp.eval, h.answerPointer, ha1, chainSlot, saltOf, saltTop1] using hb.symm
      · rw [h.cost]; rfl)
  exact (hrun.map saltOf).conseq le_rfl (by rintro t _ c ⟨_, hp, rfl⟩ _; exact hp)

end ShrincsGolfCandidate.F139_2846.Machine.SignStart
