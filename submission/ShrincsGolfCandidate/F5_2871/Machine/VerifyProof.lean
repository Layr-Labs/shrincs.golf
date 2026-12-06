import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.F5_2871.Machine.CommonSub
import ShrincsGolfCandidate.F5_2871.Machine.UnpackSigProof
import ShrincsGolfCandidate.F5_2871.Machine.BgsVerifyProof
import ShrincsGolfCandidate.F5_2871.Machine.HtVerifyProof
import ShrincsGolfCandidate.F5_2871.Machine.VerifyGate

/-!
# F5_2871 Top-Level `verify` RV64IM Refinement Proof (`VerifyProof.lean`)

Composes `unpackSig_spec`, folded 129-bit salt `H_MSG` hashing, the 2869 gate stub (`VF_CODE_gate`:
clears bits `48 .. 63` of `w0` and ors them into the unpacked `auth[3][7]`), `checkHMsg_spec` and
`decodeHMsg_spec` (on `hmsg &&& ~~~gateMask`), `bgsVerify_spec`, and `htVerify_spec` (on
`gateSpliceSig sig (gateRest hmsg)`) on `VF_CODE_start` (`0x1000#64`, 40 insns),
exporting:
- `verify_output`: `(evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).output = if verifyWireF h pk msg raw then some () else none`
- `verify_calls`: `Spec.hashCalls h (submission.run .verify (msg, pk, raw)) = verifyWireCallsF h msg raw`
- `verify_compressions`: `(evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions ≤ VERIFY_COMPS` (`2349 ≤ 2353`)
- `verify_cycles`: `(evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).cycles ≤ 573800`
- `verify_bounded`: `AllQueriesBounded (submission.run .verify (msg, pk, raw))`
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.SigCodec
open ShrincsGolfCandidate.F5_2871.Machine.BgsVerifyProof
open ShrincsGolfCandidate.F5_2871.Machine.HtVerifyProof
open ShrincsGolfCandidate.F5_2871.GateCarry
open ShrincsGolfCandidate.F5_2871.Machine.VerifyGate

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ### Section 1: Monadic Ideal `verifyIdeal` & Exact Semantic / Call / Boundedness Proofs -/

def verifyIdeal (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    OracleComp HashSpec Bool :=
  let sig := Wire.decodeSig raw
  if !sig.validTail then pure false
  else
    qQuery (reqHMsgFolded sig.salt msg) >>= fun hmsg =>
    if !hmsgAcceptW hmsg then pure false
    else
      let d := decodeHMsg hmsg
      bgsVerifyIdeal d (gateSpliceSig sig (gateRest hmsg)) >>= fun rBgs =>
      htVerifyIdeal d.pos.val pk rBgs (gateSpliceSig sig (gateRest hmsg))

theorem evalWithAnswerFn_verifyIdeal (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    evalWithAnswerFn h (verifyIdeal msg pk raw) = verifyWireF h pk msg raw := by
  have hdec : WireCodec.decodeSig raw = Wire.decodeSig raw := rfl
  unfold verifyIdeal verifyWireF verifyStructF
  rw [hdec]; dsimp only
  cases hvt : (Wire.decodeSig raw).validTail with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    cases hacc : hmsgAcceptW (h (reqHMsgFolded (Wire.decodeSig raw).salt msg)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bgsVerifyIdeal,
        evalWithAnswerFn_htVerifyIdeal _ _ _ _ _ (carryCleared_gateSpliceSig (Wire.decode_cleared raw) _)]
      have hg0 : gateTargetOf (((Wire.decodeSig raw).ht ⟨3, by decide⟩).auth authGate) = 0 := Wire.decode_gate raw
      simp only [verifyHtLayerTopF, hg0, ne_eq, not_true_eq_false, ↓reduceIte]
      rfl

theorem hashCalls_verifyIdeal (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    Spec.hashCalls h (verifyIdeal msg pk raw) = verifyWireCallsF h msg raw := by
  have hdec : WireCodec.decodeSig raw = Wire.decodeSig raw := rfl
  have hgc := Wire.decode_gate raw
  unfold verifyIdeal verifyWireCallsF verifyCallsF
  rw [hdec]; dsimp only
  cases hvt : (Wire.decodeSig raw).validTail with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hashCalls_bind, hashCalls_qQuery, evalWithAnswerFn_qQuery]
    cases hacc : hmsgAcceptW (h (reqHMsgFolded (Wire.decodeSig raw).salt msg)) with
    | false => simp only [Bool.not_false, ↓reduceIte, hashCalls_pure, Nat.add_zero]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hashCalls_bind, hashCalls_bgsVerifyIdeal, evalWithAnswerFn_bgsVerifyIdeal,
        hashCalls_htVerifyIdeal _ _ _ _ _ (carryCleared_gateSpliceSig (Wire.decode_cleared raw) _), ← Nat.add_assoc]
      have hg0 : gateTargetOf (((Wire.decodeSig raw).ht ⟨3, by decide⟩).auth authGate) = 0 := hgc
      simp only [verifyHtLayerTopF, hg0, ne_eq, not_true_eq_false, ↓reduceIte]
      rfl

theorem verifyIdeal_bounded (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    AllQueriesBounded (verifyIdeal msg pk raw) := by
  unfold verifyIdeal
  dsimp only
  split
  · exact trivial
  · refine allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun hmsg => ?_
    split
    · exact trivial
    · exact allQueriesBounded_bind (bgsVerifyIdeal_bounded _ _) fun rBgs =>
        htVerifyIdeal_bounded _ _ rBgs _

/-! ### Section 2: `VF_CODE_start` Symbolic Basic Blocks & Initial Memory Bridges -/

private theorem vfSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (VF_CODE_start.drop off).take len) (hlen : off + len ≤ VF_CODE_start.length) :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_VF_start off len hlen

private def vfBlkBr1 : List (BitVec 32) := (VF_CODE_start.drop 1).take 1
private def vfBlkHMsg : List (BitVec 32) := (VF_CODE_start.drop 2).take 24
private def vfBlkBr2 : List (BitVec 32) := (VF_CODE_start.drop 28).take 1
private def vfBlkBr3 : List (BitVec 32) := (VF_CODE_start.drop 32).take 1
private def vfBlkOk : List (BitVec 32) := (VF_CODE_start.drop 33).take 2
private def vfBlkFail : List (BitVec 32) := (VF_CODE_start.drop 36).take 2

shrincs_block vfSymBr1 := symRun {} vfBlkBr1 0x1000#64 4
shrincs_block vfSymHMsg := symRun {} vfBlkHMsg 0x1000#64 30
shrincs_block vfSymBr2 := symRun {} vfBlkBr2 0x1000#64 4
shrincs_block vfSymBr3 := symRun {} vfBlkBr3 0x1000#64 4
shrincs_block vfSymOk := symRun {} vfBlkOk 0x1000#64 4
shrincs_block vfSymFail := symRun {} vfBlkFail 0x1000#64 4

private theorem vfIndepBr1 : allPcIndep vfBlkBr1 = true := rfl
private theorem vfIndepHMsg : allPcIndep vfBlkHMsg = true := rfl
private theorem vfIndepBr2 : allPcIndep vfBlkBr2 = true := rfl
private theorem vfIndepBr3 : allPcIndep vfBlkBr3 = true := rfl
private theorem vfIndepOk : allPcIndep vfBlkOk = true := rfl
private theorem vfIndepFail : allPcIndep vfBlkFail = true := rfl

private theorem vfMemNilBr1 : vfSymBr1.res.st.mem = [] := rfl
private theorem vfMemNilBr2 : vfSymBr2.res.st.mem = [] := rfl
private theorem vfMemNilBr3 : vfSymBr3.res.st.mem = [] := rfl
private theorem vfMemNilOk : vfSymOk.res.st.mem = [] := rfl
private theorem vfMemNilFail : vfSymFail.res.st.mem = [] := rfl

/-- The 2869 gate stub `VF_CODE_gate` (`0x22a4`, 11 insns, ends with `j check_hmsg`). -/
private def vfBlkGate : List (BitVec 32) := VF_CODE_gate
shrincs_block vfSymGate := symRun {} vfBlkGate 0x1000#64 12
private theorem vfIndepGate : allPcIndep vfBlkGate = true := by decide

private theorem w0HMsgFolded_rv64 (salt : Salt) :
    (BitVec.ofNat 64 (saltTop1 salt) <<< 8) ||| 3#64 = w0HMsgFolded (saltTop1 salt) := by
  have htop : saltTop1 salt < 2 := by unfold saltTop1; exact Nat.mod_lt _ (by decide)
  have h1 : (BitVec.ofNat 64 (saltTop1 salt) <<< 8) ||| 3#64 =
      BitVec.ofNat 64 (3 + 2 ^ 8 * saltTop1 salt) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 3 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  rw [h1]; unfold w0HMsgFolded; rw [Nat.mod_eq_of_lt htop]

private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

private theorem verify_init_mem (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    let s0 := initialState submission .verify (msg, pk, raw)
    s0.pc = 0x1000#64 ∧
    s0.getReg .x2 = DATA_BASE ∧
    RodataAt s0 ∧
    readBuffer s0 80 SIG_BYTES = raw ∧
    s0.getMem 0x20#64 = (unpackNode16 pk).1 ∧
    s0.getMem 0x28#64 = (unpackNode16 pk).2 ∧
    s0.getMem 0x30#64 = msg.extractLsb' 0 64 ∧
    s0.getMem 0x38#64 = msg.extractLsb' 64 64 ∧
    s0.getMem 0x40#64 = msg.extractLsb' 128 64 ∧
    s0.getMem 0x48#64 = msg.extractLsb' 192 64 := by
  set s0 := initialState submission .verify (msg, pk, raw) with hs0
  have hfold : s0 = ((((Riscv.initialMachine.writeBytesAsWords DATA_BASE rodataBytes).writeBytesAsWords
      48#64 (bytes msg)).writeBytesAsWords 32#64 (bytes pk)).writeBytesAsWords
      80#64 (bytes raw)).setReg .x2 DATA_BASE := rfl
  set sA := Riscv.initialMachine.writeBytesAsWords DATA_BASE rodataBytes
  set sB := sA.writeBytesAsWords 48#64 (bytes msg)
  set sC := sB.writeBytesAsWords 32#64 (bytes pk)
  set sD := sC.writeBytesAsWords 80#64 (bytes raw)
  have hs0_eq : s0 = sD.setReg .x2 DATA_BASE := hfold
  have hpc0 : s0.pc = 0x1000#64 := by
    rw [hs0_eq]; change sD.pc = 0x1000#64
    simp only [sD, sC, sB, sA, pc_writeBytesAsWords]; rfl
  have hraw0 : readBuffer s0 80 SIG_BYTES = raw := by
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [readBuffer_getLsbD s0 80 SIG_BYTES bit hbit]
    have hbyte : s0.getByte (BitVec.ofNat 64 (80 + bit / 8)) = raw.extractLsb' (8 * (bit / 8)) 8 := by
      rw [hs0_eq]; change sD.getByte (BitVec.ofNat 64 (80 + bit / 8)) = _
      have := getByte_writeBytesAsWords_bytes sC 80#64 raw (by decide) (by decide) (bit / 8) (by unfold SIG_BYTES at hbit ⊢; omega)
      simpa only [show (80#64 : Word) + BitVec.ofNat 64 (bit / 8) = BitVec.ofNat 64 (80 + bit / 8) by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold SIG_BYTES at hbit; omega] using this
    rw [hbyte, BitVec.getLsbD_extractLsb']
    simp only [show bit % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (bit / 8) + bit % 8 = bit by omega]
  have hmemCD : ∀ a : Word, a.toNat < 80 → s0.getMem a = sC.getMem a := fun a ha => by
    rw [hs0_eq]; change sD.getMem a = sC.getMem a
    exact getMem_writeBytesAsWords_ne sC 80#64 (bytes raw) a fun k hk heq => by
      have := congrArg BitVec.toNat heq
      simp [bytes, SIG_BYTES] at hk
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hmemBC : ∀ a : Word, 48 ≤ a.toNat → a.toNat < 80 → sC.getMem a = sB.getMem a := fun a h1 h2 =>
    getMem_writeBytesAsWords_ne sB 32#64 (bytes pk) a fun k hk heq => by
      have := congrArg BitVec.toNat heq
      simp [bytes] at hk
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hpk_b : ∀ i < 16, sC.getByte (32#64 + BitVec.ofNat 64 i) = pk.extractLsb' (8 * i) 8 :=
    fun i hi => getByte_writeBytesAsWords_bytes sB 32#64 pk (by decide) (by decide) i hi
  have hmsg_b : ∀ i < 32, sB.getByte (48#64 + BitVec.ofNat 64 i) = msg.extractLsb' (8 * i) 8 :=
    fun i hi => getByte_writeBytesAsWords_bytes sA 48#64 msg (by decide) (by decide) i hi
  refine ⟨hpc0, rfl, rodataAt_initial_verify msg pk raw, hraw0,
    by rw [hmemCD 0x20#64 (by decide)]; simpa [unpackNode16] using getMem_of_getByte sC 32#64 pk (by decide) (by decide) hpk_b 0 (by decide),
    by rw [hmemCD 0x28#64 (by decide)]; simpa [unpackNode16] using getMem_of_getByte sC 32#64 pk (by decide) (by decide) hpk_b 1 (by decide),
    by rw [hmemCD 0x30#64 (by decide), hmemBC 0x30#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 0 (by decide),
    by rw [hmemCD 0x38#64 (by decide), hmemBC 0x38#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 1 (by decide),
    by rw [hmemCD 0x40#64 (by decide), hmemBC 0x40#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 2 (by decide),
    by rw [hmemCD 0x48#64 (by decide), hmemBC 0x48#64 (by decide) (by decide)]
       simpa using getMem_of_getByte sB 48#64 msg (by decide) (by decide) hmsg_b 3 (by decide)⟩

/-! ### Section 3: Full `verify_execSim` & Exported Verification Theorems -/

theorem verify_execSim (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    ExecSim
      (fun exec ok blks calls =>
        exec.exit = (if ok then .success else .failure) ∧
        exec.compressions ≤ VERIFY_COMPS ∧
        exec.cycles ≤ 573800 ∧
        blks ≤ VERIFY_COMPS ∧
        calls = calls)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify (msg, pk, raw)))
      (verifyIdeal msg pk raw) := by
  set s0 := initialState submission .verify (msg, pk, raw) with hs0
  set sig := Wire.decodeSig raw with hsig_def
  obtain ⟨hs0_pc, hs0_2, hro0, hraw0, hpk0_0, hpk8_0, hm0_0, hm8_0, hm16_0, hm24_0⟩ :=
    verify_init_mem msg pk raw
  -- Helper: from `ver_fail` (`0x1094`) to halt ECALL at `0x109c` with `t0 = 1, a0 = 1`
  have hfailHalt : ∀ (u : MachineState), u.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 36) →
      ∃ v, Steps verifyImage u 2 2 v ∧
        fetch verifyImage v = some (.base .ECALL) ∧ v.getReg .x5 = 1#64 ∧ v.getReg .x10 = 1#64 := fun u hupc => by
    have hst := symRun_reloc vfSymFail vfIndepFail (vfSub 36 2 vfBlkFail rfl (by decide)) u hupc
      (by simp [Result.obligs, vfSymFail.res, Oblig.all])
    set v := vfSymFail.res.st.toState u (vfSymFail.res.pc.eval u + ((0x1000#64 + BitVec.ofNat 64 (4 * 36)) - 0x1000#64)) with hv
    have hv_pc : v.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 38) := by rw [hv, SymState.toState_pc]; simp only [vfSymFail.res, E.eval]; decide
    refine ⟨v, Steps.of_eq hst (by simp [vfSymFail.res]) (by simp [vfSymFail.res]),
      by rw [CodeAt.fetch_at codeAt_VF_start 38 0x00000073#32 rfl v hv_pc, decode_ecall],
      by rw [hv, SymState.toState_getReg]; simp [vfSymFail.res, RegFile.get, E.eval],
      by rw [hv, SymState.toState_getReg]; simp [vfSymFail.res, RegFile.get, E.eval]⟩
  -- `[0]` JAL `unpack_sig`
  have hfjU : fetch verifyImage s0 = some (.base (.JAL .x1 1704#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_start 0 0x6a8000ef#32 rfl s0 hs0_pc]; rfl
  have hstJU := Steps.of_jal_ra hfjU
  set s0a := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 1704#21) with hs0a
  obtain ⟨stU, cycU, s1, hstU_le, hcycU_le, hstU, hs1_pc, hs1_10, hs1_sig, hregU, hmemU⟩ :=
    unpackSig_spec s0a (by change s0.pc + _ = _; rw [hs0_pc]; decide)
      (by rw [hs0a, jal_getReg_ne _ _ _ (by decide), hs0_2]) raw
      (by rw [← hraw0]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]; rfl)
  have hs1_pc' : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc, hs0a, jal_getReg_x1, hs0_pc]; decide
  -- `[1]` `bnez a0, ver_fail`
  have hstB1 := symRun_reloc vfSymBr1 vfIndepBr1 (vfSub 1 1 vfBlkBr1 rfl (by decide)) s1 hs1_pc'
    (by simp [Result.obligs, vfSymBr1.res, Oblig.all])
  set s2 := vfSymBr1.res.st.toState s1 (vfSymBr1.res.pc.eval s1 + ((0x1000#64 + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs2
  have hregB1 : ∀ r, s2.getReg r = s1.getReg r := fun r => by rw [hs2, SymState.toState_getReg]; cases r <;> rfl
  have hmemB1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vfMemNilBr1 s1 _
  have hsim : SimRun verifyImage s0 (verifyIdeal msg pk raw) 130000
      (fun t ok c =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
        c.steps ≤ 130000 ∧ c.cycles ≤ 573799 ∧ c.blocks ≤ VERIFY_COMPS) := by
    unfold verifyIdeal
    change SimRun verifyImage s0 (if !sig.validTail then pure false else _) 130000 _
    cases hvt : sig.validTail with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hs2_pc : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 36) := by
        rw [hs2, SymState.toState_pc]; simp only [vfSymBr1.res, E.eval, CmpOp.eval, bne, hs1_10, ← hsig_def, hvt, Bool.false_eq_true, ↓reduceIte]; decide
      obtain ⟨t, hstF, hft, ht5, ht10⟩ := hfailHalt s2 hs2_pc
      exact (SimRun.of_steps_val false (((hstJU.trans hstU).trans hstB1).trans hstF)).conseq
        (by simp [vfSymBr1.res]; omega) (by
        rintro t' ok c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hft, ht5, ht10, by simp [vfSymBr1.res]; omega, by simp [vfSymBr1.res]; omega, by dsimp only; unfold VERIFY_COMPS; omega⟩)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsig1 : SigInMem s1 sig := hs1_sig hvt
      have hsig2 : SigInMem s2 sig := SigInMem.of_memEqOutside hsig1 (ranges := []) (fun a _ => hmemB1 a) (fun _ h => by cases h)
      have hs2_pc : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
        rw [hs2, SymState.toState_pc]; simp only [vfSymBr1.res, E.eval, CmpOp.eval, bne, hs1_10, ← hsig_def, hvt, ↓reduceIte]; decide
      have hs2_2 : s2.getReg .x2 = DATA_BASE := by
        rw [hregB1, hregU .x2 (by decide), hs0a, jal_getReg_ne _ _ _ (by decide), hs0_2]
      have hmem02_lo : ∀ a : Word, a.toNat < 80 → s2.getMem a = s0.getMem a := fun a ha => by
        rw [hmemB1, hmemU a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> (left; simp only [ADDR_SALT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, US_SP_FRAME, BitVec.toNat_ofNat]; omega)),
          hs0a, jal_getMem]
      have hro2 : RodataAt s2 := hro0.of_memEqOutside
        (fun a ha => by rw [hmemB1, hmemU a ha, hs0a, jal_getMem])
        (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> decide)
      -- `[2..26]` prepare `reqHMsgFolded sig.salt msg`
      have hstHM := symRun_reloc vfSymHMsg vfIndepHMsg (vfSub 2 24 vfBlkHMsg rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, vfSymHMsg.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
      set s3 := vfSymHMsg.res.st.toState s2 (vfSymHMsg.res.pc.eval s2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs3
      have hs3_pc : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 26) := by
        rw [hs3, SymState.toState_pc]; simp only [vfSymHMsg.res, E.eval]; decide
      have hregHM : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
      have hmemHM : MemEqOutside hashBufRange s2 s3 := by
        rw [hs3]; apply SymState.memEqOutside s2 _
        intro kv hkv a ha; have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
        simp only [vfSymHMsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; have := congrArg BitVec.toNat heq; simp at h0 this; omega)
      have hf_ec : fetch verifyImage s3 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_VF_start 26 0x00000073#32 rfl s3 hs3_pc, decode_ecall]
      have hs3_5 : s3.getReg .x5 = 0#64 := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval]
      have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs3_11 : s3.getReg .x11 = 64#64 := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval]
      have hs3_12 : s3.getReg .x12 = ADDR_DIG := by simp [hs3, vfSymHMsg.res, RegFile.get, E.eval, ADDR_DIG]
      have hv_ec : hashArgumentsValid s3 = true :=
        hashArgumentsValid_of s3 ADDR_HBUF ADDR_DIG 1 hs3_10 hs3_11 hs3_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hq_ec : hashInput s3 = reqHMsgFolded sig.salt msg := by
        unfold reqHMsgFolded
        apply hashInput_eq_qBlock1 s3 ADDR_HBUF hs3_10 hs3_11 (by decide) (by decide)
        · rw [hs3, SymState.toState_getMem]
          simp only [vfSymHMsg.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF,
            show (4272#64 : Word) = ADDR_SALT + 16#64 from rfl, hsig2.2.2.2.2.1,
            show (8#64 : Word).toNat % 64 = 8 from rfl, ↓reduceIte]
          exact w0HMsgFolded_rv64 sig.salt
        · rw [hs3, SymState.toState_getMem]; simp [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
        · rw [hs3, SymState.toState_getMem]
          simp only [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
            show (4256#64 : Word) = ADDR_SALT from rfl, hsig2.2.2.1, BitVec.add_zero, ↓reduceIte]
          rfl
        · rw [hs3, SymState.toState_getMem]
          simp only [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
            show (4264#64 : Word) = ADDR_SALT + 8#64 from rfl, hsig2.2.2.2.1, ↓reduceIte]
          rfl
        · rw [hs3, SymState.toState_getMem]; simp [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem02_lo 0x30#64 (by decide), hs0, hm0_0]
        · rw [hs3, SymState.toState_getMem]; simp [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem02_lo 0x38#64 (by decide), hs0, hm8_0]
        · rw [hs3, SymState.toState_getMem]; simp [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem02_lo 0x40#64 (by decide), hs0, hm16_0]
        · rw [hs3, SymState.toState_getMem]; simp [vfSymHMsg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem02_lo 0x48#64 (by decide), hs0, hm24_0]
      have hpreHash := SimRun.steps_then (((hstJU.trans hstU).trans hstB1).trans hstHM)
        (SimRun.of_hash hf_ec hs3_5 hv_ec hq_ec)
      refine (SimRun.bind_flat hpreHash (m₂ := 90000) (fun s4 hmsg c1 hP1 _ => by
        obtain ⟨c1', ⟨rfl, rfl⟩, _, hc1_eq⟩ := hP1
        have hs4_pc : (writeHash s3 hmsg).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 27) := by
          rw [writeHash_pc, hs3_pc]; decide
        have hmem24 : MemEqOutside [(0x1000, 0x1080)] s2 (writeHash s3 hmsg) := fun a ha => by
          have h0 := ha (0x1000, 0x1080) (by simp)
          rw [writeHash_getMem_ne s3 hmsg a, hmemHM a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; omega)]
          all_goals (rw [hs3_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_DIG] at this; omega)
        have hro4 : RodataAt (writeHash s3 hmsg) := hro2.of_memEqOutside hmem24 (fun rng hrng => by simp at hrng; subst hrng; decide)
        have hsig4 : SigInMem (writeHash s3 hmsg) sig := SigInMem.of_memEqOutside hsig2 hmem24 (fun rng hrng => by simp at hrng; subst hrng; decide)
        have hw4 := writeHash_getMem_words s3 hmsg; rw [hs3_12] at hw4
        -- `[28]` JAL `gate` (`0x22a4`): clear the gate bits of `w0`, or them into `auth[3][7].lo`,
        -- then tail-call `check_hmsg` (which returns to `[29]`)
        have hfjC : fetch verifyImage (writeHash s3 hmsg) = some (.base (.JAL .x1 4604#21)) := by
          rw [CodeAt.fetch_at codeAt_VF_start 27 0x1fc010ef#32 rfl _ hs4_pc]; rfl
        have hstJC := Steps.of_jal_ra hfjC
        set s4a := ((writeHash s3 hmsg).setReg .x1 ((writeHash s3 hmsg).pc + 4#64)).setPC ((writeHash s3 hmsg).pc + signExtend21 4604#21) with hs4a
        have hs4a_pc : s4a.pc = 0x2268#64 := by
          change (writeHash s3 hmsg).pc + _ = _; rw [hs4_pc]; decide
        have hmem4a : ∀ a, s4a.getMem a = (writeHash s3 hmsg).getMem a := fun a => by rw [hs4a, jal_getMem]
        have hstG := symRun_reloc vfSymGate vfIndepGate codeAt_VF_gate s4a hs4a_pc
          (by simp [Result.obligs, vfSymGate.res, Oblig.all])
        set s4b := vfSymGate.res.st.toState s4a (vfSymGate.res.pc.eval s4a + (0x2268#64 - 0x1000#64)) with hs4b
        have hs4b_pc : s4b.pc = 0x12bc#64 := by
          rw [hs4b, SymState.toState_pc]; simp only [vfSymGate.res, E.eval]; decide
        have hregG : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s4a s4b := SymState.regsPreserved (by decide) s4a _
        have hw0a : s4a.getMem ADDR_DIG = hmsg.extractLsb' 0 64 := by rw [hmem4a]; exact hw4.1
        -- the stub's two stores, restated with this file's address literals (defeq to the reflected ones)
        have hGval : ∀ a, s4b.getMem a =
            if a = ADDR_GATE_NODE then s4a.getMem ADDR_GATE_NODE ||| (s4a.getMem ADDR_DIG >>> 48)
            else if a = ADDR_DIG then (s4a.getMem ADDR_DIG <<< 16) >>> 16 else s4a.getMem a := fun a => by
          rw [hs4b, SymState.toState_getMem]; rfl
        have hmemGo : ∀ a : Word, a ≠ ADDR_GATE_NODE → a ≠ ADDR_DIG → s4b.getMem a = s4a.getMem a := fun a h1 h2 => by
          rw [hGval, if_neg h1, if_neg h2]
        have hmemGr : MemEqOutside [(0x1060, 0x1068), (0x3620, 0x3628)] s4a s4b := fun a ha => by
          have h1 := ha (0x1060, 0x1068) (by decide); have h2 := ha (0x3620, 0x3628) (by decide)
          refine hmemGo a (fun heq => ?_) (fun heq => ?_)
          · subst heq; simp [ADDR_GATE_NODE] at h2
          · subst heq; simp [ADDR_DIG] at h1
        have hw4b0 : s4b.getMem ADDR_DIG = (hmsg &&& ~~~gateMask).extractLsb' 0 64 := by
          rw [hGval, if_neg (show ADDR_DIG ≠ ADDR_GATE_NODE by decide), if_pos rfl, hw0a, hmsgW_word0]
        have hw4b1 : s4b.getMem (ADDR_DIG + 8#64) = (hmsg &&& ~~~gateMask).extractLsb' 64 64 := by
          rw [hmemGo _ (by decide) (by decide), hmem4a, hmsgW_word hmsg 64 (by decide) (by decide)]; exact hw4.2.1
        have hw4b2 : s4b.getMem (ADDR_DIG + 16#64) = (hmsg &&& ~~~gateMask).extractLsb' 128 64 := by
          rw [hmemGo _ (by decide) (by decide), hmem4a, hmsgW_word hmsg 128 (by decide) (by decide)]; exact hw4.2.2.1
        have hw4b3 : s4b.getMem (ADDR_DIG + 24#64) = (hmsg &&& ~~~gateMask).extractLsb' 192 64 := by
          rw [hmemGo _ (by decide) (by decide), hmem4a, hmsgW_word hmsg 192 (by decide) (by decide)]; exact hw4.2.2.2
        have hlo : s4b.getMem ADDR_GATE_NODE = s4a.getMem ADDR_GATE_NODE ||| BitVec.ofNat 64 (gateRest hmsg % 2 ^ 16) := by
          rw [hGval, if_pos rfl, hw0a, w0_shr48]
        set sig' := gateSpliceSig sig (gateRest hmsg) with hsig'_def
        have hsig4b : SigInMem s4b sig' :=
          SigInMem.gateSplice (gateRest hmsg)
            (SigInMem.of_memEqOutside (ranges := []) hsig4 (fun a _ => hmem4a a) (fun _ h => by cases h)) hlo hmemGo
        have hro4b : RodataAt s4b := (rodataAt_of_memEq hro4 hmem4a).of_memEqOutside hmemGr
          (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
        obtain ⟨stC, s5, hstC_le, hstC, hs5_pc, hs5_10, hregC, hmemC⟩ :=
          checkHMsg_spec codeAt_VF_check_hmsg s4b hro4b hs4b_pc (hmsg &&& ~~~gateMask) hw4b0 hw4b2 hw4b3
        have hs5_pc' : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 28) := by
          rw [hs5_pc, hregG .x1 (by decide), hs4a, jal_getReg_x1, hs4_pc]; decide
        -- `[29]` `beqz a0, ver_fail`
        have hstB2 := symRun_reloc vfSymBr2 vfIndepBr2 (vfSub 28 1 vfBlkBr2 rfl (by decide)) s5 hs5_pc'
          (by simp [Result.obligs, vfSymBr2.res, Oblig.all])
        set s6 := vfSymBr2.res.st.toState s5 (vfSymBr2.res.pc.eval s5 + ((0x1000#64 + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hs6
        have hregB2 : ∀ r, s6.getReg r = s5.getReg r := fun r => by rw [hs6, SymState.toState_getReg]; cases r <;> rfl
        have hmemB2 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil vfMemNilBr2 s5 _
        have hmem46 : ∀ a, s6.getMem a = s4b.getMem a := fun a => (hmemB2 a).trans (hmemC a)
        cases hacc : hmsgAcceptW hmsg with
        | false =>
          have hacc' : hmsgAccept (hmsg &&& ~~~gateMask) = false := hacc
          simp only [Bool.not_false, ↓reduceIte]
          have hs6_pc : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 36) := by
            rw [hs6, SymState.toState_pc]; simp only [vfSymBr2.res, E.eval, CmpOp.eval, bne, hs5_10, hacc', Bool.false_eq_true, ↓reduceIte]; decide
          obtain ⟨t, hstF, hft, ht5, ht10⟩ := hfailHalt s6 hs6_pc
          exact (SimRun.of_steps_val false ((((hstJC.trans hstG).trans hstC).trans hstB2).trans hstF)).conseq
            (by simp [vfSymBr2.res, vfSymGate.res]; omega) (by
            rintro t' ok c2 ⟨rfl, rfl, rfl⟩ _
            exact ⟨hft, ht5, ht10,
              by rw [hc1_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res, vfSymGate.res]; omega,
              by rw [hc1_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res, vfSymGate.res, ORACLE_QUERY_RISCV_CYCLES, reqHMsgFolded, qBlock1, Query.blocks]; omega,
              by rw [hc1_eq]; simp only [ExecCost.add, reqHMsgFolded, qBlock1, Query.blocks, VERIFY_COMPS]; omega⟩)
        | true =>
          have hacc' : hmsgAccept (hmsg &&& ~~~gateMask) = true := hacc
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hs6_pc : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 29) := by
            rw [hs6, SymState.toState_pc]; simp only [vfSymBr2.res, E.eval, CmpOp.eval, bne, hs5_10, hacc', ↓reduceIte]; decide
          have hs6_2 : s6.getReg .x2 = DATA_BASE := by
            rw [hregB2, hregC .x2 (by decide), hregG .x2 (by decide), hs4a, jal_getReg_ne _ _ _ (by decide), writeHash_getReg, hregHM .x2 (by decide), hs2_2]
          -- `[30]` JAL `decode_hmsg`
          have hfjD : fetch verifyImage s6 = some (.base (.JAL .x1 656#21)) := by
            rw [CodeAt.fetch_at codeAt_VF_start 29 0x290000ef#32 rfl s6 hs6_pc]; rfl
          have hstJD := Steps.of_jal_ra hfjD
          set s6a := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 656#21) with hs6a
          obtain ⟨stD, cycD, s7, hstD_le, hcycD_le, hstD, hs7_pc, hd7', hregD, hmemD⟩ :=
            decodeHMsg_spec codeAt_VF_unrank_shape codeAt_VF_decode_hmsg s6a
              (rodataAt_of_memEq hro4b hmem46) (by change s6.pc + _ = _; rw [hs6_pc]; decide)
              DATA_BASE (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6_2]) (by decide) (by decide) (by decide)
              (hmsg &&& ~~~gateMask) (by rw [hs6a, jal_getMem, hmem46]; exact hw4b0) (by rw [hs6a, jal_getMem, hmem46]; exact hw4b1)
              (by rw [hs6a, jal_getMem, hmem46]; exact hw4b2) (by rw [hs6a, jal_getMem, hmem46]; exact hw4b3)
          have hd7 : DecodedInMem s7 (decodeHMsg hmsg) := by rw [← decodeHMsg_and_not_gateMask hmsg]; exact hd7'
          have hs7_pc' : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 30) := by
            rw [hs7_pc, hs6a, jal_getReg_x1, hs6_pc]; decide
          have hs7_2 : s7.getReg .x2 = DATA_BASE := by
            rw [hregD .x2 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hs6_2]
          have hro7 : RodataAt s7 := (rodataAt_of_memEq hro4b hmem46).of_memEqOutside
            (fun a ha => by rw [hmemD a ha, hs6a, jal_getMem])
            (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
          have hsig7 : SigInMem s7 sig' := SigInMem.of_memEqOutside
            (SigInMem.of_memEqOutside (ranges := []) hsig4b (fun a _ => hmem46 a) (fun _ h => by cases h))
            (fun a ha => by rw [hmemD a ha, hs6a, jal_getMem])
            (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
          have hpk7 : s7.getMem 0x20#64 = (unpackNode16 pk).1 ∧ s7.getMem 0x28#64 = (unpackNode16 pk).2 := by
            have hlt : ∀ a : Word, a.toNat < 80 → s7.getMem a = s0.getMem a := fun a ha => by
              have hgn : a ≠ ADDR_GATE_NODE := fun heq => by subst heq; simp [ADDR_GATE_NODE] at ha
              have hdg : a ≠ ADDR_DIG := fun heq => by subst heq; simp [ADDR_DIG] at ha
              rw [hmemD a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (left; simp only [DATA_BASE, BitVec.toNat_ofNat]; omega)),
                hs6a, jal_getMem, hmem46, hmemGo a hgn hdg, hmem4a,
                hmem24 a (fun rng hrng => by simp at hrng; subst hrng; left; omega), hmem02_lo a ha]
            exact ⟨(hlt 0x20#64 (by decide)).trans hpk0_0, (hlt 0x28#64 (by decide)).trans hpk8_0⟩
          -- `[31]` JAL `bgs_verify`
          have hfjB : fetch verifyImage s7 = some (.base (.JAL .x1 2520#21)) := by
            rw [CodeAt.fetch_at codeAt_VF_start 30 0x1d9000ef#32 rfl s7 hs7_pc']; rfl
          have hstJB := Steps.of_jal_ra hfjB
          set s7a := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 2520#21) with hs7a
          have hbgs := bgsVerify_spec (decodeHMsg hmsg) sig' s7a
            (by change s7.pc + _ = _; rw [hs7_pc']; decide)
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7_2])
            (rodataAt_of_memEq hro7 fun _ => rfl)
            (hd7.of_memEqOutside (ranges := []) (fun _ _ => rfl) (fun _ h => by cases h))
            (SigInMem.of_memEqOutside (ranges := []) hsig7 (fun _ _ => rfl) (fun _ h => by cases h))
          have hpreBgs := SimRun.steps_then ((((((hstJC.trans hstG).trans hstC).trans hstB2).trans hstJD).trans hstD).trans hstJB) hbgs
          refine (SimRun.bind_flat hpreBgs (m₂ := 60010) (fun s8 rBgs c2 hP2 _ => by
            obtain ⟨c2', ⟨hs8_pc, hcl0, hcl8, hcl16, hcl24, hregB, hmemB, hc2_st, hc2_cyc, hc2_blk, _⟩, _, hc2_eq⟩ := hP2
            have hs8_pc' : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 31) := by
              rw [hs8_pc, hs7a, jal_getReg_x1, hs7_pc']; decide
            have hs8_2 : s8.getReg .x2 = DATA_BASE := by
              rw [hregB .x2 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hs7_2]
            have hro8 : RodataAt s8 := (rodataAt_of_memEq hro7 fun _ => rfl).of_memEqOutside hmemB
              (fun rng hrng => by simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
            have hsig8 : SigInMem s8 sig' := SigInMem.of_memEqOutside
              (SigInMem.of_memEqOutside (ranges := []) hsig7 (fun _ _ => rfl) (fun _ h => by cases h)) hmemB
              (fun rng hrng => by simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
            have hpos8 : s8.getMem ADDR_POS = BitVec.ofNat 64 (decodeHMsg hmsg).pos.val := by
              rw [hmemB ADDR_POS (fun rng hrng => by
                simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl
                · right; simp only [ADDR_POS]; decide
                · right; simp only [ADDR_POS]; decide
                · left; simp only [ADDR_POS, BV_SP_FRAME]; decide)]
              exact hd7.1
            have hpk8_s8 : s8.getMem 0x20#64 = (unpackNode16 pk).1 ∧ s8.getMem 0x28#64 = (unpackNode16 pk).2 := by
              constructor
              · rw [hmemB 0x20#64 (fun rng hrng => by simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> (left; decide))]; exact hpk7.1
              · rw [hmemB 0x28#64 (fun rng hrng => by simp only [bgsVerifyMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> (left; decide))]; exact hpk7.2
            -- `[32]` JAL `ht_verify`
            have hfjH : fetch verifyImage s8 = some (.base (.JAL .x1 3712#21)) := by
              rw [CodeAt.fetch_at codeAt_VF_start 31 0x681000ef#32 rfl s8 hs8_pc']; rfl
            have hstJH := Steps.of_jal_ra hfjH
            set s8a := (s8.setReg .x1 (s8.pc + 4#64)).setPC (s8.pc + signExtend21 3712#21) with hs8a
            have hht := htVerify_spec (decodeHMsg hmsg).pos.val (decodeHMsg hmsg).pos.isLt pk rBgs sig' s8a
              (by change s8.pc + _ = _; rw [hs8_pc']; decide)
              (by rw [hs8a, jal_getReg_ne _ _ _ (by decide), hs8_2])
              (rodataAt_of_memEq hro8 fun _ => rfl) hpos8
              (SigInMem.of_memEqOutside (ranges := []) hsig8 (fun _ _ => rfl) (fun _ h => by cases h))
              hpk8_s8.1 hpk8_s8.2 hcl0 hcl8 hcl16 hcl24
            refine ((SimRun.steps_then hstJH hht).then_steps_var (M := 3)
              (Q := fun t ok c3 =>
                fetch verifyImage t = some (.base .ECALL) ∧
                t.getReg .x5 = 1#64 ∧
                t.getReg .x10 = (if ok then 0#64 else 1#64) ∧
                (c1.add (c2.add c3)).steps ≤ 130000 ∧
                (c1.add (c2.add c3)).cycles ≤ 573799 ∧
                (c1.add (c2.add c3)).blocks ≤ VERIFY_COMPS)
              (fun s9 ok c3 hP3 _ => by
                obtain ⟨c3', ⟨hs9_pc, hs9_10, _, _, hc3_st, hc3_cyc, hc3_blk⟩, _, rfl⟩ := hP3
                have hs9_pc' : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 32) := by
                  rw [hs9_pc, hs8a, jal_getReg_x1, hs8_pc']; decide
                have hstB3 := symRun_reloc vfSymBr3 vfIndepBr3 (vfSub 32 1 vfBlkBr3 rfl (by decide)) s9 hs9_pc'
                  (by simp [Result.obligs, vfSymBr3.res, Oblig.all])
                set s10 := vfSymBr3.res.st.toState s9 (vfSymBr3.res.pc.eval s9 + ((0x1000#64 + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hs10
                cases ok with
                | true =>
                  have hs10_pc : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 33) := by
                    rw [hs10, SymState.toState_pc]; simp only [vfSymBr3.res, E.eval, CmpOp.eval, bne, hs9_10, ↓reduceIte]; decide
                  have hstOk := symRun_reloc vfSymOk vfIndepOk (vfSub 33 2 vfBlkOk rfl (by decide)) s10 hs10_pc
                    (by simp [Result.obligs, vfSymOk.res, Oblig.all])
                  set t := vfSymOk.res.st.toState s10 (vfSymOk.res.pc.eval s10 + ((0x1000#64 + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with ht
                  have ht_pc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 35) := by
                    rw [ht, SymState.toState_pc]; simp only [vfSymOk.res, E.eval]; decide
                  refine ⟨3, 3, t, le_rfl, Steps.of_eq (hstB3.trans hstOk) (by simp [vfSymBr3.res, vfSymOk.res]) (by simp [vfSymBr3.res, vfSymOk.res]),
                    by rw [CodeAt.fetch_at codeAt_VF_start 35 0x00000073#32 rfl t ht_pc, decode_ecall],
                    by rw [ht, SymState.toState_getReg]; simp [vfSymOk.res, RegFile.get, E.eval],
                    by rw [ht, SymState.toState_getReg]; simp [vfSymOk.res, RegFile.get, E.eval],
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res, vfSymGate.res] at hc2_st hc3_st ⊢; omega,
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res, vfSymGate.res, ORACLE_QUERY_RISCV_CYCLES, reqHMsgFolded, qBlock1, Query.blocks] at hc2_cyc hc3_cyc ⊢; omega,
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc2_blk, reqHMsgFolded, qBlock1, Query.blocks, VERIFY_COMPS] at hc3_blk ⊢; omega⟩
                | false =>
                  have hs10_pc : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 36) := by
                    rw [hs10, SymState.toState_pc]; simp only [vfSymBr3.res, E.eval, CmpOp.eval, bne, hs9_10, Bool.false_eq_true, ↓reduceIte]; decide
                  obtain ⟨t, hstF, hft, ht5, ht10⟩ := hfailHalt s10 hs10_pc
                  refine ⟨3, 3, t, le_rfl, Steps.of_eq (hstB3.trans hstF) (by simp [vfSymBr3.res]) (by simp [vfSymBr3.res]),
                    hft, ht5, ht10,
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res, vfSymGate.res] at hc2_st hc3_st ⊢; omega,
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, vfSymBr1.res, vfSymHMsg.res, vfSymBr2.res, vfSymGate.res, ORACLE_QUERY_RISCV_CYCLES, reqHMsgFolded, qBlock1, Query.blocks] at hc2_cyc hc3_cyc ⊢; omega,
                    by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc2_blk, reqHMsgFolded, qBlock1, Query.blocks, VERIFY_COMPS] at hc3_blk ⊢; omega⟩)).conseq
              (by omega) (fun _ _ _ h _ => h))).conseq (by simp [vfSymBr2.res, vfSymGate.res]; omega) (fun _ _ _ h _ => h))).conseq
        (by simp [vfSymBr1.res, vfSymHMsg.res]; omega) (fun _ _ _ h _ => h)
  exact hsim.halt (by decide : 130000 + 1 ≤ CYCLE_LIMIT) (fun t ok c hP _ => by
    obtain ⟨hf, ht5, ht10, _, hcyc, hblk⟩ := hP
    refine ⟨hf, ht5, ?_, hblk, by dsimp only; omega, hblk, rfl⟩
    cases ok <;> simp [ht10])

theorem verify_output (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).output =
      if verifyWireF h pk msg raw then some () else none := by
  have h1 := eval_run_output submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  obtain ⟨hexit, _, _, _, _⟩ := (verify_execSim msg pk raw).eval h
  rw [h1]; dsimp only
  rw [hexit, evalWithAnswerFn_verifyIdeal h msg pk raw]
  cases verifyWireF h pk msg raw <;> rfl

theorem verify_calls (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    Spec.hashCalls h (submission.run .verify (msg, pk, raw)) = verifyWireCallsF h msg raw := by
  have h1 := hashCalls_run submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  exact h1.trans (((verify_execSim msg pk raw).hashCalls_eq h).trans (hashCalls_verifyIdeal h msg pk raw))

theorem verify_compressions (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions ≤ VERIFY_COMPS := by
  have h1 := eval_run_compressions submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  exact h1 ▸ ((verify_execSim msg pk raw).eval h).2.1

theorem verify_cycles (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).cycles ≤ 573800 := by
  have h1 := eval_run_cycles submission .verify (msg, pk, raw) h
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg] at h1
  exact h1 ▸ ((verify_execSim msg pk raw).eval h).2.2.1

theorem verify_bounded (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    AllQueriesBounded (submission.run .verify (msg, pk, raw)) := by
  apply allQueriesBounded_run submission .verify (msg, pk, raw)
  have himg : submission.image .verify = verifyImage := rfl
  rw [himg]
  exact (verify_execSim msg pk raw).allQueriesBounded (verifyIdeal_bounded msg pk raw)

end ShrincsGolfCandidate.F5_2871.Machine.VerifyProof
