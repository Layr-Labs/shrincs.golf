import ShrincsGolfCandidate.Wct5.Machine.Helpers
import ShrincsGolfCandidate.Wct5.Security.BipPrograms

namespace ShrincsGolfCandidate.Wct5.Machine.BipVerifyOuterCore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Wire Codebook Scheme Security.FiniteTable Machine.Images Machine.Helpers Machine.Rv
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

abbrev Short := Bytes 3423
abbrev Raw := Bytes S_BYTES
abbrev Expansion := Short → Option Raw
abbrev SP : Word := BitVec.ofNat 64 MEMORY_BYTES

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

def shortVerify (exp : Expansion) (input : Input bipSubmission.sizes .verify) :
    OracleComp HashSpec (Option Unit) :=
  match exp input.2.2 with
  | none => pure none
  | some w => verifyIdeal (input.1,input.2.1,w)

abbrev Entry (exp : Expansion) : Prop := ∀ (sig : Short) (s : MachineState),
    s.pc=0x1000#64 →
    (∀ i<3423, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i))=sig.extractLsb' (8*i) 8) →
    ∃ t n c, Steps verifyImage s n c t ∧ n≤20000 ∧ c≤20000 ∧
      ((exp sig=none ∧ fetch verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧ t.getReg .x10=1#64) ∨
       ∃ w, exp sig=some w ∧ t.pc=0x1004#64 ∧ t.getReg .x5=0x1000#64 ∧
         t.getReg .x2=s.getReg .x2 ∧
         (∀ a<80, t.getMem (BitVec.ofNat 64 a)=s.getMem (BitVec.ofNat 64 a)) ∧
         (∀ i<S_BYTES, t.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i))=w.extractLsb' (8*i) 8))

abbrev Inner : Prop := ∀ (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (s₀ : MachineState)
    (hpc₀ : s₀.pc = 0x1004#64)
    (hbase : s₀.getReg .x5 = 0x1000#64)
    (hsp₀ : s₀.getReg .x2 = SP)
    (hsigBytes₀ : ∀ i < S_BYTES, s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (hctrFts₀ : ∀ p, decodeSig sig = some p →
      (s₀.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).extractLsb' 39 25 = p.ctrFts)
    (hR₀ : ∀ p, decodeSig sig = some p →
      s₀.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64 ∧
      s₀.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64),
    SimRun verifyImage s₀ (verifyIdeal (msg, pk, sig)) 161100
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 1 ≤ 535200)

private theorem initialState_verify_eq (msg : Message) (pk : PublicKey) (sig : Short) :
    initialState bipSubmission .verify (msg, pk, sig) =
      (((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 SP := by
  unfold initialState bipSubmission inputBuffers
  change ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) verifyImage.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) = _
  have hdb : Riscv.dataBase verifyImage = MEMORY_BYTES := by decide
  have hdata : verifyImage.data = [] := rfl
  have hnil : ∀ (s : MachineState) (a : Word), s.writeBytesAsWords a [] = s := fun s a => by
    unfold MachineState.writeBytesAsWords; rfl
  rw [hdb, hdata, hnil]

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      rfl

private theorem initialState_verify_pc (msg : Message) (pk : PublicKey) (sig : Short) :
    (initialState bipSubmission .verify (msg, pk, sig)).pc = 0x1000#64 := by
  rw [initialState_verify_eq]
  simp only [MachineState.setReg, pc_writeBytesAsWords]
  rfl

private theorem initialState_verify_sp (msg : Message) (pk : PublicKey) (sig : Short) :
    (initialState bipSubmission .verify (msg, pk, sig)).getReg .x2 = SP := by
  rw [initialState_verify_eq, MachineState.getReg_setReg_eq (by decide)]

private theorem initialState_verify_sigBytes (msg : Message) (pk : PublicKey) (sig : Short)
    (i : Nat) (hi : i<3423) :
    (initialState bipSubmission .verify (msg, pk, sig)).getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) =
      sig.extractLsb' (8 * i) 8 := by
  rw [initialState_verify_eq]
  change (MachineState.writeBytesAsWords _ (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).getByte
    (BitVec.ofNat 64 (LAYOUT_SIG + i)) = _
  rw [← bv_ofNat_add]
  exact getByte_writeBytesAsWords_bytes _ _ sig (by decide) (by decide) i hi

private theorem initialState_verify_pk (msg : Message) (pk : PublicKey) (sig : Short)
    (k : Nat) (hk : k < 2) :
    (initialState bipSubmission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) =
      pk.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [← bv_ofNat_add]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_PK) pk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ pk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_PK, LAYOUT_SIG] at h1; omega

private theorem initialState_verify_msg (msg : Message) (pk : PublicKey) (sig : Short)
    (k : Nat) (hk : k < 4) :
    (initialState bipSubmission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) =
      msg.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [← bv_ofNat_add]
      refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ k (by omega)
      intro i hi
      exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi
    · intro j hj
      simp only [bytes, List.length_map, List.length_range] at hj
      rw [bv_ofNat_add]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
          bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega)] at h1
      simp [LAYOUT_MSG, LAYOUT_PK] at h1; omega
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_MSG, LAYOUT_SIG] at h1; omega

private theorem raw_sig_r (t : MachineState) (sig : Raw)
    (hbytes₀ : ∀i<S_BYTES,t.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i))=sig.extractLsb' (8*i) 8)
    {p : ParsedSig} (hdec : decodeSig sig = some p) :
    t.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64 ∧
    t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64 := by
  have hbytes : ∀ i < S_BYTES, t.getByte
      (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) = sig.extractLsb' (8 * i) 8 := fun i hi => by
    rw [bv_ofNat_add]; exact hbytes₀ i hi
  unfold decodeSig at hdec; injection hdec with hp; subst hp
  have hm0 := getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hbytes 0 (by decide)
  have hm1 := getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hbytes 1 (by decide)
  constructor
  · have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * 0) = BitVec.ofNat 64 LAYOUT_SIG := by decide
    rw [ha] at hm0; rw [hm0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * 1) = BitVec.ofNat 64 (LAYOUT_SIG + 8) := by decide
    rw [ha] at hm1; rw [hm1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem raw_ctrFts (t : MachineState) (sig : Raw)
    (hbytes₀ : ∀i<S_BYTES,t.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i))=sig.extractLsb' (8*i) 8)
    {p : ParsedSig} (hdec : decodeSig sig = some p) :
    (t.getMem
      (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).extractLsb' 39 25 = p.ctrFts := by
  have hbytes : ∀ i < S_BYTES, t.getByte
      (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) = sig.extractLsb' (8 * i) 8 := fun i hi => by
    rw [bv_ofNat_add]; exact hbytes₀ i hi
  unfold decodeSig at hdec; injection hdec with hp; subst hp
  have hm := getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hbytes 427 (by decide)
  have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * 427) =
      BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN) := by decide
  rw [ha] at hm; rw [hm]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show 39 + i < 64 by omega]
  exact congrArg sig.getLsbD (by unfold OFF_CTR_FTS_BIT OFF_CTR_HT_BIT OFF_HI HI_BITS D_LAYERS; omega)


theorem verify_simRun (exp : Expansion) (entry : Entry exp) (inner : Inner)
    (msg : Message) (pk : PublicKey) (sig : Short) :
    SimRun verifyImage (initialState bipSubmission .verify (msg,pk,sig)) (shortVerify exp (msg,pk,sig)) 181100
      (fun t out cost => fetch verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧
        (if t.getReg .x10=0#64 then some () else none)=out ∧ cost.cycles+1≤684600) := by
  let s := initialState bipSubmission .verify (msg,pk,sig)
  obtain ⟨t,n,c,st,hn,hc,done⟩ := entry sig s (initialState_verify_pc msg pk sig)
    (initialState_verify_sigBytes msg pk sig)
  rcases done with ⟨he,hf,hx,hr⟩ | ⟨w,he,hpc,hb,hsp,hlow,buf⟩
  · unfold shortVerify; dsimp only; rw [he]
    refine (SimRun.of_steps_val (none : Option Unit) st).conseq (m₂:=181100) (by omega) ?_
    rintro t' out cost ⟨rfl,rfl,rfl⟩ _
    exact ⟨hf,hx,by simp [hr],by change c+1≤684600; omega⟩
  · unfold shortVerify; dsimp only; rw [he]
    have child := inner msg pk w t hpc hb (hsp.trans (initialState_verify_sp msg pk sig)) buf
      (fun k hk => (hlow _ (by unfold LAYOUT_PK; omega)).trans (initialState_verify_pk msg pk sig k hk))
      (fun k hk => (hlow _ (by unfold LAYOUT_MSG; omega)).trans (initialState_verify_msg msg pk sig k hk))
      (fun p hd => raw_ctrFts t w buf hd) (fun p hd => raw_sig_r t w buf hd)
    refine (SimRun.steps_then st child).conseq (m₂:=181100) (by omega) ?_
    rintro t' out cost ⟨c',⟨hf,hx,ho,cy⟩,_,rfl⟩ _
    exact ⟨hf,hx,ho,by simp only [ExecCost.add]; omega⟩

theorem verify_execSim (exp : Expansion) (entry : Entry exp) (inner : Inner) (input : Input bipSubmission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ 684600)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState bipSubmission .verify input))
      (shortVerify exp input) := by
  rcases input with ⟨msg, pk, sig⟩
  refine (verify_simRun exp entry inner msg pk sig).halt (by decide : 181100 + 1 ≤ CYCLE_LIMIT) ?_
  intro t idealOut c ⟨hf, hx5, hout, hcy⟩ _
  refine ⟨hf, hx5, ?_, rfl, hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64
  · simpa [h0] using hout
  · simpa [h0] using hout

/-! ### Exported `Certificate` Verification Requirements -/

private theorem run_verify_eval_fields (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input))
    (evalWithAnswerFn h (sub.run .verify input)).output = (if e.exit = .success then some () else none) ∧
    (evalWithAnswerFn h (sub.run .verify input)).compressions = e.compressions ∧
    (evalWithAnswerFn h (sub.run .verify input)).cycles = e.cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact ⟨rfl, rfl, rfl⟩

private theorem calls_eq_hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p = Helpers.hashCalls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = 1 + Helpers.hashCalls h (k (h q))
    rw [ih (h q)]

private theorem calls_run_verify (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    calls h (sub.run .verify input) =
      calls h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input)) := by
  unfold Submission.run
  rw [calls_bind]
  simp only [calls_pure, Nat.add_zero]

theorem verify_output (exp : Expansion) (entry : Entry exp) (inner : Inner) (h : Hash) (input : Input bipSubmission.sizes .verify) :
    (evalWithAnswerFn h (bipSubmission.run .verify input)).output =
      evalWithAnswerFn h (shortVerify exp input) := by
  rw [(run_verify_eval_fields h bipSubmission input).1]
  exact ((verify_execSim exp entry inner input).eval h).1

theorem verify_compressions (exp : Expansion) (entry : Entry exp) (inner : Inner) (h : Hash) (input : Input bipSubmission.sizes .verify) :
    (evalWithAnswerFn h (bipSubmission.run .verify input)).compressions =
      compBlocks h (shortVerify exp input) := by
  rw [(run_verify_eval_fields h bipSubmission input).2.1]
  exact ((verify_execSim exp entry inner input).eval h).2.1

theorem verify_calls (exp : Expansion) (entry : Entry exp) (inner : Inner) (h : Hash) (input : Input bipSubmission.sizes .verify) :
    calls h (shortVerify exp input) ≤ calls h (bipSubmission.run .verify input) := by
  rw [calls_run_verify, calls_eq_hashCalls, calls_eq_hashCalls]
  exact le_of_eq ((verify_execSim exp entry inner input).hashCalls_eq h).symm

theorem verify_cycles (exp : Expansion) (entry : Entry exp) (inner : Inner) : bipSubmission.VerificationCycles 684600 := by
  intro h input
  rw [(run_verify_eval_fields h bipSubmission input).2.2]
  exact ((verify_execSim exp entry inner input).eval h).2.2

theorem verify_compressionLimit (exp : Expansion) (entry : Entry exp) (inner : Inner) : bipSubmission.VerificationCompressionLimit := by
  rintro h ⟨msg,pk,sig⟩
  rw [verify_compressions exp entry inner]
  unfold shortVerify; dsimp only
  cases he : exp sig with
  | none => simp
  | some w =>
    exact (Nat.mul_le_mul_left _ (compBlocks_verifyIdeal_le h (msg,pk,w))).trans (by decide)

theorem verify_termination (exp : Expansion) (entry : Entry exp) (inner : Inner) (h : Hash) (input : Input bipSubmission.sizes .verify) :
    (evalWithAnswerFn h (bipSubmission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (verify_cycles exp entry inner h input) (by decide)

end ShrincsGolfCandidate.Wct5.Machine.BipVerifyOuterCore
