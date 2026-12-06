import ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
import ShrincsGolfCandidate.Bgs4.Machine.GcTable
import ShrincsGolfCandidate.Bgs4.Machine.UnrankWots

/-!
# `S = 2,883 B` signer: entry prefix and accept path of `_start` (`SignStart.lean`)

- `SignStatic`: what every phase of the signer keeps intact (`sp = SEL_BASE`, the D180 select table, the
  secret seed and message inputs, the `CCAP` / `HT_PARAMS` / BGS-DP tables), with a frame lemma.
- `initialState` facts for the `sign` image (which carries the 4,600 B select table as data).
- `start_spec`: `_start` words `0..45` (`init_tables`, `bgs_build_dp`, `PRF_msg`, first `sign_hmsg_setup`) against
  `hQuery (wirePrfMsg skPrf msg)`, ending at `sign_hmsg_loop` with trial `0`, `R_0 = rOfAns ans`, an empty memo.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.SignMemo
open ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase (SkSeedAt)
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)
open ShrincsGolfCandidate.Bgs4.Machine.GcTable (TblAt TblAt.of_frame)
open ShrincsGolfCandidate.Bgs4.Machine.UnrankWots (WotsDpTableAt WotsDpZeroed SpWotsOk wotsGrpDpBase wotsGrpEnd
  wotsBuildDpMaxSteps wotsBuildDpMaxCycles wotsBuildDp_spec wotsBuildDpClob wotsBuildDpMem)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. The static invariant -/

/-- What every phase of the signer keeps intact. -/
structure SignStatic (sk : SecretKey) (msg : Message) (s : MachineState) : Prop where
  sp : s.getReg .x2 = SEL_BASE
  sel : SelTableAt s
  seed : SkSeedAt s (skSeedOf sk)
  msg : MsgAt s msg
  ccap : CCapTableAt s
  ht : HtParamsTableAt s
  dp : BgsDpTableAt s
  /-- st2: the stage-2 HT carry table `HT2` (written by `ht2_init`). -/
  ht2 : Ht2ParamsAt s
  /-- st2: the two `wots_build_dp` tables (`[0x40000, 0x4f060)`, `[0x50000, 0x5ccb0)`). -/
  wdp : WotsDpTableAt 0 s ∧ WotsDpTableAt 1 s

/-- A written range that avoids the inputs `[0, 80)`, the tables and the select table. -/
def StaticFree (r : Nat × Nat) : Prop :=
  80 ≤ r.1 ∧ (r.2 ≤ 0x1320 ∨ 0x1328 ≤ r.1) ∧ (r.2 ≤ 0x1400 ∨ 0x1600 ≤ r.1) ∧
    (r.2 ≤ 0x2c00 ∨ 0x2e00 ≤ r.1) ∧ (r.2 ≤ 0x40000 ∨ 0x5e200 ≤ r.1) ∧ r.2 ≤ SEL_LO

theorem getByte_of_getMem {s t : MachineState} {a : Word}
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem getHalfword_of_getMem {s t : MachineState} {a : Word}
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getHalfword a = s.getHalfword a := by
  unfold MachineState.getHalfword; rw [h]

theorem SignStatic.of_memEqOutside {sk : SecretKey} {msg : Message} {s t : MachineState}
    {ranges : List (Nat × Nat)} (h : SignStatic sk msg s) (hsp : t.getReg .x2 = s.getReg .x2)
    (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, StaticFree r) :
    SignStatic sk msg t := by
  have low : ∀ a : Word, a.toNat < 80 → t.getMem a = s.getMem a := fun a ha =>
    hm a fun r hrr => Or.inl (by have := (hr r hrr).1; omega)
  refine ⟨hsp.trans h.sp, h.sel.of_memEqOutside hm (fun r hrr => (hr r hrr).2.2.2.2.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(low 16#64 (by decide)).trans h.seed.1, (low 24#64 (by decide)).trans h.seed.2⟩
  · exact ⟨(low 48#64 (by decide)).trans h.msg.1, (low 56#64 (by decide)).trans h.msg.2.1,
      (low 64#64 (by decide)).trans h.msg.2.2.1, (low 72#64 (by decide)).trans h.msg.2.2.2⟩
  · intro j hj
    rw [← h.ccap j hj]
    apply getByte_of_getMem; apply hm; intro r hrr
    have hf := hr r hrr
    have ha : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat = 0x1320 := by
      rw [alignToDword_toNat]
      have : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
        simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; omega
    rw [ha]; unfold StaticFree at hf; omega
  · intro l hl
    have hb := h.ht l hl
    simp only at hb ⊢
    have key : ∀ c : Word, c.toNat ≤ 104 →
        t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) =
          s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) := by
      intro c hc; apply hm; intro r hrr
      have hf := hr r hrr
      have htn : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c).toNat = 0x2c00 + 128 * l + c.toNat := by
        simp only [ADDR_HT_PARAMS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [htn]; unfold StaticFree at hf; omega
    have key0 := key 0#64 (by decide)
    rw [BitVec.add_zero] at key0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hb
    exact ⟨key0.trans h1, (key _ (by decide)).trans h2, (key _ (by decide)).trans h3,
      (key _ (by decide)).trans h4, (key _ (by decide)).trans h5, (key _ (by decide)).trans h6,
      (key _ (by decide)).trans h7, (key _ (by decide)).trans h8, (key _ (by decide)).trans h9,
      (key _ (by decide)).trans h10, (key _ (by decide)).trans h11, (key _ (by decide)).trans h12⟩
  · intro m hm7 rem hrem
    rw [← h.dp m hm7 rem hrem]
    congr 1
    apply getHalfword_of_getMem; apply hm; intro r hrr
    have hf := hr r hrr
    have hE : BGS_E = 14 := rfl
    have ha : (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)).toNat = 0x1400 + (64 * m + 2 * rem) := by
      simp only [ADDR_DP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [alignToDword_toNat, ha]; unfold StaticFree at hf; omega
  · exact h.ht2.of_memEqOutside hm (fun r hrr => by have := (hr r hrr).2.2.2.2.1; omega)
  · have hb0 : wotsGrpDpBase 0 = 0x40000 := rfl
    have he0 : wotsGrpEnd 0 = 0x4f060 := rfl
    have hb1 : wotsGrpDpBase 1 = 0x50000 := rfl
    have he1 : wotsGrpEnd 1 = 0x5ccb0 := rfl
    exact ⟨h.wdp.1.of_memEqOutside hm (fun r hrr => by
        have := (hr r hrr).2.2.2.2.1; rw [hb0, he0]; omega),
      h.wdp.2.of_memEqOutside hm (fun r hrr => by
        have := (hr r hrr).2.2.2.2.1; rw [hb1, he1]; omega)⟩

/-! ### 2. `initialState` of `sign` -/

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      exact (ih _ (show ((b :: bs').drop 8).length < (b :: bs').length by simp) _ _).trans rfl

theorem initialState_sign_eq (sk : SecretKey) (msg : Message) :
    initialState submission .sign (sk, msg) =
      (((Riscv.initialMachine.writeBytesAsWords SEL_BASE d180SelData).writeBytesAsWords 0#64 (bytes sk)).writeBytesAsWords
        48#64 (bytes msg)).setReg .x2 SEL_BASE := by
  unfold initialState inputBuffers
  simp only [submission, bgs4Layout, LAYOUT_SK, LAYOUT_MSG, List.foldl_cons, List.foldl_nil, signImage_data,
    dataBase_sign]
  rfl

/-- The three input-loading writes, before `x2` is set. -/
private abbrev sLoad (sk : SecretKey) (msg : Message) : MachineState :=
  ((Riscv.initialMachine.writeBytesAsWords SEL_BASE d180SelData).writeBytesAsWords 0#64 (bytes sk)).writeBytesAsWords
    48#64 (bytes msg)

private theorem bytes_len {n : Nat} (v : Bytes n) : (bytes v).length = n := by simp [bytes]

/-- What `initialState` provides before `init_tables` / `bgs_build_dp` run. -/
structure SignInit (sk : SecretKey) (msg : Message) (s : MachineState) : Prop where
  sp : s.getReg .x2 = SEL_BASE
  sel : SelTableAt s
  seed : SkSeedAt s (skSeedOf sk)
  prf : s.getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 ∧ s.getMem 8#64 = (skPrfOf sk).extractLsb' 64 64
  msg : MsgAt s msg
  zero : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x5e200 → s.getMem a = 0#64

private theorem toNat_add_small (b k : Nat) (hb : b + k < 2 ^ 64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 k).toNat = b + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem initialState_sign_props (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).pc = 0x1000#64 ∧
      SignInit sk msg (initialState submission .sign (sk, msg)) := by
  rw [initialState_sign_eq]
  have hsk_len := bytes_len sk
  have hmsg_len := bytes_len msg
  have hsel_len := d180SelData_length
  set s1 := Riscv.initialMachine.writeBytesAsWords SEL_BASE d180SelData
  set s2 := s1.writeBytesAsWords 0#64 (bytes sk)
  set s3 := s2.writeBytesAsWords 48#64 (bytes msg)
  -- words of the secret key survive the message write
  have hskw : ∀ k, k < 4 → s3.getMem (BitVec.ofNat 64 (8 * k)) = sk.extractLsb' (64 * k) 64 := by
    intro k hk
    rw [getMem_writeBytesAsWords_ne s2 48#64 (bytes msg) _ (by
      intro j hj heq; rw [hmsg_len] at hj
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl,
        toNat_add_small 48 (8 * j) (by omega)] at this
      omega)]
    have h := getMem_of_getByte s2 0#64 sk (by decide) (by decide)
      (fun i hi => getByte_writeBytesAsWords_bytes s1 0#64 sk (by decide) (by decide) i hi) k (by omega)
    rwa [show (0#64 : Word) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * k) by
      rw [BitVec.zero_add]] at h
  have hmw : ∀ k, k < 4 → s3.getMem (48#64 + BitVec.ofNat 64 (8 * k)) = msg.extractLsb' (64 * k) 64 := by
    intro k hk
    exact getMem_of_getByte s3 48#64 msg (by decide) (by decide)
      (fun i hi => getByte_writeBytesAsWords_bytes s2 48#64 msg (by decide) (by decide) i hi) k (by omega)
  refine ⟨?_, ⟨MachineState.getReg_setReg_eq (by decide), ?_, ?_, ?_, ?_, ?_⟩⟩
  · change s3.pc = _
    rw [pc_writeBytesAsWords, pc_writeBytesAsWords, pc_writeBytesAsWords]; rfl
  · refine SelTableAt.setReg ?_ _ _
    refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by rw [hmsg_len]; decide)
    refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by rw [hsk_len]; decide)
    exact SelTableAt.of_writeBytesAsWords _
  · constructor
    · rw [MachineState.getMem_setReg]
      have h := hskw 2 (by decide); rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] at h; rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show i < 128 by omega]
    · rw [MachineState.getMem_setReg]
      have h := hskw 3 (by decide); rw [show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h; rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]
  · constructor
    · rw [MachineState.getMem_setReg]
      have h := hskw 0 (by decide); rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] at h; rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show i < 128 by omega]
    · rw [MachineState.getMem_setReg]
      have h := hskw 1 (by decide); rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at h; rw [h]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show 64 + i < 128 by omega]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [MachineState.getMem_setReg]
    · have h := hmw 0 (by decide); rwa [show (48#64 : Word) + BitVec.ofNat 64 (8 * 0) = 48#64 from rfl] at h
    · have h := hmw 1 (by decide); rwa [show (48#64 : Word) + BitVec.ofNat 64 (8 * 1) = 56#64 from rfl] at h
    · have h := hmw 2 (by decide); rwa [show (48#64 : Word) + BitVec.ofNat 64 (8 * 2) = 64#64 from rfl] at h
    · have h := hmw 3 (by decide); rwa [show (48#64 : Word) + BitVec.ofNat 64 (8 * 3) = 72#64 from rfl] at h
  · intro a ha1 ha2
    rw [MachineState.getMem_setReg]
    rw [getMem_writeBytesAsWords_ne s2 48#64 (bytes msg) a (by
      intro j hj heq; rw [hmsg_len] at hj
      rw [heq, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_small 48 (8 * j) (by omega)] at ha1
      omega)]
    rw [getMem_writeBytesAsWords_ne s1 0#64 (bytes sk) a (by
      intro j hj heq; rw [hsk_len] at hj
      rw [heq, show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, toNat_add_small 0 (8 * j) (by omega)] at ha1
      omega)]
    rw [getMem_writeBytesAsWords_ne _ SEL_BASE d180SelData a (by
      intro j hj heq; rw [hsel_len] at hj
      rw [heq, show SEL_BASE = BitVec.ofNat 64 0xffee00 from rfl, toNat_add_small 0xffee00 (8 * j) (by omega)] at ha2
      omega)]
    rfl

/-! ### 3. Entry prefix: `init_tables`, `bgs_build_dp`, `PRF_msg`, first `sign_hmsg_setup` -/

shrincs_block sSymPrf := symRun {} (sb 2 21) 0x1000#64 30
shrincs_block sSymPost := symRun {} (sb 24 6) 0x1000#64 10
shrincs_block sSymPost2 := symRun {} (sb 31 2) 0x1000#64 6

theorem sIndepPrf : allPcIndep (sb 2 21) = true := rfl
theorem sIndepPost : allPcIndep (sb 24 6) = true := rfl
theorem sIndepPost2 : allPcIndep (sb 31 2) = true := rfl
theorem sPresPrf : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sSymPrf.res.st.regs = true := rfl
theorem sPresPost : regFilePreserved [.x6, .x8, .x9] sSymPost.res.st.regs = true := rfl
theorem sMemNilPost : sSymPost.res.st.mem = [] := rfl
theorem sPresPost2 : regFilePreserved [.x19, .x28] sSymPost2.res.st.regs = true := rfl
theorem sMemNilPost2 : sSymPost2.res.st.mem = [] := rfl

theorem codeAt_c0 : CodeAt signImage 0x1000#64 (sb 0 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c1 : CodeAt signImage 0x1004#64 (sb 1 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_prf : CodeAt signImage 0x1008#64 (sb 2 21) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_e23 : CodeAt signImage 0x105c#64 (sb 23 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_post : CodeAt signImage 0x1060#64 (sb 24 6) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_post2 : CodeAt signImage 0x107c#64 (sb 31 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-! ### 2b. st2 `dpb` stub (word `1` jumps here): `bgs_build_dp`, `ht2_init`, `wots_build_dp 0`, `wots_build_dp 1`,
then back to word `2`. Also the sign-image `CodeAt` bridges of the `UnrankWots` routines. -/

set_option maxRecDepth 100000 in
theorem codeAt_checkHwotsCarry_sign :
    CodeAt signImage AutoLayout.SG_PC_check_hwots_carry UnrankWots.checkHwotsCarryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_wotsBuildDp_sign : CodeAt signImage AutoLayout.SG_PC_wots_build_dp UnrankWots.wotsBuildDpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_divmod128_64_sign : CodeAt signImage AutoLayout.SG_PC_divmod128_64 UnrankWots.divmod128_64Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_unrankHalf0_sign : CodeAt signImage AutoLayout.SG_PC_unrank_half0 UnrankWots.unrankHalf0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_unrankHalf1_sign : CodeAt signImage AutoLayout.SG_PC_unrank_half1 UnrankWots.unrankHalf1Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
theorem codeAt_wotsUnrank_sign : CodeAt signImage AutoLayout.SG_PC_wots_unrank UnrankWots.wotsUnrankCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
/-- `wots_unrank`'s three helper routines sit at `base - 284 / - 224 / - 144` (sign image). -/
theorem wotsUnrank_helpers_sign :
    CodeAt signImage (AutoLayout.SG_PC_wots_unrank - 284#64) UnrankWots.divmod128_64Code ∧
    CodeAt signImage (AutoLayout.SG_PC_wots_unrank - 224#64) UnrankWots.unrankHalf0Code ∧
    CodeAt signImage (AutoLayout.SG_PC_wots_unrank - 144#64) UnrankWots.unrankHalf1Code :=
  ⟨codeAt_divmod128_64_sign, codeAt_unrankHalf0_sign, codeAt_unrankHalf1_sign⟩

/-- Single step for `j off` (`jal x0, off`) read from a code slice. -/
theorem Steps.of_j_code {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x0 off)))
    (target : Word) (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 off = target)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC target) := by
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]; rfl
  have hst := Steps.step hf hs (Steps.refl _)
  rwa [hpc, htgt] at hst

/-- Single step for `li a0, imm` (`addi x10, x0, imm`) read from a code slice. -/
theorem Steps.of_li_a0_code {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 12)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.ADDI .x10 .x0 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x10 (signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hf : fetch image s = some (.base (.ADDI .x10 .x0 imm)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.ADDI .x10 .x0 imm)) =
      some ((s.setReg .x10 (signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg]
  exact Steps.step hf hs (Steps.refl _)

/-- Step / cycle bounds of word `1` + the `dpb` stub. -/
def DPB_STEPS : Nat := 8 + 11103 + 106 + wotsBuildDpMaxSteps 0 + wotsBuildDpMaxSteps 1
def DPB_CYCLES : Nat := 8 + 11103 + 106 + wotsBuildDpMaxCycles 0 + wotsBuildDpMaxCycles 1

/-- Memory written by word `1` + `dpb`: `BGS-DP`, the two WOTS DP tables + `HT2`, and `wots_build_dp`'s
    `48 B` frame under `sp = SEL_BASE`. -/
def dpbMem : List (Nat × Nat) := [(0x1400, 0x1600), (0x40000, 0x5e200), (0xffedd0, 0xffee00)]

private theorem getMem_setReg_setPC (s : MachineState) (r : Reg) (v pc : Word) (a : Word) :
    ((s.setReg r v).setPC pc).getMem a = s.getMem a := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem getReg_setReg_setPC_ne (s : MachineState) (r r' : Reg) (v pc : Word) (h : r ≠ r') :
    ((s.setReg r v).setPC pc).getReg r' = s.getReg r' := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ r r' _ h]

/-- Word `1` (`j dpb`) and the `dpb` stub, from `pc = 0x1004` (after `init_tables`) back to `pc = 0x1008`. -/
theorem dpb_spec (s : MachineState) (hpc : s.pc = 0x1004#64) (hccap : CCapTableAt s)
    (hsp : s.getReg .x2 = SEL_BASE)
    (hz : ∀ a : Word, 0x40000 ≤ a.toNat → a.toNat < 0x5e200 → s.getMem a = 0#64) :
    ∃ k c t, k ≤ DPB_STEPS ∧ c ≤ DPB_CYCLES ∧ Steps signImage s k c t ∧ t.pc = 0x1008#64 ∧
      BgsDpTableAt t ∧ Ht2ParamsAt t ∧ WotsDpTableAt 0 t ∧ WotsDpTableAt 1 t ∧
      t.getReg .x2 = SEL_BASE ∧ MemEqOutside dpbMem s t := by
  have hcd := AutoLayout.codeAt_SG_dpb
  -- word 1: `j dpb`
  have hA : Steps signImage s 1 1 (s.setPC AutoLayout.SG_PC_dpb) :=
    Steps.of_j_code codeAt_c1 0 0x3f10106f#32 _ rfl rfl _ (by decide) s (by rw [hpc]; rfl)
  set s1 := s.setPC AutoLayout.SG_PC_dpb
  -- dpb+0: `jal ra, bgs_build_dp`
  have hB : Steps signImage s1 1 1 ((s1.setReg .x1 0x2bf8#64).setPC AutoLayout.SG_PC_bgs_build_dp) :=
    Steps.of_jal_ra_code hcd 0 0xc0dfe0ef#32 _ rfl rfl _ _ rfl (by decide) s1 rfl
  set s2 := (s1.setReg .x1 0x2bf8#64).setPC AutoLayout.SG_PC_bgs_build_dp
  have hccap2 : CCapTableAt s2 := by
    intro j hj; rw [← hccap j hj]; simp only [s2, s1]; unfold MachineState.getByte
    rw [getMem_setReg_setPC, MachineState.getMem_setPC]
  obtain ⟨kb, cb, s3, hkb, hcb, hstb, hpc3, hdp3, hregs3, hmem3⟩ :=
    bgsBuildDp_spec codeAt_bgsBuildDp_sign s2 rfl hccap2
  have hpc3' : s3.pc = 0x2bf8#64 := by
    rw [hpc3]; simp only [s2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- dpb+1: `jal ra, ht2_init`
  have hC : Steps signImage s3 1 1 ((s3.setReg .x1 0x2bfc#64).setPC AutoLayout.SG_PC_ht2_init) :=
    Steps.of_jal_ra_code hcd 1 0xe55ff0ef#32 _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3']; rfl)
  set s4 := (s3.setReg .x1 0x2bfc#64).setPC AutoLayout.SG_PC_ht2_init
  obtain ⟨s5, hst5, hpc5, hht5, hregs5, hmem5⟩ := ht2Init_spec codeAt_ht2Init_sign s4 rfl
  have hpc5' : s5.pc = 0x2bfc#64 := by
    rw [hpc5]; simp only [s4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- dpb+2: `li a0, 0`; dpb+3: `jal ra, wots_build_dp`
  have hD := Steps.of_li_a0_code hcd 2 0x00000513#32 0#12 rfl rfl s5 (by rw [hpc5']; rfl)
  set s6 := (s5.setReg .x10 (signExtend12 0#12)).setPC (s5.pc + 4#64)
  have hpc6 : s6.pc = 0x2c00#64 := by show s5.pc + 4#64 = _; rw [hpc5']; decide
  have hE : Steps signImage s6 1 1 ((s6.setReg .x1 0x2c04#64).setPC AutoLayout.SG_PC_wots_build_dp) :=
    Steps.of_jal_ra_code hcd 3 0x0dc000ef#32 _ rfl rfl _ _ rfl (by decide) s6 (by rw [hpc6]; rfl)
  set s7 := (s6.setReg .x1 0x2c04#64).setPC AutoLayout.SG_PC_wots_build_dp
  -- registers / memory bookkeeping up to `s7`
  have hsp3 : s3.getReg .x2 = SEL_BASE := by
    rw [hregs3 .x2 (by decide), getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; exact hsp
  have hsp5 : s5.getReg .x2 = SEL_BASE := by
    rw [hregs5 .x2 (by decide), getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; exact hsp3
  have hsp7 : s7.getReg .x2 = SEL_BASE := by
    rw [getReg_setReg_setPC_ne _ _ _ _ _ (by decide), getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; exact hsp5
  have hx10_7 : s7.getReg .x10 = BitVec.ofNat 64 0 := by
    rw [getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; simp only [s6, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hm37 : ∀ a : Word, (a.toNat < 0x5e000 ∨ 0x5e200 ≤ a.toNat) → s7.getMem a = s3.getMem a := by
    intro a ha
    rw [getMem_setReg_setPC, getMem_setReg_setPC,
      hmem5 a (fun r hr => by simp [ht2InitMem] at hr; subst hr; exact ha), getMem_setReg_setPC]
  have hm07 : ∀ a : Word, (a.toNat < 0x1400 ∨ 0x1600 ≤ a.toNat) → (a.toNat < 0x5e000 ∨ 0x5e200 ≤ a.toNat) →
      s7.getMem a = s.getMem a := by
    intro a h1 h2
    rw [hm37 a h2, hmem3 a (fun r hr => by simp [bgsBuildDpMem] at hr; subst hr; exact h1),
      getMem_setReg_setPC, MachineState.getMem_setPC]
  have hspOk : SpWotsOk (SEL_BASE) := by unfold SpWotsOk; decide
  have hb0 : wotsGrpDpBase 0 = 0x40000 := rfl
  have he0 : wotsGrpEnd 0 = 0x4f060 := rfl
  have hb1 : wotsGrpDpBase 1 = 0x50000 := rfl
  have he1 : wotsGrpEnd 1 = 0x5ccb0 := rfl
  have hz7 : WotsDpZeroed 0 s7 := by
    intro a h1 h2 _
    rw [hb0] at h1; rw [he0] at h2
    rw [hm07 a (by omega) (by omega)]; exact hz a (by omega) (by omega)
  obtain ⟨k0, c0, s8, hk0, hc0, hst8, hpc8, hwdp8, hregs8, hmem8⟩ :=
    wotsBuildDp_spec codeAt_wotsBuildDp_sign 0 (by decide) s7 rfl hx10_7 (by rw [hsp7]; exact hspOk) hz7
  have hpc8' : s8.pc = 0x2c04#64 := by
    rw [hpc8]; simp only [s7, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- dpb+4: `li a0, 1`; dpb+5: `jal ra, wots_build_dp`
  have hF := Steps.of_li_a0_code hcd 4 0x00100513#32 1#12 rfl rfl s8 (by rw [hpc8']; rfl)
  set s9 := (s8.setReg .x10 (signExtend12 1#12)).setPC (s8.pc + 4#64)
  have hpc9 : s9.pc = 0x2c08#64 := by show s8.pc + 4#64 = _; rw [hpc8']; decide
  have hG : Steps signImage s9 1 1 ((s9.setReg .x1 0x2c0c#64).setPC AutoLayout.SG_PC_wots_build_dp) :=
    Steps.of_jal_ra_code hcd 5 0x0d4000ef#32 _ rfl rfl _ _ rfl (by decide) s9 (by rw [hpc9]; rfl)
  set s10 := (s9.setReg .x1 0x2c0c#64).setPC AutoLayout.SG_PC_wots_build_dp
  have hsp8 : s8.getReg .x2 = SEL_BASE := by rw [hregs8 .x2 (by decide)]; exact hsp7
  have hsp10 : s10.getReg .x2 = SEL_BASE := by
    rw [getReg_setReg_setPC_ne _ _ _ _ _ (by decide), getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; exact hsp8
  have hx10_10 : s10.getReg .x10 = BitVec.ofNat 64 1 := by
    rw [getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; simp only [s9, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hm8_10 : ∀ a, s10.getMem a = s8.getMem a := fun a => by
    rw [getMem_setReg_setPC, getMem_setReg_setPC]
  have hmem8' : ∀ a : Word, (a.toNat < 0x40000 ∨ 0x4f060 ≤ a.toNat) → (a.toNat < 0xffedd0 ∨ 0xffee00 ≤ a.toNat) →
      s8.getMem a = s7.getMem a := by
    intro a h1 h2
    apply hmem8; intro r hr
    simp only [wotsBuildDpMem, hsp7, SEL_BASE_toNat, SEL_LO, hb0, he0, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1
    · exact h2
  have hz10 : WotsDpZeroed 1 s10 := by
    intro a h1 h2 _
    rw [hb1] at h1; rw [he1] at h2
    rw [hm8_10, hmem8' a (by omega) (by omega), hm07 a (by omega) (by omega)]
    exact hz a (by omega) (by omega)
  obtain ⟨k1, c1, s11, hk1, hc1, hst11, hpc11, hwdp11, hregs11, hmem11⟩ :=
    wotsBuildDp_spec codeAt_wotsBuildDp_sign 1 (by decide) s10 rfl hx10_10 (by rw [hsp10]; exact hspOk) hz10
  have hpc11' : s11.pc = 0x2c0c#64 := by
    rw [hpc11]; simp only [s10, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hmem11' : ∀ a : Word, (a.toNat < 0x50000 ∨ 0x5ccb0 ≤ a.toNat) → (a.toNat < 0xffedd0 ∨ 0xffee00 ≤ a.toNat) →
      s11.getMem a = s10.getMem a := by
    intro a h1 h2
    apply hmem11; intro r hr
    simp only [wotsBuildDpMem, hsp10, SEL_BASE_toNat, SEL_LO, hb1, he1, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1
    · exact h2
  -- dpb+6: `j 0x1008`
  have hH : Steps signImage s11 1 1 (s11.setPC 0x1008#64) :=
    Steps.of_j_code hcd 6 0xbfcfe06f#32 _ rfl rfl _ (by decide) s11 (by rw [hpc11']; rfl)
  set t := s11.setPC 0x1008#64
  have hsteps : Steps signImage s (1 + 1 + kb + 1 + 106 + 1 + 1 + k0 + 1 + 1 + k1 + 1)
      (1 + 1 + cb + 1 + 106 + 1 + 1 + c0 + 1 + 1 + c1 + 1) t :=
    Steps.of_eq (hA.trans (hB.trans (hstb.trans (hC.trans (hst5.trans (hD.trans (hE.trans (hst8.trans
      (hF.trans (hG.trans (hst11.trans hH)))))))))))
      (by omega) (by omega)
  have hmt11 : ∀ a, t.getMem a = s11.getMem a := fun a => MachineState.getMem_setPC
  refine ⟨_, _, t, ?_, ?_, hsteps, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold DPB_STEPS; have := hk0; have := hk1; omega
  · unfold DPB_CYCLES; omega
  · -- BGS-DP: written by `bgs_build_dp` (`s3`), untouched afterwards
    intro m hm rem hrem
    rw [← hdp3 m hm rem hrem]
    congr 1
    apply getHalfword_of_getMem
    have ha : (alignToDword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat < 0x1600 := by
      rw [alignToDword_toNat]
      have hE : BGS_E = 14 := rfl
      have : (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)).toNat = 0x1400 + (64 * m + 2 * rem) := by
        simp only [ADDR_DP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [this]; omega
    rw [hmt11, hmem11' _ (by omega) (by omega), hm8_10, hmem8' _ (by omega) (by omega), hm37 _ (by omega)]
  · -- HT2: written by `ht2_init` (`s5`)
    refine Ht2ParamsAt.of_getMem hht5 fun a h1 h2 => ?_
    rw [hmt11, hmem11' a (by omega) (by omega), hm8_10, hmem8' a (by omega) (by omega),
      getMem_setReg_setPC, getMem_setReg_setPC]
  · -- WOTS DP group 0: written by the first build (`s8`)
    refine hwdp8.of_getMem_eq fun a h1 h2 => ?_
    rw [hb0] at h1; rw [he0] at h2
    rw [hmt11, hmem11' a (by omega) (by omega), hm8_10]
  · refine hwdp11.of_getMem_eq fun a _ _ => ?_
    exact hmt11 a
  · simp only [t, MachineState.getReg_setPC]; rw [hregs11 .x2 (by decide)]; exact hsp10
  · intro a ha
    have h1 := ha (0x1400, 0x1600) (by simp [dpbMem])
    have h2 := ha (0x40000, 0x5e200) (by simp [dpbMem])
    have h3 := ha (0xffedd0, 0xffee00) (by simp [dpbMem])
    simp only at h1 h2 h3
    rw [hmt11, hmem11' a (by omega) h3, hm8_10, hmem8' a (by omega) h3, hm07 a h1 (by omega)]


theorem bv_ofNat_toNat_self (x : Word) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

theorem rAt_zero (r0 : RVal) : rAt r0 0 = r0 := by simp [rAt]

/-- `_start` words `0..29` (gate carry: up to the `jal ttab` hook at word `30`). -/
def START_STEPS : Nat := 1 + 204 + DPB_STEPS + 21 + 1 + 6
def START_CYCLES : Nat := 1 + 204 + DPB_CYCLES + 21 + ORACLE_QUERY_RISCV_CYCLES + 6

theorem start_spec (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk, msg)) (hQuery (wirePrfMsg (skPrfOf sk) msg)) START_STEPS
      (fun t ans c =>
        t.pc = 0x1078#64 ∧ SignStatic sk msg t ∧ MemoAt t MemoPR.empty ∧
        t.getMem 0x1E038#64 = 0#64 ∧ RRegs t (rAt (rOfAns ans) 0) ∧
        c.steps ≤ START_STEPS ∧ c.cycles ≤ START_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
  obtain ⟨hpc0, hinit⟩ := initialState_sign_props sk msg
  set s0 := initialState submission .sign (sk, msg)
  -- 1. `call init_tables`
  have hj0 : Steps signImage s0 1 1 ((s0.setReg .x1 0x1004#64).setPC AutoLayout.SG_PC_init_tables) :=
    Steps.of_jal_ra_code codeAt_c0 0 0x4d0000ef#32 _ rfl rfl _ _ rfl (by decide) s0 (by rw [hpc0]; rfl)
  set s1 := (s0.setReg .x1 0x1004#64).setPC AutoLayout.SG_PC_init_tables
  obtain ⟨s2, hst2, hpc2, hccap2, hht2, hregs2, hmem2⟩ := initTables_spec codeAt_initTables_sign s1 rfl
  have hpc2' : s2.pc = 0x1004#64 := by
    rw [hpc2]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 2. word 1 `j dpb`: `bgs_build_dp`, `ht2_init`, `wots_build_dp 0/1`, back to word 2
  have hsp2 : s2.getReg .x2 = SEL_BASE := by
    rw [hregs2 .x2 (by decide)]; simp only [s1, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)]; exact hinit.sp
  have hm02 : ∀ a : Word, (a.toNat < 0x1320 ∨ 0x1328 ≤ a.toNat) → (a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat) →
      s2.getMem a = s0.getMem a := by
    intro a h1 h2
    rw [hmem2 a (fun r hr => by simp [initTablesMem] at hr; rcases hr with rfl | rfl; exacts [h1, h2])]
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hz2 : ∀ a : Word, 0x40000 ≤ a.toNat → a.toNat < 0x5e200 → s2.getMem a = 0#64 := fun a h1 h2 => by
    rw [hm02 a (by omega) (by omega)]; exact hinit.zero a (by omega) h2
  obtain ⟨k4, c4, s4, hk4, hc4, hst4, hpc4', hdp4, hht2_4, hw0_4, hw1_4, hsp4, hmem4⟩ :=
    dpb_spec s2 hpc2' hccap2 hsp2 hz2
  -- memory from `s0` to `s4`
  have hm04 : MemEqOutside [(0x1320, 0x1328), (0x2c00, 0x2e00), (0x1400, 0x1600), (0x40000, 0x5e200),
      (0xffedd0, 0xffee00)] s0 s4 := by
    intro a ha
    rw [hmem4 a (fun r hr => by
      simp [dpbMem] at hr; rcases hr with rfl | rfl | rfl <;> exact ha _ (by simp))]
    exact hm02 a (ha (0x1320, 0x1328) (by simp)) (ha (0x2c00, 0x2e00) (by simp))
  have hccap4 : CCapTableAt s4 := by
    intro j hj; rw [← hccap2 j hj]; apply getByte_of_getMem
    apply hmem4; intro r hr; simp [dpbMem] at hr
    have : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
      simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [alignToDword_toNat, this]; rcases hr with rfl | rfl | rfl <;> simp <;> omega
  have hht4 : HtParamsTableAt s4 := by
    have hht3 : HtParamsTableAt s2 := hht2
    intro l hl
    have hb := hht3 l hl
    simp only at hb ⊢
    have key : ∀ c : Word, c.toNat ≤ 104 →
        s4.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) =
          s2.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) := by
      intro c hc; apply hmem4; intro r hr; simp [dpbMem] at hr
      have htn : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c).toNat = 0x2c00 + 128 * l + c.toNat := by
        simp only [ADDR_HT_PARAMS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [htn]; rcases hr with rfl | rfl | rfl <;> simp <;> omega
    have key0 := key 0#64 (by decide)
    rw [BitVec.add_zero] at key0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hb
    exact ⟨key0.trans h1, (key _ (by decide)).trans h2, (key _ (by decide)).trans h3,
      (key _ (by decide)).trans h4, (key _ (by decide)).trans h5, (key _ (by decide)).trans h6,
      (key _ (by decide)).trans h7, (key _ (by decide)).trans h8, (key _ (by decide)).trans h9,
      (key _ (by decide)).trans h10, (key _ (by decide)).trans h11, (key _ (by decide)).trans h12⟩
  have hlow4 : ∀ a : Word, a.toNat < 0x1320 → s4.getMem a = s0.getMem a := fun a ha =>
    hm04 a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (left; simp; omega))
  -- 3. `PRF_msg` block (21 steps) + `ecall`
  have hst5 := symRun_reloc sSymPrf sIndepPrf codeAt_prf s4 hpc4' trivial
  set s5 := sSymPrf.res.st.toState s4 (sSymPrf.res.pc.eval s4 + (0x1008#64 - 0x1000#64))
  have hpc5 : s5.pc = 0x105c#64 := by simp only [s5, SymState.toState_pc, sSymPrf.res, E.eval]; decide
  have hregs5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s4 s5 := SymState.regsPreserved sPresPrf s4 _
  have hmem5 : MemEqOutside [(0x1000, 0x1040)] s4 s5 := by
    apply SymState.memEqOutside s4 _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1040) (by simp)
    simp only [sSymPrf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
  have hs5_x5 : s5.getReg .x5 = 0#64 := by simp [s5, sSymPrf.res, RegFile.get, E.eval]
  have hs5_x10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, sSymPrf.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs5_x11 : s5.getReg .x11 = 64#64 := by simp [s5, sSymPrf.res, RegFile.get, E.eval]
  have hs5_x12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, sSymPrf.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfE : fetch signImage s5 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_e23 0 _ rfl s5 (by rw [hpc5]; decide), decode_ecall]
  have hvalid : hashArgumentsValid s5 = true :=
    hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT 1 hs5_x10 hs5_x11 hs5_x12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hp0 : s4.getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 := (hlow4 _ (by decide)).trans hinit.prf.1
  have hp8 : s4.getMem 8#64 = (skPrfOf sk).extractLsb' 64 64 := (hlow4 _ (by decide)).trans hinit.prf.2
  have hg0 : s4.getMem 48#64 = msg.extractLsb' 0 64 := (hlow4 _ (by decide)).trans hinit.msg.1
  have hg1 : s4.getMem 56#64 = msg.extractLsb' 64 64 := (hlow4 _ (by decide)).trans hinit.msg.2.1
  have hg2 : s4.getMem 64#64 = msg.extractLsb' 128 64 := (hlow4 _ (by decide)).trans hinit.msg.2.2.1
  have hg3 : s4.getMem 72#64 = msg.extractLsb' 192 64 := (hlow4 _ (by decide)).trans hinit.msg.2.2.2
  have hquery : hashInput s5 = wirePrfMsg (skPrfOf sk) msg := by
    rw [hashInput_eq_mkQuery s5 ADDR_HBUF 1 le_rfl hs5_x10 hs5_x11 (by decide) (by decide)]
    unfold wirePrfMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, TAG_PRF_MSG, hp0, hp8, hg0, hg1, hg2, hg3]
  have hPre : Steps signImage s0 (1 + 204 + k4 + 21) (1 + 204 + c4 + 21) s5 :=
    Steps.of_eq (hj0.trans (hst2.trans (hst4.trans hst5))) (by simp [sSymPrf.res]; omega)
      (by simp [sSymPrf.res]; omega)
  have hPreHash := SimRun.steps_then hPre (SimRun.of_hash hfE hs5_x5 hvalid hquery)
  refine (SimRun.then_steps_var (M := 6) hPreHash ?_).conseq (by unfold START_STEPS; omega)
    (fun _ _ _ h _ => h)
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  -- 4. after the hash: `HOUT ← ans`; post block (6 steps: `s0, s1 ← R`), ending at the `jal ttab` hook (word 30)
  set s6 := writeHash s5 ans
  have hpc6 : s6.pc = 0x1060#64 := by rw [writeHash_pc, hpc5]; decide
  have hw := writeHash_getMem_words s5 ans
  rw [hs5_x12] at hw
  simp only [ADDR_HOUT] at hw
  have hst7 := symRun_reloc sSymPost sIndepPost codeAt_post s6 hpc6 trivial
  set s7 := sSymPost.res.st.toState s6 (sSymPost.res.pc.eval s6 + (0x1060#64 - 0x1000#64))
  have hpc7 : s7.pc = 0x1078#64 := by simp only [s7, SymState.toState_pc, sSymPost.res, E.eval]; decide
  have hregs7 : RegsPreserved [.x6, .x8, .x9] s6 s7 := SymState.regsPreserved sPresPost s6 _
  have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil sMemNilPost s6 _
  have hs7_x8 : s7.getReg .x8 = ans.extractLsb' 0 64 := by
    have h0 : s6.getMem 4608#64 = ans.extractLsb' 0 64 := hw.1
    simp [s7, sSymPost.res, RegFile.get, E.eval, h0]
  have hs7_x9 : s7.getReg .x9 = (ans.extractLsb' 64 64 <<< 31) >>> 31 := by
    have h8 : s6.getMem 4616#64 = ans.extractLsb' 64 64 := hw.2.1
    simp [s7, sSymPost.res, RegFile.get, E.eval, BinOp.eval, h8]
  -- memory from `s4` to `s7`
  have hm47 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s4 s7 := by
    intro a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    have h2 := ha (0x1200, 0x1220) (by simp)
    rw [hmem7, writeHash_getMem_ne s5 ans a, hmem5 a (fun r hr => by simp at hr; subst hr; exact h1)]
    all_goals (rw [hs5_x12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2)
  have hstat4 : SignStatic sk msg s4 :=
    ⟨hsp4, hinit.sel.of_memEqOutside hm04
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide),
      ⟨(hlow4 _ (by decide)).trans hinit.seed.1, (hlow4 _ (by decide)).trans hinit.seed.2⟩,
      ⟨hg0, hg1, hg2, hg3⟩, hccap4, hht4, hdp4, hht2_4, hw0_4, hw1_4⟩
  have hsp7 : s7.getReg .x2 = s4.getReg .x2 := by
    rw [hregs7 .x2 (by decide), writeHash_getReg, hregs5 .x2 (by decide)]
  obtain ⟨hrp, hhi⟩ := rPair_split ans
  refine ⟨6, 6, s7, le_rfl, hst7, hpc7, ?_, ?_, ?_, ?_, ?_⟩
  · exact hstat4.of_memEqOutside hsp7 hm47 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SEL_LO])
  · refine MemoAt.empty fun a h1 h2 => ?_
    rw [hm47 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; simp; omega)),
      hm04 a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp; omega))]
    exact hinit.zero a h1 (by omega)
  · rw [hm47 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; decide)),
      hm04 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact hinit.zero _ (by decide) (by decide)
  · rw [rAt_zero]
    refine ⟨(ans.extractLsb' 0 64).toNat, ((ans.extractLsb' 64 64 <<< 31) >>> 31).toNat,
      (ans.extractLsb' 0 64).isLt, hhi, hrp.symm, ?_, ?_⟩
    · rw [hs7_x8, bv_ofNat_toNat_self]
    · rw [hs7_x9, bv_ofNat_toNat_self]
  · have hqb : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := rfl
    simp only [ExecCost.add, hqb]
    unfold START_STEPS START_CYCLES ORACLE_QUERY_RISCV_CYCLES
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> trivial

/-- `_start` words `31..44` after the top-table build (`s3 = 0`, `t3 = 0`, then the first `sign_hmsg_setup`),
    ending at `sign_hmsg_loop` with trial `0` (`14` steps). -/
theorem start2_spec (sk : SecretKey) (msg : Message) (r : RVal) (tbl : Nat → Nat → BitVec 256) (s : MachineState)
    (hpc : s.pc = 0x107c#64) (hstat : SignStatic sk msg s) (hmemo : MemoAt s MemoPR.empty)
    (hcnt : s.getMem 0x1E038#64 = 0#64) (hr : RRegs s r) (hx21 : s.getReg .x21 = 0#64) (htbl : TblAt s tbl) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = AutoLayout.SG_PC_sign_hmsg_loop ∧ SignStatic sk msg t ∧
      MemoAt t MemoPR.empty ∧ t.getMem 0x1E038#64 = 0#64 ∧ RRegs t r ∧ t.getReg .x19 = BitVec.ofNat 64 0 ∧
      t.getReg .x18 = 0x1000#64 ∧ t.getReg .x20 = BitVec.ofNat 64 M_FTS ∧ t.getReg .x21 = 0#64 ∧ HBufMsg t msg ∧
      TblAt t tbl := by
  have hst7 := symRun_reloc sSymPost2 sIndepPost2 codeAt_post2 s hpc trivial
  set s7 := sSymPost2.res.st.toState s (sSymPost2.res.pc.eval s + (0x107c#64 - 0x1000#64))
  have hpc7 : s7.pc = 0x1084#64 := by simp only [s7, SymState.toState_pc, sSymPost2.res, E.eval]; decide
  have hregs7 : RegsPreserved [.x19, .x28] s s7 := SymState.regsPreserved sPresPost2 s _
  have hmem7 : ∀ a, s7.getMem a = s.getMem a := SymState.memEq_of_nil sMemNilPost2 s _
  have hs7_x19 : s7.getReg .x19 = 0#64 := by simp [s7, sSymPost2.res, RegFile.get, E.eval]
  have hs7_x28 : s7.getReg .x28 = 0#64 := by simp [s7, sSymPost2.res, RegFile.get, E.eval]
  have hst8 := symRun_reloc hSymSetup hIndepSetup codeAt_setup s7 hpc7 trivial
  set s8 := hSymSetup.res.st.toState s7 (hSymSetup.res.pc.eval s7 + (0x1084#64 - 0x1000#64))
  have hregs8 : RegsPreserved [.x7, .x18, .x20] s7 s8 := SymState.regsPreserved hPresSetup s7 _
  have hmem8 : MemEqOutside [(0x1018, 0x1040)] s7 s8 := by
    apply SymState.memEqOutside s7 _
    intro kv hkv a ha
    have h0 := ha (0x1018, 0x1040) (by simp)
    simp only [hSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
  have hm : MemEqOutside [(0x1018, 0x1040)] s s8 := fun a ha => by rw [hmem8 a ha, hmem7]
  have hsp8 : s8.getReg .x2 = s.getReg .x2 := by rw [hregs8 .x2 (by decide), hregs7 .x2 (by decide)]
  obtain ⟨g0, g1, g2, g3⟩ := hstat.msg
  refine ⟨s8, Steps.of_eq (hst7.trans hst8) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s8, SymState.toState_pc, hSymSetup.res, E.eval, CmpOp.eval, hs7_x28]; decide
  · exact hstat.of_memEqOutside hsp8 hm (by intro r hr; simp at hr; subst hr; simp [StaticFree, SEL_LO])
  · exact hmemo.of_memEqOutside hm (by intro r hr; simp at hr; subst hr; left; decide)
  · rw [hm _ (fun r hr => by simp at hr; subst hr; right; decide)]; exact hcnt
  · obtain ⟨lo, hi, hlo, hhi, hrp, h8, h9⟩ := hr
    exact ⟨lo, hi, hlo, hhi, hrp, by rw [hregs8 .x8 (by decide), hregs7 .x8 (by decide), h8],
      by rw [hregs8 .x9 (by decide), hregs7 .x9 (by decide), h9]⟩
  · rw [hregs8 .x19 (by decide), hs7_x19]
  · simp [s8, hSymSetup.res, RegFile.get, E.eval]
  · (simp [s8, hSymSetup.res, RegFile.get, E.eval]) <;> rfl
  · rw [hregs8 .x21 (by decide), hregs7 .x21 (by decide), hx21]
  · have e0 : s7.getMem 48#64 = msg.extractLsb' 0 64 := (hmem7 _).trans g0
    have e1 : s7.getMem 56#64 = msg.extractLsb' 64 64 := (hmem7 _).trans g1
    have e2 : s7.getMem 64#64 = msg.extractLsb' 128 64 := (hmem7 _).trans g2
    have e3 : s7.getMem 72#64 = msg.extractLsb' 192 64 := (hmem7 _).trans g3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s8, hSymSetup.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3]
  · exact htbl.of_frame fun a h1 h2 => hm a (fun r hr => by simp at hr; subst hr; right; omega)


/-! ### 4. Accept path: `sign_hmsg_ok` → `sign_bgs_layer` (words `75..96`) -/

shrincs_block oSymSave := symRun {} (sb 76 10) 0x1000#64 14
shrincs_block oSymPre := symRun {} (sb 87 9) 0x1000#64 14

theorem oIndepSave : allPcIndep (sb 76 10) = true := rfl
theorem oIndepPre : allPcIndep (sb 87 9) = true := rfl
theorem oPresSave : regFilePreserved [.x6, .x10, .x14, .x15, .x16] oSymSave.res.st.regs = true := rfl
theorem oPresPre : regFilePreserved [.x4, .x5, .x6, .x8, .x18, .x20, .x21, .x27] oSymPre.res.st.regs = true := rfl
theorem oMemNilPre : oSymPre.res.st.mem = [] := rfl

theorem codeAt_c75 : CodeAt signImage 0x112c#64 (sb 75 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_save : CodeAt signImage 0x1130#64 (sb 76 10) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c86 : CodeAt signImage 0x1158#64 (sb 86 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_opre : CodeAt signImage 0x115c#64 (sb 87 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem w0_shr27 (ans : BitVec 256) : hMsgW0 ans >>> (27 : Nat) = BitVec.ofNat 64 (extractPos ans).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  unfold hMsgW0 extractPos
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  omega

/-- The `9` unranked rank indices of `ans` in `RANKS` (as `d180Sel` codebook indices). -/
def RanksAt (s : MachineState) (ans : BitVec 256) : Prop :=
  ∀ idx : Fin BGS_R,
    (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val

theorem hmsgOk_spec (sk : SecretKey) (msg : Message) (r : RVal) (i : Nat) (ans : BitVec 256) (m : MemoPR)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_sign_hmsg_ok) (hstat : SignStatic sk msg s)
    (hmemo : MemoAt s m) (hdig : DigAt s ans) (hr : RRegs s r) (hx21 : s.getReg .x21 = 0#64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 i) :
    ∃ t, Steps signImage s 202 262 t ∧ t.pc = AutoLayout.SG_PC_sign_bgs_layer ∧
      SignStatic sk msg t ∧ MemoAt t m ∧ DigAt t ans ∧ RanksAt t ans ∧
      RStateAt t r i ∧ t.getMem 0x2b10#64 = 0#64 ∧ NarrAt t 13 (r.setWidth 129) ∧
      t.getReg .x4 = BitVec.ofNat 64 (extractPos ans).toNat ∧ t.getReg .x27 = hMsgW1 ans ∧
      t.getReg .x8 = 8#64 ∧ t.getReg .x18 = 0#64 ∧ t.getReg .x21 = 0x7000#64 ∧ t.getReg .x20 = 54#64 ∧
      MemEqOutside [(0x1330, 0x1348), (0x2b00, 0x2b20), (0x31a0, 0x31b8)] s t := by
  obtain ⟨lo, hi, hlo, hhi, hrp, hx8, hx9⟩ := hr
  obtain ⟨hn0, hn1, hn2⟩ := rPair_regs r lo hi hrp.symm hlo hhi
  -- 1. `call bgs_extract_ranks`
  have hj0 : Steps signImage s 1 1 ((s.setReg .x1 0x1130#64).setPC AutoLayout.SG_PC_bgs_extract_ranks) :=
    Steps.of_jal_ra_code codeAt_c75 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x1130#64).setPC AutoLayout.SG_PC_bgs_extract_ranks
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, hst2, hpc2, hranks2, hregs2, hmem2⟩ :=
    bgsExtractRanks_spec codeAt_bgsExtractRanks_sign ans s1 rfl ((hs1m _).trans hdig.2.2.1)
      ((hs1m _).trans hdig.2.2.2) (hstat.sel.of_getMem_eq fun a _ => hs1m a)
  have hpc2' : s2.pc = 0x1130#64 := by
    rw [hpc2]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hrg12 : ∀ rg, rg ≠ .x1 → rg ∉ bgsExtractRanksClob → s2.getReg rg = s.getReg rg := fun rg h1 h2 => by
    rw [hregs2 rg h2]; simp only [s1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h1)
  -- 2. save `RSTATE`, `a4..a6 = R`, `a0 = 13`
  have hs2_x8 := hrg12 .x8 (by decide) (by decide)
  have hs2_x9 := hrg12 .x9 (by decide) (by decide)
  have hs2_x19 := hrg12 .x19 (by decide) (by decide)
  have hs2_x21 := hrg12 .x21 (by decide) (by decide)
  have hst3 := symRun_reloc oSymSave oIndepSave codeAt_save s2 hpc2' trivial
  set s3 := oSymSave.res.st.toState s2 (oSymSave.res.pc.eval s2 + (0x1130#64 - 0x1000#64))
  have hpc3 : s3.pc = 0x1158#64 := by simp only [s3, SymState.toState_pc, oSymSave.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x6, .x10, .x14, .x15, .x16] s2 s3 := SymState.regsPreserved oPresSave s2 _
  have hmem3 : MemEqOutside [(0x2b00, 0x2b20)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h0 := ha (0x2b00, 0x2b20) (by simp)
    simp only [oSymSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 13 := by simp [s3, oSymSave.res, RegFile.get, E.eval]
  have hs3_x14 : s3.getReg .x14 = nodeLo0 (r.setWidth 129) := by
    rw [hn0]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x8, hx8]
  have hs3_x15 : s3.getReg .x15 = nodeLo1 (r.setWidth 129) := by
    rw [hn1]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x9, hx9]
  have hs3_x16 : s3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (r.setWidth 129)) := by
    rw [hn2]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x21, hx21]
  -- 3. `call write_sig_node` (`NARR[13] ← R`)
  have hj4 : Steps signImage s3 1 1 ((s3.setReg .x1 0x115c#64).setPC AutoLayout.SG_PC_write_sig_node) :=
    Steps.of_jal_ra_code codeAt_c86 0 _ _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3]; rfl)
  set s4 := (s3.setReg .x1 0x115c#64).setPC AutoLayout.SG_PC_write_sig_node
  have hs4r : ∀ rg, rg ≠ .x1 → s4.getReg rg = s3.getReg rg := fun rg h => by
    simp only [s4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  obtain ⟨s5, hst5, hpc5, hnarr5, _, hfar5, hregs5⟩ :=
    writeSigNode_narr codeAt_writeSigNode_sign s4 rfl 13 (by decide)
      ((hs4r .x10 (by decide)).trans hs3_x10) (r.setWidth 129)
      ((hs4r .x14 (by decide)).trans hs3_x14) ((hs4r .x15 (by decide)).trans hs3_x15)
      ((hs4r .x16 (by decide)).trans hs3_x16)
  have hpc5' : s5.pc = 0x115c#64 := by
    rw [hpc5]; simp only [s4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 4. `tp = pos`, `s11 = w1`, `s0 = 8`, `s2 = 0`, `s5 = RCUR`, `s4 = 54`
  have hst6 := symRun_reloc oSymPre oIndepPre codeAt_opre s5 hpc5' trivial
  set s6 := oSymPre.res.st.toState s5 (oSymPre.res.pc.eval s5 + (0x115c#64 - 0x1000#64))
  have hregs6 : RegsPreserved [.x4, .x5, .x6, .x8, .x18, .x20, .x21, .x27] s5 s6 :=
    SymState.regsPreserved oPresPre s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil oMemNilPre s5 _
  -- memory from `s` to `s5`
  have hm05 : MemEqOutside [(0x1330, 0x1348), (0x2b00, 0x2b20), (0x31a0, 0x31b8)] s s5 := by
    intro a ha
    have h1 := ha (0x1330, 0x1348) (by simp)
    have h2 := ha (0x2b00, 0x2b20) (by simp)
    have h3 := ha (0x31a0, 0x31b8) (by simp)
    rw [hfar5 a (by simp at h3 ⊢; omega)]
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hmem3 a (fun r hr => by simp at hr; subst hr; exact h2),
      hmem2 a (fun r hr => by simp [bgsExtractRanksMem] at hr; subst hr; exact h1), hs1m]
  have hm06 : MemEqOutside [(0x1330, 0x1348), (0x2b00, 0x2b20), (0x31a0, 0x31b8)] s s6 :=
    fun a ha => (hmem6 a).trans (hm05 a ha)
  have hs5r : ∀ rg, rg ∉ writeSigNodeClob → rg ≠ .x1 → s5.getReg rg = s3.getReg rg := fun rg h1 h2 =>
    (hregs5 rg h1).trans (hs4r rg h2)
  have hs5_x2 : s5.getReg .x2 = s.getReg .x2 := by
    rw [hs5r .x2 (by decide) (by decide), hregs3 .x2 (by decide), hrg12 .x2 (by decide) (by decide)]
  have hdig6 : s5.getMem 0x1240#64 = hMsgW0 ans ∧ s5.getMem 0x1248#64 = hMsgW1 ans := by
    have e0 := hm05 0x1240#64 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp)
    have e1 := hm05 0x1248#64 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp)
    exact ⟨e0.trans hdig.1, e1.trans hdig.2.1⟩
  refine ⟨s6, Steps.of_eq (hj0.trans (hst2.trans (hst3.trans (hj4.trans (hst5.trans hst6)))))
    (by simp [oSymSave.res, oSymPre.res]) (by simp [oSymSave.res, oSymPre.res]), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm06⟩
  · simp only [s6, SymState.toState_pc, oSymPre.res, E.eval]; decide
  · exact hstat.of_memEqOutside ((hregs6 .x2 (by decide)).trans hs5_x2) hm06
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [StaticFree, SEL_LO])
  · exact hmemo.of_memEqOutside hm06 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans hdig.1
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans hdig.2.1
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans
        hdig.2.2.1
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans
        hdig.2.2.2
  · intro idx
    have hidx := idx.isLt; unfold BGS_R at hidx
    rw [← hranks2 idx]
    congr 1
    apply getHalfword_of_getMem
    rw [hmem6, hfar5 _ (by
        have : (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)).toNat = 0x1330 + 2 * idx.val := by
          have := idx.isLt; simp only [ADDR_RANKS, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold BGS_R at this; omega
        rw [alignToDword_toNat, this]; omega)]
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    apply hmem3; intro r hr; simp at hr; subst hr
    have : (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)).toNat = 0x1330 + 2 * idx.val := by
      have := idx.isLt; simp only [ADDR_RANKS, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold BGS_R at this; omega
    rw [alignToDword_toNat, this]; omega
  · have hsave : ∀ a : Word, (a = 0x2b00#64 ∨ a = 0x2b08#64 ∨ a = 0x2b10#64 ∨ a = 0x2b18#64) →
        s6.getMem a = s3.getMem a := by
      intro a ha
      rw [hmem6, hfar5 a (by rcases ha with rfl | rfl | rfl | rfl <;> simp)]
      simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    refine ⟨lo, hi, hlo, hhi, hrp, ?_, ?_, ?_⟩
    · rw [hsave _ (by simp)]; simp [s3, oSymSave.res, memEval, Addr.eval, E.eval, hs2_x8, hx8]
    · rw [hsave _ (by simp)]; simp [s3, oSymSave.res, memEval, Addr.eval, E.eval, hs2_x9, hx9]
    · rw [hsave _ (by simp)]; simp [s3, oSymSave.res, memEval, Addr.eval, E.eval, hs2_x19, hx19]
  · rw [hmem6, hfar5 _ (by simp)]
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    simp [s3, oSymSave.res, memEval, Addr.eval, E.eval, hs2_x21, hx21]
  · exact ⟨(hmem6 _).trans hnarr5.1, (hmem6 _).trans hnarr5.2.1, (hmem6 _).trans hnarr5.2.2⟩
  · have h := hdig6.1; simp [s6, oSymPre.res, RegFile.get, E.eval, BinOp.eval, h, w0_shr27]
  · have h := hdig6.2; simp [s6, oSymPre.res, RegFile.get, E.eval, h]
  · simp [s6, oSymPre.res, RegFile.get, E.eval]
  · simp [s6, oSymPre.res, RegFile.get, E.eval]
  · simp [s6, oSymPre.res, RegFile.get, E.eval]
  · simp [s6, oSymPre.res, RegFile.get, E.eval]

end ShrincsGolfCandidate.Bgs4.Machine.SignStart
