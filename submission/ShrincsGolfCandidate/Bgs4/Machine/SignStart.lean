import ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
import ShrincsGolfCandidate.Bgs4.Machine.SignPrecomp

/-!
# `S = 2,889 B` signer: entry prefix and accept path of `_start` (`SignStart.lean`)

- `SignStatic`: what every phase of the signer keeps intact (`sp = WOTS_DP_BASE`, the D180 select table,
  the WOTS DP table, the secret seed and message inputs, the `CCAP` / `HT_PARAMS` / BGS-DP tables,
  and the precomputed layer-3 hypertree `T_3` + `L3_AUTH1_MOD` table), with a frame lemma.
- `initialState` facts for the `sign` image (`data2889 = wotsDpData ++ d180SelData`).
- `start_spec`: `_start` words `0..46` (`init_tables`, `bgs_build_dp`, `precompute_t3`, `PRF_msg`,
  first `sign_hmsg_setup`) against `precomputeT3M (skSeedOf sk) >>= fun t3 => hQuery (wirePrfMsg skPrf msg) >>= fun ans => pure (t3, ans)`.
- `hmsgOk_spec`: accept path (`words 76..97`) from `sign_hmsg_ok` (`0x1130`) to `sign_bgs_layer` (`0x1184`).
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
open ShrincsGolfCandidate.Bgs4.Machine.SignLeafPre
open ShrincsGolfCandidate.Bgs4.Machine.SignPrecomp
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase (SkSeedAt)
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. The static invariant -/

/-- What every phase of the signer keeps intact after `precompute_t3`. -/
structure SignStatic (sk : SecretKey) (msg : Message) (t3Fn : Nat → Nat → Node) (s : MachineState) : Prop where
  sp : s.getReg .x2 = WOTS_DP_BASE
  sel : SelTableAt s
  wdp : WotsDpTableAt s
  seed : SkSeedAt s (skSeedOf sk)
  msg : MsgAt s msg
  ccap : CCapTableAt s
  ht : HtParamsTableAt s
  dp : BgsDpTableAt s
  t3 : T3TableAt t3Fn s
  t3m : T3InMerkle t3Fn
  l3mod : L3Auth1ModTableAt (l3Auth1ModOf t3Fn) s

/-- A written range that avoids inputs `[0, 80)`, tables, `T_3`, `L3_AUTH1_MOD`, and `data2889` (`≥ DATA_LO`). -/
def StaticFree (r : Nat × Nat) : Prop :=
  80 ≤ r.1 ∧ (r.2 ≤ 0x1320 ∨ 0x1328 ≤ r.1) ∧ (r.2 ≤ 0x1400 ∨ 0x1600 ≤ r.1) ∧
    (r.2 ≤ 0x2c00 ∨ 0x2e00 ≤ r.1) ∧
    (r.2 ≤ 0x20000 ∨ 0x44000 ≤ r.1) ∧ (r.2 ≤ 0x50000 ∨ 0x50340 ≤ r.1) ∧
    r.2 ≤ DATA_LO

theorem getByte_of_getMem {s t : MachineState} {a : Word}
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem getHalfword_of_getMem {s t : MachineState} {a : Word}
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getHalfword a = s.getHalfword a := by
  unfold MachineState.getHalfword; rw [h]

theorem getWord32_of_getMem {s t : MachineState} {a : Word}
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getWord32 a = s.getWord32 a := by
  unfold MachineState.getWord32; rw [h]

theorem SignStatic.of_memEqOutside {sk : SecretKey} {msg : Message} {t3 : Nat → Nat → Node}
    {s t : MachineState} {ranges : List (Nat × Nat)} (h : SignStatic sk msg t3 s)
    (hsp : t.getReg .x2 = s.getReg .x2) (hm : MemEqOutside ranges s t)
    (hr : ∀ r ∈ ranges, StaticFree r) :
    SignStatic sk msg t3 t := by
  have low : ∀ a : Word, a.toNat < 80 → t.getMem a = s.getMem a := fun a ha =>
    hm a fun r hrr => Or.inl (by have := (hr r hrr).1; omega)
  refine ⟨hsp.trans h.sp,
    h.sel.of_memEqOutside hm (fun r hrr => le_trans (hr r hrr).2.2.2.2.2.2 (by unfold DATA_LO SEL_LO; decide)),
    h.wdp.of_memEqOutside hm (fun r hrr => (hr r hrr).2.2.2.2.2.2),
    ?_, ?_, ?_, ?_, ?_, ?_, h.t3m, ?_⟩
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
    have key : ∀ c : Word, c.toNat ≤ 112 →
        t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) =
          s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) := by
      intro c hc; apply hm; intro r hrr
      have hf := hr r hrr
      have htn : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c).toNat = 0x2c00 + 128 * l + c.toNat := by
        simp only [ADDR_HT_PARAMS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [htn]; unfold StaticFree at hf; omega
    have key0 := key 0#64 (by decide)
    rw [BitVec.add_zero] at key0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hb
    exact ⟨key0.trans h1, (key _ (by decide)).trans h2, (key _ (by decide)).trans h3,
      (key _ (by decide)).trans h4, (key _ (by decide)).trans h5, (key _ (by decide)).trans h6,
      (key _ (by decide)).trans h7, (key _ (by decide)).trans h8, (key _ (by decide)).trans h9,
      (key _ (by decide)).trans h10, (key _ (by decide)).trans h11, (key _ (by decide)).trans h12,
      (key _ (by decide)).trans h13, (key _ (by decide)).trans h14, (key _ (by decide)).trans h15⟩
  · intro m hm7 rem hrem
    rw [← h.dp m hm7 rem hrem]
    congr 1
    apply getHalfword_of_getMem; apply hm; intro r hrr
    have hf := hr r hrr
    have hE : BGS_E = 16 := rfl
    have ha : (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)).toNat = 0x1400 + (64 * m + 2 * rem) := by
      simp only [ADDR_DP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [alignToDword_toNat, ha]; unfold StaticFree at hf; omega
  · exact h.t3.of_memEqOutside hm (fun r hrr => (hr r hrr).2.2.2.2.1)
  · intro leaf3 hlf3
    obtain ⟨hlw, hlt⟩ := h.l3mod leaf3 hlf3
    refine ⟨?_, hlt⟩
    rw [← hlw]; congr 1
    apply getWord32_of_getMem; apply hm; intro r hrr
    have hf := hr r hrr
    have ha : (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * (leaf3 / 2))).toNat = 0x50000 + 4 * (leaf3 / 2) := by
      simp only [ADDR_L3_AUTH1_MOD, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [alignToDword_toNat, ha]; unfold StaticFree at hf; omega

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
      (((Riscv.initialMachine.writeBytesAsWords WOTS_DP_BASE WotsDpData.data2889).writeBytesAsWords 0#64 (bytes sk)).writeBytesAsWords
        48#64 (bytes msg)).setReg .x2 WOTS_DP_BASE := by
  unfold initialState inputBuffers
  simp only [submission, bgs4Layout, LAYOUT_SK, LAYOUT_MSG, List.foldl_cons, List.foldl_nil, signImage_data,
    dataBase_sign]
  rfl

private theorem bytes_len {n : Nat} (v : Bytes n) : (bytes v).length = n := by simp [bytes]

/-- What `initialState` provides before `init_tables` / `bgs_build_dp` / `precompute_t3` run. -/
structure SignInit (sk : SecretKey) (msg : Message) (s : MachineState) : Prop where
  sp : s.getReg .x2 = WOTS_DP_BASE
  sel : SelTableAt s
  wdp : WotsDpTableAt s
  seed : SkSeedAt s (skSeedOf sk)
  prf : s.getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 ∧ s.getMem 8#64 = (skPrfOf sk).extractLsb' 64 64
  msg : MsgAt s msg
  zero : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x1D040 → s.getMem a = 0#64

private theorem toNat_add_small (b k : Nat) (hb : b + k < 2 ^ 64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 k).toNat = b + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem initialState_sign_props (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).pc = 0x1000#64 ∧
      SignInit sk msg (initialState submission .sign (sk, msg)) := by
  rw [initialState_sign_eq]
  have hsk_len := bytes_len sk
  have hmsg_len := bytes_len msg
  have hdata_len := WotsDpData.data2889_length
  set s1 := Riscv.initialMachine.writeBytesAsWords WOTS_DP_BASE WotsDpData.data2889
  set s2 := s1.writeBytesAsWords 0#64 (bytes sk)
  set s3 := s2.writeBytesAsWords 48#64 (bytes msg)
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
  refine ⟨?_, ⟨MachineState.getReg_setReg_eq (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change s3.pc = _
    rw [pc_writeBytesAsWords, pc_writeBytesAsWords, pc_writeBytesAsWords]; rfl
  · refine SelTableAt.setReg ?_ _ _
    refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by rw [hmsg_len]; decide)
    refine SelTableAt.writeBytesAsWords_below ?_ _ _ (by rw [hsk_len]; decide)
    exact SelTableAt.of_writeBytesAsWords_data2889 _
  · refine WotsDpTableAt.setReg ?_ _ _
    refine WotsDpTableAt.writeBytesAsWords_below ?_ _ _ (by rw [hmsg_len]; decide)
    refine WotsDpTableAt.writeBytesAsWords_below ?_ _ _ (by rw [hsk_len]; decide)
    exact WotsDpTableAt.of_writeBytesAsWords_data2889 _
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
    rw [getMem_writeBytesAsWords_ne _ WOTS_DP_BASE WotsDpData.data2889 a (by
      intro j hj heq; rw [hdata_len] at hj
      rw [heq, show WOTS_DP_BASE = BitVec.ofNat 64 0xfd04e0 from rfl, toNat_add_small 0xfd04e0 (8 * j) (by omega)] at ha2
      omega)]
    rfl

/-! ### 3. Entry prefix: `init_tables`, `bgs_build_dp`, `precompute_t3`, `PRF_msg`, first `sign_hmsg_setup` -/

shrincs_block sSymPrf := symRun {} (sb 3 21) 0x1000#64 30
shrincs_block sSymPost := symRun {} (sb 25 9) 0x1000#64 14

theorem sIndepPrf : allPcIndep (sb 3 21) = true := rfl
theorem sIndepPost : allPcIndep (sb 25 9) = true := rfl
theorem sPresPrf : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sSymPrf.res.st.regs = true := rfl
theorem sPresPost : regFilePreserved [.x6, .x8, .x9, .x19, .x21, .x28] sSymPost.res.st.regs = true := rfl
theorem sMemNilPost : sSymPost.res.st.mem = [] := rfl

theorem codeAt_c0 : CodeAt signImage 0x1000#64 (sb 0 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c1 : CodeAt signImage 0x1004#64 (sb 1 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c2 : CodeAt signImage 0x1008#64 (sb 2 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_prf : CodeAt signImage 0x100c#64 (sb 3 21) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_e24 : CodeAt signImage 0x1060#64 (sb 24 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_post : CodeAt signImage 0x1064#64 (sb 25 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem bv_ofNat_toNat_self (x : Word) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

theorem rAt_zero (r0 : RVal) : rAt r0 0 = r0 := by simp [rAt]

def START_STEPS : Nat := 1 + 241 + 1 + 15429 + 1 + PRECOMP_STEPS + 21 + 1 + 21
def START_CYCLES : Nat := 1 + 241 + 1 + 15429 + 1 + PRECOMP_CYCLES + 21 + ORACLE_QUERY_RISCV_CYCLES + 21

theorem start_spec (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk, msg))
      (do let t3 ← precomputeT3M (skSeedOf sk)
          let ans ← hQuery (wirePrfMsg (skPrfOf sk) msg)
          pure (t3, ans))
      START_STEPS
      (fun t res c =>
        t.pc = AutoLayout.SG_PC_sign_hmsg_loop ∧ SignStatic sk msg res.1 t ∧ MemoAt t MemoPR.empty ∧
        t.getMem 0x1D038#64 = 0#64 ∧ RRegs t (rAt (rOfAns res.2) 0) ∧ t.getReg .x19 = BitVec.ofNat 64 0 ∧ t.getReg .x18 = 0x1000#64 ∧
        t.getReg .x20 = BitVec.ofNat 64 M_FTS ∧ t.getReg .x21 = 0#64 ∧ HBufMsg t msg ∧
        c.steps ≤ START_STEPS ∧ c.cycles ≤ START_CYCLES) := by
  obtain ⟨hpc0, hinit⟩ := initialState_sign_props sk msg
  set s0 := initialState submission .sign (sk, msg)
  -- 1. `call init_tables` (`w[0]`)
  have hj0 : Steps signImage s0 1 1 ((s0.setReg .x1 0x1004#64).setPC AutoLayout.SG_PC_init_tables) :=
    Steps.of_jal_ra_code codeAt_c0 0 0x520000ef#32 _ rfl rfl _ _ rfl (by decide) s0 (by rw [hpc0]; rfl)
  set s1 := (s0.setReg .x1 0x1004#64).setPC AutoLayout.SG_PC_init_tables
  obtain ⟨s2, hst2, hpc2, hccap2, hht2, hregs2, hmem2⟩ := initTables_spec codeAt_initTables_sign s1 rfl
  have hpc2' : s2.pc = 0x1004#64 := by
    rw [hpc2]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 2. `call bgs_build_dp` (`w[1]`)
  have hj1 : Steps signImage s2 1 1 ((s2.setReg .x1 0x1008#64).setPC AutoLayout.SG_PC_bgs_build_dp) :=
    Steps.of_jal_ra_code codeAt_c1 0 0x0e1000ef#32 _ rfl rfl _ _ rfl (by decide) s2 (by rw [hpc2']; rfl)
  set s3 := (s2.setReg .x1 0x1008#64).setPC AutoLayout.SG_PC_bgs_build_dp
  have hccap3 : CCapTableAt s3 := by
    intro j hj; rw [← hccap2 j hj]; simp only [s3]; unfold MachineState.getByte
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨k4, c4, s4, hk4, hc4, hst4, hpc4, hdp4, hregs4, hmem4⟩ :=
    bgsBuildDp_spec codeAt_bgsBuildDp_sign s3 rfl hccap3
  have hpc4' : s4.pc = 0x1008#64 := by
    rw [hpc4]; simp only [s3, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- memory from `s0` to `s4`: only `[0x1320, 0x1328)`, `[0x1400, 0x1600)`, `[0x2c00, 0x2e00)` change
  have hm04 : MemEqOutside [(0x1320, 0x1328), (0x1400, 0x1600), (0x2c00, 0x2e00)] s0 s4 := by
    intro a ha
    rw [hmem4 a (fun r hr => by simp [bgsBuildDpMem] at hr; subst hr; exact ha _ (by simp))]
    simp only [s3, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hmem2 a (fun r hr => by
      simp [initTablesMem] at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp))]
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hccap4 : CCapTableAt s4 := by
    intro j hj; rw [← hccap3 j hj]; apply getByte_of_getMem
    apply hmem4; intro r hr; simp [bgsBuildDpMem] at hr; subst hr
    have : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
      simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [alignToDword_toNat, this]; omega
  have hht4 : HtParamsTableAt s4 := by
    have hht3 : HtParamsTableAt s3 := by
      intro l hl; have := hht2 l hl; simp only at this ⊢
      simp only [s3, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact this
    intro l hl
    have hb := hht3 l hl
    simp only at hb ⊢
    have key : ∀ c : Word, c.toNat ≤ 112 →
        s4.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) =
          s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) := by
      intro c hc; apply hmem4; intro r hr; simp [bgsBuildDpMem] at hr; subst hr
      have htn : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c).toNat = 0x2c00 + 128 * l + c.toNat := by
        simp only [ADDR_HT_PARAMS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [htn]; omega
    have key0 := key 0#64 (by decide)
    rw [BitVec.add_zero] at key0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hb
    exact ⟨key0.trans h1, (key _ (by decide)).trans h2, (key _ (by decide)).trans h3,
      (key _ (by decide)).trans h4, (key _ (by decide)).trans h5, (key _ (by decide)).trans h6,
      (key _ (by decide)).trans h7, (key _ (by decide)).trans h8, (key _ (by decide)).trans h9,
      (key _ (by decide)).trans h10, (key _ (by decide)).trans h11, (key _ (by decide)).trans h12,
      (key _ (by decide)).trans h13, (key _ (by decide)).trans h14, (key _ (by decide)).trans h15⟩
  have hlow4 : ∀ a : Word, a.toNat < 0x1320 → s4.getMem a = s0.getMem a := fun a ha =>
    hm04 a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> (left; simp; omega))
  have hsp4 : s4.getReg .x2 = WOTS_DP_BASE := by
    rw [hregs4 .x2 (by decide)]; simp only [s3, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide), hregs2 .x2 (by decide)]
    simp only [s1, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)]; exact hinit.sp
  -- 3. `call precompute_t3` (`w[2]`)
  have hj2 : Steps signImage s4 1 1 ((s4.setReg .x1 0x100c#64).setPC AutoLayout.SG_PC_precompute_t3) :=
    Steps.of_jal_ra_code codeAt_c2 0 0x75d010ef#32 _ rfl rfl _ _ rfl (by decide) s4 (by rw [hpc4']; rfl)
  set s4p := (s4.setReg .x1 0x100c#64).setPC AutoLayout.SG_PC_precompute_t3
  have hsp4p : s4p.getReg .x2 = WOTS_DP_BASE := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hsp4
  have hpt3 := precomputeT3_spec (skSeedOf sk) s4p rfl
    (by rw [hsp4p]; decide) (by rw [hsp4p]; decide) (by rw [hsp4p]; decide)
    (by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact (hlow4 _ (by decide)).trans hinit.seed.1)
    (by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact (hlow4 _ (by decide)).trans hinit.seed.2)
  have hPre0 : Steps signImage s0 (1 + 241 + 1 + k4 + 1) (1 + 241 + 1 + c4 + 1) s4p :=
    Steps.of_eq (hj0.trans (hst2.trans (hj1.trans (hst4.trans hj2)))) (by omega) (by omega)
  refine (SimRun.steps_then hPre0
    (SimRun.bind (m₂ := 21 + 1 + 21)
      (P₂ := fun _ _ _ t res c =>
        t.pc = AutoLayout.SG_PC_sign_hmsg_loop ∧ SignStatic sk msg res.1 t ∧ MemoAt t MemoPR.empty ∧
        t.getMem 0x1D038#64 = 0#64 ∧ RRegs t (rAt (rOfAns res.2) 0) ∧ t.getReg .x19 = BitVec.ofNat 64 0 ∧ t.getReg .x18 = 0x1000#64 ∧
        t.getReg .x20 = BitVec.ofNat 64 M_FTS ∧ t.getReg .x21 = 0#64 ∧ HBufMsg t msg ∧
        c.steps ≤ 21 + 1 + 21 ∧ c.cycles ≤ 21 + ORACLE_QUERY_RISCV_CYCLES + 21)
      hpt3 (fun s4t t3 _ ⟨hs4t_pc_raw, ht3_t, ht3m, hl3m_t, hregPt, hmemPt, _, _⟩ _ => by
      have hs4t_pc : s4t.pc = 0x100c#64 := by
        rw [hs4t_pc_raw]; simp only [s4p, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
      have hsp4t : s4t.getReg .x2 = WOTS_DP_BASE := (hregPt .x2 (by decide)).trans hsp4p
      have hmem4_4t : MemEqOutside (pt3Mem WOTS_DP_BASE) s4 s4t := fun a ha => by
        rw [hmemPt a (by rw [hsp4p]; exact ha)]; simp only [s4p, MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hlow4t : ∀ a : Word, a.toNat < 0x1000 → s4t.getMem a = s0.getMem a := fun a ha => by
        rw [hmem4_4t a (fun r hr => by simp [pt3Mem, WOTS_DP_BASE] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (left; simp; omega))]
        exact hlow4 a (by omega)
      have hstat4t : SignStatic sk msg t3 s4t := by
        have hm0_4t_sel : ∀ r ∈ pt3Mem WOTS_DP_BASE, r.2 ≤ DATA_LO := by
          intro r hr; simp [pt3Mem, WOTS_DP_BASE, DATA_LO] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hm0_4_sel : ∀ r ∈ [(0x1320, 0x1328), (0x1400, 0x1600), (0x2c00, 0x2e00)], r.2 ≤ DATA_LO := by
          intro r hr; simp [DATA_LO] at hr; rcases hr with rfl|rfl|rfl <;> decide
        refine ⟨hsp4t,
          (hinit.sel.of_memEqOutside hm04 (fun r hr => le_trans (hm0_4_sel r hr) (by unfold DATA_LO SEL_LO; decide))).of_memEqOutside
            hmem4_4t (fun r hr => le_trans (hm0_4t_sel r hr) (by unfold DATA_LO SEL_LO; decide)),
          (hinit.wdp.of_memEqOutside hm04 hm0_4_sel).of_memEqOutside hmem4_4t hm0_4t_sel,
          ⟨(hlow4t 16#64 (by decide)).trans hinit.seed.1, (hlow4t 24#64 (by decide)).trans hinit.seed.2⟩,
          ⟨(hlow4t 48#64 (by decide)).trans hinit.msg.1, (hlow4t 56#64 (by decide)).trans hinit.msg.2.1,
           (hlow4t 64#64 (by decide)).trans hinit.msg.2.2.1, (hlow4t 72#64 (by decide)).trans hinit.msg.2.2.2⟩,
          ?_, ?_, ?_, ht3_t, ht3m, hl3m_t⟩
        · intro j hj; rw [← hccap4 j hj]; apply getByte_of_getMem; apply hmem4_4t; intro r hr
          have ha : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat = 0x1320 := by
            rw [alignToDword_toNat]; simp only [ADDR_CCAP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          simp [pt3Mem, WOTS_DP_BASE] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [ha]; omega)
        · intro l hl; have hb := hht4 l hl; simp only at hb ⊢
          have key : ∀ c : Word, c.toNat ≤ 112 → s4t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) =
              s4.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) := fun c hc => by
            apply hmem4_4t; intro r hr
            have htn : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c).toNat = 0x2c00 + 128 * l + c.toNat := by
              simp only [ADDR_HT_PARAMS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            simp [pt3Mem, WOTS_DP_BASE] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [htn]; omega)
          have key0 := key 0#64 (by decide); rw [BitVec.add_zero] at key0
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hb
          exact ⟨key0.trans h1, (key _ (by decide)).trans h2, (key _ (by decide)).trans h3,
            (key _ (by decide)).trans h4, (key _ (by decide)).trans h5, (key _ (by decide)).trans h6,
            (key _ (by decide)).trans h7, (key _ (by decide)).trans h8, (key _ (by decide)).trans h9,
            (key _ (by decide)).trans h10, (key _ (by decide)).trans h11, (key _ (by decide)).trans h12,
            (key _ (by decide)).trans h13, (key _ (by decide)).trans h14, (key _ (by decide)).trans h15⟩
        · intro m hm7 rem hrem; rw [← hdp4 m hm7 rem hrem]; congr 1; apply getHalfword_of_getMem
          apply hmem4_4t; intro r hr
          have hE : BGS_E = 16 := rfl
          have ha : (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)).toNat = 0x1400 + (64 * m + 2 * rem) := by
            simp only [ADDR_DP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [alignToDword_toNat, ha]
          simp [pt3Mem, WOTS_DP_BASE] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      -- 4. `PRF_msg` block (`w[3..24)`) + `ecall` (`w[24]`)
      have hst5 := symRun_reloc sSymPrf sIndepPrf codeAt_prf s4t hs4t_pc trivial
      set s5 := sSymPrf.res.st.toState s4t (sSymPrf.res.pc.eval s4t + (0x100c#64 - 0x1000#64))
      have hpc5 : s5.pc = 0x1060#64 := by simp only [s5, SymState.toState_pc, sSymPrf.res, E.eval]; decide
      have hregs5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s4t s5 := SymState.regsPreserved sPresPrf s4t _
      have hmem5 : MemEqOutside [(0x1000, 0x1040)] s4t s5 := by
        apply SymState.memEqOutside s4t _
        intro kv hkv a ha; have h0 := ha (0x1000, 0x1040) (by simp)
        simp only [sSymPrf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
      have hs5_x5 : s5.getReg .x5 = 0#64 := by simp [s5, sSymPrf.res, RegFile.get, E.eval]
      have hs5_x10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, sSymPrf.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs5_x11 : s5.getReg .x11 = 64#64 := by simp [s5, sSymPrf.res, RegFile.get, E.eval]
      have hs5_x12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, sSymPrf.res, RegFile.get, E.eval, ADDR_HOUT]
      have hfE : fetch signImage s5 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_e24 0 _ rfl s5 (by rw [hpc5]; decide), decode_ecall]
      have hvalid : hashArgumentsValid s5 = true :=
        hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT 1 hs5_x10 hs5_x11 hs5_x12 le_rfl
          (by decide) (by decide) (by decide) (by decide)
      have hp0 : s4t.getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 := (hlow4t _ (by decide)).trans hinit.prf.1
      have hp8 : s4t.getMem 8#64 = (skPrfOf sk).extractLsb' 64 64 := (hlow4t _ (by decide)).trans hinit.prf.2
      have hg0 : s4t.getMem 48#64 = msg.extractLsb' 0 64 := (hlow4t _ (by decide)).trans hinit.msg.1
      have hg1 : s4t.getMem 56#64 = msg.extractLsb' 64 64 := (hlow4t _ (by decide)).trans hinit.msg.2.1
      have hg2 : s4t.getMem 64#64 = msg.extractLsb' 128 64 := (hlow4t _ (by decide)).trans hinit.msg.2.2.1
      have hg3 : s4t.getMem 72#64 = msg.extractLsb' 192 64 := (hlow4t _ (by decide)).trans hinit.msg.2.2.2
      have hquery : hashInput s5 = wirePrfMsg (skPrfOf sk) msg := by
        rw [hashInput_eq_mkQuery s5 ADDR_HBUF 1 le_rfl hs5_x10 hs5_x11 (by decide) (by decide)]
        unfold wirePrfMsg; apply mkQuery_congr; intro j hj
        have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [s5, sSymPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, TAG_PRF_MSG, hp0, hp8, hg0, hg1, hg2, hg3]
      have hPrfHash := SimRun.steps_then (Steps.of_eq hst5 rfl rfl : Steps signImage s4t 21 21 s5)
        ((SimRun.of_hash hfE hs5_x5 hvalid hquery).map (fun ans => (t3, ans)))
      refine (SimRun.then_steps_var (M := 21) hPrfHash ?_).conseq (by omega) (fun _ _ _ h _ => h)
      rintro u res c ⟨c', ⟨ans, ⟨rfl, rfl⟩, rfl⟩, _, rfl⟩ _
      -- 5. post block (`w[25..34)`) + `sign_hmsg_setup` (`w[34..46)`)
      set s6 := writeHash s5 ans
      have hpc6 : s6.pc = 0x1064#64 := by rw [writeHash_pc, hpc5]; decide
      have hw := writeHash_getMem_words s5 ans; rw [hs5_x12] at hw; simp only [ADDR_HOUT] at hw
      have hst7 := symRun_reloc sSymPost sIndepPost codeAt_post s6 hpc6 trivial
      set s7 := sSymPost.res.st.toState s6 (sSymPost.res.pc.eval s6 + (0x1064#64 - 0x1000#64))
      have hpc7 : s7.pc = 0x1088#64 := by simp only [s7, SymState.toState_pc, sSymPost.res, E.eval]; decide
      have hregs7 : RegsPreserved [.x6, .x8, .x9, .x19, .x21, .x28] s6 s7 := SymState.regsPreserved sPresPost s6 _
      have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil sMemNilPost s6 _
      have hs7_x8 : s7.getReg .x8 = ans.extractLsb' 0 64 := by
        have h0 : s6.getMem 4608#64 = ans.extractLsb' 0 64 := hw.1
        simp [s7, sSymPost.res, RegFile.get, E.eval, h0]
      have hs7_x9 : s7.getReg .x9 = (ans.extractLsb' 64 64 <<< 31) >>> 31 := by
        have h8 : s6.getMem 4616#64 = ans.extractLsb' 64 64 := hw.2.1
        simp [s7, sSymPost.res, RegFile.get, E.eval, BinOp.eval, h8]
      have hs7_x19 : s7.getReg .x19 = 0#64 := by simp [s7, sSymPost.res, RegFile.get, E.eval]
      have hs7_x28 : s7.getReg .x28 = 0#64 := by simp [s7, sSymPost.res, RegFile.get, E.eval]
      have hst8 := symRun_reloc hSymSetup hIndepSetup codeAt_setup s7 hpc7 trivial
      set s8 := hSymSetup.res.st.toState s7 (hSymSetup.res.pc.eval s7 + (0x1088#64 - 0x1000#64))
      have hregs8 : RegsPreserved [.x7, .x18, .x20] s7 s8 := SymState.regsPreserved hPresSetup s7 _
      have hmem8 : MemEqOutside [(0x1018, 0x1040)] s7 s8 := by
        apply SymState.memEqOutside s7 _
        intro kv hkv a ha; have h0 := ha (0x1018, 0x1040) (by simp)
        simp only [hSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
      have hm48 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s4t s8 := by
        intro a ha
        have h1 := ha (0x1000, 0x1040) (by simp)
        have h2 := ha (0x1200, 0x1220) (by simp)
        rw [hmem8 a (fun r hr => by simp at hr; subst hr; simp at h1 ⊢; omega), hmem7,
          writeHash_getMem_ne s5 ans a, hmem5 a (fun r hr => by simp at hr; subst hr; exact h1)]
        all_goals (rw [hs5_x12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2)
      have hsp8 : s8.getReg .x2 = s4t.getReg .x2 := by
        rw [hregs8 .x2 (by decide), hregs7 .x2 (by decide), writeHash_getReg, hregs5 .x2 (by decide)]
      obtain ⟨hrp, hhi⟩ := rPair_split ans
      refine ⟨21, 21, s8, le_rfl, Steps.of_eq (hst7.trans hst8) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s8, SymState.toState_pc, hSymSetup.res, E.eval, CmpOp.eval, hs7_x28]; decide
      · exact hstat4t.of_memEqOutside hsp8 hm48 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [StaticFree, DATA_LO])
      · refine MemoAt.empty fun a h1 h2 => ?_
        rw [hm48 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; simp; omega)),
          hmem4_4t a (fun r hr => by simp [pt3Mem, WOTS_DP_BASE] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega),
          hm04 a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> (right; simp; omega))]
        exact hinit.zero a h1 (by omega)
      · rw [hm48 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; decide)),
          hmem4_4t _ (fun r hr => by simp [pt3Mem, WOTS_DP_BASE] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
          hm04 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> (right; decide))]
        exact hinit.zero _ (by decide) (by decide)
      · rw [rAt_zero]
        refine ⟨(ans.extractLsb' 0 64).toNat, ((ans.extractLsb' 64 64 <<< 31) >>> 31).toNat,
          (ans.extractLsb' 0 64).isLt, hhi, hrp.symm, ?_, ?_⟩
        · rw [hregs8 .x8 (by decide), hs7_x8, bv_ofNat_toNat_self]
        · rw [hregs8 .x9 (by decide), hs7_x9, bv_ofNat_toNat_self]
      · rw [hregs8 .x19 (by decide), hs7_x19]
      · simp [s8, hSymSetup.res, RegFile.get, E.eval]
      · (simp [s8, hSymSetup.res, RegFile.get, E.eval]) <;> rfl
      · rw [hregs8 .x21 (by decide)]; simp [s7, sSymPost.res, RegFile.get, E.eval]
      · have hm7 : ∀ a : Word, a.toNat < 0x1000 → s7.getMem a = s4t.getMem a := fun a ha => by
          rw [hmem7, writeHash_getMem_ne s5 ans a, hmem5 a (fun r hr => by simp at hr; subst hr; left; simp; omega)]
          all_goals (rw [hs5_x12]; intro heq; rw [heq] at ha; simp [ADDR_HOUT] at ha)
        have e0 := (hm7 48#64 (by decide)).trans hg0
        have e1 := (hm7 56#64 (by decide)).trans hg1
        have e2 := (hm7 64#64 (by decide)).trans hg2
        have e3 := (hm7 72#64 (by decide)).trans hg3
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s8, hSymSetup.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3]
      · have hqb : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := rfl
        simp only [ExecCost.add, hqb]
        exact ⟨by omega, by omega⟩))).conseq (m₂ := START_STEPS) (by unfold START_STEPS; omega) ?_
  rintro t res c ⟨c0, ⟨s4t, t3, c1, c2, ⟨_, _, _, _, _, _, hst1, hcy1⟩, _,
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hst2, hcy2⟩, _, rfl⟩, _, rfl⟩ _
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    by unfold START_STEPS; simp only [ExecCost.add]; omega,
    by unfold START_CYCLES; simp only [ExecCost.add]; omega⟩

/-! ### 4. Accept path: `sign_hmsg_ok` → `sign_bgs_layer` (words `76..97`) -/

shrincs_block oSymSave := symRun {} (sb 77 10) 0x1000#64 14
shrincs_block oSymPre := symRun {} (sb 88 9) 0x1000#64 14

theorem oIndepSave : allPcIndep (sb 77 10) = true := rfl
theorem oIndepPre : allPcIndep (sb 88 9) = true := rfl
theorem oPresSave : regFilePreserved [.x6, .x10, .x14, .x15, .x16] oSymSave.res.st.regs = true := rfl
theorem oPresPre : regFilePreserved [.x4, .x5, .x6, .x8, .x18, .x20, .x21, .x27] oSymPre.res.st.regs = true := rfl
theorem oMemNilPre : oSymPre.res.st.mem = [] := rfl

theorem codeAt_c76 : CodeAt signImage 0x1130#64 (sb 76 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_save : CodeAt signImage 0x1134#64 (sb 77 10) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_c87 : CodeAt signImage 0x115c#64 (sb 87 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_opre : CodeAt signImage 0x1160#64 (sb 88 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem w0_shr27 (ans : BitVec 256) : hMsgW0 ans >>> (27 : Nat) = BitVec.ofNat 64 (extractPos ans).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  unfold hMsgW0 extractPos
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  omega

/-- The 8 unranked rank indices of `ans` in `RANKS` (as `d180Sel` codebook indices). -/
def RanksAt (s : MachineState) (ans : BitVec 256) : Prop :=
  ∀ idx : Fin BGS_R,
    (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val

theorem hmsgOk_spec (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) (r : RVal) (i : Nat)
    (ans : BitVec 256) (m : MemoPR) (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_sign_hmsg_ok)
    (hstat : SignStatic sk msg t3 s) (hmemo : MemoAt s m) (hdig : DigAt s ans) (hr : RRegs s r)
    (hx21 : s.getReg .x21 = 0#64) (hx19 : s.getReg .x19 = BitVec.ofNat 64 i) :
    ∃ t, Steps signImage s 188 242 t ∧ t.pc = AutoLayout.SG_PC_sign_bgs_layer ∧
      SignStatic sk msg t3 t ∧ MemoAt t m ∧ DigAt t ans ∧ RanksAt t ans ∧
      RStateAt t r i ∧ t.getMem 0x2b10#64 = 0#64 ∧ NarrAt t 12 (r.setWidth 129) ∧
      t.getReg .x4 = BitVec.ofNat 64 (extractPos ans).toNat ∧ t.getReg .x27 = hMsgW1 ans ∧
      t.getReg .x8 = 7#64 ∧ t.getReg .x18 = 0#64 ∧ t.getReg .x21 = 0x2000#64 ∧ t.getReg .x20 = 55#64 ∧
      MemEqOutside [(0x1330, 0x1340), (0x2b00, 0x2b20), (0x3180, 0x3198)] s t := by
  obtain ⟨lo, hi, hlo, hhi, hrp, hx8, hx9⟩ := hr
  obtain ⟨hn0, hn1, hn2⟩ := rPair_regs r lo hi hrp.symm hlo hhi
  -- 1. `call bgs_extract_ranks` (`w[76]`)
  have hj0 : Steps signImage s 1 1 ((s.setReg .x1 0x1134#64).setPC AutoLayout.SG_PC_bgs_extract_ranks) :=
    Steps.of_jal_ra_code codeAt_c76 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x1134#64).setPC AutoLayout.SG_PC_bgs_extract_ranks
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, hst2, hpc2, hranks2, hregs2, hmem2⟩ :=
    bgsExtractRanks_spec codeAt_bgsExtractRanks_sign ans s1 rfl ((hs1m _).trans hdig.2.2.1)
      ((hs1m _).trans hdig.2.2.2) (hstat.sel.of_getMem_eq fun a _ => hs1m a)
  have hpc2' : s2.pc = 0x1134#64 := by
    rw [hpc2]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hrg12 : ∀ rg, rg ≠ .x1 → rg ∉ bgsExtractRanksClob → s2.getReg rg = s.getReg rg := fun rg h1 h2 => by
    rw [hregs2 rg h2]; simp only [s1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h1)
  -- 2. save `RSTATE`, `a4..a6 = R`, `a0 = 12` (`w[77..87)`)
  have hs2_x8 := hrg12 .x8 (by decide) (by decide)
  have hs2_x9 := hrg12 .x9 (by decide) (by decide)
  have hs2_x19 := hrg12 .x19 (by decide) (by decide)
  have hs2_x21 := hrg12 .x21 (by decide) (by decide)
  have hst3 := symRun_reloc oSymSave oIndepSave codeAt_save s2 hpc2' trivial
  set s3 := oSymSave.res.st.toState s2 (oSymSave.res.pc.eval s2 + (0x1134#64 - 0x1000#64))
  have hpc3 : s3.pc = 0x115c#64 := by simp only [s3, SymState.toState_pc, oSymSave.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x6, .x10, .x14, .x15, .x16] s2 s3 := SymState.regsPreserved oPresSave s2 _
  have hmem3 : MemEqOutside [(0x2b00, 0x2b20)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha; have h0 := ha (0x2b00, 0x2b20) (by simp)
    simp only [oSymSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h0; simp at h0)
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 12 := by simp [s3, oSymSave.res, RegFile.get, E.eval]
  have hs3_x14 : s3.getReg .x14 = nodeLo0 (r.setWidth 129) := by
    rw [hn0]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x8, hx8]
  have hs3_x15 : s3.getReg .x15 = nodeLo1 (r.setWidth 129) := by
    rw [hn1]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x9, hx9]
  have hs3_x16 : s3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (r.setWidth 129)) := by
    rw [hn2]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x21, hx21]
  -- 3. `call write_sig_node` (`w[87]`)
  have hj4 : Steps signImage s3 1 1 ((s3.setReg .x1 0x1160#64).setPC AutoLayout.SG_PC_write_sig_node) :=
    Steps.of_jal_ra_code codeAt_c87 0 _ _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3]; rfl)
  set s4 := (s3.setReg .x1 0x1160#64).setPC AutoLayout.SG_PC_write_sig_node
  have hs4r : ∀ rg, rg ≠ .x1 → s4.getReg rg = s3.getReg rg := fun rg h => by
    simp only [s4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  obtain ⟨s5, hst5, hpc5, hnarr5, _, hfar5, hregs5⟩ :=
    writeSigNode_narr codeAt_writeSigNode_sign s4 rfl 12 (by decide)
      ((hs4r .x10 (by decide)).trans hs3_x10) (r.setWidth 129)
      ((hs4r .x14 (by decide)).trans hs3_x14) ((hs4r .x15 (by decide)).trans hs3_x15)
      ((hs4r .x16 (by decide)).trans hs3_x16)
  have hpc5' : s5.pc = 0x1160#64 := by
    rw [hpc5]; simp only [s4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 4. `tp = pos`, `s11 = w1`, `s0 = 7`, `s2 = 0`, `s5 = RCUR`, `s4 = 55` (`w[88..97)`)
  have hst6 := symRun_reloc oSymPre oIndepPre codeAt_opre s5 hpc5' trivial
  set s6 := oSymPre.res.st.toState s5 (oSymPre.res.pc.eval s5 + (0x1160#64 - 0x1000#64))
  have hregs6 : RegsPreserved [.x4, .x5, .x6, .x8, .x18, .x20, .x21, .x27] s5 s6 :=
    SymState.regsPreserved oPresPre s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil oMemNilPre s5 _
  have hm05 : MemEqOutside [(0x1330, 0x1340), (0x2b00, 0x2b20), (0x3180, 0x3198)] s s5 := by
    intro a ha
    have h1 := ha (0x1330, 0x1340) (by simp)
    have h2 := ha (0x2b00, 0x2b20) (by simp)
    have h3 := ha (0x3180, 0x3198) (by simp)
    rw [hfar5 a (by simp at h3 ⊢; omega)]
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hmem3 a (fun r hr => by simp at hr; subst hr; exact h2),
      hmem2 a (fun r hr => by simp [bgsExtractRanksMem] at hr; subst hr; exact h1), hs1m]
  have hm06 : MemEqOutside [(0x1330, 0x1340), (0x2b00, 0x2b20), (0x3180, 0x3198)] s s6 :=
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
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [StaticFree, DATA_LO])
  · exact hmemo.of_memEqOutside hm06 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans hdig.1
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans hdig.2.1
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans hdig.2.2.1
    · exact (hm06 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [ADDR_DIG])).trans hdig.2.2.2
  · intro idx
    have hidx := idx.isLt; unfold BGS_R at hidx
    rw [← hranks2 idx]; congr 1; apply getHalfword_of_getMem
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
