import ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
import ShrincsGolfCandidate.Bgs4.CarryMachine.SignHMsg
import ShrincsGolfCandidate.Bgs4.CarryMachine.BgsOwnerBase

/-!
# `S = 2,899 B` signer: entry prefix and accept path of `_start` (`SignStart.lean`)

- `SignStatic`: what every phase of the signer keeps intact (`sp = SEL_BASE`, the D180 select table, the
  secret seed and message inputs, the `CCAP` / `HT_PARAMS` / BGS-DP tables), with a frame lemma.
- `initialState` facts for the `sign` image (which carries the 1,744 B select table as data).
- `start_spec`: `_start` words `0..45` (`init_tables`, `bgs_build_dp`, `PRF_msg`, first `sign_hmsg_setup`) against
  `hQuery (wirePrfMsg skPrf msg)`, ending at `sign_hmsg_loop` with trial `0`, `R_0 = rOfAns ans`, an empty memo.
-/

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.CarryMachine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.CarryMachine.SignMemo
open ShrincsGolfCandidate.Bgs4.CarryMachine.SignHMsg
open ShrincsGolfCandidate.Bgs4.CarryMachine.BgsOwnerBase (SkSeedAt)
open ShrincsGolfCandidate.Bgs4.CarryMachine.BgsTree (Steps.of_jal_ra_code)

variable {cache : TopCache.Table}

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. The static invariant -/

/-- What every phase of the signer keeps intact. -/
structure SignStatic (cache : TopCache.Table) (sk : SecretKey) (msg : Message) (s : MachineState) : Prop where
  sp : s.getReg .x2 = SEL_BASE
  sel : SelTableAt s
  seed : SkSeedAt s (skSeedOf sk)
  msg : MsgAt s msg
  ccap : CCapTableAt s
  ht : HtParamsTableAt s
  dp : BgsDpTableAt s
  cached : Machine.CarryCache.CacheAt s cache

/-- A written range that avoids the inputs `[0, 80)`, the tables and the select table. -/
def StaticFree (r : Nat × Nat) : Prop :=
  80 ≤ r.1 ∧ (r.2 ≤ 0x1320 ∨ 0x1328 ≤ r.1) ∧ (r.2 ≤ 0x1400 ∨ 0x1600 ≤ r.1) ∧
    (r.2 ≤ 0x2c00 ∨ 0x2e00 ≤ r.1) ∧ r.2 ≤ SEL_LO ∧
    (r.2 ≤ 0x200000 ∨ 0x204000 ≤ r.1)

theorem getByte_of_getMem {s t : MachineState} {a : Word}
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem getHalfword_of_getMem {s t : MachineState} {a : Word}
    (h : t.getMem (alignToDword a) = s.getMem (alignToDword a)) : t.getHalfword a = s.getHalfword a := by
  unfold MachineState.getHalfword; rw [h]

theorem SignStatic.of_memEqOutside {sk : SecretKey} {msg : Message} {s t : MachineState}
    {ranges : List (Nat × Nat)} (h : SignStatic cache sk msg s) (hsp : t.getReg .x2 = s.getReg .x2)
    (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, StaticFree r) :
    SignStatic cache sk msg t := by
  have low : ∀ a : Word, a.toNat < 80 → t.getMem a = s.getMem a := fun a ha =>
    hm a fun r hrr => Or.inl (by have := (hr r hrr).1; omega)
  refine ⟨hsp.trans h.sp, h.sel.of_memEqOutside hm (fun r hrr => (hr r hrr).2.2.2.2.1), ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have key : ∀ c : Word, c.toNat ≤ 120 →
        t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) =
          s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) := by
      intro c hc; apply hm; intro r hrr
      have hf := hr r hrr
      have htn : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c).toNat = 0x2c00 + 128 * l + c.toNat := by
        simp only [ADDR_HT_PARAMS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [htn]; unfold StaticFree at hf; omega
    have key0 := key 0#64 (by decide)
    rw [BitVec.add_zero] at key0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hb
    exact ⟨key0.trans h1, (key _ (by decide)).trans h2, (key _ (by decide)).trans h3,
      (key _ (by decide)).trans h4, (key _ (by decide)).trans h5, (key _ (by decide)).trans h6,
      (key _ (by decide)).trans h7, (key _ (by decide)).trans h8, (key _ (by decide)).trans h9,
      (key _ (by decide)).trans h10, (key _ (by decide)).trans h11, (key _ (by decide)).trans h12,
      (key _ (by decide)).trans h13, (key _ (by decide)).trans h14, (key _ (by decide)).trans h15,
      (key _ (by decide)).trans h16⟩
  · intro m hm7 rem hrem
    rw [← h.dp m hm7 rem hrem]
    congr 1
    apply getHalfword_of_getMem; apply hm; intro r hrr
    have hf := hr r hrr
    have hE : BGS_E = 16 := rfl
    have ha : (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)).toNat = 0x1400 + (64 * m + 2 * rem) := by
      simp only [ADDR_DP, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [alignToDword_toNat, ha]; unfold StaticFree at hf; omega

  · apply h.cached.of_mem
    intro i off hlo hi ho
    apply hm
    intro r hrr
    have hf := (hr r hrr).2.2.2.2.2
    have ha := Machine.CarryCache.addr_nat hi (show off < 16 by rcases ho with rfl | rfl <;> decide)
    rw [ha]
    rcases hf with hf | hf
    · right; omega
    · left; rcases ho with rfl | rfl <;> omega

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
      (((Riscv.initialMachine.writeBytesAsWords SEL_BASE d180GammaData).writeBytesAsWords 0#64 (bytes sk)).writeBytesAsWords
        48#64 (bytes msg)).setReg .x2 SEL_BASE := by
  unfold initialState inputBuffers
  simp only [submission, bgs4Layout, LAYOUT_SK, LAYOUT_MSG, List.foldl_cons, List.foldl_nil, signImage_data,
    dataBase_sign]
  rfl

/-- The three input-loading writes, before `x2` is set. -/
private abbrev sLoad (sk : SecretKey) (msg : Message) : MachineState :=
  ((Riscv.initialMachine.writeBytesAsWords SEL_BASE d180GammaData).writeBytesAsWords 0#64 (bytes sk)).writeBytesAsWords
    48#64 (bytes msg)

private theorem bytes_len {n : Nat} (v : Bytes n) : (bytes v).length = n := by simp [bytes]

/-- What `initialState` provides before `init_tables` / `bgs_build_dp` run. -/
structure SignInit (sk : SecretKey) (msg : Message) (s : MachineState) : Prop where
  sp : s.getReg .x2 = SEL_BASE
  sel : SelTableAt s
  seed : SkSeedAt s (skSeedOf sk)
  prf : s.getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 ∧ s.getMem 8#64 = (skPrfOf sk).extractLsb' 64 64
  msg : MsgAt s msg
  zero : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x204000 → s.getMem a = 0#64

private theorem toNat_add_small (b k : Nat) (hb : b + k < 2 ^ 64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 k).toNat = b + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem initialState_sign_props (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).pc = 0x1000#64 ∧
      SignInit sk msg (initialState submission .sign (sk, msg)) := by
  rw [initialState_sign_eq]
  have hsk_len := bytes_len sk
  have hmsg_len := bytes_len msg
  have hsel_len := d180GammaData_length
  set s1 := Riscv.initialMachine.writeBytesAsWords SEL_BASE d180GammaData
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
    rw [getMem_writeBytesAsWords_ne _ SEL_BASE d180GammaData a (by
      intro j hj heq; rw [hsel_len] at hj
      rw [heq, show SEL_BASE = BitVec.ofNat 64 0xfff930 from rfl, toNat_add_small 0xfff930 (8 * j) (by omega)] at ha2
      omega)]
    rfl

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

/-- The 8 unranked rank indices of `ans` in `RANKS` (as `d180Sel` codebook indices). -/
def RanksAt (s : MachineState) (ans : BitVec 256) : Prop :=
  ∀ idx : Fin BGS_R,
    (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val

def HMSG_OK_STEPS : Nat := 28 + EXTRACT_STEPS
def HMSG_OK_CYCLES : Nat := 28 + EXTRACT_CYCLES

theorem hmsgOk_spec (sk : SecretKey) (msg : Message) (r : RVal) (i : Nat) (ans : BitVec 256) (m : MemoPR)
    (s : MachineState) (hpc : s.pc = Machine.AutoLayout.SG_PC_sign_hmsg_ok) (hstat : SignStatic cache sk msg s)
    (hmemo : MemoAt s m) (hdig : DigAt s ans) (hr : RRegs s r) (hx21 : s.getReg .x21 = 0#64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 i) :
    ∃ t steps cycles, Steps signImage s steps cycles t ∧
      steps ≤ HMSG_OK_STEPS ∧ cycles ≤ HMSG_OK_CYCLES ∧ t.pc = Machine.AutoLayout.SG_PC_sign_bgs_layer ∧
      SignStatic cache sk msg t ∧ MemoAt t m ∧ DigAt t ans ∧ RanksAt t ans ∧
      RStateAt t r i ∧ t.getMem 0x2b10#64 = 0#64 ∧ NarrAt t 12 (r.setWidth 129) ∧
      t.getReg .x4 = BitVec.ofNat 64 (extractPos ans).toNat ∧ t.getReg .x27 = hMsgW1 ans ∧
      t.getReg .x8 = 7#64 ∧ t.getReg .x18 = 0#64 ∧ t.getReg .x21 = 0x2000#64 ∧ t.getReg .x20 = 55#64 ∧
      MemEqOutside [(0x1330, 0x1340), (0x2b00, 0x2b20), (0x3180, 0x3198)] s t := by
  obtain ⟨lo, hi, hlo, hhi, hrp, hx8, hx9⟩ := hr
  obtain ⟨hn0, hn1, hn2⟩ := rPair_regs r lo hi hrp.symm hlo hhi
  -- 1. `call bgs_extract_ranks`
  have hj0 : Steps signImage s 1 1 ((s.setReg .x1 0x1130#64).setPC Machine.AutoLayout.SG_PC_bgs_extract_ranks) :=
    Steps.of_jal_ra_code codeAt_c75 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x1130#64).setPC Machine.AutoLayout.SG_PC_bgs_extract_ranks
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, lookup, hst2, hlookup, hpc2, hranks2, hregs2, hmem2⟩ :=
    bgsExtractRanks_spec (gammaBase := 0x2b4c#64) (call := 0x020012ef#32) (off := 0x1020#21)
      CarryMachine.CodeAt.codeAt_bgsExtractRanks_sign rfl rfl CarryMachine.CodeAt.codeAt_gammaSelect_sign ans s1 rfl ((hs1m _).trans hdig.2.2.1)
      ((hs1m _).trans hdig.2.2.2) (hstat.sel.of_getMem_eq fun a _ => hs1m a) hstat.sp
  have hpc2' : s2.pc = 0x1130#64 := by
    rw [hpc2]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hrg12 : ∀ rg, rg ≠ .x1 → rg ∉ bgsExtractRanksClob → s2.getReg rg = s.getReg rg := fun rg h1 h2 => by
    rw [hregs2 rg h2]; simp only [s1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h1)
  -- 2. save `RSTATE`, `a4..a6 = R`, `a0 = 12`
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
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 12 := by simp [s3, oSymSave.res, RegFile.get, E.eval]
  have hs3_x14 : s3.getReg .x14 = nodeLo0 (r.setWidth 129) := by
    rw [hn0]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x8, hx8]
  have hs3_x15 : s3.getReg .x15 = nodeLo1 (r.setWidth 129) := by
    rw [hn1]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x9, hx9]
  have hs3_x16 : s3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (r.setWidth 129)) := by
    rw [hn2]; simp [s3, oSymSave.res, RegFile.get, E.eval, hs2_x21, hx21]
  -- 3. `call write_sig_node` (`NARR[12] ← R`)
  have hj4 : Steps signImage s3 1 1 ((s3.setReg .x1 0x115c#64).setPC Machine.AutoLayout.SG_PC_write_sig_node) :=
    Steps.of_jal_ra_code codeAt_c86 0 _ _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3]; rfl)
  set s4 := (s3.setReg .x1 0x115c#64).setPC Machine.AutoLayout.SG_PC_write_sig_node
  have hs4r : ∀ rg, rg ≠ .x1 → s4.getReg rg = s3.getReg rg := fun rg h => by
    simp only [s4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  obtain ⟨s5, hst5, hpc5, hnarr5, _, hfar5, hregs5⟩ :=
    writeSigNode_narr CarryMachine.CodeAt.codeAt_writeSigNode_sign s4 rfl 12 (by decide)
      ((hs4r .x10 (by decide)).trans hs3_x10) (r.setWidth 129)
      ((hs4r .x14 (by decide)).trans hs3_x14) ((hs4r .x15 (by decide)).trans hs3_x15)
      ((hs4r .x16 (by decide)).trans hs3_x16)
  have hpc5' : s5.pc = 0x115c#64 := by
    rw [hpc5]; simp only [s4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 4. `tp = pos`, `s11 = w1`, `s0 = 7`, `s2 = 0`, `s5 = RCUR`, `s4 = 55`
  have hst6 := symRun_reloc oSymPre oIndepPre codeAt_opre s5 hpc5' trivial
  set s6 := oSymPre.res.st.toState s5 (oSymPre.res.pc.eval s5 + (0x115c#64 - 0x1000#64))
  have hregs6 : RegsPreserved [.x4, .x5, .x6, .x8, .x18, .x20, .x21, .x27] s5 s6 :=
    SymState.regsPreserved oPresPre s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil oMemNilPre s5 _
  -- memory from `s` to `s5`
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
  refine ⟨s6, 114 + lookup, 168 + lookup, Steps.of_eq (hj0.trans (hst2.trans (hst3.trans (hj4.trans (hst5.trans hst6)))))
    (by simp only [oSymSave.res, oSymPre.res]; omega) (by simp only [oSymSave.res, oSymPre.res]; omega),
    by unfold HMSG_OK_STEPS EXTRACT_STEPS; omega, by unfold HMSG_OK_CYCLES EXTRACT_CYCLES; omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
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

end ShrincsGolfCandidate.Bgs4.CarryMachine.SignStart
