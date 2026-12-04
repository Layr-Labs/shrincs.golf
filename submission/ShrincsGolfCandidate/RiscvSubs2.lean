import ShrincsGolfCandidate.RiscvSubs1

/-!
# RV64I Composite Subroutine Specifications (`RiscvSubs2`)

Defines and formally verifies the 2 composite RV64I subroutines:
1. `subWotsLeafGen` (116 instrs = `wlgMain` 72 ++ `wlgDoOne` 44) — exact match to `Spec.wotsLeafGen`
2. `subGrindWots` (39 instrs) — exact match to `Spec.grindWots`

Every theorem is proved using `RunsP` from `RiscvStep` and the 5 verified leaf subroutines from
`RiscvSubs1`, with zero `sorry` and zero `bv_decide`.
-/

namespace ShrincsGolfCandidate.RiscvSubs2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
open ShrincsGolfCandidate.RiscvAsm ShrincsGolfCandidate.RiscvHoare
open ShrincsGolfCandidate.RiscvStep ShrincsGolfCandidate.RiscvSubs1

/-! ### Shared Helpers -/

theorem reg_ne_get {s : MachineState} {r r' : Reg} {v : Word} (h : r ≠ r') :
    (s.setReg r v).getReg r' = s.getReg r' :=
  MachineState.getReg_setReg_ne s r r' v h

theorem reg_eq_get {s : MachineState} {r : Reg} {v : Word} (h : r ≠ .x0) :
    (s.setReg r v).getReg r = v :=
  MachineState.getReg_setReg_eq h

theorem wordOf256_2_eq_nodeLo_hi (ans : BitVec 256) :
    wordOf256 ans 2 = nodeLo (hashHiNode ans) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordOf256, nodeLo, hashHiNode, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, Nat.zero_add, show i < 128 by omega]

theorem wordOf256_3_eq_nodeHi_hi (ans : BitVec 256) :
    wordOf256 ans 3 = nodeHi (hashHiNode ans) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordOf256, nodeHi, hashHiNode, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and, show 64 + i < 128 by omega]
  exact congrArg ans.getLsbD (by omega)

theorem wotsBitOffset_succ (j : Nat) : wotsBitOffset (j + 1) = wotsBitOffset j + wotsWidth j := by
  unfold wotsBitOffset wotsWidth; split_ifs <;> omega

theorem wotsDigit_le_max (d : Node) (j : Nat) : wotsDigit d j ≤ wotsMaxDigit j := by
  unfold wotsDigit wotsMaxDigit wotsWidth
  split_ifs
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

/-- Combining `((layer <<< 8) ||| (leaf <<< 16))`, `dom`, and `f3 <<< 32` produces `hdr0 dom layer leaf f3`. -/
theorem hdr0_ll_or (dom layer leaf f3 : Nat)
    (hdom : dom < 256) (hl : layer < 256) (hleaf : leaf < 65536) (hf3 : f3 < 2 ^ 32) :
    (((BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)) ||| BitVec.ofNat 64 dom) |||
        (BitVec.ofNat 64 f3 <<< 32) =
      hdr0 dom layer leaf f3 := by
  rw [hdr0_eq_or dom layer leaf f3 hdom hl hleaf hf3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and]
  generalize dom.testBit i = a
  generalize (!decide (i < 8) && (decide (i - 8 < 64) && layer.testBit (i - 8))) = b
  generalize (!decide (i < 16) && (decide (i - 16 < 64) && leaf.testBit (i - 16))) = c
  generalize (!decide (i < 32) && (decide (i - 32 < 64) && f3.testBit (i - 32))) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Special case `f3 = 0`: `((layer <<< 8) ||| (leaf <<< 16)) ||| dom = hdr0 dom layer leaf 0`. -/
theorem hdr0_ll_or0 (dom layer leaf : Nat)
    (hdom : dom < 256) (hl : layer < 256) (hleaf : leaf < 65536) :
    ((BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)) ||| BitVec.ofNat 64 dom =
      hdr0 dom layer leaf 0 := by
  have h := hdr0_ll_or dom layer leaf 0 hdom hl hleaf (by decide)
  simpa using h

/-- Combining `((layer <<< 8) ||| (leaf <<< 16)) ||| 9` with `chain <<< 40` produces
`hdr0 9 layer leaf (chain * 256)`. -/
theorem hdr0_ll_wotsChain_or (layer leaf chain : Nat)
    (hl : layer < 256) (hleaf : leaf < 65536) (hc : chain < 256) :
    (((BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)) ||| 9#64) |||
        (BitVec.ofNat 64 chain <<< 40) =
      hdr0 9 layer leaf (chain * 256) := by
  have hsh : BitVec.ofNat 64 chain <<< 40 = BitVec.ofNat 64 (chain * 256) <<< 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · have h40 : i < 40 := by omega
      simp [h32, h40]
    · by_cases h40 : i < 40
      · simp only [h32, h40, decide_false, decide_true, Bool.not_true, Bool.not_false,
          Bool.false_and, Bool.true_and, show i - 32 < 64 by omega]
        symm
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt8 : i - 32 < 8 := by omega
        have hdvd : 2 ^ (i - 32) * 2 ^ (8 - (i - 32)) = 256 := by
          rw [← Nat.pow_add, show (i - 32) + (8 - (i - 32)) = 8 by omega]
        have hre : chain * 256 = (chain * 2 ^ (8 - (i - 32))) * 2 ^ (i - 32) := by
          rw [← hdvd]; ring
        rw [hre, Nat.mul_div_cancel _ (by positivity)]
        obtain ⟨k, hk⟩ := dvd_mul_of_dvd_right (dvd_pow_self 2 (show 8 - (i - 32) ≠ 0 by omega)) chain
        rw [hk]; simp
      · simp only [h32, h40, decide_false, Bool.not_false, Bool.true_and,
          show i - 40 < 64 by omega, show i - 32 < 64 by omega, decide_true]
        have h8 : i - 32 = 8 + (i - 40) := by omega
        rw [h8, show chain * 256 = chain * 2 ^ 8 by omega, ← Nat.shiftLeft_eq,
          Nat.testBit_shiftLeft]
        simp
  rw [hsh]
  exact hdr0_ll_or 9 layer leaf (chain * 256) (by decide) hl hleaf (by omega)

/-- `hashInput` over `QBUF6` (`0x2400`, 384 bytes = 6 blocks) equals `qWotsCompress`. -/
theorem hashInput_qbuf6_wots (s : MachineState) (layer tree leaf : Nat)
    (ends : Fin WOTS_LEN → Node)
    (ha0 : s.getReg rA0 = BitVec.ofNat 64 0x2400)
    (ha1 : s.getReg rA1 = BitVec.ofNat 64 384)
    (hm0 : s.getMem 0x2400#64 = hdr0 10 layer leaf 0)
    (hm1 : s.getMem 0x2408#64 = BitVec.ofNat 64 tree)
    (hends : ∀ j : Fin WOTS_LEN,
      s.getMem (BitVec.ofNat 64 (0x2410 + 16 * j.val)) = nodeLo (ends j) ∧
      s.getMem (BitVec.ofNat 64 (0x2410 + 16 * j.val + 8)) = nodeHi (ends j))
    (hz44 : s.getMem 0x2560#64 = 0#64) (hz45 : s.getMem 0x2568#64 = 0#64)
    (hz46 : s.getMem 0x2570#64 = 0#64) (hz47 : s.getMem 0x2578#64 = 0#64) :
    hashInput s = qWotsCompress layer tree leaf ends := by
  rw [hashInput_eq_queryOfWords s 0x2400 5 ha0 (by simpa using ha1) (by decide) (by dsimp [MEMORY_BYTES]; omega)]
  unfold qWotsCompress; congr 1; funext ⟨iv, hiv⟩
  by_cases h0 : iv = 0
  · subst h0; simpa using hm0
  · by_cases h1 : iv = 1
    · subst h1; simpa using hm1
    · by_cases h44 : iv < 2 + 2 * WOTS_LEN
      · simp only [h0, h1, h44, ↓reduceIte, ↓reduceDIte]
        have hj : (iv - 2) / 2 < WOTS_LEN := by dsimp [WOTS_LEN] at h44 ⊢; omega
        have he := hends ⟨(iv - 2) / 2, hj⟩
        by_cases hpar : (iv - 2) % 2 = 0
        · simp only [hpar, ↓reduceIte]
          have ha_eq : 0x2400 + 8 * iv = 0x2410 + 16 * ((iv - 2) / 2) := by omega
          rw [ha_eq]; exact he.1
        · simp only [hpar, ↓reduceIte]
          have ha_eq : 0x2400 + 8 * iv = 0x2410 + 16 * ((iv - 2) / 2) + 8 := by omega
          rw [ha_eq]; exact he.2
      · simp only [h0, h1, h44, ↓reduceIte, ↓reduceDIte]
        have hge : 44 ≤ iv := by dsimp [WOTS_LEN] at h44; omega
        interval_cases iv
        · simpa using hz44
        · simpa using hz45
        · simpa using hz46
        · simpa using hz47

/-- `hashInput` over `QBUF6` (`0x2400`, 192 bytes = 3 blocks) equals `qForsCompress`. -/
theorem hashInput_qbuf6_fors (s : MachineState) (tree0 leaf0 : Nat)
    (roots : Fin FORS_TREES → Node)
    (ha0 : s.getReg rA0 = BitVec.ofNat 64 0x2400)
    (ha1 : s.getReg rA1 = BitVec.ofNat 64 192)
    (hm0 : s.getMem 0x2400#64 = hdr0 8 0 leaf0 0)
    (hm1 : s.getMem 0x2408#64 = BitVec.ofNat 64 tree0)
    (hroots : ∀ t : Fin FORS_TREES,
      s.getMem (BitVec.ofNat 64 (0x2410 + 16 * t.val)) = nodeLo (roots t) ∧
      s.getMem (BitVec.ofNat 64 (0x2410 + 16 * t.val + 8)) = nodeHi (roots t))
    (hz20 : s.getMem 0x24A0#64 = 0#64) (hz21 : s.getMem 0x24A8#64 = 0#64)
    (hz22 : s.getMem 0x24B0#64 = 0#64) (hz23 : s.getMem 0x24B8#64 = 0#64) :
    hashInput s = qForsCompress tree0 leaf0 roots := by
  rw [hashInput_eq_queryOfWords s 0x2400 2 ha0 (by simpa using ha1) (by decide) (by dsimp [MEMORY_BYTES]; omega)]
  unfold qForsCompress; congr 1; funext ⟨iv, hiv⟩
  by_cases h0 : iv = 0
  · subst h0; simpa using hm0
  · by_cases h1 : iv = 1
    · subst h1; simpa using hm1
    · by_cases h20 : iv < 2 + 2 * FORS_TREES
      · simp only [h0, h1, h20, ↓reduceIte, ↓reduceDIte]
        have hj : (iv - 2) / 2 < FORS_TREES := by dsimp [FORS_TREES] at h20 ⊢; omega
        have hr := hroots ⟨(iv - 2) / 2, hj⟩
        by_cases hpar : (iv - 2) % 2 = 0
        · simp only [hpar, ↓reduceIte]
          have ha_eq : 0x2400 + 8 * iv = 0x2410 + 16 * ((iv - 2) / 2) := by omega
          rw [ha_eq]; exact hr.1
        · simp only [hpar, ↓reduceIte]
          have ha_eq : 0x2400 + 8 * iv = 0x2410 + 16 * ((iv - 2) / 2) + 8 := by omega
          rw [ha_eq]; exact hr.2
      · simp only [h0, h1, h20, ↓reduceIte, ↓reduceDIte]
        have hge : 20 ≤ iv := by dsimp [FORS_TREES] at h20; omega
        interval_cases iv
        · simpa using hz20
        · simpa using hz21
        · simpa using hz22
        · simpa using hz23

/-- Frame predicate preserved by `subWotsLeafGen`: outside `QBUF1..HOUT`, `QBUF6`, stack `[sp0-96, sp0)`,
and (if `capPtr ≠ 0`) `[capPtr, capPtr + 336)`. -/
def OutsideWlg (sp0 capPtr a : Nat) : Prop :=
  OutsideScratch a ∧ Outside 0x2400 0x2580 a ∧ Outside (sp0 - 96) sp0 a ∧
    (capPtr = 0 ∨ Outside capPtr (capPtr + 336) a)

/-- Frame predicate preserved by `subGrindWots`: outside `QBUF1..HOUT` and stack `[sp0-24, sp0)`. -/
def OutsideGw (sp0 a : Nat) : Prop :=
  OutsideScratch a ∧ Outside (sp0 - 24) sp0 a

/-! ### 1. `wlgDoOne` (44 instructions) -/

def wlgDoOne (offWotsChain : Int) : List Instr :=
  [ .ADDI rSp rSp (imm12 (-24)),                  -- [0]
    .SD rSp rRa (imm12 0),                        -- [1]
    .SLTIU rT1 rT3 (imm12 2),                     -- [2]
    .BNE rT1 rZero (imm13 36),                    -- [3] -> wlg_w7 [12]
    .ADDI rT4 rZero (imm12 63),                   -- [4]
    .BEQ rS6 rZero (imm13 60),                    -- [5] -> wlg_c0 [20]
    .ANDI rT5 rS7 (imm12 63),                     -- [6]
    .SRLI rS7 rS7 6#6,                            -- [7]
    .SLLI rT2 rS8 58#6,                           -- [8]
    .OR rS7 rS7 rT2,                              -- [9]
    .SRLI rS8 rS8 6#6,                            -- [10]
    .JAL rZero (imm21 40),                        -- [11] -> wlg_run [21]
    -- wlg_w7 [12]:
    .ADDI rT4 rZero (imm12 127),                  -- [12]
    .BEQ rS6 rZero (imm13 28),                    -- [13] -> wlg_c0 [20]
    .ANDI rT5 rS7 (imm12 127),                    -- [14]
    .SRLI rS7 rS7 7#6,                            -- [15]
    .SLLI rT2 rS8 57#6,                           -- [16]
    .OR rS7 rS7 rT2,                              -- [17]
    .SRLI rS8 rS8 7#6,                            -- [18]
    .JAL rZero (imm21 8),                         -- [19] -> wlg_run [21]
    -- wlg_c0 [20]:
    .ADDI rT5 rZero (imm12 0),                    -- [20]
    -- wlg_run [21]:
    .SD rSp rT4 (imm12 8),                        -- [21]
    .SD rSp rT5 (imm12 16),                       -- [22]
    .ORI rA3 rS11 (imm12 9),                      -- [23]
    .SLLI rT1 rT3 40#6,                           -- [24]
    .OR rA3 rA3 rT1,                              -- [25]
    .ADDI rA4 rS4 (imm12 0),                      -- [26]
    .ADDI rA5 rZero (imm12 0),                    -- [27]
    .ADDI rA6 rT5 (imm12 0),                      -- [28]
    .JAL rRa (imm21 (offWotsChain - 116)),        -- [29] -> sub_wots_chain
    .BEQ rS6 rZero (imm13 16),                    -- [30] -> wlg_nocap [34]
    .SD rS6 rS0 (imm12 0),                        -- [31]
    .SD rS6 rS1 (imm12 8),                        -- [32]
    .ADDI rS6 rS6 (imm12 16),                     -- [33]
    -- wlg_nocap [34]:
    .LD rT4 rSp (imm12 8),                        -- [34]
    .LD rT5 rSp (imm12 16),                       -- [35]
    .SUB rA6 rT4 rT5,                             -- [36]
    .JAL rRa (imm21 (offWotsChain - 148)),        -- [37] -> sub_wots_chain
    .SD rS10 rS0 (imm12 0),                       -- [38]
    .SD rS10 rS1 (imm12 8),                       -- [39]
    .ADDI rS10 rS10 (imm12 16),                   -- [40]
    .LD rRa rSp (imm12 0),                        -- [41]
    .ADDI rSp rSp (imm12 24),                     -- [42]
    .JALR rZero rRa (imm12 0) ]                   -- [43]

/-- Helper: continuation of `wlgDoOne` from `[21]` (`wlg_run`) to `[43]` (return). -/
private theorem wlgDoOne_from21 {img : Image}
    {base baseWC retPC layer tree leaf j m c sp1 capPtr endPtr : Nat}
    {offWotsChain : Int} {x : Node} {s : MachineState}
    (hcode : CodeAt img base (wlgDoOne offWotsChain))
    (hcodeWC : CodeAt img baseWC subWotsChain)
    (hbase : base + 176 < 2 ^ 64) (hbaseWC : baseWC + 88 < 2 ^ 64)
    (hoff_eq : ((base : Int) + offWotsChain) = (baseWC : Int))
    (hoff_bd1 : -(2 ^ 20 : Int) ≤ offWotsChain - 116 ∧ offWotsChain - 116 < 2 ^ 20)
    (hoff_bd2 : -(2 ^ 20 : Int) ≤ offWotsChain - 148 ∧ offWotsChain - 148 < 2 ^ 20)
    (hbase_al : base % 2 = 0) (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hl : layer < 256) (hleaf : leaf < 65536) (hj : j < WOTS_LEN) (htree : tree < 2 ^ 64)
    (hm : m ≤ 127) (hc : c ≤ m)
    (hsp_al : sp1 % 8 = 0) (hsp_lo : 0x30000 ≤ sp1) (hsp_hi : sp1 + 24 ≤ MEMORY_BYTES)
    (hend_al : endPtr % 8 = 0) (hend_lo : 0x2410 ≤ endPtr) (hend_hi : endPtr + 16 ≤ 0x2580)
    (hcap_al : capPtr % 8 = 0) (hcap_disj : capPtr = 0 ∨ (32 ≤ capPtr ∧ capPtr + 16 ≤ 0x2000))
    (hpc : s.pc = BitVec.ofNat 64 (base + 4 * 21))
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hsp : s.getReg rSp = BitVec.ofNat 64 sp1)
    (hs0 : s.getReg rS0 = nodeLo x)
    (hs1 : s.getReg rS1 = nodeHi x)
    (hs4 : s.getReg rS4 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg rS6 = BitVec.ofNat 64 capPtr)
    (hs10 : s.getReg rS10 = BitVec.ofNat 64 endPtr)
    (hs11 : s.getReg rS11 = ((BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)))
    (ht3 : s.getReg rT3 = BitVec.ofNat 64 j)
    (ht4 : s.getReg rT4 = BitVec.ofNat 64 m)
    (ht5 : s.getReg rT5 = BitVec.ofNat 64 c)
    (hra_mem : s.getMem (BitVec.ofNat 64 sp1) = BitVec.ofNat 64 retPC) :
    RunsP img s
      (do
        let mid ← wotsChain layer tree leaf j 0 c x
        let endN ← wotsChain layer tree leaf j c (m - c) mid
        pure (endN, mid))
      (fun res s' =>
        s'.pc = BitVec.ofNat 64 retPC ∧
        s'.getReg rSp = BitVec.ofNat 64 (sp1 + 24) ∧
        s'.getReg rS6 = BitVec.ofNat 64 (if capPtr = 0 then 0 else capPtr + 16) ∧
        s'.getReg rS10 = BitVec.ofNat 64 (endPtr + 16) ∧
        s'.getMem (BitVec.ofNat 64 endPtr) = nodeLo res.1 ∧
        s'.getMem (BitVec.ofNat 64 (endPtr + 8)) = nodeHi res.1 ∧
        (capPtr ≠ 0 →
          s'.getMem (BitVec.ofNat 64 capPtr) = nodeLo res.2 ∧
          s'.getMem (BitVec.ofNat 64 (capPtr + 8)) = nodeHi res.2) ∧
        (∀ r, r ≠ rRa → r ≠ rSp → r ≠ rT0 → r ≠ rT1 → r ≠ rT4 → r ≠ rT5 →
              r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA3 → r ≠ rA4 → r ≠ rA5 → r ≠ rA6 →
              r ≠ rS0 → r ≠ rS1 → r ≠ rS6 → r ≠ rS10 → s'.getReg r = s.getReg r) ∧
        MemAgree (fun a => OutsideScratch a ∧ Outside sp1 (sp1 + 24) a ∧
            Outside endPtr (endPtr + 16) a ∧ (capPtr = 0 ∨ Outside capPtr (capPtr + 16) a)) s s')
      (45 + 11 * m) (45 + (10 + ORACLE_QUERY_RISCV_CYCLES) * m) := by
  have hsp_lt : sp1 + 24 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hsp_hi; omega
  have hend_bd : endPtr + 8 ≤ MEMORY_BYTES ∧ endPtr + 8 + 8 ≤ MEMORY_BYTES := by
    dsimp [MEMORY_BYTES]; omega
  have hcap_lt : capPtr + 16 < 2 ^ 64 := by rcases hcap_disj with rfl | h <;> omega
  have hwc_sum : 45 + 11 * m =
      ((((((((((11 + 11 * c) + (8 + (11 + 11 * (m - c)) + 6)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
    omega
  have hwc_csum : 45 + (10 + ORACLE_QUERY_RISCV_CYCLES) * m =
      ((((((((((11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * c) +
          (8 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (m - c)) + 6)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
    have hmc : c + (m - c) = m := by omega
    have hmul : (10 + ORACLE_QUERY_RISCV_CYCLES) * c + (10 + ORACLE_QUERY_RISCV_CYCLES) * (m - c) =
        (10 + ORACLE_QUERY_RISCV_CYCLES) * m := by
      rw [← Nat.mul_add, hmc]
    omega
  rw [hwc_sum, hwc_csum]
  -- [21] SD rSp, rT4, 8; [22] SD rSp, rT5, 16
  refine RunsP.step_sd hcode (k := 21) (addr := sp1 + 8) rfl hpc (by omega)
    (by rw [hsp, sext12_nat 8 (by decide), bv64_add_ofNat sp1 8 (by omega)])
    (by omega) (by omega) ?_
  set s22 := (s.setMem (BitVec.ofNat 64 (sp1 + 8)) (s.getReg rT4)).setPC (s.pc + 4)
  have hs22_pc : s22.pc = BitVec.ofNat 64 (base + 4 * 22) := by
    simp only [s22, hpc, pc_setPC, bv64_add_4_mul base 21 (by omega)]
  refine RunsP.step_sd hcode (k := 22) (addr := sp1 + 16) rfl hs22_pc (by omega)
    (by simp only [s22, MachineState.getReg_setPC, getReg_setMem, hsp,
          sext12_nat 16 (by decide), bv64_add_ofNat sp1 16 (by omega)])
    (by omega) (by omega) ?_
  set s23 := (s22.setMem (BitVec.ofNat 64 (sp1 + 16)) (s22.getReg rT5)).setPC (s22.pc + 4)
  have hs23_pc : s23.pc = BitVec.ofNat 64 (base + 4 * 23) := by
    simp only [s23, hs22_pc, pc_setPC, bv64_add_4_mul base 22 (by omega)]
  -- [23..29] ORI a3, SLLI t1, OR a3, ADDI a4, ADDI a5, ADDI a6, JAL ra, sub_wots_chain
  refine RunsP.step_alu hcode (k := 23) rfl hs23_pc (by omega) trivial (by decide) rfl ?_
  set s24 := execInstrBr s23 (.ORI rA3 rS11 (imm12 9))
  have hs24_pc : s24.pc = BitVec.ofNat 64 (base + 4 * 24) := by
    simp only [s24, execInstrBr, hs23_pc, pc_setPC, bv64_add_4_mul base 23 (by omega)]
  refine RunsP.step_alu hcode (k := 24) rfl hs24_pc (by omega) trivial (by decide) rfl ?_
  set s25 := execInstrBr s24 (.SLLI rT1 rT3 40#6)
  have hs25_pc : s25.pc = BitVec.ofNat 64 (base + 4 * 25) := by
    simp only [s25, execInstrBr, hs24_pc, pc_setPC, bv64_add_4_mul base 24 (by omega)]
  refine RunsP.step_alu hcode (k := 25) rfl hs25_pc (by omega) trivial (by decide) rfl ?_
  set s26 := execInstrBr s25 (.OR rA3 rA3 rT1)
  have hs26_pc : s26.pc = BitVec.ofNat 64 (base + 4 * 26) := by
    simp only [s26, execInstrBr, hs25_pc, pc_setPC, bv64_add_4_mul base 25 (by omega)]
  refine RunsP.step_alu hcode (k := 26) rfl hs26_pc (by omega) trivial (by decide) rfl ?_
  set s27 := execInstrBr s26 (.ADDI rA4 rS4 (imm12 0))
  have hs27_pc : s27.pc = BitVec.ofNat 64 (base + 4 * 27) := by
    simp only [s27, execInstrBr, hs26_pc, pc_setPC, bv64_add_4_mul base 26 (by omega)]
  refine RunsP.step_alu hcode (k := 27) rfl hs27_pc (by omega) trivial (by decide) rfl ?_
  set s28 := execInstrBr s27 (.ADDI rA5 rZero (imm12 0))
  have hs28_pc : s28.pc = BitVec.ofNat 64 (base + 4 * 28) := by
    simp only [s28, execInstrBr, hs27_pc, pc_setPC, bv64_add_4_mul base 27 (by omega)]
  refine RunsP.step_alu hcode (k := 28) rfl hs28_pc (by omega) trivial (by decide) rfl ?_
  set s29 := execInstrBr s28 (.ADDI rA6 rT5 (imm12 0))
  have hs29_pc : s29.pc = BitVec.ofNat 64 (base + 4 * 29) := by
    simp only [s29, execInstrBr, hs28_pc, pc_setPC, bv64_add_4_mul base 28 (by omega)]
  refine RunsP.step_alu hcode (k := 29) rfl hs29_pc (by omega)
    (supported_of_codeAt hcode (k := 29) rfl) (by intro h; cases h) rfl ?_
  set s30 := execInstrBr s29 (.JAL rRa (imm21 (offWotsChain - 116)))
  have hs30_pc : s30.pc = BitVec.ofNat 64 baseWC := by
    simp only [s30, execInstrBr, pc_setPC, hs29_pc]
    rw [bv64_add_sext21 (base + 4 * 29) (offWotsChain - 116) (by omega) hoff_bd1.1 hoff_bd1.2 (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hs30_ra : s30.getReg rRa = BitVec.ofNat 64 (base + 4 * 30) := by
    simp only [s30, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
      hs29_pc, bv64_add_4_mul base 29 (by omega)]
  have hs30_reg : ∀ r, r ≠ rRa → r ≠ rT1 → r ≠ rA3 → r ≠ rA4 → r ≠ rA5 → r ≠ rA6 →
      s30.getReg r = s.getReg r := by
    intro r hra' ht1' ha3' ha4' ha5' ha6'
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_ne_get hra'.symm, reg_ne_get ha6'.symm, reg_ne_get ha5'.symm,
      reg_ne_get ha4'.symm, reg_ne_get ha3'.symm, reg_ne_get ht1'.symm]
  have hs30_a3 : s30.getReg rA3 = hdr0 9 layer leaf (j * 256) := by
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_ne_get (show rRa ≠ rA3 by decide), reg_ne_get (show rA6 ≠ rA3 by decide),
      reg_ne_get (show rA5 ≠ rA3 by decide), reg_ne_get (show rA4 ≠ rA3 by decide),
      reg_eq_get (show rA3 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rA3 by decide),
      reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rA3 ≠ rT3 by decide),
      hs11, ht3, sext12_nat 9 (by decide), show (40#6 : BitVec 6).toNat = 40 by decide]
    exact hdr0_ll_wotsChain_or layer leaf j hl hleaf (by dsimp [WOTS_LEN] at hj; omega)
  have hs30_a4 : s30.getReg rA4 = BitVec.ofNat 64 tree := by
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_ne_get (show rRa ≠ rA4 by decide), reg_ne_get (show rA6 ≠ rA4 by decide),
      reg_ne_get (show rA5 ≠ rA4 by decide), reg_eq_get (show rA4 ≠ .x0 by decide),
      reg_ne_get (show rA3 ≠ rS4 by decide), reg_ne_get (show rT1 ≠ rS4 by decide),
      hs4, sext12_nat 0 (by decide), BitVec.add_zero]
  have hs30_a5 : s30.getReg rA5 = BitVec.ofNat 64 0 := by
    simp only [s30, s29, s28, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rRa ≠ rA5 by decide), reg_ne_get (show rA6 ≠ rA5 by decide),
      reg_eq_get (show rA5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)]
  have hs30_a6 : s30.getReg rA6 = BitVec.ofNat 64 c := by
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_ne_get (show rRa ≠ rA6 by decide), reg_eq_get (show rA6 ≠ .x0 by decide),
      reg_ne_get (show rA5 ≠ rT5 by decide), reg_ne_get (show rA4 ≠ rT5 by decide),
      reg_ne_get (show rA3 ≠ rT5 by decide), reg_ne_get (show rT1 ≠ rT5 by decide),
      ht5, sext12_nat 0 (by decide), BitVec.add_zero]
  have hs30_sp0 : s30.getMem (BitVec.ofNat 64 sp1) = BitVec.ofNat 64 retPC := by
    have hne1 : BitVec.ofNat 64 sp1 ≠ BitVec.ofNat 64 (sp1 + 16) := bv64_ne_ofNat (by omega) (by omega) (by omega)
    have hne2 : BitVec.ofNat 64 sp1 ≠ BitVec.ofNat 64 (sp1 + 8) := bv64_ne_ofNat (by omega) (by omega) (by omega)
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg, MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne2, hra_mem]
  have hs30_sp8 : s30.getMem (BitVec.ofNat 64 (sp1 + 8)) = BitVec.ofNat 64 m := by
    have hne1 : BitVec.ofNat 64 (sp1 + 8) ≠ BitVec.ofNat 64 (sp1 + 16) := bv64_ne_ofNat (by omega) (by omega) (by omega)
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg, MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_eq, ht4]
  have hs30_sp16 : s30.getMem (BitVec.ofNat 64 (sp1 + 16)) = BitVec.ofNat 64 c := by
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg, MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, ht5]
  have hs30_agree : MemAgree (Outside sp1 (sp1 + 24)) s s30 := by
    intro a ha
    have hne1 : a ≠ BitVec.ofNat 64 (sp1 + 16) := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; dsimp [Outside] at ha; omega
    have hne2 : a ≠ BitVec.ofNat 64 (sp1 + 8) := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; dsimp [Outside] at ha; omega
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg, MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne2]
  -- Call #1: `subWotsChain` for 0 .. c
  refine RunsP.bind
    (subWotsChain_runs hcodeWC hbaseWC hl hleaf (by dsimp [WOTS_LEN] at hj; omega) htree (by omega)
      (by omega) (by omega) hs30_pc
      (by rw [hs30_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
      hs30_ra hs30_a3 hs30_a4 hs30_a5 hs30_a6
      (by rw [hs30_reg rS0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0])
      (by rw [hs30_reg rS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1])) ?_
  intro mid s30' hs30'
  rcases hs30' with ⟨hs30'_pc, hs30'_s0, hs30'_s1, hs30'_a5, _, hs30'_reg, hs30'_agree⟩
  -- Helper from `[34]` (`wlg_nocap`) to `[43]` (return), taking `4 + (11 + 11*(m-c)) + 6` steps!
  set nextCap : Nat := if capPtr = 0 then 0 else capPtr + 16
  have hfrom34 : ∀ (s34 : MachineState),
      s34.pc = BitVec.ofNat 64 (base + 4 * 34) →
      s34.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s34.getReg rSp = BitVec.ofNat 64 sp1 →
      s34.getReg rA3 = hdr0 9 layer leaf (j * 256) →
      s34.getReg rA4 = BitVec.ofNat 64 tree →
      s34.getReg rA5 = BitVec.ofNat 64 c →
      s34.getReg rS0 = nodeLo mid →
      s34.getReg rS1 = nodeHi mid →
      s34.getReg rS6 = BitVec.ofNat 64 nextCap →
      s34.getReg rS10 = BitVec.ofNat 64 endPtr →
      (∀ r, r ≠ rS6 → s34.getReg r = s30'.getReg r) →
      s34.getMem (BitVec.ofNat 64 sp1) = BitVec.ofNat 64 retPC →
      s34.getMem (BitVec.ofNat 64 (sp1 + 8)) = BitVec.ofNat 64 m →
      s34.getMem (BitVec.ofNat 64 (sp1 + 16)) = BitVec.ofNat 64 c →
      (capPtr ≠ 0 →
        s34.getMem (BitVec.ofNat 64 capPtr) = nodeLo mid ∧
        s34.getMem (BitVec.ofNat 64 (capPtr + 8)) = nodeHi mid) →
      MemAgree (fun a => capPtr = 0 ∨ Outside capPtr (capPtr + 16) a) s30' s34 →
      RunsP img s34
        (do let endN ← wotsChain layer tree leaf j c (m - c) mid; pure (endN, mid))
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 retPC ∧
          s'.getReg rSp = BitVec.ofNat 64 (sp1 + 24) ∧
          s'.getReg rS6 = BitVec.ofNat 64 nextCap ∧
          s'.getReg rS10 = BitVec.ofNat 64 (endPtr + 16) ∧
          s'.getMem (BitVec.ofNat 64 endPtr) = nodeLo res.1 ∧
          s'.getMem (BitVec.ofNat 64 (endPtr + 8)) = nodeHi res.1 ∧
          (capPtr ≠ 0 →
            s'.getMem (BitVec.ofNat 64 capPtr) = nodeLo res.2 ∧
            s'.getMem (BitVec.ofNat 64 (capPtr + 8)) = nodeHi res.2) ∧
          (∀ r, r ≠ rRa → r ≠ rSp → r ≠ rT0 → r ≠ rT1 → r ≠ rT4 → r ≠ rT5 →
                r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA3 → r ≠ rA4 → r ≠ rA5 → r ≠ rA6 →
                r ≠ rS0 → r ≠ rS1 → r ≠ rS6 → r ≠ rS10 → s'.getReg r = s.getReg r) ∧
          MemAgree (fun a => OutsideScratch a ∧ Outside sp1 (sp1 + 24) a ∧
              Outside endPtr (endPtr + 16) a ∧ (capPtr = 0 ∨ Outside capPtr (capPtr + 16) a)) s s')
        (4 + (11 + 11 * (m - c)) + 6)
        (4 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (m - c)) + 6) := by
    intro s34 hs34_pc hs34_gp hs34_sp hs34_a3 hs34_a4 hs34_a5 hs34_s0 hs34_s1 hs34_s6 hs34_s10
      hs34_reg hs34_sp0 hs34_sp8 hs34_sp16 hs34_cap hs34_agree
    rw [show 4 + (11 + 11 * (m - c)) + 6 = ((((11 + 11 * (m - c)) + 6) + 1) + 1) + 1 + 1 by omega,
        show 4 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (m - c)) + 6 =
          ((((11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (m - c)) + 6) + 1) + 1) + 1 + 1 by omega]
    -- [34] LD rT4, rSp, 8; [35] LD rT5, rSp, 16; [36] SUB rA6, rT4, rT5; [37] JAL ra, sub_wots_chain
    refine RunsP.step_ld hcode (k := 34) (addr := sp1 + 8) rfl hs34_pc (by omega)
      (by rw [hs34_sp, sext12_nat 8 (by decide), bv64_add_ofNat sp1 8 (by omega)])
      (by omega) (by omega) ?_
    set s35 := (s34.setReg rT4 (s34.getMem (BitVec.ofNat 64 (sp1 + 8)))).setPC (s34.pc + 4)
    have hs35_pc : s35.pc = BitVec.ofNat 64 (base + 4 * 35) := by
      simp only [s35, hs34_pc, pc_setPC, bv64_add_4_mul base 34 (by omega)]
    refine RunsP.step_ld hcode (k := 35) (addr := sp1 + 16) rfl hs35_pc (by omega)
      (by simp only [s35, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rSp by decide),
            hs34_sp, sext12_nat 16 (by decide), bv64_add_ofNat sp1 16 (by omega)])
      (by omega) (by omega) ?_
    set s36 := (s35.setReg rT5 (s35.getMem (BitVec.ofNat 64 (sp1 + 16)))).setPC (s35.pc + 4)
    have hs36_pc : s36.pc = BitVec.ofNat 64 (base + 4 * 36) := by
      simp only [s36, hs35_pc, pc_setPC, bv64_add_4_mul base 35 (by omega)]
    refine RunsP.step_alu hcode (k := 36) rfl hs36_pc (by omega) trivial (by decide) rfl ?_
    set s37 := execInstrBr s36 (.SUB rA6 rT4 rT5)
    have hs37_pc : s37.pc = BitVec.ofNat 64 (base + 4 * 37) := by
      simp only [s37, execInstrBr, hs36_pc, pc_setPC, bv64_add_4_mul base 36 (by omega)]
    refine RunsP.step_alu hcode (k := 37) rfl hs37_pc (by omega)
      (supported_of_codeAt hcode (k := 37) rfl) (by intro h; cases h) rfl ?_
    set s38 := execInstrBr s37 (.JAL rRa (imm21 (offWotsChain - 148)))
    have hs38_pc : s38.pc = BitVec.ofNat 64 baseWC := by
      simp only [s38, execInstrBr, pc_setPC, hs37_pc]
      rw [bv64_add_sext21 (base + 4 * 37) (offWotsChain - 148) (by omega) hoff_bd2.1 hoff_bd2.2 (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs38_ra : s38.getReg rRa = BitVec.ofNat 64 (base + 4 * 38) := by
      simp only [s38, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
        hs37_pc, bv64_add_4_mul base 37 (by omega)]
    have hs38_a6 : s38.getReg rA6 = BitVec.ofNat 64 (m - c) := by
      simp only [s38, s37, s36, s35, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rRa ≠ rA6 by decide), reg_eq_get (show rA6 ≠ .x0 by decide),
        reg_ne_get (show rT5 ≠ rT4 by decide), reg_eq_get (show rT4 ≠ .x0 by decide),
        reg_eq_get (show rT5 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg,
        hs34_sp8, hs34_sp16, bv64_sub_ofNat m c hc (by omega)]
    have hs38_reg : ∀ r, r ≠ rRa → r ≠ rT4 → r ≠ rT5 → r ≠ rA6 → s38.getReg r = s34.getReg r := by
      intro r hra' ht4' ht5' ha6'
      simp only [s38, s37, s36, s35, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get hra'.symm, reg_ne_get ha6'.symm, reg_ne_get ht5'.symm, reg_ne_get ht4'.symm]
    have hs38_mem : ∀ a, s38.getMem a = s34.getMem a := fun a => by
      simp only [s38, s37, s36, s35, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- Call #2: `subWotsChain` for c .. m
    refine RunsP.bind
      (subWotsChain_runs hcodeWC hbaseWC hl hleaf (by dsimp [WOTS_LEN] at hj; omega) htree (by omega)
        (by omega) (by omega) hs38_pc
        (by rw [hs38_reg rGp (by decide) (by decide) (by decide) (by decide), hs34_gp])
        hs38_ra
        (by rw [hs38_reg rA3 (by decide) (by decide) (by decide) (by decide), hs34_a3])
        (by rw [hs38_reg rA4 (by decide) (by decide) (by decide) (by decide), hs34_a4])
        (by rw [hs38_reg rA5 (by decide) (by decide) (by decide) (by decide), hs34_a5])
        hs38_a6
        (by rw [hs38_reg rS0 (by decide) (by decide) (by decide) (by decide), hs34_s0])
        (by rw [hs38_reg rS1 (by decide) (by decide) (by decide) (by decide), hs34_s1])) ?_
    intro endN s38' hs38'
    rcases hs38' with ⟨hs38'_pc, hs38'_s0, hs38'_s1, _, _, hs38'_reg, hs38'_agree⟩
    have hs38'_s10 : s38'.getReg rS10 = BitVec.ofNat 64 endPtr := by
      rw [hs38'_reg rS10 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide),
        hs38_reg rS10 (by decide) (by decide) (by decide) (by decide), hs34_s10]
    have hs38'_sp : s38'.getReg rSp = BitVec.ofNat 64 sp1 := by
      rw [hs38'_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide),
        hs38_reg rSp (by decide) (by decide) (by decide) (by decide), hs34_sp]
    -- [38] SD rS10, rS0, 0; [39] SD rS10, rS1, 8; [40] ADDI rS10, rS10, 16;
    -- [41] LD rRa, rSp, 0; [42] ADDI rSp, rSp, 24; [43] JALR rZero, rRa, 0
    refine RunsP.step_sd hcode (k := 38) (addr := endPtr) rfl hs38'_pc (by omega)
      (by rw [hs38'_s10, sext12_nat 0 (by decide), bv64_add_ofNat endPtr 0 (by omega), Nat.add_zero])
      hend_al hend_bd.1 ?_
    set s39 := (s38'.setMem (BitVec.ofNat 64 endPtr) (s38'.getReg rS0)).setPC (s38'.pc + 4)
    have hs39_pc : s39.pc = BitVec.ofNat 64 (base + 4 * 39) := by
      simp only [s39, hs38'_pc, pc_setPC, bv64_add_4_mul base 38 (by omega)]
    refine RunsP.step_sd hcode (k := 39) (addr := endPtr + 8) rfl hs39_pc (by omega)
      (by simp only [s39, MachineState.getReg_setPC, getReg_setMem, hs38'_s10,
            sext12_nat 8 (by decide), bv64_add_ofNat endPtr 8 (by omega)])
      (by omega) hend_bd.2 ?_
    set s40 := (s39.setMem (BitVec.ofNat 64 (endPtr + 8)) (s39.getReg rS1)).setPC (s39.pc + 4)
    have hs40_pc : s40.pc = BitVec.ofNat 64 (base + 4 * 40) := by
      simp only [s40, hs39_pc, pc_setPC, bv64_add_4_mul base 39 (by omega)]
    refine RunsP.step_alu hcode (k := 40) rfl hs40_pc (by omega) trivial (by decide) rfl ?_
    set s41 := execInstrBr s40 (.ADDI rS10 rS10 (imm12 16))
    have hs41_pc : s41.pc = BitVec.ofNat 64 (base + 4 * 41) := by
      simp only [s41, execInstrBr, hs40_pc, pc_setPC, bv64_add_4_mul base 40 (by omega)]
    refine RunsP.step_ld hcode (k := 41) (addr := sp1) rfl hs41_pc (by omega)
      (by simp only [s41, s40, s39, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS10 ≠ rSp by decide), hs38'_sp, sext12_nat 0 (by decide),
            bv64_add_ofNat sp1 0 (by omega), Nat.add_zero])
      hsp_al (by omega) ?_
    set s42 := (s41.setReg rRa (s41.getMem (BitVec.ofNat 64 sp1))).setPC (s41.pc + 4)
    have hs42_pc : s42.pc = BitVec.ofNat 64 (base + 4 * 42) := by
      simp only [s42, hs41_pc, pc_setPC, bv64_add_4_mul base 41 (by omega)]
    refine RunsP.step_alu hcode (k := 42) rfl hs42_pc (by omega) trivial (by decide) rfl ?_
    set s43 := execInstrBr s42 (.ADDI rSp rSp (imm12 24))
    have hs43_pc : s43.pc = BitVec.ofNat 64 (base + 4 * 43) := by
      simp only [s43, execInstrBr, hs42_pc, pc_setPC, bv64_add_4_mul base 42 (by omega)]
    refine RunsP.step_alu hcode (k := 43) rfl hs43_pc (by omega) trivial (by decide) rfl ?_
    refine RunsP.ret ?_
    have hs41_sp0 : s41.getMem (BitVec.ofNat 64 sp1) = BitVec.ofNat 64 retPC := by
      have hne1 : BitVec.ofNat 64 sp1 ≠ BitVec.ofNat 64 (endPtr + 8) := bv64_ne_ofNat (by omega) (by omega) (by omega)
      have hne2 : BitVec.ofNat 64 sp1 ≠ BitVec.ofNat 64 endPtr := bv64_ne_ofNat (by omega) (by omega) (by omega)
      have hout : OutsideScratch sp1 := by unfold OutsideScratch Outside QBUF1_BASE; omega
      simp only [s41, s40, s39, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne2]
      rw [hs38'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout),
        hs38_mem, hs34_sp0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [execInstrBr, pc_setPC, s43, s42, MachineState.getReg_setPC,
        reg_ne_get (show rSp ≠ rRa by decide), reg_eq_get (show rRa ≠ .x0 by decide),
        hs41_sp0, sext12_nat 0 (by decide), bv64_add_ofNat retPC 0 (by omega), Nat.add_zero,
        bv64_and_not1 retPC hret_al hret_bd]
    · simp only [execInstrBr, setReg_x0, s43, s42, s41, s40, s39, MachineState.getReg_setPC,
        getReg_setMem, reg_eq_get (show rSp ≠ .x0 by decide), reg_ne_get (show rRa ≠ rSp by decide),
        reg_ne_get (show rS10 ≠ rSp by decide), hs38'_sp, sext12_nat 24 (by decide),
        bv64_add_ofNat sp1 24 (by omega)]
    · simp only [execInstrBr, setReg_x0, s43, s42, s41, s40, s39, MachineState.getReg_setPC,
        getReg_setMem, reg_ne_get (show rSp ≠ rS6 by decide), reg_ne_get (show rRa ≠ rS6 by decide),
        reg_ne_get (show rS10 ≠ rS6 by decide)]
      rw [hs38'_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide),
        hs38_reg rS6 (by decide) (by decide) (by decide) (by decide), hs34_s6]
    · simp only [execInstrBr, setReg_x0, s43, s42, s41, s40, s39, MachineState.getReg_setPC,
        getReg_setMem, reg_ne_get (show rSp ≠ rS10 by decide), reg_ne_get (show rRa ≠ rS10 by decide),
        reg_eq_get (show rS10 ≠ .x0 by decide), hs38'_s10, sext12_nat 16 (by decide),
        bv64_add_ofNat endPtr 16 (by omega)]
    · have hne : BitVec.ofNat 64 endPtr ≠ BitVec.ofNat 64 (endPtr + 8) := bv64_ne_ofNat (by omega) (by omega) (by omega)
      simp only [execInstrBr, s43, s42, s41, s40, s39, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, hs38'_s0]
    · simp only [execInstrBr, s43, s42, s41, s40, s39, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs38'_s1]
    · intro hne0
      rcases hcap_disj with rfl | hcd
      · exact absurd rfl hne0
      · have hne1 : BitVec.ofNat 64 capPtr ≠ BitVec.ofNat 64 (endPtr + 8) := bv64_ne_ofNat (by omega) (by omega) (by omega)
        have hne2 : BitVec.ofNat 64 capPtr ≠ BitVec.ofNat 64 endPtr := bv64_ne_ofNat (by omega) (by omega) (by omega)
        have hne3 : BitVec.ofNat 64 (capPtr + 8) ≠ BitVec.ofNat 64 (endPtr + 8) := bv64_ne_ofNat (by omega) (by omega) (by omega)
        have hne4 : BitVec.ofNat 64 (capPtr + 8) ≠ BitVec.ofNat 64 endPtr := bv64_ne_ofNat (by omega) (by omega) (by omega)
        have hout0 : OutsideScratch capPtr := by unfold OutsideScratch Outside QBUF1_BASE; omega
        have hout1 : OutsideScratch (capPtr + 8) := by unfold OutsideScratch Outside QBUF1_BASE; omega
        simp only [execInstrBr, s43, s42, s41, s40, s39, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne2,
          MachineState.getMem_setMem_ne hne3, MachineState.getMem_setMem_ne hne4]
        rw [hs38'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout0),
            hs38'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout1),
            hs38_mem, hs38_mem]
        exact hs34_cap hne0
    · intro r hra' hsp' ht0' ht1' ht4' ht5' ha0' ha1' ha2' ha3' ha4' ha5' ha6' hs0' hs1' hs6' hs10'
      simp only [execInstrBr, setReg_x0, s43, s42, s41, s40, s39, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get hsp'.symm, reg_ne_get hra'.symm, reg_ne_get hs10'.symm]
      rw [hs38'_reg r ht0' ht1' ha0' ha1' ha2' ha5' ha6' hs0' hs1',
        hs38_reg r hra' ht4' ht5' ha6', hs34_reg r hs6',
        hs30'_reg r ht0' ht1' ha0' ha1' ha2' ha5' ha6' hs0' hs1',
        hs30_reg r hra' ht1' ha3' ha4' ha5' ha6']
    · intro a ha
      have hne1 : a ≠ BitVec.ofNat 64 (endPtr + 8) := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have := ha.2.2.1; dsimp [Outside] at this; omega
      have hne2 : a ≠ BitVec.ofNat 64 endPtr := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have := ha.2.2.1; dsimp [Outside] at this; omega
      simp only [execInstrBr, s43, s42, s41, s40, s39, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne2]
      rw [hs38'_agree a ha.1, hs38_mem, hs34_agree a ha.2.2.2, hs30'_agree a ha.1, hs30_agree a ha.2.1]
  -- Now handle `[30..33]` (optional capture store) and invoke `hfrom34`!
  have hs30'_gp : s30'.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    rw [hs30'_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),
      hs30_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp]
  have hs30'_sp : s30'.getReg rSp = BitVec.ofNat 64 sp1 := by
    rw [hs30'_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),
      hs30_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsp]
  have hs30'_a3 : s30'.getReg rA3 = hdr0 9 layer leaf (j * 256) := by
    rw [hs30'_reg rA3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hs30_a3]
  have hs30'_a4 : s30'.getReg rA4 = BitVec.ofNat 64 tree := by
    rw [hs30'_reg rA4 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hs30_a4]
  have hs30'_a5' : s30'.getReg rA5 = BitVec.ofNat 64 c := by simpa using hs30'_a5
  have hs30'_s6 : s30'.getReg rS6 = BitVec.ofNat 64 capPtr := by
    rw [hs30'_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),
      hs30_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs6]
  have hs30'_s10 : s30'.getReg rS10 = BitVec.ofNat 64 endPtr := by
    rw [hs30'_reg rS10 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),
      hs30_reg rS10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs10]
  have hout_sp0 : OutsideScratch sp1 := by unfold OutsideScratch Outside QBUF1_BASE; omega
  have hout_sp8 : OutsideScratch (sp1 + 8) := by unfold OutsideScratch Outside QBUF1_BASE; omega
  have hout_sp16 : OutsideScratch (sp1 + 16) := by unfold OutsideScratch Outside QBUF1_BASE; omega
  have hs30'_sp0 : s30'.getMem (BitVec.ofNat 64 sp1) = BitVec.ofNat 64 retPC := by
    rw [hs30'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_sp0), hs30_sp0]
  have hs30'_sp8 : s30'.getMem (BitVec.ofNat 64 (sp1 + 8)) = BitVec.ofNat 64 m := by
    rw [hs30'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_sp8), hs30_sp8]
  have hs30'_sp16 : s30'.getMem (BitVec.ofNat 64 (sp1 + 16)) = BitVec.ofNat 64 c := by
    rw [hs30'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_sp16), hs30_sp16]
  by_cases hc0 : capPtr = 0
  · -- Branch TAKEN: `[30]` -> `[34]` (1 step ≤ 4)
    refine RunsP.conseq (s1 := (4 + (11 + 11 * (m - c)) + 6) + 1)
      (c1 := (4 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (m - c)) + 6) + 1)
      ?_ (fun _ _ h => h) (by omega) (by omega)
    refine RunsP.step_alu hcode (k := 30) rfl hs30'_pc (by omega) (by trivial) (by decide) rfl ?_
    set s34 := execInstrBr s30' (.BEQ rS6 rZero (imm13 16))
    have heq : (BitVec.ofNat 64 capPtr == 0#64) = true := by rw [hc0]; decide
    have hs34_pc : s34.pc = BitVec.ofNat 64 (base + 4 * 34) := by
      simp only [s34, execInstrBr, hs30'_s6, getReg_x0, heq, ↓reduceIte, pc_setPC, hs30'_pc]
      rw [bv64_add_sext13 (base + 4 * 30) 16 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs34_reg : ∀ r, s34.getReg r = s30'.getReg r := fun r => by
      simp only [s34, execInstrBr, hs30'_s6, getReg_x0, heq, ↓reduceIte, MachineState.getReg_setPC]
    have hs34_mem : ∀ a, s34.getMem a = s30'.getMem a := fun a => by
      simp only [s34, execInstrBr, hs30'_s6, getReg_x0, heq, ↓reduceIte, MachineState.getMem_setPC]
    exact hfrom34 s34 hs34_pc (by rw [hs34_reg, hs30'_gp]) (by rw [hs34_reg, hs30'_sp])
      (by rw [hs34_reg, hs30'_a3]) (by rw [hs34_reg, hs30'_a4]) (by rw [hs34_reg, hs30'_a5'])
      (by rw [hs34_reg, hs30'_s0]) (by rw [hs34_reg, hs30'_s1])
      (by rw [hs34_reg, hs30'_s6]; simp [nextCap, hc0])
      (by rw [hs34_reg, hs30'_s10]) (fun r _ => hs34_reg r)
      (by rw [hs34_mem, hs30'_sp0]) (by rw [hs34_mem, hs30'_sp8]) (by rw [hs34_mem, hs30'_sp16])
      (fun h => absurd hc0 h) (fun a _ => hs34_mem a)
  · -- Branch NOT taken: `[30..33]` (4 steps) -> `[34]`
    rcases hcap_disj with rfl | hcd
    · exact absurd rfl hc0
    have hcap_bd : capPtr + 8 ≤ MEMORY_BYTES ∧ capPtr + 8 + 8 ≤ MEMORY_BYTES := by
      dsimp [MEMORY_BYTES]; omega
    have heq : (BitVec.ofNat 64 capPtr == 0#64) = false := by
      rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv64_beq_iff capPtr 0 (by omega) (by decide)]
      simp [hc0]
    rw [show 8 + (11 + 11 * (m - c)) + 6 = ((((4 + (11 + 11 * (m - c)) + 6) + 1) + 1) + 1) + 1 by omega,
        show 8 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (m - c)) + 6 =
          ((((4 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (m - c)) + 6) + 1) + 1) + 1) + 1 by omega]
    refine RunsP.step_alu hcode (k := 30) rfl hs30'_pc (by omega) (by trivial) (by decide) rfl ?_
    set s31 := execInstrBr s30' (.BEQ rS6 rZero (imm13 16))
    have hs31_pc : s31.pc = BitVec.ofNat 64 (base + 4 * 31) := by
      simp only [s31, execInstrBr, hs30'_s6, getReg_x0, heq, Bool.false_eq_true, ↓reduceIte,
        pc_setPC, hs30'_pc, bv64_add_4_mul base 30 (by omega)]
    have hs31_reg : ∀ r, s31.getReg r = s30'.getReg r := fun r => by
      simp only [s31, execInstrBr, hs30'_s6, getReg_x0, heq, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
    have hs31_mem : ∀ a, s31.getMem a = s30'.getMem a := fun a => by
      simp only [s31, execInstrBr, hs30'_s6, getReg_x0, heq, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
    refine RunsP.step_sd hcode (k := 31) (addr := capPtr) rfl hs31_pc (by omega)
      (by rw [hs31_reg, hs30'_s6, sext12_nat 0 (by decide), bv64_add_ofNat capPtr 0 (by omega), Nat.add_zero])
      hcap_al hcap_bd.1 ?_
    set s32 := (s31.setMem (BitVec.ofNat 64 capPtr) (s31.getReg rS0)).setPC (s31.pc + 4)
    have hs32_pc : s32.pc = BitVec.ofNat 64 (base + 4 * 32) := by
      simp only [s32, hs31_pc, pc_setPC, bv64_add_4_mul base 31 (by omega)]
    refine RunsP.step_sd hcode (k := 32) (addr := capPtr + 8) rfl hs32_pc (by omega)
      (by simp only [s32, MachineState.getReg_setPC, getReg_setMem, hs31_reg, hs30'_s6,
            sext12_nat 8 (by decide), bv64_add_ofNat capPtr 8 (by omega)])
      (by omega) hcap_bd.2 ?_
    set s33 := (s32.setMem (BitVec.ofNat 64 (capPtr + 8)) (s32.getReg rS1)).setPC (s32.pc + 4)
    have hs33_pc : s33.pc = BitVec.ofNat 64 (base + 4 * 33) := by
      simp only [s33, hs32_pc, pc_setPC, bv64_add_4_mul base 32 (by omega)]
    refine RunsP.step_alu hcode (k := 33) rfl hs33_pc (by omega) trivial (by decide) rfl ?_
    set s34 := execInstrBr s33 (.ADDI rS6 rS6 (imm12 16))
    have hs34_pc : s34.pc = BitVec.ofNat 64 (base + 4 * 34) := by
      simp only [s34, execInstrBr, hs33_pc, pc_setPC, bv64_add_4_mul base 33 (by omega)]
    have hs34_reg : ∀ r, r ≠ rS6 → s34.getReg r = s30'.getReg r := fun r hr => by
      simp only [s34, s33, s32, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get hr.symm, hs31_reg]
    have hs34_s6 : s34.getReg rS6 = BitVec.ofNat 64 nextCap := by
      simp only [s34, s33, s32, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_eq_get (show rS6 ≠ .x0 by decide), hs31_reg, hs30'_s6, sext12_nat 16 (by decide),
        bv64_add_ofNat capPtr 16 (by omega)]
      simp [nextCap, hc0]
    have hs34_mem_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 capPtr → a ≠ BitVec.ofNat 64 (capPtr + 8) →
        s34.getMem a = s30'.getMem a := fun a h1 h2 => by
      simp only [s34, s33, s32, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1, hs31_mem]
    refine hfrom34 s34 hs34_pc (by rw [hs34_reg rGp (by decide), hs30'_gp])
      (by rw [hs34_reg rSp (by decide), hs30'_sp]) (by rw [hs34_reg rA3 (by decide), hs30'_a3])
      (by rw [hs34_reg rA4 (by decide), hs30'_a4]) (by rw [hs34_reg rA5 (by decide), hs30'_a5'])
      (by rw [hs34_reg rS0 (by decide), hs30'_s0]) (by rw [hs34_reg rS1 (by decide), hs30'_s1])
      hs34_s6 (by rw [hs34_reg rS10 (by decide), hs30'_s10]) hs34_reg
      (by rw [hs34_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by omega))
            (bv64_ne_ofNat (by omega) (by omega) (by omega)), hs30'_sp0])
      (by rw [hs34_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by omega))
            (bv64_ne_ofNat (by omega) (by omega) (by omega)), hs30'_sp8])
      (by rw [hs34_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by omega))
            (bv64_ne_ofNat (by omega) (by omega) (by omega)), hs30'_sp16])
      (fun _ => by
        have hne_c : BitVec.ofNat 64 capPtr ≠ BitVec.ofNat 64 (capPtr + 8) :=
          bv64_ne_ofNat (by omega) (by omega) (by omega)
        constructor
        · simp only [s34, s33, s32, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne hne_c, MachineState.getMem_setMem_eq, hs31_reg, hs30'_s0]
        · simp only [s34, s33, s32, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs31_reg, hs30'_s1])
      (fun a ha => by
        rcases ha with h0 | ho
        · exact absurd h0 hc0
        · apply hs34_mem_ne
          · intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; dsimp [Outside] at ho; omega
          · intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; dsimp [Outside] at ho; omega)

/-- Full specification of `wlgDoOne`: computes one WOTS chain `j` (splitting at `c_j` when `capPtr ≠ 0`
or `0` when `capPtr = 0`), storing endpoint at `endPtr` and (if `capPtr ≠ 0`) mid node at `capPtr`. -/
theorem wlgDoOne_runs {img : Image}
    {base baseWC retPC layer tree leaf j sp0 capPtr endPtr : Nat}
    {offWotsChain : Int} {d x : Node} {s : MachineState}
    (hcode : CodeAt img base (wlgDoOne offWotsChain))
    (hcodeWC : CodeAt img baseWC subWotsChain)
    (hbase : base + 176 < 2 ^ 64) (hbaseWC : baseWC + 88 < 2 ^ 64)
    (hoff_eq : ((base : Int) + offWotsChain) = (baseWC : Int))
    (hoff_bd1 : -(2 ^ 20 : Int) ≤ offWotsChain - 116 ∧ offWotsChain - 116 < 2 ^ 20)
    (hoff_bd2 : -(2 ^ 20 : Int) ≤ offWotsChain - 148 ∧ offWotsChain - 148 < 2 ^ 20)
    (hbase_al : base % 2 = 0) (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hl : layer < 256) (hleaf : leaf < 65536) (hj : j < WOTS_LEN) (htree : tree < 2 ^ 64)
    (hsp_al : sp0 % 8 = 0) (hsp_lo : 0x30000 + 24 ≤ sp0) (hsp_hi : sp0 ≤ MEMORY_BYTES)
    (hend_al : endPtr % 8 = 0) (hend_lo : 0x2410 ≤ endPtr) (hend_hi : endPtr + 16 ≤ 0x2580)
    (hcap_al : capPtr % 8 = 0) (hcap_disj : capPtr = 0 ∨ (32 ≤ capPtr ∧ capPtr + 16 ≤ 0x2000))
    (hpc : s.pc = BitVec.ofNat 64 base)
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hra : s.getReg rRa = BitVec.ofNat 64 retPC)
    (hsp : s.getReg rSp = BitVec.ofNat 64 sp0)
    (hs0 : s.getReg rS0 = nodeLo x)
    (hs1 : s.getReg rS1 = nodeHi x)
    (hs4 : s.getReg rS4 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg rS6 = BitVec.ofNat 64 capPtr)
    (hs7 : capPtr ≠ 0 → s.getReg rS7 = nodeLo (d >>> wotsBitOffset j))
    (hs8 : capPtr ≠ 0 → s.getReg rS8 = nodeHi (d >>> wotsBitOffset j))
    (hs10 : s.getReg rS10 = BitVec.ofNat 64 endPtr)
    (hs11 : s.getReg rS11 = ((BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)))
    (ht3 : s.getReg rT3 = BitVec.ofNat 64 j) :
    let c := if capPtr = 0 then 0 else wotsDigit d j
    let m := wotsMaxDigit j
    RunsP img s
      (do
        let mid ← wotsChain layer tree leaf j 0 c x
        let endN ← wotsChain layer tree leaf j c (m - c) mid
        pure (endN, mid))
      (fun res s' =>
        s'.pc = BitVec.ofNat 64 retPC ∧
        s'.getReg rSp = BitVec.ofNat 64 sp0 ∧
        s'.getReg rS6 = BitVec.ofNat 64 (if capPtr = 0 then 0 else capPtr + 16) ∧
        (capPtr ≠ 0 →
          s'.getReg rS7 = nodeLo (d >>> wotsBitOffset (j + 1)) ∧
          s'.getReg rS8 = nodeHi (d >>> wotsBitOffset (j + 1))) ∧
        s'.getReg rS10 = BitVec.ofNat 64 (endPtr + 16) ∧
        s'.getMem (BitVec.ofNat 64 endPtr) = nodeLo res.1 ∧
        s'.getMem (BitVec.ofNat 64 (endPtr + 8)) = nodeHi res.1 ∧
        (capPtr ≠ 0 →
          s'.getMem (BitVec.ofNat 64 capPtr) = nodeLo res.2 ∧
          s'.getMem (BitVec.ofNat 64 (capPtr + 8)) = nodeHi res.2) ∧
        (∀ r, r ≠ rRa → r ≠ rSp → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT4 → r ≠ rT5 →
              r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA3 → r ≠ rA4 → r ≠ rA5 → r ≠ rA6 →
              r ≠ rS0 → r ≠ rS1 → r ≠ rS6 → r ≠ rS7 → r ≠ rS8 → r ≠ rS10 →
              s'.getReg r = s.getReg r) ∧
        MemAgree (fun a => OutsideScratch a ∧ Outside (sp0 - 24) sp0 a ∧
            Outside endPtr (endPtr + 16) a ∧ (capPtr = 0 ∨ Outside capPtr (capPtr + 16) a)) s s')
      (57 + 11 * wotsMaxDigit j) (57 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit j) := by
  dsimp only
  set sp1 := sp0 - 24
  have hsp1_eq : sp1 + 24 = sp0 := by omega
  have hsp0_lt : sp0 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hsp_hi; omega
  have hsp1_al : sp1 % 8 = 0 := by omega
  have hm_le : wotsMaxDigit j ≤ 127 := by unfold wotsMaxDigit; split_ifs <;> omega
  have hc_le : (if capPtr = 0 then 0 else wotsDigit d j) ≤ wotsMaxDigit j := by
    split_ifs
    · omega
    · exact wotsDigit_le_max d j
  rw [show 57 + 11 * wotsMaxDigit j = ((((45 + 11 * wotsMaxDigit j + 8) + 1) + 1) + 1) + 1 by omega,
      show 57 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit j =
        ((((45 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit j + 8) + 1) + 1) + 1) + 1 by omega]
  -- [0] ADDI rSp, rSp, -24; [1] SD rSp, rRa, 0; [2] SLTIU rT1, rT3, 2; [3] BNE rT1, rZero, 36
  refine RunsP.step_alu hcode (k := 0) rfl (by simpa using hpc) (by omega) trivial (by decide) rfl ?_
  set s1 := execInstrBr s (.ADDI rSp rSp (imm12 (-24)))
  have hs1_pc : s1.pc = BitVec.ofNat 64 (base + 4 * 1) := by
    simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4 base (by omega)]
  have hs1_sp : s1.getReg rSp = BitVec.ofNat 64 sp1 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rSp ≠ .x0 by decide), hsp]
    rw [bv64_add_sext12 sp0 (-24) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  refine RunsP.step_sd hcode (k := 1) (addr := sp1) rfl hs1_pc (by omega)
    (by rw [hs1_sp, sext12_nat 0 (by decide), bv64_add_ofNat sp1 0 (by omega), Nat.add_zero])
    hsp1_al (by omega) ?_
  set s2 := (s1.setMem (BitVec.ofNat 64 sp1) (s1.getReg rRa)).setPC (s1.pc + 4)
  have hs2_pc : s2.pc = BitVec.ofNat 64 (base + 4 * 2) := by
    simp only [s2, hs1_pc, pc_setPC, bv64_add_4_mul base 1 (by omega)]
  refine RunsP.step_alu hcode (k := 2) rfl hs2_pc (by omega) trivial (by decide) rfl ?_
  set s3 := execInstrBr s2 (.SLTIU rT1 rT3 (imm12 2))
  have hs3_pc : s3.pc = BitVec.ofNat 64 (base + 4 * 3) := by
    simp only [s3, execInstrBr, hs2_pc, pc_setPC, bv64_add_4_mul base 2 (by omega)]
  have hs3_reg : ∀ r, r ≠ rSp → r ≠ rT1 → s3.getReg r = s.getReg r := fun r hsp' ht1' => by
    simp only [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get ht1'.symm, reg_ne_get hsp'.symm]
  have hs3_sp : s3.getReg rSp = BitVec.ofNat 64 sp1 := by
    simp only [s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get (show rT1 ≠ rSp by decide), hs1_sp]
  have hs3_ra_mem : s3.getMem (BitVec.ofNat 64 sp1) = BitVec.ofNat 64 retPC := by
    simp only [s3, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rRa by decide), hra]
  have hs3_agree : MemAgree (Outside sp1 (sp1 + 24)) s s3 := by
    intro a ha
    have hne : a ≠ BitVec.ofNat 64 sp1 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; dsimp [Outside] at ha; omega
    simp only [s3, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne hne]
  have hfinish : ∀ (s21 : MachineState),
      s21.pc = BitVec.ofNat 64 (base + 4 * 21) →
      s21.getReg rT4 = BitVec.ofNat 64 (wotsMaxDigit j) →
      s21.getReg rT5 = BitVec.ofNat 64 (if capPtr = 0 then 0 else wotsDigit d j) →
      (capPtr ≠ 0 →
        s21.getReg rS7 = nodeLo (d >>> wotsBitOffset (j + 1)) ∧
        s21.getReg rS8 = nodeHi (d >>> wotsBitOffset (j + 1))) →
      (∀ r, r ≠ rT2 → r ≠ rT4 → r ≠ rT5 → r ≠ rS7 → r ≠ rS8 → s21.getReg r = s3.getReg r) →
      (∀ a, s21.getMem a = s3.getMem a) →
      RunsP img s21
        (do
          let mid ← wotsChain layer tree leaf j 0 (if capPtr = 0 then 0 else wotsDigit d j) x
          let endN ← wotsChain layer tree leaf j (if capPtr = 0 then 0 else wotsDigit d j)
            (wotsMaxDigit j - (if capPtr = 0 then 0 else wotsDigit d j)) mid
          pure (endN, mid))
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 retPC ∧
          s'.getReg rSp = BitVec.ofNat 64 sp0 ∧
          s'.getReg rS6 = BitVec.ofNat 64 (if capPtr = 0 then 0 else capPtr + 16) ∧
          (capPtr ≠ 0 →
            s'.getReg rS7 = nodeLo (d >>> wotsBitOffset (j + 1)) ∧
            s'.getReg rS8 = nodeHi (d >>> wotsBitOffset (j + 1))) ∧
          s'.getReg rS10 = BitVec.ofNat 64 (endPtr + 16) ∧
          s'.getMem (BitVec.ofNat 64 endPtr) = nodeLo res.1 ∧
          s'.getMem (BitVec.ofNat 64 (endPtr + 8)) = nodeHi res.1 ∧
          (capPtr ≠ 0 →
            s'.getMem (BitVec.ofNat 64 capPtr) = nodeLo res.2 ∧
            s'.getMem (BitVec.ofNat 64 (capPtr + 8)) = nodeHi res.2) ∧
          (∀ r, r ≠ rRa → r ≠ rSp → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT4 → r ≠ rT5 →
                r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA3 → r ≠ rA4 → r ≠ rA5 → r ≠ rA6 →
                r ≠ rS0 → r ≠ rS1 → r ≠ rS6 → r ≠ rS7 → r ≠ rS8 → r ≠ rS10 →
                s'.getReg r = s.getReg r) ∧
          MemAgree (fun a => OutsideScratch a ∧ Outside (sp0 - 24) sp0 a ∧
              Outside endPtr (endPtr + 16) a ∧ (capPtr = 0 ∨ Outside capPtr (capPtr + 16) a)) s s')
        (45 + 11 * wotsMaxDigit j) (45 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit j) := by
    intro s21 hs21_pc hs21_t4 hs21_t5 hs21_s78 hs21_reg hs21_mem
    have hrun := wlgDoOne_from21 hcode hcodeWC hbase hbaseWC hoff_eq hoff_bd1 hoff_bd2 hbase_al
      hret_al hret_bd hl hleaf hj htree hm_le hc_le hsp1_al (by omega) (by omega)
      hend_al hend_lo hend_hi hcap_al hcap_disj hs21_pc
      (by rw [hs21_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide),
              hs3_reg rGp (by decide) (by decide), hgp])
      (by rw [hs21_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide), hs3_sp])
      (by rw [hs21_reg rS0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs3_reg rS0 (by decide) (by decide), hs0])
      (by rw [hs21_reg rS1 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs3_reg rS1 (by decide) (by decide), hs1])
      (by rw [hs21_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs3_reg rS4 (by decide) (by decide), hs4])
      (by rw [hs21_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs3_reg rS6 (by decide) (by decide), hs6])
      (by rw [hs21_reg rS10 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs3_reg rS10 (by decide) (by decide), hs10])
      (by rw [hs21_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs3_reg rS11 (by decide) (by decide), hs11])
      (by rw [hs21_reg rT3 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs3_reg rT3 (by decide) (by decide), ht3])
      hs21_t4 hs21_t5 (by rw [hs21_mem, hs3_ra_mem])
    refine hrun.conseq_post fun res s' hs' => ?_
    rcases hs' with ⟨hpc', hsp', hs6', hs10', he0', he1', hcap', hregs', hmem'⟩
    refine ⟨hpc', by rw [hsp', hsp1_eq], hs6', ?_, hs10', he0', he1', hcap', ?_, ?_⟩
    · intro hne0
      rw [hregs' rS7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide),
          hregs' rS8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
      exact hs21_s78 hne0
    · intro r hra' hsp' ht0' ht1' ht2' ht4' ht5' ha0' ha1' ha2' ha3' ha4' ha5' ha6' hs0' hs1' hs6' hs7' hs8' hs10'
      rw [hregs' r hra' hsp' ht0' ht1' ht4' ht5' ha0' ha1' ha2' ha3' ha4' ha5' ha6' hs0' hs1' hs6' hs10',
        hs21_reg r ht2' ht4' ht5' hs7' hs8', hs3_reg r hsp' ht1']
    · intro a ha
      rw [hmem' a ⟨ha.1, by simpa [sp1, hsp1_eq] using ha.2.1, ha.2.2⟩,
        hs21_mem, hs3_agree a (by simpa [sp1, hsp1_eq] using ha.2.1)]
  -- [3] BNE rT1, rZero, 36
  refine RunsP.step_alu hcode (k := 3) rfl hs3_pc (by omega) (by trivial) (by decide) rfl ?_
  set s4 := execInstrBr s3 (.BNE rT1 rZero (imm13 36))
  by_cases hj2 : j < 2
  · -- w = 7 (`j < 2`): BNE taken -> `[12]` (`wlg_w7`)
    have hs3_t1 : s3.getReg rT1 = 1#64 := by
      simp only [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rSp ≠ rT3 by decide),
        ht3, sext12_nat 2 (by decide), bv64_ult_iff j 2 (by dsimp [WOTS_LEN] at hj; omega) (by decide),
        hj2, decide_true, ↓reduceIte]; rfl
    have hs4_pc : s4.pc = BitVec.ofNat 64 (base + 4 * 12) := by
      simp only [s4, execInstrBr, hs3_t1, getReg_x0, show (1#64 != 0#64) = true by decide,
        ↓reduceIte, pc_setPC, hs3_pc]
      rw [bv64_add_sext13 (base + 4 * 3) 36 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs4_reg : ∀ r, s4.getReg r = s3.getReg r := fun r => by
      simp only [s4, execInstrBr, hs3_t1, getReg_x0, show (1#64 != 0#64) = true by decide,
        ↓reduceIte, MachineState.getReg_setPC]
    have hs4_mem : ∀ a, s4.getMem a = s3.getMem a := fun a => by
      simp only [s4, execInstrBr, hs3_t1, getReg_x0, show (1#64 != 0#64) = true by decide,
        ↓reduceIte, MachineState.getMem_setPC]
    have hmax7 : wotsMaxDigit j = 127 := by simp [wotsMaxDigit, hj2]
    by_cases hc0 : capPtr = 0
    · -- `[12]` ADDI t4=127, `[13]` BEQ taken -> `[20]` ADDI t5=0 -> `[21]` (3 steps ≤ 8)
      refine RunsP.conseq (s1 := (((45 + 11 * wotsMaxDigit j) + 1) + 1) + 1)
        (c1 := (((45 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit j) + 1) + 1) + 1)
        ?_ (fun _ _ h => h) (by omega) (by omega)
      refine RunsP.step_alu hcode (k := 12) rfl hs4_pc (by omega) trivial (by decide) rfl ?_
      set s13 := execInstrBr s4 (.ADDI rT4 rZero (imm12 127))
      have hs13_pc : s13.pc = BitVec.ofNat 64 (base + 4 * 13) := by
        simp only [s13, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul base 12 (by omega)]
      have hs13_s6 : s13.getReg rS6 = 0#64 := by
        simp only [s13, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rS6 by decide),
          hs4_reg, hs3_reg rS6 (by decide) (by decide), hs6, hc0]
      refine RunsP.step_alu hcode (k := 13) rfl hs13_pc (by omega) (by trivial) (by decide) rfl ?_
      set s20 := execInstrBr s13 (.BEQ rS6 rZero (imm13 28))
      have hs20_pc : s20.pc = BitVec.ofNat 64 (base + 4 * 20) := by
        simp only [s20, execInstrBr, hs13_s6, getReg_x0, show (0#64 == 0#64) = true by decide,
          ↓reduceIte, pc_setPC, hs13_pc]
        rw [bv64_add_sext13 (base + 4 * 13) 28 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      refine RunsP.step_alu hcode (k := 20) rfl hs20_pc (by omega) trivial (by decide) rfl ?_
      set s21 := execInstrBr s20 (.ADDI rT5 rZero (imm12 0))
      have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 21) := by
        simp only [s21, execInstrBr, hs20_pc, pc_setPC, bv64_add_4_mul base 20 (by omega)]
      have hs20_reg : ∀ r, r ≠ rT4 → s20.getReg r = s3.getReg r := fun r hr => by
        simp only [s20, execInstrBr, hs13_s6, getReg_x0, show (0#64 == 0#64) = true by decide,
          ↓reduceIte, MachineState.getReg_setPC]
        simp only [s13, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm, hs4_reg]
      refine hfinish s21 hs21_pc ?_ ?_ (fun h => absurd hc0 h) ?_ ?_
      · simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT5 ≠ rT4 by decide)]
        simp only [s20, execInstrBr, hs13_s6, getReg_x0, show (0#64 == 0#64) = true by decide,
          ↓reduceIte, MachineState.getReg_setPC]
        simp only [s13, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT4 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 127 (by decide), hmax7]
      · simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT5 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide), hc0, ↓reduceIte]
      · intro r _ ht4' ht5' _ _
        simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_ne_get ht5'.symm, hs20_reg r ht4']
      · intro a
        simp only [s21, s20, execInstrBr, hs13_s6, getReg_x0, show (0#64 == 0#64) = true by decide,
          ↓reduceIte, MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s13, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs4_mem]
    · -- `capPtr ≠ 0`, `[12..19]` (8 steps) -> `[21]`
      have hcap_lt : capPtr < 2 ^ 64 := by rcases hcap_disj with rfl | h <;> omega
      have heq0 : (BitVec.ofNat 64 capPtr == 0#64) = false := by
        rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv64_beq_iff capPtr 0 hcap_lt (by decide)]
        simp [hc0]
      rw [show 45 + 11 * wotsMaxDigit j + 8 =
            ((((((((45 + 11 * wotsMaxDigit j) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
          show 45 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit j + 8 =
            ((((((((45 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit j) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      refine RunsP.step_alu hcode (k := 12) rfl hs4_pc (by omega) trivial (by decide) rfl ?_
      set s13 := execInstrBr s4 (.ADDI rT4 rZero (imm12 127))
      have hs13_pc : s13.pc = BitVec.ofNat 64 (base + 4 * 13) := by
        simp only [s13, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul base 12 (by omega)]
      have hs13_s6 : s13.getReg rS6 = BitVec.ofNat 64 capPtr := by
        simp only [s13, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rS6 by decide),
          hs4_reg, hs3_reg rS6 (by decide) (by decide), hs6]
      refine RunsP.step_alu hcode (k := 13) rfl hs13_pc (by omega) (by trivial) (by decide) rfl ?_
      set s14 := execInstrBr s13 (.BEQ rS6 rZero (imm13 28))
      have hs14_pc : s14.pc = BitVec.ofNat 64 (base + 4 * 14) := by
        simp only [s14, execInstrBr, hs13_s6, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs13_pc, bv64_add_4_mul base 13 (by omega)]
      refine RunsP.step_alu hcode (k := 14) rfl hs14_pc (by omega) trivial (by decide) rfl ?_
      set s15 := execInstrBr s14 (.ANDI rT5 rS7 (imm12 127))
      have hs15_pc : s15.pc = BitVec.ofNat 64 (base + 4 * 15) := by
        simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul base 14 (by omega)]
      refine RunsP.step_alu hcode (k := 15) rfl hs15_pc (by omega) trivial (by decide) rfl ?_
      set s16 := execInstrBr s15 (.SRLI rS7 rS7 7#6)
      have hs16_pc : s16.pc = BitVec.ofNat 64 (base + 4 * 16) := by
        simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul base 15 (by omega)]
      refine RunsP.step_alu hcode (k := 16) rfl hs16_pc (by omega) trivial (by decide) rfl ?_
      set s17 := execInstrBr s16 (.SLLI rT2 rS8 57#6)
      have hs17_pc : s17.pc = BitVec.ofNat 64 (base + 4 * 17) := by
        simp only [s17, execInstrBr, hs16_pc, pc_setPC, bv64_add_4_mul base 16 (by omega)]
      refine RunsP.step_alu hcode (k := 17) rfl hs17_pc (by omega) trivial (by decide) rfl ?_
      set s18 := execInstrBr s17 (.OR rS7 rS7 rT2)
      have hs18_pc : s18.pc = BitVec.ofNat 64 (base + 4 * 18) := by
        simp only [s18, execInstrBr, hs17_pc, pc_setPC, bv64_add_4_mul base 17 (by omega)]
      refine RunsP.step_alu hcode (k := 18) rfl hs18_pc (by omega) trivial (by decide) rfl ?_
      set s19 := execInstrBr s18 (.SRLI rS8 rS8 7#6)
      have hs19_pc : s19.pc = BitVec.ofNat 64 (base + 4 * 19) := by
        simp only [s19, execInstrBr, hs18_pc, pc_setPC, bv64_add_4_mul base 18 (by omega)]
      refine RunsP.step_alu hcode (k := 19) rfl hs19_pc (by omega) (by trivial) (by decide) rfl ?_
      set s21 := execInstrBr s19 (.JAL rZero (imm21 8))
      have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 21) := by
        simp only [s21, execInstrBr, pc_setPC, hs19_pc]
        rw [bv64_add_sext21 (base + 4 * 19) 8 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs14_reg : ∀ r, r ≠ rT4 → s14.getReg r = s3.getReg r := fun r hr => by
        simp only [s14, execInstrBr, hs13_s6, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte,
          MachineState.getReg_setPC]
        simp only [s13, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm, hs4_reg]
      have hdig := wotsDigit_from_shift d j hj; rw [hmax7] at hdig
      have hsh := shift128_step (d >>> wotsBitOffset j) 7 (by decide) (by decide)
      have hd_sh : (d >>> wotsBitOffset j) >>> 7 = d >>> wotsBitOffset (j + 1) := by
        rw [wotsBitOffset_succ]; simp only [wotsWidth, hj2, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_ushiftRight, show wotsBitOffset j + (7 + i) = wotsBitOffset j + 7 + i by omega]
      refine hfinish s21 hs21_pc ?_ ?_ ?_ ?_ ?_
      · simp only [s21, s19, s18, s17, s16, s15, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rT4 by decide), reg_ne_get (show rS7 ≠ rT4 by decide),
          reg_ne_get (show rT2 ≠ rT4 by decide), reg_ne_get (show rT5 ≠ rT4 by decide)]
        simp only [s14, execInstrBr, hs13_s6, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte,
          MachineState.getReg_setPC]
        simp only [s13, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT4 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 127 (by decide), hmax7]
      · simp only [s21, s19, s18, s17, s16, s15, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rT5 by decide), reg_ne_get (show rS7 ≠ rT5 by decide),
          reg_ne_get (show rT2 ≠ rT5 by decide), reg_eq_get (show rT5 ≠ .x0 by decide),
          hs14_reg rS7 (by decide), hs3_reg rS7 (by decide) (by decide), hs7 hc0,
          sext12_nat 127 (by decide), hdig, hc0, ↓reduceIte]
      · intro _
        constructor
        · simp only [s21, s19, s18, s17, s16, s15, execInstrBr, setReg_x0, MachineState.getReg_setPC,
            reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
            reg_ne_get (show rT2 ≠ rS7 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
            reg_ne_get (show rS7 ≠ rS8 by decide), reg_ne_get (show rT5 ≠ rS7 by decide),
            reg_ne_get (show rT5 ≠ rS8 by decide), hs14_reg rS7 (by decide), hs14_reg rS8 (by decide),
            hs3_reg rS7 (by decide) (by decide), hs3_reg rS8 (by decide) (by decide),
            hs7 hc0, hs8 hc0, show (7#6 : BitVec 6).toNat = 7 by decide,
            show (57#6 : BitVec 6).toNat = 57 by decide]
          rw [show (57 : Nat) = 64 - 7 by decide, hsh.1, hd_sh]
        · simp only [s21, s19, s18, s17, s16, s15, execInstrBr, setReg_x0, MachineState.getReg_setPC,
            reg_eq_get (show rS8 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rS8 by decide),
            reg_ne_get (show rT2 ≠ rS8 by decide), reg_ne_get (show rT5 ≠ rS8 by decide),
            hs14_reg rS8 (by decide), hs3_reg rS8 (by decide) (by decide), hs8 hc0,
            show (7#6 : BitVec 6).toNat = 7 by decide, hsh.2, hd_sh]
      · intro r ht2' ht4' ht5' hs7' hs8'
        simp only [s21, s19, s18, s17, s16, s15, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get hs8'.symm, reg_ne_get hs7'.symm, reg_ne_get ht2'.symm, reg_ne_get ht5'.symm,
          hs14_reg r ht4']
      · intro a
        simp only [s21, s19, s18, s17, s16, s15, s14, execInstrBr, hs13_s6, getReg_x0, heq0,
          Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s13, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs4_mem]
  · -- w = 6 (`¬ j < 2`): BNE NOT taken -> `[4]`
    have hs3_t1 : s3.getReg rT1 = 0#64 := by
      simp only [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rSp ≠ rT3 by decide),
        ht3, sext12_nat 2 (by decide), bv64_ult_iff j 2 (by dsimp [WOTS_LEN] at hj; omega) (by decide),
        hj2, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    have hs4_pc : s4.pc = BitVec.ofNat 64 (base + 4 * 4) := by
      simp only [s4, execInstrBr, hs3_t1, getReg_x0, show (0#64 != 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte, pc_setPC, hs3_pc, bv64_add_4_mul base 3 (by omega)]
    have hs4_reg : ∀ r, s4.getReg r = s3.getReg r := fun r => by
      simp only [s4, execInstrBr, hs3_t1, getReg_x0, show (0#64 != 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
    have hs4_mem : ∀ a, s4.getMem a = s3.getMem a := fun a => by
      simp only [s4, execInstrBr, hs3_t1, getReg_x0, show (0#64 != 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
    have hmax6 : wotsMaxDigit j = 63 := by simp [wotsMaxDigit, hj2]
    by_cases hc0 : capPtr = 0
    · -- `[4]` ADDI t4=63, `[5]` BEQ taken -> `[20]` ADDI t5=0 -> `[21]` (3 steps ≤ 8)
      refine RunsP.conseq (s1 := (((45 + 11 * wotsMaxDigit j) + 1) + 1) + 1)
        (c1 := (((45 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit j) + 1) + 1) + 1)
        ?_ (fun _ _ h => h) (by omega) (by omega)
      refine RunsP.step_alu hcode (k := 4) rfl hs4_pc (by omega) trivial (by decide) rfl ?_
      set s5 := execInstrBr s4 (.ADDI rT4 rZero (imm12 63))
      have hs5_pc : s5.pc = BitVec.ofNat 64 (base + 4 * 5) := by
        simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul base 4 (by omega)]
      have hs5_s6 : s5.getReg rS6 = 0#64 := by
        simp only [s5, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rS6 by decide),
          hs4_reg, hs3_reg rS6 (by decide) (by decide), hs6, hc0]
      refine RunsP.step_alu hcode (k := 5) rfl hs5_pc (by omega) (by trivial) (by decide) rfl ?_
      set s20 := execInstrBr s5 (.BEQ rS6 rZero (imm13 60))
      have hs20_pc : s20.pc = BitVec.ofNat 64 (base + 4 * 20) := by
        simp only [s20, execInstrBr, hs5_s6, getReg_x0, show (0#64 == 0#64) = true by decide,
          ↓reduceIte, pc_setPC, hs5_pc]
        rw [bv64_add_sext13 (base + 4 * 5) 60 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      refine RunsP.step_alu hcode (k := 20) rfl hs20_pc (by omega) trivial (by decide) rfl ?_
      set s21 := execInstrBr s20 (.ADDI rT5 rZero (imm12 0))
      have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 21) := by
        simp only [s21, execInstrBr, hs20_pc, pc_setPC, bv64_add_4_mul base 20 (by omega)]
      have hs20_reg : ∀ r, r ≠ rT4 → s20.getReg r = s3.getReg r := fun r hr => by
        simp only [s20, execInstrBr, hs5_s6, getReg_x0, show (0#64 == 0#64) = true by decide,
          ↓reduceIte, MachineState.getReg_setPC]
        simp only [s5, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm, hs4_reg]
      refine hfinish s21 hs21_pc ?_ ?_ (fun h => absurd hc0 h) ?_ ?_
      · simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT5 ≠ rT4 by decide)]
        simp only [s20, execInstrBr, hs5_s6, getReg_x0, show (0#64 == 0#64) = true by decide,
          ↓reduceIte, MachineState.getReg_setPC]
        simp only [s5, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT4 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 63 (by decide), hmax6]
      · simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT5 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide), hc0, ↓reduceIte]
      · intro r _ ht4' ht5' _ _
        simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_ne_get ht5'.symm, hs20_reg r ht4']
      · intro a
        simp only [s21, s20, execInstrBr, hs5_s6, getReg_x0, show (0#64 == 0#64) = true by decide,
          ↓reduceIte, MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s5, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs4_mem]
    · -- `capPtr ≠ 0`, `[4..11]` (8 steps) -> `[21]`
      have hcap_lt : capPtr < 2 ^ 64 := by rcases hcap_disj with rfl | h <;> omega
      have heq0 : (BitVec.ofNat 64 capPtr == 0#64) = false := by
        rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv64_beq_iff capPtr 0 hcap_lt (by decide)]
        simp [hc0]
      rw [show 45 + 11 * wotsMaxDigit j + 8 =
            ((((((((45 + 11 * wotsMaxDigit j) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
          show 45 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit j + 8 =
            ((((((((45 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit j) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      refine RunsP.step_alu hcode (k := 4) rfl hs4_pc (by omega) trivial (by decide) rfl ?_
      set s5 := execInstrBr s4 (.ADDI rT4 rZero (imm12 63))
      have hs5_pc : s5.pc = BitVec.ofNat 64 (base + 4 * 5) := by
        simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul base 4 (by omega)]
      have hs5_s6 : s5.getReg rS6 = BitVec.ofNat 64 capPtr := by
        simp only [s5, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rS6 by decide),
          hs4_reg, hs3_reg rS6 (by decide) (by decide), hs6]
      refine RunsP.step_alu hcode (k := 5) rfl hs5_pc (by omega) (by trivial) (by decide) rfl ?_
      set s6 := execInstrBr s5 (.BEQ rS6 rZero (imm13 60))
      have hs6_pc : s6.pc = BitVec.ofNat 64 (base + 4 * 6) := by
        simp only [s6, execInstrBr, hs5_s6, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs5_pc, bv64_add_4_mul base 5 (by omega)]
      refine RunsP.step_alu hcode (k := 6) rfl hs6_pc (by omega) trivial (by decide) rfl ?_
      set s7 := execInstrBr s6 (.ANDI rT5 rS7 (imm12 63))
      have hs7_pc : s7.pc = BitVec.ofNat 64 (base + 4 * 7) := by
        simp only [s7, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul base 6 (by omega)]
      refine RunsP.step_alu hcode (k := 7) rfl hs7_pc (by omega) trivial (by decide) rfl ?_
      set s8 := execInstrBr s7 (.SRLI rS7 rS7 6#6)
      have hs8_pc : s8.pc = BitVec.ofNat 64 (base + 4 * 8) := by
        simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul base 7 (by omega)]
      refine RunsP.step_alu hcode (k := 8) rfl hs8_pc (by omega) trivial (by decide) rfl ?_
      set s9 := execInstrBr s8 (.SLLI rT2 rS8 58#6)
      have hs9_pc : s9.pc = BitVec.ofNat 64 (base + 4 * 9) := by
        simp only [s9, execInstrBr, hs8_pc, pc_setPC, bv64_add_4_mul base 8 (by omega)]
      refine RunsP.step_alu hcode (k := 9) rfl hs9_pc (by omega) trivial (by decide) rfl ?_
      set s10 := execInstrBr s9 (.OR rS7 rS7 rT2)
      have hs10_pc : s10.pc = BitVec.ofNat 64 (base + 4 * 10) := by
        simp only [s10, execInstrBr, hs9_pc, pc_setPC, bv64_add_4_mul base 9 (by omega)]
      refine RunsP.step_alu hcode (k := 10) rfl hs10_pc (by omega) trivial (by decide) rfl ?_
      set s11 := execInstrBr s10 (.SRLI rS8 rS8 6#6)
      have hs11_pc : s11.pc = BitVec.ofNat 64 (base + 4 * 11) := by
        simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul base 10 (by omega)]
      refine RunsP.step_alu hcode (k := 11) rfl hs11_pc (by omega) (by trivial) (by decide) rfl ?_
      set s21 := execInstrBr s11 (.JAL rZero (imm21 40))
      have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 21) := by
        simp only [s21, execInstrBr, pc_setPC, hs11_pc]
        rw [bv64_add_sext21 (base + 4 * 11) 40 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs6_reg : ∀ r, r ≠ rT4 → s6.getReg r = s3.getReg r := fun r hr => by
        simp only [s6, execInstrBr, hs5_s6, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte,
          MachineState.getReg_setPC]
        simp only [s5, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm, hs4_reg]
      have hdig := wotsDigit_from_shift d j hj; rw [hmax6] at hdig
      have hsh := shift128_step (d >>> wotsBitOffset j) 6 (by decide) (by decide)
      have hd_sh : (d >>> wotsBitOffset j) >>> 6 = d >>> wotsBitOffset (j + 1) := by
        rw [wotsBitOffset_succ]; simp only [wotsWidth, hj2, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_ushiftRight, show wotsBitOffset j + (6 + i) = wotsBitOffset j + 6 + i by omega]
      refine hfinish s21 hs21_pc ?_ ?_ ?_ ?_ ?_
      · simp only [s21, s11, s10, s9, s8, s7, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rT4 by decide), reg_ne_get (show rS7 ≠ rT4 by decide),
          reg_ne_get (show rT2 ≠ rT4 by decide), reg_ne_get (show rT5 ≠ rT4 by decide)]
        simp only [s6, execInstrBr, hs5_s6, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte,
          MachineState.getReg_setPC]
        simp only [s5, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT4 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 63 (by decide), hmax6]
      · simp only [s21, s11, s10, s9, s8, s7, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rT5 by decide), reg_ne_get (show rS7 ≠ rT5 by decide),
          reg_ne_get (show rT2 ≠ rT5 by decide), reg_eq_get (show rT5 ≠ .x0 by decide),
          hs6_reg rS7 (by decide), hs3_reg rS7 (by decide) (by decide), hs7 hc0,
          sext12_nat 63 (by decide), hdig, hc0, ↓reduceIte]
      · intro _
        constructor
        · simp only [s21, s11, s10, s9, s8, s7, execInstrBr, setReg_x0, MachineState.getReg_setPC,
            reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
            reg_ne_get (show rT2 ≠ rS7 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
            reg_ne_get (show rS7 ≠ rS8 by decide), reg_ne_get (show rT5 ≠ rS7 by decide),
            reg_ne_get (show rT5 ≠ rS8 by decide), hs6_reg rS7 (by decide), hs6_reg rS8 (by decide),
            hs3_reg rS7 (by decide) (by decide), hs3_reg rS8 (by decide) (by decide),
            hs7 hc0, hs8 hc0, show (6#6 : BitVec 6).toNat = 6 by decide,
            show (58#6 : BitVec 6).toNat = 58 by decide]
          rw [show (58 : Nat) = 64 - 6 by decide, hsh.1, hd_sh]
        · simp only [s21, s11, s10, s9, s8, s7, execInstrBr, setReg_x0, MachineState.getReg_setPC,
            reg_eq_get (show rS8 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rS8 by decide),
            reg_ne_get (show rT2 ≠ rS8 by decide), reg_ne_get (show rT5 ≠ rS8 by decide),
            hs6_reg rS8 (by decide), hs3_reg rS8 (by decide) (by decide), hs8 hc0,
            show (6#6 : BitVec 6).toNat = 6 by decide, hsh.2, hd_sh]
      · intro r ht2' ht4' ht5' hs7' hs8'
        simp only [s21, s11, s10, s9, s8, s7, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get hs8'.symm, reg_ne_get hs7'.symm, reg_ne_get ht2'.symm, reg_ne_get ht5'.symm,
          hs6_reg r ht4']
      · intro a
        simp only [s21, s11, s10, s9, s8, s7, s6, execInstrBr, hs5_s6, getReg_x0, heq0,
          Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s5, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs4_mem]

/-! ### 2. `wlgMain` (72 instructions) and `subWotsLeafGen` (116 instructions) -/

def wlgMain (offHash1 : Int) : List Instr :=
  [ .ADDI rSp rSp (imm12 (-56)),                  -- [0]
    .SD rSp rRa (imm12 0),                        -- [1]
    .SD rSp rS6 (imm12 8),                        -- [2]
    .SD rSp rS7 (imm12 16),                       -- [3]
    .SD rSp rS8 (imm12 24),                       -- [4]
    .SD rSp rS9 (imm12 32),                       -- [5]
    .SD rSp rS10 (imm12 40),                      -- [6]
    .SD rSp rS11 (imm12 48),                      -- [7]
    .ADDI rS9 rZero (imm12 0),                    -- [8] p = 0
    .ADDI rS10 rGp (imm12 1040),                  -- [9] QBUF6 + 0x10 = 0x2410
    .SLLI rS11 rS3 8#6,                           -- [10]
    .SLLI rT1 rS5 16#6,                           -- [11]
    .OR rS11 rS11 rT1,                            -- [12] base_ll
    -- wlg_pair_loop [13]:
    .ORI rT1 rS11 (imm12 2),                      -- [13]
    .SLLI rT2 rS9 32#6,                           -- [14]
    .OR rT1 rT1 rT2,                              -- [15]
    .SD rGp rT1 (imm12 0),                        -- [16]
    .SD rGp rS4 (imm12 8),                        -- [17]
    .LD rT1 rZero (imm12 0),                      -- [18]
    .SD rGp rT1 (imm12 16),                       -- [19]
    .LD rT1 rZero (imm12 8),                      -- [20]
    .SD rGp rT1 (imm12 24),                       -- [21]
    .LD rT1 rZero (imm12 16),                     -- [22]
    .SD rGp rT1 (imm12 32),                       -- [23]
    .LD rT1 rZero (imm12 24),                     -- [24]
    .SD rGp rT1 (imm12 40),                       -- [25]
    .SD rGp rZero (imm12 48),                     -- [26]
    .SD rGp rZero (imm12 56),                     -- [27]
    .JAL rRa (imm21 (offHash1 - 112)),            -- [28] -> sub_hash1
    .ADDI rSp rSp (imm12 (-16)),                  -- [29]
    .LD rT1 rGp (imm12 80),                       -- [30]
    .SD rSp rT1 (imm12 0),                        -- [31]
    .LD rT1 rGp (imm12 88),                       -- [32]
    .SD rSp rT1 (imm12 8),                        -- [33]
    .LD rS0 rGp (imm12 64),                       -- [34]
    .LD rS1 rGp (imm12 72),                       -- [35]
    .SLLI rT3 rS9 1#6,                            -- [36] j0 = 2*p
    .JAL rRa (imm21 140),                         -- [37] -> wlg_do_one [72]
    .ADDI rT1 rZero (imm12 10),                   -- [38]
    .BEQ rS9 rT1 (imm13 24),                      -- [39] -> wlg_skip_j1 [45]
    .LD rS0 rSp (imm12 0),                        -- [40]
    .LD rS1 rSp (imm12 8),                        -- [41]
    .SLLI rT3 rS9 1#6,                            -- [42]
    .ADDI rT3 rT3 (imm12 1),                      -- [43] j1 = 2*p + 1
    .JAL rRa (imm21 112),                         -- [44] -> wlg_do_one [72]
    -- wlg_skip_j1 [45]:
    .ADDI rSp rSp (imm12 16),                     -- [45]
    .ADDI rS9 rS9 (imm12 1),                      -- [46]
    .ADDI rT1 rZero (imm12 11),                   -- [47]
    .BNE rS9 rT1 (imm13 (-140)),                  -- [48] -> wlg_pair_loop [13]
    -- Compress QBUF6 (dom 10, 384 bytes = 6 blocks):
    .ORI rT1 rS11 (imm12 10),                     -- [49]
    .SD rGp rT1 (imm12 1024),                     -- [50]
    .SD rGp rS4 (imm12 1032),                     -- [51]
    .SD rGp rZero (imm12 1376),                   -- [52]
    .SD rGp rZero (imm12 1384),                   -- [53]
    .SD rGp rZero (imm12 1392),                   -- [54]
    .SD rGp rZero (imm12 1400),                   -- [55]
    .ADDI rT0 rZero (imm12 0),                    -- [56]
    .ADDI rA0 rGp (imm12 1024),                   -- [57]
    .ADDI rA1 rZero (imm12 384),                  -- [58]
    .ADDI rA2 rGp (imm12 64),                     -- [59]
    .ECALL,                                       -- [60]
    .LD rS0 rGp (imm12 64),                       -- [61]
    .LD rS1 rGp (imm12 72),                       -- [62]
    .LD rRa rSp (imm12 0),                        -- [63]
    .LD rS6 rSp (imm12 8),                        -- [64]
    .LD rS7 rSp (imm12 16),                       -- [65]
    .LD rS8 rSp (imm12 24),                       -- [66]
    .LD rS9 rSp (imm12 32),                       -- [67]
    .LD rS10 rSp (imm12 40),                      -- [68]
    .LD rS11 rSp (imm12 48),                      -- [69]
    .ADDI rSp rSp (imm12 56),                     -- [70]
    .JALR rZero rRa (imm12 0) ]                   -- [71]

/-- Complete `subWotsLeafGen` (116 instructions = `wlgMain` 72 ++ `wlgDoOne` 44). -/
def subWotsLeafGen (offHash1 offWotsChain : Int) : List Instr :=
  wlgMain offHash1 ++ wlgDoOne (offWotsChain - 288)

def WLG_PAIR_STEPS : Nat := 16 + 6 + 9 + (57 + 11 * 127) + 7 + (57 + 11 * 127) + 4
def WLG_PAIR_CYCS  : Nat :=
  16 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 9 + (57 + (10 + ORACLE_QUERY_RISCV_CYCLES) * 127) +
  7 + (57 + (10 + ORACLE_QUERY_RISCV_CYCLES) * 127) + 4

def WLG_MAX_STEPS : Nat := 13 + 11 * WLG_PAIR_STEPS + 23
def WLG_MAX_CYCS  : Nat := 13 + 11 * WLG_PAIR_CYCS + 22 + 6 * ORACLE_QUERY_RISCV_CYCLES

set_option maxHeartbeats 800000 in
/-- Pair loop of `subWotsLeafGen` (`[13]..[48]`), matching `Spec.wotsLeafPairs`. -/
private theorem wlg_pair_loop_runs {img : Image}
    {base baseH1 baseWC layer tree leaf sp1 capBase : Nat}
    {offHash1 offWotsChain : Int} {sk : SecretKey} {d : Node}
    (hcodeM : CodeAt img base (wlgMain offHash1))
    (hcodeD : CodeAt img (base + 288) (wlgDoOne (offWotsChain - 288)))
    (hcodeH1 : CodeAt img baseH1 subHash1)
    (hcodeWC : CodeAt img baseWC subWotsChain)
    (hbase : base + 464 < 2 ^ 64) (hbaseH1 : baseH1 + 24 < 2 ^ 64) (hbaseWC : baseWC + 88 < 2 ^ 64)
    (hoffH1 : ((base : Int) + offHash1) = (baseH1 : Int))
    (hoffH1_bd : -(2 ^ 20 : Int) ≤ offHash1 - 112 ∧ offHash1 - 112 < 2 ^ 20)
    (hoffWC : ((base : Int) + offWotsChain) = (baseWC : Int))
    (hoffWC_bd1 : -(2 ^ 20 : Int) ≤ offWotsChain - 288 - 116 ∧ offWotsChain - 288 - 116 < 2 ^ 20)
    (hoffWC_bd2 : -(2 ^ 20 : Int) ≤ offWotsChain - 288 - 148 ∧ offWotsChain - 288 - 148 < 2 ^ 20)
    (hbase_al : base % 2 = 0)
    (hl : layer < 256) (hleaf : leaf < 65536) (htree : tree < 2 ^ 64)
    (hsp_al : sp1 % 8 = 0) (hsp_lo : 0x30000 + 40 ≤ sp1) (hsp_hi : sp1 + 56 ≤ MEMORY_BYTES)
    (hcap_al : capBase % 8 = 0) (hcap_disj : capBase = 0 ∨ (32 ≤ capBase ∧ capBase + 336 ≤ 0x2000)) :
    ∀ (rem p : Nat) (hrem : 0 < rem) (hsum : p + rem = 11)
      (ends caps : Fin WOTS_LEN → Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (base + 4 * 13) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rSp = BitVec.ofNat 64 sp1 →
      s.getReg rS4 = BitVec.ofNat 64 tree →
      s.getReg rS6 = BitVec.ofNat 64 (if capBase = 0 then 0 else capBase + 16 * (2 * p)) →
      (capBase ≠ 0 →
        s.getReg rS7 = nodeLo (d >>> wotsBitOffset (2 * p)) ∧
        s.getReg rS8 = nodeHi (d >>> wotsBitOffset (2 * p))) →
      s.getReg rS9 = BitVec.ofNat 64 p →
      s.getReg rS10 = BitVec.ofNat 64 (0x2410 + 16 * (2 * p)) →
      s.getReg rS11 = ((BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)) →
      s.getMem 0x0#64 = wordOf256 sk 0 →
      s.getMem 0x8#64 = wordOf256 sk 1 →
      s.getMem 0x10#64 = wordOf256 sk 2 →
      s.getMem 0x18#64 = wordOf256 sk 3 →
      (∀ j : Fin WOTS_LEN, j.val < 2 * p →
        s.getMem (BitVec.ofNat 64 (0x2410 + 16 * j.val)) = nodeLo (ends j) ∧
        s.getMem (BitVec.ofNat 64 (0x2410 + 16 * j.val + 8)) = nodeHi (ends j)) →
      (capBase ≠ 0 → ∀ j : Fin WOTS_LEN, j.val < 2 * p →
        s.getMem (BitVec.ofNat 64 (capBase + 16 * j.val)) = nodeLo (caps j) ∧
        s.getMem (BitVec.ofNat 64 (capBase + 16 * j.val + 8)) = nodeHi (caps j)) →
      RunsP img s
        (wotsLeafPairs layer tree leaf sk
          (if capBase = 0 then fun _ => 0 else fun j => wotsDigit d j.val) rem p ends caps)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 (base + 4 * 49) ∧
          s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
          s'.getReg rSp = BitVec.ofNat 64 sp1 ∧
          s'.getReg rS4 = BitVec.ofNat 64 tree ∧
          s'.getReg rS11 = ((BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)) ∧
          (∀ j : Fin WOTS_LEN,
            s'.getMem (BitVec.ofNat 64 (0x2410 + 16 * j.val)) = nodeLo (res.1 j) ∧
            s'.getMem (BitVec.ofNat 64 (0x2410 + 16 * j.val + 8)) = nodeHi (res.1 j)) ∧
          (capBase ≠ 0 → ∀ j : Fin WOTS_LEN,
            s'.getMem (BitVec.ofNat 64 (capBase + 16 * j.val)) = nodeLo (res.2 j) ∧
            s'.getMem (BitVec.ofNat 64 (capBase + 16 * j.val + 8)) = nodeHi (res.2 j)) ∧
          (∀ r, r = rS3 ∨ r = rS5 → s'.getReg r = s.getReg r) ∧
          MemAgree (fun a => OutsideScratch a ∧ Outside 0x2400 0x2580 a ∧
              Outside (sp1 - 40) sp1 a ∧ (capBase = 0 ∨ Outside capBase (capBase + 336) a)) s s')
        (rem * WLG_PAIR_STEPS) (rem * WLG_PAIR_CYCS) := by
  intro rem
  induction rem with
  | zero => intro _ h; omega
  | succ k ih =>
    intro p _ hsum ends caps s hpc hgp hsp hs4 hs6 hs78 hs9 hs10 hs11
      hsk0 hsk1 hsk2 hsk3 hends hcaps
    have hp11 : p < 11 := by omega
    have hj0 : 2 * p < WOTS_LEN := by dsimp [WOTS_LEN]; omega
    have hsp1_lt : sp1 + 56 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hsp_hi; omega
    have hcap_lt : capBase + 336 < 2 ^ 64 := by rcases hcap_disj with rfl | h <;> omega
    have hbd_q : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2008 + 8 ≤ MEMORY_BYTES ∧
        0x2010 + 8 ≤ MEMORY_BYTES ∧ 0x2018 + 8 ≤ MEMORY_BYTES ∧
        0x2020 + 8 ≤ MEMORY_BYTES ∧ 0x2028 + 8 ≤ MEMORY_BYTES ∧
        0x2030 + 8 ≤ MEMORY_BYTES ∧ 0x2038 + 8 ≤ MEMORY_BYTES ∧
        0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES ∧
        0x2050 + 8 ≤ MEMORY_BYTES ∧ 0x2058 + 8 ≤ MEMORY_BYTES ∧
        0 + 8 ≤ MEMORY_BYTES ∧ 8 + 8 ≤ MEMORY_BYTES ∧
        16 + 8 ≤ MEMORY_BYTES ∧ 24 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
    -- Unfold 1 step of `wotsLeafPairs`:
    set capFn : Fin WOTS_LEN → Nat := if capBase = 0 then fun _ => 0 else fun j => wotsDigit d j.val
    have hcap_j0 : capFn ⟨2 * p, hj0⟩ = if capBase = 0 then 0 else wotsDigit d (2 * p) := by
      dsimp [capFn]; split_ifs <;> rfl
    have hstep_split : (k + 1) * WLG_PAIR_STEPS =
        ((((((((((((((((6 + (WLG_PAIR_STEPS - 22 + k * WLG_PAIR_STEPS)) + 1) + 1) + 1) + 1) + 1) + 1) +
          1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
      dsimp [WLG_PAIR_STEPS]; omega
    have hcyc_split : (k + 1) * WLG_PAIR_CYCS =
        (((((((((((((((((5 + ORACLE_QUERY_RISCV_CYCLES) +
          (WLG_PAIR_CYCS - (21 + ORACLE_QUERY_RISCV_CYCLES) + k * WLG_PAIR_CYCS)) + 1) + 1) + 1) +
          1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
      dsimp [WLG_PAIR_CYCS, ORACLE_QUERY_RISCV_CYCLES]; omega
    rw [hstep_split, hcyc_split]
    -- [13..28] Fill QBUF1 with `qPrfWots layer tree leaf p sk` and JAL sub_hash1!
    refine RunsP.step_alu hcodeM (k := 13) rfl hpc (by omega) trivial (by decide) rfl ?_
    set s14 := execInstrBr s (.ORI rT1 rS11 (imm12 2))
    have hs14_pc : s14.pc = BitVec.ofNat 64 (base + 4 * 14) := by
      simp only [s14, execInstrBr, hpc, pc_setPC, bv64_add_4_mul base 13 (by omega)]
    refine RunsP.step_alu hcodeM (k := 14) rfl hs14_pc (by omega) trivial (by decide) rfl ?_
    set s15 := execInstrBr s14 (.SLLI rT2 rS9 32#6)
    have hs15_pc : s15.pc = BitVec.ofNat 64 (base + 4 * 15) := by
      simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul base 14 (by omega)]
    refine RunsP.step_alu hcodeM (k := 15) rfl hs15_pc (by omega) trivial (by decide) rfl ?_
    set s16 := execInstrBr s15 (.OR rT1 rT1 rT2)
    have hs16_pc : s16.pc = BitVec.ofNat 64 (base + 4 * 16) := by
      simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul base 15 (by omega)]
    have hs16_t1 : s16.getReg rT1 = hdr0 2 layer leaf p := by
      simp only [s16, s15, s14, execInstrBr, MachineState.getReg_setPC,
        reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rT2 ≠ rT1 by decide),
        reg_eq_get (show rT2 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rS9 by decide),
        hs11, hs9, sext12_nat 2 (by decide), show (32#6 : BitVec 6).toNat = 32 by decide]
      exact hdr0_ll_or 2 layer leaf p (by decide) hl hleaf (by omega)
    have hs16_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → s16.getReg r = s.getReg r := fun r h1 h2 => by
      simp only [s16, s15, s14, execInstrBr, MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h2.symm]
    have hs16_mem : ∀ a, s16.getMem a = s.getMem a := fun a => by
      simp only [s16, s15, s14, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- [16..27] SD QBUF1[0..7]
    refine RunsP.step_sd hcodeM (k := 16) rfl hs16_pc (by omega)
      (by rw [hs16_reg rGp (by decide) (by decide), hgp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)])
      (by decide) hbd_q.1 ?_
    set s17 := (s16.setMem 0x2000#64 (s16.getReg rT1)).setPC (s16.pc + 4)
    have hs17_pc : s17.pc = BitVec.ofNat 64 (base + 4 * 17) := by
      simp only [s17, hs16_pc, pc_setPC, bv64_add_4_mul base 16 (by omega)]
    refine RunsP.step_sd hcodeM (k := 17) rfl hs17_pc (by omega)
      (by simp only [s17, MachineState.getReg_setPC, getReg_setMem, hs16_reg rGp (by decide) (by decide), hgp,
            sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)])
      (by decide) hbd_q.2.1 ?_
    set s18 := (s17.setMem 0x2008#64 (s17.getReg rS4)).setPC (s17.pc + 4)
    have hs18_pc : s18.pc = BitVec.ofNat 64 (base + 4 * 18) := by
      simp only [s18, hs17_pc, pc_setPC, bv64_add_4_mul base 17 (by omega)]
    refine RunsP.step_ld hcodeM (k := 18) rfl hs18_pc (by omega)
      (by simp only [getReg_x0, bv64_zero_imm12 0 (by decide)]) (by decide) hbd_q.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s19 := (s18.setReg rT1 (s18.getMem 0#64)).setPC (s18.pc + 4)
    have hs19_pc : s19.pc = BitVec.ofNat 64 (base + 4 * 19) := by
      simp only [s19, hs18_pc, pc_setPC, bv64_add_4_mul base 18 (by omega)]
    refine RunsP.step_sd hcodeM (k := 19) rfl hs19_pc (by omega)
      (by simp only [s19, s18, s17, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
            hs16_reg rGp (by decide) (by decide), hgp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)])
      (by decide) hbd_q.2.2.1 ?_
    set s20 := (s19.setMem 0x2010#64 (s19.getReg rT1)).setPC (s19.pc + 4)
    have hs20_pc : s20.pc = BitVec.ofNat 64 (base + 4 * 20) := by
      simp only [s20, hs19_pc, pc_setPC, bv64_add_4_mul base 19 (by omega)]
    refine RunsP.step_ld hcodeM (k := 20) rfl hs20_pc (by omega)
      (by simp only [getReg_x0, bv64_zero_imm12 8 (by decide)]) (by decide) hbd_q.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s21 := (s20.setReg rT1 (s20.getMem 8#64)).setPC (s20.pc + 4)
    have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 21) := by
      simp only [s21, hs20_pc, pc_setPC, bv64_add_4_mul base 20 (by omega)]
    refine RunsP.step_sd hcodeM (k := 21) rfl hs21_pc (by omega)
      (by simp only [s21, s20, s19, s18, s17, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
            hs16_reg rGp (by decide) (by decide), hgp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)])
      (by decide) hbd_q.2.2.2.1 ?_
    set s22 := (s21.setMem 0x2018#64 (s21.getReg rT1)).setPC (s21.pc + 4)
    have hs22_pc : s22.pc = BitVec.ofNat 64 (base + 4 * 22) := by
      simp only [s22, hs21_pc, pc_setPC, bv64_add_4_mul base 21 (by omega)]
    refine RunsP.step_ld hcodeM (k := 22) rfl hs22_pc (by omega)
      (by simp only [getReg_x0, bv64_zero_imm12 16 (by decide)]) (by decide) hbd_q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s23 := (s22.setReg rT1 (s22.getMem 16#64)).setPC (s22.pc + 4)
    have hs23_pc : s23.pc = BitVec.ofNat 64 (base + 4 * 23) := by
      simp only [s23, hs22_pc, pc_setPC, bv64_add_4_mul base 22 (by omega)]
    refine RunsP.step_sd hcodeM (k := 23) rfl hs23_pc (by omega)
      (by simp only [s23, s22, s21, s20, s19, s18, s17, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rGp by decide), hs16_reg rGp (by decide) (by decide), hgp,
            sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)])
      (by decide) hbd_q.2.2.2.2.1 ?_
    set s24 := (s23.setMem 0x2020#64 (s23.getReg rT1)).setPC (s23.pc + 4)
    have hs24_pc : s24.pc = BitVec.ofNat 64 (base + 4 * 24) := by
      simp only [s24, hs23_pc, pc_setPC, bv64_add_4_mul base 23 (by omega)]
    refine RunsP.step_ld hcodeM (k := 24) rfl hs24_pc (by omega)
      (by simp only [getReg_x0, bv64_zero_imm12 24 (by decide)]) (by decide) hbd_q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
    set s25 := (s24.setReg rT1 (s24.getMem 24#64)).setPC (s24.pc + 4)
    have hs25_pc : s25.pc = BitVec.ofNat 64 (base + 4 * 25) := by
      simp only [s25, hs24_pc, pc_setPC, bv64_add_4_mul base 24 (by omega)]
    refine RunsP.step_sd hcodeM (k := 25) rfl hs25_pc (by omega)
      (by simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rGp by decide), hs16_reg rGp (by decide) (by decide), hgp,
            sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)])
      (by decide) hbd_q.2.2.2.2.2.1 ?_
    set s26 := (s25.setMem 0x2028#64 (s25.getReg rT1)).setPC (s25.pc + 4)
    have hs26_pc : s26.pc = BitVec.ofNat 64 (base + 4 * 26) := by
      simp only [s26, hs25_pc, pc_setPC, bv64_add_4_mul base 25 (by omega)]
    refine RunsP.step_sd hcodeM (k := 26) rfl hs26_pc (by omega)
      (by simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rGp by decide), hs16_reg rGp (by decide) (by decide), hgp,
            sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)])
      (by decide) hbd_q.2.2.2.2.2.2.1 ?_
    set s27 := (s26.setMem 0x2030#64 (s26.getReg rZero)).setPC (s26.pc + 4)
    have hs27_pc : s27.pc = BitVec.ofNat 64 (base + 4 * 27) := by
      simp only [s27, hs26_pc, pc_setPC, bv64_add_4_mul base 26 (by omega)]
    refine RunsP.step_sd hcodeM (k := 27) rfl hs27_pc (by omega)
      (by simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rGp by decide), hs16_reg rGp (by decide) (by decide), hgp,
            sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)])
      (by decide) hbd_q.2.2.2.2.2.2.2.1 ?_
    set s28 := (s27.setMem 0x2038#64 (s27.getReg rZero)).setPC (s27.pc + 4)
    have hs28_pc : s28.pc = BitVec.ofNat 64 (base + 4 * 28) := by
      simp only [s28, hs27_pc, pc_setPC, bv64_add_4_mul base 27 (by omega)]
    -- [28] JAL rRa, sub_hash1
    refine RunsP.step_alu hcodeM (k := 28) rfl hs28_pc (by omega)
      (supported_of_codeAt hcodeM (k := 28) rfl) (by intro h; cases h) rfl ?_
    set s29 := execInstrBr s28 (.JAL rRa (imm21 (offHash1 - 112)))
    have hs29_pc : s29.pc = BitVec.ofNat 64 baseH1 := by
      simp only [s29, execInstrBr, pc_setPC, hs28_pc]
      rw [bv64_add_sext21 (base + 4 * 28) (offHash1 - 112) (by omega) hoffH1_bd.1 hoffH1_bd.2 (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs29_ra : s29.getReg rRa = BitVec.ofNat 64 (base + 4 * 29) := by
      simp only [s29, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
        hs28_pc, bv64_add_4_mul base 28 (by omega)]
    have hs29_reg : ∀ r, r ≠ rRa → r ≠ rT1 → r ≠ rT2 → s29.getReg r = s.getReg r := fun r hra' h1 h2 => by
      simp only [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, execInstrBr,
        MachineState.getReg_setPC, getReg_setMem, reg_ne_get hra'.symm, reg_ne_get h1.symm, hs16_reg r h1 h2]
    have hs29_agree : MemAgree OutsideScratch s s29 := by
      intro a ha
      have hne : ∀ m, ¬ OutsideScratch m → m < 2 ^ 64 → a ≠ BitVec.ofNat 64 m := by
        intro m hm hlt heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact hm (this ▸ ha)
      simp only [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (hne 0x2038 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2030 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2028 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2020 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2018 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2010 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2008 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2000 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        hs16_mem]
    have hs29_q : query1 (s29.getMem 0x2000#64) (s29.getMem 0x2008#64) (s29.getMem 0x2010#64)
        (s29.getMem 0x2018#64) (s29.getMem 0x2020#64) (s29.getMem 0x2028#64)
        (s29.getMem 0x2030#64) (s29.getMem 0x2038#64) = qPrfWots layer tree leaf p sk := by
      have hm0 : s29.getMem 0x2000#64 = hdr0 2 layer leaf p := by
        simp only [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_eq, hs16_t1]
      have hm1 : s29.getMem 0x2008#64 = BitVec.ofNat 64 tree := by
        simp only [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
          hs16_reg rS4 (by decide) (by decide), hs4]
      have hm2 : s29.getMem 0x2010#64 = wordOf256 sk 0 := by
        simp only [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 0#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_ne (by decide : 0#64 ≠ 0x2000#64), hs16_mem, hsk0]
      have hm3 : s29.getMem 0x2018#64 = wordOf256 sk 1 := by
        simp only [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 8#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 8#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_ne (by decide : 8#64 ≠ 0x2000#64), hs16_mem, hsk1]
      have hm4 : s29.getMem 0x2020#64 = wordOf256 sk 2 := by
        simp only [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x2000#64), hs16_mem, hsk2]
      have hm5 : s29.getMem 0x2028#64 = wordOf256 sk 3 := by
        simp only [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2000#64), hs16_mem, hsk3]
      have hm6 : s29.getMem 0x2030#64 = 0#64 := by
        simp only [s29, s28, s27, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_eq, getReg_x0]
      have hm7 : s29.getMem 0x2038#64 = 0#64 := by
        simp only [s29, s28, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_eq, getReg_x0]
      rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]; rfl
    -- Rewrite `wotsLeafPairs` to expose `queryH (qPrfWots ...)` first!
    simp only [wotsLeafPairs, hp11, ↓reduceDIte]
    refine RunsP.bind
      (subHash1_runs hcodeH1 hbaseH1 hs29_pc
        (by rw [hs29_reg rGp (by decide) (by decide) (by decide), hgp])
        hs29_ra (by omega) (by omega) hs29_q) ?_
    intro ans s29' hs29'
    rcases hs29' with ⟨hs29'_pc, hs29'_h0, hs29'_h1, hs29'_h2, hs29'_h3, hs29'_reg, hs29'_agree⟩
    -- [29..37] Save ans_hi on stack (`sp2 = sp1 - 16`), load ans_lo into (s0, s1), set t3 = 2*p, JAL wlg_do_one
    set sp2 := sp1 - 16
    have hs29'_sp : s29'.getReg rSp = BitVec.ofNat 64 sp1 := by
      rw [hs29'_reg rSp (by decide) (by decide) (by decide) (by decide),
        hs29_reg rSp (by decide) (by decide) (by decide), hsp]
    have hs29'_gp : s29'.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      rw [hs29'_reg rGp (by decide) (by decide) (by decide) (by decide),
        hs29_reg rGp (by decide) (by decide) (by decide), hgp]
    have hrem_st : WLG_PAIR_STEPS - 22 + k * WLG_PAIR_STEPS =
        ((((((((((57 + 11 * 127) + (7 + (57 + 11 * 127) + 4 + k * WLG_PAIR_STEPS)) + 1) + 1) + 1) +
          1) + 1) + 1) + 1) + 1) + 1 := by
      dsimp [WLG_PAIR_STEPS]; omega
    have hrem_cy : WLG_PAIR_CYCS - (21 + ORACLE_QUERY_RISCV_CYCLES) + k * WLG_PAIR_CYCS =
        ((((((((((57 + (10 + ORACLE_QUERY_RISCV_CYCLES) * 127) +
          (7 + (57 + (10 + ORACLE_QUERY_RISCV_CYCLES) * 127) + 4 + k * WLG_PAIR_CYCS)) + 1) + 1) + 1) +
          1) + 1) + 1) + 1) + 1) + 1 := by
      dsimp [WLG_PAIR_CYCS, ORACLE_QUERY_RISCV_CYCLES]; omega
    rw [hrem_st, hrem_cy]
    refine RunsP.step_alu hcodeM (k := 29) rfl hs29'_pc (by omega) trivial (by decide) rfl ?_
    set s30 := execInstrBr s29' (.ADDI rSp rSp (imm12 (-16)))
    have hs30_pc : s30.pc = BitVec.ofNat 64 (base + 4 * 30) := by
      simp only [s30, execInstrBr, hs29'_pc, pc_setPC, bv64_add_4_mul base 29 (by omega)]
    have hs30_sp : s30.getReg rSp = BitVec.ofNat 64 sp2 := by
      simp only [s30, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rSp ≠ .x0 by decide), hs29'_sp]
      rw [bv64_add_sext12 sp1 (-16) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    refine RunsP.step_ld hcodeM (k := 30) rfl hs30_pc (by omega)
      (by simp only [s30, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rGp by decide),
            hs29'_gp, sext12_nat 80 (by decide), bv64_add_ofNat GP_BASE 80 (by decide)])
      (by decide) hbd_q.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s31 := (s30.setReg rT1 (s30.getMem 0x2050#64)).setPC (s30.pc + 4)
    have hs31_pc : s31.pc = BitVec.ofNat 64 (base + 4 * 31) := by
      simp only [s31, hs30_pc, pc_setPC, bv64_add_4_mul base 30 (by omega)]
    refine RunsP.step_sd hcodeM (k := 31) (addr := sp2) rfl hs31_pc (by omega)
      (by simp only [s31, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rSp by decide),
            hs30_sp, sext12_nat 0 (by decide), bv64_add_ofNat sp2 0 (by omega), Nat.add_zero])
      (by omega) (by omega) ?_
    set s32 := (s31.setMem (BitVec.ofNat 64 sp2) (s31.getReg rT1)).setPC (s31.pc + 4)
    have hs32_pc : s32.pc = BitVec.ofNat 64 (base + 4 * 32) := by
      simp only [s32, hs31_pc, pc_setPC, bv64_add_4_mul base 31 (by omega)]
    refine RunsP.step_ld hcodeM (k := 32) rfl hs32_pc (by omega)
      (by simp only [s32, s31, s30, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rGp by decide), reg_ne_get (show rSp ≠ rGp by decide),
            hs29'_gp, sext12_nat 88 (by decide), bv64_add_ofNat GP_BASE 88 (by decide)])
      (by decide) hbd_q.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s33 := (s32.setReg rT1 (s32.getMem 0x2058#64)).setPC (s32.pc + 4)
    have hs33_pc : s33.pc = BitVec.ofNat 64 (base + 4 * 33) := by
      simp only [s33, hs32_pc, pc_setPC, bv64_add_4_mul base 32 (by omega)]
    refine RunsP.step_sd hcodeM (k := 33) (addr := sp2 + 8) rfl hs33_pc (by omega)
      (by simp only [s33, s32, s31, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rSp by decide), hs30_sp, sext12_nat 8 (by decide),
            bv64_add_ofNat sp2 8 (by omega)])
      (by omega) (by omega) ?_
    set s34 := (s33.setMem (BitVec.ofNat 64 (sp2 + 8)) (s33.getReg rT1)).setPC (s33.pc + 4)
    have hs34_pc : s34.pc = BitVec.ofNat 64 (base + 4 * 34) := by
      simp only [s34, hs33_pc, pc_setPC, bv64_add_4_mul base 33 (by omega)]
    refine RunsP.step_ld hcodeM (k := 34) rfl hs34_pc (by omega)
      (by simp only [s34, s33, s32, s31, s30, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rGp by decide), reg_ne_get (show rSp ≠ rGp by decide),
            hs29'_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
      (by decide) hbd_q.2.2.2.2.2.2.2.2.1 ?_
    set s35 := (s34.setReg rS0 (s34.getMem 0x2040#64)).setPC (s34.pc + 4)
    have hs35_pc : s35.pc = BitVec.ofNat 64 (base + 4 * 35) := by
      simp only [s35, hs34_pc, pc_setPC, bv64_add_4_mul base 34 (by omega)]
    refine RunsP.step_ld hcodeM (k := 35) rfl hs35_pc (by omega)
      (by simp only [s35, s34, s33, s32, s31, s30, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS0 ≠ rGp by decide), reg_ne_get (show rT1 ≠ rGp by decide),
            reg_ne_get (show rSp ≠ rGp by decide), hs29'_gp, sext12_nat 72 (by decide),
            bv64_add_ofNat GP_BASE 72 (by decide)])
      (by decide) hbd_q.2.2.2.2.2.2.2.2.2.1 ?_
    set s36 := (s35.setReg rS1 (s35.getMem 0x2048#64)).setPC (s35.pc + 4)
    have hs36_pc : s36.pc = BitVec.ofNat 64 (base + 4 * 36) := by
      simp only [s36, hs35_pc, pc_setPC, bv64_add_4_mul base 35 (by omega)]
    refine RunsP.step_alu hcodeM (k := 36) rfl hs36_pc (by omega) trivial (by decide) rfl ?_
    set s37 := execInstrBr s36 (.SLLI rT3 rS9 1#6)
    have hs37_pc : s37.pc = BitVec.ofNat 64 (base + 4 * 37) := by
      simp only [s37, execInstrBr, hs36_pc, pc_setPC, bv64_add_4_mul base 36 (by omega)]
    refine RunsP.step_alu hcodeM (k := 37) rfl hs37_pc (by omega) (by trivial) (by decide) rfl ?_
    set s38 := execInstrBr s37 (.JAL rRa (imm21 140))
    have hs38_pc : s38.pc = BitVec.ofNat 64 (base + 288) := by
      simp only [s38, execInstrBr, pc_setPC, hs37_pc]
      rw [bv64_add_sext21 (base + 4 * 37) 140 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs38_ra : s38.getReg rRa = BitVec.ofNat 64 (base + 4 * 38) := by
      simp only [s38, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
        hs37_pc, bv64_add_4_mul base 37 (by omega)]
    have hs38_reg : ∀ r, r ≠ rRa → r ≠ rSp → r ≠ rT1 → r ≠ rT3 → r ≠ rS0 → r ≠ rS1 →
        s38.getReg r = s29'.getReg r := fun r hra' hsp' ht1' ht3' hs0' hs1' => by
      simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, execInstrBr, MachineState.getReg_setPC,
        getReg_setMem, reg_ne_get hra'.symm, reg_ne_get ht3'.symm, reg_ne_get hs1'.symm,
        reg_ne_get hs0'.symm, reg_ne_get ht1'.symm, reg_ne_get hsp'.symm]
    have hs38_sp : s38.getReg rSp = BitVec.ofNat 64 sp2 := by
      simp only [s38, s37, s36, s35, s34, s33, s32, s31, execInstrBr, MachineState.getReg_setPC,
        getReg_setMem, reg_ne_get (show rRa ≠ rSp by decide), reg_ne_get (show rT3 ≠ rSp by decide),
        reg_ne_get (show rS1 ≠ rSp by decide), reg_ne_get (show rS0 ≠ rSp by decide),
        reg_ne_get (show rT1 ≠ rSp by decide), hs30_sp]
    have hs38_s0 : s38.getReg rS0 = nodeLo (hashLoNode ans) := by
      have hne1 : (0x2040#64 : Word) ≠ BitVec.ofNat 64 (sp2 + 8) := bv64_ne_ofNat (by omega) (by decide) (by omega)
      have hne2 : (0x2040#64 : Word) ≠ BitVec.ofNat 64 sp2 := bv64_ne_ofNat (by omega) (by decide) (by omega)
      simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rRa ≠ rS0 by decide), reg_ne_get (show rT3 ≠ rS0 by decide),
        reg_ne_get (show rS1 ≠ rS0 by decide), reg_eq_get (show rS0 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne2, hs29'_h0,
        wordOf256_0_eq_nodeLo]
    have hs38_s1 : s38.getReg rS1 = nodeHi (hashLoNode ans) := by
      have hne1 : (0x2048#64 : Word) ≠ BitVec.ofNat 64 (sp2 + 8) := bv64_ne_ofNat (by omega) (by decide) (by omega)
      have hne2 : (0x2048#64 : Word) ≠ BitVec.ofNat 64 sp2 := bv64_ne_ofNat (by omega) (by decide) (by omega)
      simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rRa ≠ rS1 by decide), reg_ne_get (show rT3 ≠ rS1 by decide),
        reg_eq_get (show rS1 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne2, hs29'_h1,
        wordOf256_1_eq_nodeHi]
    have hs38_t3 : s38.getReg rT3 = BitVec.ofNat 64 (2 * p) := by
      simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, execInstrBr, MachineState.getReg_setPC,
        getReg_setMem, reg_ne_get (show rRa ≠ rT3 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
        reg_ne_get (show rS1 ≠ rS9 by decide), reg_ne_get (show rS0 ≠ rS9 by decide),
        reg_ne_get (show rT1 ≠ rS9 by decide), reg_ne_get (show rSp ≠ rS9 by decide),
        hs29'_reg rS9 (by decide) (by decide) (by decide) (by decide),
        hs29_reg rS9 (by decide) (by decide) (by decide), hs9,
        show (1#6 : BitVec 6).toNat = 1 by decide, bv64_shl_ofNat p 1 (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs38_hi0 : s38.getMem (BitVec.ofNat 64 sp2) = nodeLo (hashHiNode ans) := by
      have hne : BitVec.ofNat 64 sp2 ≠ BitVec.ofNat 64 (sp2 + 8) := bv64_ne_ofNat (by omega) (by omega) (by omega)
      simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), hs29'_h2,
        wordOf256_2_eq_nodeLo_hi]
    have hs38_hi1 : s38.getMem (BitVec.ofNat 64 (sp2 + 8)) = nodeHi (hashHiNode ans) := by
      have hne : (0x2058#64 : Word) ≠ BitVec.ofNat 64 sp2 := bv64_ne_ofNat (by omega) (by decide) (by omega)
      simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, MachineState.getMem_setMem_eq, MachineState.getReg_setPC,
        reg_eq_get (show rT1 ≠ .x0 by decide), MachineState.getMem_setMem_ne hne, hs29'_h3,
        wordOf256_3_eq_nodeHi_hi]
    have hs38_agree : MemAgree (fun a => OutsideScratch a ∧ Outside sp2 sp1 a) s s38 := by
      intro a ha
      have hne1 : a ≠ BitVec.ofNat 64 (sp2 + 8) := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have := ha.2; dsimp [Outside] at this; omega
      have hne2 : a ≠ BitVec.ofNat 64 sp2 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have := ha.2; dsimp [Outside] at this; omega
      simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne2]
      have hout40 : Outside 0x2040 0x2060 a.toNat := by
        have := ha.1; unfold OutsideScratch Outside QBUF1_BASE at this; unfold Outside; omega
      rw [hs29'_agree a hout40, hs29_agree a ha.1]
    -- Call `wlgDoOne` for `j0 = 2 * p`!
    set cap0 := if capBase = 0 then 0 else capBase + 16 * (2 * p)
    have hcap0_al : cap0 % 8 = 0 := by dsimp [cap0]; split_ifs <;> omega
    have hcap0_disj : cap0 = 0 ∨ (32 ≤ cap0 ∧ cap0 + 16 ≤ 0x2000) := by
      rcases hcap_disj with rfl | hcd
      · left; simp [cap0]
      · by_cases h0 : capBase = 0
        · left; simp [cap0, h0]
        · right; dsimp [cap0]; rw [if_neg h0]; omega
    have hcap0_zero : (cap0 = 0) ↔ (capBase = 0) := by
      rcases hcap_disj with rfl | hcd
      · simp [cap0]
      · dsimp [cap0]; split_ifs with h0
        · simp [h0]
        · constructor <;> intro h <;> omega
    have hspec_j0 :
        (do
          let mid0 ← wotsChain layer tree leaf (2 * p) 0 (capFn ⟨2 * p, hj0⟩) (hashLoNode ans)
          let end0 ← wotsChain layer tree leaf (2 * p) (capFn ⟨2 * p, hj0⟩)
            (wotsMaxDigit (2 * p) - capFn ⟨2 * p, hj0⟩) mid0
          if h1 : 2 * p + 1 < WOTS_LEN then do
            let mid1 ← wotsChain layer tree leaf (2 * p + 1) 0 (capFn ⟨2 * p + 1, h1⟩) (hashHiNode ans)
            let end1 ← wotsChain layer tree leaf (2 * p + 1) (capFn ⟨2 * p + 1, h1⟩)
              (wotsMaxDigit (2 * p + 1) - capFn ⟨2 * p + 1, h1⟩) mid1
            wotsLeafPairs layer tree leaf sk capFn k (p + 1)
              (Function.update (Function.update ends ⟨2 * p, hj0⟩ end0) ⟨2 * p + 1, h1⟩ end1)
              (Function.update (Function.update caps ⟨2 * p, hj0⟩ mid0) ⟨2 * p + 1, h1⟩ mid1)
          else
            wotsLeafPairs layer tree leaf sk capFn k (p + 1)
              (Function.update ends ⟨2 * p, hj0⟩ end0)
              (Function.update caps ⟨2 * p, hj0⟩ mid0)) =
        ((do
          let mid0 ← wotsChain layer tree leaf (2 * p) 0 (if cap0 = 0 then 0 else wotsDigit d (2 * p)) (hashLoNode ans)
          let end0 ← wotsChain layer tree leaf (2 * p) (if cap0 = 0 then 0 else wotsDigit d (2 * p))
            (wotsMaxDigit (2 * p) - (if cap0 = 0 then 0 else wotsDigit d (2 * p))) mid0
          pure (end0, mid0)) >>= fun r0 =>
          if h1 : 2 * p + 1 < WOTS_LEN then do
            let mid1 ← wotsChain layer tree leaf (2 * p + 1) 0 (capFn ⟨2 * p + 1, h1⟩) (hashHiNode ans)
            let end1 ← wotsChain layer tree leaf (2 * p + 1) (capFn ⟨2 * p + 1, h1⟩)
              (wotsMaxDigit (2 * p + 1) - capFn ⟨2 * p + 1, h1⟩) mid1
            wotsLeafPairs layer tree leaf sk capFn k (p + 1)
              (Function.update (Function.update ends ⟨2 * p, hj0⟩ r0.1) ⟨2 * p + 1, h1⟩ end1)
              (Function.update (Function.update caps ⟨2 * p, hj0⟩ r0.2) ⟨2 * p + 1, h1⟩ mid1)
          else
            wotsLeafPairs layer tree leaf sk capFn k (p + 1)
              (Function.update ends ⟨2 * p, hj0⟩ r0.1)
              (Function.update caps ⟨2 * p, hj0⟩ r0.2)) := by
      have hc0_eq : capFn ⟨2 * p, hj0⟩ = (if cap0 = 0 then 0 else wotsDigit d (2 * p)) := by
        rw [hcap_j0]; by_cases hb : capBase = 0
        · rw [if_pos hb, if_pos (hcap0_zero.mpr hb)]
        · rw [if_neg hb, if_neg (fun h => hb (hcap0_zero.mp h))]
      simp only [hc0_eq, bind_assoc, pure_bind]
    rw [hspec_j0]
    have hdo0 := wlgDoOne_runs (sp0 := sp2) (capPtr := cap0) (endPtr := 0x2410 + 16 * (2 * p))
      hcodeD hcodeWC (by omega) hbaseWC (by omega) hoffWC_bd1 hoffWC_bd2
      (by omega) (by omega) (by omega) hl hleaf hj0 htree (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hcap0_al hcap0_disj hs38_pc
      (by rw [hs38_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs29'_gp])
      hs38_ra hs38_sp hs38_s0 hs38_s1
      (by rw [hs38_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs29'_reg rS4 (by decide) (by decide) (by decide) (by decide),
              hs29_reg rS4 (by decide) (by decide) (by decide), hs4])
      (by rw [hs38_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs29'_reg rS6 (by decide) (by decide) (by decide) (by decide),
              hs29_reg rS6 (by decide) (by decide) (by decide), hs6])
      (fun hne => by
        rw [hs38_reg rS7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs29'_reg rS7 (by decide) (by decide) (by decide) (by decide),
            hs29_reg rS7 (by decide) (by decide) (by decide)]
        exact (hs78 (fun h => hne (hcap0_zero.mpr h))).1)
      (fun hne => by
        rw [hs38_reg rS8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs29'_reg rS8 (by decide) (by decide) (by decide) (by decide),
            hs29_reg rS8 (by decide) (by decide) (by decide)]
        exact (hs78 (fun h => hne (hcap0_zero.mpr h))).2)
      (by rw [hs38_reg rS10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs29'_reg rS10 (by decide) (by decide) (by decide) (by decide),
              hs29_reg rS10 (by decide) (by decide) (by decide), hs10])
      (by rw [hs38_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs29'_reg rS11 (by decide) (by decide) (by decide) (by decide),
              hs29_reg rS11 (by decide) (by decide) (by decide), hs11])
      hs38_t3
    have hm0_le : wotsMaxDigit (2 * p) ≤ 127 := by unfold wotsMaxDigit; split_ifs <;> omega
    refine RunsP.bind
      (hdo0.conseq (fun _ _ h => h) (by omega) (by
        have h1 : (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit (2 * p) ≤
            (10 + ORACLE_QUERY_RISCV_CYCLES) * 127 := Nat.mul_le_mul_left _ hm0_le
        omega)) ?_
    intro r0 s38' hs38'
    rcases hs38' with ⟨hs38'_pc, hs38'_sp, hs38'_s6, hs38'_s78, hs38'_s10, hs38'_e0, hs38'_e1,
      hs38'_cap0, hs38'_reg, hs38'_agree⟩
    have hs38'_s9 : s38'.getReg rS9 = BitVec.ofNat 64 p := by
      rw [hs38'_reg rS9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs38_reg rS9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs29'_reg rS9 (by decide) (by decide) (by decide) (by decide),
        hs29_reg rS9 (by decide) (by decide) (by decide), hs9]
    have hs38'_gp : s38'.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      rw [hs38'_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs38_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs29'_gp]
    have hs38'_s4 : s38'.getReg rS4 = BitVec.ofNat 64 tree := by
      rw [hs38'_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs38_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs29'_reg rS4 (by decide) (by decide) (by decide) (by decide),
        hs29_reg rS4 (by decide) (by decide) (by decide), hs4]
    have hs38'_s11 : s38'.getReg rS11 = ((BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)) := by
      rw [hs38'_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs38_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs29'_reg rS11 (by decide) (by decide) (by decide) (by decide),
        hs29_reg rS11 (by decide) (by decide) (by decide), hs11]
    have hs38'_agree_full : MemAgree (fun a => OutsideScratch a ∧ Outside 0x2400 0x2580 a ∧
        Outside (sp1 - 40) sp1 a ∧ (capBase = 0 ∨ Outside capBase (capBase + 336) a)) s s38' := by
      intro a ha
      have ha1 : OutsideScratch a.toNat ∧ Outside (sp2 - 24) sp2 a.toNat ∧
          Outside (0x2410 + 16 * (2 * p)) (0x2410 + 16 * (2 * p) + 16) a.toNat ∧
          (cap0 = 0 ∨ Outside cap0 (cap0 + 16) a.toNat) := by
        refine ⟨ha.1, by have := ha.2.2.1; dsimp [Outside] at this ⊢; omega,
          by have := ha.2.1; dsimp [Outside] at this ⊢; omega, ?_⟩
        rcases ha.2.2.2 with rfl | ho
        · left; simp [cap0]
        · by_cases hb : capBase = 0
          · left; simp [cap0, hb]
          · right; dsimp [cap0, Outside] at ho ⊢; rw [if_neg hb]; omega
      rw [hs38'_agree a ha1, hs38_agree a ⟨ha.1, by have := ha.2.2.1; dsimp [Outside] at this ⊢; omega⟩]
    -- Helper: ends/caps after `r0` (for all `j < 2*p + 1`)
    have hs38'_ends : ∀ j : Fin WOTS_LEN, j.val < 2 * p + 1 →
        s38'.getMem (BitVec.ofNat 64 (0x2410 + 16 * j.val)) =
          nodeLo (Function.update ends ⟨2 * p, hj0⟩ r0.1 j) ∧
        s38'.getMem (BitVec.ofNat 64 (0x2410 + 16 * j.val + 8)) =
          nodeHi (Function.update ends ⟨2 * p, hj0⟩ r0.1 j) := by
      intro j hjlt
      by_cases heq : j.val = 2 * p
      · have hf : j = ⟨2 * p, hj0⟩ := Fin.ext heq; subst hf
        simp only [Function.update_self]; exact ⟨hs38'_e0, hs38'_e1⟩
      · have hne : j ≠ ⟨2 * p, hj0⟩ := fun h => heq (congrArg Fin.val h)
        simp only [Function.update_of_ne hne]
        have hjlt' : j.val < 2 * p := by omega
        have ha_end : ∀ o : Nat, o ≤ 8 →
            OutsideScratch (0x2410 + 16 * j.val + o) ∧
            Outside (sp2 - 24) sp2 (0x2410 + 16 * j.val + o) ∧
            Outside (0x2410 + 16 * (2 * p)) (0x2410 + 16 * (2 * p) + 16) (0x2410 + 16 * j.val + o) ∧
            (cap0 = 0 ∨ Outside cap0 (cap0 + 16) (0x2410 + 16 * j.val + o)) := fun o ho => by
          refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
            by dsimp [Outside]; omega, by dsimp [Outside]; omega, ?_⟩
          rcases hcap0_disj with h0 | hcd
          · left; exact h0
          · right; dsimp [Outside]; omega
        rw [hs38'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using ha_end 0 (by omega)),
            hs38'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha_end 8 (by omega)),
            hs38_agree _ ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega,
              by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp [Outside]; omega⟩,
            hs38_agree _ ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega,
              by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp [Outside]; omega⟩]
        exact hends j hjlt'
    have hs38'_caps : capBase ≠ 0 → ∀ j : Fin WOTS_LEN, j.val < 2 * p + 1 →
        s38'.getMem (BitVec.ofNat 64 (capBase + 16 * j.val)) =
          nodeLo (Function.update caps ⟨2 * p, hj0⟩ r0.2 j) ∧
        s38'.getMem (BitVec.ofNat 64 (capBase + 16 * j.val + 8)) =
          nodeHi (Function.update caps ⟨2 * p, hj0⟩ r0.2 j) := by
      intro hne0 j hjlt
      rcases hcap_disj with rfl | hcd
      · exact absurd rfl hne0
      have hc0_ne : cap0 ≠ 0 := fun h => hne0 (hcap0_zero.mp h)
      by_cases heq : j.val = 2 * p
      · have hf : j = ⟨2 * p, hj0⟩ := Fin.ext heq; subst hf
        simp only [Function.update_self]
        have hce : cap0 = capBase + 16 * (2 * p) := by dsimp [cap0]; rw [if_neg hne0]
        rw [← hce]; exact hs38'_cap0 hc0_ne
      · have hne : j ≠ ⟨2 * p, hj0⟩ := fun h => heq (congrArg Fin.val h)
        simp only [Function.update_of_ne hne]
        have hjlt' : j.val < 2 * p := by omega
        have hce : cap0 = capBase + 16 * (2 * p) := by dsimp [cap0]; rw [if_neg hne0]
        have ha_c : ∀ o : Nat, o ≤ 8 →
            OutsideScratch (capBase + 16 * j.val + o) ∧
            Outside (sp2 - 24) sp2 (capBase + 16 * j.val + o) ∧
            Outside (0x2410 + 16 * (2 * p)) (0x2410 + 16 * (2 * p) + 16) (capBase + 16 * j.val + o) ∧
            (cap0 = 0 ∨ Outside cap0 (cap0 + 16) (capBase + 16 * j.val + o)) := fun o ho => by
          refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
            by dsimp [Outside]; omega, by dsimp [Outside]; omega,
            Or.inr (by dsimp [Outside]; rw [hce]; omega)⟩
        rw [hs38'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using ha_c 0 (by omega)),
            hs38'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha_c 8 (by omega)),
            hs38_agree _ ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega,
              by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp [Outside]; omega⟩,
            hs38_agree _ ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega,
              by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp [Outside]; omega⟩]
        exact hcaps hne0 j hjlt'
    -- Now split on `k = 0` (`p = 10`, skip j1, exit loop!) vs `k = k' + 1` (`p < 10`, do j1, loop back!)
    cases k with
    | zero =>
      -- `p = 10`: `2*p + 1 = 21` (not < WOTS_LEN); `[38] ADDI t1=10`, `[39] BEQ taken -> [45]`,
      -- `[45] ADDI sp+16`, `[46] ADDI s9+1`, `[47] ADDI t1=11`, `[48] BNE not taken -> [49]`!
      have hp10 : p = 10 := by omega
      have hnot21 : ¬ (2 * p + 1 < WOTS_LEN) := by dsimp [WOTS_LEN]; omega
      simp only [hnot21, ↓reduceDIte, wotsLeafPairs]
      refine RunsP.conseq (s1 := 6) (c1 := 6) ?_ (fun _ _ h => h) (by omega) (by omega)
      refine RunsP.step_alu hcodeM (k := 38) rfl hs38'_pc (by omega) trivial (by decide) rfl ?_
      set s39 := execInstrBr s38' (.ADDI rT1 rZero (imm12 10))
      have hs39_pc : s39.pc = BitVec.ofNat 64 (base + 4 * 39) := by
        simp only [s39, execInstrBr, hs38'_pc, pc_setPC, bv64_add_4_mul base 38 (by omega)]
      have hs39_s9 : s39.getReg rS9 = BitVec.ofNat 64 10 := by
        simp only [s39, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS9 by decide),
          hs38'_s9, hp10]
      have hs39_t1 : s39.getReg rT1 = BitVec.ofNat 64 10 := by
        simp only [s39, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 10 (by decide)]
      refine RunsP.step_alu hcodeM (k := 39) rfl hs39_pc (by omega) (by trivial) (by decide) rfl ?_
      set s45 := execInstrBr s39 (.BEQ rS9 rT1 (imm13 24))
      have hs45_pc : s45.pc = BitVec.ofNat 64 (base + 4 * 45) := by
        simp only [s45, execInstrBr, hs39_s9, hs39_t1, show (BitVec.ofNat 64 10 == BitVec.ofNat 64 10) = true by decide,
          ↓reduceIte, pc_setPC, hs39_pc]
        rw [bv64_add_sext13 (base + 4 * 39) 24 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      refine RunsP.step_alu hcodeM (k := 45) rfl hs45_pc (by omega) trivial (by decide) rfl ?_
      set s46 := execInstrBr s45 (.ADDI rSp rSp (imm12 16))
      have hs46_pc : s46.pc = BitVec.ofNat 64 (base + 4 * 46) := by
        simp only [s46, execInstrBr, hs45_pc, pc_setPC, bv64_add_4_mul base 45 (by omega)]
      refine RunsP.step_alu hcodeM (k := 46) rfl hs46_pc (by omega) trivial (by decide) rfl ?_
      set s47 := execInstrBr s46 (.ADDI rS9 rS9 (imm12 1))
      have hs47_pc : s47.pc = BitVec.ofNat 64 (base + 4 * 47) := by
        simp only [s47, execInstrBr, hs46_pc, pc_setPC, bv64_add_4_mul base 46 (by omega)]
      refine RunsP.step_alu hcodeM (k := 47) rfl hs47_pc (by omega) trivial (by decide) rfl ?_
      set s48 := execInstrBr s47 (.ADDI rT1 rZero (imm12 11))
      have hs48_pc : s48.pc = BitVec.ofNat 64 (base + 4 * 48) := by
        simp only [s48, execInstrBr, hs47_pc, pc_setPC, bv64_add_4_mul base 47 (by omega)]
      have hs45_reg : ∀ r, r ≠ rT1 → s45.getReg r = s38'.getReg r := fun r hr => by
        simp only [s45, execInstrBr, hs39_s9, hs39_t1, show (BitVec.ofNat 64 10 == BitVec.ofNat 64 10) = true by decide,
          ↓reduceIte, MachineState.getReg_setPC]
        simp only [s39, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      have hs45_mem : ∀ a, s45.getMem a = s38'.getMem a := fun a => by
        simp only [s45, execInstrBr, hs39_s9, hs39_t1, show (BitVec.ofNat 64 10 == BitVec.ofNat 64 10) = true by decide,
          ↓reduceIte, MachineState.getMem_setPC]
        simp only [s39, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs48_s9 : s48.getReg rS9 = BitVec.ofNat 64 11 := by
        simp only [s48, s47, s46, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT1 ≠ rS9 by decide), reg_eq_get (show rS9 ≠ .x0 by decide),
          reg_ne_get (show rSp ≠ rS9 by decide), hs45_reg rS9 (by decide), hs38'_s9, hp10,
          sext12_nat 1 (by decide), bv64_add_ofNat 10 1 (by decide)]
      have hs48_t1 : s48.getReg rT1 = BitVec.ofNat 64 11 := by
        simp only [s48, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 11 (by decide)]
      refine RunsP.step_alu hcodeM (k := 48) rfl hs48_pc (by omega) (by trivial) (by decide) rfl ?_
      set s49 := execInstrBr s48 (.BNE rS9 rT1 (imm13 (-140)))
      have hs49_pc : s49.pc = BitVec.ofNat 64 (base + 4 * 49) := by
        simp only [s49, execInstrBr, hs48_s9, hs48_t1, show (BitVec.ofNat 64 11 != BitVec.ofNat 64 11) = false by decide,
          Bool.false_eq_true, ↓reduceIte, pc_setPC, hs48_pc, bv64_add_4_mul base 48 (by omega)]
      have hs49_reg : ∀ r, r ≠ rSp → r ≠ rS9 → r ≠ rT1 → s49.getReg r = s38'.getReg r := fun r h1 h2 h3 => by
        simp only [s49, execInstrBr, hs48_s9, hs48_t1, show (BitVec.ofNat 64 11 != BitVec.ofNat 64 11) = false by decide,
          Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
        simp only [s48, s47, s46, execInstrBr, MachineState.getReg_setPC, reg_ne_get h3.symm,
          reg_ne_get h2.symm, reg_ne_get h1.symm, hs45_reg r h3]
      have hs49_mem : ∀ a, s49.getMem a = s38'.getMem a := fun a => by
        simp only [s49, execInstrBr, hs48_s9, hs48_t1, show (BitVec.ofNat 64 11 != BitVec.ofNat 64 11) = false by decide,
          Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
        simp only [s48, s47, s46, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs45_mem]
      refine RunsP.ret ?_
      refine ⟨hs49_pc, by rw [hs49_reg rGp (by decide) (by decide) (by decide), hs38'_gp],
        ?_, by rw [hs49_reg rS4 (by decide) (by decide) (by decide), hs38'_s4],
        by rw [hs49_reg rS11 (by decide) (by decide) (by decide), hs38'_s11],
        fun j => by rw [hs49_mem, hs49_mem]; exact hs38'_ends j (by have := j.isLt; dsimp [WOTS_LEN] at this; omega),
        fun hne0 j => by rw [hs49_mem, hs49_mem]; exact hs38'_caps hne0 j (by have := j.isLt; dsimp [WOTS_LEN] at this; omega),
        fun r hr => by
          rcases hr with rfl | rfl
          · rw [hs49_reg rS3 (by decide) (by decide) (by decide),
              hs38'_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs38_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs29'_reg rS3 (by decide) (by decide) (by decide) (by decide),
              hs29_reg rS3 (by decide) (by decide) (by decide)]
          · rw [hs49_reg rS5 (by decide) (by decide) (by decide),
              hs38'_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs38_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs29'_reg rS5 (by decide) (by decide) (by decide) (by decide),
              hs29_reg rS5 (by decide) (by decide) (by decide)],
        fun a ha => by rw [hs49_mem, hs38'_agree_full a ha]⟩
      · simp only [s49, execInstrBr, hs48_s9, hs48_t1, show (BitVec.ofNat 64 11 != BitVec.ofNat 64 11) = false by decide,
          Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
        simp only [s48, s47, s46, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT1 ≠ rSp by decide), reg_ne_get (show rS9 ≠ rSp by decide),
          reg_eq_get (show rSp ≠ .x0 by decide), hs45_reg rSp (by decide), hs38'_sp,
          sext12_nat 16 (by decide), bv64_add_ofNat sp2 16 (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
    | succ k' =>
      -- `p < 10`: `2*p + 1 < WOTS_LEN`, execute `[38..44]` (7 steps), call `wlgDoOne` for `j1 = 2*p+1`,
      -- then `[45..48]` (4 steps, BNE taken -> `[13]`) and apply `ih`!
      have hp10 : p < 10 := by omega
      have hj1 : 2 * p + 1 < WOTS_LEN := by dsimp [WOTS_LEN]; omega
      simp only [hj1, ↓reduceDIte]
      have hne10 : (BitVec.ofNat 64 p == BitVec.ofNat 64 10) = false := by
        rw [bv64_beq_iff p 10 (by omega) (by decide)]; simp; omega
      rw [show 7 + (57 + 11 * 127) + 4 + (k' + 1) * WLG_PAIR_STEPS =
            ((((((((57 + 11 * 127) + (4 + (k' + 1) * WLG_PAIR_STEPS)) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
          show 7 + (57 + (10 + ORACLE_QUERY_RISCV_CYCLES) * 127) + 4 + (k' + 1) * WLG_PAIR_CYCS =
            ((((((((57 + (10 + ORACLE_QUERY_RISCV_CYCLES) * 127) + (4 + (k' + 1) * WLG_PAIR_CYCS)) +
              1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      -- [38] ADDI t1=10; [39] BEQ not taken; [40] LD s0, sp, 0; [41] LD s1, sp, 8;
      -- [42] SLLI t3, s9, 1; [43] ADDI t3, t3, 1; [44] JAL ra, wlg_do_one
      refine RunsP.step_alu hcodeM (k := 38) rfl hs38'_pc (by omega) trivial (by decide) rfl ?_
      set s39 := execInstrBr s38' (.ADDI rT1 rZero (imm12 10))
      have hs39_pc : s39.pc = BitVec.ofNat 64 (base + 4 * 39) := by
        simp only [s39, execInstrBr, hs38'_pc, pc_setPC, bv64_add_4_mul base 38 (by omega)]
      have hs39_s9 : s39.getReg rS9 = BitVec.ofNat 64 p := by
        simp only [s39, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS9 by decide), hs38'_s9]
      have hs39_t1 : s39.getReg rT1 = BitVec.ofNat 64 10 := by
        simp only [s39, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 10 (by decide)]
      refine RunsP.step_alu hcodeM (k := 39) rfl hs39_pc (by omega) (by trivial) (by decide) rfl ?_
      set s40 := execInstrBr s39 (.BEQ rS9 rT1 (imm13 24))
      have hs40_pc : s40.pc = BitVec.ofNat 64 (base + 4 * 40) := by
        simp only [s40, execInstrBr, hs39_s9, hs39_t1, hne10, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs39_pc, bv64_add_4_mul base 39 (by omega)]
      have hs40_reg : ∀ r, r ≠ rT1 → s40.getReg r = s38'.getReg r := fun r hr => by
        simp only [s40, execInstrBr, hs39_s9, hs39_t1, hne10, Bool.false_eq_true, ↓reduceIte,
          MachineState.getReg_setPC]
        simp only [s39, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      have hs40_mem : ∀ a, s40.getMem a = s38'.getMem a := fun a => by
        simp only [s40, execInstrBr, hs39_s9, hs39_t1, hne10, Bool.false_eq_true, ↓reduceIte,
          MachineState.getMem_setPC]
        simp only [s39, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      refine RunsP.step_ld hcodeM (k := 40) (addr := sp2) rfl hs40_pc (by omega)
        (by rw [hs40_reg rSp (by decide), hs38'_sp, sext12_nat 0 (by decide),
              bv64_add_ofNat sp2 0 (by omega), Nat.add_zero])
        (by omega) (by omega) ?_
      set s41 := (s40.setReg rS0 (s40.getMem (BitVec.ofNat 64 sp2))).setPC (s40.pc + 4)
      have hs41_pc : s41.pc = BitVec.ofNat 64 (base + 4 * 41) := by
        simp only [s41, hs40_pc, pc_setPC, bv64_add_4_mul base 40 (by omega)]
      refine RunsP.step_ld hcodeM (k := 41) (addr := sp2 + 8) rfl hs41_pc (by omega)
        (by simp only [s41, MachineState.getReg_setPC, reg_ne_get (show rS0 ≠ rSp by decide),
              hs40_reg rSp (by decide), hs38'_sp, sext12_nat 8 (by decide), bv64_add_ofNat sp2 8 (by omega)])
        (by omega) (by omega) ?_
      set s42 := (s41.setReg rS1 (s41.getMem (BitVec.ofNat 64 (sp2 + 8)))).setPC (s41.pc + 4)
      have hs42_pc : s42.pc = BitVec.ofNat 64 (base + 4 * 42) := by
        simp only [s42, hs41_pc, pc_setPC, bv64_add_4_mul base 41 (by omega)]
      refine RunsP.step_alu hcodeM (k := 42) rfl hs42_pc (by omega) trivial (by decide) rfl ?_
      set s43 := execInstrBr s42 (.SLLI rT3 rS9 1#6)
      have hs43_pc : s43.pc = BitVec.ofNat 64 (base + 4 * 43) := by
        simp only [s43, execInstrBr, hs42_pc, pc_setPC, bv64_add_4_mul base 42 (by omega)]
      refine RunsP.step_alu hcodeM (k := 43) rfl hs43_pc (by omega) trivial (by decide) rfl ?_
      set s44 := execInstrBr s43 (.ADDI rT3 rT3 (imm12 1))
      have hs44_pc : s44.pc = BitVec.ofNat 64 (base + 4 * 44) := by
        simp only [s44, execInstrBr, hs43_pc, pc_setPC, bv64_add_4_mul base 43 (by omega)]
      refine RunsP.step_alu hcodeM (k := 44) rfl hs44_pc (by omega) (by trivial) (by decide) rfl ?_
      set s45_call := execInstrBr s44 (.JAL rRa (imm21 112))
      have hs45c_pc : s45_call.pc = BitVec.ofNat 64 (base + 288) := by
        simp only [s45_call, execInstrBr, pc_setPC, hs44_pc]
        rw [bv64_add_sext21 (base + 4 * 44) 112 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs45c_ra : s45_call.getReg rRa = BitVec.ofNat 64 (base + 4 * 45) := by
        simp only [s45_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
          hs44_pc, bv64_add_4_mul base 44 (by omega)]
      have hs45c_reg : ∀ r, r ≠ rRa → r ≠ rT1 → r ≠ rT3 → r ≠ rS0 → r ≠ rS1 →
          s45_call.getReg r = s38'.getReg r := fun r hra' ht1' ht3' hs0' hs1' => by
        simp only [s45_call, s44, s43, s42, s41, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get hra'.symm, reg_ne_get ht3'.symm, reg_ne_get hs1'.symm, reg_ne_get hs0'.symm,
          hs40_reg r ht1']
      have hs45c_mem : ∀ a, s45_call.getMem a = s38'.getMem a := fun a => by
        simp only [s45_call, s44, s43, s42, s41, execInstrBr, MachineState.getMem_setPC,
          MachineState.getMem_setReg, hs40_mem]
      have ha_sp2 : ∀ o : Nat, o ≤ 8 →
          OutsideScratch (sp2 + o) ∧ Outside (sp2 - 24) sp2 (sp2 + o) ∧
          Outside (0x2410 + 16 * (2 * p)) (0x2410 + 16 * (2 * p) + 16) (sp2 + o) ∧
          (cap0 = 0 ∨ Outside cap0 (cap0 + 16) (sp2 + o)) := fun o ho => by
        refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
          by dsimp [Outside]; omega, by dsimp [Outside]; omega, ?_⟩
        rcases hcap0_disj with h0 | hcd
        · left; exact h0
        · right; dsimp [Outside]; omega
      have hs45c_s0 : s45_call.getReg rS0 = nodeLo (hashHiNode ans) := by
        simp only [s45_call, s44, s43, s42, s41, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rS0 by decide), reg_ne_get (show rT3 ≠ rS0 by decide),
          reg_ne_get (show rS1 ≠ rS0 by decide), reg_eq_get (show rS0 ≠ .x0 by decide), hs40_mem]
        rw [hs38'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using ha_sp2 0 (by omega)),
          hs38_hi0]
      have hs45c_s1 : s45_call.getReg rS1 = nodeHi (hashHiNode ans) := by
        simp only [s45_call, s44, s43, s42, s41, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rS1 by decide), reg_ne_get (show rT3 ≠ rS1 by decide),
          reg_eq_get (show rS1 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg, hs40_mem]
        rw [hs38'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha_sp2 8 (by omega)),
          hs38_hi1]
      have hs45c_t3 : s45_call.getReg rT3 = BitVec.ofNat 64 (2 * p + 1) := by
        simp only [s45_call, s44, s43, s42, s41, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rT3 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
          reg_ne_get (show rS1 ≠ rS9 by decide), reg_ne_get (show rS0 ≠ rS9 by decide),
          hs40_reg rS9 (by decide), hs38'_s9, show (1#6 : BitVec 6).toNat = 1 by decide,
          bv64_shl_ofNat p 1 (by omega), sext12_nat 1 (by decide),
          bv64_add_ofNat (p * 2 ^ 1) 1 (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      set cap1 := if cap0 = 0 then 0 else cap0 + 16
      have hcap1_eq : cap1 = if capBase = 0 then 0 else capBase + 16 * (2 * p + 1) := by
        dsimp [cap1, cap0]; by_cases hb : capBase = 0
        · simp [hb]
        · rcases hcap_disj with rfl | hcd
          · exact absurd rfl hb
          · simp only [if_neg hb]; rw [if_neg (by omega)]; omega
      have hcap1_al : cap1 % 8 = 0 := by rw [hcap1_eq]; split_ifs <;> omega
      have hcap1_disj : cap1 = 0 ∨ (32 ≤ cap1 ∧ cap1 + 16 ≤ 0x2000) := by
        rw [hcap1_eq]; rcases hcap_disj with rfl | hcd
        · left; simp
        · by_cases hb : capBase = 0
          · left; simp [hb]
          · right; rw [if_neg hb]; omega
      have hcap1_zero : (cap1 = 0) ↔ (capBase = 0) := by
        rw [hcap1_eq]; rcases hcap_disj with rfl | hcd
        · simp
        · by_cases hb : capBase = 0
          · simp [hb]
          · rw [if_neg hb]; constructor <;> intro h <;> exact absurd h (by omega)
      have hspec_j1 :
          (do
            let mid1 ← wotsChain layer tree leaf (2 * p + 1) 0 (capFn ⟨2 * p + 1, hj1⟩) (hashHiNode ans)
            let end1 ← wotsChain layer tree leaf (2 * p + 1) (capFn ⟨2 * p + 1, hj1⟩)
              (wotsMaxDigit (2 * p + 1) - capFn ⟨2 * p + 1, hj1⟩) mid1
            wotsLeafPairs layer tree leaf sk capFn (k' + 1) (p + 1)
              (Function.update (Function.update ends ⟨2 * p, hj0⟩ r0.1) ⟨2 * p + 1, hj1⟩ end1)
              (Function.update (Function.update caps ⟨2 * p, hj0⟩ r0.2) ⟨2 * p + 1, hj1⟩ mid1)) =
          ((do
            let mid1 ← wotsChain layer tree leaf (2 * p + 1) 0 (if cap1 = 0 then 0 else wotsDigit d (2 * p + 1)) (hashHiNode ans)
            let end1 ← wotsChain layer tree leaf (2 * p + 1) (if cap1 = 0 then 0 else wotsDigit d (2 * p + 1))
              (wotsMaxDigit (2 * p + 1) - (if cap1 = 0 then 0 else wotsDigit d (2 * p + 1))) mid1
            pure (end1, mid1)) >>= fun r1 =>
            wotsLeafPairs layer tree leaf sk capFn (k' + 1) (p + 1)
              (Function.update (Function.update ends ⟨2 * p, hj0⟩ r0.1) ⟨2 * p + 1, hj1⟩ r1.1)
              (Function.update (Function.update caps ⟨2 * p, hj0⟩ r0.2) ⟨2 * p + 1, hj1⟩ r1.2)) := by
        have hc1_eq : capFn ⟨2 * p + 1, hj1⟩ = (if cap1 = 0 then 0 else wotsDigit d (2 * p + 1)) := by
          dsimp [capFn]; by_cases hb : capBase = 0
          · rw [if_pos hb, if_pos (hcap1_zero.mpr hb)]
          · rw [if_neg hb, if_neg (fun h => hb (hcap1_zero.mp h))]
        simp only [hc1_eq, bind_assoc, pure_bind]
      rw [hspec_j1]
      have hdo1 := wlgDoOne_runs (sp0 := sp2) (capPtr := cap1) (endPtr := 0x2410 + 16 * (2 * p) + 16)
        hcodeD hcodeWC (by omega) hbaseWC (by omega) hoffWC_bd1 hoffWC_bd2
        (by omega) (by omega) (by omega) hl hleaf hj1 htree (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hcap1_al hcap1_disj hs45c_pc
        (by rw [hs45c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide), hs38'_gp])
        hs45c_ra
        (by rw [hs45c_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide), hs38'_sp])
        hs45c_s0 hs45c_s1
        (by rw [hs45c_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide), hs38'_s4])
        (by rw [hs45c_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide), hs38'_s6])
        (fun hne => by
          rw [hs45c_reg rS7 (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact (hs38'_s78 (fun h => hne (by dsimp [cap1]; simp [h]))).1)
        (fun hne => by
          rw [hs45c_reg rS8 (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact (hs38'_s78 (fun h => hne (by dsimp [cap1]; simp [h]))).2)
        (by rw [hs45c_reg rS10 (by decide) (by decide) (by decide) (by decide) (by decide), hs38'_s10])
        (by rw [hs45c_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide), hs38'_s11])
        hs45c_t3
      have hm1_le : wotsMaxDigit (2 * p + 1) ≤ 127 := by unfold wotsMaxDigit; split_ifs <;> omega
      refine RunsP.bind
        (hdo1.conseq (fun _ _ h => h) (by omega) (by
          have h1 : (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsMaxDigit (2 * p + 1) ≤
              (10 + ORACLE_QUERY_RISCV_CYCLES) * 127 := Nat.mul_le_mul_left _ hm1_le
          omega)) ?_
      intro r1 s45' hs45'
      rcases hs45' with ⟨hs45'_pc, hs45'_sp, hs45'_s6, hs45'_s78, hs45'_s10, hs45'_e0, hs45'_e1,
        hs45'_cap1, hs45'_reg, hs45'_agree⟩
      -- [45] ADDI sp+16; [46] ADDI s9+1; [47] ADDI t1=11; [48] BNE s9, t1, -140 (taken -> [13]!)
      rw [show 4 + (k' + 1) * WLG_PAIR_STEPS = (((((k' + 1) * WLG_PAIR_STEPS) + 1) + 1) + 1) + 1 by omega,
          show 4 + (k' + 1) * WLG_PAIR_CYCS = (((((k' + 1) * WLG_PAIR_CYCS) + 1) + 1) + 1) + 1 by omega]
      refine RunsP.step_alu hcodeM (k := 45) rfl hs45'_pc (by omega) trivial (by decide) rfl ?_
      set s46 := execInstrBr s45' (.ADDI rSp rSp (imm12 16))
      have hs46_pc : s46.pc = BitVec.ofNat 64 (base + 4 * 46) := by
        simp only [s46, execInstrBr, hs45'_pc, pc_setPC, bv64_add_4_mul base 45 (by omega)]
      refine RunsP.step_alu hcodeM (k := 46) rfl hs46_pc (by omega) trivial (by decide) rfl ?_
      set s47 := execInstrBr s46 (.ADDI rS9 rS9 (imm12 1))
      have hs47_pc : s47.pc = BitVec.ofNat 64 (base + 4 * 47) := by
        simp only [s47, execInstrBr, hs46_pc, pc_setPC, bv64_add_4_mul base 46 (by omega)]
      refine RunsP.step_alu hcodeM (k := 47) rfl hs47_pc (by omega) trivial (by decide) rfl ?_
      set s48 := execInstrBr s47 (.ADDI rT1 rZero (imm12 11))
      have hs48_pc : s48.pc = BitVec.ofNat 64 (base + 4 * 48) := by
        simp only [s48, execInstrBr, hs47_pc, pc_setPC, bv64_add_4_mul base 47 (by omega)]
      have hs45'_s9 : s45'.getReg rS9 = BitVec.ofNat 64 p := by
        rw [hs45'_reg rS9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs45c_reg rS9 (by decide) (by decide) (by decide) (by decide) (by decide), hs38'_s9]
      have hs48_s9 : s48.getReg rS9 = BitVec.ofNat 64 (p + 1) := by
        simp only [s48, s47, s46, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT1 ≠ rS9 by decide), reg_eq_get (show rS9 ≠ .x0 by decide),
          reg_ne_get (show rSp ≠ rS9 by decide), hs45'_s9, sext12_nat 1 (by decide),
          bv64_add_ofNat p 1 (by omega)]
      have hs48_t1 : s48.getReg rT1 = BitVec.ofNat 64 11 := by
        simp only [s48, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 11 (by decide)]
      have hbne11 : (BitVec.ofNat 64 (p + 1) != BitVec.ofNat 64 11) = true := by
        rw [bv64_bne_iff (p + 1) 11 (by omega) (by decide)]; simp; omega
      refine RunsP.step_alu hcodeM (k := 48) rfl hs48_pc (by omega) (by trivial) (by decide) rfl ?_
      set s_next := execInstrBr s48 (.BNE rS9 rT1 (imm13 (-140)))
      have hs_next_pc : s_next.pc = BitVec.ofNat 64 (base + 4 * 13) := by
        simp only [s_next, execInstrBr, hs48_s9, hs48_t1, hbne11, ↓reduceIte, pc_setPC, hs48_pc]
        rw [bv64_add_sext13 (base + 4 * 48) (-140) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs_next_reg : ∀ r, r ≠ rSp → r ≠ rS9 → r ≠ rT1 → s_next.getReg r = s45'.getReg r := fun r h1 h2 h3 => by
        simp only [s_next, execInstrBr, hs48_s9, hs48_t1, hbne11, ↓reduceIte, MachineState.getReg_setPC]
        simp only [s48, s47, s46, execInstrBr, MachineState.getReg_setPC, reg_ne_get h3.symm,
          reg_ne_get h2.symm, reg_ne_get h1.symm]
      have hs_next_mem : ∀ a, s_next.getMem a = s45'.getMem a := fun a => by
        simp only [s_next, execInstrBr, hs48_s9, hs48_t1, hbne11, ↓reduceIte, MachineState.getMem_setPC]
        simp only [s48, s47, s46, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs_next_agree_full : MemAgree (fun a => OutsideScratch a ∧ Outside 0x2400 0x2580 a ∧
          Outside (sp1 - 40) sp1 a ∧ (capBase = 0 ∨ Outside capBase (capBase + 336) a)) s s_next := by
        intro a ha
        have ha2 : OutsideScratch a.toNat ∧ Outside (sp2 - 24) sp2 a.toNat ∧
            Outside (0x2410 + 16 * (2 * p) + 16) (0x2410 + 16 * (2 * p) + 16 + 16) a.toNat ∧
            (cap1 = 0 ∨ Outside cap1 (cap1 + 16) a.toNat) := by
          refine ⟨ha.1, by have := ha.2.2.1; dsimp [Outside] at this ⊢; omega,
            by have := ha.2.1; dsimp [Outside] at this ⊢; omega, ?_⟩
          rcases ha.2.2.2 with rfl | ho
          · left; rw [hcap1_eq]; simp
          · by_cases hb : capBase = 0
            · left; rw [hcap1_eq]; simp [hb]
            · right; rw [hcap1_eq, if_neg hb]; dsimp [Outside] at ho ⊢; omega
        rw [hs_next_mem, hs45'_agree a ha2, hs45c_mem, hs38'_agree_full a ha]
      have hrec := ih (p + 1) (Nat.succ_pos k') (by omega)
        (Function.update (Function.update ends ⟨2 * p, hj0⟩ r0.1) ⟨2 * p + 1, hj1⟩ r1.1)
        (Function.update (Function.update caps ⟨2 * p, hj0⟩ r0.2) ⟨2 * p + 1, hj1⟩ r1.2)
        s_next hs_next_pc
        (by rw [hs_next_reg rGp (by decide) (by decide) (by decide),
              hs45'_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs45c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide), hs38'_gp])
        (by simp only [s_next, execInstrBr, hs48_s9, hs48_t1, hbne11, ↓reduceIte, MachineState.getReg_setPC]
            simp only [s48, s47, s46, execInstrBr, MachineState.getReg_setPC,
              reg_ne_get (show rT1 ≠ rSp by decide), reg_ne_get (show rS9 ≠ rSp by decide),
              reg_eq_get (show rSp ≠ .x0 by decide), hs45'_sp, sext12_nat 16 (by decide),
              bv64_add_ofNat sp2 16 (by omega)]
            exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hs_next_reg rS4 (by decide) (by decide) (by decide),
              hs45'_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs45c_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide), hs38'_s4])
        (by rw [hs_next_reg rS6 (by decide) (by decide) (by decide), hs45'_s6]
            apply congrArg (BitVec.ofNat 64)
            rw [hcap1_eq]; by_cases hb : capBase = 0
            · simp [hb]
            · rcases hcap_disj with rfl | hcd
              · exact absurd rfl hb
              · simp only [if_neg hb]; rw [if_neg (by omega)]; omega)
        (fun hne0 => by
          rw [hs_next_reg rS7 (by decide) (by decide) (by decide),
              hs_next_reg rS8 (by decide) (by decide) (by decide)]
          have h1 := hs45'_s78 (fun h => hne0 (hcap1_zero.mp h))
          simpa [show 2 * p + 1 + 1 = 2 * (p + 1) by omega] using h1)
        (by simp only [s_next, execInstrBr, hs48_t1, hbne11, ↓reduceIte, MachineState.getReg_setPC, hs48_s9])
        (by rw [hs_next_reg rS10 (by decide) (by decide) (by decide), hs45'_s10]
            exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hs_next_reg rS11 (by decide) (by decide) (by decide),
              hs45'_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs45c_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide), hs38'_s11])
        (by rw [hs_next_agree_full 0#64 (by
              refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide,
                by dsimp [Outside]; decide, by dsimp [Outside]; omega, ?_⟩
              rcases hcap_disj with rfl | hcd
              · left; rfl
              · right; dsimp [Outside]; omega), hsk0])
        (by rw [hs_next_agree_full 8#64 (by
              refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide,
                by dsimp [Outside]; decide, by dsimp [Outside]; omega, ?_⟩
              rcases hcap_disj with rfl | hcd
              · left; rfl
              · right; dsimp [Outside]; omega), hsk1])
        (by rw [hs_next_agree_full 16#64 (by
              refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide,
                by dsimp [Outside]; decide, by dsimp [Outside]; omega, ?_⟩
              rcases hcap_disj with rfl | hcd
              · left; rfl
              · right; dsimp [Outside]; omega), hsk2])
        (by rw [hs_next_agree_full 24#64 (by
              refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide,
                by dsimp [Outside]; decide, by dsimp [Outside]; omega, ?_⟩
              rcases hcap_disj with rfl | hcd
              · left; rfl
              · right; dsimp [Outside]; omega), hsk3])
        (fun j hjlt => by
          rw [hs_next_mem, hs_next_mem]
          by_cases heq : j.val = 2 * p + 1
          · have hf : j = ⟨2 * p + 1, hj1⟩ := Fin.ext heq; subst hf
            simp only [Function.update_self]
            simpa [show 0x2410 + 16 * (2 * p) + 16 = 0x2410 + 16 * (2 * p + 1) by omega] using
              And.intro hs45'_e0 hs45'_e1
          · have hne : j ≠ ⟨2 * p + 1, hj1⟩ := fun h => heq (congrArg Fin.val h)
            simp only [Function.update_of_ne hne]
            have hjlt' : j.val < 2 * p + 1 := by omega
            have ha_e : ∀ o : Nat, o ≤ 8 →
                OutsideScratch (0x2410 + 16 * j.val + o) ∧ Outside (sp2 - 24) sp2 (0x2410 + 16 * j.val + o) ∧
                Outside (0x2410 + 16 * (2 * p) + 16) (0x2410 + 16 * (2 * p) + 16 + 16) (0x2410 + 16 * j.val + o) ∧
                (cap1 = 0 ∨ Outside cap1 (cap1 + 16) (0x2410 + 16 * j.val + o)) := fun o ho => by
              refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
                by dsimp [Outside]; omega, by dsimp [Outside]; omega, ?_⟩
              rcases hcap1_disj with h0 | hcd
              · left; exact h0
              · right; dsimp [Outside]; omega
            rw [hs45'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using ha_e 0 (by omega)),
                hs45'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha_e 8 (by omega)),
                hs45c_mem, hs45c_mem]
            exact hs38'_ends j hjlt')
        (fun hne0 j hjlt => by
          rw [hs_next_mem, hs_next_mem]
          rcases hcap_disj with rfl | hcd
          · exact absurd rfl hne0
          have hc1_ne : cap1 ≠ 0 := fun h => hne0 (hcap1_zero.mp h)
          have hc1_val : cap1 = capBase + 16 * (2 * p + 1) := by rw [hcap1_eq, if_neg hne0]
          by_cases heq : j.val = 2 * p + 1
          · have hf : j = ⟨2 * p + 1, hj1⟩ := Fin.ext heq; subst hf
            simp only [Function.update_self]; rw [← hc1_val]; exact hs45'_cap1 hc1_ne
          · have hne : j ≠ ⟨2 * p + 1, hj1⟩ := fun h => heq (congrArg Fin.val h)
            simp only [Function.update_of_ne hne]
            have hjlt' : j.val < 2 * p + 1 := by omega
            have ha_c : ∀ o : Nat, o ≤ 8 →
                OutsideScratch (capBase + 16 * j.val + o) ∧ Outside (sp2 - 24) sp2 (capBase + 16 * j.val + o) ∧
                Outside (0x2410 + 16 * (2 * p) + 16) (0x2410 + 16 * (2 * p) + 16 + 16) (capBase + 16 * j.val + o) ∧
                (cap1 = 0 ∨ Outside cap1 (cap1 + 16) (capBase + 16 * j.val + o)) := fun o ho => by
              refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
                by dsimp [Outside]; omega, by dsimp [Outside]; omega,
                Or.inr (by dsimp [Outside]; rw [hc1_val]; omega)⟩
            rw [hs45'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using ha_c 0 (by omega)),
                hs45'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha_c 8 (by omega)),
                hs45c_mem, hs45c_mem]
            exact hs38'_caps hne0 j hjlt')
      refine hrec.conseq_post fun res s' hs' => ?_
      rcases hs' with ⟨hpc', hgp', hsp', hs4', hs11', hends', hcaps', hs35', hmem'⟩
      refine ⟨hpc', hgp', hsp', hs4', hs11', hends', hcaps', ?_, hs_next_agree_full.trans hmem'⟩
      intro r hr
      rw [hs35' r hr]
      rcases hr with rfl | rfl
      · rw [hs_next_reg rS3 (by decide) (by decide) (by decide),
          hs45'_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs45c_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide),
          hs38'_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs38_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs29'_reg rS3 (by decide) (by decide) (by decide) (by decide),
          hs29_reg rS3 (by decide) (by decide) (by decide)]
      · rw [hs_next_reg rS5 (by decide) (by decide) (by decide),
          hs45'_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs45c_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide),
          hs38'_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs38_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs29'_reg rS5 (by decide) (by decide) (by decide) (by decide),
          hs29_reg rS5 (by decide) (by decide) (by decide)]

/-- Full specification of `subWotsLeafGen`: computes `Spec.wotsLeafGen`, storing the leaf node in
`(s0, s1)` and (when `capPtr ≠ 0`) the 21 captured intermediate nodes at `[capPtr, capPtr + 336)`.
Preserves `sp, gp, s3..s11` and all memory satisfying `OutsideWlg sp0 capPtr`. -/
theorem subWotsLeafGen_runs {img : Image}
    {base baseH1 baseWC retPC layer tree leaf sp0 capPtr : Nat}
    {offHash1 offWotsChain : Int} {sk : SecretKey} {d : Node} {s : MachineState}
    (hcode : CodeAt img base (subWotsLeafGen offHash1 offWotsChain))
    (hcodeH1 : CodeAt img baseH1 subHash1)
    (hcodeWC : CodeAt img baseWC subWotsChain)
    (hbase : base + 464 < 2 ^ 64) (hbaseH1 : baseH1 + 24 < 2 ^ 64) (hbaseWC : baseWC + 88 < 2 ^ 64)
    (hoffH1 : ((base : Int) + offHash1) = (baseH1 : Int))
    (hoffH1_bd : -(2 ^ 20 : Int) ≤ offHash1 - 112 ∧ offHash1 - 112 < 2 ^ 20)
    (hoffWC : ((base : Int) + offWotsChain) = (baseWC : Int))
    (hoffWC_bd1 : -(2 ^ 20 : Int) ≤ offWotsChain - 288 - 116 ∧ offWotsChain - 288 - 116 < 2 ^ 20)
    (hoffWC_bd2 : -(2 ^ 20 : Int) ≤ offWotsChain - 288 - 148 ∧ offWotsChain - 288 - 148 < 2 ^ 20)
    (hbase_al : base % 2 = 0) (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hl : layer < 256) (hleaf : leaf < 65536) (htree : tree < 2 ^ 64)
    (hsp_al : sp0 % 8 = 0) (hsp_lo : 0x30000 + 96 ≤ sp0) (hsp_hi : sp0 ≤ MEMORY_BYTES)
    (hcap_al : capPtr % 8 = 0) (hcap_disj : capPtr = 0 ∨ (32 ≤ capPtr ∧ capPtr + 336 ≤ 0x2000))
    (hpc : s.pc = BitVec.ofNat 64 base)
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hra : s.getReg rRa = BitVec.ofNat 64 retPC)
    (hsp : s.getReg rSp = BitVec.ofNat 64 sp0)
    (hs3 : s.getReg rS3 = BitVec.ofNat 64 layer)
    (hs4 : s.getReg rS4 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg rS5 = BitVec.ofNat 64 leaf)
    (hs6 : s.getReg rS6 = BitVec.ofNat 64 capPtr)
    (hs7 : capPtr ≠ 0 → s.getReg rS7 = nodeLo d)
    (hs8 : capPtr ≠ 0 → s.getReg rS8 = nodeHi d)
    (hsk0 : s.getMem 0x0#64 = wordOf256 sk 0)
    (hsk1 : s.getMem 0x8#64 = wordOf256 sk 1)
    (hsk2 : s.getMem 0x10#64 = wordOf256 sk 2)
    (hsk3 : s.getMem 0x18#64 = wordOf256 sk 3) :
    RunsP img s
      (wotsLeafGen layer tree leaf sk (if capPtr = 0 then fun _ => 0 else fun j => wotsDigit d j.val))
      (fun res s' =>
        s'.pc = BitVec.ofNat 64 retPC ∧
        s'.getReg rS0 = nodeLo res.1 ∧
        s'.getReg rS1 = nodeHi res.1 ∧
        (capPtr ≠ 0 → ∀ j : Fin WOTS_LEN,
          s'.getMem (BitVec.ofNat 64 (capPtr + 16 * j.val)) = nodeLo (res.2 j) ∧
          s'.getMem (BitVec.ofNat 64 (capPtr + 16 * j.val + 8)) = nodeHi (res.2 j)) ∧
        (∀ r, r = rSp ∨ r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS6 ∨ r = rS7 ∨ r = rS8 ∨
              r = rS9 ∨ r = rS10 ∨ r = rS11 → s'.getReg r = s.getReg r) ∧
        MemAgree (OutsideWlg sp0 capPtr) s s')
      WLG_MAX_STEPS WLG_MAX_CYCS := by
  have hcodeM : CodeAt img base (wlgMain offHash1) := CodeAt.append_left hcode
  have hcodeD : CodeAt img (base + 288) (wlgDoOne (offWotsChain - 288)) := by
    have h := CodeAt.append_right hcode
    simpa [wlgMain] using h
  set sp1 := sp0 - 56
  have hsp0_lt : sp0 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hsp_hi; omega
  have hsp1_eq : sp1 + 56 = sp0 := by omega
  have hbd_q6 : 0x2400 + 8 ≤ MEMORY_BYTES ∧ 0x2408 + 8 ≤ MEMORY_BYTES ∧
      0x2560 + 8 ≤ MEMORY_BYTES ∧ 0x2568 + 8 ≤ MEMORY_BYTES ∧
      0x2570 + 8 ≤ MEMORY_BYTES ∧ 0x2578 + 8 ≤ MEMORY_BYTES ∧
      0x2400 + 384 ≤ MEMORY_BYTES ∧ 0x2040 + 32 ≤ MEMORY_BYTES ∧
      0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  rw [show WLG_MAX_STEPS =
        (((((((((((((11 * WLG_PAIR_STEPS + 23) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
        dsimp [WLG_MAX_STEPS]; omega,
      show WLG_MAX_CYCS =
        (((((((((((((11 * WLG_PAIR_CYCS + (22 + 6 * ORACLE_QUERY_RISCV_CYCLES)) + 1) + 1) + 1) + 1) + 1) +
          1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by dsimp [WLG_MAX_CYCS]; omega]
  -- [0..12] Prologue: ADDI sp-56, SD ra/s6..s11, init s9=0, s10=0x2410, s11=base_ll
  refine RunsP.step_alu hcodeM (k := 0) rfl (by simpa using hpc) (by omega) trivial (by decide) rfl ?_
  set s1 := execInstrBr s (.ADDI rSp rSp (imm12 (-56)))
  have hs1_pc : s1.pc = BitVec.ofNat 64 (base + 4 * 1) := by
    simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4 base (by omega)]
  have hs1_sp : s1.getReg rSp = BitVec.ofNat 64 sp1 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rSp ≠ .x0 by decide), hsp]
    rw [bv64_add_sext12 sp0 (-56) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  refine RunsP.step_sd hcodeM (k := 1) (addr := sp1) rfl hs1_pc (by omega)
    (by rw [hs1_sp, sext12_nat 0 (by decide), bv64_add_ofNat sp1 0 (by omega), Nat.add_zero])
    (by omega) (by omega) ?_
  set s2 := (s1.setMem (BitVec.ofNat 64 sp1) (s1.getReg rRa)).setPC (s1.pc + 4)
  have hs2_pc : s2.pc = BitVec.ofNat 64 (base + 4 * 2) := by
    simp only [s2, hs1_pc, pc_setPC, bv64_add_4_mul base 1 (by omega)]
  refine RunsP.step_sd hcodeM (k := 2) (addr := sp1 + 8) rfl hs2_pc (by omega)
    (by simp only [s2, MachineState.getReg_setPC, getReg_setMem, hs1_sp, sext12_nat 8 (by decide),
          bv64_add_ofNat sp1 8 (by omega)])
    (by omega) (by omega) ?_
  set s3 := (s2.setMem (BitVec.ofNat 64 (sp1 + 8)) (s2.getReg rS6)).setPC (s2.pc + 4)
  have hs3_pc : s3.pc = BitVec.ofNat 64 (base + 4 * 3) := by
    simp only [s3, hs2_pc, pc_setPC, bv64_add_4_mul base 2 (by omega)]
  refine RunsP.step_sd hcodeM (k := 3) (addr := sp1 + 16) rfl hs3_pc (by omega)
    (by simp only [s3, s2, MachineState.getReg_setPC, getReg_setMem, hs1_sp, sext12_nat 16 (by decide),
          bv64_add_ofNat sp1 16 (by omega)])
    (by omega) (by omega) ?_
  set s4 := (s3.setMem (BitVec.ofNat 64 (sp1 + 16)) (s3.getReg rS7)).setPC (s3.pc + 4)
  have hs4_pc : s4.pc = BitVec.ofNat 64 (base + 4 * 4) := by
    simp only [s4, hs3_pc, pc_setPC, bv64_add_4_mul base 3 (by omega)]
  refine RunsP.step_sd hcodeM (k := 4) (addr := sp1 + 24) rfl hs4_pc (by omega)
    (by simp only [s4, s3, s2, MachineState.getReg_setPC, getReg_setMem, hs1_sp, sext12_nat 24 (by decide),
          bv64_add_ofNat sp1 24 (by omega)])
    (by omega) (by omega) ?_
  set s5 := (s4.setMem (BitVec.ofNat 64 (sp1 + 24)) (s4.getReg rS8)).setPC (s4.pc + 4)
  have hs5_pc : s5.pc = BitVec.ofNat 64 (base + 4 * 5) := by
    simp only [s5, hs4_pc, pc_setPC, bv64_add_4_mul base 4 (by omega)]
  refine RunsP.step_sd hcodeM (k := 5) (addr := sp1 + 32) rfl hs5_pc (by omega)
    (by simp only [s5, s4, s3, s2, MachineState.getReg_setPC, getReg_setMem, hs1_sp, sext12_nat 32 (by decide),
          bv64_add_ofNat sp1 32 (by omega)])
    (by omega) (by omega) ?_
  set s6 := (s5.setMem (BitVec.ofNat 64 (sp1 + 32)) (s5.getReg rS9)).setPC (s5.pc + 4)
  have hs6_pc : s6.pc = BitVec.ofNat 64 (base + 4 * 6) := by
    simp only [s6, hs5_pc, pc_setPC, bv64_add_4_mul base 5 (by omega)]
  refine RunsP.step_sd hcodeM (k := 6) (addr := sp1 + 40) rfl hs6_pc (by omega)
    (by simp only [s6, s5, s4, s3, s2, MachineState.getReg_setPC, getReg_setMem, hs1_sp, sext12_nat 40 (by decide),
          bv64_add_ofNat sp1 40 (by omega)])
    (by omega) (by omega) ?_
  set s7 := (s6.setMem (BitVec.ofNat 64 (sp1 + 40)) (s6.getReg rS10)).setPC (s6.pc + 4)
  have hs7_pc : s7.pc = BitVec.ofNat 64 (base + 4 * 7) := by
    simp only [s7, hs6_pc, pc_setPC, bv64_add_4_mul base 6 (by omega)]
  refine RunsP.step_sd hcodeM (k := 7) (addr := sp1 + 48) rfl hs7_pc (by omega)
    (by simp only [s7, s6, s5, s4, s3, s2, MachineState.getReg_setPC, getReg_setMem, hs1_sp, sext12_nat 48 (by decide),
          bv64_add_ofNat sp1 48 (by omega)])
    (by omega) (by omega) ?_
  set s8 := (s7.setMem (BitVec.ofNat 64 (sp1 + 48)) (s7.getReg rS11)).setPC (s7.pc + 4)
  have hs8_pc : s8.pc = BitVec.ofNat 64 (base + 4 * 8) := by
    simp only [s8, hs7_pc, pc_setPC, bv64_add_4_mul base 7 (by omega)]
  refine RunsP.step_alu hcodeM (k := 8) rfl hs8_pc (by omega) trivial (by decide) rfl ?_
  set s9 := execInstrBr s8 (.ADDI rS9 rZero (imm12 0))
  have hs9_pc : s9.pc = BitVec.ofNat 64 (base + 4 * 9) := by
    simp only [s9, execInstrBr, hs8_pc, pc_setPC, bv64_add_4_mul base 8 (by omega)]
  refine RunsP.step_alu hcodeM (k := 9) rfl hs9_pc (by omega) trivial (by decide) rfl ?_
  set s10 := execInstrBr s9 (.ADDI rS10 rGp (imm12 1040))
  have hs10_pc : s10.pc = BitVec.ofNat 64 (base + 4 * 10) := by
    simp only [s10, execInstrBr, hs9_pc, pc_setPC, bv64_add_4_mul base 9 (by omega)]
  refine RunsP.step_alu hcodeM (k := 10) rfl hs10_pc (by omega) trivial (by decide) rfl ?_
  set s11 := execInstrBr s10 (.SLLI rS11 rS3 8#6)
  have hs11_pc : s11.pc = BitVec.ofNat 64 (base + 4 * 11) := by
    simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul base 10 (by omega)]
  refine RunsP.step_alu hcodeM (k := 11) rfl hs11_pc (by omega) trivial (by decide) rfl ?_
  set s12 := execInstrBr s11 (.SLLI rT1 rS5 16#6)
  have hs12_pc : s12.pc = BitVec.ofNat 64 (base + 4 * 12) := by
    simp only [s12, execInstrBr, hs11_pc, pc_setPC, bv64_add_4_mul base 11 (by omega)]
  refine RunsP.step_alu hcodeM (k := 12) rfl hs12_pc (by omega) trivial (by decide) rfl ?_
  set s13 := execInstrBr s12 (.OR rS11 rS11 rT1)
  have hs13_pc : s13.pc = BitVec.ofNat 64 (base + 4 * 13) := by
    simp only [s13, execInstrBr, hs12_pc, pc_setPC, bv64_add_4_mul base 12 (by omega)]
  have hs13_reg : ∀ r, r ≠ rSp → r ≠ rS9 → r ≠ rS10 → r ≠ rS11 → r ≠ rT1 →
      s13.getReg r = s.getReg r := fun r h1 h2 h3 h4 h5 => by
    simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg_setPC, getReg_setMem, reg_ne_get h4.symm, reg_ne_get h5.symm,
      reg_ne_get h3.symm, reg_ne_get h2.symm, reg_ne_get h1.symm]
  have hs13_sp : s13.getReg rSp = BitVec.ofNat 64 sp1 := by
    simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstrBr,
      MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rS11 ≠ rSp by decide),
      reg_ne_get (show rT1 ≠ rSp by decide), reg_ne_get (show rS10 ≠ rSp by decide),
      reg_ne_get (show rS9 ≠ rSp by decide), hs1_sp]
  have hs13_s9 : s13.getReg rS9 = BitVec.ofNat 64 0 := by
    simp only [s13, s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rS11 ≠ rS9 by decide), reg_ne_get (show rT1 ≠ rS9 by decide),
      reg_ne_get (show rS10 ≠ rS9 by decide), reg_eq_get (show rS9 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 0 (by decide)]
  have hs13_s10 : s13.getReg rS10 = BitVec.ofNat 64 (0x2410 + 16 * (2 * 0)) := by
    simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rS11 ≠ rS10 by decide),
      reg_ne_get (show rT1 ≠ rS10 by decide), reg_eq_get (show rS10 ≠ .x0 by decide),
      reg_ne_get (show rS9 ≠ rGp by decide), reg_ne_get (show rSp ≠ rGp by decide),
      hgp, sext12_nat 1040 (by decide), bv64_add_ofNat GP_BASE 1040 (by decide),
      Nat.mul_zero, Nat.add_zero]
  have hs13_s11 : s13.getReg rS11 = ((BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)) := by
    simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg_setPC, getReg_setMem, reg_eq_get (show rS11 ≠ .x0 by decide),
      reg_ne_get (show rT1 ≠ rS11 by decide), reg_eq_get (show rT1 ≠ .x0 by decide),
      reg_ne_get (show rS11 ≠ rS5 by decide), reg_ne_get (show rS10 ≠ rS5 by decide),
      reg_ne_get (show rS9 ≠ rS5 by decide), reg_ne_get (show rSp ≠ rS5 by decide),
      reg_ne_get (show rS10 ≠ rS3 by decide), reg_ne_get (show rS9 ≠ rS3 by decide),
      reg_ne_get (show rSp ≠ rS3 by decide), hs3, hs5, show (8#6 : BitVec 6).toNat = 8 by decide,
      show (16#6 : BitVec 6).toNat = 16 by decide]
  have hs13_agree : MemAgree (Outside sp1 sp0) s s13 := by
    intro a ha
    have hne : ∀ o : Nat, o < 56 → a ≠ BitVec.ofNat 64 (sp1 + o) := fun o ho h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; dsimp [Outside] at ha; omega
    simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (hne 48 (by decide)),
      MachineState.getMem_setMem_ne (hne 40 (by decide)),
      MachineState.getMem_setMem_ne (hne 32 (by decide)),
      MachineState.getMem_setMem_ne (hne 24 (by decide)),
      MachineState.getMem_setMem_ne (hne 16 (by decide)),
      MachineState.getMem_setMem_ne (hne 8 (by decide)),
      MachineState.getMem_setMem_ne (by simpa using hne 0 (by decide))]
  have hs13_saved :
      s13.getMem (BitVec.ofNat 64 sp1) = s.getReg rRa ∧
      s13.getMem (BitVec.ofNat 64 (sp1 + 8)) = s.getReg rS6 ∧
      s13.getMem (BitVec.ofNat 64 (sp1 + 16)) = s.getReg rS7 ∧
      s13.getMem (BitVec.ofNat 64 (sp1 + 24)) = s.getReg rS8 ∧
      s13.getMem (BitVec.ofNat 64 (sp1 + 32)) = s.getReg rS9 ∧
      s13.getMem (BitVec.ofNat 64 (sp1 + 40)) = s.getReg rS10 ∧
      s13.getMem (BitVec.ofNat 64 (sp1 + 48)) = s.getReg rS11 := by
    have hne : ∀ a b : Nat, a ≠ b → a < 56 → b < 56 →
        BitVec.ofNat 64 (sp1 + a) ≠ BitVec.ofNat 64 (sp1 + b) := fun a b hab ha hb =>
      bv64_ne_ofNat (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by simpa using hne 0 48 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (by simpa using hne 0 40 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (by simpa using hne 0 32 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (by simpa using hne 0 24 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (by simpa using hne 0 16 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (by simpa using hne 0 8 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rRa by decide)]
    · simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (hne 8 48 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 8 40 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 8 32 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 8 24 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 8 16 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rSp ≠ rS6 by decide)]
    · simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (hne 16 48 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 16 40 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 16 32 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 16 24 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rSp ≠ rS7 by decide)]
    · simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (hne 24 48 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 24 40 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 24 32 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rSp ≠ rS8 by decide)]
    · simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (hne 32 48 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 32 40 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rSp ≠ rS9 by decide)]
    · simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (hne 40 48 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rSp ≠ rS10 by decide)]
    · simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rSp ≠ rS11 by decide)]
  -- Unfold `wotsLeafGen` and run `wlg_pair_loop_runs`!
  unfold wotsLeafGen
  refine RunsP.bind
    (wlg_pair_loop_runs hcodeM hcodeD hcodeH1 hcodeWC hbase hbaseH1 hbaseWC hoffH1 hoffH1_bd
      hoffWC hoffWC_bd1 hoffWC_bd2 hbase_al hl hleaf htree (by omega) (by omega) (by omega)
      hcap_al hcap_disj 11 0 (by decide) (by decide) (fun _ => 0) (fun _ => 0) s13 hs13_pc
      (by rw [hs13_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
      hs13_sp
      (by rw [hs13_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide), hs4])
      (by rw [hs13_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide), hs6]
          apply congrArg (BitVec.ofNat 64); split_ifs <;> omega)
      (fun hne0 => by
        rw [hs13_reg rS7 (by decide) (by decide) (by decide) (by decide) (by decide),
            hs13_reg rS8 (by decide) (by decide) (by decide) (by decide) (by decide)]
        simpa [wotsBitOffset] using And.intro (hs7 hne0) (hs8 hne0))
      hs13_s9 hs13_s10 hs13_s11
      (by rw [hs13_agree 0#64 (by dsimp [Outside]; omega), hsk0])
      (by rw [hs13_agree 8#64 (by dsimp [Outside]; omega), hsk1])
      (by rw [hs13_agree 16#64 (by dsimp [Outside]; omega), hsk2])
      (by rw [hs13_agree 24#64 (by dsimp [Outside]; omega), hsk3])
      (fun _ h => by omega) (fun _ _ h => by omega)) ?_
  intro pair s49 hs49
  rcases hs49 with ⟨hs49_pc, hs49_gp, hs49_sp, hs49_s4, hs49_s11, hs49_ends, hs49_caps, hs49_s35, hs49_agree⟩
  -- [49..60] Fill QBUF6 header + zero padding, ECALL (6 blocks = 384 bytes) for `qWotsCompress`!
  have hbl6 : (qWotsCompress layer tree leaf pair.1).blocks = 6 := rfl
  rw [show (23 : Nat) = ((((((((((((((((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) +
        1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
      show 22 + 6 * ORACLE_QUERY_RISCV_CYCLES =
        ((((((((((((((((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) +
          ORACLE_QUERY_RISCV_CYCLES * (qWotsCompress layer tree leaf pair.1).blocks) + 1) + 1) + 1) +
          1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by rw [hbl6]; ring_nf]
  refine RunsP.step_alu hcodeM (k := 49) rfl hs49_pc (by omega) trivial (by decide) rfl ?_
  set s50 := execInstrBr s49 (.ORI rT1 rS11 (imm12 10))
  have hs50_pc : s50.pc = BitVec.ofNat 64 (base + 4 * 50) := by
    simp only [s50, execInstrBr, hs49_pc, pc_setPC, bv64_add_4_mul base 49 (by omega)]
  have hs50_t1 : s50.getReg rT1 = hdr0 10 layer leaf 0 := by
    simp only [s50, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      hs49_s11, sext12_nat 10 (by decide)]
    exact hdr0_ll_or0 10 layer leaf (by decide) hl hleaf
  have hs50_reg : ∀ r, r ≠ rT1 → s50.getReg r = s49.getReg r := fun r hr => by
    simp only [s50, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
  have hs50_mem : ∀ a, s50.getMem a = s49.getMem a := fun a => by
    simp only [s50, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine RunsP.step_sd hcodeM (k := 50) rfl hs50_pc (by omega)
    (by rw [hs50_reg rGp (by decide), hs49_gp, sext12_nat 1024 (by decide), bv64_add_ofNat GP_BASE 1024 (by decide)])
    (by decide) hbd_q6.1 ?_
  set s51 := (s50.setMem 0x2400#64 (s50.getReg rT1)).setPC (s50.pc + 4)
  have hs51_pc : s51.pc = BitVec.ofNat 64 (base + 4 * 51) := by
    simp only [s51, hs50_pc, pc_setPC, bv64_add_4_mul base 50 (by omega)]
  refine RunsP.step_sd hcodeM (k := 51) rfl hs51_pc (by omega)
    (by simp only [s51, MachineState.getReg_setPC, getReg_setMem, hs50_reg rGp (by decide), hs49_gp,
          sext12_nat 1032 (by decide), bv64_add_ofNat GP_BASE 1032 (by decide)])
    (by decide) hbd_q6.2.1 ?_
  set s52 := (s51.setMem 0x2408#64 (s51.getReg rS4)).setPC (s51.pc + 4)
  have hs52_pc : s52.pc = BitVec.ofNat 64 (base + 4 * 52) := by
    simp only [s52, hs51_pc, pc_setPC, bv64_add_4_mul base 51 (by omega)]
  refine RunsP.step_sd hcodeM (k := 52) rfl hs52_pc (by omega)
    (by simp only [s52, s51, MachineState.getReg_setPC, getReg_setMem, hs50_reg rGp (by decide), hs49_gp,
          sext12_nat 1376 (by decide), bv64_add_ofNat GP_BASE 1376 (by decide)])
    (by decide) hbd_q6.2.2.1 ?_
  set s53 := (s52.setMem 0x2560#64 (s52.getReg rZero)).setPC (s52.pc + 4)
  have hs53_pc : s53.pc = BitVec.ofNat 64 (base + 4 * 53) := by
    simp only [s53, hs52_pc, pc_setPC, bv64_add_4_mul base 52 (by omega)]
  refine RunsP.step_sd hcodeM (k := 53) rfl hs53_pc (by omega)
    (by simp only [s53, s52, s51, MachineState.getReg_setPC, getReg_setMem, hs50_reg rGp (by decide), hs49_gp,
          sext12_nat 1384 (by decide), bv64_add_ofNat GP_BASE 1384 (by decide)])
    (by decide) hbd_q6.2.2.2.1 ?_
  set s54 := (s53.setMem 0x2568#64 (s53.getReg rZero)).setPC (s53.pc + 4)
  have hs54_pc : s54.pc = BitVec.ofNat 64 (base + 4 * 54) := by
    simp only [s54, hs53_pc, pc_setPC, bv64_add_4_mul base 53 (by omega)]
  refine RunsP.step_sd hcodeM (k := 54) rfl hs54_pc (by omega)
    (by simp only [s54, s53, s52, s51, MachineState.getReg_setPC, getReg_setMem, hs50_reg rGp (by decide), hs49_gp,
          sext12_nat 1392 (by decide), bv64_add_ofNat GP_BASE 1392 (by decide)])
    (by decide) hbd_q6.2.2.2.2.1 ?_
  set s55 := (s54.setMem 0x2570#64 (s54.getReg rZero)).setPC (s54.pc + 4)
  have hs55_pc : s55.pc = BitVec.ofNat 64 (base + 4 * 55) := by
    simp only [s55, hs54_pc, pc_setPC, bv64_add_4_mul base 54 (by omega)]
  refine RunsP.step_sd hcodeM (k := 55) rfl hs55_pc (by omega)
    (by simp only [s55, s54, s53, s52, s51, MachineState.getReg_setPC, getReg_setMem, hs50_reg rGp (by decide), hs49_gp,
          sext12_nat 1400 (by decide), bv64_add_ofNat GP_BASE 1400 (by decide)])
    (by decide) hbd_q6.2.2.2.2.2.1 ?_
  set s56 := (s55.setMem 0x2578#64 (s55.getReg rZero)).setPC (s55.pc + 4)
  have hs56_pc : s56.pc = BitVec.ofNat 64 (base + 4 * 56) := by
    simp only [s56, hs55_pc, pc_setPC, bv64_add_4_mul base 55 (by omega)]
  refine RunsP.step_alu hcodeM (k := 56) rfl hs56_pc (by omega) trivial (by decide) rfl ?_
  set s57 := execInstrBr s56 (.ADDI rT0 rZero (imm12 0))
  have hs57_pc : s57.pc = BitVec.ofNat 64 (base + 4 * 57) := by
    simp only [s57, execInstrBr, hs56_pc, pc_setPC, bv64_add_4_mul base 56 (by omega)]
  refine RunsP.step_alu hcodeM (k := 57) rfl hs57_pc (by omega) trivial (by decide) rfl ?_
  set s58 := execInstrBr s57 (.ADDI rA0 rGp (imm12 1024))
  have hs58_pc : s58.pc = BitVec.ofNat 64 (base + 4 * 58) := by
    simp only [s58, execInstrBr, hs57_pc, pc_setPC, bv64_add_4_mul base 57 (by omega)]
  refine RunsP.step_alu hcodeM (k := 58) rfl hs58_pc (by omega) trivial (by decide) rfl ?_
  set s59 := execInstrBr s58 (.ADDI rA1 rZero (imm12 384))
  have hs59_pc : s59.pc = BitVec.ofNat 64 (base + 4 * 59) := by
    simp only [s59, execInstrBr, hs58_pc, pc_setPC, bv64_add_4_mul base 58 (by omega)]
  refine RunsP.step_alu hcodeM (k := 59) rfl hs59_pc (by omega) trivial (by decide) rfl ?_
  set s60 := execInstrBr s59 (.ADDI rA2 rGp (imm12 64))
  have hs60_pc : s60.pc = BitVec.ofNat 64 (base + 4 * 60) := by
    simp only [s60, execInstrBr, hs59_pc, pc_setPC, bv64_add_4_mul base 59 (by omega)]
  have hs60_reg : ∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 →
      s60.getReg r = s49.getReg r := fun r h1 h2 h3 h4 h5 => by
    simp only [s60, s59, s58, s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_ne_get h5.symm, reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h1.symm,
      hs50_reg r h2]
  have hs60_t0 : s60.getReg rT0 = 0#64 := by
    simp only [s60, s59, s58, s57, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rA2 ≠ rT0 by decide), reg_ne_get (show rA1 ≠ rT0 by decide),
      reg_ne_get (show rA0 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 0 (by decide)]
  have hs60_a0 : s60.getReg rA0 = BitVec.ofNat 64 0x2400 := by
    simp only [s60, s59, s58, s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
      reg_eq_get (show rA0 ≠ .x0 by decide), reg_ne_get (show rT0 ≠ rGp by decide),
      hs50_reg rGp (by decide), hs49_gp, sext12_nat 1024 (by decide), bv64_add_ofNat GP_BASE 1024 (by decide)]
  have hs60_a1 : s60.getReg rA1 = BitVec.ofNat 64 384 := by
    simp only [s60, s59, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rA2 ≠ rA1 by decide), reg_eq_get (show rA1 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 384 (by decide)]
  have hs60_a2 : s60.getReg rA2 = BitVec.ofNat 64 0x2040 := by
    simp only [s60, s59, s58, s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_eq_get (show rA2 ≠ .x0 by decide), reg_ne_get (show rA1 ≠ rGp by decide),
      reg_ne_get (show rA0 ≠ rGp by decide), reg_ne_get (show rT0 ≠ rGp by decide),
      hs50_reg rGp (by decide), hs49_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]
  have hs60_val : hashArgumentsValid s60 = true :=
    hashArgumentsValid_of_nat s60 0x2400 384 0x2040 hs60_a0 hs60_a1 hs60_a2
      (by decide) (by decide) (by decide) hbd_q6.2.2.2.2.2.2.1 (by decide) hbd_q6.2.2.2.2.2.2.2.1
  have hs60_mem_ne : ∀ a : Word, a ≠ 0x2400#64 → a ≠ 0x2408#64 → a ≠ 0x2560#64 →
      a ≠ 0x2568#64 → a ≠ 0x2570#64 → a ≠ 0x2578#64 → s60.getMem a = s49.getMem a := by
    intro a h1 h2 h3 h4 h5 h6
    simp only [s60, s59, s58, s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg, MachineState.getMem_setMem_ne h6, MachineState.getMem_setMem_ne h5,
      MachineState.getMem_setMem_ne h4, MachineState.getMem_setMem_ne h3,
      MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1, hs50_mem]
  have hs60_in : hashInput s60 = qWotsCompress layer tree leaf pair.1 := by
    refine hashInput_qbuf6_wots s60 layer tree leaf pair.1 hs60_a0 hs60_a1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [s60, s59, s58, s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2578#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2570#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2568#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2560#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2408#64),
        MachineState.getMem_setMem_eq, hs50_t1]
    · simp only [s60, s59, s58, s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x2578#64),
        MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x2570#64),
        MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x2568#64),
        MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x2560#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
        hs50_reg rS4 (by decide), hs49_s4]
    · intro j
      have hjlt := j.isLt; dsimp [WOTS_LEN] at hjlt
      rw [hs60_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)),
          hs60_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide))]
      exact hs49_ends j
    · simp only [s60, s59, s58, s57, s56, s55, s54, s53, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2560#64 ≠ 0x2578#64),
        MachineState.getMem_setMem_ne (by decide : 0x2560#64 ≠ 0x2570#64),
        MachineState.getMem_setMem_ne (by decide : 0x2560#64 ≠ 0x2568#64),
        MachineState.getMem_setMem_eq, getReg_x0]
    · simp only [s60, s59, s58, s57, s56, s55, s54, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2568#64 ≠ 0x2578#64),
        MachineState.getMem_setMem_ne (by decide : 0x2568#64 ≠ 0x2570#64),
        MachineState.getMem_setMem_eq, getReg_x0]
    · simp only [s60, s59, s58, s57, s56, s55, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2570#64 ≠ 0x2578#64),
        MachineState.getMem_setMem_eq, getReg_x0]
    · simp only [s60, s59, s58, s57, s56, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, MachineState.getMem_setMem_eq, getReg_x0]
  -- [60] ECALL (HASH)
  simp only [hashNode, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  refine RunsP.hash_at hcodeM (k := 60) rfl hs60_pc (by omega) hs60_t0 hs60_val hs60_in fun ans => ?_
  set s61 := writeHash s60 ans
  have hs61_pc : s61.pc = BitVec.ofNat 64 (base + 4 * 61) := by
    rw [pc_writeHash, hs60_pc, bv64_add_4_mul base 60 (by omega)]
  have hs61_gp : s61.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    rw [writeHash_getReg, hs60_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide), hs49_gp]
  have hs61_sp : s61.getReg rSp = BitVec.ofNat 64 sp1 := by
    rw [writeHash_getReg, hs60_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide), hs49_sp]
  have hs61_h0 : s61.getMem 0x2040#64 = nodeLo (hashLoNode ans) := by
    rw [writeHash_getMem_0 s60 ans 0x2040 hs60_a2 hbd_q6.2.2.2.2.2.2.2.1]; exact wordOf256_0_eq_nodeLo ans
  have hs61_h1 : s61.getMem 0x2048#64 = nodeHi (hashLoNode ans) := by
    rw [writeHash_getMem_1 s60 ans 0x2040 hs60_a2 hbd_q6.2.2.2.2.2.2.2.1]; exact wordOf256_1_eq_nodeHi ans
  have hs61_out49 : MemAgree (fun a => OutsideScratch a ∧ Outside 0x2400 0x2580 a) s49 s61 := by
    intro a ha
    have hwh := MemAgree.writeHash (P := fun x => OutsideScratch x ∧ Outside 0x2400 0x2580 x) (ans := ans)
      hs60_a2 hbd_q6.2.2.2.2.2.2.2.1
      (fun h => not_outsideScratch_of_range _ (by decide) (by decide) h.1)
      (fun h => not_outsideScratch_of_range _ (by decide) (by decide) h.1)
      (fun h => not_outsideScratch_of_range _ (by decide) (by decide) h.1)
      (fun h => not_outsideScratch_of_range _ (by decide) (by decide) h.1)
    rw [hwh a ha]
    have hne : ∀ m : Nat, 0x2400 ≤ m → m < 0x2580 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
      have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have := ha.2; dsimp [Outside] at this; omega
    exact hs60_mem_ne a (hne 0x2400 (by decide) (by decide)) (hne 0x2408 (by decide) (by decide))
      (hne 0x2560 (by decide) (by decide)) (hne 0x2568 (by decide) (by decide))
      (hne 0x2570 (by decide) (by decide)) (hne 0x2578 (by decide) (by decide))
  have hs61_saved : ∀ o : Nat, o < 56 → s61.getMem (BitVec.ofNat 64 (sp1 + o)) = s13.getMem (BitVec.ofNat 64 (sp1 + o)) := by
    intro o ho
    have ha : OutsideScratch (sp1 + o) ∧ Outside 0x2400 0x2580 (sp1 + o) :=
      ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega⟩
    have ha49 : OutsideScratch (sp1 + o) ∧ Outside 0x2400 0x2580 (sp1 + o) ∧
        Outside (sp1 - 40) sp1 (sp1 + o) ∧ (capPtr = 0 ∨ Outside capPtr (capPtr + 336) (sp1 + o)) := by
      refine ⟨ha.1, ha.2, by dsimp [Outside]; omega, ?_⟩
      rcases hcap_disj with rfl | hcd
      · left; rfl
      · right; dsimp [Outside]; omega
    rw [hs61_out49 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha),
        hs49_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha49)]
  -- [61..71] LD s0, s1; LD ra, s6..s11 from stack; ADDI sp+56; JALR return!
  refine RunsP.step_ld hcodeM (k := 61) rfl hs61_pc (by omega)
    (by rw [hs61_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
    (by decide) hbd_q6.2.2.2.2.2.2.2.2.1 ?_
  set s62 := (s61.setReg rS0 (s61.getMem 0x2040#64)).setPC (s61.pc + 4)
  have hs62_pc : s62.pc = BitVec.ofNat 64 (base + 4 * 62) := by
    simp only [s62, hs61_pc, pc_setPC, bv64_add_4_mul base 61 (by omega)]
  refine RunsP.step_ld hcodeM (k := 62) rfl hs62_pc (by omega)
    (by simp only [s62, MachineState.getReg_setPC, reg_ne_get (show rS0 ≠ rGp by decide),
          hs61_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)])
    (by decide) hbd_q6.2.2.2.2.2.2.2.2.2 ?_
  set s63 := (s62.setReg rS1 (s62.getMem 0x2048#64)).setPC (s62.pc + 4)
  have hs63_pc : s63.pc = BitVec.ofNat 64 (base + 4 * 63) := by
    simp only [s63, hs62_pc, pc_setPC, bv64_add_4_mul base 62 (by omega)]
  refine RunsP.step_ld hcodeM (k := 63) (addr := sp1) rfl hs63_pc (by omega)
    (by simp only [s63, s62, MachineState.getReg_setPC, reg_ne_get (show rS1 ≠ rSp by decide),
          reg_ne_get (show rS0 ≠ rSp by decide), hs61_sp, sext12_nat 0 (by decide),
          bv64_add_ofNat sp1 0 (by omega), Nat.add_zero])
    (by omega) (by omega) ?_
  set s64 := (s63.setReg rRa (s63.getMem (BitVec.ofNat 64 sp1))).setPC (s63.pc + 4)
  have hs64_pc : s64.pc = BitVec.ofNat 64 (base + 4 * 64) := by
    simp only [s64, hs63_pc, pc_setPC, bv64_add_4_mul base 63 (by omega)]
  refine RunsP.step_ld hcodeM (k := 64) (addr := sp1 + 8) rfl hs64_pc (by omega)
    (by simp only [s64, s63, s62, MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rSp by decide),
          reg_ne_get (show rS1 ≠ rSp by decide), reg_ne_get (show rS0 ≠ rSp by decide),
          hs61_sp, sext12_nat 8 (by decide), bv64_add_ofNat sp1 8 (by omega)])
    (by omega) (by omega) ?_
  set s65 := (s64.setReg rS6 (s64.getMem (BitVec.ofNat 64 (sp1 + 8)))).setPC (s64.pc + 4)
  have hs65_pc : s65.pc = BitVec.ofNat 64 (base + 4 * 65) := by
    simp only [s65, hs64_pc, pc_setPC, bv64_add_4_mul base 64 (by omega)]
  refine RunsP.step_ld hcodeM (k := 65) (addr := sp1 + 16) rfl hs65_pc (by omega)
    (by simp only [s65, s64, s63, s62, MachineState.getReg_setPC, reg_ne_get (show rS6 ≠ rSp by decide),
          reg_ne_get (show rRa ≠ rSp by decide), reg_ne_get (show rS1 ≠ rSp by decide),
          reg_ne_get (show rS0 ≠ rSp by decide), hs61_sp, sext12_nat 16 (by decide),
          bv64_add_ofNat sp1 16 (by omega)])
    (by omega) (by omega) ?_
  set s66 := (s65.setReg rS7 (s65.getMem (BitVec.ofNat 64 (sp1 + 16)))).setPC (s65.pc + 4)
  have hs66_pc : s66.pc = BitVec.ofNat 64 (base + 4 * 66) := by
    simp only [s66, hs65_pc, pc_setPC, bv64_add_4_mul base 65 (by omega)]
  refine RunsP.step_ld hcodeM (k := 66) (addr := sp1 + 24) rfl hs66_pc (by omega)
    (by simp only [s66, s65, s64, s63, s62, MachineState.getReg_setPC, reg_ne_get (show rS7 ≠ rSp by decide),
          reg_ne_get (show rS6 ≠ rSp by decide), reg_ne_get (show rRa ≠ rSp by decide),
          reg_ne_get (show rS1 ≠ rSp by decide), reg_ne_get (show rS0 ≠ rSp by decide),
          hs61_sp, sext12_nat 24 (by decide), bv64_add_ofNat sp1 24 (by omega)])
    (by omega) (by omega) ?_
  set s67 := (s66.setReg rS8 (s66.getMem (BitVec.ofNat 64 (sp1 + 24)))).setPC (s66.pc + 4)
  have hs67_pc : s67.pc = BitVec.ofNat 64 (base + 4 * 67) := by
    simp only [s67, hs66_pc, pc_setPC, bv64_add_4_mul base 66 (by omega)]
  refine RunsP.step_ld hcodeM (k := 67) (addr := sp1 + 32) rfl hs67_pc (by omega)
    (by simp only [s67, s66, s65, s64, s63, s62, MachineState.getReg_setPC, reg_ne_get (show rS8 ≠ rSp by decide),
          reg_ne_get (show rS7 ≠ rSp by decide), reg_ne_get (show rS6 ≠ rSp by decide),
          reg_ne_get (show rRa ≠ rSp by decide), reg_ne_get (show rS1 ≠ rSp by decide),
          reg_ne_get (show rS0 ≠ rSp by decide), hs61_sp, sext12_nat 32 (by decide),
          bv64_add_ofNat sp1 32 (by omega)])
    (by omega) (by omega) ?_
  set s68 := (s67.setReg rS9 (s67.getMem (BitVec.ofNat 64 (sp1 + 32)))).setPC (s67.pc + 4)
  have hs68_pc : s68.pc = BitVec.ofNat 64 (base + 4 * 68) := by
    simp only [s68, hs67_pc, pc_setPC, bv64_add_4_mul base 67 (by omega)]
  refine RunsP.step_ld hcodeM (k := 68) (addr := sp1 + 40) rfl hs68_pc (by omega)
    (by simp only [s68, s67, s66, s65, s64, s63, s62, MachineState.getReg_setPC, reg_ne_get (show rS9 ≠ rSp by decide),
          reg_ne_get (show rS8 ≠ rSp by decide), reg_ne_get (show rS7 ≠ rSp by decide),
          reg_ne_get (show rS6 ≠ rSp by decide), reg_ne_get (show rRa ≠ rSp by decide),
          reg_ne_get (show rS1 ≠ rSp by decide), reg_ne_get (show rS0 ≠ rSp by decide),
          hs61_sp, sext12_nat 40 (by decide), bv64_add_ofNat sp1 40 (by omega)])
    (by omega) (by omega) ?_
  set s69 := (s68.setReg rS10 (s68.getMem (BitVec.ofNat 64 (sp1 + 40)))).setPC (s68.pc + 4)
  have hs69_pc : s69.pc = BitVec.ofNat 64 (base + 4 * 69) := by
    simp only [s69, hs68_pc, pc_setPC, bv64_add_4_mul base 68 (by omega)]
  refine RunsP.step_ld hcodeM (k := 69) (addr := sp1 + 48) rfl hs69_pc (by omega)
    (by simp only [s69, s68, s67, s66, s65, s64, s63, s62, MachineState.getReg_setPC,
          reg_ne_get (show rS10 ≠ rSp by decide), reg_ne_get (show rS9 ≠ rSp by decide),
          reg_ne_get (show rS8 ≠ rSp by decide), reg_ne_get (show rS7 ≠ rSp by decide),
          reg_ne_get (show rS6 ≠ rSp by decide), reg_ne_get (show rRa ≠ rSp by decide),
          reg_ne_get (show rS1 ≠ rSp by decide), reg_ne_get (show rS0 ≠ rSp by decide),
          hs61_sp, sext12_nat 48 (by decide), bv64_add_ofNat sp1 48 (by omega)])
    (by omega) (by omega) ?_
  set s70 := (s69.setReg rS11 (s69.getMem (BitVec.ofNat 64 (sp1 + 48)))).setPC (s69.pc + 4)
  have hs70_pc : s70.pc = BitVec.ofNat 64 (base + 4 * 70) := by
    simp only [s70, hs69_pc, pc_setPC, bv64_add_4_mul base 69 (by omega)]
  refine RunsP.step_alu hcodeM (k := 70) rfl hs70_pc (by omega) trivial (by decide) rfl ?_
  set s71 := execInstrBr s70 (.ADDI rSp rSp (imm12 56))
  have hs71_pc : s71.pc = BitVec.ofNat 64 (base + 4 * 71) := by
    simp only [s71, execInstrBr, hs70_pc, pc_setPC, bv64_add_4_mul base 70 (by omega)]
  refine RunsP.step_alu hcodeM (k := 71) rfl hs71_pc (by omega) trivial (by decide) rfl ?_
  refine RunsP.ret ?_
  have hs71_mem : ∀ a, s71.getMem a = s61.getMem a := fun a => by
    simp only [s71, s70, s69, s68, s67, s66, s65, s64, s63, s62, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [execInstrBr, pc_setPC, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
      MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rRa by decide),
      reg_ne_get (show rS11 ≠ rRa by decide), reg_ne_get (show rS10 ≠ rRa by decide),
      reg_ne_get (show rS9 ≠ rRa by decide), reg_ne_get (show rS8 ≠ rRa by decide),
      reg_ne_get (show rS7 ≠ rRa by decide), reg_ne_get (show rS6 ≠ rRa by decide),
      reg_eq_get (show rRa ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg]
    have h0 := hs61_saved 0 (by decide); simp only [Nat.add_zero] at h0
    rw [h0, hs13_saved.1, hra, sext12_nat 0 (by decide), bv64_add_ofNat retPC 0 (by omega),
      Nat.add_zero, bv64_and_not1 retPC hret_al hret_bd]
  · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
      MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS0 by decide),
      reg_ne_get (show rS11 ≠ rS0 by decide), reg_ne_get (show rS10 ≠ rS0 by decide),
      reg_ne_get (show rS9 ≠ rS0 by decide), reg_ne_get (show rS8 ≠ rS0 by decide),
      reg_ne_get (show rS7 ≠ rS0 by decide), reg_ne_get (show rS6 ≠ rS0 by decide),
      reg_ne_get (show rRa ≠ rS0 by decide), reg_ne_get (show rS1 ≠ rS0 by decide),
      reg_eq_get (show rS0 ≠ .x0 by decide), hs61_h0]
  · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
      MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS1 by decide),
      reg_ne_get (show rS11 ≠ rS1 by decide), reg_ne_get (show rS10 ≠ rS1 by decide),
      reg_ne_get (show rS9 ≠ rS1 by decide), reg_ne_get (show rS8 ≠ rS1 by decide),
      reg_ne_get (show rS7 ≠ rS1 by decide), reg_ne_get (show rS6 ≠ rS1 by decide),
      reg_ne_get (show rRa ≠ rS1 by decide), reg_eq_get (show rS1 ≠ .x0 by decide),
      MachineState.getMem_setPC, MachineState.getMem_setReg, hs61_h1]
  · intro hne0 j
    rcases hcap_disj with rfl | hcd
    · exact absurd rfl hne0
    have hjlt := j.isLt; dsimp [WOTS_LEN] at hjlt
    simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs71_mem]
    have ha0 : OutsideScratch (capPtr + 16 * j.val) ∧ Outside 0x2400 0x2580 (capPtr + 16 * j.val) :=
      ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega⟩
    have ha1 : OutsideScratch (capPtr + 16 * j.val + 8) ∧ Outside 0x2400 0x2580 (capPtr + 16 * j.val + 8) :=
      ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega⟩
    rw [hs61_out49 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha0),
        hs61_out49 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ha1)]
    exact hs49_caps hne0 j
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
        MachineState.getReg_setPC, reg_eq_get (show rSp ≠ .x0 by decide),
        reg_ne_get (show rS11 ≠ rSp by decide), reg_ne_get (show rS10 ≠ rSp by decide),
        reg_ne_get (show rS9 ≠ rSp by decide), reg_ne_get (show rS8 ≠ rSp by decide),
        reg_ne_get (show rS7 ≠ rSp by decide), reg_ne_get (show rS6 ≠ rSp by decide),
        reg_ne_get (show rRa ≠ rSp by decide), reg_ne_get (show rS1 ≠ rSp by decide),
        reg_ne_get (show rS0 ≠ rSp by decide), hs61_sp, sext12_nat 56 (by decide),
        bv64_add_ofNat sp1 56 (by omega), hsp1_eq, hsp]
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
        MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rGp by decide),
        reg_ne_get (show rS11 ≠ rGp by decide), reg_ne_get (show rS10 ≠ rGp by decide),
        reg_ne_get (show rS9 ≠ rGp by decide), reg_ne_get (show rS8 ≠ rGp by decide),
        reg_ne_get (show rS7 ≠ rGp by decide), reg_ne_get (show rS6 ≠ rGp by decide),
        reg_ne_get (show rRa ≠ rGp by decide), reg_ne_get (show rS1 ≠ rGp by decide),
        reg_ne_get (show rS0 ≠ rGp by decide), hs61_gp, hgp]
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62, s61,
        MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS3 by decide),
        reg_ne_get (show rS11 ≠ rS3 by decide), reg_ne_get (show rS10 ≠ rS3 by decide),
        reg_ne_get (show rS9 ≠ rS3 by decide), reg_ne_get (show rS8 ≠ rS3 by decide),
        reg_ne_get (show rS7 ≠ rS3 by decide), reg_ne_get (show rS6 ≠ rS3 by decide),
        reg_ne_get (show rRa ≠ rS3 by decide), reg_ne_get (show rS1 ≠ rS3 by decide),
        reg_ne_get (show rS0 ≠ rS3 by decide), writeHash_getReg,
        hs60_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide),
        hs49_s35 rS3 (Or.inl rfl), hs13_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62, s61,
        MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS4 by decide),
        reg_ne_get (show rS11 ≠ rS4 by decide), reg_ne_get (show rS10 ≠ rS4 by decide),
        reg_ne_get (show rS9 ≠ rS4 by decide), reg_ne_get (show rS8 ≠ rS4 by decide),
        reg_ne_get (show rS7 ≠ rS4 by decide), reg_ne_get (show rS6 ≠ rS4 by decide),
        reg_ne_get (show rRa ≠ rS4 by decide), reg_ne_get (show rS1 ≠ rS4 by decide),
        reg_ne_get (show rS0 ≠ rS4 by decide), writeHash_getReg,
        hs60_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide), hs49_s4, hs4]
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62, s61,
        MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS5 by decide),
        reg_ne_get (show rS11 ≠ rS5 by decide), reg_ne_get (show rS10 ≠ rS5 by decide),
        reg_ne_get (show rS9 ≠ rS5 by decide), reg_ne_get (show rS8 ≠ rS5 by decide),
        reg_ne_get (show rS7 ≠ rS5 by decide), reg_ne_get (show rS6 ≠ rS5 by decide),
        reg_ne_get (show rRa ≠ rS5 by decide), reg_ne_get (show rS1 ≠ rS5 by decide),
        reg_ne_get (show rS0 ≠ rS5 by decide), writeHash_getReg,
        hs60_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide),
        hs49_s35 rS5 (Or.inr rfl), hs13_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide)]
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
        MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS6 by decide),
        reg_ne_get (show rS11 ≠ rS6 by decide), reg_ne_get (show rS10 ≠ rS6 by decide),
        reg_ne_get (show rS9 ≠ rS6 by decide), reg_ne_get (show rS8 ≠ rS6 by decide),
        reg_ne_get (show rS7 ≠ rS6 by decide), reg_eq_get (show rS6 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg, hs61_saved 8 (by decide), hs13_saved.2.1]
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
        MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS7 by decide),
        reg_ne_get (show rS11 ≠ rS7 by decide), reg_ne_get (show rS10 ≠ rS7 by decide),
        reg_ne_get (show rS9 ≠ rS7 by decide), reg_ne_get (show rS8 ≠ rS7 by decide),
        reg_eq_get (show rS7 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg, hs61_saved 16 (by decide), hs13_saved.2.2.1]
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
        MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS8 by decide),
        reg_ne_get (show rS11 ≠ rS8 by decide), reg_ne_get (show rS10 ≠ rS8 by decide),
        reg_ne_get (show rS9 ≠ rS8 by decide), reg_eq_get (show rS8 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg, hs61_saved 24 (by decide), hs13_saved.2.2.2.1]
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
        MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS9 by decide),
        reg_ne_get (show rS11 ≠ rS9 by decide), reg_ne_get (show rS10 ≠ rS9 by decide),
        reg_eq_get (show rS9 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg, hs61_saved 32 (by decide), hs13_saved.2.2.2.2.1]
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
        MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS10 by decide),
        reg_ne_get (show rS11 ≠ rS10 by decide), reg_eq_get (show rS10 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg, hs61_saved 40 (by decide), hs13_saved.2.2.2.2.2.1]
    · simp only [execInstrBr, setReg_x0, s71, s70, s69, s68, s67, s66, s65, s64, s63, s62,
        MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS11 by decide),
        reg_eq_get (show rS11 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg, hs61_saved 48 (by decide), hs13_saved.2.2.2.2.2.2]
  · intro a ha
    simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs71_mem]
    have ha49 : OutsideScratch a.toNat ∧ Outside 0x2400 0x2580 a.toNat ∧
        Outside (sp1 - 40) sp1 a.toNat ∧ (capPtr = 0 ∨ Outside capPtr (capPtr + 336) a.toNat) :=
      ⟨ha.1, ha.2.1, by have := ha.2.2.1; dsimp [Outside] at this ⊢; omega, ha.2.2.2⟩
    have ha13 : Outside sp1 sp0 a.toNat := by have := ha.2.2.1; dsimp [Outside] at this ⊢; omega
    rw [hs61_out49 a ⟨ha.1, ha.2.1⟩, hs49_agree a ha49, hs13_agree a ha13]

/-! ### 3. `subGrindWots` (39 instructions) -/

def subGrindWots (offHash1 offWotsSum : Int) : List Instr :=
  [ .ADDI rSp rSp (imm12 (-24)),                  -- [0]
    .SD rSp rRa (imm12 0),                        -- [1]
    .SD rSp rS9 (imm12 8),                        -- [2]
    .SD rSp rS10 (imm12 16),                      -- [3]
    .SD rGp rS4 (imm12 8),                        -- [4] QBUF1[1] = tree
    .LD rT1 rGp (imm12 160),                      -- [5] CUR_lo (0xA0)
    .SD rGp rT1 (imm12 16),                       -- [6]
    .LD rT1 rGp (imm12 168),                      -- [7] CUR_hi (0xA8)
    .SD rGp rT1 (imm12 24),                       -- [8]
    .SD rGp rZero (imm12 32),                     -- [9]
    .SD rGp rZero (imm12 40),                     -- [10]
    .SD rGp rZero (imm12 48),                     -- [11]
    .SD rGp rZero (imm12 56),                     -- [12]
    .SLLI rS10 rS3 8#6,                           -- [13]
    .SLLI rT1 rS5 16#6,                           -- [14]
    .OR rS10 rS10 rT1,                            -- [15]
    .ORI rS10 rS10 (imm12 5),                     -- [16] hdr0 5 layer leaf 0
    .ADDI rS9 rZero (imm12 0),                    -- [17] ctr = 0
    -- gw_loop [18]:
    .SLLI rT1 rS9 32#6,                           -- [18]
    .OR rT1 rS10 rT1,                             -- [19]
    .SD rGp rT1 (imm12 0),                        -- [20]
    .JAL rRa (imm21 (offHash1 - 84)),             -- [21] -> sub_hash1
    .LD rS0 rGp (imm12 64),                       -- [22]
    .LD rS1 rGp (imm12 72),                       -- [23]
    .JAL rRa (imm21 (offWotsSum - 96)),           -- [24] -> sub_wots_sum
    .ADDI rT1 rZero (imm12 830),                  -- [25]
    .BEQ rA0 rT1 (imm13 24),                      -- [26] -> gw_found [32]
    .ADDI rS9 rS9 (imm12 1),                      -- [27]
    .LUI rT1 16#20,                               -- [28] 65536
    .BNE rS9 rT1 (imm13 (-44)),                   -- [29] -> gw_loop [18]
    .ADDI rA0 rZero (imm12 0),                    -- [30]
    .JAL rZero (imm21 12),                        -- [31] -> gw_ret [34]
    -- gw_found [32]:
    .ADDI rA0 rZero (imm12 1),                    -- [32]
    .ADDI rA1 rS9 (imm12 0),                      -- [33]
    -- gw_ret [34]:
    .LD rRa rSp (imm12 0),                        -- [34]
    .LD rS9 rSp (imm12 8),                        -- [35]
    .LD rS10 rSp (imm12 16),                      -- [36]
    .ADDI rSp rSp (imm12 24),                     -- [37]
    .JALR rZero rRa (imm12 0) ]                   -- [38]

def GW_ITER_STEPS : Nat := 4 + 6 + 3 + 237 + 5
def GW_ITER_CYCS  : Nat := 4 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 3 + 237 + 5
def GW_MAX_STEPS  : Nat := 18 + WOTS_MAX_CTR * GW_ITER_STEPS + 7
def GW_MAX_CYCS   : Nat := 18 + WOTS_MAX_CTR * GW_ITER_CYCS + 7

set_option maxHeartbeats 800000 in
/-- Loop invariant for `subGrindWots` (`[18]..[38]`), matching `Spec.grindWotsLoop`. -/
private theorem subGrindWots_loop {img : Image}
    {base baseH1 baseWS retPC layer tree leaf sp1 : Nat}
    {offHash1 offWotsSum : Int} {root : Node} {raSave s9Save s10Save : Word}
    (hcode : CodeAt img base (subGrindWots offHash1 offWotsSum))
    (hcodeH1 : CodeAt img baseH1 subHash1)
    (hcodeWS : CodeAt img baseWS subWotsSum)
    (hbase : base + 156 < 2 ^ 64) (hbaseH1 : baseH1 + 24 < 2 ^ 64) (hbaseWS : baseWS + 92 < 2 ^ 64)
    (hoffH1 : ((base : Int) + offHash1) = (baseH1 : Int))
    (hoffH1_bd : -(2 ^ 20 : Int) ≤ offHash1 - 84 ∧ offHash1 - 84 < 2 ^ 20)
    (hoffWS : ((base : Int) + offWotsSum) = (baseWS : Int))
    (hoffWS_bd : -(2 ^ 20 : Int) ≤ offWotsSum - 96 ∧ offWotsSum - 96 < 2 ^ 20)
    (hbase_al : base % 2 = 0) (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hl : layer < 256) (hleaf : leaf < 65536) (htree : tree < 2 ^ 64)
    (hsp_al : sp1 % 8 = 0) (hsp_lo : 0x30000 ≤ sp1) (hsp_hi : sp1 + 24 ≤ MEMORY_BYTES)
    (hra_val : raSave = BitVec.ofNat 64 retPC) :
    ∀ (rem ctr : Nat) (hrem : 0 < rem) (hsum : ctr + rem = WOTS_MAX_CTR) (s : MachineState),
      s.pc = BitVec.ofNat 64 (base + 4 * 18) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rSp = BitVec.ofNat 64 sp1 →
      s.getReg rS9 = BitVec.ofNat 64 ctr →
      s.getReg rS10 = hdr0 5 layer leaf 0 →
      s.getMem 0x2008#64 = BitVec.ofNat 64 tree →
      s.getMem 0x2010#64 = nodeLo root →
      s.getMem 0x2018#64 = nodeHi root →
      s.getMem 0x2020#64 = 0#64 →
      s.getMem 0x2028#64 = 0#64 →
      s.getMem 0x2030#64 = 0#64 →
      s.getMem 0x2038#64 = 0#64 →
      s.getMem (BitVec.ofNat 64 sp1) = raSave →
      s.getMem (BitVec.ofNat 64 (sp1 + 8)) = s9Save →
      s.getMem (BitVec.ofNat 64 (sp1 + 16)) = s10Save →
      RunsP img s (grindWotsLoop layer tree leaf root rem ctr)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 retPC ∧
          s'.getReg rSp = BitVec.ofNat 64 (sp1 + 24) ∧
          s'.getReg rS9 = s9Save ∧
          s'.getReg rS10 = s10Save ∧
          (match res with
           | none => s'.getReg rA0 = 0#64
           | some (wctr, d) =>
               s'.getReg rA0 = 1#64 ∧
               s'.getReg rA1 = BitVec.ofNat 64 wctr.toNat ∧
               s'.getReg rS0 = nodeLo d ∧
               s'.getReg rS1 = nodeHi d) ∧
          (∀ r, r ≠ rRa → r ≠ rSp → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 →
                r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rS0 → r ≠ rS1 → r ≠ rS9 → r ≠ rS10 →
                s'.getReg r = s.getReg r) ∧
          MemAgree OutsideScratch s s')
        (rem * GW_ITER_STEPS + 7) (rem * GW_ITER_CYCS + 7) := by
  intro rem
  induction rem with
  | zero => intro _ h; omega
  | succ k ih =>
    intro ctr _ hsum s hpc hgp hsp hs9 hs10 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hsp0 hsp8 hsp16
    have hctr_lt : ctr < WOTS_MAX_CTR := by dsimp [WOTS_MAX_CTR] at hsum ⊢; omega
    have hsp1_lt : sp1 + 24 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hsp_hi; omega
    have hbd_q : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES := by
      dsimp [MEMORY_BYTES]; omega
    -- Helper for epilogue `[34..38]` (5 steps)
    have hep : ∀ (s34 : MachineState) (res : Option (BitVec 16 × Node)),
        s34.pc = BitVec.ofNat 64 (base + 4 * 34) →
        s34.getReg rSp = BitVec.ofNat 64 sp1 →
        (match res with
         | none => s34.getReg rA0 = 0#64
         | some (wctr, d) =>
             s34.getReg rA0 = 1#64 ∧ s34.getReg rA1 = BitVec.ofNat 64 wctr.toNat ∧
             s34.getReg rS0 = nodeLo d ∧ s34.getReg rS1 = nodeHi d) →
        (∀ r, r ≠ rRa → r ≠ rSp → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 →
              r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rS0 → r ≠ rS1 → r ≠ rS9 → r ≠ rS10 →
              s34.getReg r = s.getReg r) →
        MemAgree OutsideScratch s s34 →
        RunsP img s34 (pure res)
          (fun r s' =>
            s'.pc = BitVec.ofNat 64 retPC ∧
            s'.getReg rSp = BitVec.ofNat 64 (sp1 + 24) ∧
            s'.getReg rS9 = s9Save ∧
            s'.getReg rS10 = s10Save ∧
            (match r with
             | none => s'.getReg rA0 = 0#64
             | some (wctr, d) =>
                 s'.getReg rA0 = 1#64 ∧ s'.getReg rA1 = BitVec.ofNat 64 wctr.toNat ∧
                 s'.getReg rS0 = nodeLo d ∧ s'.getReg rS1 = nodeHi d) ∧
            (∀ r, r ≠ rRa → r ≠ rSp → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 →
                  r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rS0 → r ≠ rS1 → r ≠ rS9 → r ≠ rS10 →
                  s'.getReg r = s.getReg r) ∧
            MemAgree OutsideScratch s s')
          5 5 := by
      intro s34 res hs34_pc hs34_sp hs34_res hs34_reg hs34_agree
      have hs34_sp0 : s34.getMem (BitVec.ofNat 64 sp1) = raSave := by
        rw [hs34_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega), hsp0]
      have hs34_sp8 : s34.getMem (BitVec.ofNat 64 (sp1 + 8)) = s9Save := by
        rw [hs34_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega), hsp8]
      have hs34_sp16 : s34.getMem (BitVec.ofNat 64 (sp1 + 16)) = s10Save := by
        rw [hs34_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega), hsp16]
      refine RunsP.step_ld hcode (k := 34) (addr := sp1) rfl hs34_pc (by omega)
        (by rw [hs34_sp, sext12_nat 0 (by decide), bv64_add_ofNat sp1 0 (by omega), Nat.add_zero])
        hsp_al (by omega) ?_
      set s35 := (s34.setReg rRa (s34.getMem (BitVec.ofNat 64 sp1))).setPC (s34.pc + 4)
      have hs35_pc : s35.pc = BitVec.ofNat 64 (base + 4 * 35) := by
        simp only [s35, hs34_pc, pc_setPC, bv64_add_4_mul base 34 (by omega)]
      refine RunsP.step_ld hcode (k := 35) (addr := sp1 + 8) rfl hs35_pc (by omega)
        (by simp only [s35, MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rSp by decide),
              hs34_sp, sext12_nat 8 (by decide), bv64_add_ofNat sp1 8 (by omega)])
        (by omega) (by omega) ?_
      set s36 := (s35.setReg rS9 (s35.getMem (BitVec.ofNat 64 (sp1 + 8)))).setPC (s35.pc + 4)
      have hs36_pc : s36.pc = BitVec.ofNat 64 (base + 4 * 36) := by
        simp only [s36, hs35_pc, pc_setPC, bv64_add_4_mul base 35 (by omega)]
      refine RunsP.step_ld hcode (k := 36) (addr := sp1 + 16) rfl hs36_pc (by omega)
        (by simp only [s36, s35, MachineState.getReg_setPC, reg_ne_get (show rS9 ≠ rSp by decide),
              reg_ne_get (show rRa ≠ rSp by decide), hs34_sp, sext12_nat 16 (by decide),
              bv64_add_ofNat sp1 16 (by omega)])
        (by omega) (by omega) ?_
      set s37 := (s36.setReg rS10 (s36.getMem (BitVec.ofNat 64 (sp1 + 16)))).setPC (s36.pc + 4)
      have hs37_pc : s37.pc = BitVec.ofNat 64 (base + 4 * 37) := by
        simp only [s37, hs36_pc, pc_setPC, bv64_add_4_mul base 36 (by omega)]
      refine RunsP.step_alu hcode (k := 37) rfl hs37_pc (by omega) trivial (by decide) rfl ?_
      set s38 := execInstrBr s37 (.ADDI rSp rSp (imm12 24))
      have hs38_pc : s38.pc = BitVec.ofNat 64 (base + 4 * 38) := by
        simp only [s38, execInstrBr, hs37_pc, pc_setPC, bv64_add_4_mul base 37 (by omega)]
      refine RunsP.step_alu hcode (k := 38) rfl hs38_pc (by omega) trivial (by decide) rfl ?_
      refine RunsP.ret ?_
      have hfin_reg : ∀ r, r ≠ rRa → r ≠ rSp → r ≠ rS9 → r ≠ rS10 →
          (execInstrBr s38 (.JALR rZero rRa (imm12 0))).getReg r = s34.getReg r := fun r h1 h2 h3 h4 => by
        simp only [execInstrBr, setReg_x0, s38, s37, s36, s35, MachineState.getReg_setPC,
          reg_ne_get h2.symm, reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h1.symm]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [execInstrBr, pc_setPC, s38, s37, s36, s35, MachineState.getReg_setPC,
          reg_ne_get (show rSp ≠ rRa by decide), reg_ne_get (show rS10 ≠ rRa by decide),
          reg_ne_get (show rS9 ≠ rRa by decide), reg_eq_get (show rRa ≠ .x0 by decide),
          hs34_sp0, hra_val, sext12_nat 0 (by decide), bv64_add_ofNat retPC 0 (by omega),
          Nat.add_zero, bv64_and_not1 retPC hret_al hret_bd]
      · simp only [execInstrBr, setReg_x0, s38, s37, s36, s35, MachineState.getReg_setPC,
          reg_eq_get (show rSp ≠ .x0 by decide), reg_ne_get (show rS10 ≠ rSp by decide),
          reg_ne_get (show rS9 ≠ rSp by decide), reg_ne_get (show rRa ≠ rSp by decide),
          hs34_sp, sext12_nat 24 (by decide), bv64_add_ofNat sp1 24 (by omega)]
      · simp only [execInstrBr, setReg_x0, s38, s37, s36, s35, MachineState.getReg_setPC,
          reg_ne_get (show rSp ≠ rS9 by decide), reg_ne_get (show rS10 ≠ rS9 by decide),
          reg_eq_get (show rS9 ≠ .x0 by decide), MachineState.getMem_setPC,
          MachineState.getMem_setReg, hs34_sp8]
      · simp only [execInstrBr, setReg_x0, s38, s37, s36, s35, MachineState.getReg_setPC,
          reg_ne_get (show rSp ≠ rS10 by decide), reg_eq_get (show rS10 ≠ .x0 by decide),
          MachineState.getMem_setPC, MachineState.getMem_setReg, hs34_sp16]
      · cases res with
        | none =>
          rw [hfin_reg rA0 (by decide) (by decide) (by decide) (by decide)]; exact hs34_res
        | some p =>
          rw [hfin_reg rA0 (by decide) (by decide) (by decide) (by decide),
              hfin_reg rA1 (by decide) (by decide) (by decide) (by decide),
              hfin_reg rS0 (by decide) (by decide) (by decide) (by decide),
              hfin_reg rS1 (by decide) (by decide) (by decide) (by decide)]
          exact hs34_res
      · intro r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        rw [hfin_reg r h1 h2 h13 h14]
        exact hs34_reg r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      · intro a ha
        simp only [execInstrBr, s38, s37, s36, s35, MachineState.getMem_setPC, MachineState.getMem_setReg]
        exact hs34_agree a ha
    -- Now execute 1 iteration `[18..29]`!
    rw [show (k + 1) * GW_ITER_STEPS + 7 =
          ((((6 + (3 + 237 + (5 + k * GW_ITER_STEPS + 7))) + 1) + 1) + 1) + 1 by dsimp [GW_ITER_STEPS]; omega,
        show (k + 1) * GW_ITER_CYCS + 7 =
          (((((5 + ORACLE_QUERY_RISCV_CYCLES) + (3 + 237 + (5 + k * GW_ITER_CYCS + 7))) + 1) + 1) + 1) + 1 by
          dsimp [GW_ITER_CYCS, ORACLE_QUERY_RISCV_CYCLES]; omega]
    -- [18] SLLI t1, s9, 32; [19] OR t1, s10, t1; [20] SD gp, t1, 0; [21] JAL ra, sub_hash1
    refine RunsP.step_alu hcode (k := 18) rfl hpc (by omega) trivial (by decide) rfl ?_
    set s19 := execInstrBr s (.SLLI rT1 rS9 32#6)
    have hs19_pc : s19.pc = BitVec.ofNat 64 (base + 4 * 19) := by
      simp only [s19, execInstrBr, hpc, pc_setPC, bv64_add_4_mul base 18 (by omega)]
    refine RunsP.step_alu hcode (k := 19) rfl hs19_pc (by omega) trivial (by decide) rfl ?_
    set s20 := execInstrBr s19 (.OR rT1 rS10 rT1)
    have hs20_pc : s20.pc = BitVec.ofNat 64 (base + 4 * 20) := by
      simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul base 19 (by omega)]
    have hs20_t1 : s20.getReg rT1 = hdr0 5 layer leaf ctr := by
      simp only [s20, s19, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        reg_ne_get (show rT1 ≠ rS10 by decide), hs10, hs9, show (32#6 : BitVec 6).toNat = 32 by decide]
      rw [← hdr0_ll_or0 5 layer leaf (by decide) hl hleaf]
      exact hdr0_ll_or 5 layer leaf ctr (by decide) hl hleaf (by dsimp [WOTS_MAX_CTR] at hctr_lt; omega)
    have hs20_reg : ∀ r, r ≠ rT1 → s20.getReg r = s.getReg r := fun r hr => by
      simp only [s20, s19, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
    have hs20_mem : ∀ a, s20.getMem a = s.getMem a := fun a => by
      simp only [s20, s19, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    refine RunsP.step_sd hcode (k := 20) rfl hs20_pc (by omega)
      (by rw [hs20_reg rGp (by decide), hgp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)])
      (by decide) hbd_q.1 ?_
    set s21 := (s20.setMem 0x2000#64 (s20.getReg rT1)).setPC (s20.pc + 4)
    have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 21) := by
      simp only [s21, hs20_pc, pc_setPC, bv64_add_4_mul base 20 (by omega)]
    refine RunsP.step_alu hcode (k := 21) rfl hs21_pc (by omega)
      (supported_of_codeAt hcode (k := 21) rfl) (by intro h; cases h) rfl ?_
    set s22 := execInstrBr s21 (.JAL rRa (imm21 (offHash1 - 84)))
    have hs22_pc : s22.pc = BitVec.ofNat 64 baseH1 := by
      simp only [s22, execInstrBr, pc_setPC, hs21_pc]
      rw [bv64_add_sext21 (base + 4 * 21) (offHash1 - 84) (by omega) hoffH1_bd.1 hoffH1_bd.2 (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs22_ra : s22.getReg rRa = BitVec.ofNat 64 (base + 4 * 22) := by
      simp only [s22, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
        hs21_pc, bv64_add_4_mul base 21 (by omega)]
    have hs22_reg : ∀ r, r ≠ rRa → r ≠ rT1 → s22.getReg r = s.getReg r := fun r h1 h2 => by
      simp only [s22, s21, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get h1.symm, hs20_reg r h2]
    have hs22_mem_ne : ∀ a : Word, a ≠ 0x2000#64 → s22.getMem a = s.getMem a := fun a hne => by
      simp only [s22, s21, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne, hs20_mem]
    have hs22_q : query1 (s22.getMem 0x2000#64) (s22.getMem 0x2008#64) (s22.getMem 0x2010#64)
        (s22.getMem 0x2018#64) (s22.getMem 0x2020#64) (s22.getMem 0x2028#64)
        (s22.getMem 0x2030#64) (s22.getMem 0x2038#64) = qWotsDigest layer tree leaf ctr root := by
      have hm0 : s22.getMem 0x2000#64 = hdr0 5 layer leaf ctr := by
        simp only [s22, s21, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_eq, hs20_t1]
      rw [hm0, hs22_mem_ne _ (by decide), hs22_mem_ne _ (by decide), hs22_mem_ne _ (by decide),
        hs22_mem_ne _ (by decide), hs22_mem_ne _ (by decide), hs22_mem_ne _ (by decide),
        hs22_mem_ne _ (by decide), hm1, hm2, hm3, hm4, hm5, hm6, hm7]; rfl
    simp only [grindWotsLoop, hashNode, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine RunsP.bind
      (subHash1_runs hcodeH1 hbaseH1 hs22_pc
        (by rw [hs22_reg rGp (by decide) (by decide), hgp])
        hs22_ra (by omega) (by omega) hs22_q) ?_
    intro ans s22' hs22'
    rcases hs22' with ⟨hs22'_pc, hs22'_h0, hs22'_h1, _, _, hs22'_reg, hs22'_agree⟩
    set d := hashLoNode ans
    have hs22'_gp : s22'.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      rw [hs22'_reg rGp (by decide) (by decide) (by decide) (by decide), hs22_reg rGp (by decide) (by decide), hgp]
    -- [22] LD s0, gp, 64; [23] LD s1, gp, 72; [24] JAL ra, sub_wots_sum
    rw [show 3 + 237 + (5 + k * GW_ITER_STEPS + 7) = (((237 + (5 + k * GW_ITER_STEPS + 7)) + 1) + 1) + 1 by omega,
        show 3 + 237 + (5 + k * GW_ITER_CYCS + 7) = (((237 + (5 + k * GW_ITER_CYCS + 7)) + 1) + 1) + 1 by omega]
    refine RunsP.step_ld hcode (k := 22) rfl hs22'_pc (by omega)
      (by rw [hs22'_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
      (by decide) hbd_q.2.1 ?_
    set s23 := (s22'.setReg rS0 (s22'.getMem 0x2040#64)).setPC (s22'.pc + 4)
    have hs23_pc : s23.pc = BitVec.ofNat 64 (base + 4 * 23) := by
      simp only [s23, hs22'_pc, pc_setPC, bv64_add_4_mul base 22 (by omega)]
    refine RunsP.step_ld hcode (k := 23) rfl hs23_pc (by omega)
      (by simp only [s23, MachineState.getReg_setPC, reg_ne_get (show rS0 ≠ rGp by decide),
            hs22'_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)])
      (by decide) hbd_q.2.2 ?_
    set s24 := (s23.setReg rS1 (s23.getMem 0x2048#64)).setPC (s23.pc + 4)
    have hs24_pc : s24.pc = BitVec.ofNat 64 (base + 4 * 24) := by
      simp only [s24, hs23_pc, pc_setPC, bv64_add_4_mul base 23 (by omega)]
    refine RunsP.step_alu hcode (k := 24) rfl hs24_pc (by omega)
      (supported_of_codeAt hcode (k := 24) rfl) (by intro h; cases h) rfl ?_
    set s25 := execInstrBr s24 (.JAL rRa (imm21 (offWotsSum - 96)))
    have hs25_pc : s25.pc = BitVec.ofNat 64 baseWS := by
      simp only [s25, execInstrBr, pc_setPC, hs24_pc]
      rw [bv64_add_sext21 (base + 4 * 24) (offWotsSum - 96) (by omega) hoffWS_bd.1 hoffWS_bd.2 (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs25_ra : s25.getReg rRa = BitVec.ofNat 64 (base + 4 * 25) := by
      simp only [s25, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
        hs24_pc, bv64_add_4_mul base 24 (by omega)]
    have hs25_s0 : s25.getReg rS0 = nodeLo d := by
      simp only [s25, s24, s23, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rRa ≠ rS0 by decide), reg_ne_get (show rS1 ≠ rS0 by decide),
        reg_eq_get (show rS0 ≠ .x0 by decide), hs22'_h0, wordOf256_0_eq_nodeLo, d]
    have hs25_s1 : s25.getReg rS1 = nodeHi d := by
      simp only [s25, s24, s23, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rRa ≠ rS1 by decide), reg_eq_get (show rS1 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg, hs22'_h1, wordOf256_1_eq_nodeHi, d]
    have hs25_reg : ∀ r, r ≠ rRa → r ≠ rS0 → r ≠ rS1 → s25.getReg r = s22'.getReg r := fun r h1 h2 h3 => by
      simp only [s25, s24, s23, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get h1.symm, reg_ne_get h3.symm, reg_ne_get h2.symm]
    have hs25_mem : ∀ a, s25.getMem a = s22'.getMem a := fun a => by
      simp only [s25, s24, s23, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- Call `subWotsSum` (`pure () >>= ...`)!
    rw [← pure_bind () (fun _ => if wotsDigitSum d = WOTS_TARGET then
          pure (some (BitVec.ofNat 16 ctr, d)) else grindWotsLoop layer tree leaf root k (ctr + 1))]
    refine RunsP.seq (subWotsSum_runs hcodeWS hbaseWS (by omega) (by omega) hs25_pc hs25_ra hs25_s0 hs25_s1) ?_
    intro s25' hs25'
    rcases hs25' with ⟨hs25'_pc, hs25'_a0, hs25'_reg, hs25'_mem⟩
    have hs25'_agree : MemAgree OutsideScratch s s25' := by
      intro a ha
      have hout40 : Outside 0x2040 0x2060 a.toNat := by
        unfold OutsideScratch Outside QBUF1_BASE at ha; unfold Outside; omega
      have hne0 : a ≠ 0x2000#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
        unfold OutsideScratch Outside QBUF1_BASE at ha; omega
      rw [hs25'_mem, hs25_mem, hs22'_agree a hout40, hs22_mem_ne a hne0]
    have hs25'_reg_s : ∀ r, r ≠ rRa → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 →
        r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rS0 → r ≠ rS1 → s25'.getReg r = s.getReg r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      rw [hs25'_reg r h2 h3 h4 h5 h6 h7 h8 h9, hs25_reg r h1 h10 h11,
        hs22'_reg r h2 h7 h8 h9, hs22_reg r h1 h3]
    -- [25] ADDI t1, zero, 830; [26] BEQ a0, t1, 24
    have hsum_le : wotsDigitSum d < 2 ^ 64 := by
      have h1 : wotsDigitSum d ≤ 127 * WOTS_LEN := by
        unfold wotsDigitSum
        calc ∑ j : Fin WOTS_LEN, wotsDigit d j.val
            ≤ ∑ _j : Fin WOTS_LEN, 127 := Finset.sum_le_sum fun j _ =>
                (wotsDigit_le_max d j.val).trans (by unfold wotsMaxDigit; split_ifs <;> omega)
          _ = 127 * WOTS_LEN := by simp [Finset.sum_const, Nat.mul_comm]
      dsimp [WOTS_LEN] at h1; omega
    by_cases hhit : wotsDigitSum d = WOTS_TARGET
    · -- FOUND! `[25]`, `[26]` (taken -> `[32]`), `[32]`, `[33]` -> `hep` (9 steps total ≤ 5 + k*iter + 7)
      simp only [hhit, ↓reduceIte]
      refine RunsP.conseq (s1 := ((((5 + 1) + 1) + 1) + 1)) (c1 := ((((5 + 1) + 1) + 1) + 1))
        ?_ (fun _ _ h => h) (by omega) (by omega)
      refine RunsP.step_alu hcode (k := 25) rfl hs25'_pc (by omega) trivial (by decide) rfl ?_
      set s26 := execInstrBr s25' (.ADDI rT1 rZero (imm12 830))
      have hs26_pc : s26.pc = BitVec.ofNat 64 (base + 4 * 26) := by
        simp only [s26, execInstrBr, hs25'_pc, pc_setPC, bv64_add_4_mul base 25 (by omega)]
      have hs26_a0 : s26.getReg rA0 = BitVec.ofNat 64 830 := by
        simp only [s26, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rA0 by decide),
          hs25'_a0, hhit]; rfl
      have hs26_t1 : s26.getReg rT1 = BitVec.ofNat 64 830 := by
        simp only [s26, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 830 (by decide)]
      refine RunsP.step_alu hcode (k := 26) rfl hs26_pc (by omega)
        (supported_of_codeAt hcode (k := 26) rfl) (by intro h; cases h) rfl ?_
      set s32 := execInstrBr s26 (.BEQ rA0 rT1 (imm13 24))
      have hs32_pc : s32.pc = BitVec.ofNat 64 (base + 4 * 32) := by
        simp only [s32, execInstrBr, hs26_a0, hs26_t1, show (BitVec.ofNat 64 830 == BitVec.ofNat 64 830) = true by decide,
          ↓reduceIte, pc_setPC, hs26_pc]
        rw [bv64_add_sext13 (base + 4 * 26) 24 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      refine RunsP.step_alu hcode (k := 32) rfl hs32_pc (by omega) trivial (by decide) rfl ?_
      set s33 := execInstrBr s32 (.ADDI rA0 rZero (imm12 1))
      have hs33_pc : s33.pc = BitVec.ofNat 64 (base + 4 * 33) := by
        simp only [s33, execInstrBr, hs32_pc, pc_setPC, bv64_add_4_mul base 32 (by omega)]
      refine RunsP.step_alu hcode (k := 33) rfl hs33_pc (by omega) trivial (by decide) rfl ?_
      set s34 := execInstrBr s33 (.ADDI rA1 rS9 (imm12 0))
      have hs34_pc : s34.pc = BitVec.ofNat 64 (base + 4 * 34) := by
        simp only [s34, execInstrBr, hs33_pc, pc_setPC, bv64_add_4_mul base 33 (by omega)]
      have hs32_reg : ∀ r, r ≠ rT1 → s32.getReg r = s25'.getReg r := fun r hr => by
        simp only [s32, execInstrBr, hs26_a0, hs26_t1, show (BitVec.ofNat 64 830 == BitVec.ofNat 64 830) = true by decide,
          ↓reduceIte, MachineState.getReg_setPC]
        simp only [s26, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      have hs34_mem : ∀ a, s34.getMem a = s25'.getMem a := fun a => by
        simp only [s34, s33, s32, execInstrBr, hs26_a0, hs26_t1,
          show (BitVec.ofNat 64 830 == BitVec.ofNat 64 830) = true by decide, ↓reduceIte,
          MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s26, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      refine hep s34 (some (BitVec.ofNat 16 ctr, d)) hs34_pc
        (by simp only [s34, s33, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA1 ≠ rSp by decide),
              reg_ne_get (show rA0 ≠ rSp by decide), hs32_reg rSp (by decide)]
            rw [hs25'_reg_s rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hsp])
        ?_ ?_ (fun a ha => by rw [hs34_mem, hs25'_agree a ha])
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [s34, s33, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA1 ≠ rA0 by decide),
            reg_eq_get (show rA0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 1 (by decide)]
        · simp only [s34, s33, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rA1 ≠ .x0 by decide),
            reg_ne_get (show rA0 ≠ rS9 by decide), hs32_reg rS9 (by decide),
            hs25'_reg_s rS9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
            hs9, sext12_nat 0 (by decide), BitVec.add_zero]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [WOTS_MAX_CTR] at hctr_lt; omega)]
        · simp only [s34, s33, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA1 ≠ rS0 by decide),
            reg_ne_get (show rA0 ≠ rS0 by decide), hs32_reg rS0 (by decide),
            hs25'_reg rS0 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide), hs25_s0]
        · simp only [s34, s33, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA1 ≠ rS1 by decide),
            reg_ne_get (show rA0 ≠ rS1 by decide), hs32_reg rS1 (by decide),
            hs25'_reg rS1 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide), hs25_s1]
      · intro r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ _
        simp only [s34, s33, execInstrBr, MachineState.getReg_setPC, reg_ne_get h9.symm,
          reg_ne_get h8.symm, hs32_reg r h4]
        exact hs25'_reg_s r h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    · -- NOT FOUND: `[25..29]` (5 steps)
      simp only [hhit, ↓reduceIte]
      have hne830 : (BitVec.ofNat 64 (wotsDigitSum d) == BitVec.ofNat 64 830) = false := by
        rw [bv64_beq_iff (wotsDigitSum d) 830 hsum_le (by decide)]
        simp; exact hhit
      rw [show 5 + k * GW_ITER_STEPS + 7 = (((((k * GW_ITER_STEPS + 7) + 1) + 1) + 1) + 1) + 1 by omega,
          show 5 + k * GW_ITER_CYCS + 7 = (((((k * GW_ITER_CYCS + 7) + 1) + 1) + 1) + 1) + 1 by omega]
      refine RunsP.step_alu hcode (k := 25) rfl hs25'_pc (by omega) trivial (by decide) rfl ?_
      set s26 := execInstrBr s25' (.ADDI rT1 rZero (imm12 830))
      have hs26_pc : s26.pc = BitVec.ofNat 64 (base + 4 * 26) := by
        simp only [s26, execInstrBr, hs25'_pc, pc_setPC, bv64_add_4_mul base 25 (by omega)]
      have hs26_a0 : s26.getReg rA0 = BitVec.ofNat 64 (wotsDigitSum d) := by
        simp only [s26, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rA0 by decide), hs25'_a0]
      have hs26_t1 : s26.getReg rT1 = BitVec.ofNat 64 830 := by
        simp only [s26, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 830 (by decide)]
      refine RunsP.step_alu hcode (k := 26) rfl hs26_pc (by omega)
        (supported_of_codeAt hcode (k := 26) rfl) (by intro h; cases h) rfl ?_
      set s27 := execInstrBr s26 (.BEQ rA0 rT1 (imm13 24))
      have hs27_pc : s27.pc = BitVec.ofNat 64 (base + 4 * 27) := by
        simp only [s27, execInstrBr, hs26_a0, hs26_t1, hne830, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs26_pc, bv64_add_4_mul base 26 (by omega)]
      refine RunsP.step_alu hcode (k := 27) rfl hs27_pc (by omega) trivial (by decide) rfl ?_
      set s28 := execInstrBr s27 (.ADDI rS9 rS9 (imm12 1))
      have hs28_pc : s28.pc = BitVec.ofNat 64 (base + 4 * 28) := by
        simp only [s28, execInstrBr, hs27_pc, pc_setPC, bv64_add_4_mul base 27 (by omega)]
      refine RunsP.step_alu hcode (k := 28) rfl hs28_pc (by omega) trivial (by decide) rfl ?_
      set s29 := execInstrBr s28 (.LUI rT1 16#20)
      have hs29_pc : s29.pc = BitVec.ofNat 64 (base + 4 * 29) := by
        simp only [s29, execInstrBr, hs28_pc, pc_setPC, bv64_add_4_mul base 28 (by omega)]
      have hs27_reg : ∀ r, r ≠ rT1 → s27.getReg r = s25'.getReg r := fun r hr => by
        simp only [s27, execInstrBr, hs26_a0, hs26_t1, hne830, Bool.false_eq_true, ↓reduceIte,
          MachineState.getReg_setPC]
        simp only [s26, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      have hs29_s9 : s29.getReg rS9 = BitVec.ofNat 64 (ctr + 1) := by
        simp only [s29, s28, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT1 ≠ rS9 by decide), reg_eq_get (show rS9 ≠ .x0 by decide),
          hs27_reg rS9 (by decide),
          hs25'_reg_s rS9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide),
          hs9, sext12_nat 1 (by decide), bv64_add_ofNat ctr 1 (by dsimp [WOTS_MAX_CTR] at hctr_lt; omega)]
      have hs29_t1 : s29.getReg rT1 = BitVec.ofNat 64 65536 := by
        simp only [s29, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide)]
        exact lui_val 16 (by decide)
      have hs29_reg : ∀ r, r ≠ rT1 → r ≠ rS9 → s29.getReg r = s25'.getReg r := fun r h1 h2 => by
        simp only [s29, s28, execInstrBr, MachineState.getReg_setPC, reg_ne_get h1.symm,
          reg_ne_get h2.symm, hs27_reg r h1]
      have hs29_mem : ∀ a, s29.getMem a = s25'.getMem a := fun a => by
        simp only [s29, s28, s27, execInstrBr, hs26_a0, hs26_t1, hne830, Bool.false_eq_true, ↓reduceIte,
          MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s26, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      refine RunsP.step_alu hcode (k := 29) rfl hs29_pc (by omega)
        (supported_of_codeAt hcode (k := 29) rfl) (by intro h; cases h) rfl ?_
      set s30 := execInstrBr s29 (.BNE rS9 rT1 (imm13 (-44)))
      cases k with
      | zero =>
        -- Exhausted (`ctr + 1 = 65536`): BNE not taken -> `[30] ADDI a0=0; [31] JAL +12 -> [34]` -> `hep`!
        have hdone : ctr + 1 = 65536 := by dsimp [WOTS_MAX_CTR] at hsum; omega
        have hbne : (BitVec.ofNat 64 (ctr + 1) != BitVec.ofNat 64 65536) = false := by
          rw [hdone]; decide
        have hs30_pc : s30.pc = BitVec.ofNat 64 (base + 4 * 30) := by
          simp only [s30, execInstrBr, hs29_s9, hs29_t1, hbne, Bool.false_eq_true, ↓reduceIte,
            pc_setPC, hs29_pc, bv64_add_4_mul base 29 (by omega)]
        have hs30_reg : ∀ r, s30.getReg r = s29.getReg r := fun r => by
          simp only [s30, execInstrBr, hs29_s9, hs29_t1, hbne, Bool.false_eq_true, ↓reduceIte,
            MachineState.getReg_setPC]
        have hs30_mem : ∀ a, s30.getMem a = s25'.getMem a := fun a => by
          simp only [s30, execInstrBr, hs29_s9, hs29_t1, hbne, Bool.false_eq_true, ↓reduceIte,
            MachineState.getMem_setPC, hs29_mem]
        simp only [grindWotsLoop]
        refine RunsP.step_alu hcode (k := 30) rfl hs30_pc (by omega) trivial (by decide) rfl ?_
        set s31 := execInstrBr s30 (.ADDI rA0 rZero (imm12 0))
        have hs31_pc : s31.pc = BitVec.ofNat 64 (base + 4 * 31) := by
          simp only [s31, execInstrBr, hs30_pc, pc_setPC, bv64_add_4_mul base 30 (by omega)]
        refine RunsP.step_alu hcode (k := 31) rfl hs31_pc (by omega)
          (supported_of_codeAt hcode (k := 31) rfl) (by intro h; cases h) rfl ?_
        set s34 := execInstrBr s31 (.JAL rZero (imm21 12))
        have hs34_pc : s34.pc = BitVec.ofNat 64 (base + 4 * 34) := by
          simp only [s34, execInstrBr, pc_setPC, hs31_pc]
          rw [bv64_add_sext21 (base + 4 * 31) 12 (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega)
        refine hep s34 none hs34_pc
          (by simp only [s34, s31, execInstrBr, setReg_x0, MachineState.getReg_setPC,
                reg_ne_get (show rA0 ≠ rSp by decide), hs30_reg, hs29_reg rSp (by decide) (by decide)]
              rw [hs25'_reg_s rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hsp])
          (by simp only [s34, s31, execInstrBr, setReg_x0, MachineState.getReg_setPC,
                reg_eq_get (show rA0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
          (fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
            simp only [s34, s31, execInstrBr, setReg_x0, MachineState.getReg_setPC,
              reg_ne_get h8.symm, hs30_reg, hs29_reg r h4 h13]
            exact hs25'_reg_s r h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
          (fun a ha => by
            simp only [s34, s31, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
              hs30_mem, hs25'_agree a ha])
      | succ k' =>
        -- Loop back (`ctr + 1 < 65536`): BNE taken -> `[18]` -> apply `ih`!
        have hbne : (BitVec.ofNat 64 (ctr + 1) != BitVec.ofNat 64 65536) = true := by
          rw [bv64_bne_iff (ctr + 1) 65536 (by dsimp [WOTS_MAX_CTR] at hsum; omega) (by decide)]
          simp; dsimp [WOTS_MAX_CTR] at hsum; omega
        have hs30_pc : s30.pc = BitVec.ofNat 64 (base + 4 * 18) := by
          simp only [s30, execInstrBr, hs29_s9, hs29_t1, hbne, ↓reduceIte, pc_setPC, hs29_pc]
          rw [bv64_add_sext13 (base + 4 * 29) (-44) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have hs30_reg : ∀ r, s30.getReg r = s29.getReg r := fun r => by
          simp only [s30, execInstrBr, hs29_s9, hs29_t1, hbne, ↓reduceIte, MachineState.getReg_setPC]
        have hs30_mem : ∀ a, s30.getMem a = s25'.getMem a := fun a => by
          simp only [s30, execInstrBr, hs29_s9, hs29_t1, hbne, ↓reduceIte, MachineState.getMem_setPC, hs29_mem]
        have hq_pres : ∀ m : Nat, 0x2008 ≤ m → m < 0x2040 → s30.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := by
          intro m h1 h2
          rw [hs30_mem, hs25'_mem, hs25_mem,
            hs22'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp [Outside]; omega),
            hs22_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide))]
        have hrec := ih (ctr + 1) (Nat.succ_pos k') (by omega) s30 hs30_pc
          (by rw [hs30_reg, hs29_reg rGp (by decide) (by decide),
                hs25'_reg_s rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
          (by rw [hs30_reg, hs29_reg rSp (by decide) (by decide),
                hs25'_reg_s rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hsp])
          (by rw [hs30_reg, hs29_s9])
          (by rw [hs30_reg, hs29_reg rS10 (by decide) (by decide),
                hs25'_reg_s rS10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hs10])
          (by rw [hq_pres 0x2008 (by decide) (by decide), hm1])
          (by rw [hq_pres 0x2010 (by decide) (by decide), hm2])
          (by rw [hq_pres 0x2018 (by decide) (by decide), hm3])
          (by rw [hq_pres 0x2020 (by decide) (by decide), hm4])
          (by rw [hq_pres 0x2028 (by decide) (by decide), hm5])
          (by rw [hq_pres 0x2030 (by decide) (by decide), hm6])
          (by rw [hq_pres 0x2038 (by decide) (by decide), hm7])
          (by rw [hs30_mem, hs25'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega), hsp0])
          (by rw [hs30_mem, hs25'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega), hsp8])
          (by rw [hs30_mem, hs25'_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega), hsp16])
        refine hrec.conseq_post fun res s' hs' => ?_
        rcases hs' with ⟨hpc', hsp', hs9', hs10', hres', hregs', hmem'⟩
        refine ⟨hpc', hsp', hs9', hs10', hres', ?_, fun a ha => by rw [hmem' a ha, hs30_mem, hs25'_agree a ha]⟩
        intro r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        rw [hregs' r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14, hs30_reg, hs29_reg r h4 h13,
          hs25'_reg_s r h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12]

/-- Full specification of `subGrindWots`: searches `ctr = 0..65535` for `wotsDigitSum d = 830`,
matching `Spec.grindWots layer tree leaf root`! Preserves `sp, gp, s2..s11` and `OutsideGw sp0`. -/
theorem subGrindWots_runs {img : Image}
    {base baseH1 baseWS retPC layer tree leaf sp0 : Nat}
    {offHash1 offWotsSum : Int} {root : Node} {s : MachineState}
    (hcode : CodeAt img base (subGrindWots offHash1 offWotsSum))
    (hcodeH1 : CodeAt img baseH1 subHash1)
    (hcodeWS : CodeAt img baseWS subWotsSum)
    (hbase : base + 156 < 2 ^ 64) (hbaseH1 : baseH1 + 24 < 2 ^ 64) (hbaseWS : baseWS + 92 < 2 ^ 64)
    (hoffH1 : ((base : Int) + offHash1) = (baseH1 : Int))
    (hoffH1_bd : -(2 ^ 20 : Int) ≤ offHash1 - 84 ∧ offHash1 - 84 < 2 ^ 20)
    (hoffWS : ((base : Int) + offWotsSum) = (baseWS : Int))
    (hoffWS_bd : -(2 ^ 20 : Int) ≤ offWotsSum - 96 ∧ offWotsSum - 96 < 2 ^ 20)
    (hbase_al : base % 2 = 0) (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hl : layer < 256) (hleaf : leaf < 65536) (htree : tree < 2 ^ 64)
    (hsp_al : sp0 % 8 = 0) (hsp_lo : 0x30000 + 24 ≤ sp0) (hsp_hi : sp0 ≤ MEMORY_BYTES)
    (hpc : s.pc = BitVec.ofNat 64 base)
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hra : s.getReg rRa = BitVec.ofNat 64 retPC)
    (hsp : s.getReg rSp = BitVec.ofNat 64 sp0)
    (hs3 : s.getReg rS3 = BitVec.ofNat 64 layer)
    (hs4 : s.getReg rS4 = BitVec.ofNat 64 tree)
    (hs5 : s.getReg rS5 = BitVec.ofNat 64 leaf)
    (hcur0 : s.getMem 0x20A0#64 = nodeLo root)
    (hcur1 : s.getMem 0x20A8#64 = nodeHi root) :
    RunsP img s (grindWots layer tree leaf root)
      (fun res s' =>
        s'.pc = BitVec.ofNat 64 retPC ∧
        (match res with
         | none => s'.getReg rA0 = 0#64
         | some (wctr, d) =>
             s'.getReg rA0 = 1#64 ∧
             s'.getReg rA1 = BitVec.ofNat 64 wctr.toNat ∧
             s'.getReg rS0 = nodeLo d ∧
             s'.getReg rS1 = nodeHi d) ∧
        (∀ r, r ≠ rRa → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 →
              r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rS0 → r ≠ rS1 →
              s'.getReg r = s.getReg r) ∧
        MemAgree (OutsideGw sp0) s s')
      GW_MAX_STEPS GW_MAX_CYCS := by
  set sp1 := sp0 - 24
  have hsp0_lt : sp0 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hsp_hi; omega
  have hsp1_eq : sp1 + 24 = sp0 := by omega
  have hbd_q : 0x2008 + 8 ≤ MEMORY_BYTES ∧ 0x20A0 + 8 ≤ MEMORY_BYTES ∧
      0x2010 + 8 ≤ MEMORY_BYTES ∧ 0x20A8 + 8 ≤ MEMORY_BYTES ∧
      0x2018 + 8 ≤ MEMORY_BYTES ∧ 0x2020 + 8 ≤ MEMORY_BYTES ∧
      0x2028 + 8 ≤ MEMORY_BYTES ∧ 0x2030 + 8 ≤ MEMORY_BYTES ∧
      0x2038 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  rw [show GW_MAX_STEPS =
        ((((((((((((((((((WOTS_MAX_CTR * GW_ITER_STEPS + 7) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) +
          1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by dsimp [GW_MAX_STEPS]; omega,
      show GW_MAX_CYCS =
        ((((((((((((((((((WOTS_MAX_CTR * GW_ITER_CYCS + 7) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) +
          1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by dsimp [GW_MAX_CYCS]; omega]
  -- [0..17] Prologue
  refine RunsP.step_alu hcode (k := 0) rfl (by simpa using hpc) (by omega) trivial (by decide) rfl ?_
  set s1 := execInstrBr s (.ADDI rSp rSp (imm12 (-24)))
  have hs1_pc : s1.pc = BitVec.ofNat 64 (base + 4 * 1) := by
    simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4 base (by omega)]
  have hs1_sp : s1.getReg rSp = BitVec.ofNat 64 sp1 := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rSp ≠ .x0 by decide), hsp]
    rw [bv64_add_sext12 sp0 (-24) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  refine RunsP.step_sd hcode (k := 1) (addr := sp1) rfl hs1_pc (by omega)
    (by rw [hs1_sp, sext12_nat 0 (by decide), bv64_add_ofNat sp1 0 (by omega), Nat.add_zero])
    (by omega) (by omega) ?_
  set s2 := (s1.setMem (BitVec.ofNat 64 sp1) (s1.getReg rRa)).setPC (s1.pc + 4)
  have hs2_pc : s2.pc = BitVec.ofNat 64 (base + 4 * 2) := by
    simp only [s2, hs1_pc, pc_setPC, bv64_add_4_mul base 1 (by omega)]
  refine RunsP.step_sd hcode (k := 2) (addr := sp1 + 8) rfl hs2_pc (by omega)
    (by simp only [s2, MachineState.getReg_setPC, getReg_setMem, hs1_sp, sext12_nat 8 (by decide),
          bv64_add_ofNat sp1 8 (by omega)])
    (by omega) (by omega) ?_
  set s3 := (s2.setMem (BitVec.ofNat 64 (sp1 + 8)) (s2.getReg rS9)).setPC (s2.pc + 4)
  have hs3_pc : s3.pc = BitVec.ofNat 64 (base + 4 * 3) := by
    simp only [s3, hs2_pc, pc_setPC, bv64_add_4_mul base 2 (by omega)]
  refine RunsP.step_sd hcode (k := 3) (addr := sp1 + 16) rfl hs3_pc (by omega)
    (by simp only [s3, s2, MachineState.getReg_setPC, getReg_setMem, hs1_sp, sext12_nat 16 (by decide),
          bv64_add_ofNat sp1 16 (by omega)])
    (by omega) (by omega) ?_
  set s4 := (s3.setMem (BitVec.ofNat 64 (sp1 + 16)) (s3.getReg rS10)).setPC (s3.pc + 4)
  have hs4_pc : s4.pc = BitVec.ofNat 64 (base + 4 * 4) := by
    simp only [s4, hs3_pc, pc_setPC, bv64_add_4_mul base 3 (by omega)]
  have hs4_gp : s4.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    simp only [s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get (show rSp ≠ rGp by decide), hgp]
  refine RunsP.step_sd hcode (k := 4) rfl hs4_pc (by omega)
    (by rw [hs4_gp, sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)])
    (by decide) hbd_q.1 ?_
  set s5 := (s4.setMem 0x2008#64 (s4.getReg rS4)).setPC (s4.pc + 4)
  have hs5_pc : s5.pc = BitVec.ofNat 64 (base + 4 * 5) := by
    simp only [s5, hs4_pc, pc_setPC, bv64_add_4_mul base 4 (by omega)]
  refine RunsP.step_ld hcode (k := 5) rfl hs5_pc (by omega)
    (by simp only [s5, MachineState.getReg_setPC, getReg_setMem, hs4_gp, sext12_nat 160 (by decide),
          bv64_add_ofNat GP_BASE 160 (by decide)])
    (by decide) hbd_q.2.1 ?_
  set s6 := (s5.setReg rT1 (s5.getMem 0x20A0#64)).setPC (s5.pc + 4)
  have hs6_pc : s6.pc = BitVec.ofNat 64 (base + 4 * 6) := by
    simp only [s6, hs5_pc, pc_setPC, bv64_add_4_mul base 5 (by omega)]
  refine RunsP.step_sd hcode (k := 6) rfl hs6_pc (by omega)
    (by simp only [s6, s5, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs4_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)])
    (by decide) hbd_q.2.2.1 ?_
  set s7 := (s6.setMem 0x2010#64 (s6.getReg rT1)).setPC (s6.pc + 4)
  have hs7_pc : s7.pc = BitVec.ofNat 64 (base + 4 * 7) := by
    simp only [s7, hs6_pc, pc_setPC, bv64_add_4_mul base 6 (by omega)]
  refine RunsP.step_ld hcode (k := 7) rfl hs7_pc (by omega)
    (by simp only [s7, s6, s5, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs4_gp, sext12_nat 168 (by decide), bv64_add_ofNat GP_BASE 168 (by decide)])
    (by decide) hbd_q.2.2.2.1 ?_
  set s8 := (s7.setReg rT1 (s7.getMem 0x20A8#64)).setPC (s7.pc + 4)
  have hs8_pc : s8.pc = BitVec.ofNat 64 (base + 4 * 8) := by
    simp only [s8, hs7_pc, pc_setPC, bv64_add_4_mul base 7 (by omega)]
  refine RunsP.step_sd hcode (k := 8) rfl hs8_pc (by omega)
    (by simp only [s8, s7, s6, s5, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs4_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)])
    (by decide) hbd_q.2.2.2.2.1 ?_
  set s9 := (s8.setMem 0x2018#64 (s8.getReg rT1)).setPC (s8.pc + 4)
  have hs9_pc : s9.pc = BitVec.ofNat 64 (base + 4 * 9) := by
    simp only [s9, hs8_pc, pc_setPC, bv64_add_4_mul base 8 (by omega)]
  refine RunsP.step_sd hcode (k := 9) rfl hs9_pc (by omega)
    (by simp only [s9, s8, s7, s6, s5, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs4_gp, sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)])
    (by decide) hbd_q.2.2.2.2.2.1 ?_
  set s10 := (s9.setMem 0x2020#64 (s9.getReg rZero)).setPC (s9.pc + 4)
  have hs10_pc : s10.pc = BitVec.ofNat 64 (base + 4 * 10) := by
    simp only [s10, hs9_pc, pc_setPC, bv64_add_4_mul base 9 (by omega)]
  refine RunsP.step_sd hcode (k := 10) rfl hs10_pc (by omega)
    (by simp only [s10, s9, s8, s7, s6, s5, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs4_gp, sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)])
    (by decide) hbd_q.2.2.2.2.2.2.1 ?_
  set s11 := (s10.setMem 0x2028#64 (s10.getReg rZero)).setPC (s10.pc + 4)
  have hs11_pc : s11.pc = BitVec.ofNat 64 (base + 4 * 11) := by
    simp only [s11, hs10_pc, pc_setPC, bv64_add_4_mul base 10 (by omega)]
  refine RunsP.step_sd hcode (k := 11) rfl hs11_pc (by omega)
    (by simp only [s11, s10, s9, s8, s7, s6, s5, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs4_gp, sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)])
    (by decide) hbd_q.2.2.2.2.2.2.2.1 ?_
  set s12 := (s11.setMem 0x2030#64 (s11.getReg rZero)).setPC (s11.pc + 4)
  have hs12_pc : s12.pc = BitVec.ofNat 64 (base + 4 * 12) := by
    simp only [s12, hs11_pc, pc_setPC, bv64_add_4_mul base 11 (by omega)]
  refine RunsP.step_sd hcode (k := 12) rfl hs12_pc (by omega)
    (by simp only [s12, s11, s10, s9, s8, s7, s6, s5, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs4_gp, sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)])
    (by decide) hbd_q.2.2.2.2.2.2.2.2 ?_
  set s13 := (s12.setMem 0x2038#64 (s12.getReg rZero)).setPC (s12.pc + 4)
  have hs13_pc : s13.pc = BitVec.ofNat 64 (base + 4 * 13) := by
    simp only [s13, hs12_pc, pc_setPC, bv64_add_4_mul base 12 (by omega)]
  refine RunsP.step_alu hcode (k := 13) rfl hs13_pc (by omega) trivial (by decide) rfl ?_
  set s14 := execInstrBr s13 (.SLLI rS10 rS3 8#6)
  have hs14_pc : s14.pc = BitVec.ofNat 64 (base + 4 * 14) := by
    simp only [s14, execInstrBr, hs13_pc, pc_setPC, bv64_add_4_mul base 13 (by omega)]
  refine RunsP.step_alu hcode (k := 14) rfl hs14_pc (by omega) trivial (by decide) rfl ?_
  set s15 := execInstrBr s14 (.SLLI rT1 rS5 16#6)
  have hs15_pc : s15.pc = BitVec.ofNat 64 (base + 4 * 15) := by
    simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul base 14 (by omega)]
  refine RunsP.step_alu hcode (k := 15) rfl hs15_pc (by omega) trivial (by decide) rfl ?_
  set s16 := execInstrBr s15 (.OR rS10 rS10 rT1)
  have hs16_pc : s16.pc = BitVec.ofNat 64 (base + 4 * 16) := by
    simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul base 15 (by omega)]
  refine RunsP.step_alu hcode (k := 16) rfl hs16_pc (by omega) trivial (by decide) rfl ?_
  set s17 := execInstrBr s16 (.ORI rS10 rS10 (imm12 5))
  have hs17_pc : s17.pc = BitVec.ofNat 64 (base + 4 * 17) := by
    simp only [s17, execInstrBr, hs16_pc, pc_setPC, bv64_add_4_mul base 16 (by omega)]
  refine RunsP.step_alu hcode (k := 17) rfl hs17_pc (by omega) trivial (by decide) rfl ?_
  set s18 := execInstrBr s17 (.ADDI rS9 rZero (imm12 0))
  have hs18_pc : s18.pc = BitVec.ofNat 64 (base + 4 * 18) := by
    simp only [s18, execInstrBr, hs17_pc, pc_setPC, bv64_add_4_mul base 17 (by omega)]
  have hs18_reg : ∀ r, r ≠ rSp → r ≠ rT1 → r ≠ rS9 → r ≠ rS10 → s18.getReg r = s.getReg r := fun r h1 h2 h3 h4 => by
    simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get h3.symm, reg_ne_get h4.symm, reg_ne_get h2.symm, reg_ne_get h1.symm]
  have hs18_sp : s18.getReg rSp = BitVec.ofNat 64 sp1 := by
    simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2,
      execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get (show rS9 ≠ rSp by decide), reg_ne_get (show rS10 ≠ rSp by decide),
      reg_ne_get (show rT1 ≠ rSp by decide), hs1_sp]
  have hs18_s9 : s18.getReg rS9 = BitVec.ofNat 64 0 := by
    simp only [s18, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS9 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 0 (by decide)]
  have hs18_s10 : s18.getReg rS10 = hdr0 5 layer leaf 0 := by
    simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get (show rS9 ≠ rS10 by decide), reg_eq_get (show rS10 ≠ .x0 by decide),
      reg_ne_get (show rT1 ≠ rS10 by decide), reg_eq_get (show rT1 ≠ .x0 by decide),
      reg_ne_get (show rS10 ≠ rS5 by decide), reg_ne_get (show rT1 ≠ rS5 by decide),
      reg_ne_get (show rSp ≠ rS5 by decide), reg_ne_get (show rT1 ≠ rS3 by decide),
      reg_ne_get (show rSp ≠ rS3 by decide), hs3, hs5, sext12_nat 5 (by decide),
      show (8#6 : BitVec 6).toNat = 8 by decide, show (16#6 : BitVec 6).toNat = 16 by decide]
    exact hdr0_ll_or0 5 layer leaf (by decide) hl hleaf
  have hs18_agree : MemAgree (OutsideGw sp0) s s18 := by
    intro a ha
    have hne_q : ∀ m : Nat, 0x2000 ≤ m → m < 0x2060 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
      have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have := ha.1; unfold OutsideScratch Outside QBUF1_BASE at this; omega
    have hne_sp : ∀ o : Nat, o < 24 → a ≠ BitVec.ofNat 64 (sp1 + o) := fun o ho he => by
      have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have := ha.2; dsimp [Outside] at this; omega
    simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (hne_q 0x2038 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne_q 0x2030 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne_q 0x2028 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne_q 0x2020 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne_q 0x2018 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne_q 0x2010 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne_q 0x2008 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne_sp 16 (by decide)),
      MachineState.getMem_setMem_ne (hne_sp 8 (by decide)),
      MachineState.getMem_setMem_ne (by simpa using hne_sp 0 (by decide))]
  have hne_qsp : ∀ m o : Nat, 0x2000 ≤ m → m < 0x2100 → o < 24 →
      BitVec.ofNat 64 m ≠ BitVec.ofNat 64 (sp1 + o) := fun m o hm1 hm2 ho =>
    bv64_ne_ofNat (by omega) (by omega) (by omega)
  have hloop := subGrindWots_loop hcode hcodeH1 hcodeWS hbase hbaseH1 hbaseWS hoffH1 hoffH1_bd
    hoffWS hoffWS_bd hbase_al hret_al hret_bd hl hleaf htree (by omega) (by omega) (by omega)
    (root := root) (raSave := s.getReg rRa) (s9Save := s.getReg rS9) (s10Save := s.getReg rS10) hra
    WOTS_MAX_CTR 0 (by decide) (by decide) s18 hs18_pc
    (by rw [hs18_reg rGp (by decide) (by decide) (by decide) (by decide), hgp])
    hs18_sp hs18_s9 hs18_s10
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get (show rSp ≠ rS4 by decide), hs4])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 0x20A0#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_ne (hne_qsp 0x20A0 16 (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne_qsp 0x20A0 8 (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_ne (by simpa using hne_qsp 0x20A0 0 (by decide) (by decide) (by decide)), hcur0])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 0x20A8#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x20A8#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_ne (hne_qsp 0x20A8 16 (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne_qsp 0x20A8 8 (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_ne (by simpa using hne_qsp 0x20A8 0 (by decide) (by decide) (by decide)), hcur1])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_eq, getReg_x0])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_eq, getReg_x0])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_eq, getReg_x0])
    (by simp only [s18, s17, s16, s15, s14, s13, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_eq, getReg_x0])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by simpa using (hne_qsp 0x2038 0 (by decide) (by decide) (by decide)).symm),
          MachineState.getMem_setMem_ne (by simpa using (hne_qsp 0x2030 0 (by decide) (by decide) (by decide)).symm),
          MachineState.getMem_setMem_ne (by simpa using (hne_qsp 0x2028 0 (by decide) (by decide) (by decide)).symm),
          MachineState.getMem_setMem_ne (by simpa using (hne_qsp 0x2020 0 (by decide) (by decide) (by decide)).symm),
          MachineState.getMem_setMem_ne (by simpa using (hne_qsp 0x2018 0 (by decide) (by decide) (by decide)).symm),
          MachineState.getMem_setMem_ne (by simpa using (hne_qsp 0x2010 0 (by decide) (by decide) (by decide)).symm),
          MachineState.getMem_setMem_ne (by simpa using (hne_qsp 0x2008 0 (by decide) (by decide) (by decide)).symm),
          MachineState.getMem_setMem_ne (bv64_ne_ofNat (by omega) (by omega) (by omega) : BitVec.ofNat 64 sp1 ≠ BitVec.ofNat 64 (sp1 + 16)),
          MachineState.getMem_setMem_ne (bv64_ne_ofNat (by omega) (by omega) (by omega) : BitVec.ofNat 64 sp1 ≠ BitVec.ofNat 64 (sp1 + 8)),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rRa by decide)])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (hne_qsp 0x2038 8 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2030 8 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2028 8 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2020 8 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2018 8 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2010 8 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2008 8 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (bv64_ne_ofNat (by omega) (by omega) (by omega) : BitVec.ofNat 64 (sp1 + 8) ≠ BitVec.ofNat 64 (sp1 + 16)),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rSp ≠ rS9 by decide)])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (hne_qsp 0x2038 16 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2030 16 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2028 16 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2020 16 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2018 16 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2010 16 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_ne (hne_qsp 0x2008 16 (by decide) (by decide) (by decide)).symm,
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rSp ≠ rS10 by decide)])
  unfold grindWots
  refine hloop.conseq_post fun res s' hs' => ?_
  rcases hs' with ⟨hpc', hsp', hs9', hs10', hres', hregs', hmem'⟩
  refine ⟨hpc', hres', ?_, fun a ha => by rw [hmem' a ha.1, hs18_agree a ha]⟩
  intro r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  by_cases hsp'r : r = rSp
  · subst hsp'r; rw [hsp', hsp1_eq, hsp]
  · by_cases hs9'r : r = rS9
    · subst hs9'r; exact hs9'
    · by_cases hs10'r : r = rS10
      · subst hs10'r; exact hs10'
      · rw [hregs' r h1 hsp'r h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hs9'r hs10'r,
            hs18_reg r hsp'r h3 hs9'r hs10'r]

end ShrincsGolfCandidate.RiscvSubs2
