import ShrincsGolfCandidate.W3.Ref.VerifyBase

/-!
# Wave 3 Verifier Stages 1 & 2 (`stageHmsg` + `stageCpors`)

* Stage 1 (`exec_stageHmsg`, `idx 290..359`, `≤ 8,200` cycles): 1-block `qHmsg`, PoW `< 37500`,
  3-word unpack of 9 × 18-bit fields into `OCT_IDX`, `procSortWords`, `procOctCount`,
  `m ≤ 92`, and `procCheckZeroWords` tail zero-pad check (`cpCanonical`). Rejects at exact
  compression count `1` on any non-canonical signature.
* Stage 2 (`exec_stageCpors`, `idx 360..403`, `≤ 29,600` cycles): 9 CPORS chains (`cpLeavesV`)
  via `procChain` + 17-level Octopus merge (`octClimb`) via `procOctMerge`, copying recovered
  `cpRoot` to `CUR_NODE` with exact compression count `cpVerifyCompressions (cpSorted d)`.
-/

namespace ShrincsGolfCandidate.W3.Ref
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Asm ShrincsGolfCandidate.W3.Spec ShrincsGolfCandidate.W3.Prog
open RiscvZkvm.Rv64 MachineState OracleComp

/-! ### 1. Bit-extraction, header-packing, and zero-pad bridge helpers -/

private theorem alignToDword_of_lt8 {k : Nat} (hk : k < 8) :
    alignToDword (BitVec.ofNat 64 k) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  unfold alignToDword
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have h : k &&& (0xFFFFFFFFFFFFFFF8#64 : Word).toNat = 0 := by
    interval_cases k <;> decide
  simpa using h

private theorem powVal_shift_extract (d : BitVec 256) :
    (d.extractLsb' 0 64 >>> (48#6 : BitVec 6).toNat).toNat = (powVal d).toNat := by
  have hbv : (d.extractLsb' 0 64 >>> (48#6 : BitVec 6).toNat) = (powVal d).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, powVal, show (48#6 : BitVec 6).toNat = 48 by rfl, Nat.zero_add, hi, decide_true, Bool.true_and]
    by_cases hlt : i < 16
    · have h1 : i + 48 < 64 := by omega
      simp [hlt, h1, Nat.add_comm]
    · have h1 : ¬ (48 + i < 64) := by omega
      simp [hlt, h1]
  rw [hbv, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : (powVal d).toNat < 2 ^ 64)]

private theorem hmsgPos_shift_extract (d : BitVec 256) :
    ((d.extractLsb' 0 64 <<< (21#6 : BitVec 6).toNat) >>> (21#6 : BitVec 6).toNat) =
      (hmsgPos d).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hmsgPos,
    show (21#6 : BitVec 6).toNat = 21 by rfl, Nat.zero_add, hi, decide_true, Bool.true_and]
  by_cases hlt : i < 43
  · have h1 : 21 + i < 64 := by omega
    have h2 : 21 + i - 21 = i := by omega
    have h3 : ¬ (21 + i < 21) := by omega
    simp [hlt, h1, h2, h3, hi]
  · have h1 : ¬ (21 + i < 64) := by omega
    simp [hlt, h1]

private theorem unpack_field_eq (d : BitVec 256) (k : Nat) (hk : k < 3) :
    (((d.extractLsb' (64 * (1 + k)) 64) <<< 46) >>> 46) =
      BitVec.ofNat 64 (hmsgField d ⟨3 * k, by omega⟩).toNat ∧
    ((((d.extractLsb' (64 * (1 + k)) 64) >>> 18) <<< 46) >>> 46) =
      BitVec.ofNat 64 (hmsgField d ⟨3 * k + 1, by omega⟩).toNat ∧
    (((((d.extractLsb' (64 * (1 + k)) 64) >>> 18) >>> 18) <<< 46) >>> 46) =
      BitVec.ofNat 64 (hmsgField d ⟨3 * k + 2, by omega⟩).toNat := by
  have hof : ∀ x : BitVec 18, BitVec.ofNat 64 x.toNat = x.zeroExtend 64 := fun x => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hof]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hmsgField, fieldOff, hi, decide_true, Bool.true_and]
    have hdiv : (3 * k) / 3 = k := by omega
    have hmod : (3 * k) % 3 = 0 := by omega
    rw [hdiv, hmod]
    by_cases h18 : i < 18
    · have h1 : 46 + i < 64 := by omega
      have h2 : ¬ (46 + i < 46) := by omega
      have h3 : 46 + i - 46 = i := by omega
      simp [h18, h1, h2, h3, hi]
    · have h1 : ¬ (46 + i < 64) := by omega
      simp [h18, h1]
  · rw [hof]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hmsgField, fieldOff, hi, decide_true, Bool.true_and]
    have hdiv : (3 * k + 1) / 3 = k := by omega
    have hmod : (3 * k + 1) % 3 = 1 := by omega
    rw [hdiv, hmod]
    by_cases h18 : i < 18
    · have h1 : 46 + i < 64 := by omega
      have h2 : ¬ (46 + i < 46) := by omega
      have h3 : 46 + i - 46 = i := by omega
      have h4 : 18 + i < 64 := by omega
      have h5 : 64 * (1 + k) + (18 + i) = 64 * (1 + k) + 18 * 1 + i := by omega
      simp [h18, h1, h2, h3, h4, h5]
    · have h1 : ¬ (46 + i < 64) := by omega
      simp [h18, h1]
  · rw [hof]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hmsgField, fieldOff, hi, decide_true, Bool.true_and]
    have hdiv : (3 * k + 2) / 3 = k := by omega
    have hmod : (3 * k + 2) % 3 = 2 := by omega
    rw [hdiv, hmod]
    by_cases h18 : i < 18
    · have h1 : 46 + i < 64 := by omega
      have h2 : ¬ (46 + i < 46) := by omega
      have h3 : 46 + i - 46 = i := by omega
      have h5 : 18 + (18 + i) < 64 := by omega
      have h6 : 64 * (1 + k) + (18 + (18 + i)) = 64 * (1 + k) + 18 * 2 + i := by omega
      simp [h18, h1, h2, h3, h5, h6]
    · have h1 : ¬ (46 + i < 64) := by omega
      simp [h18, h1]

theorem addrHdrW0_cp_eq (tag : Byte) (pos : BitVec 43) :
    ((pos.zeroExtend 64) <<< 16) ||| tag.zeroExtend 64 = addrHdrW0 tag 0#8 (pos48 pos) := by
  rw [addrHdrW0_eq_or]
  have hz : (0#8 : Byte).zeroExtend 64 = 0#64 := rfl
  have h1 : ((0#64 : Word) <<< 8) = 0#64 := rfl
  have hp : (pos48 pos).zeroExtend 64 = pos.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [pos48, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : pos.toNat < 2 ^ 48),
      Nat.mod_eq_of_lt (by omega : pos.toNat < 2 ^ 64)]
  rw [hz, h1, BitVec.or_zero, hp, BitVec.or_comm]

private theorem addrHdrW1_cpChain_eq (f : Nat) (hf : f < 2 ^ 18) :
    ((BitVec.ofNat 64 f >>> 1) ||| ((BitVec.ofNat 64 f &&& 1#64) <<< 32)) =
      addrHdrW1 (addr16 (f / 2)) (addr16 ((f / 2) / 2 ^ 16)) (addr16 (f % 2)) 0#16 := by
  have hf_mod : (BitVec.ofNat 64 f &&& 1#64) = BitVec.ofNat 64 (f % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : Word).toNat = 1 by decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : f < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : f % 2 < 2 ^ 64), Nat.and_one_is_mod]
  have hf_div : (BitVec.ofNat 64 f >>> 1) = BitVec.ofNat 64 (f / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rw [hf_mod, hf_div, addrHdrW1_eq_or]
  have hz : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
  have h3 : ((0#64 : Word) <<< 48) = 0#64 := rfl
  rw [hz, h3, BitVec.or_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold addr16
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · have h32 : i < 32 := by omega
    simp [h16, h32]
  · by_cases h32 : i < 32
    · have hsub16 : i - 16 < 16 := by omega
      have hsub64 : i - 16 < 64 := by omega
      have hdiv : Nat.testBit (f / 2 / 65536) (i - 16) = Nat.testBit (f / 2) i := by
        rw [show (65536 : Nat) = 2 ^ 16 by rfl, Nat.testBit_div_two_pow, show i - 16 + 16 = i by omega]
      simp [h16, h32, hsub16, hsub64, hdiv]
    · have hzero_l : Nat.testBit (f / 2) i = false :=
        Nat.testBit_lt_two_pow (by
          have : 2 ^ 17 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
      have hge16 : ¬ (i - 16 < 16) := by omega
      have hsub32 : i - 32 < 64 := by omega
      have hzero_m : (decide (i - 32 < 16) && Nat.testBit (f % 2) (i - 32)) = Nat.testBit (f % 2) (i - 32) := by
        by_cases hlt16 : i - 32 < 16
        · simp [hlt16]
        · have hf0 : Nat.testBit (f % 2) (i - 32) = false :=
            Nat.testBit_lt_two_pow (by
              have : 2 ^ 1 ≤ 2 ^ (i - 32) := Nat.pow_le_pow_right (by omega) (by omega)
              omega)
          simp [hlt16, hf0]
      simp [h16, h32, hzero_l, hge16, hsub32, hzero_m]

private theorem cp_steps_eq (f : Nat) (hf : f < 2 ^ 18) :
    (2#64 : Word) - (BitVec.ofNat 64 f &&& 1#64) = BitVec.ofNat 64 (CP_C - f % CP_C) := by
  have hm : (BitVec.ofNat 64 f &&& 1#64) = BitVec.ofNat 64 (f % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : Word).toNat = 1 by decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : f < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : f % 2 < 2 ^ 64), Nat.and_one_is_mod]
  rw [hm]; unfold CP_C
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show (2#64 : Word).toNat = 2 by decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : f % 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 - f % 2 < 2 ^ 64)]
  have h01 : f % 2 = 0 ∨ f % 2 = 1 := by omega
  rcases h01 with h | h <;> rw [h]

private theorem checkZeroWords_iff_octPadZero {s : MachineState} {p : ParsedSig} {m : Nat}
    (hm : m ≤ 92)
    (hOct : ∀ j : Fin 92, Words16At s (BitVec.ofNat 64 (0x120 + 16 * j.val)) (p.cp.oct j)) :
    (∀ j < 2 * (92 - m), s.getMem (BitVec.ofNat 64 (0x120 + 16 * m) + BitVec.ofNat 64 (8 * j)) = 0#64) ↔
      octPadZero p.cp.oct m = true := by
  have heq0 : ∀ v : Bytes 16, v = 0#128 ↔ v.extractLsb' 0 64 = 0#64 ∧ v.extractLsb' 64 64 = 0#64 := by
    intro v; constructor
    · rintro rfl; exact ⟨by decide, by decide⟩
    · rintro ⟨h0, h1⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hlt : i < 64
      · have := congrArg (fun x : Word => x.getLsbD i) h0
        simpa [BitVec.getLsbD_extractLsb', hlt] using this
      · have := congrArg (fun x : Word => x.getLsbD (i - 64)) h1
        have hsub : i - 64 < 64 := by omega
        have hadd : 64 + (i - 64) = i := by omega
        simpa [BitVec.getLsbD_extractLsb', hsub, hadd] using this
  unfold octPadZero
  rw [List.all_eq_true]
  constructor
  · intro hall i _
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases hlt : i.val < m
    · exact Or.inl hlt
    · right
      rw [heq0]
      have hi92 : i.val < 92 := i.isLt
      have hj0 : 2 * (i.val - m) < 2 * (92 - m) := by omega
      have hj1 : 2 * (i.val - m) + 1 < 2 * (92 - m) := by omega
      have h0 := hall (2 * (i.val - m)) hj0
      have h1 := hall (2 * (i.val - m) + 1) hj1
      have ha0 : BitVec.ofNat 64 (0x120 + 16 * m) + BitVec.ofNat 64 (8 * (2 * (i.val - m))) =
          BitVec.ofNat 64 (0x120 + 16 * i.val) := by
        rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
      have ha1 : BitVec.ofNat 64 (0x120 + 16 * m) + BitVec.ofNat 64 (8 * (2 * (i.val - m) + 1)) =
          BitVec.ofNat 64 (0x120 + 16 * i.val) + 8#64 := by
        rw [← BitVec.ofNat_add, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [ha0, (hOct i).1] at h0
      rw [ha1, (hOct i).2] at h1
      exact ⟨h0, h1⟩
  · intro hall j hj
    have hi_lt : m + j / 2 < 92 := by omega
    have hi := hall ⟨m + j / 2, hi_lt⟩ (List.mem_finRange _)
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    have hge : ¬ (m + j / 2 < m) := by omega
    rcases hi with hlt | hzero
    · exact absurd hlt hge
    · have ⟨hz0, hz1⟩ := (heq0 _).mp hzero
      by_cases hpar : j % 2 = 0
      · have ha : BitVec.ofNat 64 (0x120 + 16 * m) + BitVec.ofNat 64 (8 * j) =
            BitVec.ofNat 64 (0x120 + 16 * (m + j / 2)) := by
          rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
        rw [ha, (hOct ⟨m + j / 2, hi_lt⟩).1, hz0]
      · have ha : BitVec.ofNat 64 (0x120 + 16 * m) + BitVec.ofNat 64 (8 * j) =
            BitVec.ofNat 64 (0x120 + 16 * (m + j / 2)) + 8#64 := by
          rw [← BitVec.ofNat_add, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, ← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        rw [ha, (hOct ⟨m + j / 2, hi_lt⟩).2, hz1]

/-! ### 2. Stage 1 (`stageHmsg`, `idx 290..359`, `≤ 8,200` cycles) -/

/-- One iteration of the 3-word unpack loop (`idx 325..340`, `16` cycles). -/
private theorem steps_hmsg_unpack_iter (d : BitVec 256) (k : Nat) (hk : k < 3) (s : MachineState)
    (hpc : s.pc = pcOf 325)
    (ht0 : s.getReg t0 = BitVec.ofNat 64 (0x2188 + 8 * k))
    (ht1 : s.getReg t1 = BitVec.ofNat 64 (0x2200 + 24 * k))
    (ht2 : s.getReg t2 = BitVec.ofNat 64 (3 - k))
    (hw : s.getMem (BitVec.ofNat 64 (0x2188 + 8 * k)) = d.extractLsb' (64 * (1 + k)) 64) :
    ∃ s' : MachineState,
      Steps verifyImage s 16 16 s' ∧
      s'.pc = (if k + 1 < 3 then pcOf 325 else pcOf 341) ∧
      s'.getReg t0 = BitVec.ofNat 64 (0x2188 + 8 * (k + 1)) ∧
      s'.getReg t1 = BitVec.ofNat 64 (0x2200 + 24 * (k + 1)) ∧
      s'.getReg t2 = BitVec.ofNat 64 (3 - (k + 1)) ∧
      (∀ r : Reg, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → s'.getReg r = s.getReg r) ∧
      s'.getMem (BitVec.ofNat 64 (0x2200 + 24 * k)) = BitVec.ofNat 64 (hmsgField d ⟨3 * k, by omega⟩).toNat ∧
      s'.getMem (BitVec.ofNat 64 (0x2200 + 24 * k + 8)) = BitVec.ofNat 64 (hmsgField d ⟨3 * k + 1, by omega⟩).toNat ∧
      s'.getMem (BitVec.ofNat 64 (0x2200 + 24 * k + 16)) = BitVec.ofNat 64 (hmsgField d ⟨3 * k + 2, by omega⟩).toNat ∧
      (∀ wa : Word, wa ≠ BitVec.ofNat 64 (0x2200 + 24 * k) →
        wa ≠ BitVec.ofNat 64 (0x2200 + 24 * k + 8) →
        wa ≠ BitVec.ofNat 64 (0x2200 + 24 * k + 16) → s'.getMem wa = s.getMem wa) := by
  have hst := codeAt_verify_stageHmsg
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have ht0_to : (BitVec.ofNat 64 (0x2188 + 8 * k)).toNat = 0x2188 + 8 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ht1_to : (BitVec.ofNat 64 (0x2200 + 24 * k)).toNat = 0x2200 + 24 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha1 : BitVec.ofNat 64 (0x2200 + 24 * k) + 8#64 = BitVec.ofNat 64 (0x2200 + 24 * k + 8) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, ← BitVec.ofNat_add]
  have ha2 : BitVec.ofNat 64 (0x2200 + 24 * k) + 16#64 = BitVec.ofNat 64 (0x2200 + 24 * k + 16) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, ← BitVec.ofNat_add]
  have ht1_8_to : (BitVec.ofNat 64 (0x2200 + 24 * k + 8)).toNat = 0x2200 + 24 * k + 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ht1_16_to : (BitVec.ofNat 64 (0x2200 + 24 * k + 16)).toNat = 0x2200 + 24 * k + 16 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hblk : Steps verifyImage s 15 15 (blk_H_unp.res.toState s) := by
    refine symRun_sound blk_H_unp (codeAt_of_stage hst (off := 35) (len := 15) (by decide)) s hpc ?_
    simp only [blk_H_unp.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      ht0, ht1, BitVec.add_zero, ha1, ha2, accessValid, rangeValid]
    repeat' (apply And.intro)
    all_goals first
      | exact True.intro
      | (rw [ht0_to]; simp; omega)
      | (rw [ht1_to]; simp; omega)
      | (rw [ht1_8_to]; simp; omega)
      | (rw [ht1_16_to]; simp; omega)
  set b := blk_H_unp.res.toState s
  have hb_pc : b.pc = pcOf 340 := by simp [b, blk_H_unp.res, E.eval, pcOf]
  have hb_t0 : b.getReg t0 = BitVec.ofNat 64 (0x2188 + 8 * (k + 1)) := by
    simp only [b, blk_H_unp.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, ht0]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hb_t1 : b.getReg t1 = BitVec.ofNat 64 (0x2200 + 24 * (k + 1)) := by
    simp only [b, blk_H_unp.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, ht1]
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 by rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hb_t2 : b.getReg t2 = BitVec.ofNat 64 (3 - (k + 1)) := by
    simp only [b, blk_H_unp.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, ht2]
    have : 3 - k = (3 - (k + 1)) + 1 := by omega
    rw [this, show (0xFFFFFFFFFFFFFFFF#64 : Word) = signExtend12 0xFFF#12 by decide, signExtend12_neg1]
    exact word_pred_ofNat (by omega)
  have hb_reg : ∀ r : Reg, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → b.getReg r = s.getReg r := by
    intro r h0 h1 h2 h3 h4
    cases r <;> first | contradiction | (simp [b, blk_H_unp.res, RegFile.get, E.eval])
  have hne01 : BitVec.ofNat 64 (0x2200 + 24 * k) ≠ BitVec.ofNat 64 (0x2200 + 24 * k + 8) := by
    intro h; have := congrArg BitVec.toNat h; rw [ht1_to, ht1_8_to] at this; omega
  have hne02 : BitVec.ofNat 64 (0x2200 + 24 * k) ≠ BitVec.ofNat 64 (0x2200 + 24 * k + 16) := by
    intro h; have := congrArg BitVec.toNat h; rw [ht1_to, ht1_16_to] at this; omega
  have hne12 : BitVec.ofNat 64 (0x2200 + 24 * k + 8) ≠ BitVec.ofNat 64 (0x2200 + 24 * k + 16) := by
    intro h; have := congrArg BitVec.toNat h; rw [ht1_8_to, ht1_16_to] at this; omega
  obtain ⟨hf0, hf1, hf2⟩ := unpack_field_eq d k hk
  have hb_m0 : b.getMem (BitVec.ofNat 64 (0x2200 + 24 * k)) = BitVec.ofNat 64 (hmsgField d ⟨3 * k, by omega⟩).toNat := by
    simp only [b, blk_H_unp.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
      ht0, ht1, BitVec.add_zero, ha1, ha2, hw, if_neg hne02, if_neg hne01, ite_true]
    simpa [BitVec.toNat_ofNat] using hf0
  have hb_m1 : b.getMem (BitVec.ofNat 64 (0x2200 + 24 * k + 8)) = BitVec.ofNat 64 (hmsgField d ⟨3 * k + 1, by omega⟩).toNat := by
    simp only [b, blk_H_unp.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
      ht0, ht1, BitVec.add_zero, ha1, ha2, hw, if_neg hne12, ite_true]
    simpa [BitVec.toNat_ofNat] using hf1
  have hb_m2 : b.getMem (BitVec.ofNat 64 (0x2200 + 24 * k + 16)) = BitVec.ofNat 64 (hmsgField d ⟨3 * k + 2, by omega⟩).toNat := by
    simp only [b, blk_H_unp.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
      ht0, ht1, BitVec.add_zero, ha1, ha2, hw, ite_true]
    simpa [BitVec.toNat_ofNat] using hf2
  have hb_fr : ∀ wa : Word, wa ≠ BitVec.ofNat 64 (0x2200 + 24 * k) →
      wa ≠ BitVec.ofNat 64 (0x2200 + 24 * k + 8) →
      wa ≠ BitVec.ofNat 64 (0x2200 + 24 * k + 16) → b.getMem wa = s.getMem wa := by
    intro wa h0 h1 h2
    exact Result.toState_getMem_frame blk_H_unp.res s wa (by
      simp only [blk_H_unp.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl | rfl) <;>
        simp only [Addr.eval, E.eval, ht1, BitVec.add_zero, ha1, ha2]
      all_goals first | exact h0 | exact h1 | exact h2)
  have hf_bne : fetch verifyImage b = some (.base (.BNE t2 zero (back13 340 325))) :=
    fetch_stage_at hst (off := 50) (by rfl) (decode_bne t2 zero (back13 340 325) (by decide)) hb_pc
  by_cases hlt3 : k + 1 < 3
  · have hne : b.getReg t2 ≠ b.getReg zero := by
      rw [hb_t2, getReg_zero]
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
    have hpc_back : pcOf 340 + signExtend13 (back13 340 325) = pcOf 325 := by decide
    have st_b : Steps verifyImage b 1 1 (b.setPC (pcOf 325)) :=
      (step_bne_taken hf_bne hne).of_state_eq (by rw [hb_pc, hpc_back])
    refine ⟨b.setPC (pcOf 325), Steps.of_eq (Steps.trans hblk st_b) (by omega) (by omega),
      by simp [hlt3], by simpa using hb_t0, by simpa using hb_t1, by simpa using hb_t2,
      fun r h0 h1 h2 h3 h4 => by rw [getReg_setPC]; exact hb_reg r h0 h1 h2 h3 h4,
      by simpa using hb_m0, by simpa using hb_m1, by simpa using hb_m2,
      fun wa h0 h1 h2 => by rw [getMem_setPC]; exact hb_fr wa h0 h1 h2⟩
  · have heq : b.getReg t2 = b.getReg zero := by
      rw [hb_t2, getReg_zero, show 3 - (k + 1) = 0 by omega]
    have hpc_next : pcOf 340 + 4#64 = pcOf 341 := by decide
    have st_b : Steps verifyImage b 1 1 (b.setPC (pcOf 341)) :=
      (step_bne_not_taken hf_bne heq).of_state_eq (by rw [hb_pc, hpc_next])
    refine ⟨b.setPC (pcOf 341), Steps.of_eq (Steps.trans hblk st_b) (by omega) (by omega),
      by simp [hlt3], by simpa using hb_t0, by simpa using hb_t1, by simpa using hb_t2,
      fun r h0 h1 h2 h3 h4 => by rw [getReg_setPC]; exact hb_reg r h0 h1 h2 h3 h4,
      by simpa using hb_m0, by simpa using hb_m1, by simpa using hb_m2,
      fun wa h0 h1 h2 => by rw [getMem_setPC]; exact hb_fr wa h0 h1 h2⟩

private theorem octStep_snd_le : ∀ xs : List Nat, (octStep xs).2 ≤ xs.length
  | [] => by simp [octStep]
  | [x] => by simp [octStep]
  | x :: y :: rest => by
      rw [octStep]; split_ifs
      · have := octStep_snd_le rest; simp; omega
      · have := octStep_snd_le (y :: rest); simp at this ⊢; omega
termination_by xs => xs.length

/-- Pre-hash setup for `stageHmsg` (`idx 290..308`, `431` steps): prepares `HASH_IN[0..64)` for `qHmsg`. -/
private theorem steps_stageHmsg_pre {s : MachineState} {msg : Message} {pk : PublicKey} {p : ParsedSig}
    (hpc : s.pc = pcOf IDX_HMSG)
    (hin : InputMem s msg pk (encodeSig p)) :
    ∃ m3 : MachineState,
      Steps verifyImage s 431 431 m3 ∧
      m3.pc = pcOf 309 ∧
      m3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      InputMem m3 msg pk (encodeSig p) ∧
      hashInput (((((m3.setReg a0 (BitVec.ofNat 64 ADDR_HASH_IN)).setReg a1 64#64).setReg a2
        (BitVec.ofNat 64 ADDR_HASH_OUT)).setReg t0 0#64).setPC (pcOf 309 + 16#64)) = qHmsg p.rlo p.rhc msg := by
  have hst := codeAt_verify_stageHmsg
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  -- 1. blk_H1 (290..293) + procZeroWords(8)
  have hH1 : Steps verifyImage s 4 4 (blk_H1.res.toState s) :=
    symRun_sound blk_H1 (codeAt_of_stage hst (off := 0) (len := 4) (by decide)) s hpc
      (by simp [blk_H1.res, Result.obligs, Oblig.all])
  set b1 := blk_H1.res.toState s
  have hb1_pc : b1.pc = pcOf OFF_ZERO_WORDS := by simp [b1, blk_H1.res, E.eval, pcOf, OFF_ZERO_WORDS]
  have hb1_gp : b1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b1, blk_H1.res, RegFile.get, E.eval, SCRATCH_BASE]
  have hb1_a0 : b1.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN := by
    simp [b1, blk_H1.res, RegFile.get, E.eval, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb1_a1 : b1.getReg a1 = 8#64 := by simp [b1, blk_H1.res, RegFile.get, E.eval]
  have hb1_ra : b1.getReg ra = pcOf 294 := by simp [b1, blk_H1.res, RegFile.get, E.eval, pcOf]
  have hb1_in : InputMem b1 msg pk (encodeSig p) :=
    inputMem_of_mem_lt hin (fun wa _ _ => by simp [b1, blk_H1.res, memEval])
  obtain ⟨z1, hz1, hz1_pc, hz1_reg, hz1_zero, hz1_frame⟩ :=
    procZeroWords_spec codeAt_verify_zeroWords 8 b1 hb1_pc hb1_a1
      (by rw [hb1_a0]; decide) (by rw [hb1_a0]; decide) (by rw [hb1_ra]; decide)
  have hz1_pc' : z1.pc = pcOf 294 := by rw [hz1_pc, hb1_ra]
  have hz1_gp : z1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hz1_reg gp (by decide) (by decide), hb1_gp]
  have hz1_in : InputMem z1 msg pk (encodeSig p) :=
    inputMem_of_mem_lt hb1_in (fun wa _ hlt => hz1_frame wa (Or.inl (by rw [hb1_a0]; simpa [ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN] using hlt)))
  have hz1_bytes : ∀ i < 64, z1.getByte (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i) = 0#8 := by
    intro i hi
    have hj : i / 8 < 8 := by omega
    have hw := hz1_zero (i / 8) hj; rw [hb1_a0] at hw
    have hal : (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 (8 * (i / 8))).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, show (BitVec.ofNat 64 ADDR_HASH_IN).toNat = 0x2000 by decide,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (i / 8) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x2000 + 8 * (i / 8) < 2 ^ 64)]; omega
    have hsplit : BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i =
        (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 (8 * (i / 8))) + BitVec.ofNat 64 (i % 8) := by
      rw [add_word_const]; exact congrArg (BitVec.ofNat 64 ADDR_HASH_IN + ·) (congrArg (BitVec.ofNat 64) (by omega))
    rw [hsplit]; unfold MachineState.getByte
    obtain ⟨ha1, ha2⟩ := aligned_add _ (BitVec.ofNat 64 (i % 8)) hal
    rw [ha1, ha2, byteOffset_eq, alignToDword_of_lt8 (Nat.mod_lt i (by omega)), BitVec.add_zero, hw]
    simp [extractByte]
  -- 2. insns 294..295: addi t0 zero 2; sb gp t0 0
  let s295 := (z1.setReg t0 2#64).setPC (pcOf 295)
  have st294 : Steps verifyImage z1 1 1 s295 :=
    (step_addi (fetch_stage_at hst (off := 4) (by rfl) (decode_addi ..) hz1_pc')).of_state_eq
      (by rw [getReg_zero, signExtend12_val (by omega), BitVec.zero_add, hz1_pc']; rfl)
  let s296 := ((z1.setReg t0 2#64).setByte (BitVec.ofNat 64 ADDR_HASH_IN) 2#8).setPC (pcOf 296)
  have st295 : Steps verifyImage s295 1 1 s296 :=
    (Asm.step_sb (fetch_stage_at hst (off := 5) (by rfl) (decode_sb ..) rfl)
      (by simp only [s295, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hz1_gp]; decide)).of_state_eq
      (by simp only [s295, s296, getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), hz1_gp, getReg_setReg_eq (by decide),
            show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0#12 = BitVec.ofNat 64 ADDR_HASH_IN by decide,
            show (2#64 : Word).truncate 8 = 2#8 by rfl, pc_setPC', setByte_setPC, setPC_setPC]; rfl)
  have hs296_gp : s296.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    simp only [s296, getReg_setPC, getReg_setByte]; rw [getReg_setReg_ne _ _ _ _ (by decide), hz1_gp]
  have hs296_in : InputMem s296 msg pk (encodeSig p) :=
    inputMem_of_byte_lt hz1_in (fun a ha => by
      simp only [s296, getByte_setPC]
      rw [getByte_setByte_ne _ (by intro heq; subst heq; revert ha; decide) _, getByte_setReg])
  -- 3. blk_H2b (296..299) + procMemcpyBytes(16): R_lo (0x80) -> HASH_IN+8
  have hH2b : Steps verifyImage s296 4 4 (blk_H2b.res.toState s296) :=
    symRun_sound blk_H2b (codeAt_of_stage hst (off := 6) (len := 4) (by decide)) s296 rfl
      (by simp [blk_H2b.res, Result.obligs, Oblig.all])
  set b2 := blk_H2b.res.toState s296
  have hb2_pc : b2.pc = pcOf OFF_MEMCPY_BYTES := by simp [b2, blk_H2b.res, E.eval, pcOf, OFF_MEMCPY_BYTES]
  have hb2_gp : b2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b2, blk_H2b.res, RegFile.get, E.eval, hs296_gp]
  have hb2_a0 : b2.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by
    simp [b2, blk_H2b.res, RegFile.get, E.eval, BinOp.eval, hs296_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb2_a1 : b2.getReg a1 = BitVec.ofNat 64 0x80 := by simp [b2, blk_H2b.res, RegFile.get, E.eval]
  have hb2_a2 : b2.getReg a2 = 16#64 := by simp [b2, blk_H2b.res, RegFile.get, E.eval]
  have hb2_ra : b2.getReg ra = pcOf 300 := by simp [b2, blk_H2b.res, RegFile.get, E.eval, pcOf]
  have hb2_byte : ∀ a, b2.getByte a = s296.getByte a := fun _ => rfl
  obtain ⟨m1, hm1, hm1_pc, hm1_reg, hm1_cp, hm1_fr⟩ :=
    procMemcpyBytes_spec codeAt_verify_memcpyBytes 16 b2 hb2_pc hb2_a2
      (by rw [hb2_a0]; decide) (by rw [hb2_a1]; decide) (Or.inr (by rw [hb2_a0, hb2_a1]; decide))
      (by rw [hb2_ra]; decide)
  have hm1_pc' : m1.pc = pcOf 300 := by rw [hm1_pc, hb2_ra]
  have hm1_gp : m1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    rw [hm1_reg gp (by decide) (by decide) (by decide) (by decide), hb2_gp]
  have hm1_in : InputMem m1 msg pk (encodeSig p) :=
    inputMem_of_byte_lt hs296_in (fun a ha => by
      rw [hm1_fr a (Or.inl (by rw [hb2_a0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb2_byte])
  -- 4. blk_H3 (300..304) + procMemcpyBytes(4): rhc (0x0FD0) -> HASH_IN+24
  have hH3 : Steps verifyImage m1 5 5 (blk_H3.res.toState m1) :=
    symRun_sound blk_H3 (codeAt_of_stage hst (off := 10) (len := 5) (by decide)) m1 hm1_pc'
      (by simp [blk_H3.res, Result.obligs, Oblig.all])
  set b3 := blk_H3.res.toState m1
  have hb3_pc : b3.pc = pcOf OFF_MEMCPY_BYTES := by simp [b3, blk_H3.res, E.eval, pcOf, OFF_MEMCPY_BYTES]
  have hb3_gp : b3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b3, blk_H3.res, RegFile.get, E.eval, hm1_gp]
  have hb3_a0 : b3.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 24) := by
    simp [b3, blk_H3.res, RegFile.get, E.eval, BinOp.eval, hm1_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb3_a1 : b3.getReg a1 = BitVec.ofNat 64 0x0FD0 := by simp [b3, blk_H3.res, RegFile.get, E.eval]
  have hb3_a2 : b3.getReg a2 = 4#64 := by simp [b3, blk_H3.res, RegFile.get, E.eval]
  have hb3_ra : b3.getReg ra = pcOf 305 := by simp [b3, blk_H3.res, RegFile.get, E.eval, pcOf]
  have hb3_byte : ∀ a, b3.getByte a = m1.getByte a := fun _ => rfl
  obtain ⟨m2, hm2, hm2_pc, hm2_reg, hm2_cp, hm2_fr⟩ :=
    procMemcpyBytes_spec codeAt_verify_memcpyBytes 4 b3 hb3_pc hb3_a2
      (by rw [hb3_a0]; decide) (by rw [hb3_a1]; decide) (Or.inr (by rw [hb3_a0, hb3_a1]; decide))
      (by rw [hb3_ra]; decide)
  have hm2_pc' : m2.pc = pcOf 305 := by rw [hm2_pc, hb3_ra]
  have hm2_gp : m2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    rw [hm2_reg gp (by decide) (by decide) (by decide) (by decide), hb3_gp]
  have hm2_in : InputMem m2 msg pk (encodeSig p) :=
    inputMem_of_byte_lt hm1_in (fun a ha => by
      rw [hm2_fr a (Or.inl (by rw [hb3_a0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb3_byte])
  -- 5. blk_H4 (305..308) + procMemcpyBytes(32): msg (0x00) -> HASH_IN+28
  have hH4 : Steps verifyImage m2 4 4 (blk_H4.res.toState m2) :=
    symRun_sound blk_H4 (codeAt_of_stage hst (off := 15) (len := 4) (by decide)) m2 hm2_pc'
      (by simp [blk_H4.res, Result.obligs, Oblig.all])
  set b4 := blk_H4.res.toState m2
  have hb4_pc : b4.pc = pcOf OFF_MEMCPY_BYTES := by simp [b4, blk_H4.res, E.eval, pcOf, OFF_MEMCPY_BYTES]
  have hb4_gp : b4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b4, blk_H4.res, RegFile.get, E.eval, hm2_gp]
  have hb4_a0 : b4.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 28) := by
    simp [b4, blk_H4.res, RegFile.get, E.eval, BinOp.eval, hm2_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb4_a1 : b4.getReg a1 = 0#64 := by simp [b4, blk_H4.res, RegFile.get, E.eval]
  have hb4_a2 : b4.getReg a2 = 32#64 := by simp [b4, blk_H4.res, RegFile.get, E.eval]
  have hb4_ra : b4.getReg ra = pcOf 309 := by simp [b4, blk_H4.res, RegFile.get, E.eval, pcOf]
  have hb4_byte : ∀ a, b4.getByte a = m2.getByte a := fun _ => rfl
  obtain ⟨m3, hm3, hm3_pc, hm3_reg, hm3_cp, hm3_fr⟩ :=
    procMemcpyBytes_spec codeAt_verify_memcpyBytes 32 b4 hb4_pc hb4_a2
      (by rw [hb4_a0]; decide) (by rw [hb4_a1]; decide) (Or.inr (by rw [hb4_a0, hb4_a1]; decide))
      (by rw [hb4_ra]; decide)
  have hm3_pc' : m3.pc = pcOf 309 := by rw [hm3_pc, hb4_ra]
  have hm3_gp : m3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    rw [hm3_reg gp (by decide) (by decide) (by decide) (by decide), hb4_gp]
  have hm3_in : InputMem m3 msg pk (encodeSig p) :=
    inputMem_of_byte_lt hm2_in (fun a ha => by
      rw [hm3_fr a (Or.inl (by rw [hb4_a0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb4_byte])
  have hpre : Steps verifyImage s 431 431 m3 :=
    Steps.of_eq (Steps.trans hH1 (Steps.trans hz1 (Steps.trans st294 (Steps.trans st295
      (Steps.trans hH2b (Steps.trans hm1 (Steps.trans hH3 (Steps.trans hm2 (Steps.trans hH4 hm3)))))))))
      (by omega) (by omega)
  -- Verify HASH_IN[0..64) matches `qHmsg p.rlo p.rhc msg`
  have hq : hashInput (((((m3.setReg a0 (BitVec.ofNat 64 ADDR_HASH_IN)).setReg a1 64#64).setReg a2
      (BitVec.ofNat 64 ADDR_HASH_OUT)).setReg t0 0#64).setPC (pcOf 309 + 16#64)) = qHmsg p.rlo p.rhc msg := by
    have hbyte_eq : ∀ a : Word,
        ((((((m3.setReg a0 (BitVec.ofNat 64 ADDR_HASH_IN)).setReg a1 64#64).setReg a2
          (BitVec.ofNat 64 ADDR_HASH_OUT)).setReg t0 0#64).setPC (pcOf 309 + 16#64)).getByte a) = m3.getByte a := fun _ => by
      simp only [getByte_setPC, getByte_setReg]
    have hadd8 : BitVec.ofNat 64 ADDR_HASH_IN + 8#64 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by decide
    have hadd24 : BitVec.ofNat 64 ADDR_HASH_IN + 24#64 = BitVec.ofNat 64 (ADDR_HASH_IN + 24) := by decide
    have hadd28 : BitVec.ofNat 64 ADDR_HASH_IN + 28#64 = BitVec.ofNat 64 (ADDR_HASH_IN + 28) := by decide
    refine hashInput_qHmsg
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide)])
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hbyte_eq]
      rw [hm3_fr _ (Or.inl (by rw [hb4_a0]; decide)), hb4_byte]
      rw [hm2_fr _ (Or.inl (by rw [hb3_a0]; decide)), hb3_byte]
      rw [hm1_fr _ (Or.inl (by rw [hb2_a0]; decide)), hb2_byte]
      simp only [s296, getByte_setPC, getByte_setByte_eq]; rfl
    · intro k hk1 hk8; rw [hbyte_eq]
      have hto : (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 k).toNat = ADDR_HASH_IN + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm3_fr _ (Or.inl (by rw [hb4_a0, hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb4_byte]
      rw [hm2_fr _ (Or.inl (by rw [hb3_a0, hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb3_byte]
      rw [hm1_fr _ (Or.inl (by rw [hb2_a0, hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb2_byte]
      have hne0 : BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 k ≠ BitVec.ofNat 64 ADDR_HASH_IN := by
        intro h; have := congrArg BitVec.toNat h; rw [hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
      simp only [s296, getByte_setPC, getByte_setByte_ne _ hne0, getByte_setReg]
      exact hz1_bytes k (by omega)
    · intro i hi; rw [hbyte_eq, hadd8]
      have hto : (BitVec.ofNat 64 (ADDR_HASH_IN + 8) + BitVec.ofNat 64 i).toNat = ADDR_HASH_IN + 8 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm3_fr _ (Or.inl (by rw [hb4_a0, hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb4_byte]
      rw [hm2_fr _ (Or.inl (by rw [hb3_a0, hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb3_byte]
      have hcp := hm1_cp i hi; rw [hb2_a0, hb2_a1] at hcp
      rw [hcp, hb2_byte]
      exact bytesAt_sig_rlo hs296_in.2.2 i hi
    · intro i hi; rw [hbyte_eq, hadd24]
      have hto : (BitVec.ofNat 64 (ADDR_HASH_IN + 24) + BitVec.ofNat 64 i).toNat = ADDR_HASH_IN + 24 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm3_fr _ (Or.inl (by rw [hb4_a0, hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb4_byte]
      have hcp := hm2_cp i hi; rw [hb3_a0, hb3_a1] at hcp
      rw [hcp, hb3_byte]
      exact bytesAt_sig_rhc hm1_in.2.2 i hi
    · intro i hi; rw [hbyte_eq, hadd28]
      have hcp := hm3_cp i hi; rw [hb4_a0, hb4_a1] at hcp
      rw [hcp, hb4_byte]
      have h0 : (0#64 : Word) = BitVec.ofNat 64 ADDR_MESSAGE := rfl
      rw [h0]; exact hm2_in.1 i hi
    · intro k hk60 hk64; rw [hbyte_eq]
      have hto : (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 k).toNat = ADDR_HASH_IN + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm3_fr _ (Or.inr (by rw [hb4_a0, hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb4_byte]
      rw [hm2_fr _ (Or.inr (by rw [hb3_a0, hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb3_byte]
      rw [hm1_fr _ (Or.inr (by rw [hb2_a0, hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb2_byte]
      have hne0 : BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 k ≠ BitVec.ofNat 64 ADDR_HASH_IN := by
        intro h; have := congrArg BitVec.toNat h; rw [hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
      simp only [s296, getByte_setPC, getByte_setByte_ne _ hne0, getByte_setReg]
      exact hz1_bytes k (by omega)
  exact ⟨m3, hpre, hm3_pc', hm3_gp, hm3_in, hq⟩

/-- Stage 1 (`stageHmsg`, `idx 290..359`, `≤ 8,200` cycles): computes `d ← hashHmsg p.rlo p.rhc msg`
and enforces `cpCanonical d p.cp` (PoW, strictly ascending CPORS leaf indices, Octopus size `≤ 92`,
and zero-padded unused Octopus slots), rejecting immediately at 1 compression otherwise. -/
theorem exec_stageHmsg {fuel maxRestCyc : Nat} {s : MachineState}
    {msg : Message} {pk : PublicKey} {p : ParsedSig}
    (hfuel : 8200 ≤ fuel)
    (hpc : s.pc = pcOf IDX_HMSG)
    (hin : InputMem s msg pk (encodeSig p))
    (cont : BitVec 256 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (d : BitVec 256) (s' : MachineState) (fuel' : Nat),
      cpCanonical d p.cp = true →
      fuel - 8200 ≤ fuel' →
      s'.pc = pcOf IDX_CPORS →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s0 = (hmsgPos d).zeroExtend 64 →
      readArr s' 0x2200#64 9 = (cpSorted d).map (BitVec.ofNat 64) →
      InputMem s' msg pk (encodeSig p) →
      ExecMatches verifyImage fuel' s' (cont d) maxRestCyc) :
    ExecMatches verifyImage fuel s
      (hashHmsg p.rlo p.rhc msg >>= fun d =>
        if !cpCanonical d p.cp then pure (.failure, 1)
        else (fun r => (r.1, 1 + r.2)) <$> cont d)
      (8200 + maxRestCyc) := by
  have hst := codeAt_verify_stageHmsg
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  obtain ⟨m3, hpre, hm3_pc', hm3_gp, hm3_in, hq⟩ := steps_stageHmsg_pre hpc hin
  -- 6. Execute hashScratch (insns 309..313, 1 block = 133 cycles, 5 fuel)
  have hcodeH : CodeAt verifyImage (pcOf 309) (hashScratch 0#12 64#12 0x180#12) := by
    have h := codeAt_of_stage hst (off := 19) (len := 5) (by decide)
    simpa [IDX_HMSG, stageHmsg, hashScratch] using h
  have hspec_h :
      (hashHmsg p.rlo p.rhc msg >>= fun d =>
        if !cpCanonical d p.cp then pure (.failure, 1)
        else (fun r => (r.1, 1 + r.2)) <$> cont d) =
      ((HashSpec.query (qHmsg p.rlo p.rhc msg) : OracleComp HashSpec (BitVec 256)) >>= fun d =>
        (fun r => (r.1, (qHmsg p.rlo p.rhc msg).blocks + r.2)) <$>
          (if !cpCanonical d p.cp then pure (.failure, 0) else cont d)) := by
    unfold hashHmsg; refine bind_congr fun d => ?_
    cases cpCanonical d p.cp <;> simp [blocks_qHmsg]
  have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  refine (ExecMatches.of_steps (by omega : 431 ≤ fuel) hpre
    (maxCyc := 7769 + maxRestCyc) ?_).mono_cycles (by omega)
  refine ((ExecMatches.of_hashScratch (maxCyc := 7635 + maxRestCyc) (by omega : 5 ≤ fuel - 431)
    hcodeH hm3_pc' (by rw [hm3_gp]; decide) (by decide)
    (by rw [hm3_gp]; decide) (by rw [hm3_gp]; decide) (by rw [hm3_gp]; decide)
    (by
      have h1 : m3.getReg gp + signExtend12 0#12 = BitVec.ofNat 64 ADDR_HASH_IN := by rw [hm3_gp]; decide
      have h2 : signExtend12 64#12 = 64#64 := by decide
      have h3 : m3.getReg gp + signExtend12 0x180#12 = BitVec.ofNat 64 ADDR_HASH_OUT := by rw [hm3_gp]; decide
      simpa only [h1, h2, h3] using hq) ?_).of_spec_eq hspec_h.symm).mono_cycles (by rw [blocks_qHmsg, hOQ]; omega)
  intro d
  set sPreH := ((((m3.setReg a0 (m3.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2
    (m3.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 309 + 16#64)
  set sH := writeHash sPreH d
  have hsH_pc : sH.pc = pcOf 314 := by simp [sH, sPreH, pc_writeHash, pcOf]
  have hsH_gp : sH.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    simp only [sH, sPreH, getReg_writeHash, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hm3_gp]
  have hsH_a2 : sPreH.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
    simp only [sPreH, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hm3_gp]; decide
  have hsH_in : InputMem sH msg pk (encodeSig p) :=
    inputMem_of_mem_lt hm3_in (fun wa _ hlt => by
      simp only [sH]
      rw [getMem_writeHash_hashOut_frame hsH_a2 (Or.inl (by have : ADDR_HASH_OUT = 0x2180 := rfl; omega))]
      simp only [sPreH, getMem_setPC, getMem_setReg])
  have hsH_out : ∀ k < 4, sH.getMem (BitVec.ofNat 64 (0x2180 + 8 * k)) = d.extractLsb' (64 * k) 64 := by
    intro k hk
    have hw := words32At_of_writeHash sPreH d (by rw [hsH_a2]; decide)
    rw [hsH_a2] at hw
    have h0 : BitVec.ofNat 64 (0x2180 + 8 * 0) = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
    have h1 : BitVec.ofNat 64 (0x2180 + 8 * 1) = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
    have h2 : BitVec.ofNat 64 (0x2180 + 8 * 2) = BitVec.ofNat 64 ADDR_HASH_OUT + 16#64 := by decide
    have h3 : BitVec.ofNat 64 (0x2180 + 8 * 3) = BitVec.ofNat 64 ADDR_HASH_OUT + 24#64 := by decide
    interval_cases k
    · rw [h0]; exact hw.1
    · rw [h1]; exact hw.2.1
    · rw [h2]; exact hw.2.2.1
    · rw [h3]; exact hw.2.2.2
  -- 7. blk_H5 (314..317): load d0, powVal, POW_THRESH = 37500
  have hH5 : Steps verifyImage sH 4 4 (blk_H5.res.toState sH) := by
    refine symRun_sound blk_H5 (codeAt_of_stage hst (off := 24) (len := 4) (by decide)) sH hsH_pc ?_
    simp [blk_H5.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsH_gp]; decide
  set b5 := blk_H5.res.toState sH
  have hb5_pc : b5.pc = pcOf 318 := by simp [b5, blk_H5.res, E.eval, pcOf]
  have hb5_gp : b5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b5, blk_H5.res, RegFile.get, E.eval, hsH_gp]
  have hb5_s0 : b5.getReg s0 = d.extractLsb' 0 64 := by
    have h0 := hsH_out 0 (by omega)
    simp only [b5, blk_H5.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hsH_gp]
    simpa [SCRATCH_BASE] using h0
  have hb5_t0 : b5.getReg t0 = d.extractLsb' 0 64 >>> (48#6 : BitVec 6).toNat := by
    have h0 := hsH_out 0 (by omega)
    simp only [b5, blk_H5.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hsH_gp, SCRATCH_BASE]
    have ha : (0x2000#64 : Word) + 0x180#64 = BitVec.ofNat 64 (0x2180 + 8 * 0) := by decide
    rw [ha, h0]; rfl
  have hb5_t1 : b5.getReg t1 = BitVec.ofNat 64 POW_THRESH := by
    simp [b5, blk_H5.res, RegFile.get, E.eval, POW_THRESH]
  have hb5_mem : ∀ wa, b5.getMem wa = sH.getMem wa := fun _ => rfl
  have hf_bltu1 : fetch verifyImage b5 = some (.base (.BLTU t0 t1 8#13)) :=
    fetch_stage_at hst (off := 28) (by rfl) (decode_bltu t0 t1 8#13 (by decide)) hb5_pc
  -- Case split on PoW check (`powGood d`)
  cases hpow : powGood d with
  | false =>
      have hcan : cpCanonical d p.cp = false := by simp [cpCanonical, cpAccept, hpow]
      rw [hcan]; simp only [Bool.not_false, ite_true]
      have hge : BitVec.ult (b5.getReg t0) (b5.getReg t1) = false := by
        rw [hb5_t0, hb5_t1, BitVec.ult, powVal_shift_extract]
        have hnp : ¬ (powVal d).toNat < POW_THRESH := by simpa [powGood] using hpow
        have hPT : (BitVec.ofNat 64 POW_THRESH).toNat = POW_THRESH := by decide
        rw [hPT]; simp [hnp]
      have st318 : Steps verifyImage b5 1 1 (b5.setPC (pcOf 319)) :=
        (step_bltu_not_taken hf_bltu1 hge).of_state_eq (by rw [hb5_pc]; rfl)
      have st319 : Steps verifyImage (b5.setPC (pcOf 319)) 1 1 (b5.setPC (pcOf OFF_HALT_FAIL)) :=
        (step_jal (fetch_stage_at hst (off := 29) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq
          (by rw [setReg_zero, pc_setPC', setPC_setPC, show pcOf 319 + signExtend21 (back21 319 OFF_HALT_FAIL) = pcOf OFF_HALT_FAIL by decide])
      have hfail : Steps verifyImage sH 6 6 (b5.setPC (pcOf OFF_HALT_FAIL)) :=
        Steps.of_eq (Steps.trans hH5 (Steps.trans st318 st319)) (by omega) (by omega)
      exact (ExecMatches.of_steps (by omega : 6 ≤ fuel - 431 - 5) hfail
        (ExecMatches.of_haltFail (by omega) codeAt_verify_haltFail rfl)).mono_cycles (by omega)
  | true =>
      have hlt_pow : BitVec.ult (b5.getReg t0) (b5.getReg t1) = true := by
        rw [hb5_t0, hb5_t1, BitVec.ult, powVal_shift_extract]
        have hp : (powVal d).toNat < POW_THRESH := by simpa [powGood] using hpow
        have hPT : (BitVec.ofNat 64 POW_THRESH).toNat = POW_THRESH := by decide
        rw [hPT]; simp [hp]
      have st318 : Steps verifyImage b5 1 1 (b5.setPC (pcOf 320)) :=
        (step_bltu_taken hf_bltu1 hlt_pow).of_state_eq (by rw [hb5_pc, show pcOf 318 + signExtend13 8#13 = pcOf 320 by decide])
      set s320 := b5.setPC (pcOf 320)
      -- 8. blk_H6 (320..324): s0 := pos, t0 := 0x2188, t1 := 0x2200, t2 := 3
      have hH6 : Steps verifyImage s320 5 5 (blk_H6.res.toState s320) :=
        symRun_sound blk_H6 (codeAt_of_stage hst (off := 30) (len := 5) (by decide)) s320 (pc_setPC' _ _)
          (by simp [blk_H6.res, Result.obligs, Oblig.all])
      set b6 := blk_H6.res.toState s320
      have hb6_pc : b6.pc = pcOf 325 := by simp [b6, blk_H6.res, E.eval, pcOf]
      have hb6_gp : b6.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp [b6, blk_H6.res, RegFile.get, E.eval, s320, hb5_gp]
      have hb6_s0 : b6.getReg s0 = (hmsgPos d).zeroExtend 64 := by
        simp only [b6, blk_H6.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, s320, getReg_setPC, hb5_s0]
        simpa [BitVec.toNat_ofNat] using hmsgPos_shift_extract d
      have hb6_t0 : b6.getReg t0 = BitVec.ofNat 64 (0x2188 + 8 * 0) := by
        simp [b6, blk_H6.res, RegFile.get, E.eval, BinOp.eval, s320, hb5_gp, SCRATCH_BASE]
      have hb6_t1 : b6.getReg t1 = BitVec.ofNat 64 (0x2200 + 24 * 0) := by
        simp [b6, blk_H6.res, RegFile.get, E.eval, BinOp.eval, s320, hb5_gp, SCRATCH_BASE]
      have hb6_t2 : b6.getReg t2 = BitVec.ofNat 64 (3 - 0) := by
        simp [b6, blk_H6.res, RegFile.get, E.eval]
      have hb6_mem : ∀ wa, b6.getMem wa = sH.getMem wa := fun wa => by
        simp only [b6, blk_H6.res, Result.toState_getMem, memEval, s320, getMem_setPC, hb5_mem]
      -- 9. 3-word unpack loop (325..340, 3 × 16 = 48 cycles)
      obtain ⟨u1, hu1, hu1_pc, hu1_t0, hu1_t1, hu1_t2, hu1_reg, hu1_f0, hu1_f1, hu1_f2, hu1_fr⟩ :=
        steps_hmsg_unpack_iter d 0 (by omega) b6 hb6_pc hb6_t0 hb6_t1 hb6_t2
          (by rw [hb6_mem]; exact hsH_out 1 (by omega))
      simp only [show (0 + 1 < 3) = true by decide, ite_true] at hu1_pc
      obtain ⟨u2, hu2, hu2_pc, hu2_t0, hu2_t1, hu2_t2, hu2_reg, hu2_f3, hu2_f4, hu2_f5, hu2_fr⟩ :=
        steps_hmsg_unpack_iter d 1 (by omega) u1 hu1_pc hu1_t0 hu1_t1 hu1_t2
          (by rw [hu1_fr _ (by decide) (by decide) (by decide), hb6_mem]; exact hsH_out 2 (by omega))
      simp only [show (1 + 1 < 3) = true by decide, ite_true] at hu2_pc
      obtain ⟨u3, hu3, hu3_pc, _, _, _, hu3_reg, hu3_f6, hu3_f7, hu3_f8, hu3_fr⟩ :=
        steps_hmsg_unpack_iter d 2 (by omega) u2 hu2_pc hu2_t0 hu2_t1 hu2_t2
          (by rw [hu2_fr _ (by decide) (by decide) (by decide), hu1_fr _ (by decide) (by decide) (by decide),
                hb6_mem]; exact hsH_out 3 (by omega))
      simp only [show ¬ (2 + 1 < 3) by decide, ite_false] at hu3_pc
      have hu3_gp : u3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        rw [hu3_reg gp (by decide) (by decide) (by decide) (by decide) (by decide),
            hu2_reg gp (by decide) (by decide) (by decide) (by decide) (by decide),
            hu1_reg gp (by decide) (by decide) (by decide) (by decide) (by decide), hb6_gp]
      have hu3_s0 : u3.getReg s0 = (hmsgPos d).zeroExtend 64 := by
        rw [hu3_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide),
            hu2_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide),
            hu1_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s0]
      have hu3_in : InputMem u3 msg pk (encodeSig p) :=
        inputMem_of_mem_lt hsH_in (fun wa _ hlt => by
          have hne : ∀ c : Nat, 0x2200 ≤ c → c < 2 ^ 64 → wa ≠ BitVec.ofNat 64 c := by
            intro c hc1 hc2 heq; subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2] at hlt; omega
          rw [hu3_fr _ (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)),
              hu2_fr _ (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)),
              hu1_fr _ (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)),
              hb6_mem])
      have hu3_arr : readArr u3 0x2200#64 9 =
          List.ofFn (fun j : Fin 9 => BitVec.ofNat 64 (hmsgField d j).toNat) := by
        apply List.ext_getElem
        · simp [readArr]
        · intro j hj1 hj2
          have hj9 : j < 9 := by simpa [readArr] using hj1
          simp only [readArr, List.getElem_map, List.getElem_range, List.getElem_ofFn]
          interval_cases j
          · rw [hu3_fr _ (by decide) (by decide) (by decide), hu2_fr _ (by decide) (by decide) (by decide)]
            simpa using hu1_f0
          · rw [hu3_fr _ (by decide) (by decide) (by decide), hu2_fr _ (by decide) (by decide) (by decide)]
            simpa using hu1_f1
          · rw [hu3_fr _ (by decide) (by decide) (by decide), hu2_fr _ (by decide) (by decide) (by decide)]
            simpa using hu1_f2
          · rw [hu3_fr _ (by decide) (by decide) (by decide)]
            simpa using hu2_f3
          · rw [hu3_fr _ (by decide) (by decide) (by decide)]
            simpa using hu2_f4
          · rw [hu3_fr _ (by decide) (by decide) (by decide)]
            simpa using hu2_f5
          · simpa using hu3_f6
          · simpa using hu3_f7
          · simpa using hu3_f8
      -- 10. blk_H7 (341..343) + procSortWords(0x2200, 9) (≤ 759 cycles)
      have hH7 : Steps verifyImage u3 3 3 (blk_H7.res.toState u3) :=
        symRun_sound blk_H7 (codeAt_of_stage hst (off := 51) (len := 3) (by decide)) u3 hu3_pc
          (by simp [blk_H7.res, Result.obligs, Oblig.all])
      set b7 := blk_H7.res.toState u3
      have hb7_pc : b7.pc = pcOf OFF_SORT_WORDS := by simp [b7, blk_H7.res, E.eval, pcOf, OFF_SORT_WORDS]
      have hb7_gp : b7.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b7, blk_H7.res, RegFile.get, E.eval, hu3_gp]
      have hb7_s0 : b7.getReg s0 = (hmsgPos d).zeroExtend 64 := by simp [b7, blk_H7.res, RegFile.get, E.eval, hu3_s0]
      have hb7_a0 : b7.getReg a0 = 0x2200#64 := by
        simp [b7, blk_H7.res, RegFile.get, E.eval, BinOp.eval, hu3_gp, SCRATCH_BASE]
      have hb7_a1 : b7.getReg a1 = 9#64 := by simp [b7, blk_H7.res, RegFile.get, E.eval]
      have hb7_ra : b7.getReg ra = pcOf 344 := by simp [b7, blk_H7.res, RegFile.get, E.eval, pcOf]
      have hb7_mem : ∀ wa, b7.getMem wa = u3.getMem wa := fun _ => rfl
      obtain ⟨cS, sS, hcS, hsS, hsS_pc, hsS_reg, hsS_fr, hsS_perm, hsS_pw⟩ :=
        procSortWords_spec codeAt_verify_sortWords 9 b7 hb7_pc hb7_a1
          (by rw [hb7_a0]; decide) (by rw [hb7_a0]; decide) (by rw [hb7_ra]; decide)
      rw [hb7_a0] at hsS_perm hsS_pw hsS_fr
      have hsS_arr : readArr sS 0x2200#64 9 = (cpSorted d).map (BitVec.ofNat 64) := by
        have hzext : List.ofFn (fun j : Fin 9 => BitVec.ofNat 64 (hmsgField d j).toNat) =
            List.ofFn (fun j : Fin 9 => (hmsgField d j).zeroExtend 64) := by
          congr 1; funext j; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (by omega : (hmsgField d j).toNat < 2 ^ 64)]
        have hperm : (readArr sS 0x2200#64 9).Perm (List.ofFn (fun j : Fin 9 => (hmsgField d j).zeroExtend 64)) := by
          have hb7_arr : readArr b7 0x2200#64 9 = readArr u3 0x2200#64 9 := by
            unfold readArr; simp only [hb7_mem]
          rw [hb7_arr, hu3_arr, hzext] at hsS_perm; exact hsS_perm
        have h := sorted_words_eq_cpSorted d (readArr sS 0x2200#64 9) hperm hsS_pw
        rw [← h, List.map_map]; simp [Function.comp_def, BitVec.ofNat_toNat]
      have hsS_pc' : sS.pc = pcOf 344 := by rw [hsS_pc, hb7_ra]
      have hsS_gp : sS.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        rw [hsS_reg gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb7_gp]
      have hsS_s0 : sS.getReg s0 = (hmsgPos d).zeroExtend 64 := by
        rw [hsS_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb7_s0]
      have hsS_in : InputMem sS msg pk (encodeSig p) :=
        inputMem_of_mem_lt hu3_in (fun wa _ hlt => by
          rw [hsS_fr wa (fun k hk heq => by
            subst heq
            have hto : (0x2200#64 + BitVec.ofNat 64 (8 * k)).toNat = 0x2200 + 8 * k := by
              rw [BitVec.toNat_add, show (0x2200#64 : Word).toNat = 0x2200 by decide,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hto] at hlt; omega), hb7_mem])
      -- 11. blk_H8 (344..347) + procOctCount(9, 17, 1) (≤ 5,664 cycles)
      have hH8 : Steps verifyImage sS 4 4 (blk_H8.res.toState sS) :=
        symRun_sound blk_H8 (codeAt_of_stage hst (off := 54) (len := 4) (by decide)) sS hsS_pc'
          (by simp [blk_H8.res, Result.obligs, Oblig.all])
      set b8 := blk_H8.res.toState sS
      have hb8_pc : b8.pc = pcOf OFF_OCT_COUNT := by simp [b8, blk_H8.res, E.eval, pcOf, OFF_OCT_COUNT]
      have hb8_gp : b8.getReg gp = 0x2000#64 := by simp [b8, blk_H8.res, RegFile.get, E.eval, hsS_gp, SCRATCH_BASE]
      have hb8_s0 : b8.getReg s0 = (hmsgPos d).zeroExtend 64 := by simp [b8, blk_H8.res, RegFile.get, E.eval, hsS_s0]
      have hb8_a0 : b8.getReg a0 = 9#64 := by simp [b8, blk_H8.res, RegFile.get, E.eval]
      have hb8_a1 : b8.getReg a1 = 17#64 := by simp [b8, blk_H8.res, RegFile.get, E.eval]
      have hb8_a2 : b8.getReg a2 = 1#64 := by simp [b8, blk_H8.res, RegFile.get, E.eval]
      have hb8_ra : b8.getReg ra = pcOf 348 := by simp [b8, blk_H8.res, RegFile.get, E.eval, pcOf]
      have hb8_mem : ∀ wa, b8.getMem wa = sS.getMem wa := fun _ => rfl
      have hb8_slot : ∀ u (hu : u < 9), b8.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u)) =
          BitVec.ofNat 64 ((cpSorted d)[u]'(by rw [cpSorted_length]; exact hu)) := by
        intro u hu
        have h := congrArg (fun l => l[u]?) hsS_arr
        have h1 : (readArr sS 0x2200#64 9)[u]? = some (sS.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) := by
          simp [readArr, List.getElem?_range hu]
        have h2 : ((cpSorted d).map (BitVec.ofNat 64))[u]? =
            some (BitVec.ofNat 64 ((cpSorted d)[u]'(by rw [cpSorted_length]; exact hu))) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [cpSorted_length]; exact hu)]; rfl
        rw [h1, h2] at h; rw [hb8_mem]; exact Option.some.inj h
      have hb8_idxs_eq : ((List.range 9).map fun u => ((b8.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> 1).toNat) =
          cpIdxs d := by
        apply List.ext_getElem
        · simp [cpIdxs, cpSorted_length, CP_K]
        · intro u hu1 hu2
          have hu9 : u < 9 := by simpa using hu1
          simp only [List.getElem_map, List.getElem_range, cpIdxs, CP_C]
          rw [hb8_slot u hu9]
          have hu_s : u < (cpSorted d).length := by rw [cpSorted_length, CP_K]; exact hu9
          have hlt := cpSorted_mem_lt d (cpSorted d)[u] (List.getElem_mem hu_s)
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.shiftRight_eq_div_pow]
      have hb8_lt : ∀ u < 9, ((b8.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> 1).toNat < 2 ^ 30 := by
        intro u hu
        rw [hb8_slot u hu]
        have hu_s : u < (cpSorted d).length := by rw [cpSorted_length, CP_K]; exact hu
        have hlt := cpSorted_mem_lt d (cpSorted d)[u] (List.getElem_mem hu_s)
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.shiftRight_eq_div_pow]; omega
      obtain ⟨cO, sO, hcO, hsO, hsO_pc, hsO_a0, hsO_reg, hsO_fr⟩ :=
        procOctCount_spec codeAt_verify_octCount 9 17 1 b8 (by omega) (by omega) (by omega) (by omega)
          hb8_pc hb8_gp hb8_a0 hb8_a1 hb8_a2 (by rw [hb8_ra]; decide) hb8_lt
      rw [hb8_idxs_eq] at hsO_a0
      have hsO_pc' : sO.pc = pcOf 348 := by rw [hsO_pc, hb8_ra]
      have hsO_gp : sO.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        rw [hsO_reg gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb8_gp]; rfl
      have hsO_s0 : sO.getReg s0 = (hmsgPos d).zeroExtend 64 := by
        rw [hsO_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb8_s0]
      have hsO_in : InputMem sO msg pk (encodeSig p) :=
        inputMem_of_mem_lt hsS_in (fun wa _ hlt => by rw [hsO_fr wa (Or.inl (by omega)), hb8_mem])
      have hsO_arr : readArr sO 0x2200#64 9 = (cpSorted d).map (BitVec.ofNat 64) := by
        rw [← hsS_arr]; unfold readArr; apply List.map_congr_left; intro u hu
        have hu9 : u < 9 := List.mem_range.mp hu
        have hto : (0x2200#64 + BitVec.ofNat 64 (8 * u)).toNat = 0x2200 + 8 * u := by
          rw [BitVec.toNat_add, show (0x2200#64 : Word).toNat = 0x2200 by decide,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsO_fr _ (Or.inl (by rw [hto]; omega)), hb8_mem]
      -- Insns 348..349: addi t0 zero 93; bltu a0 t0 8
      let s349 := (sO.setReg t0 93#64).setPC (pcOf 349)
      have st348 : Steps verifyImage sO 1 1 s349 :=
        (step_addi (fetch_stage_at hst (off := 58) (by rfl) (decode_addi ..) hsO_pc')).of_state_eq
          (by rw [getReg_zero, signExtend12_val (by omega), BitVec.zero_add, hsO_pc']; rfl)
      have hf_bltu2 : fetch verifyImage s349 = some (.base (.BLTU a0 t0 8#13)) :=
        fetch_stage_at hst (off := 59) (by rfl) (decode_bltu a0 t0 8#13 (by decide)) rfl
      have hsO_step_mid : Steps verifyImage sH (4 + 1 + 5 + 16 + 16 + 16 + 3 + cS + 4 + cO + 1)
          (4 + 1 + 5 + 16 + 16 + 16 + 3 + cS + 4 + cO + 1) s349 :=
        Steps.of_eq (Steps.trans hH5 (Steps.trans st318 (Steps.trans hH6 (Steps.trans hu1
          (Steps.trans hu2 (Steps.trans hu3 (Steps.trans hH7 (Steps.trans hsS
            (Steps.trans hH8 (Steps.trans hsO st348)))))))))) (by omega) (by omega)
      -- Upper bound on `octSize`
      have hoct_bound : ∀ rem (l : List Nat), octSizeAux rem l ≤ rem * l.length := by
        intro rem; induction rem with
        | zero => intro l; simp [octSizeAux]
        | succ r ih =>
            intro l; simp only [octSizeAux]
            have h1 := octStep_snd_le l
            have h2 := ih (octStep l).1
            have h3 := octStep_length_le l
            have h4 : r * (octStep l).1.length ≤ r * l.length := Nat.mul_le_mul_left _ h3
            rw [Nat.succ_mul]; omega
      have hsz_lt : octSize (cpIdxs d) ≤ 17 * 9 := by
        have h := hoct_bound 17 (cpIdxs d)
        have hlen : (cpIdxs d).length = 9 := by simp [cpIdxs, cpSorted_length, CP_K]
        rw [hlen] at h; exact h
      -- Case split on `ascStrict (cpIdxs d) && decide (octSize (cpIdxs d) ≤ CP_MMAX)`
      by_cases hacc : ascStrict (cpIdxs d) = true ∧ octSize (cpIdxs d) ≤ CP_MMAX
      · have hpw : (cpIdxs d).Pairwise (· < ·) := (ascStrict_iff_pairwise _).mp hacc.1
        have ha0_m : sO.getReg a0 = BitVec.ofNat 64 (octSize (cpIdxs d)) := by
          rw [hsO_a0, if_pos hpw, show (17 : Nat) = CP_A from rfl, octCountList_eq_octSize hpw]
        have hlt93 : BitVec.ult (s349.getReg a0) (s349.getReg t0) = true := by
          dsimp only [s349]
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_eq (by decide),
            ha0_m, BitVec.ult, BitVec.toNat_ofNat, show (93#64 : Word).toNat = 93 by decide, Nat.mod_eq_of_lt (by omega)]
          have : CP_MMAX = 92 := rfl; simp; omega
        have st349 : Steps verifyImage s349 1 1 (s349.setPC (pcOf 351)) :=
          (step_bltu_taken hf_bltu2 hlt93).of_state_eq
            (by rw [show s349.pc = pcOf 349 from pc_setPC' _ _, show pcOf 349 + signExtend13 8#13 = pcOf 351 by decide])
        set s351 := s349.setPC (pcOf 351)
        -- 12. blk_H9 (351..357) + procCheckZeroWords(0x120 + 16*m, 2*(92-m))
        have hH9 : Steps verifyImage s351 7 7 (blk_H9.res.toState s351) :=
          symRun_sound blk_H9 (codeAt_of_stage hst (off := 61) (len := 7) (by decide)) s351 (pc_setPC' _ _)
            (by simp [blk_H9.res, Result.obligs, Oblig.all])
        set b9 := blk_H9.res.toState s351
        set m := octSize (cpIdxs d)
        have hm92 : m ≤ 92 := hacc.2
        have hs349_gp : s349.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
          dsimp only [s349]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hsO_gp]
        have hs349_s0 : s349.getReg s0 = (hmsgPos d).zeroExtend 64 := by
          dsimp only [s349]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hsO_s0]
        have hs349_a0 : s349.getReg a0 = BitVec.ofNat 64 m := by
          dsimp only [s349]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), ha0_m]
        have hb9_pc : b9.pc = pcOf OFF_CHECK_ZERO_WORDS := by simp [b9, blk_H9.res, E.eval, pcOf, OFF_CHECK_ZERO_WORDS]
        have hb9_gp : b9.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
          simp [b9, blk_H9.res, RegFile.get, E.eval, s351, hs349_gp]
        have hb9_s0 : b9.getReg s0 = (hmsgPos d).zeroExtend 64 := by
          simp [b9, blk_H9.res, RegFile.get, E.eval, s351, hs349_s0]
        have hb9_ra : b9.getReg ra = pcOf 358 := by simp [b9, blk_H9.res, RegFile.get, E.eval, pcOf]
        have hb9_a0 : b9.getReg a0 = BitVec.ofNat 64 (0x120 + 16 * m) := by
          simp only [b9, blk_H9.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
            s351, getReg_setPC, hs349_a0]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_shiftLeft,
            show (4#64 : Word).toNat % 64 = 4 by decide, show (0x120#64 : Word).toNat = 0x120 by decide,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (by omega : m * 2 ^ 4 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : m * 2 ^ 4 + 0x120 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 0x120 + 16 * m < 2 ^ 64)]; omega
        have hb9_a1 : b9.getReg a1 = BitVec.ofNat 64 (2 * (92 - m)) := by
          simp only [b9, blk_H9.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
            s351, getReg_setPC, hs349_a0]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub,
            show (92#64 : Word).toNat = 92 by decide, show (1#64 : Word).toNat % 64 = 1 by decide,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * (92 - m) < 2 ^ 64)]
          have hsub : (2 ^ 64 - m + 92) % 2 ^ 64 = 92 - m := by
            rw [show 2 ^ 64 - m + 92 = 2 ^ 64 + (92 - m) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          rw [hsub, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        have hb9_mem : ∀ wa, b9.getMem wa = sO.getMem wa := fun _ => by
          simp only [b9, blk_H9.res, Result.toState_getMem, memEval, s351, s349, getMem_setPC, getMem_setReg]
        have hMB : MEMORY_BYTES = 16777216 := rfl
        have ha0_to : (b9.getReg a0).toNat = 0x120 + 16 * m := by
          rw [hb9_a0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨cZ, sZ, hcZ, hsZ, hsZ_pc, hsZ_a0, hsZ_reg, hsZ_mem⟩ :=
          procCheckZeroWords_spec codeAt_verify_checkZeroWords (2 * (92 - m)) b9 hb9_pc hb9_a1
            (by rw [ha0_to]; omega) (by rw [ha0_to]; omega) (by rw [hb9_ra]; decide)
        rw [hb9_a0] at hsZ_a0
        have hiff : (∀ j < 2 * (92 - m), b9.getMem (BitVec.ofNat 64 (0x120 + 16 * m) + BitVec.ofNat 64 (8 * j)) = 0#64) ↔
            octPadZero p.cp.oct m = true := by
          simp only [hb9_mem]
          exact checkZeroWords_iff_octPadZero hm92 (fun j => words16At_sig_cpOct hsO_in.2.2 j)
        have hsZ_pc' : sZ.pc = pcOf 358 := by rw [hsZ_pc, hb9_ra]
        have hf_bne3 : fetch verifyImage sZ = some (.base (.BNE a0 zero 8#13)) :=
          fetch_stage_at hst (off := 68) (by rfl) (decode_bne a0 zero 8#13 (by decide)) hsZ_pc'
        cases hpad : octPadZero p.cp.oct m with
        | false =>
            have hcan : cpCanonical d p.cp = false := by simp [cpCanonical, m, hpad]
            rw [hcan]; simp only [Bool.not_false, ite_true]
            have ha0_0 : sZ.getReg a0 = sZ.getReg zero := by
              rw [hsZ_a0, getReg_zero, if_neg (by intro h; have := hiff.mp h; rw [hpad] at this; exact Bool.false_ne_true this)]
            have st358 : Steps verifyImage sZ 1 1 (sZ.setPC (pcOf 359)) :=
              (step_bne_not_taken hf_bne3 ha0_0).of_state_eq (by rw [hsZ_pc']; rfl)
            have st359 : Steps verifyImage (sZ.setPC (pcOf 359)) 1 1 (sZ.setPC (pcOf OFF_HALT_FAIL)) :=
              (step_jal (fetch_stage_at hst (off := 69) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq
                (by rw [setReg_zero, pc_setPC', setPC_setPC, show pcOf 359 + signExtend21 (back21 359 OFF_HALT_FAIL) = pcOf OFF_HALT_FAIL by decide])
            have htot : Steps verifyImage sH (4 + 1 + 5 + 16 + 16 + 16 + 3 + cS + 4 + cO + 1 + 1 + 7 + cZ + 1 + 1)
                (4 + 1 + 5 + 16 + 16 + 16 + 3 + cS + 4 + cO + 1 + 1 + 7 + cZ + 1 + 1) (sZ.setPC (pcOf OFF_HALT_FAIL)) :=
              Steps.of_eq (Steps.trans hsO_step_mid (Steps.trans st349 (Steps.trans hH9 (Steps.trans hsZ (Steps.trans st358 st359)))))
                (by omega) (by omega)
            exact (ExecMatches.of_steps (by omega) htot
              (ExecMatches.of_haltFail (by omega) codeAt_verify_haltFail rfl)).mono_cycles (by omega)
        | true =>
            have hcan : cpCanonical d p.cp = true := by
              simp [cpCanonical, cpAccept, hpow, hacc.1, hacc.2, m, hpad]
            rw [hcan]; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            have ha0_1 : sZ.getReg a0 ≠ sZ.getReg zero := by
              rw [hsZ_a0, getReg_zero, if_pos (hiff.mpr hpad)]; decide
            have st358 : Steps verifyImage sZ 1 1 (sZ.setPC (pcOf IDX_CPORS)) :=
              (step_bne_taken hf_bne3 ha0_1).of_state_eq (by rw [hsZ_pc', show pcOf 358 + signExtend13 8#13 = pcOf IDX_CPORS by decide])
            have htot : Steps verifyImage sH (4 + 1 + 5 + 16 + 16 + 16 + 3 + cS + 4 + cO + 1 + 1 + 7 + cZ + 1)
                (4 + 1 + 5 + 16 + 16 + 16 + 3 + cS + 4 + cO + 1 + 1 + 7 + cZ + 1) (sZ.setPC (pcOf IDX_CPORS)) :=
              Steps.of_eq (Steps.trans hsO_step_mid (Steps.trans st349 (Steps.trans hH9 (Steps.trans hsZ st358))))
                (by omega) (by omega)
            refine (ExecMatches.of_steps (maxCyc := maxRestCyc) (by omega) htot ?_).mono_cycles (by omega)
            exact hcont d (sZ.setPC (pcOf IDX_CPORS)) _ hcan (by omega) rfl
              (by rw [getReg_setPC, hsZ_reg gp (by decide) (by decide) (by decide), hb9_gp])
              (by rw [getReg_setPC, hsZ_reg s0 (by decide) (by decide) (by decide), hb9_s0])
              (by rw [← hsO_arr]; unfold readArr; apply List.map_congr_left; intro u _; rw [getMem_setPC, hsZ_mem, hb9_mem])
              (inputMem_of_mem_lt hsO_in (fun wa _ _ => by rw [getMem_setPC, hsZ_mem, hb9_mem]))
      · have hcan : cpCanonical d p.cp = false := by
          unfold cpCanonical cpAccept
          by_cases h1 : ascStrict (cpIdxs d) = true
          · have h2 : ¬ octSize (cpIdxs d) ≤ CP_MMAX := fun hle => hacc ⟨h1, hle⟩
            simp [hpow, h1, h2]
          · simp [hpow, h1]
        rw [hcan]; simp only [Bool.not_false, ite_true]
        have hge93 : BitVec.ult (s349.getReg a0) (s349.getReg t0) = false := by
          dsimp only [s349]
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_eq (by decide),
            hsO_a0, BitVec.ult]
          split_ifs with hpw
          · rw [show (17 : Nat) = CP_A from rfl, octCountList_eq_octSize hpw, BitVec.toNat_ofNat, show (93#64 : Word).toNat = 93 by decide, Nat.mod_eq_of_lt (by omega)]
            have h1 : ascStrict (cpIdxs d) = true := (ascStrict_iff_pairwise _).mpr hpw
            have h2 : ¬ octSize (cpIdxs d) ≤ CP_MMAX := fun hle => hacc ⟨h1, hle⟩
            have : CP_MMAX = 92 := rfl; simp; omega
          · decide
        have st349 : Steps verifyImage s349 1 1 (s349.setPC (pcOf 350)) :=
          (step_bltu_not_taken hf_bltu2 hge93).of_state_eq
            (by rw [show s349.pc = pcOf 349 from pc_setPC' _ _, show pcOf 349 + 4#64 = pcOf 350 by decide])
        have st350 : Steps verifyImage (s349.setPC (pcOf 350)) 1 1 (s349.setPC (pcOf OFF_HALT_FAIL)) :=
          (step_jal (fetch_stage_at hst (off := 60) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq
            (by rw [setReg_zero, pc_setPC', setPC_setPC, show pcOf 350 + signExtend21 (back21 350 OFF_HALT_FAIL) = pcOf OFF_HALT_FAIL by decide])
        have htot : Steps verifyImage sH (4 + 1 + 5 + 16 + 16 + 16 + 3 + cS + 4 + cO + 1 + 1 + 1)
            (4 + 1 + 5 + 16 + 16 + 16 + 3 + cS + 4 + cO + 1 + 1 + 1) (s349.setPC (pcOf OFF_HALT_FAIL)) :=
          Steps.of_eq (Steps.trans hsO_step_mid (Steps.trans st349 st350)) (by omega) (by omega)
        exact (ExecMatches.of_steps (by omega) htot
          (ExecMatches.of_haltFail (by omega) codeAt_verify_haltFail rfl)).mono_cycles (by omega)

/-! ### 3. Stage 2 (`stageCpors`, `idx 360..403`, `≤ 29,600` cycles) -/

private def cpRemSteps : List Nat → Nat
  | [] => 0
  | f :: rest => (CP_C - f % CP_C) + cpRemSteps rest

private theorem cpRemSteps_eq_foldl : ∀ (l : List Nat) (init : Nat),
    l.foldl (fun acc f => acc + (CP_C - f % CP_C)) init = init + cpRemSteps l
  | [], init => by simp [cpRemSteps]
  | f :: rest, init => by simp only [List.foldl_cons, cpRemSteps]; rw [cpRemSteps_eq_foldl rest]; omega

private theorem cpRemSteps_le : ∀ (l : List Nat), cpRemSteps l ≤ 2 * l.length
  | [] => by simp [cpRemSteps]
  | f :: rest => by
      simp only [cpRemSteps, List.length_cons]
      have := cpRemSteps_le rest; unfold CP_C; omega

/-- Inner 9-chain CPORS verification loop (`idx 367..393`), refining `cpLeavesV`. -/
private theorem exec_cpLeaves_loop {msg : Message} {pk : PublicKey} {p : ParsedSig}
    (pos : BitVec 43) (d : BitVec 256) (maxRestCyc : Nat)
    (cont : List (Nat × Bytes 16) → OracleComp HashSpec (Exit × Nat)) :
    ∀ (rem : Nat) (j : Nat) (acc : List (Nat × Bytes 16)) (fuel : Nat) (s : MachineState),
      1 ≤ rem → rem + j = 9 →
      acc.length = j →
      45 * rem + 13 * cpRemSteps ((cpSorted d).drop j) ≤ fuel →
      s.pc = pcOf 367 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s0 = (pos).zeroExtend 64 →
      s.getReg s1 = BitVec.ofNat 64 j →
      s.getReg s2 = BitVec.ofNat 64 (0x90 + 16 * j) →
      s.getReg s3 = BitVec.ofNat 64 (0x2200 + 8 * j) →
      s.getReg s4 = BitVec.ofNat 64 (0x2420 + 16 * j) →
      s.getReg s5 = BitVec.ofNat 64 (0x2520 + 8 * j) →
      s.getReg s6 = ((1#64 : Word) <<< 32) →
      readArr s 0x2200#64 9 = (cpSorted d).map (BitVec.ofNat 64) →
      OctBufAt s 0 acc →
      InputMem s msg pk (encodeSig p) →
      (∀ (leaves : List (Nat × Bytes 16)) (s' : MachineState) (fuel' : Nat),
        fuel - (45 * rem + 13 * cpRemSteps ((cpSorted d).drop j)) ≤ fuel' →
        leaves.length = rem →
        leaves.map Prod.fst = ((cpSorted d).drop j).map (· / CP_C) →
        s'.pc = pcOf 394 →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s0 = pos.zeroExtend 64 →
        s'.getReg s2 = 0x120#64 →
        OctBufAt s' 0 (acc ++ leaves) →
        InputMem s' msg pk (encodeSig p) →
        ExecMatches verifyImage fuel' s' (cont (acc ++ leaves)) maxRestCyc) →
      ExecMatches verifyImage fuel s
        (cpLeavesV pos p.cp.chain ((cpSorted d).drop j) j >>= fun leaves =>
          (fun r => (r.1, cpRemSteps ((cpSorted d).drop j) + r.2)) <$> cont (acc ++ leaves))
        (45 * rem + 142 * cpRemSteps ((cpSorted d).drop j) + maxRestCyc) := by
  intro rem
  induction rem with
  | zero =>
      intro _ _ _ _ h1
      omega
  | succ rem ih =>
      intro j acc fuel s _ hrem haccL hfuel hpc hgp hs0 hs1 hs2 hs3 hs4 hs5 hs6 harr hbuf hin hcont
      have hst := codeAt_verify_stageCpors
      have hj9 : j < 9 := by omega
      have hlenS : (cpSorted d).length = 9 := cpSorted_length d
      set f := (cpSorted d)[j]'(by omega)
      have hf_lt : f < 2 ^ 18 := cpSorted_mem_lt d f (List.getElem_mem _)
      have hdrop : (cpSorted d).drop j = f :: (cpSorted d).drop (j + 1) := List.drop_eq_getElem_cons (by omega)
      have hslot : s.getMem (BitVec.ofNat 64 (0x2200 + 8 * j)) = BitVec.ofNat 64 f := by
        have h := congrArg (fun l => l[j]?) harr
        have h1 : (readArr s 0x2200#64 9)[j]? = some (s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * j))) := by
          simp [readArr, List.getElem?_range hj9]
        have h2 : ((cpSorted d).map (BitVec.ofNat 64))[j]? = some (BitVec.ofNat 64 f) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
        rw [h1, h2] at h
        have ha : (0x2200#64 : Word) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x2200 + 8 * j) := by
          rw [← BitVec.ofNat_add]
        rw [← ha]; exact Option.some.inj h
      have hch := words16At_sig_cpChain hin.2.2 ⟨j, hj9⟩
      have hMB : MEMORY_BYTES = 16777216 := rfl
      have ht2_0 : (BitVec.ofNat 64 (0x90 + 16 * j)).toNat = 0x90 + 16 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have ht2_8 : (BitVec.ofNat 64 (0x90 + 16 * j) + 8#64).toNat = 0x90 + 16 * j + 8 := by
        rw [BitVec.toNat_add, ht2_0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
      have ht3_0 : (BitVec.ofNat 64 (0x2200 + 8 * j)).toNat = 0x2200 + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have ht5_0 : (BitVec.ofNat 64 (0x2520 + 8 * j)).toNat = 0x2520 + 8 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hA0 : (0x2000#64 : Word) + 0x1A0#64 = BitVec.ofNat 64 ADDR_CUR_NODE := by decide
      have hA8 : (0x2000#64 : Word) + 0x1A8#64 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 := by decide
      have hC0_to : (BitVec.ofNat 64 ADDR_CUR_NODE).toNat = 0x21A0 := by decide
      have hC8_to : (BitVec.ofNat 64 ADDR_CUR_NODE + 8#64).toNat = 0x21A8 := by decide
      -- 1. blk_C1 (367..385, 19 steps)
      have hC1 : Steps verifyImage s 19 19 (blk_C1.res.toState s) := by
        refine symRun_sound blk_C1 (codeAt_of_stage hst (off := 7) (len := 19) (by decide)) s hpc ?_
        simp only [blk_C1.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hgp, hs2, hs3, hs5, SCRATCH_BASE, BitVec.add_zero, hA0, hA8, accessValid, rangeValid]
        repeat' (apply And.intro)
        all_goals first
          | exact True.intro
          | (rw [ht2_0]; simp; omega)
          | (rw [ht2_8]; simp; omega)
          | (rw [ht3_0]; simp; omega)
          | (rw [ht5_0]; simp; omega)
          | (rw [hC0_to]; simp; omega)
          | (rw [hC8_to]; simp; omega)
          | (intro h; have := congrArg BitVec.toNat h
             simp only [ht2_8, ht3_0, hC0_to, hC8_to] at this; omega)
      set b1 := blk_C1.res.toState s
      have hb1_pc : b1.pc = pcOf OFF_CHAIN := by simp [b1, blk_C1.res, E.eval, pcOf, OFF_CHAIN]
      have hb1_gp : b1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b1, blk_C1.res, RegFile.get, E.eval, hgp]
      have hb1_s0 : b1.getReg s0 = pos.zeroExtend 64 := by simp [b1, blk_C1.res, RegFile.get, E.eval, hs0]
      have hb1_s1 : b1.getReg s1 = BitVec.ofNat 64 j := by simp [b1, blk_C1.res, RegFile.get, E.eval, hs1]
      have hb1_s2 : b1.getReg s2 = BitVec.ofNat 64 (0x90 + 16 * (j + 1)) := by
        simp only [b1, blk_C1.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs2]
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hb1_s3 : b1.getReg s3 = BitVec.ofNat 64 (0x2200 + 8 * (j + 1)) := by
        simp only [b1, blk_C1.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs3]
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hb1_s4 : b1.getReg s4 = BitVec.ofNat 64 (0x2420 + 16 * j) := by simp [b1, blk_C1.res, RegFile.get, E.eval, hs4]
      have hb1_s5 : b1.getReg s5 = BitVec.ofNat 64 (0x2520 + 8 * (j + 1)) := by
        simp only [b1, blk_C1.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs5]
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hb1_s6 : b1.getReg s6 = ((1#64 : Word) <<< 32) := by simp [b1, blk_C1.res, RegFile.get, E.eval, hs6]
      have hb1_ra : b1.getReg ra = pcOf 386 := by simp [b1, blk_C1.res, RegFile.get, E.eval, pcOf]
      have hb1_a0 : b1.getReg a0 = BitVec.ofNat 64 (CP_C - f % CP_C) := by
        simp only [b1, blk_C1.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs3, hslot]
        exact cp_steps_eq f hf_lt
      have hb1_a1 : b1.getReg a1 = addrHdrW0 TAG_CP_CHAIN 0#8 (pos48 pos) := by
        simp only [b1, blk_C1.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs0]
        simpa [TAG_CP_CHAIN, BitVec.toNat_ofNat] using addrHdrW0_cp_eq TAG_CP_CHAIN pos
      have hb1_a2 : b1.getReg a2 = addrHdrW1 (addr16 (f / CP_C)) (addr16 ((f / CP_C) / 2 ^ 16)) (addr16 (f % CP_C)) 0#16 := by
        simp only [b1, blk_C1.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs3, hslot]
        simpa [CP_C, BitVec.toNat_ofNat] using addrHdrW1_cpChain_eq f hf_lt
      have hb1_a3 : b1.getReg a3 = ((1#64 : Word) <<< 32) := by simp [b1, blk_C1.res, RegFile.get, E.eval, hs6]
      have hne_c0_5 : BitVec.ofNat 64 ADDR_CUR_NODE ≠ BitVec.ofNat 64 (0x2520 + 8 * j) := by
        intro h; have := congrArg BitVec.toNat h; rw [hC0_to, ht5_0] at this; omega
      have hne_c8_5 : BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 ≠ BitVec.ofNat 64 (0x2520 + 8 * j) := by
        intro h; have := congrArg BitVec.toNat h; rw [hC8_to, ht5_0] at this; omega
      have hb1_cur : Words16At b1 (BitVec.ofNat 64 ADDR_CUR_NODE) (p.cp.chain ⟨j, hj9⟩) := by
        constructor
        · simp only [b1, blk_C1.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hgp, hs2, hs5, SCRATCH_BASE, BitVec.add_zero, hA0, hA8,
            if_neg hne_c0_5, if_neg (by decide : BitVec.ofNat 64 ADDR_CUR_NODE ≠ BitVec.ofNat 64 ADDR_CUR_NODE + 8#64), ite_true]
          exact hch.1
        · simp only [b1, blk_C1.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hgp, hs2, hs5, SCRATCH_BASE, BitVec.add_zero, hA0, hA8,
            if_neg hne_c8_5, ite_true]
          exact hch.2
      have hb1_aux_j : b1.getMem (BitVec.ofNat 64 (0x2520 + 8 * j)) = BitVec.ofNat 64 (f / CP_C) := by
        simp only [b1, blk_C1.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          hgp, hs3, hs5, SCRATCH_BASE, BitVec.add_zero, hslot, ite_true]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : f < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
          Nat.shiftRight_eq_div_pow, show 2 ^ (1 % 64) = 2 by decide, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold CP_C; omega : f / CP_C < 2 ^ 64)]
        unfold CP_C; rfl
      have hb1_fr : ∀ wa : Word, wa ≠ BitVec.ofNat 64 ADDR_CUR_NODE →
          wa ≠ BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 →
          wa ≠ BitVec.ofNat 64 (0x2520 + 8 * j) → b1.getMem wa = s.getMem wa := by
        intro wa h0 h8 h5
        exact Result.toState_getMem_frame blk_C1.res s wa (by
          simp only [blk_C1.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro q (rfl | rfl | rfl) <;>
            simp only [Addr.eval, E.eval, hgp, hs5, SCRATCH_BASE, BitVec.add_zero, hA0, hA8]
          · exact h5
          · exact h8
          · exact h0)
      -- 2. Call exec_procChain_cp (`18 + 142 * steps` cycles, `18 + 13 * steps` fuel)
      rw [hdrop]
      have hspec_c :
          (cpLeavesV pos p.cp.chain (f :: (cpSorted d).drop (j + 1)) j >>= fun leaves =>
            (fun r => (r.1, cpRemSteps (f :: (cpSorted d).drop (j + 1)) + r.2)) <$> cont (acc ++ leaves)) =
          (cpChain pos (f / CP_C) (f % CP_C) (CP_C - f % CP_C) (p.cp.chain ⟨j, hj9⟩) >>= fun leaf =>
            (fun r => (r.1, (CP_C - f % CP_C) + r.2)) <$>
              (cpLeavesV pos p.cp.chain ((cpSorted d).drop (j + 1)) (j + 1) >>= fun tl =>
                (fun r => (r.1, cpRemSteps ((cpSorted d).drop (j + 1)) + r.2)) <$>
                  cont ((acc ++ [(f / CP_C, leaf)]) ++ tl))) := by
        conv_lhs => rw [cpLeavesV, cpRemSteps]
        have hmod9 : (⟨j % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = ⟨j, hj9⟩ := by
          ext; exact Nat.mod_eq_of_lt hj9
        rw [hmod9]
        simp only [bind_assoc, pure_bind, map_bind, Functor.map_map, List.append_assoc, List.singleton_append]
        refine bind_congr fun leaf => bind_congr fun tl => ?_
        exact congrArg (· <$> cont _) (funext fun r => Prod.ext rfl (by omega))
      rw [hdrop] at hfuel
      simp only [cpRemSteps] at hfuel ⊢
      refine ((ExecMatches.of_steps (by omega : 19 ≤ fuel) hC1
        (maxCyc := 18 + 142 * (CP_C - f % CP_C) + (8 + (45 * rem + 142 * cpRemSteps ((cpSorted d).drop (j + 1)) + maxRestCyc)))
        ?_).of_spec_eq hspec_c.symm).mono_cycles (by omega)
      refine exec_procChain_cp codeAt_verify_chain pos (f / CP_C) (f % CP_C) (CP_C - f % CP_C)
        (p.cp.chain ⟨j, hj9⟩) (by unfold CP_C; omega) (fuel - 19)
        (8 + (45 * rem + 142 * cpRemSteps ((cpSorted d).drop (j + 1)) + maxRestCyc)) b1
        (by omega) hb1_pc hb1_gp hb1_a0 hb1_a1 hb1_a2 hb1_a3 hb1_cur (by rw [hb1_ra]; decide) _ ?_
      intro sC leaf fuelC hfuelC ⟨hsC_pc, hsC_reg, hsC_cur, hsC_mem⟩
      rw [hb1_ra] at hsC_pc
      -- 3. blk_C2 (386..392, 7 steps): store CUR_NODE -> OCT_NODES[j] (s4), s4 += 16, s1 += 1, t0 := 9
      have hsC_gp : sC.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        rw [hsC_reg gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb1_gp]
      have hsC_s0 : sC.getReg s0 = pos.zeroExtend 64 := by
        rw [hsC_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb1_s0]
      have hsC_s1 : sC.getReg s1 = BitVec.ofNat 64 j := by
        rw [hsC_reg s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb1_s1]
      have hsC_s2 : sC.getReg s2 = BitVec.ofNat 64 (0x90 + 16 * (j + 1)) := by
        rw [hsC_reg s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb1_s2]
      have hsC_s3 : sC.getReg s3 = BitVec.ofNat 64 (0x2200 + 8 * (j + 1)) := by
        rw [hsC_reg s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb1_s3]
      have hsC_s4 : sC.getReg s4 = BitVec.ofNat 64 (0x2420 + 16 * j) := by
        rw [hsC_reg s4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb1_s4]
      have hsC_s5 : sC.getReg s5 = BitVec.ofNat 64 (0x2520 + 8 * (j + 1)) := by
        rw [hsC_reg s5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb1_s5]
      have hsC_s6 : sC.getReg s6 = ((1#64 : Word) <<< 32) := by
        rw [hsC_reg s6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb1_s6]
      have ht4_0 : (BitVec.ofNat 64 (0x2420 + 16 * j)).toNat = 0x2420 + 16 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have ht4_8 : (BitVec.ofNat 64 (0x2420 + 16 * j) + 8#64).toNat = 0x2420 + 16 * j + 8 := by
        rw [BitVec.toNat_add, ht4_0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
      have hC2 : Steps verifyImage sC 7 7 (blk_C2.res.toState sC) := by
        refine symRun_sound blk_C2 (codeAt_of_stage hst (off := 26) (len := 7) (by decide)) sC hsC_pc ?_
        simp only [blk_C2.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hsC_gp, hsC_s4, SCRATCH_BASE, BitVec.add_zero, hA0, hA8, accessValid, rangeValid]
        repeat' (apply And.intro)
        all_goals first
          | exact True.intro
          | (rw [ht4_0]; simp; omega)
          | (rw [ht4_8]; simp; omega)
          | (rw [hC0_to]; simp; omega)
          | (rw [hC8_to]; simp; omega)
          | (intro h; have := congrArg BitVec.toNat h
             simp only [ht4_0, hC8_to] at this; omega)
      set b2 := blk_C2.res.toState sC
      have hb2_pc : b2.pc = pcOf 393 := by simp [b2, blk_C2.res, E.eval, pcOf]
      have hb2_gp : b2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b2, blk_C2.res, RegFile.get, E.eval, hsC_gp]
      have hb2_s0 : b2.getReg s0 = pos.zeroExtend 64 := by simp [b2, blk_C2.res, RegFile.get, E.eval, hsC_s0]
      have hb2_s1 : b2.getReg s1 = BitVec.ofNat 64 (j + 1) := by
        simp only [b2, blk_C2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hsC_s1]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, ← BitVec.ofNat_add]
      have hb2_s2 : b2.getReg s2 = BitVec.ofNat 64 (0x90 + 16 * (j + 1)) := by simp [b2, blk_C2.res, RegFile.get, E.eval, hsC_s2]
      have hb2_s3 : b2.getReg s3 = BitVec.ofNat 64 (0x2200 + 8 * (j + 1)) := by simp [b2, blk_C2.res, RegFile.get, E.eval, hsC_s3]
      have hb2_s4 : b2.getReg s4 = BitVec.ofNat 64 (0x2420 + 16 * (j + 1)) := by
        simp only [b2, blk_C2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hsC_s4]
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hb2_s5 : b2.getReg s5 = BitVec.ofNat 64 (0x2520 + 8 * (j + 1)) := by simp [b2, blk_C2.res, RegFile.get, E.eval, hsC_s5]
      have hb2_s6 : b2.getReg s6 = ((1#64 : Word) <<< 32) := by simp [b2, blk_C2.res, RegFile.get, E.eval, hsC_s6]
      have hb2_t0 : b2.getReg t0 = 9#64 := by simp [b2, blk_C2.res, RegFile.get, E.eval]
      have hb2_fr : ∀ wa : Word, wa ≠ BitVec.ofNat 64 (0x2420 + 16 * j) →
          wa ≠ BitVec.ofNat 64 (0x2420 + 16 * j) + 8#64 → b2.getMem wa = sC.getMem wa := by
        intro wa h0 h8
        exact Result.toState_getMem_frame blk_C2.res sC wa (by
          simp only [blk_C2.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro q (rfl | rfl) <;> simp only [Addr.eval, E.eval, hsC_s4, BitVec.add_zero]
          · exact h8
          · exact h0)
      have hb2_node_j : Words16At b2 (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * j)) leaf := by
        have hON : ADDR_OCT_NODES = 0x2420 := rfl
        have hne8 : BitVec.ofNat 64 (0x2420 + 16 * j) ≠ BitVec.ofNat 64 (0x2420 + 16 * j) + 8#64 := by
          intro h; have := congrArg BitVec.toNat h; rw [ht4_0, ht4_8] at this; omega
        rw [hON]; constructor
        · simp only [b2, blk_C2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hsC_gp, hsC_s4, SCRATCH_BASE, BitVec.add_zero, hA0, if_neg hne8, ite_true]
          exact hsC_cur.1
        · simp only [b2, blk_C2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hsC_gp, hsC_s4, SCRATCH_BASE, BitVec.add_zero, hA8, ite_true]
          exact hsC_cur.2
      have hb2_mem_pres : ∀ wa : Word, (wa.toNat < 0x2000 ∨ (0x21B0 ≤ wa.toNat ∧
          wa ≠ BitVec.ofNat 64 (0x2420 + 16 * j) ∧ wa ≠ BitVec.ofNat 64 (0x2420 + 16 * j) + 8#64 ∧
          wa ≠ BitVec.ofNat 64 (0x2520 + 8 * j))) → b2.getMem wa = s.getMem wa := by
        intro wa h
        have hHI : ADDR_HASH_IN = 0x2000 := rfl
        have hCN : ADDR_CUR_NODE = 0x21A0 := rfl
        have hneC0 : wa ≠ BitVec.ofNat 64 ADDR_CUR_NODE := by
          intro heq; subst heq; rw [hC0_to] at h; omega
        have hneC8 : wa ≠ BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 := by
          intro heq; subst heq; rw [hC8_to] at h; omega
        rcases h with hlt | ⟨hge, h1, h2, h3⟩
        · have hne1 : wa ≠ BitVec.ofNat 64 (0x2420 + 16 * j) := by
            intro heq; subst heq; rw [ht4_0] at hlt; omega
          have hne2 : wa ≠ BitVec.ofNat 64 (0x2420 + 16 * j) + 8#64 := by
            intro heq; subst heq; rw [ht4_8] at hlt; omega
          have hne3 : wa ≠ BitVec.ofNat 64 (0x2520 + 8 * j) := by
            intro heq; subst heq; rw [ht5_0] at hlt; omega
          rw [hb2_fr wa hne1 hne2, hsC_mem wa (Or.inl (by omega)), hb1_fr wa hneC0 hneC8 hne3]
        · rw [hb2_fr wa h1 h2, hsC_mem wa (Or.inr (by omega)), hb1_fr wa hneC0 hneC8 h3]
      have hb2_in : InputMem b2 msg pk (encodeSig p) :=
        inputMem_of_mem_lt hin (fun wa _ hlt => hb2_mem_pres wa (Or.inl hlt))
      have hb2_arr : readArr b2 0x2200#64 9 = (cpSorted d).map (BitVec.ofNat 64) := by
        rw [← harr]; unfold readArr; apply List.map_congr_left; intro u hu
        have hu9 : u < 9 := List.mem_range.mp hu
        have hto : (0x2200#64 + BitVec.ofNat 64 (8 * u)).toNat = 0x2200 + 8 * u := by
          rw [BitVec.toNat_add, show (0x2200#64 : Word).toNat = 0x2200 by decide,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        refine hb2_mem_pres _ (Or.inr ⟨by rw [hto]; omega, ?_, ?_, ?_⟩)
        · intro heq; have := congrArg BitVec.toNat heq; rw [hto, ht4_0] at this; omega
        · intro heq; have := congrArg BitVec.toNat heq; rw [hto, ht4_8] at this; omega
        · intro heq; have := congrArg BitVec.toNat heq; rw [hto, ht5_0] at this; omega
      have hb2_buf : OctBufAt b2 0 (acc ++ [(f / CP_C, leaf)]) := by
        intro u hu
        simp only [Nat.zero_add] at hu ⊢
        have hOA : ADDR_OCT_AUX = 0x2520 := rfl
        have hON : ADDR_OCT_NODES = 0x2420 := rfl
        have hCN : ADDR_CUR_NODE = 0x21A0 := rfl
        by_cases hlt : u < j
        · have hb := hbuf u (by omega); simp only [Nat.zero_add] at hb
          rw [List.getElem_append_left (by omega)]
          have htA : (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * u)).toNat = 0x2520 + 8 * u := by
            rw [hOA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have htN0 : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * u)).toNat = 0x2420 + 16 * u := by
            rw [hON, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have htN1 : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * u) + 8#64).toNat = 0x2420 + 16 * u + 8 := by
            rw [BitVec.toNat_add, htN0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
          refine ⟨?_, ?_, ?_⟩
          · rw [hb2_mem_pres _ (Or.inr ⟨by rw [htA]; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [htA, ht4_0] at this; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [htA, ht4_8] at this; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [htA, ht5_0] at this; omega⟩), hb.1]
          · rw [hb2_mem_pres _ (Or.inr ⟨by rw [htN0]; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [htN0, ht4_0] at this; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [htN0, ht4_8] at this; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [htN0, ht5_0] at this; omega⟩), hb.2.1]
          · rw [hb2_mem_pres _ (Or.inr ⟨by rw [htN1]; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [htN1, ht4_0] at this; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [htN1, ht4_8] at this; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [htN1, ht5_0] at this; omega⟩), hb.2.2]
        · have huj : u = j := by simp only [List.length_append, List.length_singleton] at hu; omega
          subst huj
          have hget : (acc ++ [(f / CP_C, leaf)])[u]'hu = (f / CP_C, leaf) := by
            rw [List.getElem_append_right (by omega)]; simp [haccL]
          rw [hget]
          refine ⟨?_, hb2_node_j⟩
          rw [hOA, hb2_fr _
            (by intro h; have := congrArg BitVec.toNat h; rw [ht5_0, ht4_0] at this; omega)
            (by intro h; have := congrArg BitVec.toNat h; rw [ht5_0, ht4_8] at this; omega),
            hsC_mem _ (Or.inr (by rw [ht5_0]; omega)), hb1_aux_j]
      -- 4. insn 393: bltu s1 t0 (back13 393 367)
      have hf_bltu : fetch verifyImage b2 = some (.base (.BLTU s1 t0 (back13 393 367))) :=
        fetch_stage_at hst (off := 33) (by rfl) (decode_bltu s1 t0 (back13 393 367) (by decide)) hb2_pc
      cases rem with
      | zero =>
          have hj8 : j = 8 := by omega
          have hge : BitVec.ult (b2.getReg s1) (b2.getReg t0) = false := by
            rw [hb2_s1, hb2_t0, hj8]; decide
          have st393 : Steps verifyImage b2 1 1 (b2.setPC (pcOf 394)) :=
            (step_bltu_not_taken hf_bltu hge).of_state_eq (by rw [hb2_pc, show pcOf 393 + 4#64 = pcOf 394 by decide])
          have h8 : Steps verifyImage sC 8 8 (b2.setPC (pcOf 394)) :=
            Steps.of_eq (Steps.trans hC2 st393) (by omega) (by omega)
          have hdrop9 : (cpSorted d).drop (j + 1) = [] := by
            apply List.drop_eq_nil_of_le; rw [hlenS]; omega
          have hsp : (cpLeavesV pos p.cp.chain ((cpSorted d).drop (j + 1)) (j + 1) >>= fun tl =>
              (fun r => (r.1, cpRemSteps ((cpSorted d).drop (j + 1)) + r.2)) <$>
                cont ((acc ++ [(f / CP_C, leaf)]) ++ tl)) =
              cont (acc ++ [(f / CP_C, leaf)]) := by
            rw [hdrop9]; simp [cpLeavesV, cpRemSteps]
          refine ((ExecMatches.of_steps (maxCyc := maxRestCyc) (by omega : 8 ≤ fuelC) h8 ?_).of_spec_eq hsp.symm).mono_cycles (by rw [hdrop9]; simp [cpRemSteps])
          exact hcont [(f / CP_C, leaf)] (b2.setPC (pcOf 394)) (fuelC - 8)
            (by rw [hdrop, hdrop9]; simp only [cpRemSteps] at hfuelC ⊢; omega)
            rfl (by rw [hdrop, hdrop9]; simp) rfl
            (by rw [getReg_setPC, hb2_gp])
            (by rw [getReg_setPC, hb2_s0])
            (by rw [getReg_setPC, hb2_s2, hj8])
            (fun u hu => by simpa [Words16At] using hb2_buf u hu)
            (inputMem_of_mem_lt hb2_in (fun _ _ _ => rfl))
      | succ rem' =>
          have hlt9 : BitVec.ult (b2.getReg s1) (b2.getReg t0) = true := by
            rw [hb2_s1, hb2_t0, BitVec.ult, BitVec.toNat_ofNat, show (9#64 : Word).toNat = 9 by decide,
              Nat.mod_eq_of_lt (by omega)]; simp; omega
          have hpc_back : pcOf 393 + signExtend13 (back13 393 367) = pcOf 367 := by decide
          have st393 : Steps verifyImage b2 1 1 (b2.setPC (pcOf 367)) :=
            (step_bltu_taken hf_bltu hlt9).of_state_eq (by rw [hb2_pc, hpc_back])
          have h8 : Steps verifyImage sC 8 8 (b2.setPC (pcOf 367)) :=
            Steps.of_eq (Steps.trans hC2 st393) (by omega) (by omega)
          refine ExecMatches.of_steps (by omega : 8 ≤ fuelC) h8 ?_
          refine ih (j + 1) (acc ++ [(f / CP_C, leaf)]) (fuelC - 8) (b2.setPC (pcOf 367))
            (by omega) (by omega) (by simp [haccL]) (by omega) rfl
            (by rw [getReg_setPC, hb2_gp]) (by rw [getReg_setPC, hb2_s0])
            (by rw [getReg_setPC, hb2_s1]) (by rw [getReg_setPC, hb2_s2])
            (by rw [getReg_setPC, hb2_s3]) (by rw [getReg_setPC, hb2_s4])
            (by rw [getReg_setPC, hb2_s5]) (by rw [getReg_setPC, hb2_s6])
            (by simpa [readArr] using hb2_arr) (fun u hu => by simpa [Words16At] using hb2_buf u hu)
            (inputMem_of_mem_lt hb2_in (fun _ _ _ => rfl)) ?_
          intro tl sFin fuelFin hfFin htlL htlF hpcF hgpF hs0F hs2F hbufF hinF
          rw [List.append_assoc, List.singleton_append] at hbufF ⊢
          exact hcont ((f / CP_C, leaf) :: tl) sFin fuelFin
            (by rw [hdrop]; simp only [cpRemSteps]; omega) (by simp [htlL]) (by rw [hdrop]; simp [htlF])
            hpcF hgpF hs0F hs2F hbufF hinF

/-- Stage 2 (`stageCpors`, `idx 360..403`, `≤ 29,600` cycles): refines `cpVerify` with exact
compression count `cpVerifyCompressions (cpSorted d)`, leaving `cpRoot` in `CUR_NODE`. -/
theorem exec_stageCpors {fuel maxRestCyc : Nat} {s : MachineState}
    {msg : Message} {pk : PublicKey} {p : ParsedSig} {d : BitVec 256}
    (hcan : cpCanonical d p.cp = true)
    (hfuel : 29600 ≤ fuel)
    (hpc : s.pc = pcOf IDX_CPORS)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs0 : s.getReg s0 = (hmsgPos d).zeroExtend 64)
    (harr : readArr s 0x2200#64 9 = (cpSorted d).map (BitVec.ofNat 64))
    (hin : InputMem s msg pk (encodeSig p))
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (cpRoot : Bytes 16) (s' : MachineState) (fuel' : Nat),
      fuel - 10000 ≤ fuel' →
      s'.pc = pcOf IDX_HT →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s0 = (hmsgPos d).zeroExtend 64 →
      Words16At s' (BitVec.ofNat 64 ADDR_CUR_NODE) cpRoot →
      InputMem s' msg pk (encodeSig p) →
      ExecMatches verifyImage fuel' s' (cont cpRoot) maxRestCyc) :
    ExecMatches verifyImage fuel s
      (cpVerify (hmsgPos d) (cpSorted d) p.cp >>= fun cpRoot =>
        (fun r => (r.1, cpVerifyCompressions (cpSorted d) + r.2)) <$> cont cpRoot)
      (29600 + maxRestCyc) := by
  have hst := codeAt_verify_stageCpors
  have hasc : ascStrict (cpIdxs d) = true := by
    simp only [cpCanonical, cpAccept, Bool.and_eq_true] at hcan; exact hcan.1.1.2
  have hsz92 : octSize (cpIdxs d) ≤ CP_MMAX := by
    simp only [cpCanonical, cpAccept, Bool.and_eq_true, decide_eq_true_eq] at hcan; exact hcan.1.2
  have hpw : (cpIdxs d).Pairwise (· < ·) := (ascStrict_iff_pairwise _).mp hasc
  have hoctN_le : octNodes (cpIdxs d) ≤ 153 := by
    have h := octNodesAux_le CP_A (cpIdxs d)
    have hlen : (cpIdxs d).length = 9 := by simp [cpIdxs, cpSorted_length, CP_K]
    rw [hlen] at h; exact h
  have hcpS_le : cpRemSteps (cpSorted d) ≤ 18 := by
    have h := cpRemSteps_le (cpSorted d); rw [cpSorted_length] at h; exact h
  have hcpS_eq : cpChainSteps (cpSorted d) = cpRemSteps (cpSorted d) := by
    unfold cpChainSteps; simpa using cpRemSteps_eq_foldl (cpSorted d) 0
  -- 1. blk_C0 (360..366, 7 steps)
  have hC0 : Steps verifyImage s 7 7 (blk_C0.res.toState s) :=
    symRun_sound blk_C0 (codeAt_of_stage hst (off := 0) (len := 7) (by decide)) s hpc
      (by simp [blk_C0.res, Result.obligs, Oblig.all])
  set b0 := blk_C0.res.toState s
  have hb0_pc : b0.pc = pcOf 367 := by simp [b0, blk_C0.res, E.eval, pcOf]
  have hb0_gp : b0.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b0, blk_C0.res, RegFile.get, E.eval, hgp]
  have hb0_s0 : b0.getReg s0 = (hmsgPos d).zeroExtend 64 := by simp [b0, blk_C0.res, RegFile.get, E.eval, hs0]
  have hb0_s1 : b0.getReg s1 = BitVec.ofNat 64 0 := by simp [b0, blk_C0.res, RegFile.get, E.eval]
  have hb0_s2 : b0.getReg s2 = BitVec.ofNat 64 (0x90 + 16 * 0) := by simp [b0, blk_C0.res, RegFile.get, E.eval]
  have hb0_s3 : b0.getReg s3 = BitVec.ofNat 64 (0x2200 + 8 * 0) := by
    simp [b0, blk_C0.res, RegFile.get, E.eval, BinOp.eval, hgp, SCRATCH_BASE]
  have hb0_s4 : b0.getReg s4 = BitVec.ofNat 64 (0x2420 + 16 * 0) := by
    simp [b0, blk_C0.res, RegFile.get, E.eval, BinOp.eval, hgp, SCRATCH_BASE]
  have hb0_s5 : b0.getReg s5 = BitVec.ofNat 64 (0x2520 + 8 * 0) := by
    simp [b0, blk_C0.res, RegFile.get, E.eval, BinOp.eval, hgp, SCRATCH_BASE]
  have hb0_s6 : b0.getReg s6 = ((1#64 : Word) <<< 32) := by
    simp [b0, blk_C0.res, RegFile.get, E.eval]
  have hb0_mem : ∀ wa, b0.getMem wa = s.getMem wa := fun _ => rfl
  -- Match spec composition: cpVerify = cpLeavesV >>= octClimb >>= headD.2
  have hspec_cp :
      (cpVerify (hmsgPos d) (cpSorted d) p.cp >>= fun cpRoot =>
        (fun r => (r.1, cpVerifyCompressions (cpSorted d) + r.2)) <$> cont cpRoot) =
      (cpLeavesV (hmsgPos d) p.cp.chain ((cpSorted d).drop 0) 0 >>= fun leaves =>
        (fun r => (r.1, cpRemSteps ((cpSorted d).drop 0) + r.2)) <$>
          (octClimb (hmsgPos d) CP_A 0 ([] ++ leaves) (List.ofFn p.cp.oct) >>= fun res =>
            (fun r => (r.1, octNodesAux CP_A (cpIdxs d) + r.2)) <$> cont (res.1.headD (0, 0#128)).2)) := by
    unfold cpVerify cpVerifyCompressions octNodes cpIdxs
    rw [hcpS_eq]
    simp only [List.drop_zero, List.nil_append, bind_assoc, pure_bind, map_bind, Functor.map_map]
    refine bind_congr fun leaves => bind_congr fun res => ?_
    exact congrArg (· <$> cont _) (funext fun r => Prod.ext rfl (by omega))
  refine ((ExecMatches.of_steps (by omega : 7 ≤ fuel) hC0
    (maxCyc := 45 * 9 + 142 * cpRemSteps ((cpSorted d).drop 0) + (6 + (8 + 8 * 17 + 173 * octNodes (cpIdxs d) + (4 + maxRestCyc))))
    ?_).of_spec_eq hspec_cp.symm).mono_cycles (by simp only [List.drop_zero]; omega)
  -- 2. Run 9-iter CPORS chain loop
  refine exec_cpLeaves_loop (hmsgPos d) d
    (6 + (8 + 8 * 17 + 173 * octNodes (cpIdxs d) + (4 + maxRestCyc)))
    (fun leaves => octClimb (hmsgPos d) CP_A 0 leaves (List.ofFn p.cp.oct) >>= fun res =>
      (fun r => (r.1, octNodesAux CP_A (cpIdxs d) + r.2)) <$> cont (res.1.headD (0, 0#128)).2)
    9 0 [] (fuel - 7) b0 (by omega) (by omega) rfl (by simp only [List.drop_zero]; omega)
    hb0_pc hb0_gp hb0_s0 hb0_s1 hb0_s2 hb0_s3 hb0_s4 hb0_s5 hb0_s6
    (by rw [← harr]; unfold readArr; simp only [hb0_mem])
    (fun _ hj => by simp at hj)
    (inputMem_of_mem_lt hin (fun _ _ _ => rfl)) ?_
  intro leaves sL fuelL hfuelL hL_len hL_fst hsL_pc hsL_gp hsL_s0 hsL_s2 hsL_buf hsL_in
  simp only [List.drop_zero, List.nil_append] at hfuelL hL_fst hsL_buf ⊢
  -- 3. blk_C3 (394..399, 6 steps) -> call procOctMerge
  have hC3 : Steps verifyImage sL 6 6 (blk_C3.res.toState sL) :=
    symRun_sound blk_C3 (codeAt_of_stage hst (off := 34) (len := 6) (by decide)) sL hsL_pc
      (by simp [blk_C3.res, Result.obligs, Oblig.all])
  set b3 := blk_C3.res.toState sL
  have hb3_pc : b3.pc = pcOf OFF_OCT_MERGE := by simp [b3, blk_C3.res, E.eval, pcOf, OFF_OCT_MERGE]
  have hb3_gp : b3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b3, blk_C3.res, RegFile.get, E.eval, hsL_gp]
  have hb3_s0 : b3.getReg s0 = (hmsgPos d).zeroExtend 64 := by simp [b3, blk_C3.res, RegFile.get, E.eval, hsL_s0]
  have hb3_a0 : b3.getReg a0 = BitVec.ofNat 64 leaves.length := by
    rw [hL_len]; simp [b3, blk_C3.res, RegFile.get, E.eval]
  have hb3_a1 : b3.getReg a1 = BitVec.ofNat 64 17 := by simp [b3, blk_C3.res, RegFile.get, E.eval]
  have hb3_a2 : b3.getReg a2 = addrHdrW0 TAG_CP_NODE 0#8 (pos48 (hmsgPos d)) := by
    simp only [b3, blk_C3.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hsL_s0]
    simpa [TAG_CP_NODE, BitVec.toNat_ofNat] using addrHdrW0_cp_eq TAG_CP_NODE (hmsgPos d)
  have hb3_a3 : b3.getReg a3 = 0x120#64 := by simp [b3, blk_C3.res, RegFile.get, E.eval, hsL_s2]
  have hb3_ra : b3.getReg ra = pcOf 400 := by simp [b3, blk_C3.res, RegFile.get, E.eval, pcOf]
  have hb3_mem : ∀ wa, b3.getMem wa = sL.getMem wa := fun _ => rfl
  have hL_fst' : leaves.map Prod.fst = cpIdxs d := hL_fst
  have hL_lt : ∀ q ∈ leaves, q.1 < 2 ^ 17 := by
    intro q hq
    have hmem : q.1 ∈ cpIdxs d := by rw [← hL_fst']; exact List.mem_map_of_mem hq
    rcases List.mem_map.mp hmem with ⟨f, hf, hfq⟩
    have := cpSorted_mem_lt d f hf; unfold CP_C at hfq; omega
  have hL_sz : octSizeAux 17 (leaves.map Prod.fst) ≤ (List.ofFn p.cp.oct).length := by
    rw [hL_fst', List.length_ofFn]; exact hsz92
  have hL_nodes_eq : octNodesAux 17 (leaves.map Prod.fst) = octNodes (cpIdxs d) := by
    rw [hL_fst']; rfl
  refine ExecMatches.of_steps (by omega : 6 ≤ fuelL) hC3 ?_
  have hcall := exec_procOctMerge codeAt_verify_octMerge (hmsgPos d) 17 leaves 0x120#64 (List.ofFn p.cp.oct)
    (by omega) (by omega) (by rw [hL_fst']; exact hpw) hL_lt hL_sz (by decide)
    (by rw [List.length_ofFn]; decide) (fuelL - 6) (4 + maxRestCyc) b3
    (by rw [hL_nodes_eq]; omega) hb3_pc hb3_gp hb3_a0 hb3_a1 hb3_a2 hb3_a3 (by rw [hb3_ra]; decide)
    (fun j hj => by have h := hsL_buf j hj; exact ⟨by rw [hb3_mem]; exact h.1, by rw [hb3_mem]; exact h.2.1, by rw [hb3_mem]; exact h.2.2⟩)
    (fun j hj => by have h := authListAt_sig_cpOct hsL_in.2.2 j hj; exact ⟨by rw [hb3_mem]; exact h.1, by rw [hb3_mem]; exact h.2⟩)
    (fun res => cont (res.1.headD (0, 0#128)).2) ?_
  · rw [hL_fst'] at hcall; exact hcall
  · intro top auth' sM fuelM hfuelM htop_ne ⟨hsM_pc, hsM_reg, hsM_buf, hsM_mem⟩
    rw [hb3_ra] at hsM_pc
    have htop_pos : 0 < top.length := htop_ne (by omega)
    have htop_hd : Words16At sM (BitVec.ofNat 64 ADDR_OCT_NODES) (top.headD (0, 0#128)).2 := by
      cases top with
      | nil => simp at htop_pos
      | cons hd tl =>
          have h0 := hsM_buf 0 (by simp)
          simp only [Nat.mul_zero, Nat.add_zero] at h0
          exact h0.2
    have hsM_gp : sM.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
      rw [hsM_reg gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb3_gp]
    have hsM_s0 : sM.getReg s0 = (hmsgPos d).zeroExtend 64 := by
      rw [hsM_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb3_s0]
    have hsM_in : InputMem sM msg pk (encodeSig p) :=
      inputMem_of_mem_lt hsL_in (fun wa _ hlt => by rw [hsM_mem wa (Or.inl hlt), hb3_mem])
    -- 4. blk_C4 (400..403, 4 steps): copy OCT_NODES[0] -> CUR_NODE
    have hC4 : Steps verifyImage sM 4 4 (blk_C4.res.toState sM) := by
      refine symRun_sound blk_C4 (codeAt_of_stage hst (off := 40) (len := 4) (by decide)) sM hsM_pc ?_
      simp only [blk_C4.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsM_gp, SCRATCH_BASE]
      repeat' (apply And.intro)
      all_goals first | exact True.intro | decide
    set b4 := blk_C4.res.toState sM
    have hb4_pc : b4.pc = pcOf IDX_HT := by simp [b4, blk_C4.res, E.eval, pcOf, IDX_HT]
    have hb4_gp : b4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b4, blk_C4.res, RegFile.get, E.eval, hsM_gp]
    have hb4_s0 : b4.getReg s0 = (hmsgPos d).zeroExtend 64 := by simp [b4, blk_C4.res, RegFile.get, E.eval, hsM_s0]
    have hb4_cur : Words16At b4 (BitVec.ofNat 64 ADDR_CUR_NODE) (top.headD (0, 0#128)).2 := by
      have hN0 : (0x2000#64 : Word) + 0x420#64 = BitVec.ofNat 64 ADDR_OCT_NODES := by decide
      have hN8 : (0x2000#64 : Word) + 0x428#64 = BitVec.ofNat 64 ADDR_OCT_NODES + 8#64 := by decide
      have hC0 : (0x2000#64 : Word) + 0x1A0#64 = BitVec.ofNat 64 ADDR_CUR_NODE := by decide
      have hC8 : (0x2000#64 : Word) + 0x1A8#64 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 := by decide
      constructor
      · simp only [b4, blk_C4.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          hsM_gp, SCRATCH_BASE, hN0, hC0, hC8,
          if_neg (by decide : BitVec.ofNat 64 ADDR_CUR_NODE ≠ BitVec.ofNat 64 ADDR_CUR_NODE + 8#64), ite_true]
        exact htop_hd.1
      · simp only [b4, blk_C4.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          hsM_gp, SCRATCH_BASE, hN8, hC8, ite_true]
        exact htop_hd.2
    have hb4_in : InputMem b4 msg pk (encodeSig p) :=
      inputMem_of_mem_lt hsM_in (fun wa _ hlt =>
        Result.toState_getMem_frame blk_C4.res sM wa (by
          simp only [blk_C4.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro q (rfl | rfl) <;> simp only [Addr.eval, E.eval, hsM_gp, SCRATCH_BASE] <;>
            (intro heq; subst heq; revert hlt; decide)))
    refine ExecMatches.of_steps (by rw [hL_nodes_eq] at hfuelM; omega : 4 ≤ fuelM) hC4 ?_
    exact hcont (top.headD (0, 0#128)).2 b4 (fuelM - 4) (by rw [hL_nodes_eq] at hfuelM; omega)
      hb4_pc hb4_gp hb4_s0 hb4_cur hb4_in

end ShrincsGolfCandidate.W3.Ref
