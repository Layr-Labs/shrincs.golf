import ShrincsGolfCandidate.W3.Asm.Macro

/-!
# Wave 3 Verified Position-Independent Leaf Memory Procedures

Provides four compact, position-independent RV64IM leaf procedures shared across
Verify, Keygen, and Sign:
- `procMemcpyBytes` (8 insns / 32 B): arbitrary unaligned byte copy (`7 * len + 2` cycles).
  Clobbers `{a0, a1, a2, t0}`.
- `procZeroWords` (6 insns / 24 B): aligned 64-bit word zeroing (`5 * n + 2` cycles).
  Clobbers `{a0, a1}`.
- `procMemcpyWords` (8 insns / 32 B): aligned 64-bit word copy (`7 * n + 2` cycles).
  Clobbers `{a0, a1, a2, t0}`.
- `procMemeqWords` (12 insns / 48 B): aligned 64-bit word equality (`≤ 8 * n + 3` cycles).
  Clobbers `{a0, a1, a2, t0, t1}`.
-/

namespace ShrincsGolfCandidate.W3.Asm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv MachineState

def procMemcpyBytes : List (BitVec 32) :=
  [ beq  a2 zero 28#13,
    lbu  t0 a1 0#12,
    sb   a0 t0 0#12,
    addi a0 a0 1#12,
    addi a1 a1 1#12,
    addi a2 a2 0xFFF#12,
    j    0x1FFFE8#21,
    ret ]

def procZeroWords : List (BitVec 32) :=
  [ beq  a1 zero 20#13,
    sd   a0 zero 0#12,
    addi a0 a0 8#12,
    addi a1 a1 0xFFF#12,
    j    0x1FFFF0#21,
    ret ]

def procMemcpyWords : List (BitVec 32) :=
  [ beq  a2 zero 28#13,
    ld   t0 a1 0#12,
    sd   a0 t0 0#12,
    addi a0 a0 8#12,
    addi a1 a1 8#12,
    addi a2 a2 0xFFF#12,
    j    0x1FFFE8#21,
    ret ]

def procMemeqWords : List (BitVec 32) :=
  [ beq  a2 zero 32#13,
    ld   t0 a0 0#12,
    ld   t1 a1 0#12,
    bne  t0 t1 28#13,
    addi a0 a0 8#12,
    addi a1 a1 8#12,
    addi a2 a2 0xFFF#12,
    j    0x1FFFE4#21,
    addi a0 zero 1#12,
    ret,
    addi a0 zero 0#12,
    ret ]

theorem procMemcpyBytes_spec {image : Image} {base : Word}
    (hcode : CodeAt image base procMemcpyBytes)
    (len : Nat) (s : MachineState)
    (hpc : s.pc = base)
    (hlen : s.getReg a2 = BitVec.ofNat 64 len)
    (hdst : (s.getReg a0).toNat + len ≤ MEMORY_BYTES)
    (hsrc : (s.getReg a1).toNat + len ≤ MEMORY_BYTES)
    (hdisj : (s.getReg a0).toNat + len ≤ (s.getReg a1).toNat ∨
             (s.getReg a1).toNat + len ≤ (s.getReg a0).toNat)
    (hra : (s.getReg ra).toNat % 2 = 0) :
    ∃ s', Steps image s (7 * len + 2) (7 * len + 2) s' ∧
      s'.pc = s.getReg ra ∧
      (∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → s'.getReg r = s.getReg r) ∧
      (∀ i < len, s'.getByte (s.getReg a0 + BitVec.ofNat 64 i) =
                  s.getByte (s.getReg a1 + BitVec.ofNat 64 i)) ∧
      (∀ addr : Word,
        (addr.toNat < (s.getReg a0).toNat ∨ (s.getReg a0).toNat + len ≤ addr.toNat) →
        s'.getByte addr = s.getByte addr) := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction len generalizing s with
  | zero =>
    have hf0 : fetch image s = some (.base (.BEQ a2 zero 28#13)) :=
      codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc)
    have h0 : Steps image s 1 1 (s.setPC (base + 28#64)) :=
      (step_beq_taken hf0 (by rw [hlen, getReg_zero])).of_state_eq (by rw [hpc, signExtend13_28])
    have hf7 : fetch image (s.setPC (base + 28#64)) = some (.base (.JALR zero ra 0#12)) :=
      codeAt_fetch_at hcode (i := 7) (by rfl) (decode_jalr ..) rfl
    have h7 : Steps image (s.setPC (base + 28#64)) 1 1 (s.setPC (s.getReg ra)) :=
      (step_jalr hf7).of_state_eq (by
        simp only [setReg_zero, getReg_setPC, setPC_setPC, mask_even_word _ hra])
    refine ⟨s.setPC (s.getReg ra), Steps.of_eq (Steps.trans h0 h7) (by omega) (by omega),
      rfl, fun r _ _ _ _ => rfl, fun i hi => by omega, fun addr _ => rfl⟩
  | succ n ih =>
    let dst := s.getReg a0
    let src := s.getReg a1
    let byte := s.getByte src
    have hdst' : dst.toNat + (n + 1) ≤ MEMORY_BYTES := hdst
    have hsrc' : src.toNat + (n + 1) ≤ MEMORY_BYTES := hsrc
    have hdisj' : dst.toNat + (n + 1) ≤ src.toNat ∨ src.toNat + (n + 1) ≤ dst.toNat := hdisj
    have hne0 : s.getReg a2 ≠ s.getReg zero := by
      intro heq; rw [hlen, getReg_zero] at heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
    have st0 : Steps image s 1 1 (s.setPC (base + 4#64)) :=
      (step_beq_not_taken
        (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc))
        hne0).of_state_eq (by rw [hpc])
    have st1 : Steps image (s.setPC (base + 4#64)) 1 1
        ((s.setReg t0 (byte.zeroExtend 64)).setPC (base + 8#64)) :=
      (step_lbu
        (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_lbu ..) rfl)
        (by simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero]; omega)).of_state_eq (by
        simp only [getReg_setPC, getByte_setPC, signExtend12_zero, BitVec.add_zero,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd, byte, src])
    have st2 : Steps image ((s.setReg t0 (byte.zeroExtend 64)).setPC (base + 8#64)) 1 1
        (((s.setReg t0 (byte.zeroExtend 64)).setByte dst byte).setPC (base + 12#64)) :=
      (step_sb
        (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_sb ..) rfl)
        (by simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero]
            rw [getReg_setReg_ne _ _ _ _ (by decide)]; omega)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_zero, BitVec.add_zero,
          getReg_setPC, getReg_setReg_eq (by decide), trunc8_zext64,
          pc_setPC', setByte_setPC, setPC_setPC, add_word_const])
    have st3 : Steps image (((s.setReg t0 (byte.zeroExtend 64)).setByte dst byte).setPC (base + 12#64)) 1 1
        ((((s.setReg t0 (byte.zeroExtend 64)).setByte dst byte).setReg a0 (dst + 1#64)).setPC (base + 16#64)) :=
      (step_addi
        (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_setPC, getReg_setByte, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_one,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    have st4 : Steps image ((((s.setReg t0 (byte.zeroExtend 64)).setByte dst byte).setReg a0 (dst + 1#64)).setPC (base + 16#64)) 1 1
        (((((s.setReg t0 (byte.zeroExtend 64)).setByte dst byte).setReg a0 (dst + 1#64)).setReg a1 (src + 1#64)).setPC (base + 20#64)) :=
      (step_addi
        (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setByte,
          getReg_setReg_ne _ _ _ _ (by decide), signExtend12_one,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    have hpred : s.getReg a2 + (-1#64) = BitVec.ofNat 64 n := by
      rw [hlen]; exact word_pred_ofNat (by omega)
    have st5 : Steps image (((((s.setReg t0 (byte.zeroExtend 64)).setByte dst byte).setReg a0 (dst + 1#64)).setReg a1 (src + 1#64)).setPC (base + 20#64)) 1 1
        ((((((s.setReg t0 (byte.zeroExtend 64)).setByte dst byte).setReg a0 (dst + 1#64)).setReg a1 (src + 1#64)).setReg a2 (BitVec.ofNat 64 n)).setPC (base + 24#64)) :=
      (step_addi
        (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setByte, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_neg1, hpred,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    let s7 := (((((s.setReg t0 (byte.zeroExtend 64)).setByte dst byte).setReg a0 (dst + 1#64)).setReg a1 (src + 1#64)).setReg a2 (BitVec.ofNat 64 n)).setPC base
    have st6 : Steps image ((((((s.setReg t0 (byte.zeroExtend 64)).setByte dst byte).setReg a0 (dst + 1#64)).setReg a1 (src + 1#64)).setReg a2 (BitVec.ofNat 64 n)).setPC (base + 24#64)) 1 1 s7 :=
      (step_jal
        (codeAt_fetch_at hcode (i := 6) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq (by
        simp only [setReg_zero, pc_setPC', setPC_setPC, signExtend21_neg24, add_sub_self_word, s7])
    have hbody : Steps image s 7 7 s7 :=
      Steps.of_eq
        (Steps.trans st0 (Steps.trans st1 (Steps.trans st2
          (Steps.trans st3 (Steps.trans st4 (Steps.trans st5 st6))))))
        (by omega) (by omega)
    have hs7_a0 : s7.getReg a0 = dst + 1#64 := by
      simp only [s7, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_eq (by decide)]
    have hs7_a1 : s7.getReg a1 = src + 1#64 := by
      simp only [s7, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
    have hs7_a2 : s7.getReg a2 = BitVec.ofNat 64 n := by
      simp only [s7, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    have hs7_other : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → s7.getReg r = s.getReg r := by
      intro r hr0 hr1 hr2 hrt0
      simp only [s7, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr2), getReg_setReg_ne _ _ _ _ (Ne.symm hr1),
        getReg_setReg_ne _ _ _ _ (Ne.symm hr0), getReg_setByte, getReg_setReg_ne _ _ _ _ (Ne.symm hrt0)]
    have ha0_toNat : (s7.getReg a0).toNat = dst.toNat + 1 := by
      rw [hs7_a0, BitVec.toNat_add]
      have h1 : (1#64 : Word).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have ha1_toNat : (s7.getReg a1).toNat = src.toNat + 1 := by
      rw [hs7_a1, BitVec.toNat_add]
      have h1 : (1#64 : Word).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hs7_byte_eq : s7.getByte dst = byte := by simp [s7]
    have hs7_byte_ne : ∀ addr : Word, addr ≠ dst → s7.getByte addr = s.getByte addr := by
      intro addr hne
      simp only [s7, getByte_setPC, getByte_setReg]
      rw [getByte_setByte_ne _ hne, getByte_setReg]
    have hra7 : (s7.getReg ra).toNat % 2 = 0 := by
      rw [hs7_other ra (by decide) (by decide) (by decide) (by decide)]; exact hra
    obtain ⟨s', htail, hpc', hreg', hbytes', hframe'⟩ :=
      ih s7 rfl hs7_a2 (by omega) (by omega) (by omega) hra7
    refine ⟨s', Steps.of_eq (Steps.trans hbody htail) (by omega) (by omega), ?_, ?_, ?_, ?_⟩
    · rw [hpc', hs7_other ra (by decide) (by decide) (by decide) (by decide)]
    · intro r hr0 hr1 hr2 hrt0
      rw [hreg' r hr0 hr1 hr2 hrt0, hs7_other r hr0 hr1 hr2 hrt0]
    · intro i hi
      cases i with
      | zero =>
        simp only [BitVec.add_zero]
        rw [hframe' dst (Or.inl (by omega)), hs7_byte_eq]
      | succ j =>
        have hstep_a0 : dst + BitVec.ofNat 64 (j + 1) = s7.getReg a0 + BitVec.ofNat 64 j := by
          rw [hs7_a0, add_word_const]; exact congrArg (dst + ·) (congrArg (BitVec.ofNat 64) (by omega))
        have hstep_a1 : src + BitVec.ofNat 64 (j + 1) = s7.getReg a1 + BitVec.ofNat 64 j := by
          rw [hs7_a1, add_word_const]; exact congrArg (src + ·) (congrArg (BitVec.ofNat 64) (by omega))
        rw [hstep_a0, hstep_a1, hbytes' j (by omega)]
        apply hs7_byte_ne
        intro heq
        have ht := congrArg BitVec.toNat heq
        have hj1 : (j + 1) % 2 ^ 64 = j + 1 := Nat.mod_eq_of_lt (by omega)
        rw [← hstep_a1, BitVec.toNat_add, BitVec.toNat_ofNat, hj1, Nat.mod_eq_of_lt (by omega)] at ht
        omega
    · intro addr hout
      change addr.toNat < dst.toNat ∨ dst.toNat + (n + 1) ≤ addr.toNat at hout
      rw [hframe' addr (by omega)]
      apply hs7_byte_ne
      intro heq; subst heq; omega

theorem procZeroWords_spec {image : Image} {base : Word}
    (hcode : CodeAt image base procZeroWords)
    (n : Nat) (s : MachineState)
    (hpc : s.pc = base)
    (hn : s.getReg a1 = BitVec.ofNat 64 n)
    (hal : (s.getReg a0).toNat % 8 = 0)
    (hdst : (s.getReg a0).toNat + 8 * n ≤ MEMORY_BYTES)
    (hra : (s.getReg ra).toNat % 2 = 0) :
    ∃ s', Steps image s (5 * n + 2) (5 * n + 2) s' ∧
      s'.pc = s.getReg ra ∧
      (∀ r, r ≠ a0 → r ≠ a1 → s'.getReg r = s.getReg r) ∧
      (∀ j < n, s'.getMem (s.getReg a0 + BitVec.ofNat 64 (8 * j)) = 0#64) ∧
      (∀ wa : Word,
        (wa.toNat < (s.getReg a0).toNat ∨ (s.getReg a0).toNat + 8 * n ≤ wa.toNat) →
        s'.getMem wa = s.getMem wa) := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction n generalizing s with
  | zero =>
    have h0 : Steps image s 1 1 (s.setPC (base + 20#64)) :=
      (step_beq_taken
        (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc))
        (by rw [hn, getReg_zero])).of_state_eq (by rw [hpc, signExtend13_20])
    have h5 : Steps image (s.setPC (base + 20#64)) 1 1 (s.setPC (s.getReg ra)) :=
      (step_jalr
        (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_jalr ..) rfl)).of_state_eq (by
        simp only [setReg_zero, getReg_setPC, setPC_setPC, mask_even_word _ hra])
    refine ⟨s.setPC (s.getReg ra), Steps.of_eq (Steps.trans h0 h5) (by omega) (by omega),
      rfl, fun r _ _ => rfl, fun j hj => by omega, fun wa _ => rfl⟩
  | succ m ih =>
    let dst := s.getReg a0
    have hdst' : dst.toNat + 8 * (m + 1) ≤ MEMORY_BYTES := hdst
    have hal' : dst.toNat % 8 = 0 := hal
    have hne0 : s.getReg a1 ≠ s.getReg zero := by
      intro heq; rw [hn, getReg_zero] at heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
    have st0 : Steps image s 1 1 (s.setPC (base + 4#64)) :=
      (step_beq_not_taken
        (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc))
        hne0).of_state_eq (by rw [hpc])
    have st1 : Steps image (s.setPC (base + 4#64)) 1 1 ((s.setMem dst 0#64).setPC (base + 8#64)) :=
      (step_sd
        (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_sd ..) rfl)
        (by simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero, accessValid, rangeValid,
              hal, decide_true, Bool.and_true, decide_eq_true_eq]; omega)).of_state_eq (by
        simp only [getReg_setPC, getReg_zero, signExtend12_zero, BitVec.add_zero,
          pc_setPC', setMem_setPC, setPC_setPC, add_word_const, Nat.reduceAdd, dst])
    have st2 : Steps image ((s.setMem dst 0#64).setPC (base + 8#64)) 1 1
        (((s.setMem dst 0#64).setReg a0 (dst + 8#64)).setPC (base + 12#64)) :=
      (step_addi
        (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        simp only [getReg_setPC, getReg_setMem, signExtend12_eight, pc_setPC',
          setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd, dst])
    have hpred : s.getReg a1 + (-1#64) = BitVec.ofNat 64 m := by
      rw [hn]; exact word_pred_ofNat (by omega)
    have st3 : Steps image (((s.setMem dst 0#64).setReg a0 (dst + 8#64)).setPC (base + 12#64)) 1 1
        ((((s.setMem dst 0#64).setReg a0 (dst + 8#64)).setReg a1 (BitVec.ofNat 64 m)).setPC (base + 16#64)) :=
      (step_addi
        (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem,
          signExtend12_neg1, hpred, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    let s5 := (((s.setMem dst 0#64).setReg a0 (dst + 8#64)).setReg a1 (BitVec.ofNat 64 m)).setPC base
    have st4 : Steps image ((((s.setMem dst 0#64).setReg a0 (dst + 8#64)).setReg a1 (BitVec.ofNat 64 m)).setPC (base + 16#64)) 1 1 s5 :=
      (step_jal
        (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq (by
        simp only [setReg_zero, pc_setPC', setPC_setPC, signExtend21_neg16, add_sub_self_word, s5])
    have hbody : Steps image s 5 5 s5 :=
      Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 st4))))
        (by omega) (by omega)
    have hs5_a0 : s5.getReg a0 = dst + 8#64 := by
      simp only [s5, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
    have hs5_a1 : s5.getReg a1 = BitVec.ofNat 64 m := by
      simp only [s5, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    have hs5_other : ∀ r, r ≠ a0 → r ≠ a1 → s5.getReg r = s.getReg r := by
      intro r hr0 hr1
      simp only [s5, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr1), getReg_setReg_ne _ _ _ _ (Ne.symm hr0), getReg_setMem]
    have ha0_toNat : (s5.getReg a0).toNat = dst.toNat + 8 := by
      rw [hs5_a0, BitVec.toNat_add]
      have h8 : (8#64 : Word).toNat = 8 := rfl
      rw [h8, Nat.mod_eq_of_lt (by omega)]
    have hs5_mem_eq : s5.getMem dst = 0#64 := by simp [s5]
    have hs5_mem_ne : ∀ wa : Word, wa ≠ dst → s5.getMem wa = s.getMem wa := by
      intro wa hne
      simp only [s5, getMem_setPC, getMem_setReg]; exact getMem_setMem_ne hne
    have hra5 : (s5.getReg ra).toNat % 2 = 0 := by
      rw [hs5_other ra (by decide) (by decide)]; exact hra
    obtain ⟨s', htail, hpc', hreg', hzero', hframe'⟩ :=
      ih s5 rfl hs5_a1 (by omega) (by omega) hra5
    refine ⟨s', Steps.of_eq (Steps.trans hbody htail) (by omega) (by omega), ?_, ?_, ?_, ?_⟩
    · rw [hpc', hs5_other ra (by decide) (by decide)]
    · intro r hr0 hr1; rw [hreg' r hr0 hr1, hs5_other r hr0 hr1]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.mul_zero, BitVec.add_zero]
        rw [hframe' dst (Or.inl (by omega)), hs5_mem_eq]
      | succ k =>
        have hstep : dst + BitVec.ofNat 64 (8 * (k + 1)) =
            s5.getReg a0 + BitVec.ofNat 64 (8 * k) := by
          rw [hs5_a0, add_word_const]; exact congrArg (dst + ·) (congrArg (BitVec.ofNat 64) (by omega))
        rw [hstep, hzero' k (by omega)]
    · intro wa hout
      change wa.toNat < dst.toNat ∨ dst.toNat + 8 * (m + 1) ≤ wa.toNat at hout
      rw [hframe' wa (by omega)]
      apply hs5_mem_ne
      intro heq; subst heq; omega

theorem procMemcpyWords_spec {image : Image} {base : Word}
    (hcode : CodeAt image base procMemcpyWords)
    (n : Nat) (s : MachineState)
    (hpc : s.pc = base)
    (hn : s.getReg a2 = BitVec.ofNat 64 n)
    (hal0 : (s.getReg a0).toNat % 8 = 0)
    (hal1 : (s.getReg a1).toNat % 8 = 0)
    (hdst : (s.getReg a0).toNat + 8 * n ≤ MEMORY_BYTES)
    (hsrc : (s.getReg a1).toNat + 8 * n ≤ MEMORY_BYTES)
    (hdisj : (s.getReg a0).toNat + 8 * n ≤ (s.getReg a1).toNat ∨
             (s.getReg a1).toNat + 8 * n ≤ (s.getReg a0).toNat)
    (hra : (s.getReg ra).toNat % 2 = 0) :
    ∃ s', Steps image s (7 * n + 2) (7 * n + 2) s' ∧
      s'.pc = s.getReg ra ∧
      (∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → s'.getReg r = s.getReg r) ∧
      (∀ j < n, s'.getMem (s.getReg a0 + BitVec.ofNat 64 (8 * j)) =
                s.getMem (s.getReg a1 + BitVec.ofNat 64 (8 * j))) ∧
      (∀ wa : Word,
        (wa.toNat < (s.getReg a0).toNat ∨ (s.getReg a0).toNat + 8 * n ≤ wa.toNat) →
        s'.getMem wa = s.getMem wa) := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction n generalizing s with
  | zero =>
    have h0 : Steps image s 1 1 (s.setPC (base + 28#64)) :=
      (step_beq_taken
        (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc))
        (by rw [hn, getReg_zero])).of_state_eq (by rw [hpc, signExtend13_28])
    have h7 : Steps image (s.setPC (base + 28#64)) 1 1 (s.setPC (s.getReg ra)) :=
      (step_jalr
        (codeAt_fetch_at hcode (i := 7) (by rfl) (decode_jalr ..) rfl)).of_state_eq (by
        simp only [setReg_zero, getReg_setPC, setPC_setPC, mask_even_word _ hra])
    refine ⟨s.setPC (s.getReg ra), Steps.of_eq (Steps.trans h0 h7) (by omega) (by omega),
      rfl, fun r _ _ _ _ => rfl, fun j hj => by omega, fun wa _ => rfl⟩
  | succ m ih =>
    let dst := s.getReg a0
    let src := s.getReg a1
    let wval := s.getMem src
    have hdst' : dst.toNat + 8 * (m + 1) ≤ MEMORY_BYTES := hdst
    have hsrc' : src.toNat + 8 * (m + 1) ≤ MEMORY_BYTES := hsrc
    have hal0' : dst.toNat % 8 = 0 := hal0
    have hal1' : src.toNat % 8 = 0 := hal1
    have hdisj' : dst.toNat + 8 * (m + 1) ≤ src.toNat ∨ src.toNat + 8 * (m + 1) ≤ dst.toNat := hdisj
    have hne0 : s.getReg a2 ≠ s.getReg zero := by
      intro heq; rw [hn, getReg_zero] at heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
    have st0 : Steps image s 1 1 (s.setPC (base + 4#64)) :=
      (step_beq_not_taken
        (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc))
        hne0).of_state_eq (by rw [hpc])
    have st1 : Steps image (s.setPC (base + 4#64)) 1 1 ((s.setReg t0 wval).setPC (base + 8#64)) :=
      (step_ld
        (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_ld ..) rfl)
        (by simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero, accessValid, rangeValid,
              hal1, decide_true, Bool.and_true, decide_eq_true_eq]; omega)).of_state_eq (by
        simp only [getReg_setPC, getMem_setPC, signExtend12_zero, BitVec.add_zero,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd, wval, src])
    have st2 : Steps image ((s.setReg t0 wval).setPC (base + 8#64)) 1 1
        (((s.setReg t0 wval).setMem dst wval).setPC (base + 12#64)) :=
      (step_sd
        (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_sd ..) rfl)
        (by simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero]
            rw [getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [accessValid, rangeValid, hal0, decide_true, Bool.and_true,
              decide_eq_true_eq]; omega)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_zero, BitVec.add_zero,
          getReg_setPC, getReg_setReg_eq (by decide),
          pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
    have st3 : Steps image (((s.setReg t0 wval).setMem dst wval).setPC (base + 12#64)) 1 1
        ((((s.setReg t0 wval).setMem dst wval).setReg a0 (dst + 8#64)).setPC (base + 16#64)) :=
      (step_addi
        (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_eight,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    have st4 : Steps image ((((s.setReg t0 wval).setMem dst wval).setReg a0 (dst + 8#64)).setPC (base + 16#64)) 1 1
        (((((s.setReg t0 wval).setMem dst wval).setReg a0 (dst + 8#64)).setReg a1 (src + 8#64)).setPC (base + 20#64)) :=
      (step_addi
        (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem,
          getReg_setReg_ne _ _ _ _ (by decide), signExtend12_eight,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    have hpred : s.getReg a2 + (-1#64) = BitVec.ofNat 64 m := by
      rw [hn]; exact word_pred_ofNat (by omega)
    have st5 : Steps image (((((s.setReg t0 wval).setMem dst wval).setReg a0 (dst + 8#64)).setReg a1 (src + 8#64)).setPC (base + 20#64)) 1 1
        ((((((s.setReg t0 wval).setMem dst wval).setReg a0 (dst + 8#64)).setReg a1 (src + 8#64)).setReg a2 (BitVec.ofNat 64 m)).setPC (base + 24#64)) :=
      (step_addi
        (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_neg1, hpred,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    let s7 := (((((s.setReg t0 wval).setMem dst wval).setReg a0 (dst + 8#64)).setReg a1 (src + 8#64)).setReg a2 (BitVec.ofNat 64 m)).setPC base
    have st6 : Steps image ((((((s.setReg t0 wval).setMem dst wval).setReg a0 (dst + 8#64)).setReg a1 (src + 8#64)).setReg a2 (BitVec.ofNat 64 m)).setPC (base + 24#64)) 1 1 s7 :=
      (step_jal
        (codeAt_fetch_at hcode (i := 6) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq (by
        simp only [setReg_zero, pc_setPC', setPC_setPC, signExtend21_neg24, add_sub_self_word, s7])
    have hbody : Steps image s 7 7 s7 :=
      Steps.of_eq
        (Steps.trans st0 (Steps.trans st1 (Steps.trans st2
          (Steps.trans st3 (Steps.trans st4 (Steps.trans st5 st6))))))
        (by omega) (by omega)
    have hs7_a0 : s7.getReg a0 = dst + 8#64 := by
      simp only [s7, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_eq (by decide)]
    have hs7_a1 : s7.getReg a1 = src + 8#64 := by
      simp only [s7, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
    have hs7_a2 : s7.getReg a2 = BitVec.ofNat 64 m := by
      simp only [s7, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    have hs7_other : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → s7.getReg r = s.getReg r := by
      intro r hr0 hr1 hr2 hrt0
      simp only [s7, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr2), getReg_setReg_ne _ _ _ _ (Ne.symm hr1),
        getReg_setReg_ne _ _ _ _ (Ne.symm hr0), getReg_setMem, getReg_setReg_ne _ _ _ _ (Ne.symm hrt0)]
    have ha0_toNat : (s7.getReg a0).toNat = dst.toNat + 8 := by
      rw [hs7_a0, BitVec.toNat_add]
      have h8 : (8#64 : Word).toNat = 8 := rfl
      rw [h8, Nat.mod_eq_of_lt (by omega)]
    have ha1_toNat : (s7.getReg a1).toNat = src.toNat + 8 := by
      rw [hs7_a1, BitVec.toNat_add]
      have h8 : (8#64 : Word).toNat = 8 := rfl
      rw [h8, Nat.mod_eq_of_lt (by omega)]
    have hs7_mem_eq : s7.getMem dst = wval := by simp [s7]
    have hs7_mem_ne : ∀ wa : Word, wa ≠ dst → s7.getMem wa = s.getMem wa := by
      intro wa hne
      simp only [s7, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne hne, getMem_setReg]
    have hra7 : (s7.getReg ra).toNat % 2 = 0 := by
      rw [hs7_other ra (by decide) (by decide) (by decide) (by decide)]; exact hra
    obtain ⟨s', htail, hpc', hreg', hmem', hframe'⟩ :=
      ih s7 rfl hs7_a2 (by omega) (by omega) (by omega) (by omega) (by omega) hra7
    refine ⟨s', Steps.of_eq (Steps.trans hbody htail) (by omega) (by omega), ?_, ?_, ?_, ?_⟩
    · rw [hpc', hs7_other ra (by decide) (by decide) (by decide) (by decide)]
    · intro r hr0 hr1 hr2 hrt0
      rw [hreg' r hr0 hr1 hr2 hrt0, hs7_other r hr0 hr1 hr2 hrt0]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.mul_zero, BitVec.add_zero]
        rw [hframe' dst (Or.inl (by omega)), hs7_mem_eq]
      | succ k =>
        have hstep0 : dst + BitVec.ofNat 64 (8 * (k + 1)) =
            s7.getReg a0 + BitVec.ofNat 64 (8 * k) := by
          rw [hs7_a0, add_word_const]; exact congrArg (dst + ·) (congrArg (BitVec.ofNat 64) (by omega))
        have hstep1 : src + BitVec.ofNat 64 (8 * (k + 1)) =
            s7.getReg a1 + BitVec.ofNat 64 (8 * k) := by
          rw [hs7_a1, add_word_const]; exact congrArg (src + ·) (congrArg (BitVec.ofNat 64) (by omega))
        rw [hstep0, hstep1, hmem' k (by omega)]
        apply hs7_mem_ne
        intro heq
        have ht := congrArg BitVec.toNat heq
        have hk8 : (8 * (k + 1)) % 2 ^ 64 = 8 * (k + 1) := Nat.mod_eq_of_lt (by omega)
        rw [← hstep1, BitVec.toNat_add, BitVec.toNat_ofNat, hk8, Nat.mod_eq_of_lt (by omega)] at ht
        omega
    · intro wa hout
      change wa.toNat < dst.toNat ∨ dst.toNat + 8 * (m + 1) ≤ wa.toNat at hout
      rw [hframe' wa (by omega)]
      apply hs7_mem_ne
      intro heq; subst heq; omega

theorem procMemeqWords_spec {image : Image} {base : Word}
    (hcode : CodeAt image base procMemeqWords)
    (n : Nat) (s : MachineState)
    (hpc : s.pc = base)
    (hn : s.getReg a2 = BitVec.ofNat 64 n)
    (hal0 : (s.getReg a0).toNat % 8 = 0)
    (hal1 : (s.getReg a1).toNat % 8 = 0)
    (h0 : (s.getReg a0).toNat + 8 * n ≤ MEMORY_BYTES)
    (h1 : (s.getReg a1).toNat + 8 * n ≤ MEMORY_BYTES)
    (hra : (s.getReg ra).toNat % 2 = 0) :
    ∃ k s', k ≤ 8 * n + 3 ∧ Steps image s k k s' ∧
      s'.pc = s.getReg ra ∧
      s'.getReg a0 =
        (if ∀ j < n, s.getMem (s.getReg a0 + BitVec.ofNat 64 (8 * j)) =
                     s.getMem (s.getReg a1 + BitVec.ofNat 64 (8 * j))
         then 1#64 else 0#64) ∧
      (∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t1 → s'.getReg r = s.getReg r) ∧
      (∀ wa, s'.getMem wa = s.getMem wa) := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction n generalizing s with
  | zero =>
    have st0 : Steps image s 1 1 (s.setPC (base + 32#64)) :=
      (step_beq_taken
        (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc))
        (by rw [hn, getReg_zero])).of_state_eq (by rw [hpc, signExtend13_32])
    have st8 : Steps image (s.setPC (base + 32#64)) 1 1 ((s.setReg a0 1#64).setPC (base + 36#64)) :=
      (step_addi
        (codeAt_fetch_at hcode (i := 8) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        simp only [getReg_zero, signExtend12_one, BitVec.zero_add, pc_setPC',
          setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd])
    have st9 : Steps image ((s.setReg a0 1#64).setPC (base + 36#64)) 1 1
        ((s.setReg a0 1#64).setPC (s.getReg ra)) :=
      (step_jalr
        (codeAt_fetch_at hcode (i := 9) (by rfl) (decode_jalr ..) rfl)).of_state_eq (by
        rw [setReg_zero, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
          mask_even_word _ hra, setPC_setPC])
    refine ⟨3, (s.setReg a0 1#64).setPC (s.getReg ra), by omega,
      Steps.of_eq (Steps.trans st0 (Steps.trans st8 st9)) (by omega) (by omega),
      rfl, ?_, fun r hr0 _ _ _ _ => by simp only [getReg_setPC]; exact getReg_setReg_ne _ _ _ _ (Ne.symm hr0),
      fun wa => by simp⟩
    rw [getReg_setPC, getReg_setReg_eq (by decide)]
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ↓reduceIte]
  | succ m ih =>
    let p0 := s.getReg a0
    let p1 := s.getReg a1
    let v0 := s.getMem p0
    let v1 := s.getMem p1
    have h0' : p0.toNat + 8 * (m + 1) ≤ MEMORY_BYTES := h0
    have h1' : p1.toNat + 8 * (m + 1) ≤ MEMORY_BYTES := h1
    have hal0' : p0.toNat % 8 = 0 := hal0
    have hal1' : p1.toNat % 8 = 0 := hal1
    have hne0 : s.getReg a2 ≠ s.getReg zero := by
      intro heq; rw [hn, getReg_zero] at heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
    have st0 : Steps image s 1 1 (s.setPC (base + 4#64)) :=
      (step_beq_not_taken
        (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc))
        hne0).of_state_eq (by rw [hpc])
    have st1 : Steps image (s.setPC (base + 4#64)) 1 1 ((s.setReg t0 v0).setPC (base + 8#64)) :=
      (step_ld
        (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_ld ..) rfl)
        (by simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero, accessValid, rangeValid,
              hal0, decide_true, Bool.and_true, decide_eq_true_eq]; omega)).of_state_eq (by
        simp only [getReg_setPC, getMem_setPC, signExtend12_zero, BitVec.add_zero,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd, v0, p0])
    have st2 : Steps image ((s.setReg t0 v0).setPC (base + 8#64)) 1 1
        (((s.setReg t0 v0).setReg t1 v1).setPC (base + 12#64)) :=
      (step_ld
        (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_ld ..) rfl)
        (by simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero]
            rw [getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [accessValid, rangeValid, hal1, decide_true, Bool.and_true,
              decide_eq_true_eq]; omega)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_zero, BitVec.add_zero,
          getMem_setPC, getMem_setReg, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    let s3 := ((s.setReg t0 v0).setReg t1 v1).setPC (base + 12#64)
    have hf3 : fetch image s3 = some (.base (.BNE t0 t1 28#13)) :=
      codeAt_fetch_at hcode (i := 3) (by rfl) (decode_bne _ _ _ (by decide)) rfl
    have ht0_val : s3.getReg t0 = v0 := by
      simp only [s3, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
    have ht1_val : s3.getReg t1 = v1 := by
      simp only [s3, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    by_cases hcur : v0 = v1
    · have st3 : Steps image s3 1 1 (((s.setReg t0 v0).setReg t1 v1).setPC (base + 16#64)) :=
        (step_bne_not_taken hf3 (by rw [ht0_val, ht1_val, hcur])).of_state_eq (by
          simp only [s3, pc_setPC', setPC_setPC, add_word_const, Nat.reduceAdd])
      have st4 : Steps image (((s.setReg t0 v0).setReg t1 v1).setPC (base + 16#64)) 1 1
          ((((s.setReg t0 v0).setReg t1 v1).setReg a0 (p0 + 8#64)).setPC (base + 20#64)) :=
        (step_addi
          (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            signExtend12_eight, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have st5 : Steps image ((((s.setReg t0 v0).setReg t1 v1).setReg a0 (p0 + 8#64)).setPC (base + 20#64)) 1 1
          (((((s.setReg t0 v0).setReg t1 v1).setReg a0 (p0 + 8#64)).setReg a1 (p1 + 8#64)).setPC (base + 24#64)) :=
        (step_addi
          (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), signExtend12_eight,
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have hpred : s.getReg a2 + (-1#64) = BitVec.ofNat 64 m := by
        rw [hn]; exact word_pred_ofNat (by omega)
      have st6 : Steps image (((((s.setReg t0 v0).setReg t1 v1).setReg a0 (p0 + 8#64)).setReg a1 (p1 + 8#64)).setPC (base + 24#64)) 1 1
          ((((((s.setReg t0 v0).setReg t1 v1).setReg a0 (p0 + 8#64)).setReg a1 (p1 + 8#64)).setReg a2 (BitVec.ofNat 64 m)).setPC (base + 28#64)) :=
        (step_addi
          (codeAt_fetch_at hcode (i := 6) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            signExtend12_neg1, hpred, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let s8 := (((((s.setReg t0 v0).setReg t1 v1).setReg a0 (p0 + 8#64)).setReg a1 (p1 + 8#64)).setReg a2 (BitVec.ofNat 64 m)).setPC base
      have st7 : Steps image ((((((s.setReg t0 v0).setReg t1 v1).setReg a0 (p0 + 8#64)).setReg a1 (p1 + 8#64)).setReg a2 (BitVec.ofNat 64 m)).setPC (base + 28#64)) 1 1 s8 :=
        (step_jal
          (codeAt_fetch_at hcode (i := 7) (by rfl) (decode_jal _ _ (by decide)) rfl)).of_state_eq (by
          simp only [setReg_zero, pc_setPC', setPC_setPC, signExtend21_neg28, add_sub_self_word, s8])
      have hbody : Steps image s 8 8 s8 :=
        Steps.of_eq
          (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3
            (Steps.trans st4 (Steps.trans st5 (Steps.trans st6 st7)))))))
          (by omega) (by omega)
      have hs8_a0 : s8.getReg a0 = p0 + 8#64 := by
        simp only [s8, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_eq (by decide)]
      have hs8_a1 : s8.getReg a1 = p1 + 8#64 := by
        simp only [s8, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      have hs8_a2 : s8.getReg a2 = BitVec.ofNat 64 m := by
        simp only [s8, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
      have hs8_other : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t1 → s8.getReg r = s.getReg r := by
        intro r hr0 hr1 hr2 hrt0 hrt1
        simp only [s8, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr2), getReg_setReg_ne _ _ _ _ (Ne.symm hr1),
          getReg_setReg_ne _ _ _ _ (Ne.symm hr0), getReg_setReg_ne _ _ _ _ (Ne.symm hrt1),
          getReg_setReg_ne _ _ _ _ (Ne.symm hrt0)]
      have hs8_mem : ∀ wa, s8.getMem wa = s.getMem wa := fun wa => by simp [s8]
      have ha0_toNat : (s8.getReg a0).toNat = p0.toNat + 8 := by
        rw [hs8_a0, BitVec.toNat_add]
        have h8 : (8#64 : Word).toNat = 8 := rfl
        rw [h8, Nat.mod_eq_of_lt (by omega)]
      have ha1_toNat : (s8.getReg a1).toNat = p1.toNat + 8 := by
        rw [hs8_a1, BitVec.toNat_add]
        have h8 : (8#64 : Word).toNat = 8 := rfl
        rw [h8, Nat.mod_eq_of_lt (by omega)]
      have hra8 : (s8.getReg ra).toNat % 2 = 0 := by
        rw [hs8_other ra (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hra
      obtain ⟨k, s', hk, htail, hpc', ha0', hreg', hmem'⟩ :=
        ih s8 rfl hs8_a2 (by omega) (by omega) (by omega) (by omega) hra8
      refine ⟨8 + k, s', by omega, Steps.of_eq (Steps.trans hbody htail) (by omega) (by omega),
        ?_, ?_, ?_, ?_⟩
      · rw [hpc', hs8_other ra (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rw [ha0']
        have hiff :
            (∀ j < m, s8.getMem (s8.getReg a0 + BitVec.ofNat 64 (8 * j)) =
                      s8.getMem (s8.getReg a1 + BitVec.ofNat 64 (8 * j))) ↔
            (∀ j < m + 1, s.getMem (p0 + BitVec.ofNat 64 (8 * j)) =
                          s.getMem (p1 + BitVec.ofNat 64 (8 * j))) := by
          constructor
          · intro hall j hj
            cases j with
            | zero => simpa [p0, p1] using hcur
            | succ r =>
              have hstep0 : p0 + BitVec.ofNat 64 (8 * (r + 1)) =
                  s8.getReg a0 + BitVec.ofNat 64 (8 * r) := by
                rw [hs8_a0, add_word_const]; exact congrArg (p0 + ·) (congrArg (BitVec.ofNat 64) (by omega))
              have hstep1 : p1 + BitVec.ofNat 64 (8 * (r + 1)) =
                  s8.getReg a1 + BitVec.ofNat 64 (8 * r) := by
                rw [hs8_a1, add_word_const]; exact congrArg (p1 + ·) (congrArg (BitVec.ofNat 64) (by omega))
              rw [hstep0, hstep1, ← hs8_mem, ← hs8_mem]
              exact hall r (by omega)
          · intro hall j hj
            have hstep0 : s8.getReg a0 + BitVec.ofNat 64 (8 * j) =
                p0 + BitVec.ofNat 64 (8 * (j + 1)) := by
              rw [hs8_a0, add_word_const]; exact congrArg (p0 + ·) (congrArg (BitVec.ofNat 64) (by omega))
            have hstep1 : s8.getReg a1 + BitVec.ofNat 64 (8 * j) =
                p1 + BitVec.ofNat 64 (8 * (j + 1)) := by
              rw [hs8_a1, add_word_const]; exact congrArg (p1 + ·) (congrArg (BitVec.ofNat 64) (by omega))
            rw [hs8_mem, hs8_mem, hstep0, hstep1]
            exact hall (j + 1) (by omega)
        simp [hiff, p0, p1]
      · intro r hr0 hr1 hr2 hrt0 hrt1
        rw [hreg' r hr0 hr1 hr2 hrt0 hrt1, hs8_other r hr0 hr1 hr2 hrt0 hrt1]
      · intro wa; rw [hmem' wa, hs8_mem wa]
    · have st3 : Steps image s3 1 1 (((s.setReg t0 v0).setReg t1 v1).setPC (base + 40#64)) :=
        (step_bne_taken hf3 (by rw [ht0_val, ht1_val]; exact hcur)).of_state_eq (by
          simp only [s3, pc_setPC', setPC_setPC, signExtend13_28, add_word_const, Nat.reduceAdd])
      have st10 : Steps image (((s.setReg t0 v0).setReg t1 v1).setPC (base + 40#64)) 1 1
          ((((s.setReg t0 v0).setReg t1 v1).setReg a0 0#64).setPC (base + 44#64)) :=
        (step_addi
          (codeAt_fetch_at hcode (i := 10) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          simp only [getReg_zero, signExtend12_zero, BitVec.zero_add, pc_setPC',
            setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd])
      have st11 : Steps image ((((s.setReg t0 v0).setReg t1 v1).setReg a0 0#64).setPC (base + 44#64)) 1 1
          ((((s.setReg t0 v0).setReg t1 v1).setReg a0 0#64).setPC (s.getReg ra)) :=
        (step_jalr
          (codeAt_fetch_at hcode (i := 11) (by rfl) (decode_jalr ..) rfl)).of_state_eq (by
          rw [setReg_zero, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            mask_even_word _ hra, setPC_setPC])
      have hfail : ¬ (∀ j < m + 1, s.getMem (p0 + BitVec.ofNat 64 (8 * j)) =
                                   s.getMem (p1 + BitVec.ofNat 64 (8 * j))) := by
        intro hall
        have := hall 0 (by omega)
        exact hcur (by simpa [v0, v1] using this)
      refine ⟨6, (((s.setReg t0 v0).setReg t1 v1).setReg a0 0#64).setPC (s.getReg ra), by omega,
        Steps.of_eq
          (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 (Steps.trans st10 st11)))))
          (by omega) (by omega),
        rfl, ?_, ?_, fun wa => by simp⟩
      · rw [getReg_setPC, getReg_setReg_eq (by decide)]
        simp only [hfail, p0, p1, ↓reduceIte]
      · intro r hr0 _ _ hrt0 hrt1
        simp only [getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr0), getReg_setReg_ne _ _ _ _ (Ne.symm hrt1),
          getReg_setReg_ne _ _ _ _ (Ne.symm hrt0)]


/-! ### 5. `procCheckZeroWords` (10 insns / 40 B) -/

/-- `procCheckZeroWords`: checks whether `a1` aligned 64-bit words at `a0` are all `0#64`.
Returns `a0 = 1#64` if all zero, else `0#64`. Clobbers only `{a0, a1, t0}`; preserves all memory. -/
def procCheckZeroWords : List (BitVec 32) :=
  [ beq  a1 zero 24#13,     -- 0: if a1 == 0 -> idx 6 (return 1)
    ld   t0 a0 0#12,        -- 1: t0 := mem[a0]
    bne  t0 zero 24#13,     -- 2: if t0 != 0 -> idx 8 (return 0)
    addi a0 a0 8#12,        -- 3: a0 += 8
    addi a1 a1 0xFFF#12,    -- 4: a1 -= 1
    j    0x1FFFEC#21,       -- 5: -> idx 0 (-20)
    addi a0 zero 1#12,      -- 6: return 1
    ret,                    -- 7: ret
    addi a0 zero 0#12,      -- 8: return 0
    ret ]                   -- 9: ret

private theorem signExtend13_24 : signExtend13 24#13 = 24#64 := by decide
private theorem signExtend21_neg20 : signExtend21 0x1FFFEC#21 = (-20#64) := by decide

theorem procCheckZeroWords_spec {image : Image} {base : Word}
    (hcode : CodeAt image base procCheckZeroWords) :
    ∀ (n : Nat) (s : MachineState),
      s.pc = base →
      s.getReg a1 = BitVec.ofNat 64 n →
      (s.getReg a0).toNat % 8 = 0 →
      (s.getReg a0).toNat + 8 * n ≤ MEMORY_BYTES →
      (s.getReg ra).toNat % 2 = 0 →
      ∃ (c : Nat) (s' : MachineState),
        c ≤ 6 * n + 3 ∧
        Steps image s c c s' ∧
        s'.pc = s.getReg ra ∧
        s'.getReg a0 = (if (∀ j < n, s.getMem (s.getReg a0 + BitVec.ofNat 64 (8 * j)) = 0#64)
                        then 1#64 else 0#64) ∧
        (∀ r : Reg, r ≠ a0 → r ≠ a1 → r ≠ t0 → s'.getReg r = s.getReg r) ∧
        (∀ wa : Word, s'.getMem wa = s.getMem wa) := by
  intro n
  induction n with
  | zero =>
    intro s hpc ha1 _ _ hra
    have hf0 : fetch image s = some (.base (.BEQ a1 zero 24#13)) :=
      codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq a1 zero 24#13 (by decide)) (by simpa using hpc)
    have st0 : Steps image s 1 1 (s.setPC (base + 24#64)) :=
      (step_beq_taken hf0 (by rw [ha1, getReg_zero])).of_state_eq
        (by rw [hpc, signExtend13_24])
    have st6 : Steps image (s.setPC (base + 24#64)) 1 1
        ((s.setReg a0 1#64).setPC (base + 28#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 6) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        simp only [getReg_zero, signExtend12_one, BitVec.zero_add, pc_setPC',
          setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd])
    have st7 : Steps image ((s.setReg a0 1#64).setPC (base + 28#64)) 1 1
        ((s.setReg a0 1#64).setPC (s.getReg ra)) :=
      (step_jalr (codeAt_fetch_at hcode (i := 7) (by rfl) (decode_jalr ..) rfl)).of_state_eq (by
        rw [setReg_zero, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
          mask_even_word _ hra, setPC_setPC])
    refine ⟨3, (s.setReg a0 1#64).setPC (s.getReg ra), by omega,
      Steps.of_eq (Steps.trans st0 (Steps.trans st6 st7)) (by omega) (by omega),
      rfl, ?_, ?_, fun wa => by simp only [getMem_setPC, getMem_setReg]⟩
    · rw [getReg_setPC, getReg_setReg_eq (by decide)]
      have hvac : ∀ j < 0, s.getMem (s.getReg a0 + BitVec.ofNat 64 (8 * j)) = 0#64 := fun j hj => by omega
      rw [if_pos hvac]
    · intro r hr0 _ _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
  | succ m ih =>
    intro s hpc ha1 ha0_al ha0_rng hra
    set p0 := s.getReg a0
    have hm_lt : m + 1 < 2 ^ 64 := by
      have : 8 * (m + 1) ≤ MEMORY_BYTES := by omega
      unfold MEMORY_BYTES at this; omega
    have hne : s.getReg a1 ≠ s.getReg zero := by
      rw [ha1, getReg_zero]; intro heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt, show (0#64 : Word).toNat = 0 by decide] at htn; omega
    have hf0 : fetch image s = some (.base (.BEQ a1 zero 24#13)) :=
      codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq a1 zero 24#13 (by decide)) (by simpa using hpc)
    have st0 : Steps image s 1 1 (s.setPC (base + 4#64)) :=
      (step_beq_not_taken hf0 hne).of_state_eq (by rw [hpc])
    have hacc0 : accessValid p0 8 = true := by
      unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ha0_al⟩
    have hf1 : fetch image (s.setPC (base + 4#64)) = some (.base (.LD t0 a0 0#12)) :=
      codeAt_fetch_at hcode (i := 1) (by rfl) (decode_ld ..) rfl
    set v0 := s.getMem p0
    have st1 : Steps image (s.setPC (base + 4#64)) 1 1
        ((s.setReg t0 v0).setPC (base + 8#64)) :=
      (step_ld hf1 (by simpa [getReg_setPC, signExtend12_zero, BitVec.add_zero, p0] using hacc0)).of_state_eq (by
        simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero, getMem_setPC,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd, p0, v0])
    set s2 := (s.setReg t0 v0).setPC (base + 8#64)
    have hf2 : fetch image s2 = some (.base (.BNE t0 zero 24#13)) :=
      codeAt_fetch_at hcode (i := 2) (by rfl) (decode_bne t0 zero 24#13 (by decide)) rfl
    have ht0_val : s2.getReg t0 = v0 := by
      rw [show s2.getReg t0 = (s.setReg t0 v0).getReg t0 from getReg_setPC, getReg_setReg_eq (by decide)]
    by_cases hcur : v0 = 0#64
    · have st2 : Steps image s2 1 1 ((s.setReg t0 v0).setPC (base + 12#64)) :=
        (step_bne_not_taken hf2 (by rw [ht0_val, getReg_zero]; exact hcur)).of_state_eq (by
          simp only [s2, pc_setPC', setPC_setPC, add_word_const, Nat.reduceAdd])
      have st3 : Steps image ((s.setReg t0 v0).setPC (base + 12#64)) 1 1
          (((s.setReg t0 v0).setReg a0 (p0 + 8#64)).setPC (base + 16#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), (show signExtend12 8#12 = 8#64 by decide),
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have ha1_sub : BitVec.ofNat 64 (m + 1) + (-1#64) = BitVec.ofNat 64 m := word_pred_ofNat (by omega)
      have st4 : Steps image (((s.setReg t0 v0).setReg a0 (p0 + 8#64)).setPC (base + 16#64)) 1 1
          ((((s.setReg t0 v0).setReg a0 (p0 + 8#64)).setReg a1 (BitVec.ofNat 64 m)).setPC (base + 20#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            ha1, signExtend12_neg1, ha1_sub, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      set s6 := (((s.setReg t0 v0).setReg a0 (p0 + 8#64)).setReg a1 (BitVec.ofNat 64 m)).setPC base
      have st5 : Steps image
          ((((s.setReg t0 v0).setReg a0 (p0 + 8#64)).setReg a1 (BitVec.ofNat 64 m)).setPC (base + 20#64))
          1 1 s6 :=
        (step_jal (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_jal zero 0x1FFFEC#21 (by decide)) rfl)).of_state_eq (by
          simp only [setReg_zero, pc_setPC', setPC_setPC, signExtend21_neg20, add_sub_self_word, s6])
      have hs6_a0 : s6.getReg a0 = p0 + 8#64 := by
        simp only [s6, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      have hs6_a1 : s6.getReg a1 = BitVec.ofNat 64 m := by
        simp only [s6, getReg_setPC]
        rw [getReg_setReg_eq (by decide)]
      have hs6_other : ∀ r : Reg, r ≠ a0 → r ≠ a1 → r ≠ t0 → s6.getReg r = s.getReg r := by
        intro r hr0 hr1 hrt0
        simp only [s6, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr1), getReg_setReg_ne _ _ _ _ (Ne.symm hr0),
          getReg_setReg_ne _ _ _ _ (Ne.symm hrt0)]
      have hs6_mem : ∀ wa : Word, s6.getMem wa = s.getMem wa := fun wa => by
        simp only [s6, getMem_setPC, getMem_setReg]
      have hp0_add8 : (p0 + 8#64).toNat = p0.toNat + 8 := by
        have hlt : p0.toNat + 8 < 2 ^ 64 := by unfold MEMORY_BYTES at ha0_rng; omega
        rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt hlt]
      obtain ⟨c', s', hc', hsteps', hpc', ha0', hreg', hmem'⟩ := ih s6 rfl hs6_a1
        (by rw [hs6_a0, hp0_add8]; omega)
        (by rw [hs6_a0, hp0_add8]; omega)
        (by rw [hs6_other ra (by decide) (by decide) (by decide)]; exact hra)
      refine ⟨6 + c', s', by omega,
        Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2
          (Steps.trans st3 (Steps.trans st4 (Steps.trans st5 hsteps'))))))
          (by omega) (by omega),
        hpc'.trans (hs6_other ra (by decide) (by decide) (by decide)), ?_, ?_, ?_⟩
      · rw [ha0']
        have hiff : (∀ j < m, s6.getMem (s6.getReg a0 + BitVec.ofNat 64 (8 * j)) = 0#64) ↔
            (∀ j < m + 1, s.getMem (p0 + BitVec.ofNat 64 (8 * j)) = 0#64) := by
          constructor
          · intro hall j hj
            cases j with
            | zero => simpa [v0] using hcur
            | succ r =>
              have hstep0 : s6.getReg a0 + BitVec.ofNat 64 (8 * r) = p0 + BitVec.ofNat 64 (8 * (r + 1)) := by
                rw [hs6_a0, add_word_const]; exact congrArg (p0 + ·) (congrArg (BitVec.ofNat 64) (by omega))
              rw [← hs6_mem, ← hstep0]; exact hall r (by omega)
          · intro hall j hj
            have hstep0 : s6.getReg a0 + BitVec.ofNat 64 (8 * j) = p0 + BitVec.ofNat 64 (8 * (j + 1)) := by
              rw [hs6_a0, add_word_const]; exact congrArg (p0 + ·) (congrArg (BitVec.ofNat 64) (by omega))
            rw [hs6_mem, hstep0]; exact hall (j + 1) (by omega)
        simp only [hiff, p0]
      · intro r hr0 hr1 hrt0; rw [hreg' r hr0 hr1 hrt0, hs6_other r hr0 hr1 hrt0]
      · intro wa; rw [hmem' wa, hs6_mem wa]
    · have st2 : Steps image s2 1 1 ((s.setReg t0 v0).setPC (base + 32#64)) :=
        (step_bne_taken hf2 (by rw [ht0_val, getReg_zero]; exact hcur)).of_state_eq (by
          simp only [s2, pc_setPC', setPC_setPC, signExtend13_24, add_word_const, Nat.reduceAdd])
      have st8 : Steps image ((s.setReg t0 v0).setPC (base + 32#64)) 1 1
          (((s.setReg t0 v0).setReg a0 0#64).setPC (base + 36#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 8) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          simp only [getReg_zero, signExtend12_zero, BitVec.zero_add, pc_setPC',
            setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd])
      have st9 : Steps image (((s.setReg t0 v0).setReg a0 0#64).setPC (base + 36#64)) 1 1
          (((s.setReg t0 v0).setReg a0 0#64).setPC (s.getReg ra)) :=
        (step_jalr (codeAt_fetch_at hcode (i := 9) (by rfl) (decode_jalr ..) rfl)).of_state_eq (by
          rw [setReg_zero, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), mask_even_word _ hra, setPC_setPC])
      have hfail : ¬ (∀ j < m + 1, s.getMem (p0 + BitVec.ofNat 64 (8 * j)) = 0#64) := by
        intro hall; exact hcur (by simpa [v0] using hall 0 (by omega))
      refine ⟨5, ((s.setReg t0 v0).setReg a0 0#64).setPC (s.getReg ra), by omega,
        Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st8 st9))))
          (by omega) (by omega),
        rfl, ?_, ?_, fun wa => by simp only [getMem_setPC, getMem_setReg]⟩
      · rw [getReg_setPC, getReg_setReg_eq (by decide)]; simp only [hfail, p0, ↓reduceIte]
      · intro r hr0 _ hrt0
        simp only [getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr0), getReg_setReg_ne _ _ _ _ (Ne.symm hrt0)]

end ShrincsGolfCandidate.W3.Asm

#print axioms ShrincsGolfCandidate.W3.Asm.procMemcpyBytes_spec
#print axioms ShrincsGolfCandidate.W3.Asm.procZeroWords_spec
#print axioms ShrincsGolfCandidate.W3.Asm.procMemcpyWords_spec
#print axioms ShrincsGolfCandidate.W3.Asm.procMemeqWords_spec
#print axioms ShrincsGolfCandidate.W3.Asm.procCheckZeroWords_spec
