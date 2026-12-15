-- PiHiker. Incorporates @yukonautominer's 5,301-byte verifier and
-- the 661-byte signer data suffix from Layr-Labs/shrincs.golf #923
-- (df80167fec8f8269b748f4214737ff42aa03bbb7, Apache-2.0).
import ShrincsGolfCandidate.S2795.Machine.DivLimbs
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Bind2Codec

/-! # Compact `unpack_sig` (89 words) and proof of `UnpackSpec` -/

section -- UnpackBase
/-! # Lane U: bounded runs, loops, the frame of `unpack_sig`, and its R3 calls -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Bounded runs -/

/-- `verify` runs from `s` to `t` in at most `n` steps and `n` cycles. -/
def Go (n : Nat) (s t : MachineState) : Prop := ∃ k c, k ≤ n ∧ c ≤ n ∧ Steps verifyImage s k c t

theorem Go.refl (s : MachineState) : Go 0 s s := ⟨0, 0, le_rfl, le_rfl, Steps.refl _⟩
theorem Go.trans {a b : Nat} {s t u : MachineState} (h : Go a s t) (h' : Go b t u) : Go (a + b) s u := by
  obtain ⟨k, c, h1, h2, h3⟩ := h
  obtain ⟨k', c', h1', h2', h3'⟩ := h'
  exact ⟨k + k', c + c', by omega, by omega, h3.trans h3'⟩
theorem Go.mono {a b : Nat} {s t : MachineState} (h : Go a s t) (hab : a ≤ b) : Go b s t := by
  obtain ⟨k, c, h1, h2, h3⟩ := h
  exact ⟨k, c, by omega, by omega, h3⟩

/-- A loop of `n` rounds of cost at most `a`. -/
theorem Go.loop {I : Nat → MachineState → Prop} {n a : Nat} (hstep : ∀ i < n, ∀ s, I i s → ∃ t, Go a s t ∧ I (i + 1) t) {s : MachineState} (h0 : I 0 s) :
    ∃ t, Go (n * a) s t ∧ I n t := by
  have : ∀ m ≤ n, ∃ t, Go (m * a) s t ∧ I m t := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨s, (Go.refl s).mono (by omega), h0⟩
    | succ m ih =>
      intro hm
      obtain ⟨t, h1, h2⟩ := ih (by omega)
      obtain ⟨u, h3, h4⟩ := hstep m (by omega) t h2
      exact ⟨u, (h1.trans h3).mono (by rw [Nat.succ_mul]), h4⟩
  exact this n le_rfl

/-- Address of instruction `k` of `unpack_sig` (0-indexed, len 80 at `0x1100`). -/
abbrev PU (k : Nat) : Word := BitVec.ofNat 64 (0x1100 + 4 * k)
abbrev ucut (k len : Nat) : List (BitVec 32) := (CODE_unpack_sig.drop k).take len

theorem codeU (k len : Nat) (h : k + len ≤ 80) : CodeAt verifyImage (PU k) (ucut k len) := by
  have hlen : CODE_unpack_sig.length = 80 := by decide +kernel
  have h1 := CodeAt.sub codeAt_VF_unpack_sig k len (by omega)
  have h2 : VF_PC_unpack_sig + BitVec.ofNat 64 (4 * k) = PU k := by
    rw [show VF_PC_unpack_sig = BitVec.ofNat 64 0x1100 from rfl, bv_ofNat_add]
  rwa [h2] at h1

theorem go_sym {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg (ucut k len) (PU k) fuel = some r)
    (n : Nat) (h : k + len ≤ 80) (hn : r.steps ≤ n ∧ r.cycles ≤ n) (s : MachineState) (hpc : s.pc = PU k) (hobl : r.obligs s) : Go n s (r.toState s) :=
  ⟨_, _, hn.1, hn.2, symRun_sound hrun (codeU k len h) s hpc hobl⟩

/-! ### Words -/

theorem onat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  · rintro rfl; rfl

theorem onat_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem valid8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true := accessValid_of_align8 h8 hhi

/-- Glue a low part and a shifted high part. -/
theorem or_glue {a b k : Nat} (ha : a < 2 ^ k) (hk : k < 64) : BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< k = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha' : a < 2 ^ 64 := lt_trans ha (Nat.pow_lt_pow_right (by decide) hk)
  have h1 := nat_lor_eq_add_of_shift (b := b) ha
  have h2 : (BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (b * 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [h2, ← BitVec.ofNat_or, ← h1, Nat.shiftLeft_eq]

/-! ### The frame -/

/-- Work memory that `unpack_sig` writes, without its stack. -/
def wrk : List (Nat × Nat) := [(0x1060, 0x1070), (0x1090, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0)]

/-- What stays true from the prologue to the epilogue: signature, radices, slot 0 of the frame (never written), frame. -/
structure Fr (s0 : MachineState) (sp : Nat) (sig : Sig) (t : MachineState) : Prop where
  raw : readBuffer t 80 S_BYTES = sig
  ro : ∀ k < 17, t.getMem (BitVec.ofNat 64 (RO_HEAD + 8 * k)) = BitVec.ofNat 64 (smallRad.getD k 0)
  spv : t.getReg .x2 = BitVec.ofNat 64 sp
  ra : t.getMem (BitVec.ofNat 64 sp) = s0.getMem (BitVec.ofNat 64 sp)
  gp : t.getReg .x3 = 0x1000#64
  tp : t.getReg .x4 = 0x1000000#64
  mem : MemEqOutside (wrk ++ [(sp - 80, sp)]) s0 t

theorem Fr.next {s0 t u : MachineState} {sp : Nat} {sig : Sig} (h : Fr s0 sp sig t) (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {clob : List Reg}
    (hr : RegsPreserved clob t u) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob)) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, (0x1060 ≤ r.1 ∧ r.2 ≤ 0x1070 ∨ 0x1090 ≤ r.1 ∧ r.2 ≤ 0x10e0) ∨ 0x1800 ≤ r.1 ∧ r.2 ≤ 0x1fc8 ∨ 0x2000 ≤ r.1 ∧ r.2 ≤ 0x30a0) : Fr s0 sp sig u where
  raw := by
    rw [← h.raw]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u 80 S_BYTES b hb, readBuffer_getLsbD t 80 S_BYTES b hb]
    unfold MachineState.getByte
    have hb' : b < 8 * 2755 := hb
    rw [hm _ fun r hr => by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      have := hrs r hr; omega]
  ro k hk := by
    rw [← h.ro k hk]
    refine hm _ fun r hr => ?_
    have := hrs r hr
    rw [bv_ofNat_toNat_of_lt (by unfold RO_HEAD; omega)]
    unfold RO_HEAD; omega
  spv := (hr _ hc.1).trans h.spv
  ra := by
    rw [← h.ra]
    refine hm _ fun r hr => ?_
    have := hrs r hr
    rw [bv_ofNat_toNat_of_lt hsp.2]; omega
  gp := (hr _ hc.2.1).trans h.gp
  tp := (hr _ hc.2.2).trans h.tp
  mem a ha := by
    rw [← h.mem a ha]
    refine hm a fun r hr => ?_
    have := hrs r hr
    have h1a := ha (0x1060, 0x1070) (by simp [wrk])
    have h1b := ha (0x1090, 0x10e0) (by simp [wrk])
    have h2 := ha (0x1800, 0x1fc8) (by simp [wrk])
    have h3 := ha (0x2000, 0x30a0) (by simp [wrk])
    omega

/-! ### Bytes of the signature -/

theorem rb_num {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) (j n : Nat) (hj : j + n ≤ 2755) :
    (readBuffer t (80 + j) n).toNat = sig.toNat / 2 ^ (8 * j) % 2 ^ (8 * n) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat]
  by_cases hi : i < 8 * n
  · rw [← h, readBuffer_getLsbD t (80 + j) n i hi, readBuffer_getLsbD t 80 S_BYTES (i + 8 * j) (by show _ < 8 * 2755; omega), decide_eq_true hi, Bool.true_and,
      show 80 + (i + 8 * j) / 8 = 80 + j + i / 8 by omega, show (i + 8 * j) % 8 = i % 8 by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false hi, Bool.false_and]

/-- `n` bytes of the signature from byte `j` on. -/
def byt (sig : Sig) (j n : Nat) : Nat := sig.toNat / 2 ^ (8 * j) % 2 ^ (8 * n)
theorem byt_lt (sig : Sig) (j n : Nat) : byt sig j n < 2 ^ (8 * n) := Nat.mod_lt _ (by positivity)

/-! ### R3 `load_le_bytes` (11 words: `+0 = load8`, `+4 = load_le`, advances `x8`) -/

private def r3Llb0    : List (BitVec 32) := CODE_load_le_bytesV.take 1
private def r3LlbInit : List (BitVec 32) := (CODE_load_le_bytesV.drop 1).take 3
private def r3LlbBody : List (BitVec 32) := (CODE_load_le_bytesV.drop 5).take 5

shrincs_block r3Llb0Sym    := symRun {} r3Llb0    0x1000#64 4
shrincs_block r3LlbInitSym := symRun {} r3LlbInit 0x1000#64 6
shrincs_block r3LlbBodySym := symRun {} r3LlbBody 0x1000#64 8

def llbR3Clob : List Reg := [.x6, .x7, .x8, .x10, .x28]
def load8R3Clob : List Reg := [.x6, .x7, .x8, .x10, .x11, .x28]

private theorem r3_byte_zeroExtend (b : BitVec 8) : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem r3_or_byte_shift {acc : Nat} {b : BitVec 8} {k : Nat} (hacc : acc < 2 ^ (8 * k)) (hk : k < 8) :
    BitVec.ofNat 64 acc ||| (b.zeroExtend 64 <<< (8 * k)) = BitVec.ofNat 64 (acc + b.toNat * 2 ^ (8 * k)) := by
  rw [r3_byte_zeroExtend]
  have hlt : b.toNat * 2 ^ (8 * k) < 2 ^ 64 := by
    have h1 : b.toNat * 2 ^ (8 * k) < 2 ^ 8 * 2 ^ (8 * k) := Nat.mul_lt_mul_of_pos_right b.isLt (Nat.pow_pos (by decide))
    have h2 : (2 : Nat) ^ 8 * 2 ^ (8 * k) ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  exact bv_or_shift_eq_add hacc (by omega) hlt

private theorem r3_sum_lt (s : MachineState) (base n : Nat) :
    ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hb : (s.getByte (BitVec.ofNat 64 (base + k))).toNat ≤ 2 ^ 8 - 1 := Nat.le_pred_of_lt (BitVec.isLt _)
    have hmul : (s.getByte (BitVec.ofNat 64 (base + k))).toNat * 2 ^ (8 * k) ≤ (2 ^ 8 - 1) * 2 ^ (8 * k) := Nat.mul_le_mul_right _ hb
    have hpow : (2 : Nat) ^ (8 * (k + 1)) = 2 ^ 8 * 2 ^ (8 * k) := by rw [← pow_add]; congr 1; omega
    have hsub : (2 ^ 8 - 1) * 2 ^ (8 * k) + 1 * 2 ^ (8 * k) = 2 ^ 8 * 2 ^ (8 * k) := by rw [← Nat.add_mul]; rfl
    rw [Nat.one_mul] at hsub; omega

private theorem r3_readBuffer_eq_sum (s : MachineState) (ptr0 n : Nat) (hn8 : n ≤ 8) :
    BitVec.ofNat 64 (∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) =
      BitVec.ofNat 64 (readBuffer s ptr0 n).toNat := by
  have hlt := r3_sum_lt s ptr0 n
  have h2 : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (lt_of_lt_of_le (readBuffer s ptr0 n).isLt h2)]
  apply Nat.eq_of_testBit_eq; intro b
  rw [BitVec.testBit_toNat]
  by_cases hb : b < 8 * n
  · rw [readBuffer_getLsbD s ptr0 n b hb]
    have key : ∀ m ≤ n, ∀ b < 8 * m,
        (∑ i ∈ Finset.range m, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)).testBit b =
          (s.getByte (BitVec.ofNat 64 (ptr0 + b / 8))).getLsbD (b % 8) := by
      intro m
      induction m with
      | zero => intro _ b hb'; omega
      | succ k ih =>
        intro hk b hb'
        rw [Finset.sum_range_succ, Nat.add_comm, Nat.mul_comm,
            Nat.two_pow_add_eq_or_of_lt (r3_sum_lt s ptr0 k), Nat.testBit_or, Nat.testBit_two_pow_mul]
        by_cases hlt8 : b < 8 * k
        · rw [decide_eq_false (by omega), Bool.false_and, Bool.false_or]
          exact ih (by omega) b hlt8
        · have hd : b / 8 = k := by omega
          have hm : b - 8 * k = b % 8 := by omega
          rw [decide_eq_true (by omega), Bool.true_and, hd, hm,
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (r3_sum_lt s ptr0 k) (Nat.pow_le_pow_right (by decide) (by omega))),
              Bool.or_false, BitVec.testBit_toNat]
    exact key n le_rfl b hb
  · rw [BitVec.getLsbD_of_ge _ _ (by omega),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem r3_llb_loop {img : Image} {readerPC : Word}
    (code : CodeAt img readerPC CODE_load_le_bytesV) (ptr0 n : Nat) (hn8 : n ≤ 8) (hmem : ptr0 + n ≤ 0x1000000) :
    ∀ (rem k : Nat), k + (rem + 1) = n → ∀ s : MachineState,
      s.pc = readerPC + BitVec.ofNat 64 (4 * 4) →
      s.getReg .x10 = BitVec.ofNat 64 (∑ i ∈ Finset.range k, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) →
      s.getReg .x6 = BitVec.ofNat 64 (8 * k) →
      s.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) →
      s.getReg .x8 = BitVec.ofNat 64 (ptr0 + k) →
      ∃ t : MachineState,
        Steps img s (6 * (rem + 1)) (6 * (rem + 1)) t ∧
        t.pc = readerPC + BitVec.ofNat 64 (4 * 10) ∧
        t.getReg .x10 = BitVec.ofNat 64 (∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) ∧
        t.getReg .x8 = BitVec.ofNat 64 (ptr0 + n) ∧
        RegsPreserved llbR3Clob s t ∧
        ∀ a, t.getMem a = s.getMem a := by
  intro rem
  induction rem with
  | zero =>
    intro k hkn s hpc hx10 hx6 hx7 hx8
    have hf : fetch img s = some (.base (.LBU .x28 .x8 0#12)) := by
      rw [CodeAt.fetch_at code 4 0x00044e03#32 rfl s hpc]; rfl
    have haddr : s.getReg .x8 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by rw [hx8]; simp [signExtend12]
    have hval : accessValid (s.getReg .x8 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf hval
    set u1 := (s.setReg .x28 ((s.getByte (s.getReg .x8 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = readerPC + BitVec.ofNat 64 (4 * 5) := by change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hstB := symRun_reloc r3LlbBodySym rfl (CodeAt.sub code 5 5 (by decide)) u1 hu1pc (by simp [Result.obligs, r3LlbBodySym.res, Oblig.all])
    set u2 := r3LlbBodySym.res.st.toState u1 _ with hu2
    have hr1 : RegsPreserved llbR3Clob s u1 := fun r hr => by
      have hne : Reg.x28 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hr2 : RegsPreserved llbR3Clob u1 u2 := SymState.regsPreserved rfl u1 _
    have hm1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have u1_10 : u1.getReg .x10 = s.getReg .x10 := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have u1_6 : u1.getReg .x6 = BitVec.ofNat 64 (8 * k) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx7]
    have u1_8 : u1.getReg .x8 = BitVec.ofNat 64 (ptr0 + k) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx8]
    have u1_28 : u1.getReg .x28 = (s.getByte (BitVec.ofNat 64 (ptr0 + k))).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hultF : (BitVec.ofNat 64 (ptr0 + n)).ult (BitVec.ofNat 64 (ptr0 + n)) = false := by simp [BitVec.ult]
    have hsh : (BitVec.ofNat 64 (8 * k)).toNat % 64 = 8 * k := by rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨u2, Steps.of_eq (hstLbu.trans hstB) (by simp [r3LlbBodySym.res]) (by simp [r3LlbBodySym.res]), ?_, ?_, ?_,
      hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => by rw [SymState.memEq_of_nil rfl, hm1]⟩
    · simp only [hu2, SymState.toState_pc, r3LlbBodySym.res, E.eval, BinOp.eval, CmpOp.eval, u1_8, u1_7, hadd1, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off _ _ _ _ rfl
    · simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, BinOp.eval, u1_10, u1_6, u1_28, hx10, hsh]
      rw [show n = k + 1 by omega, Finset.sum_range_succ]
      exact r3_or_byte_shift (r3_sum_lt s ptr0 k) (by omega)
    · simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, BinOp.eval, u1_8, hadd1]
  | succ r ih =>
    intro k hkn s hpc hx10 hx6 hx7 hx8
    have hf : fetch img s = some (.base (.LBU .x28 .x8 0#12)) := by
      rw [CodeAt.fetch_at code 4 0x00044e03#32 rfl s hpc]; rfl
    have haddr : s.getReg .x8 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by rw [hx8]; simp [signExtend12]
    have hval : accessValid (s.getReg .x8 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf hval
    set u1 := (s.setReg .x28 ((s.getByte (s.getReg .x8 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = readerPC + BitVec.ofNat 64 (4 * 5) := by change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hstB := symRun_reloc r3LlbBodySym rfl (CodeAt.sub code 5 5 (by decide)) u1 hu1pc (by simp [Result.obligs, r3LlbBodySym.res, Oblig.all])
    set u2 := r3LlbBodySym.res.st.toState u1 _ with hu2
    have hr1 : RegsPreserved llbR3Clob s u1 := fun r hr => by
      have hne : Reg.x28 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hr2 : RegsPreserved llbR3Clob u1 u2 := SymState.regsPreserved rfl u1 _
    have hm1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hm2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil rfl, hm1]
    have hbyte2 : ∀ a, u2.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hm2]
    have u1_10 : u1.getReg .x10 = s.getReg .x10 := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have u1_6 : u1.getReg .x6 = BitVec.ofNat 64 (8 * k) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx7]
    have u1_8 : u1.getReg .x8 = BitVec.ofNat 64 (ptr0 + k) := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx8]
    have u1_28 : u1.getReg .x28 = (s.getByte (BitVec.ofNat 64 (ptr0 + k))).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hultT : (BitVec.ofNat 64 (ptr0 + (k + 1))).ult (BitVec.ofNat 64 (ptr0 + n)) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ptr0 + (k + 1) < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : ptr0 + n < 2 ^ 64), decide_eq_true (by omega)]
    have hsh : (BitVec.ofNat 64 (8 * k)).toNat % 64 = 8 * k := by rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hu2pc : u2.pc = readerPC + BitVec.ofNat 64 (4 * 4) := by
      simp only [hu2, SymState.toState_pc, r3LlbBodySym.res, E.eval, BinOp.eval, CmpOp.eval, u1_8, u1_7, hadd1, hultT, ↓reduceIte]
      exact bv_reloc_off _ _ _ _ rfl
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 (∑ i ∈ Finset.range (k + 1), (u2.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) := by
      simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, BinOp.eval, u1_10, u1_6, u1_28, hx10, hsh, hbyte2]
      rw [Finset.sum_range_succ]; exact r3_or_byte_shift (r3_sum_lt s ptr0 k) (by omega)
    have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (8 * (k + 1)) := by
      simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, BinOp.eval, u1_6,
          show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) := by
      simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, u1_7]
    have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by
      simp only [hu2, SymState.toState_getReg, r3LlbBodySym.res, RegFile.get, E.eval, BinOp.eval, u1_8, hadd1]
    obtain ⟨t, hstR, htpc, ht10, ht8, hregR, hmemR⟩ := ih (k + 1) (by omega) u2 hu2pc hu2_10 hu2_6 hu2_7 hu2_8
    refine ⟨t, Steps.of_eq ((hstLbu.trans hstB).trans hstR) (by simp [r3LlbBodySym.res]; omega) (by simp [r3LlbBodySym.res]; omega),
      htpc, by simpa only [hbyte2] using ht10, ht8,
      (hr1.trans hr2 (fun _ h => h) (fun _ h => h)).trans hregR (fun _ h => h) (fun _ h => h),
      fun a => (hmemR a).trans (hm2 a)⟩

/-- A bounded run of the shared little-endian reader in either verifier image. -/
abbrev RowRead (img : Image) (n : Nat) (s t : MachineState) : Prop :=
  ∃ k c, k ≤ n ∧ c ≤ n ∧ Steps img s k c t

theorem call_llb_at {img : Image} {readerPC : Word}
    (code : CodeAt img readerPC CODE_load_le_bytesV) (s : MachineState) (hpc : s.pc = readerPC + 4#64) (sig : Sig) (hraw : readBuffer s 80 S_BYTES = sig) (p n : Nat)
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hj : 80 ≤ p ∧ p + n ≤ 2835) (h8 : s.getReg .x8 = BitVec.ofNat 64 p) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t, RowRead img (4 + 6 * n) s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) n) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + n) ∧
      RegsPreserved llbR3Clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨rem, rfl⟩ : ∃ rem, n = rem + 1 := ⟨n - 1, by omega⟩
  have hstI := symRun_reloc r3LlbInitSym rfl (CodeAt.sub code 1 3 (by decide)) s hpc (by simp [Result.obligs, r3LlbInitSym.res, Oblig.all])
  set u := r3LlbInitSym.res.st.toState s _ with hu
  have hupc : u.pc = readerPC + BitVec.ofNat 64 (4 * 4) := by
    simp only [hu, SymState.toState_pc, r3LlbInitSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have hrI : RegsPreserved llbR3Clob s u := SymState.regsPreserved rfl s _
  have hmI : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu7 : u.getReg .x7 = BitVec.ofNat 64 (p + (rem + 1)) := by
    simp only [hu, SymState.toState_getReg, r3LlbInitSym.res, RegFile.get, E.eval, BinOp.eval, h8, h11, bv_ofNat_add]
  obtain ⟨v, hstL, hvpc, hv10, hv8, hrL, hmL⟩ := r3_llb_loop code p (rem + 1) hn8 (by omega) rem 0 (by omega) u hupc
    (by simp [hu, r3LlbInitSym.res, RegFile.get, E.eval]) (by simp [hu, r3LlbInitSym.res, RegFile.get, E.eval])
    hu7 (by simp [hu, r3LlbInitSym.res, RegFile.get, E.eval, h8])
  have hret := Steps.of_ret code 10 rfl v hvpc
  have hall : RegsPreserved llbR3Clob s v := hrI.trans hrL (fun _ h => h) (fun _ h => h)
  have hbytes : ∀ a, u.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmI]
  refine ⟨_, ⟨_, _, by simp [r3LlbInitSym.res], by simp [r3LlbInitSym.res], (hstI.trans hstL).trans hret⟩,
    by change v.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)], ?_, hv8,
    fun r hr => (MachineState.getReg_setPC ..).trans (hall r hr),
    fun a => (MachineState.getMem_setPC ..).trans ((hmL a).trans (hmI a))⟩
  rw [MachineState.getReg_setPC, hv10]
  simp only [hbytes]
  rw [r3_readBuffer_eq_sum s p (rem + 1) hn8, byt, ← rb_num hraw (p - 80) (rem + 1) (by omega), show 80 + (p - 80) = p by omega]

theorem call_load8_at {img : Image} {readerPC : Word}
    (code : CodeAt img readerPC CODE_load_le_bytesV) (s : MachineState) (hpc : s.pc = readerPC) (sig : Sig) (hraw : readBuffer s 80 S_BYTES = sig) (p : Nat)
    (hj : 80 ≤ p ∧ p + 8 ≤ 2835) (h8 : s.getReg .x8 = BitVec.ofNat 64 p) :
    ∃ t, RowRead img 53 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) 8) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + 8) ∧
      RegsPreserved load8R3Clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hst0 := symRun_reloc r3Llb0Sym rfl (by simpa [r3Llb0] using CodeAt.sub code 0 1 (by decide)) s hpc (by simp [Result.obligs, r3Llb0Sym.res, Oblig.all])
  set u := r3Llb0Sym.res.st.toState s _ with hu
  have hupc : u.pc = readerPC + 4#64 := by
    simp only [hu, SymState.toState_pc, r3Llb0Sym.res, E.eval]; exact bv_reloc_eq _ _ _ rfl
  have hr0 : RegsPreserved [.x11] s u := SymState.regsPreserved rfl s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hrawU : readBuffer u 80 S_BYTES = sig := by
    rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]; unfold MachineState.getByte; rw [hm0]
  obtain ⟨t, gt, pt, t10, t8, rt, mt⟩ := call_llb_at code u hupc sig hrawU p 8 (by decide) (by decide) hj
    ((hr0 .x8 (by decide)).trans h8) (by simp [hu, r3Llb0Sym.res, RegFile.get, E.eval])
  obtain ⟨k, c, hk, hc, run⟩ := gt
  exact ⟨t, ⟨1 + k, 1 + c, by omega, by omega, hst0.trans run⟩,
    by rw [pt, hr0 .x1 (by decide)], t10, t8,
    hr0.trans rt (by decide) (by decide), fun a => (mt a).trans (hm0 a)⟩

theorem call_llb_r3 (s : MachineState) (hpc : s.pc = VF_PC_load_le_bytes + 4#64) (sig : Sig) (hraw : readBuffer s 80 S_BYTES = sig) (p n : Nat)
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hj : 80 ≤ p ∧ p + n ≤ 2835) (h8 : s.getReg .x8 = BitVec.ofNat 64 p) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t, Go (4 + 6 * n) s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) n) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + n) ∧
      RegsPreserved llbR3Clob s t ∧ ∀ a, t.getMem a = s.getMem a :=
  call_llb_at codeAt_VF_load_le_bytes s hpc sig hraw p n hn1 hn8 hj h8 h11

theorem call_load8_r3 (s : MachineState) (hpc : s.pc = VF_PC_load_le_bytes) (sig : Sig) (hraw : readBuffer s 80 S_BYTES = sig) (p : Nat)
    (hj : 80 ≤ p ∧ p + 8 ≤ 2835) (h8 : s.getReg .x8 = BitVec.ofNat 64 p) :
    ∃ t, Go 53 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) 8) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + 8) ∧
      RegsPreserved load8R3Clob s t ∧ ∀ a, t.getMem a = s.getMem a :=
  call_load8_at codeAt_VF_load_le_bytes s hpc sig hraw p hj h8

/-! ### R3 `divmod_limbs32` (12 words, one entry for fixed width and one for decreasing widths)

The limb cursor has bias 0x800. Its inclusive lower bound x19 is 0x2000.
Digit i remains at 0x1a00 + 8*i, so digit offsets from x19 include −0x600. -/

abbrev ADDR_SMALL_LIMBS : Word := 0x1800#64

abbrev r3DmlClob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]

abbrev ADDR_DML_END : Word := 0x2000#64

private theorem dml_bias (i : Nat) (hi : i < 40) :
    ADDR_DML_END + BitVec.ofNat 64 (8 * i) + 18446744073709549568#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, show ADDR_DML_END.toNat = 0x2000 from rfl,
    show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega),
    show (18446744073709549568#64 : Word).toNat = 18446744073709549568 from rfl]
  omega

private def r3DmlInit : List (BitVec 32) := (CODE_divmod_limbs32V.drop 1).take 2
private def r3DmlLoop : List (BitVec 32) := (CODE_divmod_limbs32V.drop 3).take 8

shrincs_block r3DmlInitSym := symRun {} r3DmlInit 0x1000#64 8
shrincs_block r3DmlLoopSym := symRun {} r3DmlLoop 0x1000#64 12

private theorem r3_dml_loop (N D : Nat) (hD0 : 0 < D) (hD32 : D < 2 ^ 32) :
    ∀ (i : Nat), i < 40 → ∀ s : MachineState,
      s.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x5 = ADDR_DML_END + BitVec.ofNat 64 (8 * i) →
      s.getReg .x19 = ADDR_DML_END →
      s.getReg .x7 = BitVec.ofNat 64 ((N / 2 ^ (32 * (i + 1))) % D) →
      s.getReg .x10 = BitVec.ofNat 64 D →
      (∀ j ≤ i, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 ((N / 2 ^ (32 * j)) % 2 ^ 32)) →
      (∀ j, i < j → j < 40 → s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32)) →
      ∃ t : MachineState,
        Steps verifyImage s (8 * (i + 1)) (14 * (i + 1)) t ∧
        t.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 11) ∧
        t.getReg .x7 = BitVec.ofNat 64 (N % D) ∧
        (∀ j < 40, t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32)) ∧
        RegsPreserved r3DmlClob s t ∧
        MemEqOutside [(0x1800, 0x1800 + 8 * (i + 1))] s t := by
  intro i
  induction i with
  | zero =>
    intro _hi s hpc hx5 hx19 hx7 hx10 hlo hhi
    have haddr0 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 0) = ADDR_SMALL_LIMBS := by simp [BitVec.add_zero]
    have hx5z : s.getReg .x5 = ADDR_DML_END := by
      rw [hx5, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    have hb0 : ADDR_DML_END + 18446744073709549568#64 = ADDR_SMALL_LIMBS := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show ADDR_DML_END.toNat = 0x2000 from rfl, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl,
        show (18446744073709549568#64 : Word).toNat = 18446744073709549568 from rfl] <;> omega
    have hlimbs_toNat : ADDR_SMALL_LIMBS.toNat = 0x1800 := rfl
    have hstL := symRun_reloc r3DmlLoopSym rfl (CodeAt.sub codeAt_VF_divmod_limbs32 3 8 (by decide)) s hpc (by
      simp only [Result.obligs, r3DmlLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5z, hb0, and_true]
      exact accessValid_of_nat _ 8 (by rw [hlimbs_toNat]; unfold MEMORY_BYTES; omega) (by rw [hlimbs_toNat]; try omega))
    set t := r3DmlLoopSym.res.st.toState s _ with ht
    have hregL : RegsPreserved r3DmlClob s t := SymState.regsPreserved (by decide) s _
    have hlimb0 : s.getMem ADDR_SMALL_LIMBS = BitVec.ofNat 64 (N % 2 ^ 32) := by simpa [haddr0] using hlo 0 le_rfl
    have hrem : (N / 2 ^ 32) % D < D := Nat.mod_lt _ hD0
    have hcur_eq : (BitVec.ofNat 64 ((N / 2 ^ 32) % D) <<< 32) ||| BitVec.ofNat 64 (N % 2 ^ 32) =
        BitVec.ofNat 64 (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) := by
      rw [BitVec.or_comm]
      have h1 := bv_or_shift_eq_add (a := N % 2 ^ 32) (b := (N / 2 ^ 32) % D) (k := 32) (Nat.mod_lt _ (by decide)) (by decide)
        (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_trans hrem hD32) (by positivity)) (by decide))
      simpa [Nat.add_comm] using h1
    have hcur_lt64 : ((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32 < 2 ^ 64 := by
      have h1 : ((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32 < D * 2 ^ 32 := by
        have hle : ((N / 2 ^ 32) % D) + 1 ≤ D := hrem
        have hlt : N % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        nlinarith
      exact lt_trans h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hD32 (by positivity)) (by decide))
    have hN_split : N = ((N / 2 ^ 32) / D * 2 ^ 32) * D + (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) := by
      have h1 := Nat.div_add_mod N (2 ^ 32); have h2 := Nat.div_add_mod (N / 2 ^ 32) D; nlinarith
    have hdiv0 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D = (N / D) % 2 ^ 32 := by
      have hq : N / D = (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D + (N / 2 ^ 32) / D * 2 ^ 32 := by
        conv_lhs => rw [hN_split, Nat.add_comm]; rw [Nat.add_mul_div_right _ _ hD0]
      have hlt32 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) / D < 2 ^ 32 := by
        apply (Nat.div_lt_iff_lt_mul hD0).mpr
        have hle : ((N / 2 ^ 32) % D) + 1 ≤ D := hrem
        have hlt : N % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        nlinarith
      rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]
    have hrem0 : (((N / 2 ^ 32) % D) * 2 ^ 32 + N % 2 ^ 32) % D = N % D := by
      conv_rhs => rw [hN_split, Nat.add_comm]; rw [Nat.add_mul_mod_self_right]
    have hmem_out : MemEqOutside [(0x1800, 0x1808)] s t := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [ht, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [r3DmlLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx5z, hb0] at h1
        change a.toNat = 0x1800 at h1; omega)]
    have hkey : ∀ bias addr : Word, s.getReg .x5 = bias → bias + 18446744073709549568#64 = addr →
        s.getMem addr = BitVec.ofNat 64 (N % 2 ^ 32) →
        t.getMem addr = BitVec.ofNat 64 ((N / D) % 2 ^ 32) := by
      intro bias addr hb ha hl
      simp only [ht, SymState.toState_getMem, r3DmlLoopSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hb, ha, hx7, hx10, hl, show (32#64 : Word).toNat % 64 = 32 from rfl,
        ↓reduceIte, hcur_eq, rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hdiv0]
    refine ⟨t, Steps.of_eq hstL (by decide) (by decide),
      by simp only [ht, SymState.toState_pc, r3DmlLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5z, hx19]
         have hlt0 : (!BitVec.ult (ADDR_DML_END + 18446744073709551608#64) ADDR_DML_END) = false := by
           have ha : (ADDR_DML_END + 18446744073709551608#64).toNat = 0x1ff8 := by
             rw [BitVec.toNat_add, show ADDR_DML_END.toNat = 0x2000 from rfl,
               show (18446744073709551608#64 : Word).toNat = 18446744073709551608 from rfl] <;> omega
           simp only [BitVec.ult, ha, show ADDR_DML_END.toNat = 0x2000 from rfl]; decide
         rw [hlt0]
         simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off _ _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, r3DmlLoopSym.res, RegFile.get, E.eval, BinOp.eval,
           hx5z, hb0, hx7, hx10, hlimb0, show (32#64 : Word).toNat % 64 = 32 from rfl,
           show 32 * (0 + 1) = 32 from rfl, hcur_eq, rv64_remu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hrem0],
      fun j hj => by
        by_cases hj0 : j = 0
        · subst hj0
          have h := hkey _ _ hx5 (dml_bias 0 (by omega)) (by rw [hlo 0 le_rfl]; simp)
          rw [h]; simp
        · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)).toNat = 0x1800 + 8 * j := by
            rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_out _ (by intro r hr; simp at hr; subst hr; omega)]; exact hhi j (by omega) hj,
      hregL, hmem_out⟩
  | succ i ih =>
    intro _hi s hpc hx5 hx19 hx7 hx10 hlo hhi
    set addrI := ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) with haddrI
    have haddrI_toNat : addrI.toNat = 0x1800 + 8 * (i + 1) := by
      rw [haddrI, BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    set biasI := ADDR_DML_END + BitVec.ofNat 64 (8 * (i + 1)) with hbiasI
    have hbI : biasI + 18446744073709549568#64 = addrI := by rw [hbiasI, haddrI]; exact dml_bias _ (by omega)
    have hbiasI_toNat : biasI.toNat = 0x2000 + 8 * (i + 1) := by
      rw [hbiasI, BitVec.toNat_add, show ADDR_DML_END.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hstL := symRun_reloc r3DmlLoopSym rfl (CodeAt.sub codeAt_VF_divmod_limbs32 3 8 (by decide)) s hpc (by
      simp only [Result.obligs, r3DmlLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5, hbI, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddrI_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddrI_toNat]; omega))
    set u := r3DmlLoopSym.res.st.toState s _ with hu
    have hregL : RegsPreserved r3DmlClob s u := SymState.regsPreserved (by decide) s _
    have hdec : biasI + 18446744073709551608#64 = ADDR_DML_END + BitVec.ofNat 64 (8 * i) := by
      rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
          bv_add_neg_imm (by rw [hbiasI_toNat]; omega), hbiasI_toNat]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show ADDR_DML_END.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hgeu : (!BitVec.ult (ADDR_DML_END + BitVec.ofNat 64 (8 * i)) ADDR_DML_END) = true := by
      have ha : (ADDR_DML_END + BitVec.ofNat 64 (8 * i)).toNat = 0x2000 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_DML_END.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      simp only [BitVec.ult, ha, show ADDR_DML_END.toNat = 0x2000 from rfl, decide_eq_false (by omega : ¬(0x2000 + 8 * i < 0x2000)), Bool.not_false]
    have hM_def : N / 2 ^ (32 * (i + 1)) = (N / 2 ^ (32 * (i + 2))) * 2 ^ 32 + (N / 2 ^ (32 * (i + 1))) % 2 ^ 32 := by
      have h1 := Nat.div_add_mod (N / 2 ^ (32 * (i + 1))) (2 ^ 32)
      rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * (i + 1) + 32 = 32 * (i + 2) by omega] at h1; linarith
    set M := N / 2 ^ (32 * (i + 1))
    set Mhi := N / 2 ^ (32 * (i + 2))
    have hrem : Mhi % D < D := Nat.mod_lt _ hD0
    have hlimbI : s.getMem addrI = BitVec.ofNat 64 (M % 2 ^ 32) := hlo (i + 1) le_rfl
    have hcur_eq : (BitVec.ofNat 64 (Mhi % D) <<< 32) ||| BitVec.ofNat 64 (M % 2 ^ 32) = BitVec.ofNat 64 ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) := by
      rw [BitVec.or_comm]
      have h1 := bv_or_shift_eq_add (a := M % 2 ^ 32) (b := Mhi % D) (k := 32) (Nat.mod_lt _ (by decide)) (by decide)
        (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_trans hrem hD32) (by positivity)) (by decide))
      simpa [Nat.add_comm] using h1
    have hcur_lt64 : (Mhi % D) * 2 ^ 32 + M % 2 ^ 32 < 2 ^ 64 := by
      have h1 : (Mhi % D) * 2 ^ 32 + M % 2 ^ 32 < D * 2 ^ 32 := by
        have hle : Mhi % D + 1 ≤ D := hrem; have hlt : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide); nlinarith
      exact lt_trans h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hD32 (by positivity)) (by decide))
    have hM_split : M = (Mhi / D * 2 ^ 32) * D + ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) := by
      have h2 := Nat.div_add_mod Mhi D; nlinarith
    have hdivI : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D = ((N / D) / 2 ^ (32 * (i + 1))) % 2 ^ 32 := by
      have hq : M / D = ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D + Mhi / D * 2 ^ 32 := by
        conv_lhs => rw [hM_split, Nat.add_comm]; rw [Nat.add_mul_div_right _ _ hD0]
      have hlt32 : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) / D < 2 ^ 32 := by
        apply (Nat.div_lt_iff_lt_mul hD0).mpr
        have hle : Mhi % D + 1 ≤ D := hrem; have hlt : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide); nlinarith
      have hcomm : M / D = (N / D) / 2 ^ (32 * (i + 1)) := by
        simp only [M, Nat.div_div_eq_div_mul]; rw [Nat.mul_comm]
      rw [← hcomm, hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]
    have hremI : ((Mhi % D) * 2 ^ 32 + M % 2 ^ 32) % D = M % D := by
      conv_rhs => rw [hM_split, Nat.add_comm]; rw [Nat.add_mul_mod_self_right]
    have hmem_u : ∀ a : Word, a ≠ addrI → u.getMem a = s.getMem a := fun a ha => by
      rw [hu, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [r3DmlLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; simpa only [Addr.eval, E.eval, BinOp.eval, hx5, hbI] using ha)]
    have hmem_addrI : u.getMem addrI = BitVec.ofNat 64 (((N / D) / 2 ^ (32 * (i + 1))) % 2 ^ 32) := by
      simp only [hu, SymState.toState_getMem, r3DmlLoopSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx5, hbI, hx7, hx10, hlimbI, show (32#64 : Word).toNat % 64 = 32 from rfl,
        ↓reduceIte, hcur_eq, rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hdivI]
    have hupc : u.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu, SymState.toState_pc, r3DmlLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx19, hdec, hgeu, ↓reduceIte]
      exact bv_reloc_off _ _ _ _ rfl
    have hu5 : u.getReg .x5 = ADDR_DML_END + BitVec.ofNat 64 (8 * i) := by
      simp only [hu, SymState.toState_getReg, r3DmlLoopSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hdec]
    have hu19 : u.getReg .x19 = ADDR_DML_END := by simp [hu, r3DmlLoopSym.res, RegFile.get, E.eval, hx19]
    have hu7 : u.getReg .x7 = BitVec.ofNat 64 (M % D) := by
      simp only [hu, SymState.toState_getReg, r3DmlLoopSym.res, RegFile.get, E.eval, BinOp.eval,
        hx5, hbI, hx7, hx10, hlimbI, show (32#64 : Word).toNat % 64 = 32 from rfl,
        hcur_eq, rv64_remu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hremI]
    have hu10 : u.getReg .x10 = BitVec.ofNat 64 D := by simp [hu, r3DmlLoopSym.res, RegFile.get, E.eval, hx10]
    have hne_j : ∀ j < 40, j ≠ i + 1 → ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j) ≠ addrI := fun j hj hne heq => by
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega), haddrI_toNat] at h1; omega
    obtain ⟨t, hstR, htpc, ht7, htmem, hregR, hmemR⟩ := ih (by omega) u hupc hu5 hu19 hu7 hu10
      (fun j hj => by rw [hmem_u _ (hne_j j (by omega) (by omega))]; exact hlo j (by omega))
      (fun j hj1 hj2 => by
        by_cases hj' : j = i + 1
        · subst hj'; exact hmem_addrI
        · rw [hmem_u _ (hne_j j hj2 hj')]; exact hhi j (by omega) hj2)
    refine ⟨t, Steps.of_eq (hstL.trans hstR) (by rw [show r3DmlLoopSym.res.steps = 8 from rfl]; omega)
      (by rw [show r3DmlLoopSym.res.cycles = 14 from rfl]; omega),
      htpc, ht7, htmem, hregL.trans hregR (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    have h0 := ha _ List.mem_cons_self
    rw [hmemR a (by intro r hr; simp at hr; subst hr; omega), hmem_u a (by intro heq; rw [heq, haddrI_toNat] at h0; omega)]

/-- Enter the long division at an already initialized most-significant limb.
The omitted limbs are zero before and after the division. -/
theorem dml_prefix (s : MachineState) (hpc : s.pc = VF_PC_divmod_limbs32 + 12#64)
    (N D i : Nat) (hD0 : 0 < D) (hD : D < 2 ^ 32) (hi : i < 40)
    (hN : N < 2 ^ (32 * (i + 1))) (hl : LimbsInMem s 40 N)
    (h5 : s.getReg .x5 = ADDR_DML_END + BitVec.ofNat 64 (8 * i))
    (h19 : s.getReg .x19 = ADDR_DML_END) (h7 : s.getReg .x7 = 0#64)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ t, Go (14 * (i + 1) + 1) s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x7 = BitVec.ofNat 64 (N % D) ∧ LimbsInMem t 40 (N / D) ∧
      RegsPreserved r3DmlClob s t ∧ MemEqOutside [(0x1800, 0x1940)] s t := by
  have hu7 : s.getReg .x7 = BitVec.ofNat 64 ((N / 2 ^ (32 * (i + 1))) % D) := by
    rw [h7, Nat.div_eq_of_lt hN, Nat.zero_mod]
  obtain ⟨v, hstL, hvpc, hv7, hvmem, hrL, hmL⟩ := r3_dml_loop N D hD0 hD i hi s hpc h5 h19 hu7 h10
    (fun j hj => hl.2 j (by omega)) (fun j hj hj40 => by
      have hj' : 2 ^ (32 * (i + 1)) ≤ 2 ^ (32 * j) := Nat.pow_le_pow_right (by decide) (by omega)
      have hn : N < 2 ^ (32 * j) := lt_of_lt_of_le hN hj'
      rw [hl.2 j hj40, Nat.div_eq_of_lt hn,
        Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self N D) hn)])
  have hret := Steps.of_ret codeAt_VF_divmod_limbs32 11 rfl v hvpc
  refine ⟨_, ⟨8 * (i + 1) + 1, 14 * (i + 1) + 1, by omega, le_rfl, hstL.trans hret⟩,
    by change v.getReg .x1 &&& ~~~1#64 = _; rw [hrL .x1 (by decide)],
    (MachineState.getReg_setPC ..).trans hv7,
    ⟨lt_of_le_of_lt (Nat.div_le_self N D) hl.1, fun j hj => by rw [MachineState.getMem_setPC]; exact hvmem j hj⟩,
    fun r hr => (MachineState.getReg_setPC ..).trans (hrL r hr),
    fun a ha => by
      rw [MachineState.getMem_setPC, hmL a]
      intro r hr
      have h := ha (0x1800, 0x1940) (by simp)
      simp only [List.mem_singleton] at hr
      subst r
      omega⟩

/-- The selected divisor is in x10. The header enters after the decrement
and processes the whole accumulator using the limb loader's original x18. -/
theorem call_dml_r3 (s : MachineState) (hpc : s.pc = VF_PC_divmod_limbs32 + 4#64)
    (N D : Nat) (hD0 : 0 < D) (hD : D < 2 ^ 32) (hl : LimbsInMem s 40 N)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 D)
    (h18 : s.getReg .x18 = 0x2138#64) (h19 : s.getReg .x19 = 0x2000#64) :
    ∃ t, Go 563 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x7 = BitVec.ofNat 64 (N % D) ∧ LimbsInMem t 40 (N / D) ∧
      RegsPreserved r3DmlClob s t ∧ MemEqOutside [(0x1800, 0x1940)] s t := by
  have hstI := symRun_reloc r3DmlInitSym rfl (by simpa [r3DmlInit] using CodeAt.sub codeAt_VF_divmod_limbs32 1 2 (by decide)) s hpc (by simp [Result.obligs, r3DmlInitSym.res, Oblig.all])
  set u := r3DmlInitSym.res.st.toState s _ with hu
  have hupc : u.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 3) := rfl
  have hrI : RegsPreserved r3DmlClob s u := SymState.regsPreserved rfl s _
  have hmI : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu5 : u.getReg .x5 = ADDR_DML_END + BitVec.ofNat 64 (8 * 39) := by
    simp only [hu, SymState.toState_getReg, r3DmlInitSym.res, RegFile.get, E.eval, BinOp.eval, h18]; rfl
  have hu19 : u.getReg .x19 = ADDR_DML_END := by
    simp only [hu, SymState.toState_getReg, r3DmlInitSym.res, RegFile.get, E.eval, BinOp.eval, h19]
  have hu7 : u.getReg .x7 = 0#64 := rfl
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 D := by
    simp only [hu, SymState.toState_getReg, r3DmlInitSym.res, RegFile.get, E.eval, h10]
  have huL : LimbsInMem u 40 N := ⟨hl.1, fun j hj => by rw [hmI]; exact hl.2 j hj⟩
  obtain ⟨v, g, hvpc, hv7, hvL, hvR, hvM⟩ := dml_prefix u hupc N D 39 hD0 hD (by decide)
    hl.1 huL hu5 hu19 hu7 hu10
  have gI : Go 2 s u := ⟨_, _, by decide, by decide, hstI⟩
  refine ⟨v, (gI.trans g).mono (by decide), ?_, hv7, hvL, hrI.trans hvR (by decide) (by decide), ?_⟩
  · rw [hvpc, hrI .x1 (by decide)]
  · intro a ha
    rw [hvM a ha, hmI]


theorem rowRecipeReaderAt : CodeAt verifyImage VF_PC_load_le_bytes CODE_load_le_bytesV := codeAt_VF_load_le_bytes

private def rowRecipeTailWords : List (BitVec 32) := (CODE_vf_read_pair.drop 4).take 5
shrincs_block rowRecipeTail := symRun {} rowRecipeTailWords 0x20ac#64 5

/-- The suffix joins the second little-endian value to the shifted spill
word and writes the result in the upper half of the destination row. -/
theorem rowRecipeTail_run (s : MachineState) (pc : s.pc = 0x20ac#64)
    (readOk : accessValid (s.getReg .x23) 8 = true)
    (storeOk : accessValid (s.getReg .x20 + 8#64) 8 = true) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = s.getReg .x25 &&& ~~~1#64 ∧
      t.getReg .x28 = s.getMem (s.getReg .x23) ∧
      t.getReg .x10 = s.getReg .x10 ||| (s.getMem (s.getReg .x23) <<< ((s.getReg .x26).toNat % 64)) ∧
      RegsPreserved [.x10, .x28, .x29] s t ∧ ∀ a, t.getMem a =
        if a = s.getReg .x20 + 8#64 then t.getReg .x10 else s.getMem a := by
  have atTail : CodeAt verifyImage 0x20ac#64 rowRecipeTailWords := by
    simpa [rowRecipeTailWords, VF_PC_vf_read_pair] using CodeAt.sub codeAt_VF_vf_read_pair 4 5 (by decide)
  have valid : rowRecipeTail.res.obligs s := by
    simp only [Result.obligs, rowRecipeTail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero]
    exact ⟨storeOk, readOk⟩
  let t := rowRecipeTail.res.toState s
  refine ⟨t, symRun_sound rowRecipeTail atTail s pc valid, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, ?_⟩
  · simp [t, Result.toState_getReg, rowRecipeTail.res, RegFile.get, E.eval, Addr.eval]
  · simp [t, Result.toState_getReg, rowRecipeTail.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
  · intro a
    simp [t, Result.toState_getMem, Result.toState_getReg, rowRecipeTail.res, RegFile.get,
      memEval, Addr.eval, E.eval, BinOp.eval]
    by_cases hit : a = s.getReg .x20 + 8#64 <;> simp [hit]

private def rowRecipeJumpWords : List (BitVec 32) := CODE_vf_read_pair.take 1
private def rowRecipeMiddleWords : List (BitVec 32) := (CODE_vf_read_pair.drop 1).take 3
shrincs_block rowRecipeJump := symRun {} rowRecipeJumpWords 0x209c#64 1
shrincs_block rowRecipeMiddle := symRun {} rowRecipeMiddleWords 0x20a0#64 3

def recipeClob : List Reg := [.x1, .x6, .x7, .x8, .x10, .x11, .x28, .x29]

/-- Read a low word and a narrower high field, then splice in the spill.
A shift of 57 leaves bit 56 for the long row's ownership bit. -/
theorem rowRecipe_run (s : MachineState) (pc : s.pc = 0x209c#64)
    (sig : Sig) (raw : readBuffer s 80 S_BYTES = sig) (p sh : Nat)
    (fit : 80 ≤ p ∧ p + 8 + sh / 8 ≤ 2835) (width : 1 ≤ sh / 8 ∧ sh < 64)
    (cursor : s.getReg .x8 = BitVec.ofNat 64 p) (shift : s.getReg .x26 = BitVec.ofNat 64 sh)
    (readOk : accessValid (s.getReg .x23) 8 = true)
    (lowOk : accessValid (s.getReg .x20) 8 = true)
    (highOk : accessValid (s.getReg .x20 + 8#64) 8 = true)
    (disjoint : 2856 ≤ (s.getReg .x20).toNat) (separate : s.getReg .x23 ≠ s.getReg .x20) :
    ∃ t, RowRead verifyImage (66 + 6 * (sh / 8)) s t ∧ t.pc = s.getReg .x25 &&& ~~~1#64 ∧
      t.getReg .x8 = BitVec.ofNat 64 (p + 8 + sh / 8) ∧ RegsPreserved recipeClob s t ∧
      t.getReg .x28 = s.getMem (s.getReg .x23) ∧
      t.getReg .x10 = (BitVec.ofNat 64 (byt sig (p + 8 - 80) (sh / 8)) ||| (s.getMem (s.getReg .x23) <<< sh)) ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x20 + 8#64 then
          BitVec.ofNat 64 (byt sig (p + 8 - 80) (sh / 8)) ||| (s.getMem (s.getReg .x23) <<< sh)
        else if a = s.getReg .x20 then BitVec.ofNat 64 (byt sig (p - 80) 8)
        else s.getMem a := by
  have atJump : CodeAt verifyImage 0x209c#64 rowRecipeJumpWords := by
    simpa [rowRecipeJumpWords, VF_PC_vf_read_pair] using CodeAt.sub codeAt_VF_vf_read_pair 0 1 (by decide)
  have atMiddle : CodeAt verifyImage 0x20a0#64 rowRecipeMiddleWords := by
    simpa [rowRecipeMiddleWords, VF_PC_vf_read_pair] using CodeAt.sub codeAt_VF_vf_read_pair 1 3 (by decide)
  let j := rowRecipeJump.res.toState s
  have jump := symRun_sound rowRecipeJump atJump s pc trivial
  have jr : RegsPreserved [.x1] s j := SymState.regsPreserved rfl s _
  have jraw : readBuffer j 80 S_BYTES = sig := raw
  obtain ⟨u, ⟨k1, c1, hk1, hc1, readLow⟩, upc, lo, ucur, keptLow, umem⟩ :=
    call_load8_at rowRecipeReaderAt j rfl sig jraw p (by omega) (by exact cursor)
  have memLow : ∀ a, u.getMem a = s.getMem a := umem
  have keepLow : RegsPreserved recipeClob s u := jr.trans keptLow (by decide) (by decide)
  have jumpBack : u.pc = 0x20a0#64 := by
    rw [upc]
    simp [j, Result.toState_getReg, rowRecipeJump.res, RegFile.get, E.eval]
  have validMiddle : rowRecipeMiddle.res.obligs u := by
    simp only [Result.obligs, rowRecipeMiddle.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact (keepLow .x20 (by decide)) ▸ lowOk
  let v := rowRecipeMiddle.res.toState u
  have middle := symRun_sound rowRecipeMiddle atMiddle u jumpBack validMiddle
  have midKeep : RegsPreserved [.x1, .x11] u v := SymState.regsPreserved rfl u _
  have vkeep : RegsPreserved recipeClob s v := keepLow.trans midKeep (by decide) (by decide)
  have vmem (a : Word) : v.getMem a =
      if a = s.getReg .x20 then BitVec.ofNat 64 (byt sig (p - 80) 8) else s.getMem a := by
    have x20 := keepLow .x20 (by decide)
    simp [v, Result.toState_getMem, rowRecipeMiddle.res, memEval, Addr.eval, E.eval, lo, x20, memLow]
  have vraw : readBuffer v 80 S_BYTES = sig := by
    rw [← raw]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD v 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
    unfold MachineState.getByte
    rw [vmem, if_neg]
    intro eq
    have hb' : b < 8 * 2755 := hb
    have h := congrArg BitVec.toNat eq
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h
    omega
  have vcur : v.getReg .x8 = BitVec.ofNat 64 (p + 8) := (midKeep .x8 (by decide)).trans ucur
  have vwidth : v.getReg .x11 = BitVec.ofNat 64 (sh / 8) := by
    change u.getReg .x26 >>> 3 = _
    rw [keepLow .x26 (by decide), shift, bv_shr_ofNat_eq _ _ (by omega)]
    rfl
  obtain ⟨w, ⟨k2, c2, hk2, hc2, readHigh⟩, wpc, hi, wcur, keptHigh, wmem⟩ :=
    call_llb_at rowRecipeReaderAt v rfl sig vraw (p + 8) (sh / 8) width.1 (by omega) (by omega) vcur vwidth
  have keepHigh : RegsPreserved recipeClob s w := vkeep.trans keptHigh (by decide) (by decide)
  have doneRead : w.pc = 0x20ac#64 := by
    rw [wpc]
    simp [v, Result.toState_getReg, rowRecipeMiddle.res, RegFile.get, E.eval]
  have x20 := keepHigh .x20 (by decide)
  have x23 := keepHigh .x23 (by decide)
  obtain ⟨t, writeHigh, tpc, spill, high, rtail, tmem⟩ :=
    rowRecipeTail_run w doneRead (by rw [x23]; exact readOk) (by rw [x20]; exact highOk)
  have retain : RegsPreserved recipeClob s t := keepHigh.trans rtail (by decide) (by decide)
  have value : t.getReg .x10 =
      BitVec.ofNat 64 (byt sig (p + 8 - 80) (sh / 8)) ||| (s.getMem (s.getReg .x23) <<< sh) := by
    rw [high, hi, x23, wmem, vmem, if_neg separate, keepHigh .x26 (by decide), shift,
      bv_ofNat_toNat_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt width.2]
  refine ⟨t, ⟨1 + k1 + 3 + k2 + 5, 1 + c1 + 3 + c2 + 5, by omega, by omega,
      (((jump.trans readLow).trans middle).trans readHigh).trans writeHigh⟩, ?_, ?_, retain, ?_, value, ?_⟩
  · rwa [keepHigh .x25 (by decide)] at tpc
  · exact (rtail .x8 (by decide)).trans wcur
  · rw [spill, x23, wmem, vmem, if_neg separate]
  · intro a
    rw [tmem, x20, value, wmem, vmem]

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackBase

section -- UnpackTri
/-! # Lane U: the digits of the mixed-radix number, and the rejection test -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Numbers -/

/-- Product of the first `i` radices. -/
def preRad (i : Nat) : Nat := (smallRad.take i).prod
/-- Digits of `N`. -/
def dig (N i : Nat) : Nat := N / preRad i % smallRad.getD i 0

theorem decode_getD : ∀ (rs : List Nat) (v i : Nat), i < rs.length → (FracCodec.decode rs v).getD i 0 = v / (rs.take i).prod % rs.getD i 0
  | [], _, _, h => absurd h (by simp)
  | r :: rs, v, 0, _ => by simp
  | r :: rs, v, i + 1, h => by
    rw [FracCodec.decode_cons, List.getD_cons_succ, decode_getD rs (v / r) i (by simpa using h), List.take_succ_cons, List.prod_cons, List.getD_cons_succ,
      Nat.div_div_eq_div_mul]

theorem dig_eq (N : Nat) {i : Nat} (h : i < 185) : (FracCodec.decode smallRad N).getD i 0 = dig N i :=
  decode_getD _ _ _ (by rw [smallRad_length]; exact h)

theorem preRad_succ {i : Nat} (h : i < 185) : preRad (i + 1) = preRad i * smallRad.getD i 0 := by
  have h' : i < smallRad.length := by rw [smallRad_length]; exact h
  rw [preRad, preRad, List.take_add_one, List.getElem?_eq_getElem h', Option.toList_some, List.prod_append, List.prod_singleton,
    List.getD_eq_getElem _ _ h']

theorem dig_next (N : Nat) {i : Nat} (h : i < 185) : N / preRad i / smallRad.getD i 0 = N / preRad (i + 1) := by
  rw [preRad_succ h, Nat.div_div_eq_div_mul]

theorem triRad_eq : ∀ k < 56, smallRad.getD (17 + 3 * k) 0 = 135 ∧ smallRad.getD (17 + 3 * k + 1) 0 = 135 ∧ smallRad.getD (17 + 3 * k + 2) 0 = 135 := by
  decide +kernel
theorem headRad_pos : ∀ k < 17, 0 < smallRad.getD k 0 ∧ smallRad.getD k 0 < 2 ^ 32 := by decide +kernel
theorem smallRad_big : 2 ^ 1248 < 2 ^ 32 * smallRad.prod := by decide +kernel
theorem preRad_all : preRad 185 = smallRad.prod := by
  rw [preRad, List.take_of_length_le (by rw [smallRad_length])]

/-- The three digits of one division by `135 ^ 3`. -/
theorem tri_math (N k : Nat) (hk : k < 56) :
    let q := N / preRad (17 + 3 * k) % 2460375
    q % 135 = dig N (17 + 3 * k) ∧ q / 135 % 135 = dig N (17 + 3 * k + 1) ∧ q / 135 / 135 = dig N (17 + 3 * k + 2) ∧
      N / preRad (17 + 3 * k) / 2460375 = N / preRad (17 + 3 * (k + 1)) := by
  intro q
  obtain ⟨e0, e1, e2⟩ := triRad_eq k hk
  have n0 := dig_next N (i := 17 + 3 * k) (by omega)
  have n1 := dig_next N (i := 17 + 3 * k + 1) (by omega)
  have n2 := dig_next N (i := 17 + 3 * k + 2) (by omega)
  rw [e0] at n0; rw [e1] at n1; rw [e2] at n2
  have n3 : preRad (17 + 3 * (k + 1)) = preRad (17 + 3 * k + 2 + 1) := rfl
  rw [dig, dig, dig, e0, e1, e2, n3, ← n2, ← n1, ← n0]
  simp only [q]
  generalize N / preRad (17 + 3 * k) = x
  omega

/-- The program rejects exactly the numbers that the definition rejects: the last quotient fits one limb. -/
theorem reject_iff {N : Nat} (hN : N < 2 ^ 1248) : N / preRad 185 % 2 ^ 32 = 0 ↔ N < smallRad.prod := by
  have hb := smallRad_big
  rw [preRad_all]
  have hp : 0 < smallRad.prod := by omega
  have h2 : N / smallRad.prod < 2 ^ 32 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_zero_iff]
  omega

/-! ### Triples at indices 23 through 34 -/

/-- Digits `0 .. k - 1` in memory. -/
def Digs (t : MachineState) (N k : Nat) : Prop := ∀ i < k, t.getMem (BitVec.ofNat 64 (0x1a00 + 8 * i)) = BitVec.ofNat 64 (dig N i)

theorem Digs.keep {t u : MachineState} {N k : Nat} (h : Digs t N k) (hk : k ≤ 185) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x1a00 ∨ 0x1a00 + 8 * k ≤ r.1) : Digs u N k := fun i hi => by
  rw [← h i hi]
  refine hm _ fun r hr => ?_
  have := hrs r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega


/-- Digits `0 .. 184` in memory except index 15 (which `eP` overwrites with the 4 moved high salt bits). -/
def Digs15 (t : MachineState) (N : Nat) : Prop :=
  ∀ i < 185, i ≠ 15 → t.getMem (BitVec.ofNat 64 (0x1a00 + 8 * i)) = BitVec.ofNat 64 (dig N i)

theorem Digs15.of_digs {t : MachineState} {N : Nat} (h : Digs t N 185) : Digs15 t N :=
  fun i hi _ => h i hi

theorem Digs15.keep {t u : MachineState} {N : Nat} (h : Digs15 t N) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x1a00 ∨ 0x1a00 + 8 * 185 ≤ r.1) : Digs15 u N := fun i hi h15 => by
  rw [← h i hi h15]
  refine hm _ fun r hr => ?_
  have := hrs r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

shrincs_block tC := symRun {} (ucut 21 3) (PU 21) 9
shrincs_block tD := symRun {} (ucut 24 9) (PU 24) 19

shrincs_block tStart := symRun {} (CODE_divmod_limbs32V.take 3) VF_PC_divmod_limbs32 6

/-- Starting limb after subtracting five address units per triple (at most
20 bits removed from the budget for every three base-135 digits). -/
def triTop (k : Nat) : Nat := (312 - 5 * (k + 1)) / 8

private theorem triTop_ok : ∀ k < 56,
    triTop k < 40 ∧
    (BitVec.ofNat 64 (0x2138 - 5 * (k + 1)) &&& 18446744073709551608#64) =
      ADDR_DML_END + BitVec.ofNat 64 (8 * triTop k) ∧
    (2 ^ 1248 - 1) / preRad (17 + 3 * k) < 2 ^ (32 * (triTop k + 1)) := by
  decide +kernel

def triCost (k : Nat) : Nat := 29 + 14 * (triTop k + 1)
def triCostSum : Nat → Nat
  | 0 => 0
  | k + 1 => triCostSum k + triCost k

structure TriI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 56 then 21 else 33)
  s1 : t.getReg .x9 = 0x1fc8#64
  width : t.getReg .x18 = BitVec.ofNat 64 (0x2138 - 5 * k)
  s3 : t.getReg .x19 = 0x2000#64
  s4 : t.getReg .x20 = 135#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (0x1a00 + 8 * (17 + 3 * k))
  limbs : LimbsInMem t 40 (N / preRad (17 + 3 * k))
  digs : Digs t N (17 + 3 * k)

theorem tri_post (a p k : Nat) (ha : a < 2 ^ 64) (hk : k < 56) (hp : p = 0x1a00 + 8 * (17 + 3 * k)) (r : Nat) (hr : 0 < r ∧ r < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = PU 24) (h9 : s.getReg .x9 = 0x1fc8#64) (h7 : s.getReg .x7 = BitVec.ofNat 64 a)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 r) (h21 : s.getReg .x21 = BitVec.ofNat 64 p) :
    ∃ t, Go 21 s t ∧ t.pc = PU (if k + 1 < 56 then 21 else 33) ∧ t.getReg .x21 = BitVec.ofNat 64 (p + 24) ∧
      RegsPreserved [.x6, .x10, .x21] s t ∧ MemEqOutside [(p, p + 24)] s t ∧ t.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 (a % r) ∧
      t.getMem (BitVec.ofNat 64 (p + 8)) = BitVec.ofNat 64 (a / r % r) ∧ t.getMem (BitVec.ofNat 64 (p + 16)) = BitVec.ofNat 64 (a / r / r) := by
  have hq : a / r < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have g := go_sym tD 21 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, tD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21, bv_ofNat_add, and_true, BitVec.add_zero]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> omega)
  have hu : (BitVec.ofNat 64 (p + 24)).ult 0x1fc8#64 = decide (p + 24 < 0x1fc8) := onat_ult (by omega) (by decide)
  have hmem : ∀ x, (tD.res.toState s).getMem x = if x = BitVec.ofNat 64 (p + 16) then BitVec.ofNat 64 (a / r / r) else
      if x = BitVec.ofNat 64 (p + 8) then BitVec.ofNat 64 (a / r % r) else if x = BitVec.ofNat 64 p then BitVec.ofNat 64 (a % r) else s.getMem x := fun x => by
    simp only [Result.toState_getMem, tD.res, memEval, Addr.eval, E.eval, BinOp.eval, h21, h20, h7, bv_ofNat_add, BitVec.add_zero,
      rv64_divu_ofNat a r ha hr.1 hr.2, rv64_remu_ofNat a r ha hr.1 hr.2, rv64_remu_ofNat (a / r) r hq hr.1 hr.2, rv64_divu_ofNat (a / r) r hq hr.1 hr.2]
  refine ⟨_, g, ?_, ?_, SymState.regsPreserved (by decide) s _, fun x hx => ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, tD.res, E.eval, CmpOp.eval, BinOp.eval, h21, h9, bv_ofNat_add, hu]
    by_cases h : k + 1 < 56
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · simp only [Result.toState_getReg, tD.res, RegFile.get, E.eval, BinOp.eval, h21, bv_ofNat_add]
  · have := hx _ List.mem_cons_self
    have hne : ∀ j < 24, x ≠ BitVec.ofNat 64 (p + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hmem, if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  · rw [hmem, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hmem, if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hmem, if_pos rfl]

theorem tri_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hN : N < 2 ^ 1248) (hk : k < 56) (s : MachineState)
    (h : TriI s0 sp sig N k s) : ∃ t, Go (triCost k) s t ∧ TriI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g2 := go_sym tC 3 (by decide) (by decide) s hpc (by simp [Result.obligs, tC.res, Oblig.all])
  have k2 : RegsPreserved [.x1, .x10] s (tC.res.toState s) := SymState.regsPreserved (by decide) s _
  have m2 : ∀ a, (tC.res.toState s).getMem a = s.getMem a := fun a => rfl
  have e1 : (tC.res.toState s).getReg .x1 = PU 24 := rfl
  have e10 : (tC.res.toState s).getReg .x10 = BitVec.ofNat 64 2460375 := rfl
  have p2 : (tC.res.toState s).pc = VF_PC_divmod_limbs32 := rfl
  generalize tC.res.toState s = t2 at *
  let u := tStart.res.toState t2
  have gInit : Go 3 t2 u :=
    ⟨_, _, by decide, by decide, symRun_sound tStart
      (by simpa using CodeAt.sub codeAt_VF_divmod_limbs32 0 3 (by decide)) t2 p2
      (by simp [tStart.res, Result.obligs, Oblig.all])⟩
  have ur : RegsPreserved [.x5, .x7, .x18] t2 u := SymState.regsPreserved (by decide) t2 _
  have g2' : Go 6 s u := g2.trans gInit
  have r2 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x18] s u := k2.trans ur (by decide) (by decide)
  have m2' (a : Word) : u.getMem a = s.getMem a := m2 a
  obtain ⟨hi, hmask, hwidth⟩ := triTop_ok k hk
  have h18 : t2.getReg .x18 = BitVec.ofNat 64 (0x2138 - 5 * k) := (k2 _ (by decide)).trans h.width
  have h19 : t2.getReg .x19 = 0x2000#64 := (k2 _ (by decide)).trans h.s3
  have newWidth : BitVec.ofNat 64 (0x2138 - 5 * k) + 18446744073709551611#64 =
      BitVec.ofNat 64 (0x2138 - 5 * (k + 1)) := by
    have minus : 18446744073709551611#64 = -BitVec.ofNat 64 5 := by decide
    rw [minus, ← BitVec.sub_eq_add_neg, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)]
    congr 1
  have u18 : u.getReg .x18 = BitVec.ofNat 64 (0x2138 - 5 * (k + 1)) := by
    change (tStart.res.toState t2).getReg .x18 = _
    simp only [Result.toState_getReg, tStart.res, RegFile.get, E.eval, BinOp.eval, h18, newWidth]
  have u5 : u.getReg .x5 = ADDR_DML_END + BitVec.ofNat 64 (8 * triTop k) := by
    change (tStart.res.toState t2).getReg .x5 = _
    simp only [Result.toState_getReg, tStart.res, RegFile.get, E.eval, BinOp.eval, h18, newWidth, hmask]
  have u19 : u.getReg .x19 = ADDR_DML_END := (ur _ (by decide)).trans h19
  have u10 : u.getReg .x10 = BitVec.ofNat 64 2460375 := (ur _ (by decide)).trans e10
  have hn : N / preRad (17 + 3 * k) < 2 ^ (32 * (triTop k + 1)) :=
    lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hwidth
  obtain ⟨t3, g3, p3, v3, l3, k3, m3⟩ := dml_prefix u rfl (N / preRad (17 + 3 * k)) _
    (triTop k) (by decide) (by decide) hi hn
    ⟨h.limbs.1, fun i hlim => by rw [m2']; exact h.limbs.2 i hlim⟩ u5 u19 rfl u10
  rw [ur .x1 (by decide), e1] at p3
  obtain ⟨t4, g4, p4, v21, k4, m4, d0, d1, d2⟩ := tri_post _ _ k (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) hk rfl 135 (by decide) t3 p3
    (by rw [k3 _ (by decide), r2 _ (by decide), h.s1]) v3
    (by rw [k3 _ (by decide), r2 _ (by decide), h.s4]) (by rw [k3 _ (by decide), r2 _ (by decide), h.s5])
  obtain ⟨q0, q1, q2, q3⟩ := tri_math N k hk
  have m13 : MemEqOutside [(0x1800, 0x1940)] s t3 := fun a ha => by rw [m3 a ha, m2']
  have k13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x18, .x28, .x29] s t3 := r2.trans k3 (by decide) (by decide)
  have f3 := h.fr.next hsp k13 (by decide) m13 (by simp)
  refine ⟨t4, ((g2'.trans g3).trans g4).mono (by unfold triCost; omega), ?_, p4, ?_,
    (k4 .x18 (by decide)).trans ((k3 .x18 (by decide)).trans u18), ?_, ?_, ?_, ?_, ?_⟩
  · refine f3.next hsp k4 (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [k4 _ (by decide), k13 _ (by decide), h.s1]
  · rw [k4 _ (by decide), k13 _ (by decide), h.s3]
  · rw [k4 _ (by decide), k13 _ (by decide), h.s4]
  · rw [v21]; congr 1
  · rw [← q3]
    refine l3.of_memEqOutside (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · have hd : Digs t4 N (17 + 3 * k) := (h.digs.keep (by omega) m13 (by simp)).keep (by omega) m4 (by simp)
    intro i hi
    rcases (show i < 17 + 3 * k ∨ i = 17 + 3 * k ∨ i = 17 + 3 * k + 1 ∨ i = 17 + 3 * k + 2 by omega) with h | rfl | rfl | rfl
    · exact hd i h
    · rw [d0, q0]
    · rw [← q1, ← d1]; congr 2
    · rw [← q2, ← d2]; congr 2

theorem tri_loop {s0 : MachineState} {sp : Nat}
    (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (hN : N < 2 ^ 1248)
    (s : MachineState) (h : TriI s0 sp sig N 0 s) :
    ∃ t, Go 18676 s t ∧ TriI s0 sp sig N 56 t := by
  have run : ∀ k ≤ 56, ∃ t, Go (triCostSum k) s t ∧ TriI s0 sp sig N k t := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨s, Go.refl s, h⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, g, hu⟩ := ih (by omega)
      obtain ⟨v, gv, hv⟩ := tri_step hsp hN (by omega) u hu
      exact ⟨v, g.trans gv, hv⟩
  exact run 56 (by decide)

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackTri

section -- UnpackHead
/-! # Lane U: prologue, limbs and the first 17 digits (indices 0 through 22) -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-- Part of a run of bytes. -/
theorem byt_sub (sig : Sig) (j m a n : Nat) (h : a + n ≤ m) : byt sig (j + a) n = byt sig j m / 2 ^ (8 * a) % 2 ^ (8 * n) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [byt, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8 * n
  · rw [decide_eq_true hi, decide_eq_true (by omega : i + 8 * a < 8 * m), Bool.true_and, Bool.true_and, Bool.true_and]
    congr 1; ring
  · simp [hi]

/-- The mixed-radix number. -/
def smallN (sig : Sig) : Nat := byt sig 2599 156
theorem smallN_lt (sig : Sig) : smallN sig < 2 ^ 1248 := byt_lt sig 2599 156

theorem limb_at (sig : Sig) (k : Nat) (hk : k < 39) : byt sig (2599 + 4 * k) 4 = smallN sig / 2 ^ (32 * k) % 2 ^ 32 := by
  rw [byt_sub sig 2599 156 (4 * k) 4 (by omega), smallN, show 8 * (4 * k) = 32 * k by ring]
/-- Limb 39 is zero: the number has 1,248 bits. -/
theorem limb_last (sig : Sig) : 0 = smallN sig / 2 ^ (32 * 39) % 2 ^ 32 := by
  have hlt : smallN sig / 2 ^ 1248 = 0 := Nat.div_eq_of_lt (smallN_lt sig)
  change 0 = smallN sig / 2 ^ 1248 % 2 ^ 32
  rw [hlt, Nat.zero_mod]

/-! ### Prologue and limbs at indices 0 through 14 -/

shrincs_block hA := symRun {} (ucut 0 3) (PU 0) 19
shrincs_block hB := symRun {} (ucut 3 2) (PU 3) 19
shrincs_block hC := symRun {} (ucut 5 3) (PU 5) 19
shrincs_block hE := symRun {} (ucut 8 5) (PU 8) 19

/-- The first `k` limbs are in memory. -/
def Lims (t : MachineState) (N k : Nat) : Prop := ∀ i < k, t.getMem (BitVec.ofNat 64 (0x1800 + 8 * i)) = BitVec.ofNat 64 (N / 2 ^ (32 * i) % 2 ^ 32)

structure LimI (s0 : MachineState) (sp : Nat) (sig : Sig) (k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 39 then 3 else 8)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2679 + 4 * k)
  s1 : t.getReg .x9 = BitVec.ofNat 64 (0x2000 + 8 * k)
  s2 : t.getReg .x18 = 0x2138#64
  lims : Lims t (smallN sig) k

/-- A store of one limb extends `Lims`. -/
theorem Lims.store {t u : MachineState} {N k : Nat} (h : Lims t N k) (hk : k < 41)
    (hm : ∀ x, u.getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * k) then BitVec.ofNat 64 (N / 2 ^ (32 * k) % 2 ^ 32) else t.getMem x) : Lims u N (k + 1) := fun i hi => by
  rw [hm]
  by_cases hik : i = k
  · subst hik; rw [if_pos rfl]
  · rw [if_neg (by rw [onat_inj] <;> omega), h i (by omega)]

theorem store_frame {t u : MachineState} {p : Nat} {v : Word} (hm : ∀ x, u.getMem x = if x = BitVec.ofNat 64 p then v else t.getMem x) (hp : p < 2 ^ 63) :
    MemEqOutside [(p, p + 8)] t u := fun x hx => by
  have := hx _ List.mem_cons_self
  rw [hm, if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega)]

theorem prologue (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    ∃ t, Go 3 s t ∧ LimI s (s.getReg .x2).toNat sig 0 t := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hhi' : (s.getReg .x2).toNat ≤ 0xfffa70 := by unfold RO_R0 at hhi; omega
  have e2 : s.getReg .x2 = BitVec.ofNat 64 (s.getReg .x2).toNat := by simp
  generalize hS : (s.getReg .x2).toNat = sp at *
  have g := go_sym hA 3 (by decide) (by decide) s hpc (by simp [Result.obligs, hA.res, Oblig.all])
  have hm : ∀ x, (hA.res.toState s).getMem x = s.getMem x := fun _ => rfl
  have hk : RegsPreserved [.x8, .x9, .x18] s (hA.res.toState s) := SymState.regsPreserved (by decide) s _
  refine ⟨_, g, ⟨?_, ?_, ?_, ?_, (hk _ (by decide)).trans hgp, (hk _ (by decide)).trans htp, fun a _ => hm a⟩, rfl, ?_, ?_, ?_, fun i hi => absurd hi (by omega)⟩
  · rw [← hsig]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD _ 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
    unfold MachineState.getByte
    rw [hm]
  · intro k hk
    have e : (roWords.drop 72 |>.take 17).getD k 0 = ((smallRad.take 17).map (BitVec.ofNat 64)).getD k 0 := by rw [roWords_head]
    have e' : ∀ k < 17, (roWords.drop 72 |>.take 17).getD k 0 = roWords.getD (72 + k) 0 ∧
        ((smallRad.take 17).map (BitVec.ofNat 64)).getD k 0 = BitVec.ofNat 64 (smallRad.getD k 0) := by decide +kernel
    rw [(e' k hk).1, (e' k hk).2, ← hro (72 + k) (by omega)] at e
    rw [← e, show RODATA_LO + 8 * (72 + k) = RO_HEAD + 8 * k by unfold RODATA_LO RO_HEAD; omega, hm]
  · exact (hk .x2 (by decide)).trans e2
  · exact hm _
  · simp only [Result.toState_getReg, hA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl
  · rfl
  · rfl

private theorem lim_cursor_nat (k : Nat) :
    0x2000 + 8 * k - 2048 = 0x1800 + 8 * k := by omega

private theorem lim_cursor_word (k : Nat) :
    BitVec.ofNat 64 (0x2000 + 8 * k) + 18446744073709549568#64 =
      BitVec.ofNat 64 (0x1800 + 8 * k) := by
  have neg : 18446744073709549568#64 = -BitVec.ofNat 64 2048 := by decide
  have sub : BitVec.ofNat 64 (0x2000 + 8 * k) - BitVec.ofNat 64 2048 =
      BitVec.ofNat 64 (0x2000 + 8 * k - 2048) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)
  exact (congrArg (fun z : BitVec 64 => BitVec.ofNat 64 (0x2000 + 8 * k) + z) neg).trans
    ((BitVec.sub_eq_add_neg (BitVec.ofNat 64 (0x2000 + 8 * k)) (BitVec.ofNat 64 2048)).symm.trans
      (sub.trans (congrArg (BitVec.ofNat 64) (lim_cursor_nat k))))

theorem lim_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {k : Nat} (hk : k < 39) (s : MachineState)
    (h : LimI s0 sp sig k s) : ∃ t, Go 33 s t ∧ LimI s0 sp sig (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym hB 2 (by decide) (by decide) s hpc (by simp [Result.obligs, hB.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x11] s (hB.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hB.res.toState s).getMem a = s.getMem a := fun a => rfl
  have f1 := h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (hB.res.toState s).getReg .x1 = PU 5 := rfl
  have e8 : (hB.res.toState s).getReg .x8 = BitVec.ofNat 64 (2679 + 4 * k) := h.s0
  have e11 : (hB.res.toState s).getReg .x11 = BitVec.ofNat 64 4 := rfl
  have p1 : (hB.res.toState s).pc = VF_PC_load_le_bytes + 4#64 := rfl
  generalize hB.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, w8, k2, m2⟩ := call_llb_r3 t1 p1 sig f1.raw _ 4 (by decide) (by decide) (by omega) e8 e11
  rw [e1] at p2
  rw [show 2679 + 4 * k - 80 = 2599 + 4 * k by omega, limb_at sig k hk] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have h9 := (k12 .x9 (by decide)).trans h.s1
  have h18 := (k12 .x18 (by decide)).trans h.s2
  have cursor := lim_cursor_word k
  have g3 := go_sym hC 3 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, cursor, and_true]
    exact valid8 (by omega) (by omega))
  have hm : ∀ x, (hC.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * k) then BitVec.ofNat 64 (smallN sig / 2 ^ (32 * k) % 2 ^ 32) else t2.getMem x :=
    fun x => by simp only [Result.toState_getMem, hC.res, memEval, Addr.eval, E.eval, h9, v2, cursor]
  have k3 : RegsPreserved [.x9] t2 (hC.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have hu : (BitVec.ofNat 64 (0x2000 + 8 * k + 8)).ult 0x2138#64 = decide (0x2000 + 8 * k + 8 < 0x2138) := onat_ult (by omega) (by decide)
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h.fr.next hsp k12 (by decide) (rs := []) (fun a _ => m12 a) (by simp)).next hsp k3 (by decide) (store_frame hm (by omega)) ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · simp only [Result.toState_pc, hC.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 39
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · rw [(k3 _ (by decide)).trans w8]; congr 1
  · simp only [Result.toState_getReg, hC.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]; congr 1
  · exact (k3 _ (by decide)).trans h18
  · exact Lims.store (fun i hi => (m12 _).trans (h.lims i hi)) (by omega) hm

/-! ### First 17 digits at indices 15 through 22 -/

shrincs_block hF := symRun {} (ucut 13 2) (PU 13) 19
shrincs_block hG := symRun {} (ucut 15 4) (PU 15) 19
shrincs_block hH := symRun {} (ucut 19 2) (PU 19) 19

structure HeadI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 17 then 13 else 19)
  s1 : t.getReg .x9 = 0x1a88#64
  s2 : t.getReg .x11 = BitVec.ofNat 64 (RO_HEAD + 8 * k)
  width : t.getReg .x18 = 0x2138#64
  s3 : t.getReg .x19 = 0x2000#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (0x1a00 + 8 * k)
  limbs : LimbsInMem t 40 (N / preRad k)
  digs : Digs t N k

/-- Last limb, constants of the next loop. -/
theorem lim_end {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} (s : MachineState)
    (h : LimI s0 sp sig 39 s) : ∃ t, Go 30 s t ∧ HeadI s0 sp sig (smallN sig) 0 t := by
  have p2 : s.pc = PU 8 := h.pc
  have h9 : s.getReg .x9 = 8504#64 := h.s1
  have h4 : s.getReg .x4 = 0x1000000#64 := h.fr.tp
  have g3 := go_sym hE 7 (by decide) (by decide) s p2 (by
    simp only [Result.obligs, hE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, and_true]; decide)
  have hm : ∀ x, (hE.res.toState s).getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * 39) then BitVec.ofNat 64 (smallN sig / 2 ^ (32 * 39) % 2 ^ 32) else s.getMem x :=
    fun x => by
      rw [← limb_last sig]
      simp only [Result.toState_getMem, hE.res, memEval, Addr.eval, E.eval, h9]
      rfl
  have k3 : RegsPreserved [.x9, .x11, .x19, .x21] s (hE.res.toState s) := SymState.regsPreserved (by decide) s _
  have hL : Lims (hE.res.toState s) (smallN sig) 40 := Lims.store (k := 39) h.lims (by decide) hm
  refine ⟨_, g3.mono (by decide), ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega)⟩
  · refine h.fr.next hsp k3 (by decide) (store_frame hm (by decide)) ?_
    simp only [List.mem_singleton, forall_eq]; decide
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h4]; rfl
  · exact (k3 .x18 (by decide)).trans h.s2
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · rw [show preRad 0 = 1 from rfl, Nat.div_one]
    refine ⟨lt_trans (smallN_lt sig) (Nat.pow_lt_pow_right (by decide) (by decide)), fun i hi => ?_⟩
    rw [← hL i hi]; congr 1; exact bv_ofNat_add _ _

theorem shl3 (k : Nat) : BitVec.ofNat 64 k <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * k) := by
  rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem head_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 17) (s : MachineState)
    (h : HeadI s0 sp sig N k s) : ∃ t, Go 570 s t ∧ HeadI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have hro := h.fr.ro k hk
  have g1 := go_sym hF 2 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, hF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s2, BitVec.add_zero, and_true]
    exact valid8 (by unfold RO_HEAD; omega) (by unfold RO_HEAD; omega))
  have k1 : RegsPreserved [.x1, .x10] s (hF.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hF.res.toState s).getMem a = s.getMem a := fun a => rfl
  have e1 : (hF.res.toState s).getReg .x1 = PU 15 := rfl
  have e10 : (hF.res.toState s).getReg .x10 = BitVec.ofNat 64 (smallRad.getD k 0) := by
    simp only [Result.toState_getReg, hF.res, RegFile.get, E.eval, h.s2, hro]
  have p1 : (hF.res.toState s).pc = VF_PC_divmod_limbs32 + 4#64 := rfl
  generalize hF.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, l2, k2, m2⟩ := call_dml_r3 t1 p1 (N / preRad k) _ (headRad_pos k hk).1 (headRad_pos k hk).2
    ⟨h.limbs.1, fun i hi => by rw [m1]; exact h.limbs.2 i hi⟩ e10
    ((k1 .x18 (by decide)).trans h.width) ((k1 .x19 (by decide)).trans h.s3)
  rw [e1] at p2
  rw [dig_next N (by omega)] at l2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : MemEqOutside [(0x1800, 0x1940)] s t2 := fun a ha => (m2 a ha).trans (m1 a)
  have h9 := (k12 .x9 (by decide)).trans h.s1
  have h11 := (k12 .x11 (by decide)).trans h.s2
  have h19 := (k12 .x19 (by decide)).trans h.s3
  have h21 := (k12 .x21 (by decide)).trans h.s5
  have g3 := go_sym hG 4 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have hm : ∀ x, (hG.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1a00 + 8 * k) then BitVec.ofNat 64 (dig N k) else t2.getMem x :=
    fun x => by simp only [Result.toState_getMem, hG.res, memEval, Addr.eval, E.eval, h21, v2, BitVec.add_zero, dig]
  have k3 : RegsPreserved [.x11, .x21] t2 (hG.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 := store_frame hm (by omega)
  have hu : (BitVec.ofNat 64 (0x1a00 + 8 * k + 8)).ult 0x1a88#64 = decide (0x1a00 + 8 * k + 8 < 0x1a88) := onat_ult (by omega) (by decide)
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, ?_, (k3 _ (by decide)).trans h9, ?_, (k3 .x18 (by decide)).trans ((k12 .x18 (by decide)).trans h.width), (k3 _ (by decide)).trans h19, ?_, ?_, fun i hi => ?_⟩
  · refine (h.fr.next hsp k12 (by decide) m12 (by simp)).next hsp k3 (by decide) m3 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · simp only [Result.toState_pc, hG.res, E.eval, CmpOp.eval, BinOp.eval, h21, h9, bv_ofNat_add, hu]
    by_cases h : k + 1 < 17
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · simp only [Result.toState_getReg, hG.res, RegFile.get, E.eval, BinOp.eval, h11, bv_ofNat_add]; congr 1
  · simp only [Result.toState_getReg, hG.res, RegFile.get, E.eval, BinOp.eval, h21, bv_ofNat_add]; congr 1
  · refine l2.of_memEqOutside (by decide) m3 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [hm]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl]
    · rw [if_neg (by rw [onat_inj] <;> omega)]
      exact (h.digs.keep (by omega) m12 (by simp)) i (by omega)

theorem head_end {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : HeadI s0 sp sig N 17 s) : ∃ t, Go 2 s t ∧ TriI s0 sp sig N 0 t := by
  have hpc : s.pc = PU 19 := h.pc
  have g := go_sym hH 2 (by decide) (by decide) s hpc (by simp [Result.obligs, hH.res, Oblig.all])
  have k1 : RegsPreserved [.x9, .x20] s (hH.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hH.res.toState s).getMem a = s.getMem a := fun a => rfl
  refine ⟨_, g, h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp), rfl, ?_, (k1 _ (by decide)).trans h.width, (k1 _ (by decide)).trans h.s3, rfl,
    (k1 _ (by decide)).trans h.s5, h.limbs, h.digs⟩
  simp only [Result.toState_getReg, hH.res, RegFile.get, E.eval, BinOp.eval, h.s5]; rfl

/-- From the entry to the rejection test. -/
theorem digits_run (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    ∃ t, Go 29688 s t ∧ TriI s (s.getReg .x2).toNat sig (smallN sig) 56 t := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := prologue s hpc hgp htp sig hro hsig hsp hhi
  obtain ⟨t2, g2, i2⟩ := Go.loop (n := 39) (a := 33) (fun _ hi s hs => lim_step hsp' hi s hs) i1
  obtain ⟨t3, g3, i3⟩ := lim_end hsp' t2 i2
  obtain ⟨t4, g4, i4⟩ := Go.loop (n := 17) (a := 570) (fun _ hi s hs => head_step hsp' hi s hs) i3
  obtain ⟨t5, g5, i5⟩ := head_end hsp' t4 i4
  obtain ⟨t6, g6, i6⟩ := tri_loop hsp' (smallN_lt sig) t5 i5
  exact ⟨t6, ((((g1.trans g2).trans g3).trans g4).trans g5 |>.trans g6).mono (by decide), i6⟩

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackHead

section -- UnpackSlots
/-! # Lane U: chain values (indices 57 through 75) -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Digit bounds -/

theorem smallRad_le : ∀ i < 185, 0 < smallRad.getD i 0 ∧ (14 ≤ i → smallRad.getD i 0 ≤ 512) ∧ (16 ≤ i → smallRad.getD i 0 ≤ 155) ∧ smallRad.getD i 0 < 2 ^ 24 := by decide +kernel
theorem dig_lt (N : Nat) {i : Nat} (h : i < 185) : dig N i < smallRad.getD i 0 := Nat.mod_lt _ (smallRad_le i h).1

/-! ### Expected words -/

/-- Bits 120 of slots 128 through 132: digit 14, in increasing order. -/
def bitT (_sig : Sig) (N : Nat) : Nat := dig N 14
theorem bitT_lt (sig : Sig) (N : Nat) : bitT sig N < 2 ^ 64 := by
  have h2 := dig_lt N (i := 14) (by decide)
  have h3 := (smallRad_le 14 (by decide)).2.1 (by decide)
  unfold bitT; omega
/-- Word that holds bit 120 of slot `i` as its lowest bit. -/
def bitW (sig : Sig) (N i : Nat) : Nat := if i < 64 then byt sig 2583 8 / 2 ^ i else if i < 128 then byt sig 2591 8 / 2 ^ (i - 64) else bitT sig N / 2 ^ (i - 128)
/-- Second word of slot `i`. -/
def slot1 (sig : Sig) (N i : Nat) : Nat := byt sig (15 * i) 15 / 2 ^ 64 + bitW sig N i % 2 * 2 ^ 56 + dig N (16 + i) * 2 ^ 57
/-- Third word of slot `i`. -/
def slot2 (N i : Nat) : Nat := dig N (16 + i) / 2 ^ 7

/-- Slots `0 .. k - 1` are in memory. -/
def Slots (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ i < k,
  t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i)) = BitVec.ofNat 64 (byt sig (15 * i) 15 % 2 ^ 64) ∧
  t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + 8)) = BitVec.ofNat 64 (slot1 sig N i) ∧ t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + 16)) = BitVec.ofNat 64 (slot2 N i)

theorem Slots.keep {t u : MachineState} {sig : Sig} {N k : Nat} (h : Slots t sig N k) (hk : k ≤ 133) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x2000 ∨ 0x2000 + 32 * k ≤ r.1) : Slots u sig N k := fun i hi => by
  have key : ∀ j < 24, u.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + j)) = t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + j)) := fun j hj =>
    hm _ fun r hr => by have := hrs r hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have h0 := key 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, key 8 (by decide), key 16 (by decide)]
  exact h i hi

/-- Salt and counters are in memory. -/
structure Hd (t : MachineState) (sig : Sig) (N : Nat) : Prop where
  r0 : t.getMem 0x1060#64 = BitVec.ofNat 64 (byt sig 2572 8)
  r1 : t.getMem 0x1068#64 = BitVec.ofNat 64 (byt sig 2580 3 + (byt sig 2509 1 % 16) * 2 ^ 24)
  ctr : ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l)

theorem Hd.keep {t u : MachineState} {sig : Sig} {N : Nat} (h : Hd t sig N) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, 0x1090 ≤ r.1) : Hd u sig N where
  r0 := (hm _ fun r hr => .inl (lt_of_lt_of_le (by decide) (hrs r hr))).trans h.r0
  r1 := (hm _ fun r hr => .inl (lt_of_lt_of_le (by decide) (hrs r hr))).trans h.r1
  ctr l hl := (hm _ fun r hr => by have := hrs r hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega).trans (h.ctr l hl)

/-! ### One slot -/

structure SlotI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  s0 : t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k)
  s3 : t.getReg .x19 = 0x2000#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k)
  digs : Digs15 t N
  slots : Slots t sig N k
  hd : Hd t sig N

theorem SlotI.next {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} {s t : MachineState} (h : SlotI s0 sp sig N k s)
    (hk : k < 133) {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    (h8 : t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k + 15)) (h20 : t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k + 32))
    (hm : MemEqOutside [(0x2000 + 32 * k, 0x2000 + 32 * k + 24)] s t)
    (h0 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k)) = BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64))
    (h1 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k + 8)) = BitVec.ofNat 64 (slot1 sig N k))
    (h2 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k + 16)) = BitVec.ofNat 64 (slot2 N k)) : SlotI s0 sp sig N (k + 1) t where
  fr := h.fr.next hsp hr hc.1 hm (by simp only [List.mem_singleton, forall_eq]; omega)
  s0 := by rw [h8]; congr 1
  s3 := (hr _ hc.2).trans h.s3
  s4 := by rw [h20]; congr 1
  digs := h.digs.keep hm (by simp only [List.mem_singleton, forall_eq]; omega)
  slots i hi := by
    by_cases hik : i = k
    · subst hik; exact ⟨h0, h1, h2⟩
    · exact (h.slots.keep (by omega) hm (by simp)) i (by omega)
  hd := h.hd.keep hm (by simp only [List.mem_singleton, forall_eq]; omega)

/-- Three stores of one slot. -/
theorem slot_stores {t u : MachineState} {p : Nat} {a b c : Word} (hp : p < 2 ^ 63) (hm : ∀ x, u.getMem x =
      if x = BitVec.ofNat 64 (p + 16) then c else if x = BitVec.ofNat 64 (p + 8) then b else if x = BitVec.ofNat 64 p then a else t.getMem x) :
    MemEqOutside [(p, p + 24)] t u ∧ u.getMem (BitVec.ofNat 64 p) = a ∧ u.getMem (BitVec.ofNat 64 (p + 8)) = b ∧ u.getMem (BitVec.ofNat 64 (p + 16)) = c := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · have := hx _ List.mem_cons_self
    have hne : ∀ j < 24, x ≠ BitVec.ofNat 64 (p + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hm, if_pos rfl]

/-! ### Long signature rows -/

shrincs_block cA := symRun {} (ucut 51 1) (PU 51) 1
shrincs_block cC := symRun {} (ucut 52 3) (PU 52) 3
shrincs_block cD := symRun {} (ucut 55 2) (PU 55) 2
shrincs_block cG := symRun {} (ucut 58 12) (PU 58) 12

structure ChainI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends SlotI s0 sp sig N k t where
  pc : t.pc = PU (if k < 133 then 51 else 70)
  s1 : t.getReg .x9 = BitVec.ofNat 64 k
  s2 : t.getReg .x18 = 133#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (bitT sig N)
  s6 : t.getReg .x22 = 2663#64
  s7 : t.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (16 + k))
  width : t.getReg .x26 = 57#64

theorem sub_imm (a k : Nat) (hk : k ≤ a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt ha]; exact hk), bv_ofNat_toNat_of_lt ha]

theorem srl_num (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 64) : BitVec.ofNat 64 x >>> ((BitVec.ofNat 64 k).toNat % 64) = BitVec.ofNat 64 (x / 2 ^ k) := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk, bv_shr_ofNat_eq _ _ hx]

theorem byt_lo8 (sig : Sig) (j : Nat) : byt sig j 8 = byt sig j 15 % 2 ^ 64 := by
  have h := byt_sub sig j 15 0 8 (by decide)
  simpa using h

theorem byt_hi7 (sig : Sig) (j : Nat) : byt sig (j + 8) 7 = byt sig j 15 / 2 ^ 64 := by
  have h := byt_sub sig j 15 8 7 (by decide)
  have hlt := byt_lt sig j 15
  have hq : byt sig j 15 / 2 ^ 64 < 2 ^ 56 := by omega
  rw [h, show 8 * 8 = 64 from rfl, show 8 * 7 = 56 from rfl, Nat.mod_eq_of_lt hq]

theorem mid_byte_eq {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) (j : Nat) (hj : j < S_BYTES) :
    (t.getByte (BitVec.ofNat 64 (80 + j))).zeroExtend 64 = BitVec.ofNat 64 (byt sig j 1) := by
  have hb : (t.getByte (BitVec.ofNat 64 (80 + j))).toNat = byt sig j 1 := by
    rw [byt, ← rb_num h j 1 (by unfold S_BYTES at hj; omega)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
    by_cases hi : i < 8
    · rw [readBuffer_getLsbD t (80 + j) 1 i hi, show 80 + j + i / 8 = 80 + j by omega, Nat.mod_eq_of_lt hi]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

theorem mid_bit_eq (sig : Sig) (N k : Nat) (hk : k < 128) :
    (byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 = bitW sig N k % 2 := by
  have hlt1 : (byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hlt2 : bitW sig N k % 2 < 2 := Nat.mod_lt _ (by decide)
  have htb : ∀ j n i, i < 8 * n → (byt sig j n).testBit i = sig.getLsbD (8 * j + i) := fun j n i hi => by
    rw [byt, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat, Nat.add_comm]
  have hd : decide ((byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 = 1) = decide (bitW sig N k % 2 = 1) := by
    rw [← Nat.testBit_eq_decide_div_mod_eq, htb (2583 + k / 8) 1 (k % 8) (by omega)]
    unfold bitW
    by_cases h64 : k < 64
    · rw [if_pos h64, ← Nat.testBit_eq_decide_div_mod_eq, htb 2583 8 k (by omega)]; congr 1; omega
    · rw [if_neg h64, if_pos hk, ← Nat.testBit_eq_decide_div_mod_eq, htb 2591 8 (k - 64) (by omega)]; congr 1; omega
  by_cases ha : (byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 = 1 <;>
    by_cases hb : bitW sig N k % 2 = 1 <;> simp_all

/-- Choice of the byte/word with bit 56. -/
theorem bit_sel (sig : Sig) (N k : Nat) (hk : k < 133) (s : MachineState) (hpc : s.pc = PU 52)
    (hraw : readBuffer s 80 S_BYTES = sig) (h9 : s.getReg .x9 = BitVec.ofNat 64 k)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (bitT sig N)) (h22 : s.getReg .x22 = 2663#64) :
    ∃ t v6, Go 6 s t ∧ t.pc = PU 58 ∧ v6 < 2 ^ 64 ∧ t.getReg .x6 = BitVec.ofNat 64 v6 ∧
      (v6 / 2 ^ (k % 8)) % 2 = bitW sig N k % 2 ∧ RegsPreserved [.x5, .x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have b5 := bitT_lt sig N
  have g1 := go_sym cC 3 (by decide) (by decide) s hpc (by simp [Result.obligs, cC.res, Oblig.all])
  have hm1 : ∀ a, (cC.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have k1 : RegsPreserved [.x5, .x6] s (cC.res.toState s) := SymState.regsPreserved (by decide) s _
  have v6_1 : (cC.res.toState s).getReg .x6 = BitVec.ofNat 64 (bitT sig N) := by
    simp only [Result.toState_getReg, cC.res, RegFile.get, E.eval, BinOp.eval, h21]
  have hu : (BitVec.ofNat 64 k).ult 128#64 = decide (k < 128) := onat_ult (by omega) (by decide)
  have p1 : (cC.res.toState s).pc = PU (if k < 128 then 55 else 58) := by
    simp only [Result.toState_pc, cC.res, E.eval, CmpOp.eval, h9, hu]
    by_cases h : k < 128 <;> simp only [h] <;> rfl
  generalize cC.res.toState s = t1 at *
  by_cases c1 : k < 128
  · rw [if_pos c1] at p1
    have e9 : t1.getReg .x9 = BitVec.ofNat 64 k := (k1 .x9 (by decide)).trans h9
    have e22 : t1.getReg .x22 = 2663#64 := (k1 .x22 (by decide)).trans h22
    have g2 := go_sym cD 2 (by decide) (by decide) t1 p1 (by simp [Result.obligs, cD.res, Oblig.all])
    have k2 : RegsPreserved [.x5] t1 (cD.res.toState t1) := SymState.regsPreserved (by decide) t1 _
    have hm2 : ∀ a, (cD.res.toState t1).getMem a = t1.getMem a := fun _ => rfl
    have e5 : (cD.res.toState t1).getReg .x5 = BitVec.ofNat 64 (2663 + k / 8) := by
      simp only [Result.toState_getReg, cD.res, RegFile.get, E.eval, BinOp.eval, e9, e22]
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shr_ofNat_eq k 3 (by omega), show 2 ^ 3 = 8 from rfl,
          show (2663#64 : Word) = BitVec.ofNat 64 2663 from rfl, bv_ofNat_add]
    have p2 : (cD.res.toState t1).pc = PU 57 := rfl
    generalize cD.res.toState t1 = t2 at *
    have hf : fetch verifyImage t2 = some (.base (.LBU .x6 .x5 0#12)) := by
      have hp2 : t2.pc = VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 57) := by rw [p2]; rfl
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 57 0x0002c303#32 rfl t2 hp2]; rfl
    have haddr : t2.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (2663 + k / 8) := by rw [e5]; simp [signExtend12]
    have hval : accessValid (t2.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf hval
    have g3 : Go 1 t2 _ := ⟨1, 1, le_rfl, le_rfl, hstLbu⟩
    have hm12 : ∀ a, t2.getMem a = s.getMem a := fun a => (hm2 a).trans (hm1 a)
    have hraw2 : readBuffer t2 80 S_BYTES = sig := by
      rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      rw [readBuffer_getLsbD t2 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]; unfold MachineState.getByte; rw [hm12]
    refine ⟨_, byt sig (2583 + k / 8) 1, ((g1.trans g2).trans g3).mono (by decide), ?_, lt_trans (byt_lt sig _ 1) (by decide), ?_,
      mid_bit_eq sig N k c1, (k1.trans k2 (fun _ h => h) (by decide)).trans (fun r hr => by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide))]) (fun _ h => h) (fun _ h => h),
      fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm12]⟩
    · change t2.pc + 4#64 = PU 58; rw [p2]; rfl
    · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr,
          show 2663 + k / 8 = 80 + (2583 + k / 8) by omega]
      exact mid_byte_eq hraw2 (2583 + k / 8) (by unfold S_BYTES; omega)
  · rw [if_neg c1] at p1
    refine ⟨t1, bitT sig N, g1.mono (by decide), p1, b5, v6_1, ?_, k1, hm1⟩
    unfold bitW
    rw [if_neg (by omega), if_neg c1, show k % 8 = k - 128 by omega]

set_option maxHeartbeats 800000 in
theorem chain_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 133) (s : MachineState)
    (h : ChainI s0 sp sig N k s) : ∃ t, Go 127 s t ∧ ChainI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  let j := cA.res.toState s
  have g1 := go_sym cA 1 (by decide) (by decide) s hpc trivial
  have kj : RegsPreserved [.x25] s j := SymState.regsPreserved rfl s _
  have j20 : j.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k) := h.s4
  have j23 : j.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (16 + k)) := h.s7
  have j8 : j.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k) := h.s0
  have jraw : readBuffer j 80 S_BYTES = sig := h.fr.raw
  have validRead : accessValid (j.getReg .x23) 8 = true := by
    rw [j23]; exact valid8 (by omega) (by omega)
  have validLow : accessValid (j.getReg .x20) 8 = true := by
    rw [j20]; exact valid8 (by omega) (by omega)
  have validHigh : accessValid (j.getReg .x20 + 8#64) 8 = true := by
    rw [j20, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
    exact valid8 (by omega) (by omega)
  obtain ⟨t4, g4, p4, w8_4, k4, spill4, high4, m4⟩ :=
    rowRecipe_run j rfl sig jraw (80 + 15 * k) 57 (by omega) (by decide)
      j8 h.width validRead validLow validHigh
      (by rw [j20, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [j20, j23]; intro he; have hh := (onat_inj (by omega) (by omega)).mp he; omega)
  have p4' : t4.pc = PU 52 := by
    rw [p4]; simp [j, Result.toState_getReg, cA.res, RegFile.get, E.eval]
  have hd : j.getMem (j.getReg .x23) = BitVec.ofNat 64 (dig N (16 + k)) := by
    rw [j23]; exact h.digs _ (by omega) (by omega)
  have frame4 : MemEqOutside [(0x2000 + 32 * k, 0x2000 + 32 * k + 16)] s t4 := by
    intro x haway
    rw [m4, j20, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
    have away (i : Nat) (hi : i < 16) : x ≠ BitVec.ofNat 64 (0x2000 + 32 * k + i) := by
      intro hx
      have hout := haway (0x2000 + 32 * k, 0x2000 + 32 * k + 16) List.mem_cons_self
      rw [hx, bv_ofNat_toNat_of_lt (by omega)] at hout
      omega
    rw [if_neg (away 8 (by decide)), if_neg (by simpa using away 0 (by decide))]
    rfl
  have k14 := kj.trans k4  (c := .x25 :: recipeClob) (by decide) (by decide)
  have f4 := h.fr.next hsp k14 (by decide) frame4 (by simp only [List.mem_singleton, forall_eq]; omega)
  obtain ⟨t5, v6, g5, p5, hv6lt, h6_5, hbit5, k5, m5⟩ := bit_sel sig N k hk t4 p4' f4.raw
    ((k14 _ (by decide)).trans h.s1) ((k14 _ (by decide)).trans h.s5) ((k14 _ (by decide)).trans h.s6)
  have k15 := k14.trans k5  (c := [.x5, .x6, .x25] ++ recipeClob) (by decide) (by decide)
  have h8 := (k5 .x8 (by decide)).trans w8_4
  have h9 := (k15 .x9 (by decide)).trans h.s1
  have h10 := (k5 .x10 (by decide)).trans high4
  rw [hd, show 80 + 15 * k + 8 - 80 = 15 * k + 8 by omega, show 57 / 8 = 7 by decide, byt_hi7] at h10
  have h18 := (k15 .x18 (by decide)).trans h.s2
  have h20 := (k15 .x20 (by decide)).trans h.s4
  have h23 := (k15 .x23 (by decide)).trans h.s7
  have h28 := (k5 .x28 (by decide)).trans (spill4.trans hd)
  have g6 := go_sym cG 12 (by decide) (by decide) t5 p5 (by
    simp only [Result.obligs, cG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h20, bv_ofNat_add, and_true]
    exact ⟨valid8 (by omega) (by omega), valid8 (by omega) (by omega)⟩)
  have hL := byt_lt sig (15 * k) 15
  have hD := dig_lt N (i := 16 + k) (by omega)
  have hD' := (smallRad_le (16 + k) (by omega)).2.2.1 (by omega)
  have hA : byt sig (15 * k) 15 / 2 ^ 64 < 2 ^ 56 := by omega
  have h7_eq : BitVec.ofNat 64 k &&& 7#64 = BitVec.ofNat 64 (k % 8) := by
    rw [show (7#64 : Word) = BitVec.ofNat 64 (2 ^ 3 - 1) from rfl, bv_and_mask_eq _ 3 (by decide), bv_ofNat_toNat_of_lt (by omega)]; rfl
  have eb : (BitVec.ofNat 64 v6 >>> ((BitVec.ofNat 64 k &&& 7#64).toNat % 64)) &&& 1#64 = BitVec.ofNat 64 (bitW sig N k % 2) := by
    rw [h7_eq, srl_num _ _ hv6lt (by omega), show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask_eq _ 1 (by decide),
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hv6lt), pow_one, hbit5]
  have e2 : (BitVec.ofNat 64 (byt sig (15 * k) 15 / 2 ^ 64) ||| BitVec.ofNat 64 (bitW sig N k % 2) <<< 56) ||| BitVec.ofNat 64 (dig N (16 + k)) <<< 57 =
      BitVec.ofNat 64 (slot1 sig N k) := by
    rw [or_glue hA (by decide), or_glue (by omega) (by decide), slot1]
  have e3 : BitVec.ofNat 64 (dig N (16 + k)) >>> 7 = BitVec.ofNat 64 (slot2 N k) := by
    rw [bv_shr_ofNat_eq _ _ (by omega), slot2]
  have m6 : ∀ x, (cG.res.toState t5).getMem x = if x = BitVec.ofNat 64 (0x2000 + 32 * k + 16) then BitVec.ofNat 64 (slot2 N k) else
      if x = BitVec.ofNat 64 (0x2000 + 32 * k + 8) then BitVec.ofNat 64 (slot1 sig N k) else
      if x = BitVec.ofNat 64 (0x2000 + 32 * k) then BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64) else s.getMem x := fun x => by
    rw [← e2, ← e3, ← eb]
    simp only [Result.toState_getMem, cG.res, memEval, Addr.eval, E.eval, BinOp.eval, h20, h28, h6_5, h9, h10, bv_ofNat_add]
    by_cases second : x = BitVec.ofNat 64 (0x2000 + 32 * k + 16)
    · rw [if_pos second, if_pos second]; rfl
    rw [if_neg second, if_neg second]
    by_cases first : x = BitVec.ofNat 64 (0x2000 + 32 * k + 8)
    · rw [if_pos first, if_pos first]
      change (_ ||| _) ||| _ = (_ ||| _) ||| _
      rw [BitVec.or_assoc, BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 (dig N (16 + k)) <<< 57)]
      rfl
    rw [if_neg first, if_neg first, m5, m4, j20, hd, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl,
      bv_ofNat_add, if_neg first, show 80 + 15 * k - 80 = 15 * k by omega, byt_lo8]
    rfl
  obtain ⟨m, q0, q1, q2⟩ := slot_stores (by omega) m6
  have k6 : RegsPreserved [.x6, .x7, .x9, .x10, .x20, .x23, .x29] t5 (cG.res.toState t5) := SymState.regsPreserved (by decide) t5 _
  have k16 := k15.trans k6 (c := [.x5, .x6, .x7, .x9, .x10, .x20, .x23, .x25, .x29] ++ recipeClob) (by decide) (by decide)
  have hu : (BitVec.ofNat 64 (k + 1)).ult 133#64 = decide (k + 1 < 133) := onat_ult (by omega) (by decide)
  refine ⟨_, (((g1.trans g4).trans g5).trans g6).mono (by decide), h.toSlotI.next hsp (by omega) k16 (by decide) ?_ ?_ m q0 q1 q2, ?_, ?_,
    (k16 _ (by decide)).trans h.s2, (k16 _ (by decide)).trans h.s5, (k16 _ (by decide)).trans h.s6, ?_, (k16 _ (by decide)).trans h.width⟩
  · rw [(k6 .x8 (by decide)).trans h8]
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h20, bv_ofNat_add]
  · simp only [Result.toState_pc, cG.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 133 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h23, bv_ofNat_add]; congr 1

/-- The loop. -/
theorem slots_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sp sig N 0 s) : ∃ t, Go 16891 s t ∧ ChainI s0 sp sig N 133 t :=
  Go.loop (n := 133) (a := 127) (fun _ hi s hs => chain_step hsp hi s hs) h

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackSlots

section -- UnpackTail
/-! # Lane U: counters, salt, bit setup (37 through 56), carried remainders (76 through 84), test & epilogue -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Indices 37 through 56 -/

shrincs_block eP := symRun {} (ucut 35 4) (PU 35) 29
shrincs_block eE := symRun {} (ucut 39 5) (PU 39) 5
shrincs_block eG := symRun {} (ucut 44 7) (PU 44) 7

/-- Digits, constants and frame between the loops. -/
structure MidI (s0 : MachineState) (sp : Nat) (sig : Sig) (N : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  s3 : t.getReg .x19 = 0x2000#64
  digs : Digs15 t N

theorem MidI.next {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} {s t : MachineState} (h : MidI s0 sp sig N s)
    {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    {rs : List (Nat × Nat)} (hm : MemEqOutside rs s t) (hrs : ∀ r ∈ rs, 0x1060 ≤ r.1 ∧ r.2 ≤ 0x1070 ∨ 0x1090 ≤ r.1 ∧ r.2 ≤ 0x10e0) : MidI s0 sp sig N t where
  fr := h.fr.next hsp hr hc.1 hm fun r hr => .inl (hrs r hr)
  s3 := (hr _ hc.2).trans h.s3
  digs := h.digs.keep hm fun r hr => by have := hrs r hr; omega

/-- Digit `i` loaded at a fixed offset from `s3`. -/
theorem MidI.at {s0 : MachineState} {sp : Nat} {sig : Sig} {N : Nat} {t : MachineState} (h : MidI s0 sp sig N t) (i : Nat) (hi : i < 185) (h15 : i ≠ 15) :
    t.getMem (t.getReg .x19 + (18446744073709550080#64 + BitVec.ofNat 64 (8 * i))) = BitVec.ofNat 64 (dig N i) := by
  rw [h.s3, ← BitVec.add_assoc, show (0x2000#64 : Word) + 18446744073709550080#64 = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, h.digs i hi h15]

theorem dig_zero_lt4 (N l : Nat) (hl : l < 4) : dig N l = 0 := by
  have hr : smallRad.getD l 0 = 1 := by interval_cases l <;> decide
  rw [dig, hr, Nat.mod_one]

/-- The final partial stream byte, as `lbu` reads it, contains six stream bits followed by two chain bits. -/
theorem last_byte {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) : (extractByte (t.getMem 2584#64) 5).zeroExtend 64 = BitVec.ofNat 64 (byt sig 2509 1) := by
  have e : (extractByte (t.getMem 2584#64) 5) = t.getByte 2589#64 := rfl
  have hb : (t.getByte 2589#64).toNat = byt sig 2509 1 := by
    rw [byt, ← rb_num h 2509 1 (by decide)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
    by_cases hi : i < 8
    · rw [readBuffer_getLsbD t (80 + 2509) 1 i hi, show 80 + 2509 + i / 8 = 2589 by omega, Nat.mod_eq_of_lt hi]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have := byt_lt sig 2509 1
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

/-- The high bits of chain-like values 128 through 132, in `s5`, start with the two chain bits from the partial stream byte and continue with digit 14. -/
theorem bit_load {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hpc : s.pc = PU 35) : ∃ t, Go 8 s t ∧ t.pc = PU 39 ∧ MidI s0 sp sig N t ∧ t.getReg .x21 = BitVec.ofNat 64 (bitT sig N) ∧
      t.getMem 0x1a78#64 = BitVec.ofNat 64 (byt sig 2509 1 % 16) ∧
      MemEqOutside [(0x1a78, 0x1a80)] s t := by
  have v := h.at 14 (by decide) (by decide)
  have w := last_byte h.fr.raw
  have hB := byt_lt sig 2509 1
  have g1 := go_sym eP 8 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, eP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, h.fr.gp, and_true]; decide)
  set t := eP.res.toState s with ht
  have hsalt : (extractByte (s.getMem 2584#64) 5).zeroExtend 64 &&& 15#64 = BitVec.ofNat 64 (byt sig 2509 1 % 16) := by
    rw [w, show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
      bv_and_mask_eq _ 4 (by decide), bv_ofNat_toNat_of_lt (by omega)]; rfl
  have hm : ∀ a, t.getMem a = if a = 0x1a78#64 then BitVec.ofNat 64 (byt sig 2509 1 % 16) else s.getMem a := fun a => by
    simp only [ht, Result.toState_getMem, eP.res, memEval, Addr.eval, E.eval, BinOp.eval, h.s3, h.fr.gp,
      show (0x2000#64 : Word) + 18446744073709550200#64 = 0x1a78#64 from rfl]
    change (if a = 0x1a78#64 then (extractByte (s.getMem 2584#64) 5).zeroExtend 64 &&& 15#64 else s.getMem a) = _
    rw [hsalt]
  have hmo : MemEqOutside [(0x1a78, 0x1a80)] s t := store_frame (p := 0x1a78) hm (by decide)
  have kr : RegsPreserved [.x6, .x7, .x21] s t := SymState.regsPreserved (by decide) s _
  have fr1 : Fr s0 sp sig t := h.fr.next hsp kr (by decide) hmo (by simp)
  have d1 : Digs15 t N := fun i hi h15 => by
    rw [hm, if_neg (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; change _ = 0x1a78 at this; omega)]
    exact h.digs i hi h15
  refine ⟨t, g1, rfl, ⟨fr1, (kr .x19 (by decide)).trans h.s3, d1⟩, ?_, by rw [hm, if_pos rfl], hmo⟩
  have e : t.getReg .x21 = s.getMem (s.getReg .x19 + (18446744073709550080#64 + BitVec.ofNat 64 (8 * 14))) := by
    simp only [ht, Result.toState_getReg, eP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h.fr.gp]; rfl
  rw [e, v, bitT]

/-- The stores affect only the two words of the destination row. -/
theorem row_store_frame {s t : MachineState} {p : Nat} {lo hi : Word} (hp : p + 16 < 2 ^ 64)
    (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (p + 8) then hi
      else if a = BitVec.ofNat 64 p then lo else s.getMem a) :
    MemEqOutside [(p, p + 16)] s t := by
  intro a ha
  have away (i : Nat) (hi : i < 16) : a ≠ BitVec.ofNat 64 (p + i) := by
    intro e
    have := ha _ List.mem_cons_self
    rw [e, bv_ofNat_toNat_of_lt (by omega)] at this
    omega
  rw [hm, if_neg (away 8 (by decide)), if_neg (by simpa using away 0 (by decide))]

theorem mid_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hctr0 : ∀ l < 4, s0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64)
    (hpc : s.pc = PU 35) : ∃ t, Go 104 s t ∧ ChainI s0 sp sig N 0 t := by
  obtain ⟨t0, g0, p0, i0, a0, hs4, m0⟩ := bit_load hsp s h hpc
  have hc : ∀ l < 4, t0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l) := fun l hl => by
    rw [dig_zero_lt4 N l hl, m0 _ (by simp only [List.mem_singleton, forall_eq]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), h.fr.mem _ (by
      intro r hr
      simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [bv_ofNat_toNat_of_lt (by omega)]
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega), hctr0 l hl]
  let j := eE.res.toState t0
  have gj := go_sym eE 5 (by decide) (by decide) t0 p0 trivial
  have rj : RegsPreserved [.x8, .x20, .x23, .x25, .x26] t0 j := SymState.regsPreserved rfl t0 _
  have j20 : j.getReg .x20 = 0x1060#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.fr.gp]
  have j23 : j.getReg .x23 = 0x1a78#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.s3]
  have j8 : j.getReg .x8 = 2652#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.fr.gp]
  obtain ⟨t, gt, ret, cursor, rt, _, _, stores⟩ :=
    rowRecipe_run j rfl sig i0.fr.raw 2652 24 (by decide) (by decide) j8 rfl
      (by rw [j23]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20, j23]; decide)
  have spill : j.getMem 0x1a78#64 = BitVec.ofNat 64 (byt sig 2509 1 % 16) := hs4
  have joined := or_glue (byt_lt sig 2580 3) (b := byt sig 2509 1 % 16) (by decide : 24 < 64)
  have hm : ∀ a, t.getMem a = if a = 0x1068#64 then BitVec.ofNat 64 (byt sig 2580 3 + (byt sig 2509 1 % 16) * 2 ^ 24)
      else if a = 0x1060#64 then BitVec.ofNat 64 (byt sig 2572 8) else t0.getMem a := by
    intro a; rw [stores, j20, j23, spill]; exact congrArg (fun w => if a = 0x1068#64 then w else _) joined
  have kept := rj.trans rt (c := [.x20, .x23, .x25, .x26] ++ recipeClob) (by decide) (by decide)
  have mt := i0.next hsp kept (by decide) (row_store_frame (p := 0x1060) (by decide) hm) (by simp)
  have ht : t.pc = PU 44 := by
    rw [ret]; simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval]
  let u := eG.res.toState t
  have gu := go_sym eG 7 (by decide) (by decide) t ht trivial
  have ru : RegsPreserved [.x8, .x9, .x18, .x20, .x22, .x23, .x26] t u := SymState.regsPreserved rfl t _
  have mu := mt.next hsp ru (by decide) (rs := []) (fun a _ => rfl) (by simp)
  refine ⟨u, (((g0.trans gj).trans gt).trans gu).mono (by decide),
    ⟨mu.fr, rfl, mu.s3, rfl, mu.digs, fun i hi => absurd hi (by omega), ⟨?_, ?_, fun l hl => ?_⟩⟩, rfl, rfl, rfl,
    (ru _ (by decide)).trans ((kept _ (by decide)).trans a0), ?_, ?_, rfl⟩
  · change t.getMem 0x1060#64 = _; rw [hm, if_neg (by decide), if_pos rfl]
  · change t.getMem 0x1068#64 = _; rw [hm, if_pos rfl]
  · change t.getMem _ = _; rw [hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), hc l hl]
  · simp [u, Result.toState_getReg, eG.res, RegFile.get, E.eval, cursor]
  · simp [u, Result.toState_getReg, eG.res, RegFile.get, E.eval, BinOp.eval, mt.s3]

/-! ### Carried remainders (PR 898 layout, read by the stub `CODE_vf_p898[21..]` at `0x22a0`) -/

shrincs_block rA := symRun {} (ucut 70 6) (PU 70) 6

/-- Address of instruction `k` of the remainder stub (`CODE_vf_p898` from index 21, at `0x22a0`). -/
abbrev PS (k : Nat) : Word := BitVec.ofNat 64 (0x2258 + 4 * k)
abbrev scut (k len : Nat) : List (BitVec 32) := (CODE_vf_p898.drop (21 + k)).take len

theorem codeS (k len : Nat) (h : k + len ≤ 22) : CodeAt verifyImage (PS k) (scut k len) := by
  have hlen : CODE_vf_p898.length = 43 := by decide +kernel
  have h1 := CodeAt.sub codeAt_VF_vf_p898 (21 + k) len (by omega)
  have h2 : VF_PC_vf_p898 + BitVec.ofNat 64 (4 * (21 + k)) = PS k := by
    rw [show VF_PC_vf_p898 = BitVec.ofNat 64 0x2204 from rfl, bv_ofNat_add]; congr 1; omega
  rwa [h2] at h1

theorem go_symS {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg (scut k len) (PS k) fuel = some r)
    (n : Nat) (h : k + len ≤ 22) (hn : r.steps ≤ n ∧ r.cycles ≤ n) (s : MachineState) (hpc : s.pc = PS k) (hobl : r.obligs s) : Go n s (r.toState s) :=
  ⟨_, _, hn.1, hn.2, symRun_sound hrun (codeS k len h) s hpc hobl⟩

shrincs_block sJ := symRun {} (scut 0 2) (PS 0) 2
shrincs_block sM := symRun {} (scut 2 3) (PS 2) 3
shrincs_block sT1 := symRun {} (scut 5 5) (PS 5) 5
shrincs_block sT2 := symRun {} (scut 10 11) (PS 10) 11
shrincs_block sX := symRun {} (scut 21 1) (PS 21) 1

/-- Remainder `k`: 105 bits from bit `4 + k` of signature byte `2509 + 13 k` (14 bytes hold them). -/
def carVal (sig : Sig) (k : Nat) : Nat := byt sig (2509 + 13 * k) 14 / 2 ^ (4 + k) % 2 ^ 105

theorem car_low (x d : Nat) (hd : 4 ≤ d ∧ d ≤ 7) :
    BitVec.ofNat 64 (x % 2 ^ 64) >>> d ||| BitVec.ofNat 64 (x / 2 ^ 64) <<< (64 - d) =
      BitVec.ofNat 64 (x / 2 ^ d % 2 ^ 105 % 2 ^ 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hi,
    show i < 105 by omega, decide_true, Bool.true_and]
  by_cases h : d + i < 64
  · simp [h, show i < 64 - d by omega, Nat.add_comm]
  · simp [h, show ¬ i < 64 - d by omega, show i - (64 - d) < 64 by omega,
      show i - (64 - d) + 64 = i + d by omega]

theorem car_high (x d : Nat) (hd : d ≤ 7) :
    (BitVec.ofNat 64 (x / 2 ^ 64) >>> d <<< 23) >>> 23 =
      BitVec.ofNat 64 (x / 2 ^ d % 2 ^ 105 / 2 ^ 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
    show ¬ 23 + i < 23 by omega, show 23 + i - 23 = i by omega]
  by_cases h : i < 41
  · simp [show d + i < 64 by omega, show 23 + i < 64 by omega, show i + 64 < 105 by omega,
      show d + i + 64 = i + 64 + d by omega]
  · simp [show ¬ 23 + i < 64 by omega, show ¬ i + 64 < 105 by omega]

theorem byt_lo8' (sig : Sig) (j : Nat) : byt sig j 8 = byt sig j 14 % 2 ^ 64 := by
  have h := byt_sub sig j 14 0 8 (by decide)
  simpa using h

theorem byt_hi6 (sig : Sig) (j : Nat) : byt sig (j + 8) 6 = byt sig j 14 / 2 ^ 64 := by
  have h := byt_sub sig j 14 8 6 (by decide)
  have hlt := byt_lt sig j 14
  have hq : byt sig j 14 / 2 ^ 64 < 2 ^ 48 := by omega
  rw [h, show 8 * 8 = 64 from rfl, show 8 * 6 = 48 from rfl, Nat.mod_eq_of_lt hq]

/-- Remainders `0 .. k - 1` are in memory. -/
def Cars (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ c < k,
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c)) = BitVec.ofNat 64 (carVal sig c % 2 ^ 64) ∧
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c + 8)) = BitVec.ofNat 64 (carVal sig c / 2 ^ 64 + dig N (10 + c) * 2 ^ 41)

structure CarI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends MidI s0 sp sig N t where
  slots : Slots t sig N 133
  hd : Hd t sig N
  pc : t.pc = (if k < 4 then PS 0 else PS 21)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2590 + 13 * k)
  s2 : t.getReg .x18 = 0x10e0#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * k)
  s7 : t.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (10 + k))
  width : t.getReg .x26 = BitVec.ofNat 64 (4 + k)
  cars : Cars t sig N k

theorem car_start {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sp sig N 133 s) : ∃ t, Go 6 s t ∧ CarI s0 sp sig N 0 t := by
  have g := go_sym rA 6 (by decide) (by decide) s h.pc (by simp [Result.obligs, rA.res, Oblig.all])
  have k1 : RegsPreserved [.x8, .x18, .x20, .x23, .x26] s (rA.res.toState s) := SymState.regsPreserved (by decide) s _
  refine ⟨_, g, ⟨h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), h.s3, h.digs⟩, h.slots, ⟨h.hd.r0, h.hd.r1, h.hd.ctr⟩, rfl, ?_, ?_, ?_, ?_, rfl,
    fun c hc => absurd hc (by omega)⟩
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.s3]; rfl

/-- The tail of one remainder: splice the two reads at bit offset `x26`, add the digit at bit 41, store, step, branch. -/
theorem carTail_run (s : MachineState) (pc : s.pc = PS 5)
    (readOk : accessValid (s.getReg .x23) 8 = true)
    (lowOk : accessValid (s.getReg .x20) 8 = true) (highOk : accessValid (s.getReg .x20 + 8#64) 8 = true)
    (separate : s.getReg .x23 ≠ s.getReg .x20) :
    ∃ t, Go 16 s t ∧
      t.pc = (if (s.getReg .x20 + 16#64).ult (s.getReg .x18) then PS 0 else PS 21) ∧
      t.getReg .x20 = s.getReg .x20 + 16#64 ∧ t.getReg .x23 = s.getReg .x23 + 8#64 ∧ t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      RegsPreserved [.x6, .x10, .x20, .x23, .x26, .x28, .x30] s t ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x20 + 8#64 then
          ((s.getReg .x10 >>> ((s.getReg .x26).toNat % 64)) <<< 23) >>> 23 ||| (s.getMem (s.getReg .x23) <<< 41)
        else if a = s.getReg .x20 then
          (s.getReg .x30 >>> ((s.getReg .x26).toNat % 64)) ||| (s.getReg .x10 <<< ((0#64 - s.getReg .x26).toNat % 64))
        else s.getMem a := by
  have valid1 : sT1.res.obligs s := by
    simp only [Result.obligs, sT1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    first | exact lowOk | exact ⟨lowOk⟩ | simpa using lowOk
  let u := sT1.res.toState s
  have g1 := go_symS sT1 5 (by decide) (by decide) s pc valid1
  have u20 : u.getReg .x20 = s.getReg .x20 := rfl
  have u23 : u.getReg .x23 = s.getReg .x23 := rfl
  have u18 : u.getReg .x18 = s.getReg .x18 := rfl
  have u26 : u.getReg .x26 = s.getReg .x26 := rfl
  have u10 : u.getReg .x10 = s.getReg .x10 := rfl
  have upc : u.pc = PS 10 := by simp [u, Result.toState_pc, sT1.res, E.eval] <;> rfl
  have umem : ∀ a, u.getMem a = if a = s.getReg .x20 then
      (s.getReg .x30 >>> ((s.getReg .x26).toNat % 64)) ||| (s.getReg .x10 <<< ((0#64 - s.getReg .x26).toNat % 64))
      else s.getMem a := by
    intro a
    simp [u, Result.toState_getMem, Result.toState_getReg, sT1.res, RegFile.get, memEval, Addr.eval, E.eval, BinOp.eval]
  have valid2 : sT2.res.obligs u := by
    simp only [Result.obligs, sT2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, u20, u23]
    first | exact ⟨highOk, readOk⟩ | exact ⟨readOk, highOk⟩
  let t := sT2.res.toState u
  have g2 := go_symS sT2 11 (by decide) (by decide) u upc valid2
  have r1 : RegsPreserved [.x6, .x30] s u := SymState.regsPreserved rfl s _
  have r2 : RegsPreserved [.x10, .x20, .x23, .x26, .x28] u t := SymState.regsPreserved rfl u _
  refine ⟨t, (g1.trans g2).mono (by decide), ?_, ?_, ?_, ?_,
    r1.trans r2 (c := [.x6, .x10, .x20, .x23, .x26, .x28, .x30]) (by decide) (by decide), ?_⟩
  · simp [t, Result.toState_pc, sT2.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, u20, u18]
  · simp [t, Result.toState_getReg, sT2.res, RegFile.get, E.eval, BinOp.eval, u20]
  · simp [t, Result.toState_getReg, sT2.res, RegFile.get, E.eval, BinOp.eval, u23]
  · simp [t, Result.toState_getReg, sT2.res, RegFile.get, E.eval, BinOp.eval, u26]
  · intro a
    have hx : u.getMem (s.getReg .x23) = s.getMem (s.getReg .x23) := by rw [umem, if_neg separate]
    simp [t, Result.toState_getMem, Result.toState_getReg, sT2.res, RegFile.get,
      memEval, Addr.eval, E.eval, BinOp.eval, u20, u23, u26, u10, hx]
    by_cases hit : a = s.getReg .x20 + 8#64
    · simp [hit]
    · simp [hit, umem]

theorem srl_reg (x : Nat) (d : Nat) (hd : d < 64) : (BitVec.ofNat 64 d).toNat % 64 = d := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega), Nat.mod_eq_of_lt hd]

theorem neg_reg (d : Nat) (hd : 4 ≤ d ∧ d ≤ 7) : (0#64 - BitVec.ofNat 64 d).toNat % 64 = 64 - d := by
  rcases hd with ⟨h1, h2⟩
  interval_cases d <;> rfl

theorem car_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 4) (s : MachineState)
    (h : CarI s0 sp sig N k s) : ∃ t, Go 114 s t ∧ CarI s0 sp sig N (k + 1) t := by
  have hpc : s.pc = PS 0 := by have e := h.pc; rwa [if_pos hk] at e
  -- `addi x8, x8, -1 ; jal ra, load_le_bytes` (8 bytes)
  let j := sJ.res.toState s
  have gJ := go_symS sJ 2 (by decide) (by decide) s hpc trivial
  have rJ : RegsPreserved [.x1, .x8] s j := SymState.regsPreserved rfl s _
  have j8 : j.getReg .x8 = BitVec.ofNat 64 (2589 + 13 * k) := by
    have e : j.getReg .x8 = s.getReg .x8 + 18446744073709551615#64 := by
      simp [j, Result.toState_getReg, sJ.res, RegFile.get, E.eval, BinOp.eval]
    rw [e, h.s0, show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, sub_imm _ _ (by omega) (by omega)]
    congr 1; omega
  have jpc : j.pc = VF_PC_load_le_bytes := by simp [j, Result.toState_pc, sJ.res, E.eval] <;> rfl
  have jraw : readBuffer j 80 S_BYTES = sig := h.fr.raw
  obtain ⟨u, gU, upc, u10, u8, rU, mU⟩ := call_load8_r3 j jpc sig jraw (2589 + 13 * k) (by omega) j8
  have upc' : u.pc = PS 2 := by
    rw [upc]; simp [j, Result.toState_getReg, sJ.res, RegFile.get, E.eval] <;> rfl
  -- `mv x30, x10 ; li x11, 6 ; jal ra, load_le_bytes + 4`
  let v := sM.res.toState u
  have gV := go_symS sM 3 (by decide) (by decide) u upc' trivial
  have rV : RegsPreserved [.x1, .x11, .x30] u v := SymState.regsPreserved rfl u _
  have v30 : v.getReg .x30 = BitVec.ofNat 64 (byt sig (2509 + 13 * k) 8) := by
    have e : v.getReg .x30 = u.getReg .x10 := by simp [v, Result.toState_getReg, sM.res, RegFile.get, E.eval, BinOp.eval]
    rw [e, u10]; congr 2; omega
  have v11 : v.getReg .x11 = BitVec.ofNat 64 6 := by simp [v, Result.toState_getReg, sM.res, RegFile.get, E.eval, BinOp.eval] <;> rfl
  have v8 : v.getReg .x8 = BitVec.ofNat 64 (2589 + 13 * k + 8) := (rV .x8 (by decide)).trans u8
  have vpc : v.pc = VF_PC_load_le_bytes + 4#64 := by simp [v, Result.toState_pc, sM.res, E.eval] <;> rfl
  have vraw : readBuffer v 80 S_BYTES = sig := by
    rw [← jraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD v 80 S_BYTES b hb, readBuffer_getLsbD j 80 S_BYTES b hb]; unfold MachineState.getByte
    rw [show v.getMem _ = u.getMem _ from rfl, mU]
  obtain ⟨w, gW, wpc, w10, w8, rW, mW⟩ := call_llb_r3 v vpc sig vraw (2589 + 13 * k + 8) 6 (by decide) (by decide) (by omega) v8 v11
  have wpc' : w.pc = PS 5 := by
    rw [wpc]; simp [v, Result.toState_getReg, sM.res, RegFile.get, E.eval] <;> rfl
  have k1 := rJ.trans rU (c := [.x1, .x8] ++ load8R3Clob) (by decide) (by decide)
  have k2 := k1.trans rV (c := [.x1, .x8] ++ load8R3Clob ++ [.x1, .x11, .x30]) (by decide) (by decide)
  have keepUW := k2.trans rW (c := [.x1, .x8] ++ load8R3Clob ++ [.x1, .x11, .x30] ++ llbR3Clob) (by decide) (by decide)
  have w20 : w.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * k) := (keepUW .x20 (by decide)).trans h.s4
  have w23 : w.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (10 + k)) := (keepUW .x23 (by decide)).trans h.s7
  have w26 : w.getReg .x26 = BitVec.ofNat 64 (4 + k) := (keepUW .x26 (by decide)).trans h.width
  have w18 : w.getReg .x18 = 0x10e0#64 := (keepUW .x18 (by decide)).trans h.s2
  have w30 : w.getReg .x30 = BitVec.ofNat 64 (byt sig (2509 + 13 * k) 8) := (rW .x30 (by decide)).trans v30
  have w10' : w.getReg .x10 = BitVec.ofNat 64 (byt sig (2509 + 13 * k + 8) 6) := by rw [w10]; congr 2; omega
  have mSW : ∀ a, w.getMem a = s.getMem a := fun a => (mW a).trans ((show v.getMem a = u.getMem a from rfl).trans ((mU a).trans rfl))
  obtain ⟨t, gT, tpc, t20, t23, t26, rT, mT⟩ := carTail_run w wpc'
    (by rw [w23]; exact valid8 (by omega) (by omega)) (by rw [w20]; exact valid8 (by omega) (by omega))
    (by rw [w20, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]; exact valid8 (by omega) (by omega))
    (by rw [w20, w23]; intro e; have he := (onat_inj (by omega) (by omega)).mp e; omega)
  -- values
  set x := byt sig (2509 + 13 * k) 14 with hx
  have hlo : (w.getReg .x30 >>> ((w.getReg .x26).toNat % 64)) ||| (w.getReg .x10 <<< ((0#64 - w.getReg .x26).toNat % 64)) =
      BitVec.ofNat 64 (carVal sig k % 2 ^ 64) := by
    rw [w30, w10', w26, srl_reg x _ (by omega), neg_reg _ (by omega), byt_lo8', byt_hi6, ← hx]
    exact car_low x (4 + k) (by omega)
  have dg : s.getMem (BitVec.ofNat 64 (0x1a00 + 8 * (10 + k))) = BitVec.ofNat 64 (dig N (10 + k)) := h.digs _ (by omega) (by omega)
  have hhi : ((w.getReg .x10 >>> ((w.getReg .x26).toNat % 64)) <<< 23) >>> 23 ||| (w.getMem (w.getReg .x23) <<< 41) =
      BitVec.ofNat 64 (carVal sig k / 2 ^ 64 + dig N (10 + k) * 2 ^ 41) := by
    rw [w10', w26, srl_reg x _ (by omega), byt_hi6, ← hx, car_high x (4 + k) (by omega), w23, mSW, dg]
    have hc : x / 2 ^ (4 + k) % 2 ^ 105 / 2 ^ 64 < 2 ^ 41 := by
      have := Nat.mod_lt (x / 2 ^ (4 + k)) (show 0 < 2 ^ 105 by positivity); omega
    exact or_glue hc (by decide)
  have hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (0x10a0 + 16 * k + 8) then
      BitVec.ofNat 64 (carVal sig k / 2 ^ 64 + dig N (10 + k) * 2 ^ 41) else
      if a = BitVec.ofNat 64 (0x10a0 + 16 * k) then BitVec.ofNat 64 (carVal sig k % 2 ^ 64) else s.getMem a := by
    intro a
    rw [mT, hhi, hlo, w20, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add, mSW]
  have hf := row_store_frame (by omega) hm
  have kept : RegsPreserved (([.x1, .x8] ++ load8R3Clob ++ [.x1, .x11, .x30] ++ llbR3Clob) ++ [.x6, .x10, .x20, .x23, .x26, .x28, .x30]) s t :=
    keepUW.trans rT (c := ([.x1, .x8] ++ load8R3Clob ++ [.x1, .x11, .x30] ++ llbR3Clob) ++ [.x6, .x10, .x20, .x23, .x26, .x28, .x30]) (by decide) (by decide)
  have mt := h.toMidI.next hsp kept (by decide) hf (by simp only [List.mem_singleton, forall_eq]; omega)
  have hu : (BitVec.ofNat 64 (0x10a0 + 16 * k + 16)).ult 0x10e0#64 = decide (0x10a0 + 16 * k + 16 < 0x10e0) := onat_ult (by omega) (by decide)
  refine ⟨t, ((((gJ.trans gU).trans gV).trans gW).trans gT).mono (by decide), mt,
    h.slots.keep le_rfl hf (by simp only [List.mem_singleton, forall_eq]; omega),
    h.hd.keep hf (by simp only [List.mem_singleton, forall_eq]; omega), ?_, ?_, (kept _ (by decide)).trans h.s2, ?_, ?_, ?_, fun c hc => ?_⟩
  · rw [tpc, w20, w18, show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, bv_ofNat_add, hu]
    by_cases h : k + 1 < 4
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · rw [rT .x8 (by decide), w8]; congr 1; omega
  · rw [t20, w20, show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, bv_ofNat_add]; congr 1
  · rw [t23, w23, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]; congr 1 <;> omega
  · rw [t26, w26, show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]; exact congrArg _ (by omega)
  · rw [hm, hm]
    by_cases hck : c = k
    · subst hck
      exact ⟨by rw [if_neg (by rw [onat_inj] <;> omega), if_pos rfl], by rw [if_pos rfl]⟩
    · rw [if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
      exact h.cars c (by omega)

/-! ### Top remainder and fallthrough to the verifier -/

shrincs_block uA := symRun {} (ucut 76 4) (PU 76) 4

theorem top_run0 {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (hM : MidI s0 sp sig N s) (hS : Slots s sig N 133) (hH : Hd s sig N) (hC : Cars s sig N 4) (hpc : s.pc = PU 76)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 2642) (h20 : s.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * 4)) : ∃ t, Go 82 s t ∧ t.pc = VF_PC_vf_start + 4#64 ∧ MidI s0 sp sig N t ∧ Slots t sig N 133 ∧ Hd t sig N ∧ Cars t sig N 4 ∧
      t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2562 8) ∧ t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) := by
  let j := uA.res.toState s
  have gj := go_sym uA 4 (by decide) (by decide) s hpc trivial
  have rj : RegsPreserved [.x20, .x23, .x25, .x26] s j := SymState.regsPreserved rfl s _
  have j20 : j.getReg .x20 = 0x1090#64 := by
    simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, BinOp.eval, h20]
  have j23 : j.getReg .x23 = 0x1a48#64 := by
    simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, BinOp.eval, hM.s3]
  obtain ⟨t, g, pc, _, rt, _, _, stores⟩ := rowRecipe_run j rfl sig hM.fr.raw 2642 16 (by decide) (by decide) h8 rfl
    (by rw [j23]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20, j23]; decide)
  have dig9 : j.getMem 0x1a48#64 = BitVec.ofNat 64 (dig N 9) := hM.digs 9 (by decide) (by decide)
  have hm : ∀ a, t.getMem a = if a = 0x1098#64 then BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16)
      else if a = 0x1090#64 then BitVec.ofNat 64 (byt sig 2562 8) else s.getMem a := by
    intro a; rw [stores, j20, j23, dig9]
    exact congrArg (fun w => if a = 0x1098#64 then w else _) (or_glue (byt_lt sig _ 2) (by decide))
  have hf := row_store_frame (p := 0x1090) (by decide) hm
  have kept := rj.trans rt (c := [.x20, .x23, .x25, .x26] ++ recipeClob) (by decide) (by decide)
  have mt := hM.next hsp kept (by decide) hf (by simp)
  refine ⟨t, (gj.trans g).mono (by decide), ?_, mt, hS.keep le_rfl hf (by simp), hH.keep hf (by simp), fun c hc => ?_, ?_, ?_⟩
  · rw [pc]; simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, VF_PC_vf_start]
  · rw [hm, hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega),
      if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
    exact hC c hc
  · rw [hm, if_neg (by decide), if_pos rfl]
  · rw [hm, if_pos rfl]

theorem top_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : CarI s0 sp sig N 4 s) : ∃ t, Go 83 s t ∧ t.pc = VF_PC_vf_start + 4#64 ∧ MidI s0 sp sig N t ∧ Slots t sig N 133 ∧ Hd t sig N ∧ Cars t sig N 4 ∧
      t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2562 8) ∧ t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) := by
  have hp : s.pc = PS 21 := h.pc
  have gX := go_symS sX 1 (by decide) (by decide) s hp trivial
  have r1 : RegsPreserved [] s (sX.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [] s (sX.res.toState s) := fun a _ => rfl
  have p1 : (sX.res.toState s).pc = PU 76 := by simp [Result.toState_pc, sX.res, E.eval] <;> rfl
  have hM := h.toMidI.next hsp r1 (by decide) m1 (by simp)
  obtain ⟨t, g, rest⟩ := top_run0 hsp (sX.res.toState s) hM (h.slots.keep le_rfl m1 (by simp)) (h.hd.keep m1 (by simp))
    (fun c hc => h.cars c hc) p1 ((r1 .x8 (by simp)).trans h.s0) ((r1 .x20 (by simp)).trans h.s4)
  exact ⟨t, (gX.trans g).mono (by decide), rest⟩

/-! ### Test and epilogue -/

shrincs_block zA := symRun {} (ucut 33 2) (PU 33) 29

/-- The test reads limb 0, which is 0 exactly when the number is below the product of the radices. -/
theorem test_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} (s : MachineState) (h : TriI s0 sp sig (smallN sig) 56 s) :
    ∃ t, Go 2 s t ∧ t.pc = (if smallN sig < smallRad.prod then PU 35 else 0xffc#64) ∧ MidI s0 sp sig (smallN sig) t := by
  have g := go_sym zA 2 (by decide) (by decide) s h.pc (by
    simp only [Result.obligs, zA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, and_true]; decide)
  have k1 : RegsPreserved [.x6] s (zA.res.toState s) := SymState.regsPreserved (by decide) s _
  have hl : s.getMem 0x1800#64 = BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) := by simpa using h.limbs.2 0 (by decide)
  refine ⟨_, g, ?_, h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), (k1 _ (by decide)).trans h.s3, Digs15.of_digs h.digs⟩
  simp only [Result.toState_pc, zA.res, E.eval, BinOp.eval, CmpOp.eval, h.s3,
    show (0x2000#64 : Word) + 18446744073709549568#64 = 0x1800#64 from rfl, hl]
  have hz : (BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) = 0#64) ↔ smallN sig < smallRad.prod := by
    rw [← reject_iff (smallN_lt sig)]
    exact onat_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  by_cases hc : smallN sig < smallRad.prod
  · rw [if_pos hc, hz.2 hc]; rfl
  · rw [if_neg hc, if_pos (by simpa [bne_iff_ne] using fun e => hc (hz.1 e))]; try rfl

/-- The decoder frame is valid at the main-program fallthrough. -/
theorem unpack_frame {s : MachineState} (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    {sig : Sig} {t : MachineState} (h : Fr s (s.getReg .x2).toNat sig t) :
    RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] s t := by
  refine ⟨fun r hr => ?_, fun a ha => ?_⟩
  · have e2 : t.getReg .x2 = s.getReg .x2 := by rw [h.spv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    cases r <;> first | exact absurd (by decide) hr | exact e2 | exact h.gp.trans hgp.symm | exact h.tp.trans htp.symm | rfl
  · refine h.mem a fun r hr => ?_
    simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have h1 := ha (0x1060, 0x10e0) (by simp); dsimp only at h1 ⊢; omega
    · have h1 := ha (0x1060, 0x10e0) (by simp); dsimp only at h1 ⊢; omega
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · exact ha (stk s 80) (by simp)

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackTail

section -- UnpackSig
/-! # Lane U: the words in memory are the decoded signature -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2769.Bind2 (offs off_bit chainN bitN carryN topN saltN asm chainLike_succ asm_carried)
open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_CARRY)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Fields as runs of bytes -/

theorem ext_num (sig : Sig) (s w : Nat) : (sig.extractLsb' s w).toNat = sig.toNat / 2 ^ s % 2 ^ w := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem small_ext (sig : Sig) : (sig.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat = smallN sig := ext_num _ _ _
theorem lo_ext (sig : Sig) (i : Nat) : (sig.extractLsb' (120 * i) 120).toNat = byt sig (15 * i) 15 := by
  rw [ext_num, byt, show 8 * (15 * i) = 120 * i by ring]
theorem carry_ext (sig : Sig) (c : Nat) (hc : c < 4) :
    (sig.extractLsb' (OFF_CARRY + 105 * c) 105).toNat = carVal sig c := by
  rw [ext_num, carVal, byt, show OFF_CARRY + 105 * c = 8 * (2509 + 13 * c) + (4 + c) by rw [offs.2.2.1]; omega,
    pow_add, ← Nat.div_div_eq_div_mul]
  generalize sig.toNat / 2 ^ (8 * (2509 + 13 * c)) = x
  interval_cases c <;> omega
theorem top_ext (sig : Sig) : (sig.extractLsb' OFF_TOP 80).toNat = byt sig 2562 10 := ext_num _ _ _
theorem salt_ext (sig : Sig) : (sig.extractLsb' OFF_SALT 88).toNat = byt sig 2572 11 := ext_num _ _ _

/-- A signature bit in a run of bytes. -/
theorem byt_bit (sig : Sig) (j n i : Nat) (hi : i < 8 * n) : (byt sig j n).testBit i = sig.getLsbD (8 * j + i) := by
  rw [byt, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat, Nat.add_comm]

theorem bit_ext (sig : Sig) (N i : Nat) (hi : i < 133) : bitN sig (FracCodec.decode smallRad N) i = decide (bitW sig N i % 2 = 1) := by
  have o := offs.2.2.2.2.2.1
  unfold bitN bitW
  by_cases h1 : i < 64
  · rw [if_pos (by omega), if_pos h1, ← Nat.testBit_eq_decide_div_mod_eq, byt_bit _ _ _ _ (by omega), o]
  by_cases h2 : i < 128
  · rw [if_pos h2, if_neg h1, if_pos h2, ← Nat.testBit_eq_decide_div_mod_eq, byt_bit _ _ _ _ (by omega), o]
    congr 1; omega
  rw [if_neg h2, if_neg h1, if_neg h2, ← Nat.testBit_eq_decide_div_mod_eq, bitT, dig_eq N (by decide)]

/-! ### Nodes -/

theorem node_words {x : Nat} (hx : x < 2 ^ 129) : nodeLo0 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x % 2 ^ 64) ∧
    nodeLo1 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x / 2 ^ 64) ∧ nodeHiBit (BitVec.ofNat 129 x) = x / 2 ^ 128 := by
  have e : (BitVec.ofNat 129 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  · rw [nodeHiBit, ← BitVec.testBit_toNat, e, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem slot_addr (i : Nat) : BitVec.ofNat 64 (slotA i) = BitVec.ofNat 64 (0x2000 + 32 * i) := rfl

/-- Slot `i` holds the number `x`. -/
theorem node_of_slot {t : MachineState} {sig : Sig} {N i x : Nat} (h : Slots t sig N 133) (hi : i < 133) (hx : x < 2 ^ 129)
    (h0 : x % 2 ^ 64 = byt sig (15 * i) 15 % 2 ^ 64) (h1 : x / 2 ^ 64 % 2 ^ 64 = slot1 sig N i % 2 ^ 64) (h2 : x / 2 ^ 128 = slot2 N i) :
    NodeAt t (BitVec.ofNat 64 (0x2000 + 32 * i)) (BitVec.ofNat 129 x) := by
  obtain ⟨w0, w1, w2⟩ := h i hi
  obtain ⟨n0, n1, n2⟩ := node_words hx
  refine ⟨by rw [w0, n0, h0], ?_, ?_⟩
  · rw [bv_ofNat_add, w1, n1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1]
  · rw [bv_ofNat_add, w2, n2, h2]

theorem chain_at {t : MachineState} {sig : Sig} {N i : Nat} (h : Slots t sig N 133) (hi : i < 133) :
    NodeAt t (BitVec.ofNat 64 (slotA i)) (chainN sig (FracCodec.decode smallRad N) i) := by
  have hD := dig_lt N (i := 16 + i) (by omega)
  have hD' := (smallRad_le (16 + i) (by omega)).2.2.1 (by omega)
  have hL := byt_lt sig (15 * i) 15
  have e : (if bitN sig (FracCodec.decode smallRad N) i then 2 ^ 120 else 0) = bitW sig N i % 2 * 2 ^ 120 := by
    rw [bit_ext sig N i hi]
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [chainN, e, lo_ext, dig_eq N (by omega)]
  have hB : bitW sig N i % 2 < 2 := Nat.mod_lt _ (by decide)
  refine node_of_slot h (by omega) ?_ ?_ ?_ ?_
  all_goals try simp only [slot1, slot2]
  all_goals generalize bitW sig N i % 2 = B at *
  all_goals omega

/-! ### The parsed signature -/

theorem asm_chain (sig : Sig) (ds : List Nat) {i : Nat} (h : i < 133) : (asm sig ds).chainLike i = chainN sig ds i := by
  rcases i with _ | i
  · rfl
  · have := chainLike_succ (asm sig ds) ⟨i, by show i < 132; omega⟩
    rw [Nat.add_comm i 1]; exact this

theorem sig_in_mem {t : MachineState} {sig : Sig} {N : Nat} (hd : Digs15 t N) (hs : Slots t sig N 133) (hh : Hd t sig N) (hc : Cars t sig N 4)
    (u0 : t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2562 8))
    (u1 : t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16)) : SigInMem t (asm sig (FracCodec.decode smallRad N)) := by
  have b88 := byt_lt sig 2572 11
  have b4 : byt sig 2509 1 % 16 < 16 := Nat.mod_lt _ (by decide)
  have h20072 : (sig.extractLsb' 20072 4).toNat = byt sig 2509 1 % 16 := by
    rw [ext_num, byt]
    apply Nat.eq_of_testBit_eq; intro i
    change (sig.toNat / 2 ^ 20072 % 2 ^ 4).testBit i = (sig.toNat / 2 ^ (8 * 2509) % 2 ^ (8 * 1) % 2 ^ 4).testBit i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 4
    · have h2 : i < 8 * 1 := by omega
      simp [hi, h2]
    · simp [hi]
  have er : (asm sig (FracCodec.decode smallRad N)).r.toNat = byt sig 2572 11 + (byt sig 2509 1 % 16) * 2 ^ 88 := by
    show (saltN sig (FracCodec.decode smallRad N)).toNat = _
    rw [saltN, salt_ext, h20072, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    show _ < 2 ^ SALT_BITS; simp only [SALT_BITS, SALT_LO] at *; omega
  have s0 := byt_sub sig 2572 11 0 8 (by decide)
  have s1 := byt_sub sig 2572 11 8 3 (by decide)
  refine ⟨?_, ?_, fun l => ?_, ?_, fun c hc4 => ?_, fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩
  · refine hh.r0.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s0]; omega
  · refine hh.r1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s1]; simp only [SALT_BITS, SALT_HI] at *; omega
  · have e : (asm sig (FracCodec.decode smallRad N)).ctr l = dig N l.val := dig_eq N (by omega)
    rw [e, ← hh.ctr l.val l.isLt]; congr 1; exact bv_ofNat_add _ _
  · have b := byt_lt sig 2562 10
    have t0 := byt_sub sig 2562 10 0 8 (by decide)
    have t1 := byt_sub sig 2562 10 8 2 (by decide)
    have e : (asm sig (FracCodec.decode smallRad N)).authTopRem = byt sig 2562 10 + dig N 9 * 2 ^ 80 := by
      show topN sig (FracCodec.decode smallRad N) = _
      rw [topN, top_ext, dig_eq N (by decide)]
    rw [e]
    refine ⟨u0.trans (BitVec.eq_of_toNat_eq ?_), u1.trans ?_⟩
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, t0]; omega
    · rw [t1]; congr 1; omega
  · have e : ADDR_CARRY + BitVec.ofNat 64 (16 * (c + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * c) := by
      rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
    obtain ⟨h0, h1⟩ := hc c hc4
    have b : carVal sig c < 2 ^ 105 := Nat.mod_lt _ (by decide)
    rw [asm_carried hc4, carryN, carry_ext sig c hc4, dig_eq N (by omega), e]
    refine ⟨h0.trans (BitVec.eq_of_toNat_eq ?_), ?_⟩
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · rw [bv_ofNat_add, h1]; congr 1; omega
  · rw [asm_chain _ _ hi]; exact chain_at hs hi
  · have e : (asm sig (FracCodec.decode smallRad N)).non i = dig N (4 + i) := (dif_pos hi).trans (dig_eq N (by omega))
    rw [e, ← hd _ (by omega) (by omega)]; congr 1; exact bv_ofNat_add _ _
  · have hj : j.val < 36 := j.isLt
    have e : (asm sig (FracCodec.decode smallRad N)).hi j = dig N (149 + j.val) := dig_eq N (i := 149 + j.val) (by omega)
    rw [e, ← hd _ (by omega) (by omega)]; congr 1; exact bv_ofNat_add _ _

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackSig


section -- ShrincsGolfCandidate.Match.Machine.Unpack
/-! # Lane U: `unpack_sig` (verify) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hctr0 : ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    ∃ t k cyc, k ≤ 47243 ∧ cyc ≤ 47243 ∧ Steps verifyImage s k cyc t ∧
      match decodeSig sig with
      | none => t.pc = 0xffc#64
      | some p => (t.pc = VF_PC_vf_start + 4#64 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] s t) ∧ SigInMem t p := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := UnpackU.digits_run s hpc hgp htp sig hro hsig hsp hhi
  obtain ⟨t2, g2, p2, i2⟩ := UnpackU.test_run hsp' t1 i1
  rw [Bind2.decodeSig_eq, UnpackU.small_ext, FracCodec.decodeChecked]
  by_cases hN : UnpackU.smallN sig < smallRad.prod
  · rw [if_pos hN] at p2 ⊢
    obtain ⟨t3, g3, i3⟩ := UnpackU.mid_run hsp' t2 i2 hctr0 p2
    obtain ⟨t4, g4, i4⟩ := UnpackU.slots_run hsp' t3 i3
    obtain ⟨t5, g5, i5⟩ := UnpackU.car_start hsp' t4 i4
    obtain ⟨t6, g6, i6⟩ := UnpackU.Go.loop (n := 4) (a := 114) (fun _ hi s hs => UnpackU.car_step hsp' hi s hs) i5
    obtain ⟨t7, g7, p7, i7, q1, q2, q3, q4, q5⟩ := UnpackU.top_run hsp' t6 i6
    obtain ⟨k, c, hk, hc, hst⟩ :=
      ((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).mono (b := 47243) (by decide)
    obtain ⟨regs, frame⟩ := UnpackU.unpack_frame hgp htp i7.fr
    exact ⟨t7, k, c, hk, hc, hst, ⟨p7, regs, frame⟩, UnpackU.sig_in_mem i7.digs q1 q2 q3 q4 q5⟩
  · rw [if_neg hN] at p2 ⊢
    obtain ⟨k, c, hk, hc, hst⟩ := (g1.trans g2).mono (b := 47243) (by decide)
    exact ⟨t2, k, c, hk, hc, hst, p2⟩

/-- The form that `VerifyTop` uses, with one written range instead of two. -/
theorem unpack_spec : UnpackSpec := fun s sig hpc hgp htp hro hsig hctr0 hsp hhi => by
  obtain ⟨t, k, c, hk, hc, hst, h⟩ := unpackSig_spec s hpc hgp htp sig hro hsig hctr0 hsp hhi
  refine ⟨t, k, c, hk, hc, hst, ?_⟩
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at h
    exact h
  | some p =>
    rw [hd] at h
    obtain ⟨⟨r1, r2, r3⟩, h4⟩ := h
    refine ⟨⟨r1, r2, fun a ha => r3 a fun r hr => ?_⟩, h4⟩
    have h2 : a.toNat < 0x1800 ∨ 0x30a0 ≤ a.toNat := ha (0x1800, 0x30a0) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ha _ (by simp)
    · show a.toNat < 0x1800 ∨ 0x1fc8 ≤ a.toNat; omega
    · show a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat; omega
    · exact ha _ (by simp)

abbrev unpack_iface : UnpackSpec := unpack_spec

end ShrincsGolfCandidate.S2769.Machine
end -- ShrincsGolfCandidate.Match.Machine.Unpack
