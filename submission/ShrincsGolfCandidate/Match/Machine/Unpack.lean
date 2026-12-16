import ShrincsGolfCandidate.S2795.Machine.DivLimbs
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Bind2Codec

/-! # Compact `unpack_sig` (93 words, R2) and proof of `UnpackSpec` -/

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

/-- Address of instruction `k` of `unpack_sig` (0-indexed, len 90 at `0x10ec`). -/
abbrev PU (k : Nat) : Word := BitVec.ofNat 64 (0x10ec + 4 * k)
abbrev ucut (k len : Nat) : List (BitVec 32) := (CODE_unpack_sig.drop k).take len

theorem codeU (k len : Nat) (h : k + len ≤ 90) : CodeAt verifyImage (PU k) (ucut k len) := by
  have hlen : CODE_unpack_sig.length = 90 := by decide +kernel
  have h1 := CodeAt.sub codeAt_VF_unpack_sig k len (by omega)
  have h2 : VF_PC_unpack_sig + BitVec.ofNat 64 (4 * k) = PU k := by
    rw [show VF_PC_unpack_sig = BitVec.ofNat 64 0x10ec from rfl, bv_ofNat_add]
  rwa [h2] at h1

theorem go_sym {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg (ucut k len) (PU k) fuel = some r)
    (n : Nat) (h : k + len ≤ 90) (hn : r.steps ≤ n ∧ r.cycles ≤ n) (s : MachineState) (hpc : s.pc = PU k) (hobl : r.obligs s) : Go n s (r.toState s) :=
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

/-- Work memory that `unpack_sig` writes (including byte `0xa77` inside `[0xa70, 0xa78)`). -/
def wrk : List (Nat × Nat) := [(0xa70, 0xa78), (0x1008, 0x1018), (0x1090, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0)]

/-- Prefix `M` bytes of the signature buffer at `80..80+M` match `sig`. -/
def RawPre (t : MachineState) (sig : Sig) (M : Nat) : Prop :=
  ∀ j < M, (t.getByte (BitVec.ofNat 64 (80 + j))).toNat = sig.toNat / 2 ^ (8 * j) % 256

theorem rawPre_of_readBuffer {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) (M : Nat) (hM : M ≤ 2755) :
    RawPre t sig M := fun j hj => by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
  by_cases hi : i < 8
  · rw [← h, BitVec.testBit_toNat, readBuffer_getLsbD t 80 S_BYTES (i + 8 * j) (by show _ < 8 * 2755; omega), decide_eq_true hi, Bool.true_and,
      show 80 + (i + 8 * j) / 8 = 80 + j by omega, show (i + 8 * j) % 8 = i by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false hi, Bool.false_and]

theorem RawPre.mono {t : MachineState} {sig : Sig} {M M' : Nat} (h : RawPre t sig M) (hM : M' ≤ M) : RawPre t sig M' :=
  fun j hj => h j (by omega)

/-- What stays true from the prologue to the epilogue: signature prefix (`M` bytes), `head13` radices, global `x2/x3/x4`, frame. -/
structure Fr (s0 : MachineState) (sig : Sig) (M : Nat) (t : MachineState) : Prop where
  raw : RawPre t sig M
  ro : ∀ k < 13, t.getMem (BitVec.ofNat 64 (0xfffcd0 + 8 * k)) = BitVec.ofNat 64 (smallRad.getD (4 + k) 0)
  spv : t.getReg .x2 = 0x2000#64
  gp : t.getReg .x3 = 0x1000#64
  tp : t.getReg .x4 = 0x1000000#64
  mem : MemEqOutside wrk s0 t

theorem Fr.next {s0 t u : MachineState} {sig : Sig} {M : Nat} (h : Fr s0 sig M t) (hM : M ≤ 2755) {clob : List Reg}
    (hr : RegsPreserved clob t u) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob)) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, (0x1008 ≤ r.1 ∧ r.2 ≤ 0x1018 ∨ 0x1090 ≤ r.1 ∧ r.2 ≤ 0x10e0) ∨ 0x1800 ≤ r.1 ∧ r.2 ≤ 0x1fc8 ∨ 0x2000 ≤ r.1 ∧ r.2 ≤ 0x30a0) : Fr s0 sig M u where
  raw j hj := by
    rw [← h.raw j hj]
    unfold MachineState.getByte
    rw [hm _ fun r hr => by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      have := hrs r hr; omega]
  ro k hk := by
    rw [← h.ro k hk]
    refine hm _ fun r hr => ?_
    have := hrs r hr
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  spv := (hr _ hc.1).trans h.spv
  gp := (hr _ hc.2.1).trans h.gp
  tp := (hr _ hc.2.2).trans h.tp
  mem a ha := by
    rw [← h.mem a ha]
    refine hm a fun r hr => ?_
    have := hrs r hr
    have h1a := ha (0x1008, 0x1018) (by simp [wrk])
    have h1b := ha (0x1090, 0x10e0) (by simp [wrk])
    have h2 := ha (0x1800, 0x1fc8) (by simp [wrk])
    have h3 := ha (0x2000, 0x30a0) (by simp [wrk])
    omega

/-! ### Bytes of the signature -/

theorem rb_num {t : MachineState} {sig : Sig} {M : Nat} (h : RawPre t sig M) (j n : Nat) (hj : j + n ≤ M) :
    (readBuffer t (80 + j) n).toNat = sig.toNat / 2 ^ (8 * j) % 2 ^ (8 * n) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
  by_cases hi : i < 8 * n
  · rw [readBuffer_getLsbD t (80 + j) n i hi, decide_eq_true hi, Bool.true_and,
      show 80 + j + i / 8 = 80 + (j + i / 8) by omega, ← BitVec.testBit_toNat,
      h (j + i / 8) (by omega), show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and]
    congr 1; omega
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false hi, Bool.false_and]

/-- `n` bytes of the signature from byte `j` on. -/
def byt (sig : Sig) (j n : Nat) : Nat := sig.toNat / 2 ^ (8 * j) % 2 ^ (8 * n)
theorem byt_lt (sig : Sig) (j n : Nat) : byt sig j n < 2 ^ (8 * n) := Nat.mod_lt _ (by positivity)

/-! ### R3 `load_le_bytes` (10 words: `+0 = load8`, `+4 = load_le`, backward byte loop, advances `x8`) -/

private def r3Llb0     : List (BitVec 32) := CODE_load_le_bytesV.take 1
private def r3LlbInit  : List (BitVec 32) := (CODE_load_le_bytesV.drop 1).take 2
private def r3LlbDec   : List (BitVec 32) := (CODE_load_le_bytesV.drop 3).take 1
private def r3LlbStep  : List (BitVec 32) := (CODE_load_le_bytesV.drop 5).take 3
private def r3LlbFin   : List (BitVec 32) := (CODE_load_le_bytesV.drop 8).take 1

shrincs_block r3Llb0Sym    := symRun {} r3Llb0    0x1000#64 4
shrincs_block r3LlbInitSym := symRun {} r3LlbInit 0x1000#64 6
shrincs_block r3LlbDecSym  := symRun {} r3LlbDec  0x1000#64 4
shrincs_block r3LlbStepSym := symRun {} r3LlbStep 0x1000#64 8
shrincs_block r3LlbFinSym  := symRun {} r3LlbFin  0x1000#64 4

def llbR3Clob : List Reg := [.x6, .x7, .x8, .x10, .x28]
def load8R3Clob : List Reg := [.x6, .x7, .x8, .x10, .x11, .x28]

private theorem r3_byte_zeroExtend (b : BitVec 8) : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem r3_shl8_or_byte {acc : Nat} {b : BitVec 8} (hacc : acc < 2 ^ 56) :
    (BitVec.ofNat 64 acc <<< 8) ||| b.zeroExtend 64 = BitVec.ofNat 64 (b.toNat + acc * 2 ^ 8) := by
  rw [r3_byte_zeroExtend, BitVec.or_comm]
  exact bv_or_shift_eq_add b.isLt (by decide) (by omega)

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

private theorem r3_sum_cons (s : MachineState) (base m : Nat) :
    (s.getByte (BitVec.ofNat 64 base)).toNat +
      (∑ i ∈ Finset.range m, (s.getByte (BitVec.ofNat 64 (base + 1 + i))).toNat * 2 ^ (8 * i)) * 2 ^ 8 =
      ∑ i ∈ Finset.range (m + 1), (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i) := by
  rw [Finset.sum_range_succ', Finset.sum_mul, Nat.add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show base + (i + 1) = base + 1 + i by omega, Nat.mul_assoc, ← pow_add, show 8 * i + 8 = 8 * (i + 1) by omega]
  · simp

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
    ∀ (k : Nat), k < n → ∀ s : MachineState,
      s.pc = readerPC + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x10 = BitVec.ofNat 64 (∑ i ∈ Finset.range (n - (k + 1)), (s.getByte (BitVec.ofNat 64 (ptr0 + (k + 1) + i))).toNat * 2 ^ (8 * i)) →
      s.getReg .x7 = BitVec.ofNat 64 (ptr0 + (k + 1)) →
      s.getReg .x8 = BitVec.ofNat 64 ptr0 →
      ∃ t : MachineState,
        Steps img s (5 * (k + 1)) (5 * (k + 1)) t ∧
        t.pc = readerPC + BitVec.ofNat 64 (4 * 8) ∧
        t.getReg .x10 = BitVec.ofNat 64 (∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) ∧
        RegsPreserved [.x7, .x10, .x28] s t ∧
        ∀ a, t.getMem a = s.getMem a := by
  intro k
  induction k with
  | zero =>
    intro hkn s hpc hx10 hx7 hx8
    have hst0 := symRun_reloc r3LlbDecSym rfl (CodeAt.sub code 3 1 (by decide)) s hpc (by simp [Result.obligs, r3LlbDecSym.res, Oblig.all])
    set u0 := r3LlbDecSym.res.st.toState s _ with hu0
    have hr0 : RegsPreserved [.x7] s u0 := SymState.regsPreserved rfl s _
    have hm0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hbyte0 : ∀ a, u0.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hm0]
    have hu0pc : u0.pc = readerPC + BitVec.ofNat 64 (4 * 4) := by
      simp only [hu0, SymState.toState_pc, r3LlbDecSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 ptr0 := by
      simp only [hu0, SymState.toState_getReg, r3LlbDecSym.res, RegFile.get, E.eval, BinOp.eval, hx7]
      exact bv_add_neg_one (by omega)
    have hf : fetch img u0 = some (.base (.LBU .x28 .x7 0#12)) := by
      rw [CodeAt.fetch_at code 4 0x0003ce03#32 rfl u0 hu0pc]; rfl
    have haddr : u0.getReg .x7 + signExtend12 0#12 = BitVec.ofNat 64 ptr0 := by rw [hu0_7]; simp [signExtend12]
    have hval : accessValid (u0.getReg .x7 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf hval
    set u1 := (u0.setReg .x28 ((u0.getByte (u0.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC (u0.pc + 4#64) with hu1
    have hu1pc : u1.pc = readerPC + BitVec.ofNat 64 (4 * 5) := by change u0.pc + 4#64 = _; rw [hu0pc, BitVec.add_assoc]; rfl
    have hr1 : RegsPreserved [.x28] u0 u1 := fun r hr => by
      have hne : Reg.x28 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := fun a => by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have u1_10 : u1.getReg .x10 = s.getReg .x10 := (hr1 .x10 (by decide)).trans (hr0 .x10 (by decide))
    have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 ptr0 := (hr1 .x7 (by decide)).trans hu0_7
    have u1_8 : u1.getReg .x8 = BitVec.ofNat 64 ptr0 := (hr1 .x8 (by decide)).trans ((hr0 .x8 (by decide)).trans hx8)
    have u1_28 : u1.getReg .x28 = (s.getByte (BitVec.ofNat 64 ptr0)).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hbyte0]
    have hstB := symRun_reloc r3LlbStepSym rfl (CodeAt.sub code 5 3 (by decide)) u1 hu1pc (by simp [Result.obligs, r3LlbStepSym.res, Oblig.all])
    set u2 := r3LlbStepSym.res.st.toState u1 _ with hu2
    have hr2 : RegsPreserved [.x10] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    have hacc_lt : (∑ i ∈ Finset.range (n - 1), (s.getByte (BitVec.ofNat 64 (ptr0 + 1 + i))).toNat * 2 ^ (8 * i)) < 2 ^ 56 :=
      lt_of_lt_of_le (r3_sum_lt s (ptr0 + 1) (n - 1)) (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨u2, Steps.of_eq ((hst0.trans hstLbu).trans hstB) rfl rfl, ?_, ?_,
      (hr0.trans hr1 (c := [.x7, .x10, .x28]) (by decide) (by decide)).trans hr2 (fun _ h => h) (by decide),
      fun a => (hm2 a).trans ((hm1 a).trans (hm0 a))⟩
    · simp only [hu2, SymState.toState_pc, r3LlbStepSym.res, E.eval, BinOp.eval, CmpOp.eval, u1_7, u1_8, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off _ _ _ _ rfl
    · simp only [hu2, SymState.toState_getReg, r3LlbStepSym.res, RegFile.get, E.eval, BinOp.eval, u1_10, u1_28, hx10, BitVec.reduceToNat, Nat.reduceMod]
      rw [r3_shl8_or_byte hacc_lt, r3_sum_cons s ptr0 (n - 1), show n - 1 + 1 = n by omega]
  | succ k ih =>
    intro hkn s hpc hx10 hx7 hx8
    have hst0 := symRun_reloc r3LlbDecSym rfl (CodeAt.sub code 3 1 (by decide)) s hpc (by simp [Result.obligs, r3LlbDecSym.res, Oblig.all])
    set u0 := r3LlbDecSym.res.st.toState s _ with hu0
    have hr0 : RegsPreserved [.x7] s u0 := SymState.regsPreserved rfl s _
    have hm0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hbyte0 : ∀ a, u0.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hm0]
    have hu0pc : u0.pc = readerPC + BitVec.ofNat 64 (4 * 4) := by
      simp only [hu0, SymState.toState_pc, r3LlbDecSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by
      simp only [hu0, SymState.toState_getReg, r3LlbDecSym.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [show ptr0 + (k + 1 + 1) = (ptr0 + (k + 1)) + 1 by omega]; exact bv_add_neg_one (by omega)
    have hf : fetch img u0 = some (.base (.LBU .x28 .x7 0#12)) := by
      rw [CodeAt.fetch_at code 4 0x0003ce03#32 rfl u0 hu0pc]; rfl
    have haddr : u0.getReg .x7 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by rw [hu0_7]; simp [signExtend12]
    have hval : accessValid (u0.getReg .x7 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf hval
    set u1 := (u0.setReg .x28 ((u0.getByte (u0.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC (u0.pc + 4#64) with hu1
    have hu1pc : u1.pc = readerPC + BitVec.ofNat 64 (4 * 5) := by change u0.pc + 4#64 = _; rw [hu0pc, BitVec.add_assoc]; rfl
    have hr1 : RegsPreserved [.x28] u0 u1 := fun r hr => by
      have hne : Reg.x28 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hm1 : ∀ a, u1.getMem a = u0.getMem a := fun a => by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have u1_10 : u1.getReg .x10 = s.getReg .x10 := (hr1 .x10 (by decide)).trans (hr0 .x10 (by decide))
    have u1_7 : u1.getReg .x7 = BitVec.ofNat 64 (ptr0 + (k + 1)) := (hr1 .x7 (by decide)).trans hu0_7
    have u1_8 : u1.getReg .x8 = BitVec.ofNat 64 ptr0 := (hr1 .x8 (by decide)).trans ((hr0 .x8 (by decide)).trans hx8)
    have u1_28 : u1.getReg .x28 = (s.getByte (BitVec.ofNat 64 (ptr0 + (k + 1)))).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hbyte0]
    have hstB := symRun_reloc r3LlbStepSym rfl (CodeAt.sub code 5 3 (by decide)) u1 hu1pc (by simp [Result.obligs, r3LlbStepSym.res, Oblig.all])
    set u2 := r3LlbStepSym.res.st.toState u1 _ with hu2
    have hr2 : RegsPreserved [.x10] u1 u2 := SymState.regsPreserved rfl u1 _
    have hm2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u1 _ a).trans ((hm1 a).trans (hm0 a))
    have hbyte2 : ∀ a, u2.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hm2]
    have hne : BitVec.ofNat 64 (ptr0 + (k + 1)) ≠ BitVec.ofNat 64 ptr0 := by
      intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hu2pc : u2.pc = readerPC + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu2, SymState.toState_pc, r3LlbStepSym.res, E.eval, BinOp.eval, CmpOp.eval, u1_7, u1_8, bne_iff_ne, if_pos hne]
      exact bv_reloc_off _ _ _ _ rfl
    have hacc_lt : (∑ i ∈ Finset.range (n - (k + 2)), (s.getByte (BitVec.ofNat 64 (ptr0 + (k + 2) + i))).toNat * 2 ^ (8 * i)) < 2 ^ 56 :=
      lt_of_lt_of_le (r3_sum_lt s (ptr0 + (k + 2)) (n - (k + 2))) (Nat.pow_le_pow_right (by decide) (by omega))
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 (∑ i ∈ Finset.range (n - (k + 1)), (u2.getByte (BitVec.ofNat 64 (ptr0 + (k + 1) + i))).toNat * 2 ^ (8 * i)) := by
      simp only [hbyte2]
      simp only [hu2, SymState.toState_getReg, r3LlbStepSym.res, RegFile.get, E.eval, BinOp.eval, u1_10, u1_28, hx10, BitVec.reduceToNat, Nat.reduceMod]
      rw [show k + 1 + 1 = k + 2 by omega, r3_shl8_or_byte hacc_lt,
        show ptr0 + (k + 2) = (ptr0 + (k + 1)) + 1 by omega, r3_sum_cons s (ptr0 + (k + 1)) (n - (k + 2)),
        show n - (k + 2) + 1 = n - (k + 1) by omega]
    obtain ⟨t, hstR, htpc, ht10, hregR, hmemR⟩ := ih (by omega) u2 hu2pc hu2_10 ((hr2 .x7 (by decide)).trans u1_7) ((hr2 .x8 (by decide)).trans u1_8)
    refine ⟨t, Steps.of_eq (((hst0.trans hstLbu).trans hstB).trans hstR) (by simp [r3LlbDecSym.res, r3LlbStepSym.res]; omega) (by simp [r3LlbDecSym.res, r3LlbStepSym.res]; omega), htpc,
      by simpa only [hbyte2] using ht10,
      ((hr0.trans hr1 (c := [.x7, .x10, .x28]) (by decide) (by decide)).trans hr2 (fun _ h => h) (by decide)).trans hregR (fun _ h => h) (fun _ h => h),
      fun a => (hmemR a).trans (hm2 a)⟩

/-- A bounded run of the shared little-endian reader in either verifier image. -/
abbrev RowRead (img : Image) (n : Nat) (s t : MachineState) : Prop :=
  ∃ k c, k ≤ n ∧ c ≤ n ∧ Steps img s k c t

theorem call_llb_at {img : Image} {readerPC : Word}
    (code : CodeAt img readerPC CODE_load_le_bytesV) (s : MachineState) (hpc : s.pc = readerPC + 4#64) (sig : Sig) {M : Nat} (hraw : RawPre s sig M) (p n : Nat)
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hM : M ≤ 2755) (hj : 80 ≤ p ∧ p + n ≤ 80 + M) (h8 : s.getReg .x8 = BitVec.ofNat 64 p) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t, RowRead img (4 + 5 * n) s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) n) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + n) ∧
      RegsPreserved llbR3Clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨rem, rfl⟩ : ∃ rem, n = rem + 1 := ⟨n - 1, by omega⟩
  have hstI := symRun_reloc r3LlbInitSym rfl (CodeAt.sub code 1 2 (by decide)) s hpc (by simp [Result.obligs, r3LlbInitSym.res, Oblig.all])
  set u := r3LlbInitSym.res.st.toState s _ with hu
  have hupc : u.pc = readerPC + BitVec.ofNat 64 (4 * 3) := by
    simp only [hu, SymState.toState_pc, r3LlbInitSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have hrI : RegsPreserved [.x7, .x10] s u := SymState.regsPreserved rfl s _
  have hmI : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu7 : u.getReg .x7 = BitVec.ofNat 64 (p + (rem + 1)) := by
    simp only [hu, SymState.toState_getReg, r3LlbInitSym.res, RegFile.get, E.eval, BinOp.eval, h8, h11, bv_ofNat_add]
  obtain ⟨v, hstL, hvpc, hv10, hrL, hmL⟩ := r3_llb_loop code p (rem + 1) hn8 (by omega) rem (by omega) u hupc
    (by simp [hu, r3LlbInitSym.res, RegFile.get, E.eval])
    hu7 (by simp [hu, r3LlbInitSym.res, RegFile.get, E.eval, h8])
  have hstF := symRun_reloc r3LlbFinSym rfl (CodeAt.sub code 8 1 (by decide)) v hvpc (by simp [Result.obligs, r3LlbFinSym.res, Oblig.all])
  set w0 := r3LlbFinSym.res.st.toState v _ with hw0
  have hw0pc : w0.pc = readerPC + BitVec.ofNat 64 (4 * 9) := by
    simp only [hw0, SymState.toState_pc, r3LlbFinSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have hrF : RegsPreserved [.x8] v w0 := SymState.regsPreserved rfl v _
  have hmF : ∀ a, w0.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hstRet := Steps.of_ret code 9 rfl w0 hw0pc
  set w := w0.setPC (w0.getReg .x1 &&& ~~~1#64) with hw
  have hrRet : RegsPreserved [] w0 w := fun _ _ => rfl
  have hmRet : ∀ a, w.getMem a = w0.getMem a := fun _ => rfl
  have hall : RegsPreserved llbR3Clob s w :=
    (((hrI.mono (by decide)).trans hrL (fun _ h => h) (by decide)).trans hrF (fun _ h => h) (by decide)).trans hrRet (fun _ h => h) (by decide)
  have hbytes : ∀ a, u.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmI]
  have hv1 : v.getReg .x1 = s.getReg .x1 := (hrL .x1 (by decide)).trans (hrI .x1 (by decide))
  have hv8 : v.getReg .x8 = BitVec.ofNat 64 p := (hrL .x8 (by decide)).trans ((hrI .x8 (by decide)).trans h8)
  have hv11 : v.getReg .x11 = BitVec.ofNat 64 (rem + 1) := (hrL .x11 (by decide)).trans ((hrI .x11 (by decide)).trans h11)
  refine ⟨w, ⟨_, _, by simp [r3LlbInitSym.res, r3LlbFinSym.res]; omega, by simp [r3LlbInitSym.res, r3LlbFinSym.res]; omega, ((hstI.trans hstL).trans hstF).trans hstRet⟩,
    ?_, ?_, ?_, hall, fun a => (hmRet a).trans ((hmF a).trans ((hmL a).trans (hmI a)))⟩
  · change w0.getReg .x1 &&& ~~~1#64 = _
    rw [hrF .x1 (by decide), hv1]
  · rw [hrRet .x10 (by decide), hrF .x10 (by decide), hv10]
    simp only [hbytes]
    rw [r3_readBuffer_eq_sum s p (rem + 1) hn8, byt, ← rb_num hraw (p - 80) (rem + 1) (by omega), show 80 + (p - 80) = p by omega]
  · rw [hrRet .x8 (by decide)]
    simp only [hw0, SymState.toState_getReg, r3LlbFinSym.res, RegFile.get, E.eval, BinOp.eval, hv8, hv11, bv_ofNat_add]

theorem call_load8_at {img : Image} {readerPC : Word}
    (code : CodeAt img readerPC CODE_load_le_bytesV) (s : MachineState) (hpc : s.pc = readerPC) (sig : Sig) {M : Nat} (hraw : RawPre s sig M) (p : Nat)
    (hM : M ≤ 2755) (hj : 80 ≤ p ∧ p + 8 ≤ 80 + M) (h8 : s.getReg .x8 = BitVec.ofNat 64 p) :
    ∃ t, RowRead img 45 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) 8) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + 8) ∧
      RegsPreserved load8R3Clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hst0 := symRun_reloc r3Llb0Sym rfl (by simpa [r3Llb0] using CodeAt.sub code 0 1 (by decide)) s hpc (by simp [Result.obligs, r3Llb0Sym.res, Oblig.all])
  set u := r3Llb0Sym.res.st.toState s _ with hu
  have hupc : u.pc = readerPC + 4#64 := by
    simp only [hu, SymState.toState_pc, r3Llb0Sym.res, E.eval]; exact bv_reloc_eq _ _ _ rfl
  have hr0 : RegsPreserved [.x11] s u := SymState.regsPreserved rfl s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hrawU : RawPre u sig M := fun j hj' => by unfold MachineState.getByte; rw [hm0]; exact hraw j hj'
  obtain ⟨t, gt, pt, t10, t8, rt, mt⟩ := call_llb_at code u hupc sig hrawU p 8 (by decide) (by decide) hM hj
    ((hr0 .x8 (by decide)).trans h8) (by simp [hu, r3Llb0Sym.res, RegFile.get, E.eval])
  obtain ⟨k, c, hk, hc, run⟩ := gt
  exact ⟨t, ⟨1 + k, 1 + c, by omega, by omega, hst0.trans run⟩,
    by rw [pt, hr0 .x1 (by decide)], t10, t8,
    hr0.trans rt (by decide) (by decide), fun a => (mt a).trans (hm0 a)⟩

theorem call_llb_r3 (s : MachineState) (hpc : s.pc = VF_PC_load_le_bytes + 4#64) (sig : Sig) {M : Nat} (hraw : RawPre s sig M) (p n : Nat)
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hM : M ≤ 2755) (hj : 80 ≤ p ∧ p + n ≤ 80 + M) (h8 : s.getReg .x8 = BitVec.ofNat 64 p) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t, Go (4 + 5 * n) s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) n) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + n) ∧
      RegsPreserved llbR3Clob s t ∧ ∀ a, t.getMem a = s.getMem a :=
  call_llb_at codeAt_VF_load_le_bytes s hpc sig hraw p n hn1 hn8 hM hj h8 h11

theorem call_load8_r3 (s : MachineState) (hpc : s.pc = VF_PC_load_le_bytes) (sig : Sig) {M : Nat} (hraw : RawPre s sig M) (p : Nat)
    (hM : M ≤ 2755) (hj : 80 ≤ p ∧ p + 8 ≤ 80 + M) (h8 : s.getReg .x8 = BitVec.ofNat 64 p) :
    ∃ t, Go 45 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) 8) ∧ t.getReg .x8 = BitVec.ofNat 64 (p + 8) ∧
      RegsPreserved load8R3Clob s t ∧ ∀ a, t.getMem a = s.getMem a :=
  call_load8_at codeAt_VF_load_le_bytes s hpc sig hraw p hM hj h8

/-! ### R2 `divmod_limbs32V` (12 words: divisor in `x7`, remainder accumulated directly in `x10`) -/

abbrev ADDR_SMALL_LIMBS : Word := 0x1800#64

abbrev r3DmlClob : List Reg := [.x5, .x6, .x10, .x28, .x29]

abbrev ADDR_DML_END : Word := 0x1a00#64

private theorem dml_bias (i : Nat) (hi : i < 40) :
    ADDR_DML_END + BitVec.ofNat 64 (8 * i) + 18446744073709551104#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, show ADDR_DML_END.toNat = 0x1a00 from rfl,
    show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega),
    show (18446744073709551104#64 : Word).toNat = 18446744073709551104 from rfl]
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
      s.getReg .x10 = BitVec.ofNat 64 ((N / 2 ^ (32 * (i + 1))) % D) →
      s.getReg .x7 = BitVec.ofNat 64 D →
      (∀ j ≤ i, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 ((N / 2 ^ (32 * j)) % 2 ^ 32)) →
      (∀ j, i < j → j < 40 → s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32)) →
      ∃ t : MachineState,
        Steps verifyImage s (8 * (i + 1)) (14 * (i + 1)) t ∧
        t.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 11) ∧
        t.getReg .x10 = BitVec.ofNat 64 (N % D) ∧
        (∀ j < 40, t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (((N / D) / 2 ^ (32 * j)) % 2 ^ 32)) ∧
        RegsPreserved r3DmlClob s t ∧
        MemEqOutside [(0x1800, 0x1800 + 8 * (i + 1))] s t := by
  intro i
  induction i with
  | zero =>
    intro _hi s hpc hx5 hx19 hx10 hx7 hlo hhi
    have haddr0 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 0) = ADDR_SMALL_LIMBS := by simp [BitVec.add_zero]
    have hx5z : s.getReg .x5 = ADDR_DML_END := by
      rw [hx5, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    have hb0 : ADDR_DML_END + 18446744073709551104#64 = ADDR_SMALL_LIMBS := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show ADDR_DML_END.toNat = 0x1a00 from rfl, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl,
        show (18446744073709551104#64 : Word).toNat = 18446744073709551104 from rfl] <;> omega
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
    have hkey : ∀ bias addr : Word, s.getReg .x5 = bias → bias + 18446744073709551104#64 = addr →
        s.getMem addr = BitVec.ofNat 64 (N % 2 ^ 32) →
        t.getMem addr = BitVec.ofNat 64 ((N / D) % 2 ^ 32) := by
      intro bias addr hb ha hl
      simp only [ht, SymState.toState_getMem, r3DmlLoopSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hb, ha, hx10, hx7, hl, show (32#64 : Word).toNat % 64 = 32 from rfl,
        ↓reduceIte, hcur_eq, rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hdiv0]
    refine ⟨t, Steps.of_eq hstL (by decide) (by decide),
      by simp only [ht, SymState.toState_pc, r3DmlLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5z, hx19]
         have hlt0 : (!BitVec.ult (ADDR_DML_END + 18446744073709551608#64) ADDR_DML_END) = false := by
           have ha : (ADDR_DML_END + 18446744073709551608#64).toNat = 0x19f8 := by
             rw [BitVec.toNat_add, show ADDR_DML_END.toNat = 0x1a00 from rfl,
               show (18446744073709551608#64 : Word).toNat = 18446744073709551608 from rfl] <;> omega
           simp only [BitVec.ult, ha, show ADDR_DML_END.toNat = 0x1a00 from rfl]; decide
         rw [hlt0]
         simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off _ _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, r3DmlLoopSym.res, RegFile.get, E.eval, BinOp.eval,
           hx5z, hb0, hx10, hx7, hlimb0, show (32#64 : Word).toNat % 64 = 32 from rfl,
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
    intro _hi s hpc hx5 hx19 hx10 hx7 hlo hhi
    set addrI := ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) with haddrI
    have haddrI_toNat : addrI.toNat = 0x1800 + 8 * (i + 1) := by
      rw [haddrI, BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    set biasI := ADDR_DML_END + BitVec.ofNat 64 (8 * (i + 1)) with hbiasI
    have hbI : biasI + 18446744073709551104#64 = addrI := by rw [hbiasI, haddrI]; exact dml_bias _ (by omega)
    have hbiasI_toNat : biasI.toNat = 0x1a00 + 8 * (i + 1) := by
      rw [hbiasI, BitVec.toNat_add, show ADDR_DML_END.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hstL := symRun_reloc r3DmlLoopSym rfl (CodeAt.sub codeAt_VF_divmod_limbs32 3 8 (by decide)) s hpc (by
      simp only [Result.obligs, r3DmlLoopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5, hbI, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddrI_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddrI_toNat]; omega))
    set u := r3DmlLoopSym.res.st.toState s _ with hu
    have hregL : RegsPreserved r3DmlClob s u := SymState.regsPreserved (by decide) s _
    have hdec : biasI + 18446744073709551608#64 = ADDR_DML_END + BitVec.ofNat 64 (8 * i) := by
      rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
          bv_add_neg_imm (by rw [hbiasI_toNat]; omega), hbiasI_toNat]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show ADDR_DML_END.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hgeu : (!BitVec.ult (ADDR_DML_END + BitVec.ofNat 64 (8 * i)) ADDR_DML_END) = true := by
      have ha : (ADDR_DML_END + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_DML_END.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      simp only [BitVec.ult, ha, show ADDR_DML_END.toNat = 0x1a00 from rfl, decide_eq_false (by omega : ¬(0x1a00 + 8 * i < 0x1a00)), Bool.not_false]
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
        hx5, hbI, hx10, hx7, hlimbI, show (32#64 : Word).toNat % 64 = 32 from rfl,
        ↓reduceIte, hcur_eq, rv64_divu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hdivI]
    have hupc : u.pc = VF_PC_divmod_limbs32 + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu, SymState.toState_pc, r3DmlLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx19, hdec, hgeu, ↓reduceIte]
      exact bv_reloc_off _ _ _ _ rfl
    have hu5 : u.getReg .x5 = ADDR_DML_END + BitVec.ofNat 64 (8 * i) := by
      simp only [hu, SymState.toState_getReg, r3DmlLoopSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hdec]
    have hu19 : u.getReg .x19 = ADDR_DML_END := by simp [hu, r3DmlLoopSym.res, RegFile.get, E.eval, hx19]
    have hu10 : u.getReg .x10 = BitVec.ofNat 64 (M % D) := by
      simp only [hu, SymState.toState_getReg, r3DmlLoopSym.res, RegFile.get, E.eval, BinOp.eval,
        hx5, hbI, hx10, hx7, hlimbI, show (32#64 : Word).toNat % 64 = 32 from rfl,
        hcur_eq, rv64_remu_ofNat _ _ hcur_lt64 hD0 (lt_trans hD32 (by decide)), hremI]
    have hu7 : u.getReg .x7 = BitVec.ofNat 64 D := by simp [hu, r3DmlLoopSym.res, RegFile.get, E.eval, hx7]
    have hne_j : ∀ j < 40, j ≠ i + 1 → ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * j) ≠ addrI := fun j hj hne heq => by
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega), haddrI_toNat] at h1; omega
    obtain ⟨t, hstR, htpc, ht10, htmem, hregR, hmemR⟩ := ih (by omega) u hupc hu5 hu19 hu10 hu7
      (fun j hj => by rw [hmem_u _ (hne_j j (by omega) (by omega))]; exact hlo j (by omega))
      (fun j hj1 hj2 => by
        by_cases hj' : j = i + 1
        · subst hj'; exact hmem_addrI
        · rw [hmem_u _ (hne_j j hj2 hj')]; exact hhi j (by omega) hj2)
    refine ⟨t, Steps.of_eq (hstL.trans hstR) (by rw [show r3DmlLoopSym.res.steps = 8 from rfl]; omega)
      (by rw [show r3DmlLoopSym.res.cycles = 14 from rfl]; omega),
      htpc, ht10, htmem, hregL.trans hregR (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    have h0 := ha _ List.mem_cons_self
    rw [hmemR a (by intro r hr; simp at hr; subst hr; omega), hmem_u a (by intro heq; rw [heq, haddrI_toNat] at h0; omega)]

/-- Enter the long division at an already initialized most-significant limb.
The omitted limbs are zero before and after the division. -/
theorem dml_prefix (s : MachineState) (hpc : s.pc = VF_PC_divmod_limbs32 + 12#64)
    (N D i : Nat) (hD0 : 0 < D) (hD : D < 2 ^ 32) (hi : i < 40)
    (hN : N < 2 ^ (32 * (i + 1))) (hl : LimbsInMem s 40 N)
    (h5 : s.getReg .x5 = ADDR_DML_END + BitVec.ofNat 64 (8 * i))
    (h19 : s.getReg .x19 = ADDR_DML_END) (h10 : s.getReg .x10 = 0#64)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 D) :
    ∃ t, Go (14 * (i + 1) + 1) s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (N % D) ∧ LimbsInMem t 40 (N / D) ∧
      RegsPreserved r3DmlClob s t ∧ MemEqOutside [(0x1800, 0x1940)] s t := by
  have hu10 : s.getReg .x10 = BitVec.ofNat 64 ((N / 2 ^ (32 * (i + 1))) % D) := by
    rw [h10, Nat.div_eq_of_lt hN, Nat.zero_mod]
  obtain ⟨v, hstL, hvpc, hv10, hvmem, hrL, hmL⟩ := r3_dml_loop N D hD0 hD i hi s hpc h5 h19 hu10 h7
    (fun j hj => hl.2 j (by omega)) (fun j hj hj40 => by
      have hj' : 2 ^ (32 * (i + 1)) ≤ 2 ^ (32 * j) := Nat.pow_le_pow_right (by decide) (by omega)
      have hn : N < 2 ^ (32 * j) := lt_of_lt_of_le hN hj'
      rw [hl.2 j hj40, Nat.div_eq_of_lt hn,
        Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self N D) hn)])
  have hret := Steps.of_ret codeAt_VF_divmod_limbs32 11 rfl v hvpc
  refine ⟨_, ⟨_, _, by omega, by omega, hstL.trans hret⟩,
    by change v.getReg .x1 &&& ~~~1#64 = _; rw [hrL .x1 (by decide)],
    (MachineState.getReg_setPC ..).trans hv10,
    ⟨lt_of_le_of_lt (Nat.div_le_self N D) hl.1, fun j hj => by rw [MachineState.getMem_setPC]; exact hvmem j hj⟩,
    fun r hr => (MachineState.getReg_setPC ..).trans (hrL r hr),
    fun a ha => by
      rw [MachineState.getMem_setPC, hmL a]
      intro r hr
      have h := ha (0x1800, 0x1940) (by simp)
      simp only [List.mem_singleton] at hr
      subst r
      omega⟩

/-- The selected divisor is in x7. The header enters after the decrement
and processes the whole accumulator using the limb loader's original x18. -/
theorem call_dml_r3 (s : MachineState) (hpc : s.pc = VF_PC_divmod_limbs32 + 4#64)
    (N D : Nat) (hD0 : 0 < D) (hD : D < 2 ^ 32) (hl : LimbsInMem s 40 N)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 D)
    (h18 : s.getReg .x18 = 0x1b38#64) (h19 : s.getReg .x19 = 0x1a00#64) :
    ∃ t, Go 563 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (N % D) ∧ LimbsInMem t 40 (N / D) ∧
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
  have hu10 : u.getReg .x10 = 0#64 := rfl
  have hu7 : u.getReg .x7 = BitVec.ofNat 64 D := by
    simp only [hu, SymState.toState_getReg, r3DmlInitSym.res, RegFile.get, E.eval, h7]
  have huL : LimbsInMem u 40 N := ⟨hl.1, fun j hj => by rw [hmI]; exact hl.2 j hj⟩
  obtain ⟨v, g, hvpc, hv10, hvL, hvR, hvM⟩ := dml_prefix u hupc N D 39 hD0 hD (by decide)
    hl.1 huL hu5 hu19 hu10 hu7
  have gI : Go 2 s u := ⟨_, _, by decide, by decide, hstI⟩
  refine ⟨v, (gI.trans g).mono (by decide), ?_, hv10, hvL, hrI.trans hvR (by decide) (by decide), ?_⟩
  · rw [hvpc, hrI .x1 (by decide)]
  · intro a ha
    rw [hvM a ha, hmI]


theorem rowRecipeReaderAt : CodeAt verifyImage VF_PC_load_le_bytes CODE_load_le_bytesV := codeAt_VF_load_le_bytes

private def rowRecipeTailWords : List (BitVec 32) := (CODE_vf_read_pair.drop 4).take 6
shrincs_block rowRecipeTail := symRun {} rowRecipeTailWords 0x1ed4#64 6

/-- The suffix joins the second little-endian value to the shifted spill
word, writes the result in the upper half of the destination row, and advances `x23` by 8. -/
theorem rowRecipeTail_run (s : MachineState) (pc : s.pc = 0x1ed4#64)
    (readOk : accessValid (s.getReg .x23) 8 = true)
    (storeOk : accessValid (s.getReg .x20 + 8#64) 8 = true) :
    ∃ t, Steps verifyImage s 6 6 t ∧ t.pc = s.getReg .x25 &&& ~~~1#64 ∧
      t.getReg .x23 = s.getReg .x23 + 8#64 ∧
      t.getReg .x28 = s.getMem (s.getReg .x23) ∧
      t.getReg .x10 = s.getReg .x10 ||| (s.getMem (s.getReg .x23) <<< ((s.getReg .x26).toNat % 64)) ∧
      RegsPreserved [.x10, .x23, .x28, .x29] s t ∧ ∀ a, t.getMem a =
        if a = s.getReg .x20 + 8#64 then t.getReg .x10 else s.getMem a := by
  have atTail : CodeAt verifyImage 0x1ed4#64 rowRecipeTailWords := by
    simpa [rowRecipeTailWords, VF_PC_vf_read_pair] using CodeAt.sub codeAt_VF_vf_read_pair 4 6 (by decide)
  have valid : rowRecipeTail.res.obligs s := by
    simp only [Result.obligs, rowRecipeTail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero]
    exact ⟨storeOk, readOk⟩
  let t := rowRecipeTail.res.toState s
  refine ⟨t, symRun_sound rowRecipeTail atTail s pc valid, rfl, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, ?_⟩
  · simp [t, Result.toState_getReg, rowRecipeTail.res, RegFile.get, E.eval, BinOp.eval]
  · simp [t, Result.toState_getReg, rowRecipeTail.res, RegFile.get, E.eval, Addr.eval]
  · simp [t, Result.toState_getReg, rowRecipeTail.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
  · intro a
    simp [t, Result.toState_getMem, Result.toState_getReg, rowRecipeTail.res, RegFile.get,
      memEval, Addr.eval, E.eval, BinOp.eval]
    by_cases hit : a = s.getReg .x20 + 8#64 <;> simp [hit]

private def rowRecipeJumpWords : List (BitVec 32) := CODE_vf_read_pair.take 1
private def rowRecipeMiddleWords : List (BitVec 32) := (CODE_vf_read_pair.drop 1).take 3
shrincs_block rowRecipeJump := symRun {} rowRecipeJumpWords 0x1ec4#64 1
shrincs_block rowRecipeMiddle := symRun {} rowRecipeMiddleWords 0x1ec8#64 3

def recipeClob : List Reg := [.x1, .x6, .x7, .x8, .x10, .x11, .x23, .x28, .x29]

/-- Read a low word and a narrower high field, splice in the spill, and advance `x23` by 8. -/
theorem rowRecipe_run (s : MachineState) (pc : s.pc = 0x1ec4#64)
    (sig : Sig) {M : Nat} (raw : RawPre s sig M) (hM : M ≤ 2755) (p sh : Nat)
    (fit : 80 ≤ p ∧ p + 8 + sh / 8 ≤ 80 + M) (width : 1 ≤ sh / 8 ∧ sh < 64)
    (cursor : s.getReg .x8 = BitVec.ofNat 64 p) (shift : s.getReg .x26 = BitVec.ofNat 64 sh)
    (readOk : accessValid (s.getReg .x23) 8 = true)
    (lowOk : accessValid (s.getReg .x20) 8 = true)
    (highOk : accessValid (s.getReg .x20 + 8#64) 8 = true)
    (disjoint : 2856 ≤ (s.getReg .x20).toNat) (separate : s.getReg .x23 ≠ s.getReg .x20) :
    ∃ t, RowRead verifyImage (59 + 5 * (sh / 8)) s t ∧ t.pc = s.getReg .x25 &&& ~~~1#64 ∧
      t.getReg .x8 = BitVec.ofNat 64 (p + 8 + sh / 8) ∧
      t.getReg .x23 = s.getReg .x23 + 8#64 ∧ RegsPreserved recipeClob s t ∧
      t.getReg .x28 = s.getMem (s.getReg .x23) ∧
      t.getReg .x10 = (BitVec.ofNat 64 (byt sig (p + 8 - 80) (sh / 8)) ||| (s.getMem (s.getReg .x23) <<< sh)) ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x20 + 8#64 then
          BitVec.ofNat 64 (byt sig (p + 8 - 80) (sh / 8)) ||| (s.getMem (s.getReg .x23) <<< sh)
        else if a = s.getReg .x20 then BitVec.ofNat 64 (byt sig (p - 80) 8)
        else s.getMem a := by
  have atJump : CodeAt verifyImage 0x1ec4#64 rowRecipeJumpWords := by
    simpa [rowRecipeJumpWords, VF_PC_vf_read_pair] using CodeAt.sub codeAt_VF_vf_read_pair 0 1 (by decide)
  have atMiddle : CodeAt verifyImage 0x1ec8#64 rowRecipeMiddleWords := by
    simpa [rowRecipeMiddleWords, VF_PC_vf_read_pair] using CodeAt.sub codeAt_VF_vf_read_pair 1 3 (by decide)
  let j := rowRecipeJump.res.toState s
  have jump := symRun_sound rowRecipeJump atJump s pc trivial
  have jr : RegsPreserved [.x1] s j := SymState.regsPreserved rfl s _
  have jraw : RawPre j sig M := raw
  obtain ⟨u, ⟨k1, c1, hk1, hc1, readLow⟩, upc, lo, ucur, keptLow, umem⟩ :=
    call_load8_at rowRecipeReaderAt j rfl sig jraw p hM (by omega) (by exact cursor)
  have memLow : ∀ a, u.getMem a = s.getMem a := umem
  have keepLow : RegsPreserved [.x1, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s u := jr.trans keptLow (by decide) (by decide)
  have jumpBack : u.pc = 0x1ec8#64 := by
    rw [upc]
    simp [j, Result.toState_getReg, rowRecipeJump.res, RegFile.get, E.eval]
  have validMiddle : rowRecipeMiddle.res.obligs u := by
    simp only [Result.obligs, rowRecipeMiddle.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact (keepLow .x20 (by decide)) ▸ lowOk
  let v := rowRecipeMiddle.res.toState u
  have middle := symRun_sound rowRecipeMiddle atMiddle u jumpBack validMiddle
  have midKeep : RegsPreserved [.x1, .x11] u v := SymState.regsPreserved rfl u _
  have vkeep : RegsPreserved [.x1, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s v := keepLow.trans midKeep (by decide) (by decide)
  have vmem (a : Word) : v.getMem a =
      if a = s.getReg .x20 then BitVec.ofNat 64 (byt sig (p - 80) 8) else s.getMem a := by
    have x20 := keepLow .x20 (by decide)
    simp [v, Result.toState_getMem, rowRecipeMiddle.res, memEval, Addr.eval, E.eval, lo, x20, memLow]
  have vraw : RawPre v sig M := fun b hb => by
    rw [← raw b hb]
    unfold MachineState.getByte
    rw [vmem, if_neg]
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h
    omega
  have vcur : v.getReg .x8 = BitVec.ofNat 64 (p + 8) := (midKeep .x8 (by decide)).trans ucur
  have vwidth : v.getReg .x11 = BitVec.ofNat 64 (sh / 8) := by
    change u.getReg .x26 >>> 3 = _
    rw [keepLow .x26 (by decide), shift, bv_shr_ofNat_eq _ _ (by omega)]
    rfl
  obtain ⟨w, ⟨k2, c2, hk2, hc2, readHigh⟩, wpc, hi, wcur, keptHigh, wmem⟩ :=
    call_llb_at rowRecipeReaderAt v rfl sig vraw (p + 8) (sh / 8) width.1 (by omega) hM (by omega) vcur vwidth
  have keepHigh : RegsPreserved [.x1, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s w := vkeep.trans keptHigh (by decide) (by decide)
  have doneRead : w.pc = 0x1ed4#64 := by
    rw [wpc]
    simp [v, Result.toState_getReg, rowRecipeMiddle.res, RegFile.get, E.eval]
  have x20 := keepHigh .x20 (by decide)
  have x23 := keepHigh .x23 (by decide)
  obtain ⟨t, writeHigh, tpc, t23, spill, high, rtail, tmem⟩ :=
    rowRecipeTail_run w doneRead (by rw [x23]; exact readOk) (by rw [x20]; exact highOk)
  have retain : RegsPreserved recipeClob s t := keepHigh.trans rtail (c := recipeClob) (by decide) (by decide)
  have value : t.getReg .x10 =
      BitVec.ofNat 64 (byt sig (p + 8 - 80) (sh / 8)) ||| (s.getMem (s.getReg .x23) <<< sh) := by
    rw [high, hi, x23, wmem, vmem, if_neg separate, keepHigh .x26 (by decide), shift,
      bv_ofNat_toNat_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt width.2]
  refine ⟨t, ⟨1 + k1 + 3 + k2 + 6, 1 + c1 + 3 + c2 + 6, by omega, by omega,
      (((jump.trans readLow).trans middle).trans readHigh).trans writeHigh⟩, ?_, ?_, ?_, retain, ?_, value, ?_⟩
  · rwa [keepHigh .x25 (by decide)] at tpc
  · exact (rtail .x8 (by decide)).trans wcur
  · rw [t23, x23]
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

theorem quadRad_eq : ∀ k < 42, ∀ j < 4, smallRad.getD (17 + 4 * k + j) 0 = 135 := by
  decide +kernel
theorem headRad_pos : ∀ k < 17, 0 < smallRad.getD k 0 ∧ smallRad.getD k 0 < 2 ^ 32 := by decide +kernel
theorem smallRad_big : 2 ^ 1248 < 2 ^ 32 * smallRad.prod := by decide +kernel
theorem preRad_all : preRad 185 = smallRad.prod := by
  rw [preRad, List.take_of_length_le (by rw [smallRad_length])]

/-- The four digits of one division by `135 ^ 4 = 332150625`. -/
theorem quad_math (N k : Nat) (hk : k < 42) :
    let q := N / preRad (17 + 4 * k) % 332150625
    (∀ j < 4, q / 135 ^ j % 135 = dig N (17 + 4 * k + j)) ∧
      N / preRad (17 + 4 * k) / 332150625 = N / preRad (17 + 4 * (k + 1)) := by
  intro q
  have e0 : smallRad.getD (17 + 4 * k) 0 = 135 := by simpa using quadRad_eq k hk 0 (by decide)
  have e1 := quadRad_eq k hk 1 (by decide)
  have e2 := quadRad_eq k hk 2 (by decide)
  have e3 := quadRad_eq k hk 3 (by decide)
  have n0 := dig_next N (i := 17 + 4 * k) (by omega)
  have n1 := dig_next N (i := 17 + 4 * k + 1) (by omega)
  have n2 := dig_next N (i := 17 + 4 * k + 2) (by omega)
  have n3 := dig_next N (i := 17 + 4 * k + 3) (by omega)
  rw [e0] at n0; rw [e1] at n1; rw [e2] at n2; rw [e3] at n3
  have n4 : preRad (17 + 4 * (k + 1)) = preRad (17 + 4 * k + 3 + 1) := rfl
  constructor
  · intro j hj
    interval_cases j <;> rw [dig]
    · simp only [Nat.add_zero, e0, q]; generalize N / preRad (17 + 4 * k) = x; omega
    · rw [e1, ← n0]; simp only [q]; generalize N / preRad (17 + 4 * k) = x; omega
    · rw [e2, ← n1, ← n0]; simp only [q]; generalize N / preRad (17 + 4 * k) = x; omega
    · rw [e3, ← n2, ← n1, ← n0]; simp only [q]; generalize N / preRad (17 + 4 * k) = x; omega
  · rw [n4, ← n3, ← n2, ← n1, ← n0]
    generalize N / preRad (17 + 4 * k) = x; omega

/-- The program rejects exactly the numbers that the definition rejects: the last quotient fits one limb. -/
theorem reject_iff {N : Nat} (hN : N < 2 ^ 1248) : N / preRad 185 % 2 ^ 32 = 0 ↔ N < smallRad.prod := by
  have hb := smallRad_big
  rw [preRad_all]
  have hp : 0 < smallRad.prod := by omega
  have h2 : N / smallRad.prod < 2 ^ 32 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_zero_iff]
  omega

/-! ### The quads (`135 ^ 4`): instructions 22 to 29 -/

/-- Digits `4 .. k - 1` in memory. -/
def Digs (t : MachineState) (N k : Nat) : Prop :=
  ∀ i, 4 ≤ i → i < k → t.getMem (BitVec.ofNat 64 (0x1a00 + 8 * i)) = BitVec.ofNat 64 (dig N i)

theorem Digs.keep {t u : MachineState} {N k : Nat} (h : Digs t N k) (hk : k ≤ 185) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x1a00 ∨ 0x1a00 + 8 * k ≤ r.1) : Digs u N k := fun i h4 hi => by
  rw [← h i h4 hi]
  refine hm _ fun r hr => ?_
  have := hrs r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega


/-- Digits `4 .. 184` in memory except index 15 (which `eP` overwrites with the 4 moved high salt bits). -/
def Digs15 (t : MachineState) (N : Nat) : Prop :=
  ∀ i, 4 ≤ i → i < 185 → i ≠ 15 → t.getMem (BitVec.ofNat 64 (0x1a00 + 8 * i)) = BitVec.ofNat 64 (dig N i)

theorem Digs15.of_digs {t : MachineState} {N : Nat} (h : Digs t N 185) : Digs15 t N :=
  fun i h4 hi _ => h i h4 hi

theorem Digs15.keep {t u : MachineState} {N : Nat} (h : Digs15 t N) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x1a00 ∨ 0x1a00 + 8 * 185 ≤ r.1) : Digs15 u N := fun i h4 hi h15 => by
  rw [← h i h4 hi h15]
  refine hm _ fun r hr => ?_
  have := hrs r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

shrincs_block qC := symRun {} (ucut 22 1) (PU 22) 4
shrincs_block qI := symRun {} (ucut 23 1) (PU 23) 4
shrincs_block qIn := symRun {} (ucut 24 5) (PU 24) 10
shrincs_block qOut := symRun {} (ucut 29 1) (PU 29) 4

shrincs_block tStart := symRun {} (CODE_divmod_limbs32V.take 3) VF_PC_divmod_limbs32 6

/-- Starting limb after subtracting seven address units per quad (28 bits
removed from the budget for every four base-135 digits, since `135^4 > 2^28`). -/
def quadTop (k : Nat) : Nat := (312 - 7 * (k + 1)) / 8

private theorem quadTop_ok : ∀ k < 42,
    quadTop k < 40 ∧
    (BitVec.ofNat 64 (0x1b38 - 7 * (k + 1)) &&& 18446744073709551608#64) =
      ADDR_DML_END + BitVec.ofNat 64 (8 * quadTop k) ∧
    (2 ^ 1248 - 1) / preRad (17 + 4 * k) < 2 ^ (32 * (quadTop k + 1)) := by
  decide +kernel

def quadCost (k : Nat) : Nat := 51 + 14 * (quadTop k + 1)
def quadCostSum : Nat → Nat
  | 0 => 0
  | k + 1 => quadCostSum k + quadCost k

structure TriI (s0 : MachineState) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sig 2755 t
  pc : t.pc = PU (if k < 42 then 22 else 30)
  s0 : t.getReg .x7 = BitVec.ofNat 64 332150625
  s1 : t.getReg .x9 = 0x1fc8#64
  width : t.getReg .x18 = BitVec.ofNat 64 (0x1b38 - 7 * k)
  s3 : t.getReg .x19 = 0x1a00#64
  s4 : t.getReg .x20 = 135#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (0x1a00 + 8 * (17 + 4 * k))
  limbs : LimbsInMem t 40 (N / preRad (17 + 4 * k))
  digs : Digs t N (17 + 4 * k)

theorem quad_inner (a p : Nat) (ha : a < 2 ^ 64) (hp8 : p % 8 = 0) (hp : p + 32 ≤ 0x1fc8) (s : MachineState)
    (hpc : s.pc = PU 23) (h10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (h20 : s.getReg .x20 = 135#64) (h21 : s.getReg .x21 = BitVec.ofNat 64 p) :
    ∃ t, Go 45 s t ∧ t.pc = PU 29 ∧ t.getReg .x21 = BitVec.ofNat 64 (p + 32) ∧
      RegsPreserved [.x6, .x10, .x11, .x21] s t ∧ MemEqOutside [(p, p + 32)] s t ∧
      ∀ j < 4, t.getMem (BitVec.ofNat 64 (p + 8 * j)) = BitVec.ofNat 64 (a / 135 ^ j % 135) := by
  have gI := go_sym qI 1 (by decide) (by decide) s hpc (by simp [Result.obligs, qI.res, Oblig.all])
  set s0 := qI.res.toState s with hs0
  have kI : RegsPreserved [.x11] s s0 := SymState.regsPreserved (by decide) s _
  have mI : ∀ x, s0.getMem x = s.getMem x := fun _ => rfl
  have s0_11 : s0.getReg .x11 = BitVec.ofNat 64 (p + 32) := by
    simp only [hs0, Result.toState_getReg, qI.res, RegFile.get, E.eval, BinOp.eval, h21, bv_ofNat_add]
  have step : ∀ j < 4, ∀ u : MachineState,
      u.pc = PU 24 → u.getReg .x10 = BitVec.ofNat 64 (a / 135 ^ j) →
      u.getReg .x11 = BitVec.ofNat 64 (p + 32) → u.getReg .x20 = 135#64 →
      u.getReg .x21 = BitVec.ofNat 64 (p + 8 * j) →
      ∃ v, Go 11 u v ∧ v.pc = PU (if j + 1 < 4 then 24 else 29) ∧
        v.getReg .x10 = BitVec.ofNat 64 (a / 135 ^ (j + 1)) ∧
        v.getReg .x21 = BitVec.ofNat 64 (p + 8 * (j + 1)) ∧
        RegsPreserved [.x6, .x10, .x21] u v ∧
        ∀ x, v.getMem x = if x = BitVec.ofNat 64 (p + 8 * j) then BitVec.ofNat 64 (a / 135 ^ j % 135) else u.getMem x := by
    intro j hj u upc u10 u11 u20 u21
    have haj : a / 135 ^ j < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) ha
    have g := go_sym qIn 11 (by decide) (by decide) u upc (by
      simp only [Result.obligs, qIn.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u21, BitVec.add_zero, and_true]
      exact valid8 (by omega) (by omega))
    have hu : (BitVec.ofNat 64 (p + 8 * j + 8)).ult (BitVec.ofNat 64 (p + 32)) = decide (p + 8 * j + 8 < p + 32) :=
      onat_ult (by omega) (by omega)
    refine ⟨_, g, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _, fun x => ?_⟩
    · simp only [Result.toState_pc, qIn.res, E.eval, CmpOp.eval, BinOp.eval, u21, u11, bv_ofNat_add, hu]
      by_cases h : j + 1 < 4
      · rw [if_pos h, decide_eq_true (by omega)]; rfl
      · rw [if_neg h, decide_eq_false (by omega)]; rfl
    · simp only [Result.toState_getReg, qIn.res, RegFile.get, E.eval, BinOp.eval, u10, u20,
        rv64_divu_ofNat _ 135 haj (by decide) (by decide), Nat.div_div_eq_div_mul, ← pow_succ]
    · simp only [Result.toState_getReg, qIn.res, RegFile.get, E.eval, BinOp.eval, u21, bv_ofNat_add]; congr 1
    · simp only [Result.toState_getMem, qIn.res, memEval, Addr.eval, E.eval, BinOp.eval, u21, u20, u10,
        BitVec.add_zero, rv64_remu_ofNat _ 135 haj (by decide) (by decide)]
  obtain ⟨u1, g1, p1, r10_1, r21_1, k1, m1⟩ := step 0 (by decide) s0 rfl (by simpa using (kI .x10 (by decide)).trans h10) s0_11 ((kI .x20 (by decide)).trans h20) (by simpa using (kI .x21 (by decide)).trans h21)
  obtain ⟨u2, g2, p2, r10_2, r21_2, k2, m2⟩ := step 1 (by decide) u1 p1 r10_1 ((k1 .x11 (by decide)).trans s0_11) ((k1 .x20 (by decide)).trans ((kI .x20 (by decide)).trans h20)) r21_1
  obtain ⟨u3, g3, p3, r10_3, r21_3, k3, m3⟩ := step 2 (by decide) u2 p2 r10_2 ((k2 .x11 (by decide)).trans ((k1 .x11 (by decide)).trans s0_11)) ((k2 .x20 (by decide)).trans ((k1 .x20 (by decide)).trans ((kI .x20 (by decide)).trans h20))) r21_2
  obtain ⟨u4, g4, p4, -, r21_4, k4, m4⟩ := step 3 (by decide) u3 p3 r10_3 ((k3 .x11 (by decide)).trans ((k2 .x11 (by decide)).trans ((k1 .x11 (by decide)).trans s0_11))) ((k3 .x20 (by decide)).trans ((k2 .x20 (by decide)).trans ((k1 .x20 (by decide)).trans ((kI .x20 (by decide)).trans h20)))) r21_3
  have kall : RegsPreserved [.x6, .x10, .x11, .x21] s u4 :=
    (((kI.trans k1 (c := [.x6, .x10, .x11, .x21]) (by decide) (by decide)).trans k2 (fun _ h => h) (by decide)).trans k3 (fun _ h => h) (by decide)).trans k4 (fun _ h => h) (by decide)
  refine ⟨u4, ((((gI.trans g1).trans g2).trans g3).trans g4).mono (by decide), p4, r21_4, kall, fun x hx => ?_, fun j hj => ?_⟩
  · have h0 := hx _ List.mem_cons_self
    have hne : ∀ i < 4, x ≠ BitVec.ofNat 64 (p + 8 * i) := by
      rintro i hi rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    rw [m4, if_neg (hne 3 (by decide)), m3, if_neg (hne 2 (by decide)), m2, if_neg (hne 1 (by decide)), m1, if_neg (hne 0 (by decide)), mI]
  · interval_cases j
    · rw [m4, if_neg (by rw [onat_inj] <;> omega), m3, if_neg (by rw [onat_inj] <;> omega), m2, if_neg (by rw [onat_inj] <;> omega), m1, if_pos rfl]
    · rw [m4, if_neg (by rw [onat_inj] <;> omega), m3, if_neg (by rw [onat_inj] <;> omega), m2, if_pos rfl]
    · rw [m4, if_neg (by rw [onat_inj] <;> omega), m3, if_pos rfl]
    · rw [m4, if_pos rfl]

theorem quad_post (a p k : Nat) (ha : a < 2 ^ 64) (hk : k < 42) (hp : p = 0x1a00 + 8 * (17 + 4 * k)) (s : MachineState)
    (hpc : s.pc = PU 23) (h9 : s.getReg .x9 = 0x1fc8#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (h20 : s.getReg .x20 = 135#64) (h21 : s.getReg .x21 = BitVec.ofNat 64 p) :
    ∃ t, Go 46 s t ∧ t.pc = PU (if k + 1 < 42 then 22 else 30) ∧ t.getReg .x21 = BitVec.ofNat 64 (p + 32) ∧
      RegsPreserved [.x6, .x10, .x11, .x21] s t ∧ MemEqOutside [(p, p + 32)] s t ∧
      ∀ j < 4, t.getMem (BitVec.ofNat 64 (p + 8 * j)) = BitVec.ofNat 64 (a / 135 ^ j % 135) := by
  obtain ⟨u, g1, upc, u21, k1, m1, hdigs⟩ := quad_inner a p ha (by omega) (by omega) s hpc h10 h20 h21
  have u9 : u.getReg .x9 = 0x1fc8#64 := (k1 .x9 (by decide)).trans h9
  have g2 := go_sym qOut 1 (by decide) (by decide) u upc (by simp [Result.obligs, qOut.res, Oblig.all])
  have k2 : RegsPreserved [] u (qOut.res.toState u) := SymState.regsPreserved (by decide) u _
  have m2 : ∀ x, (qOut.res.toState u).getMem x = u.getMem x := fun _ => rfl
  have hu : (BitVec.ofNat 64 (p + 32)).ult 0x1fc8#64 = decide (p + 32 < 0x1fc8) := onat_ult (by omega) (by decide)
  refine ⟨_, (g1.trans g2).mono (by decide), ?_, (k2 .x21 (by decide)).trans u21,
    k1.trans k2 (fun _ h => h) (by decide), fun x hx => (m2 x).trans (m1 x hx), fun j hj => (m2 _).trans (hdigs j hj)⟩
  simp only [Result.toState_pc, qOut.res, E.eval, CmpOp.eval, BinOp.eval, u21, u9, hu]
  by_cases h : k + 1 < 42
  · rw [if_pos h, decide_eq_true (by omega)]; rfl
  · rw [if_neg h, decide_eq_false (by omega)]; rfl

theorem tri_step {s0 : MachineState} {sig : Sig} {N k : Nat} (hN : N < 2 ^ 1248) (hk : k < 42) (s : MachineState)
    (h : TriI s0 sig N k s) : ∃ t, Go (quadCost k) s t ∧ TriI s0 sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g2 := go_sym qC 1 (by decide) (by decide) s hpc (by simp [Result.obligs, qC.res, Oblig.all])
  have k2 : RegsPreserved [.x1] s (qC.res.toState s) := SymState.regsPreserved (by decide) s _
  have m2 : ∀ a, (qC.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have e1 : (qC.res.toState s).getReg .x1 = PU 23 := rfl
  have p2 : (qC.res.toState s).pc = VF_PC_divmod_limbs32 := rfl
  generalize qC.res.toState s = t2 at *
  let u := tStart.res.toState t2
  have gInit : Go 3 t2 u :=
    ⟨_, _, by decide, by decide, symRun_sound tStart
      (by simpa using CodeAt.sub codeAt_VF_divmod_limbs32 0 3 (by decide)) t2 p2
      (by simp [tStart.res, Result.obligs, Oblig.all])⟩
  have ur : RegsPreserved [.x5, .x10, .x18] t2 u := SymState.regsPreserved (by decide) t2 _
  have g2' : Go 4 s u := g2.trans gInit
  have r2 : RegsPreserved [.x1, .x5, .x10, .x18] s u := k2.trans ur (by decide) (by decide)
  have m2' (a : Word) : u.getMem a = s.getMem a := m2 a
  obtain ⟨hi, hmask, hwidth⟩ := quadTop_ok k hk
  have h18 : t2.getReg .x18 = BitVec.ofNat 64 (0x1b38 - 7 * k) := (k2 _ (by decide)).trans h.width
  have h19 : t2.getReg .x19 = 0x1a00#64 := (k2 _ (by decide)).trans h.s3
  have newWidth : BitVec.ofNat 64 (0x1b38 - 7 * k) + 18446744073709551609#64 =
      BitVec.ofNat 64 (0x1b38 - 7 * (k + 1)) := by
    have minus : 18446744073709551609#64 = -BitVec.ofNat 64 7 := by decide
    rw [minus, ← BitVec.sub_eq_add_neg, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)]
    congr 1
  have u18 : u.getReg .x18 = BitVec.ofNat 64 (0x1b38 - 7 * (k + 1)) := by
    change (tStart.res.toState t2).getReg .x18 = _
    simp only [Result.toState_getReg, tStart.res, RegFile.get, E.eval, BinOp.eval, h18, newWidth]
  have u5 : u.getReg .x5 = ADDR_DML_END + BitVec.ofNat 64 (8 * quadTop k) := by
    change (tStart.res.toState t2).getReg .x5 = _
    simp only [Result.toState_getReg, tStart.res, RegFile.get, E.eval, BinOp.eval, h18, newWidth, hmask]
  have u19 : u.getReg .x19 = ADDR_DML_END := (ur _ (by decide)).trans h19
  have u7 : u.getReg .x7 = BitVec.ofNat 64 332150625 := (r2 .x7 (by decide)).trans h.s0
  have hn : N / preRad (17 + 4 * k) < 2 ^ (32 * (quadTop k + 1)) :=
    lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hwidth
  obtain ⟨t3, g3, p3, v3, l3, k3, m3⟩ := dml_prefix u rfl (N / preRad (17 + 4 * k)) _
    (quadTop k) (by decide) (by decide) hi hn
    ⟨h.limbs.1, fun i hlim => by rw [m2']; exact h.limbs.2 i hlim⟩ u5 u19 rfl u7
  rw [ur .x1 (by decide), e1] at p3
  obtain ⟨t4, g4, p4, v21, k4, m4, hdg⟩ := quad_post _ _ k (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) hk rfl t3 p3
    (by rw [k3 _ (by decide), r2 _ (by decide), h.s1]) v3
    (by rw [k3 _ (by decide), r2 _ (by decide), h.s4]) (by rw [k3 _ (by decide), r2 _ (by decide), h.s5])
  obtain ⟨qdigs, qnext⟩ := quad_math N k hk
  have m13 : MemEqOutside [(0x1800, 0x1940)] s t3 := fun a ha => by rw [m3 a ha, m2']
  have k13 : RegsPreserved [.x1, .x5, .x6, .x10, .x18, .x28, .x29] s t3 := r2.trans k3 (by decide) (by decide)
  have f3 := h.fr.next (by decide) k13 (by decide) m13 (by simp)
  refine ⟨t4, ((g2'.trans g3).trans g4).mono (by unfold quadCost; omega), ?_, p4,
    (k4 .x7 (by decide)).trans ((k3 .x7 (by decide)).trans u7), ?_,
    (k4 .x18 (by decide)).trans ((k3 .x18 (by decide)).trans u18), ?_, ?_, ?_, ?_, ?_⟩
  · refine f3.next (by decide) k4 (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [k4 _ (by decide), k13 _ (by decide), h.s1]
  · rw [k4 _ (by decide), k13 _ (by decide), h.s3]
  · rw [k4 _ (by decide), k13 _ (by decide), h.s4]
  · rw [v21]; congr 1
  · rw [← qnext]
    refine l3.of_memEqOutside (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · have hd : Digs t4 N (17 + 4 * k) := (h.digs.keep (by omega) m13 (by simp)).keep (by omega) m4 (by simp)
    intro i h4 hi
    by_cases hlt : i < 17 + 4 * k
    · exact hd i h4 hlt
    · have hj : i - (17 + 4 * k) < 4 := by omega
      have h1 := hdg (i - (17 + 4 * k)) hj
      rw [qdigs (i - (17 + 4 * k)) hj] at h1
      rw [show 17 + 4 * k + (i - (17 + 4 * k)) = i by omega] at h1
      rw [← h1]; congr 2; omega

theorem tri_loop {s0 : MachineState} {sig : Sig} {N : Nat} (hN : N < 2 ^ 1248)
    (s : MachineState) (h : TriI s0 sig N 0 s) :
    ∃ t, Go 14500 s t ∧ TriI s0 sig N 42 t := by
  have run : ∀ k ≤ 42, ∃ t, Go (quadCostSum k) s t ∧ TriI s0 sig N k t := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨s, Go.refl s, h⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, g, hu⟩ := ih (by omega)
      obtain ⟨v, gv, hv⟩ := tri_step hN (by omega) u hu
      exact ⟨v, g.trans gv, hv⟩
  obtain ⟨t, g, ht⟩ := run 42 (by decide)
  exact ⟨t, g.mono (by decide), ht⟩

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackTri

section -- UnpackHead
/-! # Lane U: prologue, limbs and digits `4..16` (instructions 0 to 21) -/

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

/-- The mixed-radix number (156 bytes = 1248 bits). -/
def smallN (sig : Sig) : Nat := byt sig 2599 156
theorem smallN_lt (sig : Sig) : smallN sig < 2 ^ 1248 := byt_lt sig 2599 156

theorem limb_at (sig : Sig) (k : Nat) (hk : k < 39) : byt sig (2599 + 4 * k) 4 = smallN sig / 2 ^ (32 * k) % 2 ^ 32 := by
  rw [byt_sub sig 2599 156 (4 * k) 4 (by omega), smallN, show 8 * (4 * k) = 32 * k by ring]
theorem limb_last (sig : Sig) : smallN sig / 2 ^ (32 * 39) % 2 ^ 32 = 0 := by
  rw [show 32 * 39 = 1248 from rfl, Nat.div_eq_of_lt (smallN_lt sig)]; rfl

/-! ### Prologue and limbs: 0 to 11 -/

shrincs_block hA := symRun {} (ucut 0 4) (PU 0) 19
shrincs_block hB := symRun {} (ucut 4 1) (PU 4) 19
shrincs_block hC := symRun {} (ucut 5 3) (PU 5) 19
shrincs_block hE := symRun {} (ucut 8 4) (PU 8) 19

/-- The first `k` limbs are in memory. -/
def Lims (t : MachineState) (N k : Nat) : Prop := ∀ i < k, t.getMem (BitVec.ofNat 64 (0x1800 + 8 * i)) = BitVec.ofNat 64 (N / 2 ^ (32 * i) % 2 ^ 32)

structure LimI (s0 : MachineState) (sig : Sig) (k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sig 2755 t
  pc : t.pc = PU (if k < 39 then 4 else 8)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2679 + 4 * k)
  s1 : t.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * k)
  s2 : t.getReg .x18 = 0x1b38#64
  x11 : t.getReg .x11 = 4#64
  z38 : t.getMem 0x1938#64 = 0#64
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

theorem prologue (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hx2 : s.getReg .x2 = 0x2000#64) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : VfRodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hz38 : s.getMem 0x1938#64 = 0#64) :
    ∃ t, Go 4 s t ∧ LimI s sig 0 t := by
  have g := go_sym hA 4 (by decide) (by decide) s hpc (by simp [Result.obligs, hA.res, Oblig.all])
  have hm : ∀ x, (hA.res.toState s).getMem x = s.getMem x := fun _ => rfl
  have hk : RegsPreserved [.x8, .x9, .x11, .x18] s (hA.res.toState s) := SymState.regsPreserved (by decide) s _
  refine ⟨_, g, ⟨?_, ?_, (hk .x2 (by decide)).trans hx2, (hk _ (by decide)).trans hgp, (hk _ (by decide)).trans htp, fun a _ => hm a⟩, rfl, ?_, ?_, ?_, rfl, (hm _).trans hz38, fun i hi => absurd hi (by omega)⟩
  · exact rawPre_of_readBuffer (by
      rw [← hsig]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      rw [readBuffer_getLsbD _ 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]; unfold MachineState.getByte; rw [hm]) 2755 le_rfl
  · intro k hk
    have e : (vfRoWords.drop 26 |>.take 13).getD k 0 = ((smallRad.drop 4 |>.take 13).map (BitVec.ofNat 64)).getD k 0 := by rw [vfRoWords_head13]
    have e' : ∀ k < 13, (vfRoWords.drop 26 |>.take 13).getD k 0 = vfRoWords.getD (26 + k) 0 ∧
        ((smallRad.drop 4 |>.take 13).map (BitVec.ofNat 64)).getD k 0 = BitVec.ofNat 64 (smallRad.getD (4 + k) 0) := by decide +kernel
    rw [(e' k hk).1, (e' k hk).2, ← hro.1 (26 + k) (by omega)] at e
    rw [← e, show VF_RO_LO + 8 * (26 + k) = 0xfffcd0 + 8 * k by unfold VF_RO_LO; omega, hm]
  · simp only [Result.toState_getReg, hA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl
  · simp only [Result.toState_getReg, hA.res, RegFile.get, E.eval, BinOp.eval, hx2]; rfl
  · simp only [Result.toState_getReg, hA.res, RegFile.get, E.eval, BinOp.eval, hx2]; rfl

theorem lim_step {s0 : MachineState} {sig : Sig} {k : Nat} (hk : k < 39) (s : MachineState)
    (h : LimI s0 sig k s) : ∃ t, Go 28 s t ∧ LimI s0 sig (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym hB 1 (by decide) (by decide) s hpc (by simp [Result.obligs, hB.res, Oblig.all])
  have k1 : RegsPreserved [.x1] s (hB.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hB.res.toState s).getMem a = s.getMem a := fun a => rfl
  have f1 := h.fr.next (by decide) k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (hB.res.toState s).getReg .x1 = PU 5 := rfl
  have e8 : (hB.res.toState s).getReg .x8 = BitVec.ofNat 64 (2679 + 4 * k) := h.s0
  have e11 : (hB.res.toState s).getReg .x11 = BitVec.ofNat 64 4 := (k1 .x11 (by decide)).trans h.x11
  have p1 : (hB.res.toState s).pc = VF_PC_load_le_bytes + 4#64 := rfl
  generalize hB.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, w8, k2, m2⟩ := call_llb_r3 t1 p1 sig f1.raw _ 4 (by decide) (by decide) (by decide) (by omega) e8 e11
  rw [e1] at p2
  rw [show 2679 + 4 * k - 80 = 2599 + 4 * k by omega, limb_at sig k hk] at v2
  have k12 : RegsPreserved [.x1, .x6, .x7, .x8, .x10, .x28, .x29] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have h9 := (k12 .x9 (by decide)).trans h.s1
  have h18 := (k12 .x18 (by decide)).trans h.s2
  have h11 := (k12 .x11 (by decide)).trans h.x11
  have cursor : BitVec.ofNat 64 (0x1a00 + 8 * k) + 18446744073709551104#64 =
      BitVec.ofNat 64 (0x1800 + 8 * k) := by
    rw [show 18446744073709551104#64 = -BitVec.ofNat 64 512 by decide, ← BitVec.sub_eq_add_neg,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)]
    congr 1
    omega
  have g3 := go_sym hC 3 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, cursor, and_true]
    exact valid8 (by omega) (by omega))
  have hm : ∀ x, (hC.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * k) then BitVec.ofNat 64 (smallN sig / 2 ^ (32 * k) % 2 ^ 32) else t2.getMem x :=
    fun x => by simp only [Result.toState_getMem, hC.res, memEval, Addr.eval, E.eval, h9, v2, cursor]
  have k3 : RegsPreserved [.x9] t2 (hC.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have hu : (BitVec.ofNat 64 (0x1a00 + 8 * k + 8)).ult 0x1b38#64 = decide (0x1a00 + 8 * k + 8 < 0x1b38) := onat_ult (by omega) (by decide)
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, ?_, ?_, ?_, ?_, (k3 .x11 (by decide)).trans h11, ?_, ?_⟩
  · refine (h.fr.next (by decide) k12 (by decide) (rs := []) (fun a _ => m12 a) (by simp)).next (by decide) k3 (by decide) (store_frame hm (by omega)) ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · simp only [Result.toState_pc, hC.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 39
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · rw [(k3 _ (by decide)).trans w8]; congr 1
  · simp only [Result.toState_getReg, hC.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]; congr 1
  · exact (k3 _ (by decide)).trans h18
  · rw [hm, if_neg (by rw [show (0x1938#64 : Word) = BitVec.ofNat 64 0x1938 from rfl, onat_inj] <;> omega), m12, h.z38]
  · exact Lims.store (fun i hi => (m12 _).trans (h.lims i hi)) (by omega) hm

/-! ### Digits `4..16`: instructions 12 to 21 -/

shrincs_block hF := symRun {} (ucut 12 2) (PU 12) 19
shrincs_block hG := symRun {} (ucut 14 4) (PU 14) 19
shrincs_block hH := symRun {} (ucut 18 4) (PU 18) 19

structure HeadI (s0 : MachineState) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sig 2755 t
  pc : t.pc = PU (if k < 17 then 12 else 18)
  s1 : t.getReg .x9 = 0x1a88#64
  s2 : t.getReg .x11 = BitVec.ofNat 64 (0xfffcd0 + 8 * (k - 4))
  width : t.getReg .x18 = 0x1b38#64
  s3 : t.getReg .x19 = 0x1a00#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (0x1a00 + 8 * k)
  limbs : LimbsInMem t 40 (N / preRad k)
  digs : Digs t N k

/-- Limb 39 is already 0 from `initialMachine`; set up pointers for `head13` (`k = 4..16`). -/
theorem lim_end {s0 : MachineState} {sig : Sig} (s : MachineState)
    (h : LimI s0 sig 39 s) : ∃ t, Go 4 s t ∧ HeadI s0 sig (smallN sig) 4 t := by
  have hpc : s.pc = PU 8 := h.pc
  have h9 : s.getReg .x9 = 6968#64 := h.s1
  have h4 : s.getReg .x4 = 0x1000000#64 := h.fr.tp
  have g3 := go_sym hE 4 (by decide) (by decide) s hpc (by simp [Result.obligs, hE.res, Oblig.all])
  have hm : ∀ x, (hE.res.toState s).getMem x = s.getMem x := fun _ => rfl
  have k3 : RegsPreserved [.x9, .x11, .x19, .x21] s (hE.res.toState s) := SymState.regsPreserved (by decide) s _
  have hL : Lims (hE.res.toState s) (smallN sig) 40 := fun i hi => by
    rw [hm]
    by_cases h39 : i = 39
    · subst h39; rw [limb_last sig]; exact h.z38
    · exact h.lims i (by omega)
  refine ⟨_, g3, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun i h4' hi => absurd hi (by omega)⟩
  · exact h.fr.next (by decide) k3 (by decide) (rs := []) (fun a _ => hm a) (by simp)
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h4]; rfl
  · exact (k3 .x18 (by decide)).trans h.s2
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · rw [show preRad 4 = 1 by decide, Nat.div_one]
    refine ⟨lt_trans (smallN_lt sig) (Nat.pow_lt_pow_right (by decide) (by decide)), fun i hi => ?_⟩
    rw [← hL i hi]; congr 1; exact bv_ofNat_add _ _

theorem shl3 (k : Nat) : BitVec.ofNat 64 k <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * k) := by
  rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem head_step {s0 : MachineState} {sig : Sig} {N k : Nat} (hk4 : 4 ≤ k) (hk : k < 17) (s : MachineState)
    (h : HeadI s0 sig N k s) : ∃ t, Go 570 s t ∧ HeadI s0 sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have hro := h.fr.ro (k - 4) (by omega)
  rw [show 4 + (k - 4) = k by omega] at hro
  have g1 := go_sym hF 2 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, hF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s2, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have k1 : RegsPreserved [.x1, .x7] s (hF.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hF.res.toState s).getMem a = s.getMem a := fun a => rfl
  have e1 : (hF.res.toState s).getReg .x1 = PU 14 := rfl
  have e7 : (hF.res.toState s).getReg .x7 = BitVec.ofNat 64 (smallRad.getD k 0) := by
    simp only [Result.toState_getReg, hF.res, RegFile.get, E.eval, h.s2, hro]
  have p1 : (hF.res.toState s).pc = VF_PC_divmod_limbs32 + 4#64 := rfl
  generalize hF.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, l2, k2, m2⟩ := call_dml_r3 t1 p1 (N / preRad k) _ (headRad_pos k hk).1 (headRad_pos k hk).2
    ⟨h.limbs.1, fun i hi => by rw [m1]; exact h.limbs.2 i hi⟩ e7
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
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, ?_, (k3 _ (by decide)).trans h9, ?_, (k3 .x18 (by decide)).trans ((k12 .x18 (by decide)).trans h.width), (k3 _ (by decide)).trans h19, ?_, ?_, fun i h4' hi => ?_⟩
  · refine (h.fr.next (by decide) k12 (by decide) m12 (by simp)).next (by decide) k3 (by decide) m3 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · simp only [Result.toState_pc, hG.res, E.eval, CmpOp.eval, BinOp.eval, h21, h9, bv_ofNat_add, hu]
    by_cases h : k + 1 < 17
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · simp only [Result.toState_getReg, hG.res, RegFile.get, E.eval, BinOp.eval, h11, bv_ofNat_add]; congr 1; omega
  · simp only [Result.toState_getReg, hG.res, RegFile.get, E.eval, BinOp.eval, h21, bv_ofNat_add]; congr 1
  · refine l2.of_memEqOutside (by decide) m3 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [hm]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl]
    · rw [if_neg (by rw [onat_inj] <;> omega)]
      exact (h.digs.keep (by omega) m12 (by simp)) i h4' (by omega)

theorem head_end {s0 : MachineState} {sig : Sig} {N : Nat} (s : MachineState)
    (h : HeadI s0 sig N 17 s) : ∃ t, Go 4 s t ∧ TriI s0 sig N 0 t := by
  have hpc : s.pc = PU 18 := h.pc
  have g := go_sym hH 4 (by decide) (by decide) s hpc (by simp [Result.obligs, hH.res, Oblig.all])
  have k1 : RegsPreserved [.x7, .x9, .x20] s (hH.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hH.res.toState s).getMem a = s.getMem a := fun a => rfl
  refine ⟨_, g, h.fr.next (by decide) k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp), rfl, rfl, ?_, (k1 _ (by decide)).trans h.width, (k1 _ (by decide)).trans h.s3, rfl,
    (k1 _ (by decide)).trans h.s5, h.limbs, h.digs⟩
  simp only [Result.toState_getReg, hH.res, RegFile.get, E.eval, BinOp.eval, h.s5]; rfl

/-- From the entry to the rejection test. -/
theorem digits_run (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hx2 : s.getReg .x2 = 0x2000#64) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : VfRodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hz38 : s.getMem 0x1938#64 = 0#64) :
    ∃ t, Go 23100 s t ∧ TriI s sig (smallN sig) 42 t := by
  obtain ⟨t1, g1, i1⟩ := prologue s hpc hx2 hgp htp sig hro hsig hz38
  obtain ⟨t2, g2, i2⟩ := Go.loop (n := 39) (a := 28) (fun _ hi s hs => lim_step hi s hs) i1
  obtain ⟨t3, g3, i3⟩ := lim_end t2 i2
  obtain ⟨t4, g4, i4⟩ := Go.loop (n := 13) (a := 570) (I := fun m u => HeadI s sig (smallN sig) (4 + m) u) (fun m hi u hu => head_step (by omega) (by omega) u hu) i3
  obtain ⟨t5, g5, i5⟩ := head_end t4 i4
  obtain ⟨t6, g6, i6⟩ := tri_loop (smallN_lt sig) t5 i5
  exact ⟨t6, ((((g1.trans g2).trans g3).trans g4).trans g5 |>.trans g6).mono (by decide), i6⟩

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackHead

section -- UnpackSlots
/-! # Lane U: chain values (instructions 101 to 131) -/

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

/-- Bits 120 of slots 128 through 132 come directly from digit 14 in S2755. -/
def bitT (_sig : Sig) (N : Nat) : Nat := dig N 14
theorem bitT_lt256 (sig : Sig) (N : Nat) : bitT sig N < 256 := by
  have h2 := dig_lt N (i := 14) (by decide)
  have h3 : smallRad.getD 14 0 = 32 := by decide
  unfold bitT; omega
theorem bitT_lt (sig : Sig) (N : Nat) : bitT sig N < 2 ^ 64 := lt_trans (bitT_lt256 sig N) (by decide)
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

/-- Salt (`0x1008`/`0x1010`) and counters (`0x1070..`) are in memory. -/
structure Hd (t : MachineState) (sig : Sig) (N : Nat) : Prop where
  r0 : t.getMem 0x1008#64 = BitVec.ofNat 64 (byt sig 2572 8)
  r1 : t.getMem 0x1010#64 = BitVec.ofNat 64 (byt sig 2580 3 + (byt sig 2509 1 % 16) * 2 ^ 24)
  ctr : ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l)

theorem Hd.keep {t u : MachineState} {sig : Sig} {N : Nat} (h : Hd t sig N) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, 0x1090 ≤ r.1) : Hd u sig N where
  r0 := (hm _ fun r hr => .inl (lt_of_lt_of_le (by decide) (hrs r hr))).trans h.r0
  r1 := (hm _ fun r hr => .inl (lt_of_lt_of_le (by decide) (hrs r hr))).trans h.r1
  ctr l hl := (hm _ fun r hr => by have := hrs r hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega).trans (h.ctr l hl)

/-! ### One slot -/

structure SlotI (s0 : MachineState) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sig 2599 t
  b2679 : (t.getByte 2679#64).toNat = bitT sig N
  s0 : t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k)
  s3 : t.getReg .x19 = 0x1a00#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k)
  digs : Digs15 t N
  slots : Slots t sig N k
  hd : Hd t sig N

theorem SlotI.next {s0 : MachineState} {sig : Sig} {N k : Nat} {s t : MachineState} (h : SlotI s0 sig N k s)
    (hk : k < 133) {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    (h8 : t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k + 15)) (h20 : t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k + 32))
    (hm : MemEqOutside [(0x2000 + 32 * k, 0x2000 + 32 * k + 24)] s t)
    (h0 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k)) = BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64))
    (h1 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k + 8)) = BitVec.ofNat 64 (slot1 sig N k))
    (h2 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k + 16)) = BitVec.ofNat 64 (slot2 N k)) : SlotI s0 sig N (k + 1) t where
  fr := h.fr.next (by decide) hr hc.1 hm (by simp only [List.mem_singleton, forall_eq]; omega)
  b2679 := by
    rw [← h.b2679]; unfold MachineState.getByte
    rw [hm _ (by simp only [List.mem_singleton, forall_eq]; rw [alignToDword_toNat]; change (2679 - 2679 % 8) < _ ∨ _; omega)]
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

shrincs_block cA := symRun {} (ucut 48 1) (PU 48) 1
shrincs_block cD := symRun {} (ucut 49 2) (PU 49) 2
shrincs_block cG := symRun {} (ucut 52 11) (PU 52) 11

structure ChainI (s0 : MachineState) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends SlotI s0 sig N k t where
  pc : t.pc = PU (if k < 133 then 48 else 63)
  s1 : t.getReg .x9 = BitVec.ofNat 64 k
  s2 : t.getReg .x18 = 133#64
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

theorem mid_byte_eq {t : MachineState} {sig : Sig} {M : Nat} (h : RawPre t sig M) (j : Nat) (hj : j < M) :
    (t.getByte (BitVec.ofNat 64 (80 + j))).zeroExtend 64 = BitVec.ofNat 64 (byt sig j 1) := by
  have hb : (t.getByte (BitVec.ofNat 64 (80 + j))).toNat = byt sig j 1 := by
    rw [h j hj, byt]; rfl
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

/-- Branchless byte load for bit 56 (reads `2663 + k / 8`, where byte `2679` holds `bitT sig N`). -/
theorem bit_sel (sig : Sig) (N k : Nat) (hk : k < 133) (s : MachineState) (hpc : s.pc = PU 49)
    (hraw : RawPre s sig 2599) (hb2679 : (s.getByte 2679#64).toNat = bitT sig N)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 k) (h22 : s.getReg .x22 = 2663#64) :
    ∃ t v6, Go 3 s t ∧ t.pc = PU 52 ∧ v6 < 2 ^ 64 ∧ t.getReg .x6 = BitVec.ofNat 64 v6 ∧
      (v6 / 2 ^ (k % 8)) % 2 = bitW sig N k % 2 ∧ RegsPreserved [.x5, .x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have g1 := go_sym cD 2 (by decide) (by decide) s hpc (by simp [Result.obligs, cD.res, Oblig.all])
  have k1 : RegsPreserved [.x5] s (cD.res.toState s) := SymState.regsPreserved (by decide) s _
  have hm1 : ∀ a, (cD.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have e5 : (cD.res.toState s).getReg .x5 = BitVec.ofNat 64 (2663 + k / 8) := by
    simp only [Result.toState_getReg, cD.res, RegFile.get, E.eval, BinOp.eval, h9, h22]
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shr_ofNat_eq k 3 (by omega), show 2 ^ 3 = 8 from rfl,
        show (2663#64 : Word) = BitVec.ofNat 64 2663 from rfl, bv_ofNat_add]
  have p1 : (cD.res.toState s).pc = PU 51 := rfl
  generalize cD.res.toState s = t1 at *
  have hf : fetch verifyImage t1 = some (.base (.LBU .x6 .x5 0#12)) := by
    have hp1 : t1.pc = VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 51) := by rw [p1]; rfl
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 51 0x0002c303#32 rfl t1 hp1]; rfl
  have haddr : t1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (2663 + k / 8) := by rw [e5]; simp [signExtend12]
  have hval : accessValid (t1.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
  have hstLbu := Steps.of_lbu hf hval
  have g2 : Go 1 t1 _ := ⟨1, 1, le_rfl, le_rfl, hstLbu⟩
  have hraw1 : RawPre t1 sig 2599 := fun j hj => by rw [← hraw j hj]; unfold MachineState.getByte; rw [hm1]
  have hb1 : (t1.getByte 2679#64).toNat = bitT sig N := by rw [← hb2679]; unfold MachineState.getByte; rw [hm1]
  have hkp : RegsPreserved [.x5, .x6] s ((t1.setReg .x6 ((t1.getByte (t1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (t1.pc + 4#64)) :=
    k1.trans (c₂ := [.x6]) (c := [.x5, .x6]) (fun r hr => by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide))]) (by decide) (by decide)
  have hmem : ∀ a, ((t1.setReg .x6 ((t1.getByte (t1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (t1.pc + 4#64)).getMem a = s.getMem a :=
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm1]
  have hpc2 : t1.pc + 4#64 = PU 52 := by rw [p1]; rfl
  by_cases c1 : k < 128
  · refine ⟨_, byt sig (2583 + k / 8) 1, (g1.trans g2).mono (by decide), hpc2, lt_trans (byt_lt sig _ 1) (by decide), ?_,
      mid_bit_eq sig N k c1, hkp, hmem⟩
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr,
        show 2663 + k / 8 = 80 + (2583 + k / 8) by omega]
    exact mid_byte_eq hraw1 (2583 + k / 8) (by omega)
  · refine ⟨_, bitT sig N, (g1.trans g2).mono (by decide), hpc2, bitT_lt sig N, ?_, ?_, hkp, hmem⟩
    · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr,
          show 2663 + k / 8 = 2679 by omega]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, show BitVec.ofNat 64 2679 = 2679#64 from rfl, hb1, BitVec.toNat_ofNat]
    · unfold bitW
      rw [if_neg (by omega), if_neg c1, show k % 8 = k - 128 by omega]

set_option maxHeartbeats 800000 in
theorem chain_step {s0 : MachineState} {sig : Sig} {N k : Nat} (hk : k < 133) (s : MachineState)
    (h : ChainI s0 sig N k s) : ∃ t, Go 109 s t ∧ ChainI s0 sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  let j := cA.res.toState s
  have g1 := go_sym cA 1 (by decide) (by decide) s hpc trivial
  have kj : RegsPreserved [.x25] s j := SymState.regsPreserved rfl s _
  have j20 : j.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k) := h.s4
  have j23 : j.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (16 + k)) := h.s7
  have j8 : j.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k) := h.s0
  have jraw : RawPre j sig 2599 := h.fr.raw
  have validRead : accessValid (j.getReg .x23) 8 = true := by
    rw [j23]; exact valid8 (by omega) (by omega)
  have validLow : accessValid (j.getReg .x20) 8 = true := by
    rw [j20]; exact valid8 (by omega) (by omega)
  have validHigh : accessValid (j.getReg .x20 + 8#64) 8 = true := by
    rw [j20, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
    exact valid8 (by omega) (by omega)
  obtain ⟨t4, g4, p4, w8_4, w23_4, k4, spill4, high4, m4⟩ :=
    rowRecipe_run j rfl sig jraw (by decide) (80 + 15 * k) 57 (by omega) (by decide)
      j8 h.width validRead validLow validHigh
      (by rw [j20, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [j20, j23]; intro he; have hh := (onat_inj (by omega) (by omega)).mp he; omega)
  have p4' : t4.pc = PU 49 := by
    rw [p4]; simp [j, Result.toState_getReg, cA.res, RegFile.get, E.eval]
  have hd : j.getMem (j.getReg .x23) = BitVec.ofNat 64 (dig N (16 + k)) := by
    rw [j23]; exact h.digs _ (by omega) (by omega) (by omega)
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
  have k14 := kj.trans k4 (c := .x25 :: recipeClob) (by decide) (by decide)
  have f4 := h.fr.next (by decide) k14 (by decide) frame4 (by simp only [List.mem_singleton, forall_eq]; omega)
  have hb4 : (t4.getByte 2679#64).toNat = bitT sig N := by
    rw [← h.b2679]; unfold MachineState.getByte
    rw [frame4 _ (by simp only [List.mem_singleton, forall_eq]; rw [alignToDword_toNat]; change (2679 - 2679 % 8) < _ ∨ _; omega)]
  obtain ⟨t5, v6, g5, p5, hv6lt, h6_5, hbit5, k5, m5⟩ := bit_sel sig N k hk t4 p4' f4.raw hb4
    ((k14 _ (by decide)).trans h.s1) ((k14 _ (by decide)).trans h.s6)
  have k15 := k14.trans k5 (c := [.x5, .x6, .x25] ++ recipeClob) (by decide) (by decide)
  have h8 := (k5 .x8 (by decide)).trans w8_4
  have h9 := (k15 .x9 (by decide)).trans h.s1
  have h10 := (k5 .x10 (by decide)).trans high4
  rw [hd, show 80 + 15 * k + 8 - 80 = 15 * k + 8 by omega, show 57 / 8 = 7 by decide, byt_hi7] at h10
  have h18 := (k15 .x18 (by decide)).trans h.s2
  have h20 := (k15 .x20 (by decide)).trans h.s4
  have h23 : t5.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (16 + (k + 1))) := by
    rw [k5 .x23 (by decide), w23_4, j23, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
    congr 1
  have h28 := (k5 .x28 (by decide)).trans (spill4.trans hd)
  have g6 := go_sym cG 11 (by decide) (by decide) t5 p5 (by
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
  have k6 : RegsPreserved [.x6, .x7, .x9, .x10, .x20, .x29] t5 (cG.res.toState t5) := SymState.regsPreserved (by decide) t5 _
  have k16 := k15.trans k6 (c := [.x5, .x6, .x7, .x9, .x10, .x20, .x25, .x29] ++ recipeClob) (by decide) (by decide)
  have hu : (BitVec.ofNat 64 (k + 1)).ult 133#64 = decide (k + 1 < 133) := onat_ult (by omega) (by decide)
  refine ⟨_, (((g1.trans g4).trans g5).trans g6).mono (by decide), h.toSlotI.next (by omega) k16 (by decide) ?_ ?_ m q0 q1 q2, ?_, ?_,
    (k16 _ (by decide)).trans h.s2, (k16 _ (by decide)).trans h.s6, (k6 .x23 (by decide)).trans h23, (k16 _ (by decide)).trans h.width⟩
  · rw [(k6 .x8 (by decide)).trans h8]
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h20, bv_ofNat_add]
  · simp only [Result.toState_pc, cG.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 133 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]

/-- The loop. -/
theorem slots_run {s0 : MachineState} {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sig N 0 s) : ∃ t, Go 14497 s t ∧ ChainI s0 sig N 133 t :=
  Go.loop (n := 133) (a := 109) (fun _ hi s hs => chain_step hi s hs) h

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackSlots

section -- UnpackTail
/-! # Lane U: counters, salt, bit setup (32 to 47), carried remainders (63 to 88), test & epilogue -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 32 to 47 -/

shrincs_block eP := symRun {} (ucut 32 4) (PU 32) 29
shrincs_block eE := symRun {} (ucut 36 5) (PU 36) 5
shrincs_block eG := symRun {} (ucut 42 6) (PU 42) 6

/-- Digits, constants and frame between the loops. -/
structure MidI (s0 : MachineState) (sig : Sig) (M : Nat) (N : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sig M t
  s3 : t.getReg .x19 = 0x1a00#64
  digs : Digs15 t N

theorem MidI.next {s0 : MachineState} {sig : Sig} {M N : Nat} (hM : M ≤ 2755) {s t : MachineState} (h : MidI s0 sig M N s)
    {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    {rs : List (Nat × Nat)} (hm : MemEqOutside rs s t) (hrs : ∀ r ∈ rs, 0x1008 ≤ r.1 ∧ r.2 ≤ 0x1018 ∨ 0x1090 ≤ r.1 ∧ r.2 ≤ 0x10e0) : MidI s0 sig M N t where
  fr := h.fr.next hM hr hc.1 hm fun r hr => .inl (hrs r hr)
  s3 := (hr _ hc.2).trans h.s3
  digs := h.digs.keep hm fun r hr => by have := hrs r hr; omega

/-- Digit `i` loaded at a fixed offset from `s3`. -/
theorem MidI.at {s0 : MachineState} {sig : Sig} {M N : Nat} {t : MachineState} (h : MidI s0 sig M N t) (i : Nat) (h4 : 4 ≤ i) (hi : i < 185) (h15 : i ≠ 15) :
    t.getMem (t.getReg .x19 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (dig N i) := by
  rw [h.s3, show (0x1a00#64 : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, h.digs i h4 hi h15]

theorem dig_zero_lt4 (N l : Nat) (hl : l < 4) : dig N l = 0 := by
  have hr : smallRad.getD l 0 = 1 := by interval_cases l <;> decide
  rw [dig, hr, Nat.mod_one]

/-- The final partial stream byte, as `lbu` reads it, contains six stream bits followed by two chain bits. -/
theorem last_byte {t : MachineState} {sig : Sig} (h : RawPre t sig 2755) : (extractByte (t.getMem 2584#64) 5).zeroExtend 64 = BitVec.ofNat 64 (byt sig 2509 1) := by
  have e : (extractByte (t.getMem 2584#64) 5) = t.getByte 2589#64 := rfl
  rw [e]
  exact mid_byte_eq h 2509 (by decide)

/-- In S2755, `s5 = dig N 14` (bits 128..132) and `[0x1a78] = byt sig 2509 1 % 16` (the 4 high salt bits). -/
theorem bit_load {s0 : MachineState} {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sig 2755 N s)
    (hpc : s.pc = PU 32) : ∃ t, Go 4 s t ∧ t.pc = PU 36 ∧ MidI s0 sig 2755 N t ∧ t.getReg .x21 = BitVec.ofNat 64 (bitT sig N) ∧
      t.getMem 0x1a78#64 = BitVec.ofNat 64 (byt sig 2509 1 % 16) ∧
      MemEqOutside [(0x1a78, 0x1a80)] s t := by
  have v := h.at 14 (by decide) (by decide) (by decide)
  have w := last_byte h.fr.raw
  have hB := byt_lt sig 2509 1
  have g1 := go_sym eP 4 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, eP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, h.fr.gp, and_true]; decide)
  set t := eP.res.toState s with ht
  have hsalt : (extractByte (s.getMem 2584#64) 5).zeroExtend 64 &&& 15#64 = BitVec.ofNat 64 (byt sig 2509 1 % 16) := by
    rw [w, show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
      bv_and_mask_eq _ 4 (by decide), bv_ofNat_toNat_of_lt (by omega)]; rfl
  have hm : ∀ a, t.getMem a = if a = 0x1a78#64 then BitVec.ofNat 64 (byt sig 2509 1 % 16) else s.getMem a := fun a => by
    simp only [ht, Result.toState_getMem, eP.res, memEval, Addr.eval, E.eval, BinOp.eval, h.s3, h.fr.gp,
      show (0x1a00#64 : Word) + 120#64 = 0x1a78#64 from rfl]
    change (if a = 0x1a78#64 then (extractByte (s.getMem 2584#64) 5).zeroExtend 64 &&& 15#64 else s.getMem a) = _
    rw [hsalt]
  have hmo : MemEqOutside [(0x1a78, 0x1a80)] s t := store_frame (p := 0x1a78) hm (by decide)
  have kr : RegsPreserved [.x6, .x21] s t := SymState.regsPreserved (by decide) s _
  have fr1 : Fr s0 sig 2755 t := h.fr.next (by decide) kr (by decide) hmo (by simp)
  have d1 : Digs15 t N := fun i h4 hi h15 => by
    rw [hm, if_neg (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; change _ = 0x1a78 at this; omega)]
    exact h.digs i h4 hi h15
  refine ⟨t, g1, rfl, ⟨fr1, (kr .x19 (by decide)).trans h.s3, d1⟩, ?_, by rw [hm, if_pos rfl], hmo⟩
  have e : t.getReg .x21 = s.getMem (s.getReg .x19 + BitVec.ofNat 64 (8 * 14)) := by
    simp only [ht, Result.toState_getReg, eP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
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

private theorem extractByte_replaceByte_ne (w : Word) (i j : Nat) (b : BitVec 8) (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    extractByte (replaceByte w i b) j = extractByte w j := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [extractByte, replaceByte, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    hk, decide_true, Bool.true_and, show j * 8 + k < 64 by omega]
  by_cases hge : j * 8 + k < i * 8
  · simp [hge]; omega
  · have hge2 : 8 ≤ j * 8 + k - i * 8 := by omega
    have hnt : (255#64).getLsbD (j * 8 + k - i * 8) = false := by
      rw [show (255#64 : Word) = BitVec.ofNat 64 255 from rfl, BitVec.getLsbD_ofNat]
      have : 255 < 2 ^ (j * 8 + k - i * 8) := lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hge2)
      simp [Nat.testBit_lt_two_pow this]
    simp [hge, hnt, BitVec.getLsbD_of_ge _ _ hge2]; omega

private theorem extractByte_replaceByte_eq (w : Word) (i : Nat) (b : BitVec 8) (hi : i < 8) :
    extractByte (replaceByte w i b) i = b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [extractByte, replaceByte, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    hk, decide_true, Bool.true_and, show ¬ i * 8 + k < i * 8 by omega, show i * 8 + k - i * 8 = k by omega]
  have ht : (255#64).getLsbD k = true := by interval_cases k <;> decide
  simp [ht, show i * 8 + k < 64 by omega, show k < 64 by omega]

theorem mid_run {s0 : MachineState} {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sig 2755 N s)
    (hctr0 : ∀ l < 4, s0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64)
    (hpc : s.pc = PU 32) : ∃ t, Go 94 s t ∧ ChainI s0 sig N 0 t := by
  obtain ⟨t0, g0, p0, i0, a0, hs4, m0⟩ := bit_load s h hpc
  have hc : ∀ l < 4, t0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l) := fun l hl => by
    rw [dig_zero_lt4 N l hl, m0 _ (by simp only [List.mem_singleton, forall_eq]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), h.fr.mem _ (by
      intro r hr
      simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [bv_ofNat_toNat_of_lt (by omega)]
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega), hctr0 l hl]
  let j := eE.res.toState t0
  have gj := go_sym eE 5 (by decide) (by decide) t0 p0 trivial
  have rj : RegsPreserved [.x8, .x20, .x23, .x25, .x26] t0 j := SymState.regsPreserved rfl t0 _
  have j20 : j.getReg .x20 = 0x1008#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.fr.gp]
  have j23 : j.getReg .x23 = 0x1a78#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.s3]
  have j8 : j.getReg .x8 = 2652#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.fr.gp]
  obtain ⟨t, gt, ret, cursor, t23, rt, _, _, stores⟩ :=
    rowRecipe_run j rfl sig i0.fr.raw (by decide) 2652 24 (by decide) (by decide) j8 rfl
      (by rw [j23]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20, j23]; decide)
  have spill : j.getMem 0x1a78#64 = BitVec.ofNat 64 (byt sig 2509 1 % 16) := hs4
  have joined := or_glue (byt_lt sig 2580 3) (b := byt sig 2509 1 % 16) (by decide : 24 < 64)
  have hm : ∀ a, t.getMem a = if a = 0x1010#64 then BitVec.ofNat 64 (byt sig 2580 3 + (byt sig 2509 1 % 16) * 2 ^ 24)
      else if a = 0x1008#64 then BitVec.ofNat 64 (byt sig 2572 8) else t0.getMem a := by
    intro a; rw [stores, j20, j23, spill]; exact congrArg (fun w => if a = 0x1010#64 then w else _) joined
  have kept := rj.trans rt (c := [.x20, .x23, .x25, .x26] ++ recipeClob) (by decide) (by decide)
  have mt := i0.next (by decide) kept (by decide) (row_store_frame (p := 0x1008) (by decide) hm) (by simp)
  have ht : t.pc = PU 41 := by
    rw [ret]; simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval]
  have t8 : t.getReg .x8 = 2663#64 := cursor
  have t21 : t.getReg .x21 = BitVec.ofNat 64 (bitT sig N) := (kept .x21 (by decide)).trans a0
  have hfSb : fetch verifyImage t = some (.base (.SB .x8 .x21 16#12)) := by
    have hpt : t.pc = VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 41) := by rw [ht]; rfl
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 41 0x01540823#32 rfl t hpt]; rfl
  have haddrSb : t.getReg .x8 + signExtend12 16#12 = 2679#64 := by rw [t8]; rfl
  have hstSb := Steps.of_sb hfSb (by rw [haddrSb]; decide)
  set t1 := (t.setByte (t.getReg .x8 + signExtend12 16#12) ((t.getReg .x21).truncate 8)).setPC (t.pc + 4#64) with ht1
  have gSb : Go 1 t t1 := ⟨1, 1, le_rfl, le_rfl, hstSb⟩
  have ht1pc : t1.pc = PU 42 := by change t.pc + 4#64 = PU 42; rw [ht]; rfl
  have rt1 : RegsPreserved [] t t1 := fun r _ => rfl
  let u := eG.res.toState t1
  have gu := go_sym eG 6 (by decide) (by decide) t1 ht1pc trivial
  have ru : RegsPreserved [.x8, .x9, .x18, .x20, .x22, .x26] t u :=
    rt1.trans (c₂ := [.x8, .x9, .x18, .x20, .x22, .x26]) (SymState.regsPreserved rfl t1 _) (by decide) (by decide)
  have hum : ∀ a, u.getMem a = if a = 0xa70#64 then replaceByte (t.getMem 0xa70#64) 7 ((BitVec.ofNat 64 (bitT sig N)).truncate 8) else t.getMem a := fun a => by
    change t1.getMem a = _
    rw [ht1, MachineState.getMem_setPC, haddrSb, t21]
    unfold MachineState.setByte
    dsimp only
    by_cases ha : a = 0xa70#64
    · subst ha; rw [if_pos rfl, show alignToDword 2679#64 = 0xa70#64 from rfl, show byteOffset 2679#64 = 7 from rfl, MachineState.getMem_setMem_eq]
    · rw [if_neg ha, show alignToDword 2679#64 = 0xa70#64 from rfl, MachineState.getMem_setMem_ne ha]
  have hmoU : MemEqOutside [(0xa70, 0xa78)] t u := store_frame (p := 0xa70) hum (by decide)
  have fru : Fr s0 sig 2599 u := {
    raw := fun j hj => by
      rw [← mt.fr.raw j (by omega)]
      unfold MachineState.getByte
      by_cases hdw : alignToDword (BitVec.ofNat 64 (80 + j)) = 0xa70#64
      · have hne7 : (BitVec.ofNat 64 (80 + j)).toNat % 8 ≠ 7 := by
          have hd := congrArg BitVec.toNat hdw
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at hd
          change (80 + j) - (80 + j) % 8 = 0xa70 at hd
          rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [hum, if_pos hdw, hdw]
        have hbo : byteOffset (BitVec.ofNat 64 (80 + j)) = (BitVec.ofNat 64 (80 + j)).toNat % 8 := by
          unfold byteOffset
          rw [BitVec.toNat_and, show (7#64 : Word).toNat = 7 from rfl]
          exact Nat.and_two_pow_sub_one_eq_mod _ 3
        rw [hbo]
        exact congrArg BitVec.toNat (extractByte_replaceByte_ne _ 7 _ _ (by decide) (Nat.mod_lt _ (by decide : 0 < 8)) hne7.symm)
      · rw [hum, if_neg hdw]
    ro := fun k hk => by
      rw [← mt.fr.ro k hk, hum, if_neg (by rw [onat_inj (by omega) (by decide)]; omega)]
    spv := (ru .x2 (by decide)).trans mt.fr.spv
    gp := (ru .x3 (by decide)).trans mt.fr.gp
    tp := (ru .x4 (by decide)).trans mt.fr.tp
    mem := fun a ha => by
      rw [← mt.fr.mem a ha]
      exact hmoU a fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha (0xa70, 0xa78) (by simp [wrk])
  }
  have hb2679 : (u.getByte 2679#64).toNat = bitT sig N := by
    unfold MachineState.getByte
    change (extractByte (u.getMem 0xa70#64) 7).toNat = bitT sig N
    rw [hum, if_pos rfl, extractByte_replaceByte_eq _ 7 _ (by decide)]
    have hlt := bitT_lt256 sig N
    rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  refine ⟨u, ((((g0.trans gj).trans gt).trans gSb).trans gu).mono (by decide),
    ⟨fru, hb2679, rfl, (ru .x19 (by decide)).trans mt.s3, ?_, mt.digs.keep hmoU (by simp),
     fun i hi => absurd hi (by omega), ⟨?_, ?_, fun l hl => ?_⟩⟩, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · simp [u, Result.toState_getReg, eG.res, RegFile.get, E.eval, BinOp.eval, rt1 .x2 (by decide), mt.fr.spv]
  · rw [hum, if_neg (by decide), hm, if_neg (by decide), if_pos rfl]
  · rw [hum, if_neg (by decide), hm, if_pos rfl]
  · rw [hum, if_neg (by rw [onat_inj] <;> omega), hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), hc l hl]
  · simp [u, Result.toState_getReg, eG.res, RegFile.get, E.eval, BinOp.eval, rt1 .x8 (by decide), t8]
  · rw [ru .x23 (by decide), t23, j23]; rfl

/-! ### Carried remainders (63..85, 4 × 105-bit S2755) -/

shrincs_block rA   := symRun {} (ucut 63 6) (PU 63) 8
shrincs_block rB   := symRun {} (ucut 69 2) (PU 69) 4
shrincs_block rC   := symRun {} (ucut 71 3) (PU 71) 4
shrincs_block rD1  := symRun {} (ucut 74 5) (PU 74) 8
shrincs_block rD2a := symRun {} (ucut 79 4) (PU 79) 8
shrincs_block rD2b := symRun {} (ucut 83 3) (PU 83) 6

/-- Remainder `k` starts at bit `4 + k` of byte `2509 + 13 * k` (105 bits fit within 14 bytes). -/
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

theorem byt14_lo (sig : Sig) (j : Nat) : byt sig j 8 = byt sig j 14 % 2 ^ 64 := by
  simpa using byt_sub sig j 14 0 8 (by decide)

theorem byt14_hi (sig : Sig) (j : Nat) : byt sig (j + 8) 6 = byt sig j 14 / 2 ^ 64 := by
  have h := byt_sub sig j 14 8 6 (by decide)
  have hlt := byt_lt sig j 14
  have hq : byt sig j 14 / 2 ^ 64 < 2 ^ 48 := by omega
  rw [h, show 8 * 8 = 64 from rfl, show 8 * 6 = 48 from rfl, Nat.mod_eq_of_lt hq]

/-- Remainders `0 .. k - 1` are in memory. -/
def Cars (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ c < k,
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c)) = BitVec.ofNat 64 (carVal sig c % 2 ^ 64) ∧
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c + 8)) = BitVec.ofNat 64 (carVal sig c / 2 ^ 64 + dig N (10 + c) * 2 ^ 41)

structure CarI (s0 : MachineState) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends MidI s0 sig 2599 N t where
  slots : Slots t sig N 133
  hd : Hd t sig N
  pc : t.pc = PU (if k < 4 then 69 else 86)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2590 + 13 * k)
  s1 : t.getReg .x9 = BitVec.ofNat 64 (4 + k)
  s2 : t.getReg .x18 = 8#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * k)
  s7 : t.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (10 + k))
  x26 : t.getReg .x26 = 41#64
  cars : Cars t sig N k

theorem car_start {s0 : MachineState} {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sig N 133 s) : ∃ t, Go 6 s t ∧ CarI s0 sig N 0 t := by
  have g := go_sym rA 6 (by decide) (by decide) s h.pc (by simp [Result.obligs, rA.res, Oblig.all])
  have k1 : RegsPreserved [.x8, .x9, .x18, .x20, .x23, .x26] s (rA.res.toState s) := SymState.regsPreserved (by decide) s _
  refine ⟨_, g, ⟨h.fr.next (by decide) k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), h.s3, h.digs⟩, h.slots, ⟨h.hd.r0, h.hd.r1, h.hd.ctr⟩, rfl, ?_, rfl, rfl, ?_, ?_, rfl,
    fun c hc => absurd hc (by omega)⟩
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.s3]; rfl

theorem car_step {s0 : MachineState} {sig : Sig} {N k : Nat} (hk : k < 4) (s : MachineState)
    (h : CarI s0 sig N k s) : ∃ t, Go 102 s t ∧ CarI s0 sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym rB 2 (by decide) (by decide) s hpc (by simp [Result.obligs, rB.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x8] s (rB.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (rB.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have i1 := h.toMidI.next (by decide) k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have a1 : (rB.res.toState s).getReg .x1 = PU 71 := rfl
  have a8 : (rB.res.toState s).getReg .x8 = BitVec.ofNat 64 (2589 + 13 * k) := by
    simp only [Result.toState_getReg, rB.res, RegFile.get, E.eval, BinOp.eval, h.s0]
    exact (sub_imm _ 1 (by omega) (by omega)).trans (congrArg _ (by omega))
  obtain ⟨t2, g2, p2, v2, w8_2, k2, m2⟩ := call_load8_r3 _ rfl sig i1.fr.raw (2589 + 13 * k) (by decide) (by omega) a8
  rw [a1, show PU 71 &&& ~~~1#64 = PU 71 by decide] at p2
  rw [show 2589 + 13 * k - 80 = 2509 + 13 * k by omega, byt14_lo] at v2
  generalize rB.res.toState s = t1 at *
  have i2 := i1.next (by decide) k2 (by decide) (rs := []) (fun a _ => m2 a) (by simp)
  have k12 : RegsPreserved [.x1, .x6, .x7, .x8, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have g3 := go_sym rC 3 (by decide) (by decide) t2 p2 (by simp [Result.obligs, rC.res, Oblig.all])
  have k3 : RegsPreserved [.x1, .x11, .x22] t2 (rC.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 : ∀ a, (rC.res.toState t2).getMem a = t2.getMem a := fun _ => rfl
  have i3 := i2.next (by decide) k3 (by decide) (rs := []) (fun a _ => m3 a) (by simp)
  have b1 : (rC.res.toState t2).getReg .x1 = PU 74 := rfl
  have b8 : (rC.res.toState t2).getReg .x8 = BitVec.ofNat 64 (2597 + 13 * k) := by
    rw [k3 .x8 (by decide), w8_2]; congr 1; omega
  have b11 : (rC.res.toState t2).getReg .x11 = BitVec.ofNat 64 6 := rfl
  have b22 : (rC.res.toState t2).getReg .x22 = BitVec.ofNat 64 (byt sig (2509 + 13 * k) 14 % 2 ^ 64) := by
    simp only [Result.toState_getReg, rC.res, RegFile.get, E.eval, BinOp.eval, v2, BitVec.add_zero]
  obtain ⟨t4, g4, p4, v4, w8_4, k4, m4⟩ := call_llb_r3 _ rfl sig i3.fr.raw (2597 + 13 * k) 6 (by decide) (by decide) (by decide) (by omega) b8 b11
  rw [b1, show PU 74 &&& ~~~1#64 = PU 74 by decide] at p4
  rw [show 2597 + 13 * k - 80 = (2509 + 13 * k) + 8 by omega, byt14_hi] at v4
  generalize rC.res.toState t2 = t3 at *
  have i4 := i3.next (by decide) k4 (by decide) (rs := []) (fun a _ => m4 a) (by simp)
  have k13 : RegsPreserved [.x1, .x6, .x7, .x8, .x10, .x11, .x22, .x28] s t3 := k12.trans k3 (by decide) (by decide)
  have k14 : RegsPreserved [.x1, .x6, .x7, .x8, .x10, .x11, .x22, .x28] s t4 := k13.trans k4 (by decide) (by decide)
  have h9 := (k14 .x9 (by decide)).trans h.s1
  have h18 := (k14 .x18 (by decide)).trans h.s2
  have h20 := (k14 .x20 (by decide)).trans h.s4
  have h22 := (k4 .x22 (by decide)).trans b22
  have h23 := (k14 .x23 (by decide)).trans h.s7
  have h26 := (k14 .x26 (by decide)).trans h.x26
  have hd : t4.getMem (BitVec.ofNat 64 (0x1a00 + 8 * (10 + k))) = BitVec.ofNat 64 (dig N (10 + k)) := i4.digs _ (by omega) (by omega) (by omega)
  have sh : (BitVec.ofNat 64 (4 + k)).toNat % 64 = 4 + k := by rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have neg : (0#64 - BitVec.ofNat 64 (4 + k)).toNat % 64 = 64 - (4 + k) := by interval_cases k <;> decide
  have hc : carVal sig k < 2 ^ 105 := Nat.mod_lt _ (by decide)
  have e2 := or_glue (a := carVal sig k / 2 ^ 64) (b := dig N (10 + k)) (k := 41) (by omega) (by decide)
  have hlow := car_low (byt sig (2509 + 13 * k) 14) (4 + k) (by omega)
  have hhigh := car_high (byt sig (2509 + 13 * k) 14) (4 + k) (by omega)
  have m14 : ∀ a, t4.getMem a = s.getMem a := fun a => (m4 a).trans ((m3 a).trans ((m2 a).trans (m1 a)))
  have g5a := go_sym rD1 5 (by decide) (by decide) t4 p4 (by
    simp only [Result.obligs, rD1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h20, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  set t5 := rD1.res.toState t4 with ht5
  have k5a : RegsPreserved [.x6, .x22] t4 t5 := SymState.regsPreserved (by decide) t4 _
  have m5a : ∀ x, t5.getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k) then BitVec.ofNat 64 (carVal sig k % 2 ^ 64) else s.getMem x := fun x => by
    simp only [ht5, Result.toState_getMem, rD1.res, memEval, Addr.eval, E.eval, BinOp.eval, h20, h22, v4, h9, sh, neg, BitVec.add_zero, m14, hlow, carVal]
  have p5a : t5.pc = PU 79 := rfl
  have t5_8 := (k5a .x8 (by decide)).trans w8_4
  have t5_9 := (k5a .x9 (by decide)).trans h9
  have t5_10 := (k5a .x10 (by decide)).trans v4
  have t5_18 := (k5a .x18 (by decide)).trans h18
  have t5_20 := (k5a .x20 (by decide)).trans h20
  have t5_23 := (k5a .x23 (by decide)).trans h23
  have t5_26 := (k5a .x26 (by decide)).trans h26
  have hd5 : t5.getMem (BitVec.ofNat 64 (0x1a00 + 8 * (10 + k))) = BitVec.ofNat 64 (dig N (10 + k)) := by
    rw [m5a, if_neg (by rw [onat_inj (by omega) (by omega)]; omega), ← m14]; exact hd
  have g5b1 := go_sym rD2a 4 (by decide) (by decide) t5 p5a (by simp [Result.obligs, rD2a.res, Oblig.all])
  set t6 := rD2a.res.toState t5 with ht6
  have k5b1 : RegsPreserved [.x10, .x25] t5 t6 := SymState.regsPreserved (by decide) t5 _
  have m5b1 : ∀ x, t6.getMem x = t5.getMem x := fun _ => rfl
  have t6_10 : t6.getReg .x10 = BitVec.ofNat 64 (carVal sig k / 2 ^ 64) := by
    simp only [ht6, Result.toState_getReg, rD2a.res, RegFile.get, E.eval, BinOp.eval, t5_10, t5_9, sh,
      show (23#64 : Word).toNat % 64 = 23 from rfl, hhigh, carVal]
  have t6_20 := (k5b1 .x20 (by decide)).trans t5_20
  have t6_23 := (k5b1 .x23 (by decide)).trans t5_23
  have t6_26 := (k5b1 .x26 (by decide)).trans t5_26
  have t6_25 : t6.getReg .x25 = PU 83 := rfl
  obtain ⟨t7, stTail, p7, t7_23, -, t7_10, kTail, mTail⟩ := rowRecipeTail_run t6 rfl
    (by rw [t6_23]; exact valid8 (by omega) (by omega))
    (by rw [t6_20, bv_ofNat_add]; exact valid8 (by omega) (by omega))
  have gTail : Go 6 t6 t7 := ⟨6, 6, le_rfl, le_rfl, stTail⟩
  rw [t6_25, show PU 83 &&& ~~~1#64 = PU 83 by decide] at p7
  have ht7_10 : t7.getReg .x10 = BitVec.ofNat 64 (carVal sig k / 2 ^ 64 + dig N (10 + k) * 2 ^ 41) := by
    rw [t7_10, t6_10, t6_23, t6_26, m5b1, hd5, show (41#64 : Word).toNat % 64 = 41 from rfl, e2]
  have hm7 : ∀ x, t7.getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k + 8) then
      BitVec.ofNat 64 (carVal sig k / 2 ^ 64 + dig N (10 + k) * 2 ^ 41) else
      if x = BitVec.ofNat 64 (0x10a0 + 16 * k) then BitVec.ofNat 64 (carVal sig k % 2 ^ 64) else s.getMem x := fun x => by
    rw [mTail, t6_20, bv_ofNat_add, ht7_10, m5b1, m5a]
  have k5b12 : RegsPreserved [.x10, .x23, .x25, .x28, .x29] t5 t7 := k5b1.trans kTail (by decide) (by decide)
  have t7_8 := (k5b12 .x8 (by decide)).trans t5_8
  have t7_9 := (k5b12 .x9 (by decide)).trans t5_9
  have t7_18 := (k5b12 .x18 (by decide)).trans t5_18
  have t7_20 := (k5b12 .x20 (by decide)).trans t5_20
  have t7_26 := (k5b12 .x26 (by decide)).trans t5_26
  have ht7_23 : t7.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (10 + (k + 1))) := by
    rw [t7_23, t6_23]; exact (bv_ofNat_add _ 8).trans (congrArg _ (by omega))
  have g5b2 := go_sym rD2b 3 (by decide) (by decide) t7 p7 (by simp [Result.obligs, rD2b.res, Oblig.all])
  have hm : ∀ x, (rD2b.res.toState t7).getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k + 8) then
      BitVec.ofNat 64 (carVal sig k / 2 ^ 64 + dig N (10 + k) * 2 ^ 41) else
      if x = BitVec.ofNat 64 (0x10a0 + 16 * k) then BitVec.ofNat 64 (carVal sig k % 2 ^ 64) else s.getMem x := fun x => hm7 x
  have hf := row_store_frame (p := 0x10a0 + 16 * k) (by omega) hm
  have k5b2 : RegsPreserved [.x9, .x20] t7 (rD2b.res.toState t7) := SymState.regsPreserved (by decide) t7 _
  have k5b : RegsPreserved [.x9, .x10, .x20, .x23, .x25, .x28, .x29] t5 (rD2b.res.toState t7) :=
    k5b12.trans k5b2 (by decide) (by decide)
  have k5 : RegsPreserved [.x6, .x9, .x10, .x20, .x22, .x23, .x25, .x28, .x29] t4 (rD2b.res.toState t7) :=
    k5a.trans k5b (by decide) (by decide)
  have k15 := k14.trans k5 (c := [.x1, .x6, .x7, .x8, .x9, .x10, .x11, .x20, .x22, .x23, .x25, .x28, .x29]) (by decide) (by decide)
  have mt := h.toMidI.next (by decide) k15 (by decide) hf (by simp only [List.mem_singleton, forall_eq]; omega)
  have hu : (BitVec.ofNat 64 (4 + k + 1)).ult 8#64 = decide (k + 1 < 4) := by interval_cases k <;> decide
  refine ⟨_, (((((((g1.trans g2).trans g3).trans g4).trans g5a).trans g5b1).trans gTail).trans g5b2).mono (by decide), mt,
    h.slots.keep le_rfl hf (by simp only [List.mem_singleton, forall_eq]; omega),
    h.hd.keep hf (by simp only [List.mem_singleton, forall_eq]; omega), ?_, ?_, ?_, (k5b2 _ (by decide)).trans t7_18, ?_,
    (k5b2 .x23 (by decide)).trans ht7_23, (k5b2 .x26 (by decide)).trans t7_26, fun c hc => ?_⟩
  · simp only [Result.toState_pc, rD2b.res, E.eval, CmpOp.eval, BinOp.eval, t7_9, t7_18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 4 <;> simp only [h] <;> rfl
  · rw [k5b2 .x8 (by decide), t7_8]; congr 1; omega
  · simp only [Result.toState_getReg, rD2b.res, RegFile.get, E.eval, BinOp.eval, t7_9, bv_ofNat_add]; congr 1
  · simp only [Result.toState_getReg, rD2b.res, RegFile.get, E.eval, BinOp.eval, t7_20, bv_ofNat_add]; congr 1
  · rw [hm, hm]
    by_cases hck : c = k
    · subst hck
      exact ⟨by rw [if_neg (by rw [onat_inj] <;> omega), if_pos rfl], by rw [if_pos rfl]⟩
    · rw [if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
      exact h.cars c (by omega)

/-! ### Top remainder and fallthrough to the verifier -/

shrincs_block uA := symRun {} (ucut 86 4) (PU 86) 4

theorem top_run {s0 : MachineState} {sig : Sig} {N : Nat} (s : MachineState)
    (h : CarI s0 sig N 4 s) : ∃ t, Go 73 s t ∧ t.pc = VF_PC_vf_start + 4#64 ∧ MidI s0 sig 2599 N t ∧ Slots t sig N 133 ∧ Hd t sig N ∧ Cars t sig N 4 ∧
      t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2562 8) ∧ t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) := by
  let j := uA.res.toState s
  have gj := go_sym uA 4 (by decide) (by decide) s h.pc trivial
  have rj : RegsPreserved [.x20, .x23, .x25, .x26] s j := SymState.regsPreserved rfl s _
  have j20 : j.getReg .x20 = 0x1090#64 := by
    simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, BinOp.eval, h.s4]
  have j23 : j.getReg .x23 = 0x1a48#64 := by
    simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, BinOp.eval, h.s3]
  obtain ⟨t, g, pc, _, _, rt, _, _, stores⟩ := rowRecipe_run j rfl sig h.fr.raw (by decide) 2642 16 (by decide) (by decide) h.s0 rfl
    (by rw [j23]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20, j23]; decide)
  have dig9 : j.getMem 0x1a48#64 = BitVec.ofNat 64 (dig N 9) := h.digs 9 (by decide) (by decide) (by decide)
  have hm : ∀ a, t.getMem a = if a = 0x1098#64 then BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16)
      else if a = 0x1090#64 then BitVec.ofNat 64 (byt sig 2562 8) else s.getMem a := by
    intro a; rw [stores, j20, j23, dig9]
    exact congrArg (fun w => if a = 0x1098#64 then w else _) (or_glue (byt_lt sig _ 2) (by decide))
  have hf := row_store_frame (p := 0x1090) (by decide) hm
  have kept := rj.trans rt (c := [.x20, .x23, .x25, .x26] ++ recipeClob) (by decide) (by decide)
  have mt := h.toMidI.next (by decide) kept (by decide) hf (by simp)
  refine ⟨t, (gj.trans g).mono (by decide), ?_, mt, h.slots.keep le_rfl hf (by simp), h.hd.keep hf (by simp), fun c hc => ?_, ?_, ?_⟩
  · rw [pc]; simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, VF_PC_vf_start]
  · rw [hm, hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega),
      if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
    exact h.cars c hc
  · rw [hm, if_neg (by decide), if_pos rfl]
  · rw [hm, if_pos rfl]

/-! ### Test and epilogue -/

shrincs_block zA := symRun {} (ucut 30 2) (PU 30) 29

/-- The test reads limb 0, which is 0 exactly when the number is below the product of the radices. -/
theorem test_run {s0 : MachineState} {sig : Sig} (s : MachineState) (h : TriI s0 sig (smallN sig) 42 s) :
    ∃ t, Go 2 s t ∧ t.pc = (if smallN sig < smallRad.prod then PU 32 else 0xffc#64) ∧ MidI s0 sig 2755 (smallN sig) t := by
  have g := go_sym zA 2 (by decide) (by decide) s h.pc (by
    simp only [Result.obligs, zA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, and_true]; decide)
  have k1 : RegsPreserved [.x6] s (zA.res.toState s) := SymState.regsPreserved (by decide) s _
  have hl : s.getMem 0x1800#64 = BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) := by simpa using h.limbs.2 0 (by decide)
  refine ⟨_, g, ?_, h.fr.next (by decide) k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), (k1 _ (by decide)).trans h.s3, Digs15.of_digs h.digs⟩
  simp only [Result.toState_pc, zA.res, E.eval, BinOp.eval, CmpOp.eval, h.s3,
    show (0x1a00#64 : Word) + 18446744073709551104#64 = 0x1800#64 from rfl, hl]
  have hz : (BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) = 0#64) ↔ smallN sig < smallRad.prod := by
    rw [← reject_iff (smallN_lt sig)]
    exact onat_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  by_cases hc : smallN sig < smallRad.prod
  · rw [if_pos hc, hz.2 hc]; rfl
  · rw [if_neg hc, if_pos (by simpa [bne_iff_ne] using fun e => hc (hz.1 e))]; try rfl

/-- The decoder frame is valid at the main-program fallthrough. -/
theorem unpack_frame {s : MachineState} (hx2 : s.getReg .x2 = 0x2000#64) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    {sig : Sig} {M : Nat} {t : MachineState} (h : Fr s sig M t) :
    RegsPreserved allClob s t ∧ MemEqOutside wrk s t := by
  refine ⟨fun r hr => ?_, h.mem⟩
  cases r <;> first | exact absurd (by decide) hr | exact h.spv.trans hx2.symm | exact h.gp.trans hgp.symm | exact h.tp.trans htp.symm | rfl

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
    (u1 : t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16)) :
    t.getMem 0x1008#64 = (asm sig (FracCodec.decode smallRad N)).r.extractLsb' 0 64 ∧
    t.getMem 0x1010#64 = ((asm sig (FracCodec.decode smallRad N)).r.extractLsb' 64 SALT_HI).setWidth 64 ∧
    SigInMemV t (asm sig (FracCodec.decode smallRad N)) := by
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
  refine ⟨?_, ?_, ⟨fun l => ?_, ?_, fun c hc4 => ?_, fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩⟩
  · refine hh.r0.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s0]; omega
  · refine hh.r1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s1]; simp only [SALT_BITS, SALT_HI, SALT_SH] at *; omega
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
    rw [e, ← hd _ (by omega) (by omega) (by omega)]; congr 1; exact bv_ofNat_add _ _
  · have hj : j.val < 36 := j.isLt
    have e : (asm sig (FracCodec.decode smallRad N)).hi j = dig N (149 + j.val) := dig_eq N (i := 149 + j.val) (by omega)
    rw [e, ← hd _ (by omega) (by omega) (by omega)]; congr 1; exact bv_ofNat_add _ _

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

theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hx2 : s.getReg .x2 = 0x2000#64) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : VfRodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hctr0 : ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64)
    (hz38 : s.getMem 0x1938#64 = 0#64) :
    ∃ t k cyc, k ≤ 41000 ∧ cyc ≤ 41000 ∧ Steps verifyImage s k cyc t ∧
      match decodeSig sig with
      | none => t.pc = 0xffc#64
      | some p => (t.pc = VF_PC_vf_start + 4#64 ∧ RegsPreserved allClob s t ∧ MemEqOutside UnpackU.wrk s t) ∧
          t.getMem 0x1008#64 = p.r.extractLsb' 0 64 ∧ t.getMem 0x1010#64 = (p.r.extractLsb' 64 SALT_HI).setWidth 64 ∧ SigInMemV t p := by
  obtain ⟨t1, g1, i1⟩ := UnpackU.digits_run s hpc hx2 hgp htp sig hro hsig hz38
  obtain ⟨t2, g2, p2, i2⟩ := UnpackU.test_run t1 i1
  rw [Bind2.decodeSig_eq, UnpackU.small_ext, FracCodec.decodeChecked]
  by_cases hN : UnpackU.smallN sig < smallRad.prod
  · rw [if_pos hN] at p2 ⊢
    obtain ⟨t3, g3, i3⟩ := UnpackU.mid_run t2 i2 hctr0 p2
    obtain ⟨t4, g4, i4⟩ := UnpackU.slots_run t3 i3
    obtain ⟨t5, g5, i5⟩ := UnpackU.car_start t4 i4
    obtain ⟨t6, g6, i6⟩ := UnpackU.Go.loop (n := 4) (a := 102) (fun _ hi s hs => UnpackU.car_step hi s hs) i5
    obtain ⟨t7, g7, p7, i7, q1, q2, q3, q4, q5⟩ := UnpackU.top_run t6 i6
    obtain ⟨k, c, hk, hc, hst⟩ :=
      ((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).mono (b := 41000) (by decide)
    obtain ⟨regs, frame⟩ := UnpackU.unpack_frame hx2 hgp htp i7.fr
    exact ⟨t7, k, c, hk, hc, hst, ⟨p7, regs, frame⟩, UnpackU.sig_in_mem i7.digs q1 q2 q3 q4 q5⟩
  · rw [if_neg hN] at p2 ⊢
    obtain ⟨k, c, hk, hc, hst⟩ := (g1.trans g2).mono (b := 41000) (by decide)
    exact ⟨t2, k, c, hk, hc, hst, p2⟩

/-- The form that `VerifyTop` uses, with merged written ranges. -/
theorem unpack_spec : UnpackSpec := fun s sig hpc hx2 hgp htp hro hsig hctr0 hz38 => by
  obtain ⟨t, k, c, hk, hc, hst, h⟩ := unpackSig_spec s hpc hx2 hgp htp sig hro hsig hctr0 hz38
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
    simp only [UnpackU.wrk, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · have h1 : a.toNat < 0x1070 ∨ 0x10e0 ≤ a.toNat := ha (0x1070, 0x10e0) (by simp); show a.toNat < 0x1090 ∨ 0x10e0 ≤ a.toNat; omega
    · show a.toNat < 0x1800 ∨ 0x1fc8 ≤ a.toNat; omega
    · show a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat; omega

abbrev unpack_iface : UnpackSpec := unpack_spec

end ShrincsGolfCandidate.S2769.Machine
end -- ShrincsGolfCandidate.Match.Machine.Unpack
