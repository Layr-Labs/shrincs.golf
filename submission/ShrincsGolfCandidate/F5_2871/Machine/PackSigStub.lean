import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-!
# F5_2871 `pack_sig`: the S 2843 carried-node stub `ps43_carried` (`PackSigStub.lean`, [joint])

`pack_sig` word `70` is `jal zero, ps43_carried` (`0x2c84`, `SG_CODE_s43[0..33]`). With `s5 = 16` (the gate slot `40`)
the stub loads `t1 = w0` and jumps back to word `71` (the old carried path). With `s5 = l < 4` (the label slots
`4, 14, 24, 33`) it stores `lo96 = v122 >>> 26` (8 + 4 bytes at `s0`), saves the label digit
`q_l = (w0 mod 2^26) / T_l` (`T_l` = field 11 of `HT_PARAMS[l]`) at `ADDR_QT + 8 l`, advances `s0` by 12 and jumps to
`ps_m_next` (word `95`).
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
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

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def SG_PS_BASE : Word := 0x171c#64
def PS_SP_FRAME : Word := 0xfffb10#64

theorem psSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (SG_CODE_pack_sig.drop off).take len) (hlen : off + len ≤ SG_CODE_pack_sig.length) :
    CodeAt signImage (SG_PS_BASE + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_SG_pack_sig off len hlen

theorem s43Sub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (SG_CODE_s43.drop off).take len) (hlen : off + len ≤ SG_CODE_s43.length) :
    CodeAt signImage (0x2c84#64 + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_SG_s43 off len hlen

/-- The label slots of the Merkle path (`auth[l][0]`, `l < 4`). -/
def psLabSlot : Fin 4 → Nat
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 14
  | ⟨2, _⟩ => 24
  | ⟨3, _⟩ => 33

theorem psLabSlot_lt (l : Fin 4) : psLabSlot l < N_MERKLE := by
  unfold N_MERKLE; fin_cases l <;> decide

/-- The node in label slot `l`. -/
def psLabNode (sig : Sig) (l : Fin 4) : NodeM := sigMerkleNode sig ⟨psLabSlot l, psLabSlot_lt l⟩

/-- The label digit of slot `l` as `ps43_carried` computes it: `(w0 mod 2^26) / T_l`. -/
def psQ (sig : Sig) (l : Fin 4) : Nat := ((psLabNode sig l).1.toNat % 2 ^ 26) / F5d.denseT l

/-- The `ADDR_QT` words of the label slots below `k` hold their digits. -/
def QTHolds (s : MachineState) (sig : Sig) (k : Nat) : Prop :=
  ∀ l : Fin 4, psLabSlot l < k → s.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (psQ sig l)

theorem psLabSlot_inj {a b : Fin 4} (h : psLabSlot a = psLabSlot b) : a = b := by
  revert h; fin_cases a <;> fin_cases b <;> decide

/-! ### Blocks -/

private def psBlkMJ : List (BitVec 32) := (SG_CODE_pack_sig.drop 70).take 1
private def csBlk0 : List (BitVec 32) := SG_CODE_s43.take 2
private def csBlkG : List (BitVec 32) := (SG_CODE_s43.drop 2).take 2
private def csBlkL1 : List (BitVec 32) := (SG_CODE_s43.drop 4).take 7
private def csBlkL1b : List (BitVec 32) := (SG_CODE_s43.drop 11).take 16
private def csBlkL2 : List (BitVec 32) := (SG_CODE_s43.drop 28).take 3
private def csBlkL3 : List (BitVec 32) := (SG_CODE_s43.drop 32).take 2

shrincs_block psSymMJ := symRun {} psBlkMJ 0x1000#64 4
shrincs_block csSym0 := symRun {} csBlk0 0x1000#64 5
shrincs_block csSymG := symRun {} csBlkG 0x1000#64 5
shrincs_block csSymL1 := symRun {} csBlkL1 0x1000#64 10
shrincs_block csSymL1b := symRun {} csBlkL1b 0x1000#64 20
shrincs_block csSymL2 := symRun {} csBlkL2 0x1000#64 6
shrincs_block csSymL3 := symRun {} csBlkL3 0x1000#64 5

private theorem psIndepMJ : allPcIndep psBlkMJ = true := by decide
private theorem csIndep0 : allPcIndep csBlk0 = true := by decide
private theorem csIndepG : allPcIndep csBlkG = true := by decide
private theorem csIndepL1 : allPcIndep csBlkL1 = true := by decide
private theorem csIndepL1b : allPcIndep csBlkL1b = true := by decide
private theorem csIndepL2 : allPcIndep csBlkL2 = true := by decide
private theorem csIndepL3 : allPcIndep csBlkL3 = true := by decide
private theorem psMemNilMJ : psSymMJ.res.st.mem = [] := rfl
private theorem csMemNil0 : csSym0.res.st.mem = [] := rfl
private theorem csMemNilG : csSymG.res.st.mem = [] := rfl
private theorem csMemNilL2 : csSymL2.res.st.mem = [] := rfl
private theorem csMemNilL3 : csSymL3.res.st.mem = [] := rfl

/-! ### Word `70` and the stub's dispatch (`[0..1]`) -/

/-- From word `70`: `jal zero, ps43_carried; li t0, 16; bne s5, t0, label`. -/
theorem ps_carried_entry (s : MachineState) (hpc : s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 70)) (P : Nat)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) :
    ∃ t, Steps signImage s 3 3 t ∧
      t.pc = (if P = 16 then 0x2c84#64 + BitVec.ofNat 64 (4 * 2) else 0x2c84#64 + BitVec.ofNat 64 (4 * 4)) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hstJ := symRun_reloc psSymMJ psIndepMJ (psSub 70 1 psBlkMJ rfl (by decide)) s hpc
    (by simp [Result.obligs, psSymMJ.res, Oblig.all])
  set u := psSymMJ.res.st.toState s (psSymMJ.res.pc.eval s + ((SG_PS_BASE + BitVec.ofNat 64 (4 * 70)) - 0x1000#64)) with hu
  have hu_pc : u.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 0) := by
    rw [hu, SymState.toState_pc]; simp only [psSymMJ.res, E.eval]; decide
  have hregU : ∀ r, u.getReg r = s.getReg r := fun r => by rw [hu, SymState.toState_getReg]; cases r <;> rfl
  have hmemU : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil psMemNilMJ s _
  have hst0 := symRun_reloc csSym0 csIndep0 (s43Sub 0 2 csBlk0 rfl (by decide)) u hu_pc
    (by simp [Result.obligs, csSym0.res, Oblig.all])
  set v := csSym0.res.st.toState u (csSym0.res.pc.eval u + ((0x2c84#64 + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hv
  have hregV : RegsPreserved [.x5] u v := SymState.regsPreserved (by decide) u _
  have hmemV : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil csMemNil0 u _
  refine ⟨v, Steps.of_eq (hstJ.trans hst0) (by simp [psSymMJ.res, csSym0.res]) (by simp [psSymMJ.res, csSym0.res]),
    ?_, fun r hr => (hregV r hr).trans (hregU r), fun a => (hmemV a).trans (hmemU a)⟩
  rw [hv, SymState.toState_pc]
  simp only [csSym0.res, E.eval, CmpOp.eval, hregU, h21]
  by_cases h16 : P = 16
  · subst h16; decide
  · have hb : BitVec.ofNat 64 P ≠ 16#64 := fun heq => h16 (by
      have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt hP] at this; exact this)
    simp only [bne_iff_ne, ne_eq, hb, not_false_eq_true, decide_true, ↓reduceIte, if_neg h16]; decide

/-! ### Arithmetic helpers -/

theorem shl_shr_38_toNat (x : Word) : ((x <<< 38) >>> 38).toNat = x.toNat % 2 ^ 26 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 64 = 2 ^ 26 * 2 ^ 38 by norm_num, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by positivity)]

theorem ofNat_shl_small (l k m : Nat) (hm : 2 ^ k = m) (h : l * m < 2 ^ 64) :
    BitVec.ofNat 64 l <<< k = BitVec.ofNat 64 (l * m) := by
  subst hm
  apply BitVec.eq_of_toNat_eq
  have hl : l < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right l (by positivity)) h
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt hl, bv_ofNat_toNat_of_lt h,
    Nat.mod_eq_of_lt h]

theorem htParam_T (l : Fin 4) : htParamField l 11 = F5d.denseT l := rfl

/-! ### The label path (`s5 = l < 4`) -/

/-- From word `70` with `s5 = l < 4`: the stub stores `lo96 = v122 >>> 26` of the node at `s1` as 8 + 4 bytes at
`s0`, the label digit `(w0 mod 2^26) / T_l` at `ADDR_QT + 8 l`, and returns to `ps_m_next` (word `95`). -/
theorem ps_label_stub (n : NodeM) (l : Fin 4) (s : MachineState) (dst : Nat) (na : Word)
    (hpc : s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 70))
    (h2 : s.getReg .x2 = PS_SP_FRAME)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 dst) (hdst1 : 80 ≤ dst) (hdst2 : dst + 12 ≤ 2952)
    (h9 : s.getReg .x9 = na) (hna1 : na.toNat % 8 = 0) (hna2 : na.toNat + 16 ≤ 0x8000)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 l.val)
    (hlo : s.getMem na = n.1) (hhi : s.getMem (na + 8#64) = n.2.1.zeroExtend 64)
    (hro : RodataAt s) :
    ∃ st cyc t, st ≤ 100 ∧ cyc ≤ 110 ∧ Steps signImage s st cyc t ∧
      t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 95) ∧
      t.getReg .x8 = BitVec.ofNat 64 (dst + 12) ∧
      (∀ b < 8, t.getByte (BitVec.ofNat 64 dst + BitVec.ofNat 64 b) =
        ((n.1 >>> 26) ||| (n.2.1.zeroExtend 64 <<< 38)).extractLsb' (8 * b) 8) ∧
      (∀ b < 4, t.getByte (BitVec.ofNat 64 (dst + 8) + BitVec.ofNat 64 b) =
        (n.2.1.zeroExtend 64 >>> 26).extractLsb' (8 * b) 8) ∧
      (∀ a : Word, a.toNat < dst → t.getByte a = s.getByte a) ∧
      t.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) =
        BitVec.ofNat 64 ((n.1.toNat % 2 ^ 26) / F5d.denseT l) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(dst / 8 * 8, (dst + 19) / 8 * 8),
        (ADDR_QT.toNat + 8 * l.val, ADDR_QT.toNat + 8 * l.val + 8),
        (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s t := by
  have hl := l.isLt
  obtain ⟨u1, hst1, hu1_pc, hreg1, hmem1⟩ := ps_carried_entry s hpc l.val h21 (by omega)
  rw [if_neg (by omega)] at hu1_pc
  have hu1_2 : u1.getReg .x2 = PS_SP_FRAME := by rw [hreg1 .x2 (by decide), h2]
  have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 dst := by rw [hreg1 .x8 (by decide), h8]
  have hu1_9 : u1.getReg .x9 = na := by rw [hreg1 .x9 (by decide), h9]
  have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 l.val := by rw [hreg1 .x21 (by decide), h21]
  have hna8 : (na + 8#64).toNat = na.toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  -- `[4..10]`: loads, `t4 = v0`, `56(sp) = v1`
  have hobl2 : csSymL1.res.obligs u1 := by
    simp only [Result.obligs, csSymL1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_2, hu1_9, BitVec.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · apply accessValid_of_nat <;> (try simp only [PS_SP_FRAME, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]) <;> omega
    · apply accessValid_of_nat <;> (try simp only [hna8, MEMORY_BYTES]) <;> omega
    · apply accessValid_of_nat <;> (try simp only [MEMORY_BYTES]) <;> omega
  have hst2 := symRun_reloc csSymL1 csIndepL1 (s43Sub 4 7 csBlkL1 rfl (by decide)) u1 hu1_pc hobl2
  set u2 := csSymL1.res.st.toState u1 (csSymL1.res.pc.eval u1 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hu2
  have hu2_pc : u2.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 11) := by
    rw [hu2, SymState.toState_pc]; simp only [csSymL1.res, E.eval]; decide
  have hreg2 : RegsPreserved [.x6, .x7, .x29, .x30, .x31] u1 u2 := SymState.regsPreserved (by decide) u1 _
  have hmem2 : MemEqOutside [(PS_SP_FRAME.toNat + 56, DATA_BASE.toNat)] u1 u2 := by
    rw [hu2]; apply SymState.memEqOutside u1 _
    intro kv hkv a ha
    have h0 := ha (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
    simp only [csSymL1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; intro heq; simp only [Addr.eval, E.eval, hu1_2] at heq
    have := congrArg BitVec.toNat heq
    simp only [PS_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
  have hu2_6 : u2.getReg .x6 = n.1 := by
    rw [hu2, SymState.toState_getReg]; simp only [csSymL1.res, RegFile.get, E.eval, hu1_9, hmem1, hlo]
  have hu2_29 : u2.getReg .x29 = (n.1 >>> 26) ||| (n.2.1.zeroExtend 64 <<< 38) := by
    rw [hu2, SymState.toState_getReg]
    simp only [csSymL1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu1_9, hmem1, hlo, hhi]; rfl
  have hu2_v1 : u2.getMem (PS_SP_FRAME + 56#64) = n.2.1.zeroExtend 64 >>> 26 := by
    rw [hu2, SymState.toState_getMem]
    simp only [csSymL1.res, memEval, Addr.eval, E.eval, BinOp.eval, hu1_2, hu1_9, ↓reduceIte, hmem1, hhi]; rfl
  have hu2_2 : u2.getReg .x2 = PS_SP_FRAME := by rw [hreg2 .x2 (by decide), hu1_2]
  have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 dst := by rw [hreg2 .x8 (by decide), hu1_8]
  have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 l.val := by rw [hreg2 .x21 (by decide), hu1_21]
  have hro2 : RodataAt u2 := (hro.of_getMem_eq fun a _ => hmem1 a).of_memEqOutside hmem2
    (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  -- `[11..26]`: `q = (w0 mod 2^26) / T_l` to `ADDR_QT + 8 l`; `a0 = s0, a1 = v0, a2 = 8`
  have hl8 : l.val * 8 < 2 ^ 64 := by omega
  have hl128 : l.val * 128 < 2 ^ 64 := by omega
  have hsh3 : BitVec.ofNat 64 l.val <<< (3 : Nat) = BitVec.ofNat 64 (l.val * 8) := ofNat_shl_small l.val 3 8 rfl hl8
  have hsh7 : BitVec.ofNat 64 l.val <<< (7 : Nat) = BitVec.ofNat 64 (l.val * 128) :=
    ofNat_shl_small l.val 7 128 rfl hl128
  have hqtA : BitVec.ofNat 64 (l.val * 8) + 0x10e0#64 = ADDR_QT + BitVec.ofNat 64 (8 * l.val) := by
    rw [show l.val * 8 = 8 * l.val from Nat.mul_comm _ _]; exact BitVec.add_comm _ _
  have hTA : BitVec.ofNat 64 (l.val * 128) + 0xfffba8#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * (11 : Fin 16).val) := by
    have e : (128 * l.val + 8 * (11 : Fin 16).val) = 88 + l.val * 128 := by
      show 128 * l.val + 8 * 11 = _; omega
    rw [e, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm]
    congr 1
  have hT : u2.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * (11 : Fin 16).val)) =
      BitVec.ofNat 64 (F5d.denseT l) := by rw [hro2.htParam l 11, htParam_T]
  have hobl3 : csSymL1b.res.obligs u2 := by
    simp only [Result.obligs, csSymL1b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu2_21,
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, hsh3, hsh7, hqtA, hTA]
    refine ⟨?_, ?_⟩
    · apply accessValid_of_nat <;> (simp only [ADDR_QT, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    · apply accessValid_of_nat <;> (simp only [DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat, Fin.val_ofNat]; omega)
  have hst3 := symRun_reloc csSymL1b csIndepL1b (s43Sub 11 16 csBlkL1b rfl (by decide)) u2 hu2_pc hobl3
  set u3 := csSymL1b.res.st.toState u2 (csSymL1b.res.pc.eval u2 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hu3
  have hu3_pc : u3.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 27) := by
    rw [hu3, SymState.toState_pc]; simp only [csSymL1b.res, E.eval]; decide
  have hreg3 : RegsPreserved [.x5, .x10, .x11, .x12, .x28, .x30] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmem3 : MemEqOutside [(ADDR_QT.toNat + 8 * l.val, ADDR_QT.toNat + 8 * l.val + 8)] u2 u3 := by
    rw [hu3]; apply SymState.memEqOutside u2 _
    intro kv hkv a ha
    have h0 := ha (ADDR_QT.toNat + 8 * l.val, ADDR_QT.toNat + 8 * l.val + 8) (by simp)
    simp only [csSymL1b.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; intro heq
    simp only [Addr.eval, E.eval, BinOp.eval, hu2_21, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, hsh3, hqtA] at heq
    have := congrArg BitVec.toNat heq
    simp only [ADDR_QT, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
  have hTpos : 0 < F5d.denseT l := F5d.denseT_pos l
  have hTlt : F5d.denseT l < 2 ^ 64 := lt_of_le_of_lt (F5d.denseT_le l) (by norm_num)
  have hu3_qt : u3.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) =
      BitVec.ofNat 64 ((n.1.toNat % 2 ^ 26) / F5d.denseT l) := by
    rw [hu3, SymState.toState_getMem]
    simp only [csSymL1b.res, memEval, Addr.eval, E.eval, BinOp.eval, hu2_21, BitVec.toNat_ofNat, Nat.reduceMod,
      Nat.reducePow, hsh3, hsh7, hqtA, hTA, hT, ↓reduceIte, hu2_6]
    have hT0 : BitVec.ofNat 64 (F5d.denseT l) ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hTlt] at this; simp at this; omega
    unfold rv64_divu
    rw [if_neg (by simpa using hT0)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, shl_shr_38_toNat, bv_ofNat_toNat_of_lt hTlt, bv_ofNat_toNat_of_lt
      (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num)))]
    norm_num
  have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 dst := by
    rw [hu3, SymState.toState_getReg]; simp only [csSymL1b.res, RegFile.get, E.eval, hu2_8]
  have hu3_11 : u3.getReg .x11 = (n.1 >>> 26) ||| (n.2.1.zeroExtend 64 <<< 38) := by
    rw [hu3, SymState.toState_getReg]; simp only [csSymL1b.res, RegFile.get, E.eval, hu2_29]
  have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 8 := by
    rw [hu3, SymState.toState_getReg]; simp only [csSymL1b.res, RegFile.get, E.eval]
  -- `[27]` JAL `store_le_bytes` (8 B)
  have hfj1 : fetch signImage u3 = some (.base (.JAL .x1 (-5616#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_s43 27 0xa11fe0ef#32 rfl u3 (by rw [hu3_pc])]; rfl
  have hstJ1 := Steps.of_jal_ra hfj1
  set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 (-5616#21)) with hu4
  have hu4_pc : u4.pc = 0x1700#64 := by
    change u3.pc + _ = _; rw [hu3_pc]; decide
  have hdstv : (BitVec.ofNat 64 dst).toNat = dst := bv_ofNat_toNat_of_lt (by omega)
  have hdst8v : (BitVec.ofNat 64 (dst + 8)).toNat = dst + 8 := bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨u5, hstS1, hu5_pc, hu5_b, hu5_bout, hu5_mout, hregS1⟩ :=
    storeLeBytes_spec codeAt_SG_store_le_bytes u4 hu4_pc
      (BitVec.ofNat 64 dst) ((n.1 >>> 26) ||| (n.2.1.zeroExtend 64 <<< 38)) 8 (by decide) (by decide)
      (by rw [hdstv]; simp only [MEMORY_BYTES]; omega)
      (by rw [hu4, jal_getReg_ne _ _ _ (by decide), hu3_10])
      (by rw [hu4, jal_getReg_ne _ _ _ (by decide), hu3_11])
      (by rw [hu4, jal_getReg_ne _ _ _ (by decide), hu3_12])
  have hu5_pc' : u5.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 28) := by
    rw [hu5_pc, hu4, jal_getReg_x1, hu3_pc]; decide
  have hu5_2 : u5.getReg .x2 = PS_SP_FRAME := by
    rw [hregS1 .x2 (by decide), hu4, jal_getReg_ne _ _ _ (by decide), hreg3 .x2 (by decide), hu2_2]
  have hu5_8 : u5.getReg .x8 = BitVec.ofNat 64 dst := by
    rw [hregS1 .x8 (by decide), hu4, jal_getReg_ne _ _ _ (by decide), hreg3 .x8 (by decide), hu2_8]
  have hspv : (PS_SP_FRAME + 56#64).toNat = PS_SP_FRAME.toNat + 56 := by
    simp only [PS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hspF : PS_SP_FRAME.toNat = 0xfffb10 := rfl
  have hqtF : ADDR_QT.toNat = 0x10e0 := rfl
  have hu5_v1 : u5.getMem (PS_SP_FRAME + 56#64) = n.2.1.zeroExtend 64 >>> 26 := by
    have e1 : ∀ rng ∈ [((BitVec.ofNat 64 dst).toNat / 8 * 8, ((BitVec.ofNat 64 dst).toNat + 8 + 7) / 8 * 8)],
        (PS_SP_FRAME + 56#64).toNat < rng.1 ∨ rng.2 ≤ (PS_SP_FRAME + 56#64).toNat := by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right
      rw [hdstv, hspv, hspF]; omega
    have e2 : ∀ rng ∈ [(ADDR_QT.toNat + 8 * l.val, ADDR_QT.toNat + 8 * l.val + 8)],
        (PS_SP_FRAME + 56#64).toNat < rng.1 ∨ rng.2 ≤ (PS_SP_FRAME + 56#64).toNat := by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right
      rw [hspv, hspF, hqtF]; omega
    rw [hu5_mout _ e1, hu4, jal_getMem, hmem3 _ e2, hu2_v1]
  -- `[28..30]`: `a0 = s0 + 8, a1 = 56(sp), a2 = 4`
  have hobl6 : csSymL2.res.obligs u5 := by
    simp only [Result.obligs, csSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu5_2]
    apply accessValid_of_nat <;> (try simp only [hspv, hspF, MEMORY_BYTES]) <;> omega
  have hst6 := symRun_reloc csSymL2 csIndepL2 (s43Sub 28 3 csBlkL2 rfl (by decide)) u5 hu5_pc' hobl6
  set u6 := csSymL2.res.st.toState u5 (csSymL2.res.pc.eval u5 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hu6
  have hu6_pc : u6.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 31) := by
    rw [hu6, SymState.toState_pc]; simp only [csSymL2.res, E.eval]; decide
  have hreg6 : RegsPreserved [.x10, .x11, .x12] u5 u6 := SymState.regsPreserved (by decide) u5 _
  have hmem6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil csMemNilL2 u5 _
  have hu6_10 : u6.getReg .x10 = BitVec.ofNat 64 (dst + 8) := by
    rw [hu6, SymState.toState_getReg]
    simp only [csSymL2.res, RegFile.get, E.eval, BinOp.eval, hu5_8]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hdstv, hdst8v]; simp only [BitVec.toNat_ofNat]; omega
  have hu6_11 : u6.getReg .x11 = n.2.1.zeroExtend 64 >>> 26 := by
    rw [hu6, SymState.toState_getReg]
    simp only [csSymL2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu5_2, hu5_v1]
  have hu6_12 : u6.getReg .x12 = BitVec.ofNat 64 4 := by
    rw [hu6, SymState.toState_getReg]; simp only [csSymL2.res, RegFile.get, E.eval]
  -- `[31]` JAL `store_le_bytes` (4 B)
  have hfj2 : fetch signImage u6 = some (.base (.JAL .x1 (-5632#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_s43 31 0xa01fe0ef#32 rfl u6 (by rw [hu6_pc])]; rfl
  have hstJ2 := Steps.of_jal_ra hfj2
  set u7 := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 (-5632#21)) with hu7
  have hu7_pc : u7.pc = 0x1700#64 := by
    change u6.pc + _ = _; rw [hu6_pc]; decide
  obtain ⟨u8, hstS2, hu8_pc, hu8_b, hu8_bout, hu8_mout, hregS2⟩ :=
    storeLeBytes_spec codeAt_SG_store_le_bytes u7 hu7_pc
      (BitVec.ofNat 64 (dst + 8)) (n.2.1.zeroExtend 64 >>> 26) 4 (by decide) (by decide)
      (by rw [hdst8v]; simp only [MEMORY_BYTES]; omega)
      (by rw [hu7, jal_getReg_ne _ _ _ (by decide), hu6_10])
      (by rw [hu7, jal_getReg_ne _ _ _ (by decide), hu6_11])
      (by rw [hu7, jal_getReg_ne _ _ _ (by decide), hu6_12])
  have hu8_pc' : u8.pc = 0x2c84#64 + BitVec.ofNat 64 (4 * 32) := by
    rw [hu8_pc, hu7, jal_getReg_x1, hu6_pc]; decide
  have hu8_8 : u8.getReg .x8 = BitVec.ofNat 64 dst := by
    rw [hregS2 .x8 (by decide), hu7, jal_getReg_ne _ _ _ (by decide), hreg6 .x8 (by decide), hu5_8]
  -- `[32..33]`: `s0 += 12; jal zero, ps_m_next`
  have hst9 := symRun_reloc csSymL3 csIndepL3 (s43Sub 32 2 csBlkL3 rfl (by decide)) u8 hu8_pc'
    (by simp [Result.obligs, csSymL3.res, Oblig.all])
  set u9 := csSymL3.res.st.toState u8 (csSymL3.res.pc.eval u8 + ((0x2c84#64 + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hu9
  have hu9_pc : u9.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 95) := by
    rw [hu9, SymState.toState_pc]; simp only [csSymL3.res, E.eval]; decide
  have hu9_8 : u9.getReg .x8 = BitVec.ofNat 64 (dst + 12) := by
    rw [hu9, SymState.toState_getReg]
    simp only [csSymL3.res, RegFile.get, E.eval, BinOp.eval, hu8_8]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hdstv, bv_ofNat_toNat_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]
  have hreg9 : RegsPreserved [.x8] u8 u9 := SymState.regsPreserved (by decide) u8 _
  have hmem9 : ∀ a, u9.getMem a = u8.getMem a := SymState.memEq_of_nil csMemNilL3 u8 _
  have hbyte9 : ∀ a, u9.getByte a = u8.getByte a := fun a => by unfold MachineState.getByte; rw [hmem9]
  have hbyte7 : ∀ a, u7.getByte a = u5.getByte a := fun a => by
    unfold MachineState.getByte; rw [hu7, jal_getMem, hmem6]
  have hbyte4 : ∀ a, u4.getByte a = u3.getByte a := fun a => by
    unfold MachineState.getByte; rw [hu4, jal_getMem]
  have hregAll : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s u9 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hreg9 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregS2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hu7, jal_getReg_ne _ _ _ hr1, hreg6 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregS1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu4, jal_getReg_ne _ _ _ hr1,
      hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hsteps : Steps signImage s 97 100 u9 :=
    Steps.of_eq (((((((((hst1.trans hst2).trans hst3).trans hstJ1).trans hstS1).trans hst6).trans hstJ2).trans
      hstS2).trans hst9))
      (by simp [csSymL1.res, csSymL1b.res, csSymL2.res, csSymL3.res])
      (by simp [csSymL1.res, csSymL1b.res, csSymL2.res, csSymL3.res])
  -- bytes
  have hB1 : ∀ b < 8, u9.getByte (BitVec.ofNat 64 dst + BitVec.ofNat 64 b) =
      ((n.1 >>> 26) ||| (n.2.1.zeroExtend 64 <<< 38)).extractLsb' (8 * b) 8 := by
    intro b hb
    have hv : (BitVec.ofNat 64 dst + BitVec.ofNat 64 b).toNat = dst + b := by
      rw [BitVec.toNat_add, hdstv, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [hbyte9, hu8_bout _ (Or.inl (by rw [hv, hdst8v]; omega)), hbyte7, hu5_b b hb]
  have hB2 : ∀ b < 4, u9.getByte (BitVec.ofNat 64 (dst + 8) + BitVec.ofNat 64 b) =
      (n.2.1.zeroExtend 64 >>> 26).extractLsb' (8 * b) 8 := by
    intro b hb; rw [hbyte9, hu8_b b hb]
  have hB3 : ∀ a : Word, a.toNat < dst → u9.getByte a = s.getByte a := by
    intro a ha
    rw [hbyte9, hu8_bout _ (Or.inl (by rw [hdst8v]; omega)), hbyte7, hu5_bout _ (Or.inl (by rw [hdstv]; exact ha)),
      hbyte4]
    unfold MachineState.getByte
    have halign : (alignToDword a).toNat < dst := by rw [alignToDword_toNat]; omega
    have e3 : ∀ rng ∈ [(ADDR_QT.toNat + 8 * l.val, ADDR_QT.toNat + 8 * l.val + 8)],
        (alignToDword a).toNat < rng.1 ∨ rng.2 ≤ (alignToDword a).toNat := by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hqtF]
      -- the QT words lie above the signature buffer only if `dst ≤ 0x10e0`
      omega
    have e4 : ∀ rng ∈ [(PS_SP_FRAME.toNat + 56, DATA_BASE.toNat)],
        (alignToDword a).toNat < rng.1 ∨ rng.2 ≤ (alignToDword a).toNat := by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hspF]; omega
    rw [hmem3 _ e3, hmem2 _ e4, hmem1]
  have hQ : u9.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) =
      BitVec.ofNat 64 ((n.1.toNat % 2 ^ 26) / F5d.denseT l) := by
    have hqv : (ADDR_QT + BitVec.ofNat 64 (8 * l.val)).toNat = 0x10e0 + 8 * l.val := by
      rw [BitVec.toNat_add, hqtF, bv_ofNat_toNat_of_lt (by omega)]; omega
    have e5 : ∀ rng ∈ [((BitVec.ofNat 64 (dst + 8)).toNat / 8 * 8, ((BitVec.ofNat 64 (dst + 8)).toNat + 4 + 7) / 8 * 8)],
        (ADDR_QT + BitVec.ofNat 64 (8 * l.val)).toNat < rng.1 ∨ rng.2 ≤ (ADDR_QT + BitVec.ofNat 64 (8 * l.val)).toNat := by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; rw [hqv, hdst8v]; omega
    have e6 : ∀ rng ∈ [((BitVec.ofNat 64 dst).toNat / 8 * 8, ((BitVec.ofNat 64 dst).toNat + 8 + 7) / 8 * 8)],
        (ADDR_QT + BitVec.ofNat 64 (8 * l.val)).toNat < rng.1 ∨ rng.2 ≤ (ADDR_QT + BitVec.ofNat 64 (8 * l.val)).toNat := by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; rw [hqv, hdstv]; omega
    rw [hmem9, hu8_mout _ e5, hu7, jal_getMem, hmem6, hu5_mout _ e6, hu4, jal_getMem, hu3_qt]
  have hM : MemEqOutside [(dst / 8 * 8, (dst + 19) / 8 * 8),
      (ADDR_QT.toNat + 8 * l.val, ADDR_QT.toNat + 8 * l.val + 8),
      (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s u9 := by
    intro a ha
    have h0 := ha (dst / 8 * 8, (dst + 19) / 8 * 8) (by simp)
    have h1 := ha (ADDR_QT.toNat + 8 * l.val, ADDR_QT.toNat + 8 * l.val + 8) (by simp)
    have h2' := ha (PS_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
    have e7 : ∀ rng ∈ [((BitVec.ofNat 64 (dst + 8)).toNat / 8 * 8, ((BitVec.ofNat 64 (dst + 8)).toNat + 4 + 7) / 8 * 8)],
        a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; rw [hdst8v]; omega
    have e8 : ∀ rng ∈ [((BitVec.ofNat 64 dst).toNat / 8 * 8, ((BitVec.ofNat 64 dst).toNat + 8 + 7) / 8 * 8)],
        a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; rw [hdstv]; omega
    rw [hmem9, hu8_mout a e7, hu7, jal_getMem, hmem6, hu5_mout a e8, hu4, jal_getMem,
      hmem3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmem2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h2'), hmem1]
  exact ⟨97, 100, u9, by decide, by decide, hsteps, hu9_pc, hu9_8, hB1, hB2, hB3, hQ, hregAll, hM⟩

/-! ### The gate path (`s5 = 16`) -/

/-- From word `70` with `s5 = 16`: the stub loads `t1 = mem[s1]` and jumps back to word `71` (the old `MC1` tail). -/
theorem ps_gate_entry (s : MachineState) (hpc : s.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 70))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 16) (na : Word) (h9 : s.getReg .x9 = na)
    (hna1 : na.toNat % 8 = 0) (hna2 : na.toNat + 8 ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = SG_PS_BASE + BitVec.ofNat 64 (4 * 71) ∧
      t.getReg .x6 = s.getMem na ∧ RegsPreserved [.x5, .x6] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨u, hst1, hu_pc, hreg1, hmem1⟩ := ps_carried_entry s hpc 16 h21 (by decide)
  rw [if_pos rfl] at hu_pc
  have hu9 : u.getReg .x9 = na := by rw [hreg1 .x9 (by decide), h9]
  have hobl : csSymG.res.obligs u := by
    simp only [Result.obligs, csSymG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9, BitVec.add_zero]
    exact accessValid_of_nat _ _ hna2 hna1
  have hst2 := symRun_reloc csSymG csIndepG (s43Sub 2 2 csBlkG rfl (by decide)) u hu_pc hobl
  set v := csSymG.res.st.toState u (csSymG.res.pc.eval u + ((0x2c84#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hv
  have hregV : RegsPreserved [.x6] u v := SymState.regsPreserved (by decide) u _
  have hmemV : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil csMemNilG u _
  refine ⟨v, Steps.of_eq (hst1.trans hst2) (by simp [csSymG.res]) (by simp [csSymG.res]), ?_, ?_,
    fun r hr => ?_, fun a => (hmemV a).trans (hmem1 a)⟩
  · rw [hv, SymState.toState_pc]; simp only [csSymG.res, E.eval]; decide
  · rw [hv, SymState.toState_getReg]
    simp only [csSymG.res, RegFile.get, E.eval, Addr.eval, hu9, BitVec.add_zero, hmem1]
  · have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    have h6 : r ∉ [Reg.x6] := fun hm => hr (by simp at hm; subst hm; decide)
    rw [hregV r h6, hreg1 r (by simpa using h5)]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
