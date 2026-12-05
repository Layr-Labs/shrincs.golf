import ShrincsGolfCandidate.Bgs4.Machine.EgCheck

/-!
# The Exp-Golomb select-table decoder: machine run (`EgGen.lean`)

The decoder (`genCode`, 35 words and `j init_tables`):
```
        lui  t0, 0xffd        ; addi t0, t0, 0x630           t0 = SEL_BASE (write pointer)
LOOP:   slti t6, t5, 32       ; beqz t6, NR                  fewer than 32 bits left?
        lwu  t6, 0(sp)        ; addi sp, sp, 4               refill: next stream word
        slli t6, t6, 32       ; srl  t6, t6, t5
        or   t4, t4, t6       ; addi t5, t5, 32
NR:     addi t3, zero, 1      ; jal  a7, EG                  t2 = run length
STORE:  sh   t1, 0(t0)        ; addi t0, t0, 2               write t1, t1 + 1, … (t2 entries)
        addi t1, t1, 1        ; addi t2, t2, -1
        bnez t2, STORE
        beqz t4, DONE                                        no bits left: last run done
        addi t3, zero, 2      ; jal  a7, EG                  t2 = gap + 1
        add  t1, t1, t2       ; addi t1, t1, -1   ; j LOOP
EG:     bltz t4, ONE                                         count leading zeros into t3, t5
Z:      slli t4, t4, 1        ; addi t3, t3, 1    ; addi t5, t5, -1   ; bgez t4, Z
ONE:    sub  t6, zero, t3     ; srl  t2, t4, t6              t2 = top t3 bits
        sll  t4, t4, t3       ; sub  t5, t5, t3   ; jalr zero, 0(a7)
DONE:   lui  sp, 0xffd        ; addi sp, sp, 0x630           sp = SEL_BASE
        j    init_tables
```
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.EgGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

/-- The decoder, words `0..34`; word `35` is `j init_tables` (`jw`, image specific). -/
def egBody : List (BitVec 32) := [0x00ffd2b7#32, 0x63028293#32, 0x020f2f93#32, 0x000f8e63#32,
  0x00016f83#32, 0x00410113#32, 0x020f9f93#32, 0x01efdfb3#32, 0x01feeeb3#32, 0x020f0f13#32,
  0x00100e13#32, 0x030008ef#32, 0x00629023#32, 0x00228293#32, 0x00130313#32, 0xfff38393#32,
  0xfe0398e3#32, 0x040e8063#32, 0x00200e13#32, 0x010008ef#32, 0x00730333#32, 0xfff30313#32,
  0xfb1ff06f#32, 0x000eca63#32, 0x001e9e93#32, 0x001e0e13#32, 0xffff0f13#32, 0xfe0edae3#32,
  0x41c00fb3#32, 0x01fed3b3#32, 0x01ce9eb3#32, 0x41cf0f33#32, 0x00088067#32, 0x00ffd137#32,
  0x63010113#32]

def egCode (jw : BitVec 32) : List (BitVec 32) := egBody ++ [jw]

theorem egCode_length (jw : BitVec 32) : (egCode jw).length = 36 := rfl

/-! ### 2. What the kernel check says about one run -/

theorem runOK_of {j : Nat} (hj : j < NR) : runOK j = true := by
  have h := allBelow_spec runOK 11 0 runOK_all j (Nat.lt_of_lt_of_le hj (by decide))
  rwa [Nat.zero_add] at h

/-- Facts of every run. -/
structure RunFacts (j : Nat) : Prop where
  c64 : gC j < 64
  rd : gC j < 32 → SEL_LO + 2 * gK j ≤ DB_N + 4 * gW j ∧ 4 * gW j + 4 ≤ NBT
  zl : zOK (bA j) (zL j) = true
  len1 : 1 ≤ len j
  klen : gK j + len j ≤ 5352
  ent : ∀ m < len j, gR j + m = d180SelN (gK j + m)
  tt : gT j = rs j + (if j + 1 < NR then gT (j + 1) else 0)

/-- Facts of a run that is not the last. -/
structure MidFacts (j : Nat) : Prop where
  bl : bL j ≠ 0#64
  zg : zOK (bL j) (zG j) = true
  gap1 : 1 ≤ gap j
  k1 : gK (j + 1) = gK j + len j
  r1 : gR (j + 1) = gR j + len j + gap j - 1
  b1 : bX (j + 1) = bG j
  c1 : cX (j + 1) = cG j
  w1 : gW (j + 1) = wA j

/-- Facts of the last run. -/
structure LastFacts (j : Nat) : Prop where
  bl : bL j = 0#64
  k : gK j + len j = 5352

theorem run_facts {j : Nat} (hj : j < NR) :
    RunFacts j ∧ (j + 1 < NR → MidFacts j) ∧ (¬ j + 1 < NR → LastFacts j) := by
  have h := runOK_of hj
  unfold runOK at h
  rw [if_pos hj] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc64, hrd⟩, hzl⟩, hlen⟩, hk⟩, hent⟩, htt⟩, hrest⟩ := h
  refine ⟨⟨hc64, fun hc => ?_, hzl, hlen, hk, fun m hm => ?_, htt⟩, fun hl => ?_, fun hl => ?_⟩
  · rw [if_pos hc] at hrd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrd
    exact hrd
  · unfold entOK at hent
    rw [List.all_eq_true] at hent
    exact beq_iff_eq.mp (hent m (List.mem_range.mpr hm))
  · rw [if_pos hl] at hrest
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hrest
    obtain ⟨⟨⟨⟨⟨⟨⟨hbl, hzg⟩, hg⟩, hk1⟩, hr1⟩, hb1⟩, hc1⟩, hw1⟩ := hrest
    exact ⟨hbl, hzg, hg, hk1, hr1, hb1, hc1, hw1⟩
  · rw [if_neg hl] at hrest
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    exact ⟨hrest.1, hrest.2⟩

theorem zOK_lt {x : Word} {z : Nat} (h : zOK x z = true) {i : Nat} (hi : i < z) :
    BitVec.slt (x <<< i) 0#64 = false := by
  unfold zOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have := h.1 i (List.mem_range.mpr hi)
  simpa using this

theorem zOK_eq {x : Word} {z : Nat} (h : zOK x z = true) : BitVec.slt (x <<< z) 0#64 = true := by
  unfold zOK at h
  rw [Bool.and_eq_true] at h
  exact h.2

/-! ### 3. Helpers -/

theorem se0 : signExtend12 0#12 = 0#64 := by decide
theorem se1 : signExtend12 1#12 = 1#64 := by decide
theorem se2 : signExtend12 2#12 = 2#64 := by decide
theorem se4 : signExtend12 4#12 = 4#64 := by decide
theorem se32 : signExtend12 32#12 = BitVec.ofNat 64 32 := by decide
theorem seM1 : signExtend12 0xfff#12 = 0xffffffffffffffff#64 := by decide
theorem sh1 : (BitVec.zeroExtend 64 (1#6 : BitVec 6)).toNat % 64 = 1 := by decide
theorem sh32 : (BitVec.zeroExtend 64 (32#6 : BitVec 6)).toNat % 64 = 32 := by decide
theorem lui_sel : luiVal 0xffd#20 + 0 + signExtend12 0x630#12 = BitVec.ofNat 64 SEL_LO := by decide

theorem pc_next (G : Word) (n : Nat) :
    G + BitVec.ofNat 64 (4 * n) + 4 = G + BitVec.ofNat 64 (4 * (n + 1)) := by
  rw [BitVec.add_assoc, show (4 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
    show 4 * n + 4 = 4 * (n + 1) by omega]

theorem pc_next' (G : Word) (n : Nat) :
    G + BitVec.ofNat 64 (4 * n) + 4#64 = G + BitVec.ofNat 64 (4 * (n + 1)) := pc_next G n

theorem pc_off (G : Word) (n m : Nat) (off : Word)
    (h : BitVec.ofNat 64 (4 * n) + off = BitVec.ofNat 64 (4 * m)) :
    G + BitVec.ofNat 64 (4 * n) + off = G + BitVec.ofNat 64 (4 * m) := by
  rw [BitVec.add_assoc, h]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this

theorem ofNat_toNat' (x : Word) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem add_ofNat_succ (a : Word) (i : Nat) :
    a + BitVec.ofNat 64 i + signExtend12 1#12 = a + BitVec.ofNat 64 (i + 1) := by
  rw [show signExtend12 1#12 = BitVec.ofNat 64 1 by decide, BitVec.add_assoc, bv_ofNat_add]

theorem sub_succ (c a : Word) : c - a + 0xffffffffffffffff#64 = c - (a + 1#64) := by
  rw [BitVec.sub_eq_add_neg c (a + 1#64), BitVec.neg_add, BitVec.sub_eq_add_neg (-a),
    BitVec.sub_eq_add_neg c a, BitVec.add_assoc]
  congr 2

theorem sub_ofNat_succ (c : Word) (i : Nat) :
    c - BitVec.ofNat 64 i + signExtend12 0xfff#12 = c - BitVec.ofNat 64 (i + 1) := by
  rw [seM1, sub_succ, BitVec.ofNat_add]

theorem shl_succ (x : Word) (i : Nat) :
    x <<< i <<< ((BitVec.zeroExtend 64 (1#6 : BitVec 6)).toNat % 64) = x <<< (i + 1) := by
  rw [sh1]; exact (BitVec.shiftLeft_add x i 1).symm

theorem getReg_x0 (s : MachineState) : s.getReg .x0 = 0#64 := rfl

theorem slt_ofNat32 {c : Nat} (h : c < 64) :
    BitVec.slt (BitVec.ofNat 64 c) (signExtend12 32#12) = decide (c < 32) := by
  rw [se32, bv_ofNat_slt (by omega) (by decide)]

theorem getByte_of_mem {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (b : Word) :
    t.getByte b = s.getByte b := by
  unfold MachineState.getByte; rw [h]

theorem getHalfword_of_mem {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (b : Word) :
    t.getHalfword b = s.getHalfword b := by
  unfold MachineState.getHalfword; rw [h]

theorem getReg_setHalfword (s : MachineState) (a : Word) (v : BitVec 16) (r : Reg) :
    (s.setHalfword a v).getReg r = s.getReg r := by
  cases r <;> rfl

/-- A halfword store leaves every byte outside its two bytes alone. -/
theorem getByte_setHalfword_ne (s : MachineState) (A b : Word) (h : BitVec 16)
    (hA : A.toNat % 2 = 0) (hne : b.toNat < A.toNat ∨ A.toNat + 2 ≤ b.toNat) :
    (s.setHalfword A h).getByte b = s.getByte b := by
  simp only [MachineState.getByte, MachineState.setHalfword]
  by_cases hal : alignToDword b = alignToDword A
  · rw [hal, MachineState.getMem_setMem_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [extractByte_getLsbD, extractByte_getLsbD]
    have hbo := byteOffset_lt_8 b
    have hpos : byteOffset A / 2 < 4 := by have := byteOffset_lt_8 A; omega
    rw [replaceHalfword_getLsbD _ _ _ hpos _ (by omega)]
    have h1 := alignToDword_add_byteOffset A
    have h2 := alignToDword_add_byteOffset b
    rw [hal] at h2
    have hb2 : byteOffset A % 2 = 0 := by rw [byteOffset_eq]; omega
    have hnot : ¬ (byteOffset A / 2 * 16 ≤ byteOffset b * 8 + i ∧
        byteOffset b * 8 + i < byteOffset A / 2 * 16 + 16) := by omega
    rw [if_neg hnot]
  · rw [MachineState.getMem_setMem_ne hal]

/-- A 4-aligned word is its four bytes (little endian). -/
theorem getWord32_toNat_bytes (s : MachineState) (a : Word) (ha : a.toNat % 4 = 0) :
    (s.getWord32 a).toNat = (s.getByte a).toNat + 256 * (s.getByte (a + BitVec.ofNat 64 1)).toNat +
      65536 * (s.getByte (a + BitVec.ofNat 64 2)).toNat +
      16777216 * (s.getByte (a + BitVec.ofNat 64 3)).toNat := by
  have hlt := a.isLt
  have hk : ∀ k : Nat, k < 4 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    intro k hk; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hal : ∀ k : Nat, k < 4 → alignToDword (a + BitVec.ofNat 64 k) = alignToDword a := by
    intro k hk'
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, hk k hk']
    omega
  have hbo : ∀ k : Nat, k < 4 → byteOffset (a + BitVec.ofNat 64 k) = byteOffset a + k := by
    intro k hk'; rw [byteOffset_eq, byteOffset_eq, hk k hk']; omega
  unfold MachineState.getWord32 MachineState.getByte
  rw [hal 1 (by omega), hal 2 (by omega), hal 3 (by omega), hbo 1 (by omega), hbo 2 (by omega),
    hbo 3 (by omega), byteOffset_eq]
  generalize s.getMem (alignToDword a) = w
  simp only [extractWord32, extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hb : a.toNat % 8 / 4 * 32 = a.toNat % 8 * 8 := by omega
  rw [hb, show (a.toNat % 8 + 1) * 8 = a.toNat % 8 * 8 + 8 by ring,
    show (a.toNat % 8 + 2) * 8 = a.toNat % 8 * 8 + 16 by ring,
    show (a.toNat % 8 + 3) * 8 = a.toNat % 8 * 8 + 24 by ring, pow_add, pow_add, pow_add,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  generalize w.toNat / 2 ^ (a.toNat % 8 * 8) = x
  omega

/-! ### 4. The decoder's single steps -/

section Steps
variable {img : Image} {G : Word} {jw : BitVec 32}

theorem fetchI (hc : CodeAt img G (egCode jw)) (idx : Nat) (w : BitVec 32)
    (hw : (egCode jw)[idx]? = some w) (i : Instruction) (hd : decodeInstruction w = some i)
    (s : MachineState) (hpc : s.pc = G + BitVec.ofNat 64 (4 * idx)) : fetch img s = some i := by
  rw [CodeAt.fetch_at hc idx w hw s hpc, hd]

theorem steps_alu {s : MachineState} {i : Instruction} {rd : Reg} {op : BinOp} {a b : Src}
    (hf : fetch img s = some i) (hm : classify i = some (.alu rd op a b))
    (hcy : instructionCycles i = 1) :
    Steps img s 1 1 ((s.setReg rd (op.eval (a.eval s) (b.eval s))).setPC (s.pc + 4)) :=
  Steps.of_eq (Steps.step hf (classify_sound hm s) (Steps.refl _)) rfl (by rw [hcy])

theorem steps_br {s : MachineState} {i : Instruction} {op : CmpOp} {r1 r2 : Reg} {off : Word}
    (hf : fetch img s = some i) (hm : classify i = some (.branch op r1 r2 off))
    (hcy : instructionCycles i = 1) :
    Steps img s 1 1
      (s.setPC (if op.eval (s.getReg r1) (s.getReg r2) then s.pc + off else s.pc + 4)) :=
  Steps.of_eq (Steps.step hf (classify_sound hm s) (Steps.refl _)) rfl (by rw [hcy])

theorem steps_jal {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch img s = some (.base (.JAL rd off))) :
    Steps img s 1 1 ((s.setReg rd (s.pc + 4)).setPC (s.pc + signExtend21 off)) :=
  Steps.of_eq (Steps.step hf (classify_sound (m := .jal rd (signExtend21 off)) rfl s)
    (Steps.refl _)) rfl rfl

theorem steps_j0 {s : MachineState} {off : BitVec 21}
    (hf : fetch img s = some (.base (.JAL .x0 off))) :
    Steps img s 1 1 (s.setPC (s.pc + signExtend21 off)) :=
  Steps.of_eq (Steps.step hf (classify_sound (m := .jal .x0 (signExtend21 off)) rfl s)
    (Steps.refl _)) rfl rfl

theorem steps_jalr0 {s : MachineState} {rs : Reg} {off : BitVec 12}
    (hf : fetch img s = some (.base (.JALR .x0 rs off))) :
    Steps img s 1 1 (s.setPC ((s.getReg rs + signExtend12 off) &&& ~~~1#64)) :=
  Steps.of_eq (Steps.step hf (classify_sound (m := .jalr .x0 rs (signExtend12 off)) rfl s)
    (Steps.refl _)) rfl rfl

/-- `t` is `s` with `rd ← v` and `pc ← p`; memory and the other registers unchanged. -/
structure AluPost (s : MachineState) (rd : Reg) (v p : Word) (t : MachineState) : Prop where
  pc : t.pc = p
  mem : ∀ a, t.getMem a = s.getMem a
  val : t.getReg rd = v
  oth : ∀ r, r ≠ rd → t.getReg r = s.getReg r

theorem AluPost.mk' (s : MachineState) {rd : Reg} (hrd : rd ≠ .x0) (v p : Word) :
    AluPost s rd v p ((s.setReg rd v).setPC p) :=
  ⟨rfl, fun a => by simp, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hr => by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]⟩

/-- An ALU word `idx` (`rd ← v`), as a step. -/
theorem alu_word (hc : CodeAt img G (egCode jw)) (idx : Nat) (w : BitVec 32)
    (hw : (egCode jw)[idx]? = some w) (i : Instruction) (hd : decodeInstruction w = some i)
    {rd : Reg} {op : BinOp} {a b : Src} (hm : classify i = some (.alu rd op a b))
    (hcy : instructionCycles i = 1) (hrd : rd ≠ .x0) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s rd (op.eval (a.eval s) (b.eval s)) (G + BitVec.ofNat 64 (4 * (idx + 1))) t := by
  have h := steps_alu (fetchI hc idx w hw i hd s hpc) hm hcy
  rw [hpc, pc_next] at h
  exact ⟨_, h, AluPost.mk' s hrd _ _⟩

theorem w0 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x5 (luiVal 0xffd#20 + 0) (G + BitVec.ofNat 64 (4 * 1)) t :=
  alu_word hc 0 _ rfl (.base (.LUI .x5 0xffd#20)) rfl rfl rfl (by decide) s hpc

theorem w1 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 1)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x5 (s.getReg .x5 + signExtend12 0x630#12) (G + BitVec.ofNat 64 (4 * 2)) t :=
  alu_word hc 1 _ rfl (.base (.ADDI .x5 .x5 0x630#12)) rfl rfl rfl (by decide) s hpc

theorem w2 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 2)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x31
      (if BitVec.slt (s.getReg .x30) (signExtend12 32#12) then 1 else 0) (G + BitVec.ofNat 64 (4 * 3)) t :=
  alu_word hc 2 _ rfl (.base (.SLTI .x31 .x30 32#12)) rfl rfl rfl (by decide) s hpc

theorem w3_eq (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 3)) (h : s.getReg .x31 = 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 10))) := by
  have hs := steps_br (fetchI hc 3 _ rfl (.base (.BEQ .x31 .x0 28#13)) rfl s hpc) rfl rfl
  have hcond : CmpOp.eq.eval (s.getReg .x31) (s.getReg .x0) = true := by
    show (s.getReg .x31 == 0#64) = true
    rw [h]; decide
  rw [if_pos hcond, hpc, pc_off G 3 10 (signExtend13 28#13) (by decide)] at hs
  exact hs

theorem w3_ne (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 3)) (h : s.getReg .x31 ≠ 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 4))) := by
  have hs := steps_br (fetchI hc 3 _ rfl (.base (.BEQ .x31 .x0 28#13)) rfl s hpc) rfl rfl
  have hcond : ¬ (CmpOp.eq.eval (s.getReg .x31) (s.getReg .x0) = true) := by
    show ¬ ((s.getReg .x31 == 0#64) = true)
    rw [beq_iff_eq]; exact h
  rw [if_neg hcond, hpc, pc_next] at hs
  exact hs

theorem w4 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 4))
    (hv : accessValid (s.getReg .x2 + signExtend12 0#12) 4 = true) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x31
      ((s.getWord32 (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64) (G + BitVec.ofNat 64 (4 * 5)) t := by
  have h := Steps.of_lwu (fetchI hc 4 _ rfl (.base (.LWU .x31 .x2 0#12)) rfl s hpc) hv
  rw [hpc, pc_next'] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w5 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 5)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x2 (s.getReg .x2 + signExtend12 4#12) (G + BitVec.ofNat 64 (4 * 6)) t :=
  alu_word hc 5 _ rfl (.base (.ADDI .x2 .x2 4#12)) rfl rfl rfl (by decide) s hpc

theorem w6 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 6)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x31
      (s.getReg .x31 <<< ((BitVec.zeroExtend 64 (32#6 : BitVec 6)).toNat % 64))
      (G + BitVec.ofNat 64 (4 * 7)) t :=
  alu_word hc 6 _ rfl (.base (.SLLI .x31 .x31 32#6)) rfl rfl rfl (by decide) s hpc

theorem w7 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 7)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x31
      (s.getReg .x31 >>> ((s.getReg .x30).toNat % 64)) (G + BitVec.ofNat 64 (4 * 8)) t :=
  alu_word hc 7 _ rfl (.base (.SRL .x31 .x31 .x30)) rfl rfl rfl (by decide) s hpc

theorem w8 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 8)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x29
      (s.getReg .x29 ||| s.getReg .x31) (G + BitVec.ofNat 64 (4 * 9)) t :=
  alu_word hc 8 _ rfl (.base (.OR .x29 .x29 .x31)) rfl rfl rfl (by decide) s hpc

theorem w9 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 9)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x30 (s.getReg .x30 + signExtend12 32#12) (G + BitVec.ofNat 64 (4 * 10)) t :=
  alu_word hc 9 _ rfl (.base (.ADDI .x30 .x30 32#12)) rfl rfl rfl (by decide) s hpc

theorem w10 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 10)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x28 (s.getReg .x0 + signExtend12 1#12) (G + BitVec.ofNat 64 (4 * 11)) t :=
  alu_word hc 10 _ rfl (.base (.ADDI .x28 .x0 1#12)) rfl rfl rfl (by decide) s hpc

theorem w11 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 11)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x17 (G + BitVec.ofNat 64 (4 * 12)) (G + BitVec.ofNat 64 (4 * 23)) t := by
  have h := steps_jal (fetchI hc 11 _ rfl (.base (.JAL .x17 48#21)) rfl s hpc)
  rw [hpc, pc_next, pc_off G 11 23 (signExtend21 48#21) (by decide)] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w12 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 12))
    (hv : accessValid (s.getReg .x5 + signExtend12 0#12) 2 = true) :
    Steps img s 1 1 ((s.setHalfword (s.getReg .x5 + signExtend12 0#12) ((s.getReg .x6).truncate 16)).setPC
      (G + BitVec.ofNat 64 (4 * 13))) := by
  have h := Steps.of_sh (fetchI hc 12 _ rfl (.base (.SH .x5 .x6 0#12)) rfl s hpc) hv
  rw [hpc, pc_next'] at h
  exact h

theorem w13 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 13)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x5 (s.getReg .x5 + signExtend12 2#12) (G + BitVec.ofNat 64 (4 * 14)) t :=
  alu_word hc 13 _ rfl (.base (.ADDI .x5 .x5 2#12)) rfl rfl rfl (by decide) s hpc

theorem w14 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 14)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x6 (s.getReg .x6 + signExtend12 1#12) (G + BitVec.ofNat 64 (4 * 15)) t :=
  alu_word hc 14 _ rfl (.base (.ADDI .x6 .x6 1#12)) rfl rfl rfl (by decide) s hpc

theorem w15 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 15)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x7 (s.getReg .x7 + signExtend12 0xfff#12) (G + BitVec.ofNat 64 (4 * 16)) t :=
  alu_word hc 15 _ rfl (.base (.ADDI .x7 .x7 0xfff#12)) rfl rfl rfl (by decide) s hpc

theorem w16_ne (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 16)) (h : s.getReg .x7 ≠ 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 12))) := by
  have hs := steps_br (fetchI hc 16 _ rfl (.base (.BNE .x7 .x0 0x1ff0#13)) rfl s hpc) rfl rfl
  have hcond : CmpOp.ne.eval (s.getReg .x7) (s.getReg .x0) = true := by
    show (s.getReg .x7 != 0#64) = true
    exact bne_iff_ne.mpr h
  rw [if_pos hcond, hpc, pc_off G 16 12 (signExtend13 0x1ff0#13) (by decide)] at hs
  exact hs

theorem w16_eq (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 16)) (h : s.getReg .x7 = 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 17))) := by
  have hs := steps_br (fetchI hc 16 _ rfl (.base (.BNE .x7 .x0 0x1ff0#13)) rfl s hpc) rfl rfl
  have hcond : ¬ (CmpOp.ne.eval (s.getReg .x7) (s.getReg .x0) = true) := by
    show ¬ ((s.getReg .x7 != 0#64) = true)
    rw [h]; decide
  rw [if_neg hcond, hpc, pc_next] at hs
  exact hs

theorem w17_eq (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 17)) (h : s.getReg .x29 = 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 33))) := by
  have hs := steps_br (fetchI hc 17 _ rfl (.base (.BEQ .x29 .x0 64#13)) rfl s hpc) rfl rfl
  have hcond : CmpOp.eq.eval (s.getReg .x29) (s.getReg .x0) = true := by
    show (s.getReg .x29 == 0#64) = true
    rw [h]; decide
  rw [if_pos hcond, hpc, pc_off G 17 33 (signExtend13 64#13) (by decide)] at hs
  exact hs

theorem w17_ne (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 17)) (h : s.getReg .x29 ≠ 0#64) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 18))) := by
  have hs := steps_br (fetchI hc 17 _ rfl (.base (.BEQ .x29 .x0 64#13)) rfl s hpc) rfl rfl
  have hcond : ¬ (CmpOp.eq.eval (s.getReg .x29) (s.getReg .x0) = true) := by
    show ¬ ((s.getReg .x29 == 0#64) = true)
    rw [beq_iff_eq]; exact h
  rw [if_neg hcond, hpc, pc_next] at hs
  exact hs

theorem w18 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 18)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x28 (s.getReg .x0 + signExtend12 2#12) (G + BitVec.ofNat 64 (4 * 19)) t :=
  alu_word hc 18 _ rfl (.base (.ADDI .x28 .x0 2#12)) rfl rfl rfl (by decide) s hpc

theorem w19 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 19)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x17 (G + BitVec.ofNat 64 (4 * 20)) (G + BitVec.ofNat 64 (4 * 23)) t := by
  have h := steps_jal (fetchI hc 19 _ rfl (.base (.JAL .x17 16#21)) rfl s hpc)
  rw [hpc, pc_next, pc_off G 19 23 (signExtend21 16#21) (by decide)] at h
  exact ⟨_, h, AluPost.mk' s (by decide) _ _⟩

theorem w20 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 20)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x6 (s.getReg .x6 + s.getReg .x7) (G + BitVec.ofNat 64 (4 * 21)) t :=
  alu_word hc 20 _ rfl (.base (.ADD .x6 .x6 .x7)) rfl rfl rfl (by decide) s hpc

theorem w21 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 21)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x6 (s.getReg .x6 + signExtend12 0xfff#12) (G + BitVec.ofNat 64 (4 * 22)) t :=
  alu_word hc 21 _ rfl (.base (.ADDI .x6 .x6 0xfff#12)) rfl rfl rfl (by decide) s hpc

theorem w22 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 22)) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 2))) := by
  have h := steps_j0 (fetchI hc 22 _ rfl (.base (.JAL .x0 0x1fffb0#21)) rfl s hpc)
  rw [hpc, pc_off G 22 2 (signExtend21 0x1fffb0#21) (by decide)] at h
  exact h

theorem w23_lt (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 23)) (h : BitVec.slt (s.getReg .x29) 0#64 = true) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 28))) := by
  have hs := steps_br (fetchI hc 23 _ rfl (.base (.BLT .x29 .x0 20#13)) rfl s hpc) rfl rfl
  have hcond : CmpOp.lt.eval (s.getReg .x29) (s.getReg .x0) = true := h
  rw [if_pos hcond, hpc, pc_off G 23 28 (signExtend13 20#13) (by decide)] at hs
  exact hs

theorem w23_ge (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 23)) (h : BitVec.slt (s.getReg .x29) 0#64 = false) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 24))) := by
  have hs := steps_br (fetchI hc 23 _ rfl (.base (.BLT .x29 .x0 20#13)) rfl s hpc) rfl rfl
  have hcond : ¬ (CmpOp.lt.eval (s.getReg .x29) (s.getReg .x0) = true) := by
    show ¬ (BitVec.slt (s.getReg .x29) 0#64 = true)
    rw [h]; decide
  rw [if_neg hcond, hpc, pc_next] at hs
  exact hs

theorem w24 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 24)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x29
      (s.getReg .x29 <<< ((BitVec.zeroExtend 64 (1#6 : BitVec 6)).toNat % 64))
      (G + BitVec.ofNat 64 (4 * 25)) t :=
  alu_word hc 24 _ rfl (.base (.SLLI .x29 .x29 1#6)) rfl rfl rfl (by decide) s hpc

theorem w25 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 25)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x28 (s.getReg .x28 + signExtend12 1#12) (G + BitVec.ofNat 64 (4 * 26)) t :=
  alu_word hc 25 _ rfl (.base (.ADDI .x28 .x28 1#12)) rfl rfl rfl (by decide) s hpc

theorem w26 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 26)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x30 (s.getReg .x30 + signExtend12 0xfff#12) (G + BitVec.ofNat 64 (4 * 27)) t :=
  alu_word hc 26 _ rfl (.base (.ADDI .x30 .x30 0xfff#12)) rfl rfl rfl (by decide) s hpc

theorem w27_ge (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 27)) (h : BitVec.slt (s.getReg .x29) 0#64 = false) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 24))) := by
  have hs := steps_br (fetchI hc 27 _ rfl (.base (.BGE .x29 .x0 0x1ff4#13)) rfl s hpc) rfl rfl
  have hcond : CmpOp.ge.eval (s.getReg .x29) (s.getReg .x0) = true := by
    show (!BitVec.slt (s.getReg .x29) 0#64) = true
    rw [h]; decide
  rw [if_pos hcond, hpc, pc_off G 27 24 (signExtend13 0x1ff4#13) (by decide)] at hs
  exact hs

theorem w27_lt (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 27)) (h : BitVec.slt (s.getReg .x29) 0#64 = true) :
    Steps img s 1 1 (s.setPC (G + BitVec.ofNat 64 (4 * 28))) := by
  have hs := steps_br (fetchI hc 27 _ rfl (.base (.BGE .x29 .x0 0x1ff4#13)) rfl s hpc) rfl rfl
  have hcond : ¬ (CmpOp.ge.eval (s.getReg .x29) (s.getReg .x0) = true) := by
    show ¬ ((!BitVec.slt (s.getReg .x29) 0#64) = true)
    rw [h]; decide
  rw [if_neg hcond, hpc, pc_next] at hs
  exact hs

theorem w28 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 28)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x31 (s.getReg .x0 - s.getReg .x28) (G + BitVec.ofNat 64 (4 * 29)) t :=
  alu_word hc 28 _ rfl (.base (.SUB .x31 .x0 .x28)) rfl rfl rfl (by decide) s hpc

theorem w29 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 29)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x7
      (s.getReg .x29 >>> ((s.getReg .x31).toNat % 64)) (G + BitVec.ofNat 64 (4 * 30)) t :=
  alu_word hc 29 _ rfl (.base (.SRL .x7 .x29 .x31)) rfl rfl rfl (by decide) s hpc

theorem w30 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 30)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x29
      (s.getReg .x29 <<< ((s.getReg .x28).toNat % 64)) (G + BitVec.ofNat 64 (4 * 31)) t :=
  alu_word hc 30 _ rfl (.base (.SLL .x29 .x29 .x28)) rfl rfl rfl (by decide) s hpc

theorem w31 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 31)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x30 (s.getReg .x30 - s.getReg .x28) (G + BitVec.ofNat 64 (4 * 32)) t :=
  alu_word hc 31 _ rfl (.base (.SUB .x30 .x30 .x28)) rfl rfl rfl (by decide) s hpc

theorem w32 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 32)) :
    Steps img s 1 1 (s.setPC ((s.getReg .x17 + signExtend12 0#12) &&& ~~~1#64)) :=
  steps_jalr0 (fetchI hc 32 _ rfl (.base (.JALR .x0 .x17 0#12)) rfl s hpc)

theorem w33 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 33)) :
    ∃ t, Steps img s 1 1 t ∧ AluPost s .x2 (luiVal 0xffd#20 + 0) (G + BitVec.ofNat 64 (4 * 34)) t :=
  alu_word hc 33 _ rfl (.base (.LUI .x2 0xffd#20)) rfl rfl rfl (by decide) s hpc

theorem w34 (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 34)) :
    ∃ t, Steps img s 1 1 t ∧
      AluPost s .x2 (s.getReg .x2 + signExtend12 0x630#12) (G + BitVec.ofNat 64 (4 * 35)) t :=
  alu_word hc 34 _ rfl (.base (.ADDI .x2 .x2 0x630#12)) rfl rfl rfl (by decide) s hpc

theorem w35 (hc : CodeAt img G (egCode jw)) {off : BitVec 21}
    (hjw : decodeInstruction jw = some (.base (.JAL .x0 off))) {target : Word}
    (htgt : G + BitVec.ofNat 64 (4 * 35) + signExtend21 off = target) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 35)) :
    Steps img s 1 1 (s.setPC target) := by
  have h := steps_j0 (fetchI hc 35 jw rfl _ hjw s hpc)
  rw [hpc, htgt] at h
  exact h

end Steps


/-! ### 5. Loop invariants -/

/-- At `LOOP` (word `2`), before run `j`. Every stream byte at or above the write pointer is intact. -/
structure LInv (G : Word) (s0 : MachineState) (j : Nat) (s : MachineState) : Prop where
  pc : s.pc = G + BitVec.ofNat 64 (4 * 2)
  sp : s.getReg .x2 = BitVec.ofNat 64 (DB_N + 4 * gW j)
  wp : s.getReg .x5 = BitVec.ofNat 64 (SEL_LO + 2 * gK j)
  rk : s.getReg .x6 = BitVec.ofNat 64 (gR j)
  buf : s.getReg .x29 = bX j
  cnt : s.getReg .x30 = cX j
  tab : ∀ m < gK j, (s.getHalfword (BitVec.ofNat 64 (SEL_LO + 2 * m))).toNat = d180SelN m
  tok : ∀ i, i < NBT → SEL_LO + 2 * gK j ≤ DB_N + i →
    (s.getByte (BitVec.ofNat 64 (DB_N + i))).toNat = egB i
  mem : MemEqOutside [(SEL_LO, 2 ^ 24)] s0 s
  regs : RegsPreserved [.x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31] s0 s

/-- Storing run `j` with `c` of its entries written; `pcv` is `STORE` or the exit test. -/
structure TInv (pcv : Word) (s0 : MachineState) (j c : Nat) (s : MachineState) : Prop where
  pc : s.pc = pcv
  sp : s.getReg .x2 = BitVec.ofNat 64 (DB_N + 4 * wA j)
  wp : s.getReg .x5 = BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c))
  rk : s.getReg .x6 = BitVec.ofNat 64 (gR j + c)
  cnt : s.getReg .x7 = BitVec.ofNat 64 (len j - c)
  buf : s.getReg .x29 = bL j
  bits : s.getReg .x30 = cL j
  tab : ∀ m < gK j + c, (s.getHalfword (BitVec.ofNat 64 (SEL_LO + 2 * m))).toNat = d180SelN m
  tok : ∀ i, i < NBT → SEL_LO + 2 * (gK j + c) ≤ DB_N + i →
    (s.getByte (BitVec.ofNat 64 (DB_N + i))).toNat = egB i
  mem : MemEqOutside [(SEL_LO, 2 ^ 24)] s0 s
  regs : RegsPreserved [.x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31] s0 s

/-- After the last run, at `DONE` (word `33`). -/
structure EInv (G : Word) (s0 : MachineState) (s : MachineState) : Prop where
  pc : s.pc = G + BitVec.ofNat 64 (4 * 33)
  tab : ∀ m < 5352, (s.getHalfword (BitVec.ofNat 64 (SEL_LO + 2 * m))).toNat = d180SelN m
  mem : MemEqOutside [(SEL_LO, 2 ^ 24)] s0 s
  regs : RegsPreserved [.x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31] s0 s

theorem not_mem_clob {r : Reg} (hr : r ∉ [.x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31]) :
    r ≠ .x2 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧
      r ≠ .x31 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact hr

theorem bv_zeroExtend32_toNat (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (BitVec.setWidth 64 x).toNat = x.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide))]

theorem add_ofNat_zero (a : Word) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
theorem sub_ofNat_zero (a : Word) : a - BitVec.ofNat 64 0 = a := BitVec.sub_zero a
theorem x0_plus_1 : (0#64 : Word) + signExtend12 1#12 = 1#64 := by decide
theorem x0_plus_2 : (0#64 : Word) + signExtend12 2#12 = 2#64 := by decide
theorem egB_lt (i : Nat) : egB i < 256 := Nat.mod_lt _ (by decide)

theorem egW_lt (w : Nat) : egW w < 2 ^ 32 := by
  unfold egW
  have := egB_lt (4 * w); have := egB_lt (4 * w + 1); have := egB_lt (4 * w + 2)
  have := egB_lt (4 * w + 3)
  omega

theorem gR_lt (j : Nat) : gR j < 2 ^ 16 := Nat.mod_lt _ (by decide)

theorem len_lt (j : Nat) : len j < 2 ^ 64 := by unfold len; exact BitVec.isLt _

theorem len_eq (j : Nat) : egT2 (bA j) 1#64 (zL j) = BitVec.ofNat 64 (len j) := by
  unfold len; exact (ofNat_toNat' _).symm

theorem gap_eq (j : Nat) : egT2 (bL j) 2#64 (zG j) = BitVec.ofNat 64 (gap j) := by
  unfold gap; exact (ofNat_toNat' _).symm

/-- Words `0..9` and `16..17` touch only registers; the `16`-bit store pieces the table together. -/
theorem selTable_of_halfwords {s : MachineState}
    (h : ∀ m < 5352, (s.getHalfword (BitVec.ofNat 64 (SEL_LO + 2 * m))).toNat = d180SelN m) :
    SelTableAt s := by
  intro i hi
  have hm : i / 2 < 5352 := by omega
  have hh := h (i / 2) hm
  rw [getHalfword_toNat_bytes s _ (by
      rw [bv_ofNat_toNat_of_lt (by unfold SEL_LO; omega)]; unfold SEL_LO; omega),
    ← d180SelByte_eq _ hm] at hh
  unfold ShrincsGolfCandidate.Bgs4.d180Sel at hh
  have hb0 : (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)))).toNat < 256 :=
    (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)))).isLt
  have hb1 : (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)) + 1#64)).toNat < 256 :=
    (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)) + 1#64)).isLt
  have hd0 : (d180SelData.getD (2 * (i / 2)) 0#8).toNat < 256 := (d180SelData.getD (2 * (i / 2)) 0#8).isLt
  have hd1 : (d180SelData.getD (2 * (i / 2) + 1) 0#8).toNat < 256 :=
    (d180SelData.getD (2 * (i / 2) + 1) 0#8).isLt
  have e0 : (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)))).toNat =
      (d180SelData.getD (2 * (i / 2)) 0#8).toNat := by omega
  have e1 : (s.getByte (BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)) + 1#64)).toNat =
      (d180SelData.getD (2 * (i / 2) + 1) 0#8).toNat := by omega
  have haddr : SEL_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (SEL_LO + i) := by
    rw [show SEL_BASE = BitVec.ofNat 64 SEL_LO from rfl, bv_ofNat_add]
  rw [haddr]
  apply BitVec.eq_of_toNat_eq
  by_cases hp : i % 2 = 0
  · rw [show SEL_LO + i = SEL_LO + 2 * (i / 2) by omega, e0, show 2 * (i / 2) = i by omega]
  · rw [show BitVec.ofNat 64 (SEL_LO + i) = BitVec.ofNat 64 (SEL_LO + 2 * (i / 2)) + 1#64 by
        rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega),
      e1, show 2 * (i / 2) + 1 = i by omega]

section Run
variable {img : Image} {G : Word} {jw : BitVec 32}

/-! ### 6. The `EG` subroutine -/

/-- `Z` (words `24..27`) from pass `i` of `z` on to `ONE`. -/
theorem z_loop (hc : CodeAt img G (egCode jw)) {x a c : Word} {z : Nat} (hz : zOK x z = true) :
    ∀ n i (s : MachineState), i + n = z → 0 < n → s.pc = G + BitVec.ofNat 64 (4 * 24) →
      s.getReg .x29 = x <<< i → s.getReg .x28 = a + BitVec.ofNat 64 i →
      s.getReg .x30 = c - BitVec.ofNat 64 i →
      ∃ t, Steps img s (4 * n) (4 * n) t ∧ t.pc = G + BitVec.ofNat 64 (4 * 28) ∧
        (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x29 = x <<< z ∧
        t.getReg .x28 = a + BitVec.ofNat 64 z ∧ t.getReg .x30 = c - BitVec.ofNat 64 z ∧
        (∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → t.getReg r = s.getReg r) := by
  intro n
  induction n with
  | zero => intro i s _ hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    intro i s hin _ hpc h29 h28 h30
    obtain ⟨t1, st1, p1⟩ := w24 hc s hpc
    obtain ⟨t2, st2, p2⟩ := w25 hc t1 p1.pc
    obtain ⟨t3, st3, p3⟩ := w26 hc t2 p2.pc
    have r29 : t3.getReg .x29 = x <<< (i + 1) := by
      rw [p3.oth .x29 (by decide), p2.oth .x29 (by decide), p1.val, h29, shl_succ]
    have r28 : t3.getReg .x28 = a + BitVec.ofNat 64 (i + 1) := by
      rw [p3.oth .x28 (by decide), p2.val, p1.oth .x28 (by decide), h28, add_ofNat_succ]
    have r30 : t3.getReg .x30 = c - BitVec.ofNat 64 (i + 1) := by
      rw [p3.val, p2.oth .x30 (by decide), p1.oth .x30 (by decide), h30, sub_ofNat_succ]
    have hm3 : ∀ m, t3.getMem m = s.getMem m := fun m => by rw [p3.mem, p2.mem, p1.mem]
    have ho3 : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → t3.getReg r = s.getReg r :=
      fun r h28' h29' h30' => by rw [p3.oth r h30', p2.oth r h28', p1.oth r h29']
    by_cases hl : i + 1 < z
    · have hge : BitVec.slt (t3.getReg .x29) 0#64 = false := by rw [r29]; exact zOK_lt hz hl
      have st4 := w27_ge hc t3 p3.pc hge
      obtain ⟨u, su, pu, mu, u29, u28, u30, uo⟩ :=
        ih (i + 1) (t3.setPC (G + BitVec.ofNat 64 (4 * 24))) (by omega) (by omega) rfl
          (by rw [MachineState.getReg_setPC, r29]) (by rw [MachineState.getReg_setPC, r28])
          (by rw [MachineState.getReg_setPC, r30])
      refine ⟨u, Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans su)))) (by omega)
        (by omega), pu, fun m => by rw [mu, MachineState.getMem_setPC, hm3], u29, u28, u30, ?_⟩
      intro r h28' h29' h30'
      rw [uo r h28' h29' h30', MachineState.getReg_setPC, ho3 r h28' h29' h30']
    · have hiz : i + 1 = z := by omega
      have hlt : BitVec.slt (t3.getReg .x29) 0#64 = true := by rw [r29, hiz]; exact zOK_eq hz
      have st4 := w27_lt hc t3 p3.pc hlt
      refine ⟨t3.setPC (G + BitVec.ofNat 64 (4 * 28)),
        Steps.of_eq (st1.trans (st2.trans (st3.trans st4))) (by omega) (by omega), rfl,
        fun m => by rw [MachineState.getMem_setPC, hm3], ?_, ?_, ?_, ?_⟩
      · rw [MachineState.getReg_setPC, r29, hiz]
      · rw [MachineState.getReg_setPC, r28, hiz]
      · rw [MachineState.getReg_setPC, r30, hiz]
      · intro r h28' h29' h30'
        rw [MachineState.getReg_setPC, ho3 r h28' h29' h30']

/-- `ONE` (words `28..32`): `t2 ← t4 >> (-t3)`, `t4 ← t4 << t3`, `t5 ← t5 - t3`, return through `a7`. -/
theorem one_block (hc : CodeAt img G (egCode jw)) (s : MachineState)
    (hpc : s.pc = G + BitVec.ofNat 64 (4 * 28)) :
    ∃ t, Steps img s 5 5 t ∧ t.pc = (s.getReg .x17 + signExtend12 0#12) &&& ~~~1#64 ∧
      (∀ m, t.getMem m = s.getMem m) ∧
      t.getReg .x7 = s.getReg .x29 >>> ((0#64 - s.getReg .x28).toNat % 64) ∧
      t.getReg .x29 = s.getReg .x29 <<< ((s.getReg .x28).toNat % 64) ∧
      t.getReg .x30 = s.getReg .x30 - s.getReg .x28 ∧
      (∀ r, r ≠ .x7 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨t1, st1, p1⟩ := w28 hc s hpc
  obtain ⟨t2, st2, p2⟩ := w29 hc t1 p1.pc
  obtain ⟨t3, st3, p3⟩ := w30 hc t2 p2.pc
  obtain ⟨t4, st4, p4⟩ := w31 hc t3 p3.pc
  have st5 := w32 hc t4 p4.pc
  have o4 : ∀ r, r ≠ .x7 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t4.getReg r = s.getReg r :=
    fun r h7 h29 h30 h31 => by rw [p4.oth r h30, p3.oth r h29, p2.oth r h7, p1.oth r h31]
  refine ⟨t4.setPC ((t4.getReg .x17 + signExtend12 0#12) &&& ~~~1#64),
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans st5)))) rfl rfl, ?_,
    fun m => by rw [MachineState.getMem_setPC, p4.mem, p3.mem, p2.mem, p1.mem], ?_, ?_, ?_, ?_⟩
  · rw [o4 .x17 (by decide) (by decide) (by decide) (by decide)]; rfl
  · rw [MachineState.getReg_setPC, p4.oth .x7 (by decide), p3.oth .x7 (by decide), p2.val,
      p1.oth .x29 (by decide), p1.val, getReg_x0]
  · rw [MachineState.getReg_setPC, p4.oth .x29 (by decide), p3.val, p2.oth .x29 (by decide),
      p2.oth .x28 (by decide), p1.oth .x29 (by decide), p1.oth .x28 (by decide)]
  · rw [MachineState.getReg_setPC, p4.val, p3.oth .x30 (by decide), p3.oth .x28 (by decide),
      p2.oth .x30 (by decide), p2.oth .x28 (by decide), p1.oth .x30 (by decide),
      p1.oth .x28 (by decide)]
  · intro r h7 h29 h30 h31
    rw [MachineState.getReg_setPC, o4 r h7 h29 h30 h31]

/-- The `EG` subroutine (words `23..32`) on `t4 = x` with `z` leading zeros: `6 + 4 z` instructions. -/
theorem eg_call (hc : CodeAt img G (egCode jw)) {x a c : Word} {z : Nat} (hz : zOK x z = true)
    (s : MachineState) (hpc : s.pc = G + BitVec.ofNat 64 (4 * 23))
    (h29 : s.getReg .x29 = x) (h28 : s.getReg .x28 = a) (h30 : s.getReg .x30 = c) :
    ∃ t, Steps img s (6 + 4 * z) (6 + 4 * z) t ∧
      t.pc = (s.getReg .x17 + signExtend12 0#12) &&& ~~~1#64 ∧ (∀ m, t.getMem m = s.getMem m) ∧
      t.getReg .x7 = egT2 x a z ∧ t.getReg .x29 = egT4 x a z ∧ t.getReg .x30 = egT5 c a z ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) := by
  rcases Nat.eq_zero_or_pos z with hz0 | hzp
  · subst hz0
    have hlt : BitVec.slt (s.getReg .x29) 0#64 = true := by
      have := zOK_eq hz
      rw [BitVec.shiftLeft_zero] at this
      rw [h29]; exact this
    have st1 := w23_lt hc s hpc hlt
    obtain ⟨t, st, pt, mt, t7, t29, t30, ot⟩ :=
      one_block hc (s.setPC (G + BitVec.ofNat 64 (4 * 28))) rfl
    simp only [MachineState.getReg_setPC] at pt t7 t29 t30
    refine ⟨t, Steps.of_eq (st1.trans st) (by omega) (by omega), pt,
      fun m => by rw [mt, MachineState.getMem_setPC], ?_, ?_, ?_, ?_⟩
    · rw [t7, h29, h28]; unfold egT2 egT3; rw [BitVec.shiftLeft_zero, add_ofNat_zero]
    · rw [t29, h29, h28]; unfold egT4 egT3; rw [BitVec.shiftLeft_zero, add_ofNat_zero]
    · rw [t30, h30, h28]; unfold egT5 egT3; rw [sub_ofNat_zero, add_ofNat_zero]
    · intro r h7 _ h29' h30' h31
      rw [ot r h7 h29' h30' h31, MachineState.getReg_setPC]
  · have hge : BitVec.slt (s.getReg .x29) 0#64 = false := by
      have := zOK_lt hz hzp
      rw [BitVec.shiftLeft_zero] at this
      rw [h29]; exact this
    have st1 := w23_ge hc s hpc hge
    obtain ⟨u, su, pu, mu, u29, u28, u30, uo⟩ :=
      z_loop hc hz z 0 (s.setPC (G + BitVec.ofNat 64 (4 * 24))) (Nat.zero_add z) hzp rfl
        (by rw [MachineState.getReg_setPC, h29, BitVec.shiftLeft_zero])
        (by rw [MachineState.getReg_setPC, h28, add_ofNat_zero])
        (by rw [MachineState.getReg_setPC, h30, sub_ofNat_zero])
    obtain ⟨t, st, pt, mt, t7, t29, t30, ot⟩ := one_block hc u pu
    refine ⟨t, Steps.of_eq (st1.trans (su.trans st)) (by omega) (by omega), ?_,
      fun m => by rw [mt, mu, MachineState.getMem_setPC], ?_, ?_, ?_, ?_⟩
    · rw [pt, uo .x17 (by decide) (by decide) (by decide), MachineState.getReg_setPC]
    · rw [t7, u29, u28]; rfl
    · rw [t29, u29, u28]; rfl
    · rw [t30, u30, u28]; rfl
    · intro r h7 h28' h29' h30' h31
      rw [ot r h7 h29' h30' h31, uo r h28' h29' h30', MachineState.getReg_setPC]

/-! ### 7. One run -/

/-- Words `2..9` of run `j`: refill `32` bits if `t5 < 32`; then `t4 = bA j`, `t5 = cA j`. -/
theorem run_head (hc : CodeAt img G (egCode jw)) {s0 s : MachineState} {j : Nat} (hj : j < NR)
    (hL : LInv G s0 j s) :
    ∃ t, Steps img s (2 + (if gC j < 32 then 6 else 0)) (2 + (if gC j < 32 then 6 else 0)) t ∧
      t.pc = G + BitVec.ofNat 64 (4 * 10) ∧ (∀ m, t.getMem m = s.getMem m) ∧
      t.getReg .x2 = BitVec.ofNat 64 (DB_N + 4 * wA j) ∧ t.getReg .x29 = bA j ∧
      t.getReg .x30 = cA j ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨⟨hc64, hrd, _, _, _, _, _⟩, _, _⟩ := run_facts hj
  obtain ⟨t1, st1, p1⟩ := w2 hc s hL.pc
  have hslt : BitVec.slt (s.getReg .x30) (signExtend12 32#12) = decide (gC j < 32) := by
    rw [hL.cnt]; exact slt_ofNat32 hc64
  by_cases hc32 : gC j < 32
  · obtain ⟨hdb, hnb⟩ := hrd hc32
    have h31 : t1.getReg .x31 ≠ 0#64 := by
      rw [p1.val, hslt, if_pos (decide_eq_true hc32)]; decide
    have st2 := w3_ne hc t1 p1.pc h31
    have mu : ∀ m, (t1.setPC (G + BitVec.ofNat 64 (4 * 4))).getMem m = s.getMem m := fun m => by
      rw [MachineState.getMem_setPC, p1.mem]
    have ou : ∀ r, r ≠ .x31 → (t1.setPC (G + BitVec.ofNat 64 (4 * 4))).getReg r = s.getReg r :=
      fun r hr => by rw [MachineState.getReg_setPC, p1.oth r hr]
    have hAn : DB_N + 4 * gW j < 2 ^ 64 := by unfold DB_N; unfold NBT at hnb; omega
    have haddr : (t1.setPC (G + BitVec.ofNat 64 (4 * 4))).getReg .x2 + signExtend12 0#12 =
        BitVec.ofNat 64 (DB_N + 4 * gW j) := by
      rw [ou .x2 (by decide), hL.sp, se0, BitVec.add_zero]
    have hA4 : (BitVec.ofNat 64 (DB_N + 4 * gW j)).toNat % 4 = 0 := by
      rw [bv_ofNat_toNat_of_lt hAn]; unfold DB_N; omega
    have hv : accessValid ((t1.setPC (G + BitVec.ofNat 64 (4 * 4))).getReg .x2 +
        signExtend12 0#12) 4 = true := by
      rw [haddr]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt hAn]; unfold DB_N MEMORY_BYTES; unfold NBT at hnb; omega
      · exact hA4
    obtain ⟨t4, st4, p4⟩ := w4 hc (t1.setPC (G + BitVec.ofNat 64 (4 * 4))) rfl hv
    have hbyte : ∀ k, k < 4 → ((t1.setPC (G + BitVec.ofNat 64 (4 * 4))).getByte
        (BitVec.ofNat 64 (DB_N + 4 * gW j) + BitVec.ofNat 64 k)).toNat = egB (4 * gW j + k) := by
      intro k hk
      rw [bv_ofNat_add, getByte_of_mem mu, Nat.add_assoc]
      exact hL.tok (4 * gW j + k) (by unfold NBT at hnb ⊢; omega) (by omega)
    have hb0 : ((t1.setPC (G + BitVec.ofNat 64 (4 * 4))).getByte
        (BitVec.ofNat 64 (DB_N + 4 * gW j))).toNat = egB (4 * gW j) := by
      have := hbyte 0 (by decide)
      rwa [add_ofNat_zero, Nat.add_zero] at this
    have r31 : t4.getReg .x31 = BitVec.ofNat 64 (egW (gW j)) := by
      rw [p4.val, haddr]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend32_toNat, getWord32_toNat_bytes _ _ hA4, hb0, hbyte 1 (by decide),
        hbyte 2 (by decide), hbyte 3 (by decide),
        bv_ofNat_toNat_of_lt (by have := egW_lt (gW j); omega)]
      rfl
    obtain ⟨t5, st5, p5⟩ := w5 hc t4 p4.pc
    obtain ⟨t6, st6, p6⟩ := w6 hc t5 p5.pc
    obtain ⟨t7, st7, p7⟩ := w7 hc t6 p6.pc
    obtain ⟨t8, st8, p8⟩ := w8 hc t7 p7.pc
    obtain ⟨t9, st9, p9⟩ := w9 hc t8 p8.pc
    have hwA : wA j = gW j + 1 := by unfold wA; rw [if_pos hc32]
    have e30 : t6.getReg .x30 = cX j := by
      rw [p6.oth .x30 (by decide), p5.oth .x30 (by decide), p4.oth .x30 (by decide),
        ou .x30 (by decide), hL.cnt]
    have e31 : t7.getReg .x31 = (BitVec.ofNat 64 (egW (gW j)) <<< 32) >>> ((cX j).toNat % 64) := by
      rw [p7.val, e30, p6.val, sh32, p5.oth .x31 (by decide), r31]
    have e29 : t7.getReg .x29 = bX j := by
      rw [p7.oth .x29 (by decide), p6.oth .x29 (by decide), p5.oth .x29 (by decide),
        p4.oth .x29 (by decide), ou .x29 (by decide), hL.buf]
    refine ⟨t9, Steps.of_eq (st1.trans (st2.trans (st4.trans (st5.trans (st6.trans (st7.trans
      (st8.trans st9))))))) (by rw [if_pos hc32]) (by rw [if_pos hc32]), p9.pc,
      fun m => by rw [p9.mem, p8.mem, p7.mem, p6.mem, p5.mem, p4.mem, mu], ?_, ?_, ?_, ?_⟩
    · rw [p9.oth .x2 (by decide), p8.oth .x2 (by decide), p7.oth .x2 (by decide),
        p6.oth .x2 (by decide), p5.val, p4.oth .x2 (by decide), ou .x2 (by decide), hL.sp, se4,
        show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, hwA]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · rw [p9.oth .x29 (by decide), p8.val, e29, e31]; unfold bA; rw [if_pos hc32]
    · rw [p9.val, p8.oth .x30 (by decide), p7.oth .x30 (by decide), e30]; unfold cA
      rw [if_pos hc32]
    · intro r h2 h29 h30 h31
      rw [p9.oth r h30, p8.oth r h29, p7.oth r h31, p6.oth r h31, p5.oth r h2, p4.oth r h31,
        ou r h31]
  · have h31 : t1.getReg .x31 = 0#64 := by
      rw [p1.val, hslt, if_neg (by rw [decide_eq_false hc32]; exact Bool.false_ne_true)]; rfl
    have st2 := w3_eq hc t1 p1.pc h31
    have hwA : wA j = gW j := by unfold wA; rw [if_neg hc32]
    refine ⟨t1.setPC (G + BitVec.ofNat 64 (4 * 10)),
      Steps.of_eq (st1.trans st2) (by rw [if_neg hc32]) (by rw [if_neg hc32]),
      rfl, fun m => by rw [MachineState.getMem_setPC, p1.mem], ?_, ?_, ?_, ?_⟩
    · rw [MachineState.getReg_setPC, p1.oth .x2 (by decide), hL.sp, hwA]
    · rw [MachineState.getReg_setPC, p1.oth .x29 (by decide), hL.buf]; unfold bA
      rw [if_neg hc32]
    · rw [MachineState.getReg_setPC, p1.oth .x30 (by decide), hL.cnt]; unfold cA
      rw [if_neg hc32]
    · intro r _ _ _ h31'
      rw [MachineState.getReg_setPC, p1.oth r h31']

/-- One pass of `STORE` (words `12..16`): write entry `c`, then loop or fall to the exit test. -/
theorem store_step (hc : CodeAt img G (egCode jw)) {s0 s : MachineState} {j c : Nat}
    (hj : j < NR) (hco : c < len j) (hI : TInv (G + BitVec.ofNat 64 (4 * 12)) s0 j c s) :
    ∃ t, Steps img s 5 5 t ∧
      TInv (if c + 1 < len j then G + BitVec.ofNat 64 (4 * 12) else G + BitVec.ofNat 64 (4 * 17))
        s0 j (c + 1) t := by
  obtain ⟨⟨_, _, _, _, hklen, hent, _⟩, _, _⟩ := run_facts hj
  have hl64 := len_lt j
  have hAn : SEL_LO + 2 * (gK j + c) < 2 ^ 64 := by unfold SEL_LO; omega
  have hAt : (BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c))).toNat = SEL_LO + 2 * (gK j + c) :=
    bv_ofNat_toNat_of_lt hAn
  have hA2 : (BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c))).toNat % 2 = 0 := by
    rw [hAt]; unfold SEL_LO; omega
  have haddr : s.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c)) := by
    rw [hI.wp, se0, BitVec.add_zero]
  have hv : accessValid (s.getReg .x5 + signExtend12 0#12) 2 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [hAt]; unfold SEL_LO MEMORY_BYTES; omega
    · exact hA2
  have st1 := w12 hc s hI.pc hv
  rw [haddr] at st1
  obtain ⟨t2, st2, p2⟩ := w13 hc ((s.setHalfword (BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c)))
    ((s.getReg .x6).truncate 16)).setPC (G + BitVec.ofNat 64 (4 * 13))) rfl
  obtain ⟨t3, st3, p3⟩ := w14 hc t2 p2.pc
  obtain ⟨t4, st4, p4⟩ := w15 hc t3 p3.pc
  have o4 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → t4.getReg r = s.getReg r := fun r h5 h6 h7 => by
    rw [p4.oth r h7, p3.oth r h6, p2.oth r h5, MachineState.getReg_setPC, getReg_setHalfword]
  have r5 : t4.getReg .x5 = BitVec.ofNat 64 (SEL_LO + 2 * (gK j + (c + 1))) := by
    rw [p4.oth .x5 (by decide), p3.oth .x5 (by decide), p2.val, MachineState.getReg_setPC,
      getReg_setHalfword, hI.wp, se2, bv_ofNat_add]
    all_goals exact congrArg (BitVec.ofNat 64) (by omega)
  have r6 : t4.getReg .x6 = BitVec.ofNat 64 (gR j + (c + 1)) := by
    rw [p4.oth .x6 (by decide), p3.val, p2.oth .x6 (by decide), MachineState.getReg_setPC,
      getReg_setHalfword, hI.rk, se1, bv_ofNat_add]
    all_goals exact congrArg (BitVec.ofNat 64) (by omega)
  have r7 : t4.getReg .x7 = BitVec.ofNat 64 (len j - (c + 1)) := by
    rw [p4.val, p3.oth .x7 (by decide), p2.oth .x7 (by decide), MachineState.getReg_setPC,
      getReg_setHalfword, hI.cnt, seM1, show len j - c = len j - (c + 1) + 1 by omega]
    exact bv_ofNat_add_neg1 (by omega)
  have hm4 : ∀ a, t4.getMem a = (s.setHalfword (BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c)))
      ((s.getReg .x6).truncate 16)).getMem a := fun a => by
    rw [p4.mem, p3.mem, p2.mem, MachineState.getMem_setPC]
  have htab : ∀ m < gK j + (c + 1),
      (t4.getHalfword (BitVec.ofNat 64 (SEL_LO + 2 * m))).toNat = d180SelN m := by
    intro m hm
    rw [getHalfword_of_mem hm4]
    by_cases hmc : m = gK j + c
    · subst hmc
      have hlt : gR j + c < 2 ^ 16 := by
        rw [hent c hco]; unfold d180SelN; exact Nat.mod_lt _ (by decide)
      rw [getHalfword_setHalfword_eq, hI.rk, bv_truncate16_ofNat_toNat hlt]
      exact hent c hco
    · have hlt : m < gK j + c := by omega
      have hmn : SEL_LO + 2 * m < 2 ^ 64 := by unfold SEL_LO; omega
      have hm2 : (BitVec.ofNat 64 (SEL_LO + 2 * m)).toNat % 2 = 0 := by
        rw [bv_ofNat_toNat_of_lt hmn]; unfold SEL_LO; omega
      have hne : BitVec.ofNat 64 (SEL_LO + 2 * m) ≠ BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c)) := by
        intro h; have := ofNat_inj hmn hAn h; omega
      rw [getHalfword_setHalfword_ne s _ _ _ hA2 hm2 hne]
      exact hI.tab m hlt
  have htok : ∀ i, i < NBT → SEL_LO + 2 * (gK j + (c + 1)) ≤ DB_N + i →
      (t4.getByte (BitVec.ofNat 64 (DB_N + i))).toNat = egB i := by
    intro i hi1 hi2
    have hle : (BitVec.ofNat 64 (SEL_LO + 2 * (gK j + c))).toNat + 2 ≤
        (BitVec.ofNat 64 (DB_N + i)).toNat := by
      rw [hAt, bv_ofNat_toNat_of_lt (by unfold DB_N; unfold NBT at hi1; omega)]; omega
    rw [getByte_of_mem hm4, getByte_setHalfword_ne s _ _ _ hA2 (Or.inr hle)]
    exact hI.tok i hi1 (by omega)
  have hfr : MemEqOutside [(SEL_LO, 2 ^ 24)] s0 t4 := by
    intro a ha
    have ha' := ha (SEL_LO, 2 ^ 24) (List.mem_singleton_self _)
    rw [hm4 a, getMem_setHalfword_ne s _ _ a (by
      intro h; rw [h, alignToDword_toNat, hAt] at ha'; unfold SEL_LO at ha'; omega)]
    exact hI.mem a ha
  have hT : ∀ p, TInv p s0 j (c + 1) (t4.setPC p) := by
    intro p
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [MachineState.getReg_setPC, o4 .x2 (by decide) (by decide) (by decide), hI.sp]
    · rw [MachineState.getReg_setPC, r5]
    · rw [MachineState.getReg_setPC, r6]
    · rw [MachineState.getReg_setPC, r7]
    · rw [MachineState.getReg_setPC, o4 .x29 (by decide) (by decide) (by decide), hI.buf]
    · rw [MachineState.getReg_setPC, o4 .x30 (by decide) (by decide) (by decide), hI.bits]
    · intro m hm
      rw [getHalfword_of_mem (s := t4) (t := t4.setPC p) (fun a => MachineState.getMem_setPC)]
      exact htab m hm
    · intro i hi1 hi2
      rw [getByte_of_mem (s := t4) (t := t4.setPC p) (fun a => MachineState.getMem_setPC)]
      exact htok i hi1 hi2
    · intro a ha
      rw [MachineState.getMem_setPC]
      exact hfr a ha
    · intro r hr
      obtain ⟨_, h5, h6, h7, _, _, _, _, _⟩ := not_mem_clob hr
      rw [MachineState.getReg_setPC, o4 r h5 h6 h7]
      exact hI.regs r hr
  by_cases hlast : c + 1 < len j
  · have hne : t4.getReg .x7 ≠ 0#64 := by
      rw [r7]; intro h; have := ofNat_inj (by omega) (by decide) h; omega
    have st5 := w16_ne hc t4 p4.pc hne
    refine ⟨t4.setPC (G + BitVec.ofNat 64 (4 * 12)),
      Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans st5)))) rfl rfl, ?_⟩
    rw [if_pos hlast]
    exact hT _
  · have heq : t4.getReg .x7 = 0#64 := by
      rw [r7, show len j - (c + 1) = 0 by omega]
    have st5 := w16_eq hc t4 p4.pc heq
    refine ⟨t4.setPC (G + BitVec.ofNat 64 (4 * 17)),
      Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans st5)))) rfl rfl, ?_⟩
    rw [if_neg hlast]
    exact hT _

theorem store_loop (hc : CodeAt img G (egCode jw)) {s0 : MachineState} {j : Nat} (hj : j < NR) :
    ∀ n c s, c + n = len j → 0 < n → TInv (G + BitVec.ofNat 64 (4 * 12)) s0 j c s →
      ∃ t, Steps img s (5 * n) (5 * n) t ∧
        TInv (G + BitVec.ofNat 64 (4 * 17)) s0 j (len j) t := by
  intro n
  induction n with
  | zero => intro c s _ hn _; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    intro c s hcn _ hI
    obtain ⟨t, st, hT⟩ := store_step hc hj (by omega) hI
    by_cases hlast : c + 1 < len j
    · rw [if_pos hlast] at hT
      obtain ⟨u, su, hU⟩ := ih (c + 1) t (by omega) (by omega) hT
      exact ⟨u, Steps.of_eq (st.trans su) (by omega) (by omega), hU⟩
    · rw [if_neg hlast] at hT
      have hc1 : c + 1 = len j := by omega
      rw [hc1] at hT
      exact ⟨t, Steps.of_eq st (by omega) (by omega), hT⟩


/-! ### 8. One run, all runs, the decoder -/

/-- Run `j`: words `2..22`, back to `LOOP`; the last run leaves at the exit test (word `17`) for `DONE`. -/
theorem run_step (hc : CodeAt img G (egCode jw))
    (hr12 : (G + BitVec.ofNat 64 (4 * 12) + signExtend12 0#12) &&& ~~~1#64 = G + BitVec.ofNat 64 (4 * 12))
    (hr20 : (G + BitVec.ofNat 64 (4 * 20) + signExtend12 0#12) &&& ~~~1#64 = G + BitVec.ofNat 64 (4 * 20))
    {s0 s : MachineState} {j : Nat} (hj : j < NR) (hL : LInv G s0 j s) :
    ∃ t, Steps img s (rs j) (rs j) t ∧ (j + 1 < NR → LInv G s0 (j + 1) t) ∧
      (¬ j + 1 < NR → EInv G s0 t) := by
  obtain ⟨⟨_, _, hzl, hlen1, _, _, _⟩, hmid, hlast⟩ := run_facts hj
  -- words 2..9: refill, then the length code
  obtain ⟨t1, st1, pc1, m1, sp1, b1, c1, o1⟩ := run_head hc hj hL
  obtain ⟨t2, st2, p2⟩ := w10 hc t1 pc1
  obtain ⟨t3, st3, p3⟩ := w11 hc t2 p2.pc
  have h3b : t3.getReg .x29 = bA j := by
    rw [p3.oth .x29 (by decide), p2.oth .x29 (by decide), b1]
  have h3a : t3.getReg .x28 = 1#64 := by
    rw [p3.oth .x28 (by decide), p2.val, getReg_x0, x0_plus_1]
  have h3c : t3.getReg .x30 = cA j := by
    rw [p3.oth .x30 (by decide), p2.oth .x30 (by decide), c1]
  obtain ⟨t4, st4, pc4, m4, v4, b4, c4, o4⟩ := eg_call hc hzl t3 p3.pc h3b h3a h3c
  rw [p3.val, hr12] at pc4
  have o14 : ∀ r, r ≠ .x2 → r ≠ .x7 → r ≠ .x17 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      t4.getReg r = s.getReg r := fun r h2 h7 h17 h28 h29 h30 h31 => by
    rw [o4 r h7 h28 h29 h30 h31, p3.oth r h17, p2.oth r h28, o1 r h2 h29 h30 h31]
  have hm14 : ∀ a, t4.getMem a = s.getMem a := fun a => by rw [m4, p3.mem, p2.mem, m1]
  have hT0 : TInv (G + BitVec.ofNat 64 (4 * 12)) s0 j 0 t4 := by
    refine ⟨pc4, ?_, ?_, ?_, ?_, b4, c4, ?_, ?_, ?_, ?_⟩
    · rw [o4 .x2 (by decide) (by decide) (by decide) (by decide) (by decide), p3.oth .x2 (by decide),
        p2.oth .x2 (by decide), sp1]
    · rw [Nat.add_zero, o14 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hL.wp]
    · rw [Nat.add_zero, o14 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hL.rk]
    · rw [Nat.sub_zero, v4, len_eq]
    · intro m hm
      rw [getHalfword_of_mem hm14]
      exact hL.tab m (by omega)
    · intro i hi1 hi2
      rw [getByte_of_mem hm14]
      exact hL.tok i hi1 (by omega)
    · intro a ha
      rw [hm14]
      exact hL.mem a ha
    · intro r hr
      obtain ⟨h2, _, _, h7, h17, h28, h29, h30, h31⟩ := not_mem_clob hr
      rw [o14 r h2 h7 h17 h28 h29 h30 h31]
      exact hL.regs r hr
  -- words 12..16: the entries
  obtain ⟨t5, st5, hT5⟩ := store_loop hc hj (len j) 0 t4 (Nat.zero_add _) (by omega) hT0
  by_cases hl : j + 1 < NR
  · obtain ⟨hbl, hzg, hgap1, hk1, hr1, hb1, hc1, hw1⟩ := hmid hl
    -- words 17..22: the gap code, then back to `LOOP`
    have st6 := w17_ne hc t5 hT5.pc (by rw [hT5.buf]; exact hbl)
    obtain ⟨t7, st7, p7⟩ := w18 hc (t5.setPC (G + BitVec.ofNat 64 (4 * 18))) rfl
    obtain ⟨t8, st8, p8⟩ := w19 hc t7 p7.pc
    have h8b : t8.getReg .x29 = bL j := by
      rw [p8.oth .x29 (by decide), p7.oth .x29 (by decide), MachineState.getReg_setPC, hT5.buf]
    have h8a : t8.getReg .x28 = 2#64 := by
      rw [p8.oth .x28 (by decide), p7.val, getReg_x0, x0_plus_2]
    have h8c : t8.getReg .x30 = cL j := by
      rw [p8.oth .x30 (by decide), p7.oth .x30 (by decide), MachineState.getReg_setPC, hT5.bits]
    obtain ⟨t9, st9, pc9, m9, v9, b9, c9, o9⟩ := eg_call hc hzg t8 p8.pc h8b h8a h8c
    rw [p8.val, hr20] at pc9
    obtain ⟨t10, st10, p10⟩ := w20 hc t9 pc9
    obtain ⟨t11, st11, p11⟩ := w21 hc t10 p10.pc
    have st12 := w22 hc t11 p11.pc
    have o511 : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x17 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        t11.getReg r = t5.getReg r := fun r h6 h7 h17 h28 h29 h30 h31 => by
      rw [p11.oth r h6, p10.oth r h6, o9 r h7 h28 h29 h30 h31, p8.oth r h17, p7.oth r h28,
        MachineState.getReg_setPC]
    have hmem : ∀ a, (t11.setPC (G + BitVec.ofNat 64 (4 * 2))).getMem a = t5.getMem a := fun a => by
      rw [MachineState.getMem_setPC, p11.mem, p10.mem, m9, p8.mem, p7.mem, MachineState.getMem_setPC]
    have he : gR j + len j + gap j = gR (j + 1) + 1 := by omega
    refine ⟨t11.setPC (G + BitVec.ofNat 64 (4 * 2)),
      Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans (st7.trans
        (st8.trans (st9.trans (st10.trans (st11.trans st12)))))))))))
        (by unfold rs; rw [if_pos hl]; omega) (by unfold rs; rw [if_pos hl]; omega),
      fun _ => ?_, fun h => absurd hl h⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [MachineState.getReg_setPC, o511 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hT5.sp, hw1]
    · rw [MachineState.getReg_setPC, o511 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hT5.wp, hk1]
    · rw [MachineState.getReg_setPC, p11.val, p10.val, v9, gap_eq,
        o9 .x6 (by decide) (by decide) (by decide) (by decide) (by decide), p8.oth .x6 (by decide),
        p7.oth .x6 (by decide), MachineState.getReg_setPC, hT5.rk, bv_ofNat_add, seM1, he]
      exact bv_ofNat_add_neg1 (by have := gR_lt (j + 1); omega)
    · rw [MachineState.getReg_setPC, p11.oth .x29 (by decide), p10.oth .x29 (by decide), hb1]
      exact b9
    · rw [MachineState.getReg_setPC, p11.oth .x30 (by decide), p10.oth .x30 (by decide), hc1]
      exact c9
    · intro m hm
      rw [getHalfword_of_mem hmem]
      exact hT5.tab m (by omega)
    · intro i hi1 hi2
      rw [getByte_of_mem hmem]
      exact hT5.tok i hi1 (by omega)
    · intro a ha
      rw [hmem]
      exact hT5.mem a ha
    · intro r hr
      obtain ⟨_, _, h6, h7, h17, h28, h29, h30, h31⟩ := not_mem_clob hr
      rw [MachineState.getReg_setPC, o511 r h6 h7 h17 h28 h29 h30 h31]
      exact hT5.regs r hr
  · obtain ⟨hbl, hk⟩ := hlast hl
    have st6 := w17_eq hc t5 hT5.pc (by rw [hT5.buf]; exact hbl)
    refine ⟨t5.setPC (G + BitVec.ofNat 64 (4 * 33)),
      Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans st6)))))
        (by unfold rs; rw [if_neg hl]; omega) (by unfold rs; rw [if_neg hl]; omega),
      fun h => absurd h hl, fun _ => ⟨rfl, ?_, ?_, ?_⟩⟩
    · intro m hm
      rw [getHalfword_of_mem (s := t5) (t := t5.setPC (G + BitVec.ofNat 64 (4 * 33)))
        (fun a => MachineState.getMem_setPC)]
      exact hT5.tab m (by omega)
    · intro a ha
      rw [MachineState.getMem_setPC]
      exact hT5.mem a ha
    · intro r hr
      rw [MachineState.getReg_setPC]
      exact hT5.regs r hr

/-- Runs `j, …, NR - 1`: `gT j` instructions to `DONE`. -/
theorem run_from (hc : CodeAt img G (egCode jw))
    (hr12 : (G + BitVec.ofNat 64 (4 * 12) + signExtend12 0#12) &&& ~~~1#64 = G + BitVec.ofNat 64 (4 * 12))
    (hr20 : (G + BitVec.ofNat 64 (4 * 20) + signExtend12 0#12) &&& ~~~1#64 = G + BitVec.ofNat 64 (4 * 20))
    {s0 : MachineState} :
    ∀ n j s, NR - j = n → j < NR → LInv G s0 j s →
      ∃ t, Steps img s (gT j) (gT j) t ∧ EInv G s0 t := by
  intro n
  induction n with
  | zero => intro j s hn hj _; exact (by omega : False).elim
  | succ n ih =>
    intro j s hn hj hL
    obtain ⟨⟨_, _, _, _, _, _, htt⟩, _, _⟩ := run_facts hj
    obtain ⟨t, st, hmid, hend⟩ := run_step hc hr12 hr20 hj hL
    by_cases hl : j + 1 < NR
    · obtain ⟨u, su, hU⟩ := ih (j + 1) t (by omega) hl (hmid hl)
      exact ⟨u, Steps.of_eq (st.trans su) (by rw [htt, if_pos hl]) (by rw [htt, if_pos hl]), hU⟩
    · exact ⟨t, Steps.of_eq st (by rw [htt, if_neg hl, Nat.add_zero]) (by rw [htt, if_neg hl, Nat.add_zero]),
        hend hl⟩

/-- Instructions (= cycles) of one decoder run, from its first word to `init_tables`. -/
def GEN_STEPS : Nat := 81722

/-- **The decoder.** From `pc = G` with `sp` at the stream, `t1 = t4 = t5 = 0` and the stream in memory, it runs
`81,722` single-cycle instructions and reaches `target` with `sp = SEL_BASE` and the select table in place; it
writes only `[SEL_LO, 2^24)` and the registers `sp, t0, t1, t2, a7, t3, t4, t5, t6`. -/
theorem gen_spec (hc : CodeAt img G (egCode jw)) {off : BitVec 21}
    (hjw : decodeInstruction jw = some (.base (.JAL .x0 off))) {target : Word}
    (htgt : G + BitVec.ofNat 64 (4 * 35) + signExtend21 off = target)
    (hr12 : (G + BitVec.ofNat 64 (4 * 12) + signExtend12 0#12) &&& ~~~1#64 = G + BitVec.ofNat 64 (4 * 12))
    (hr20 : (G + BitVec.ofNat 64 (4 * 20) + signExtend12 0#12) &&& ~~~1#64 = G + BitVec.ofNat 64 (4 * 20))
    (s0 : MachineState) (hpc : s0.pc = G)
    (hsp : s0.getReg .x2 = BitVec.ofNat 64 DB_N) (hx6 : s0.getReg .x6 = 0#64)
    (hx29 : s0.getReg .x29 = 0#64) (hx30 : s0.getReg .x30 = 0#64)
    (htok : ∀ i < NBT, (s0.getByte (BitVec.ofNat 64 (DB_N + i))).toNat = egB i) :
    ∃ t, Steps img s0 GEN_STEPS GEN_STEPS t ∧ t.pc = target ∧ t.getReg .x2 = SEL_BASE ∧
      SelTableAt t ∧ MemEqOutside [(SEL_LO, 2 ^ 24)] s0 t ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31] s0 t := by
  obtain ⟨hK0, hR0, hW0, hC0, hB0, hT0⟩ := init_tab
  have hpc0 : s0.pc = G + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero G).symm
  obtain ⟨t1, st1, p1⟩ := w0 hc s0 hpc0
  obtain ⟨t2, st2, p2⟩ := w1 hc t1 p1.pc
  have hm2 : ∀ a, t2.getMem a = s0.getMem a := fun a => by rw [p2.mem, p1.mem]
  have hL : LInv G s0 0 t2 := by
    refine ⟨p2.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [p2.oth .x2 (by decide), p1.oth .x2 (by decide), hsp, hW0, Nat.mul_zero, Nat.add_zero]
    · rw [p2.val, p1.val, lui_sel, hK0, Nat.mul_zero, Nat.add_zero]
    · rw [p2.oth .x6 (by decide), p1.oth .x6 (by decide), hx6, hR0]
    · rw [p2.oth .x29 (by decide), p1.oth .x29 (by decide), hx29]; unfold bX; rw [hB0]
    · rw [p2.oth .x30 (by decide), p1.oth .x30 (by decide), hx30]; unfold cX; rw [hC0]
    · intro m hm; rw [hK0] at hm; exact absurd hm (Nat.not_lt_zero m)
    · intro i hi _
      rw [getByte_of_mem hm2]
      exact htok i hi
    · intro a _
      exact hm2 a
    · intro r hr
      obtain ⟨_, h5, _, _, _, _, _, _, _⟩ := not_mem_clob hr
      rw [p2.oth r h5, p1.oth r h5]
  obtain ⟨t3, st3, hE⟩ := run_from hc hr12 hr20 (NR - 0) 0 t2 rfl (by decide) hL
  obtain ⟨t4, st4, p4⟩ := w33 hc t3 hE.pc
  obtain ⟨t5, st5, p5⟩ := w34 hc t4 p4.pc
  have st6 := w35 hc hjw htgt t5 p5.pc
  refine ⟨t5.setPC target,
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans st6)))))
      (by unfold GEN_STEPS; omega) (by unfold GEN_STEPS; omega), rfl, ?_, ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC, p5.val, p4.val, lui_sel]
    all_goals rfl
  · apply selTable_of_halfwords
    intro m hm
    rw [getHalfword_of_mem (s := t3) (t := t5.setPC target)
      (fun a => by rw [MachineState.getMem_setPC, p5.mem, p4.mem])]
    exact hE.tab m hm
  · intro a ha
    rw [MachineState.getMem_setPC, p5.mem, p4.mem]
    exact hE.mem a ha
  · intro r hr
    obtain ⟨h2, _, _, _, _, _, _, _, _⟩ := not_mem_clob hr
    rw [MachineState.getReg_setPC, p5.oth r h2, p4.oth r h2]
    exact hE.regs r hr

/-- `jal ra, G` at word 0, then the decoder: `ra = 0x1004`, `sp = SEL_BASE`, the select table written, memory
below `SEL_LO` untouched. -/
theorem jal_gen_spec (hc : CodeAt img G (egCode jw)) {off : BitVec 21}
    (hjw : decodeInstruction jw = some (.base (.JAL .x0 off))) {target : Word}
    (htgt : G + BitVec.ofNat 64 (4 * 35) + signExtend21 off = target)
    (hr12 : (G + BitVec.ofNat 64 (4 * 12) + signExtend12 0#12) &&& ~~~1#64 = G + BitVec.ofNat 64 (4 * 12))
    (hr20 : (G + BitVec.ofNat 64 (4 * 20) + signExtend12 0#12) &&& ~~~1#64 = G + BitVec.ofNat 64 (4 * 20))
    (s0 : MachineState) (hj : Steps img s0 1 1 ((s0.setReg .x1 0x1004#64).setPC G))
    (hsp : s0.getReg .x2 = BitVec.ofNat 64 DB_N) (hx6 : s0.getReg .x6 = 0#64)
    (hx29 : s0.getReg .x29 = 0#64) (hx30 : s0.getReg .x30 = 0#64)
    (htok : ∀ i < NBT, (s0.getByte (BitVec.ofNat 64 (DB_N + i))).toNat = egB i) :
    ∃ t, Steps img s0 (1 + GEN_STEPS) (1 + GEN_STEPS) t ∧ t.pc = target ∧ t.getReg .x1 = 0x1004#64 ∧
      t.getReg .x2 = SEL_BASE ∧ SelTableAt t ∧ (∀ a : Word, a.toNat < SEL_LO → t.getMem a = s0.getMem a) ∧
      MemEqOutside [(SEL_LO, 2 ^ 24)] s0 t := by
  have hmA : ∀ a, ((s0.setReg .x1 0x1004#64).setPC G).getMem a = s0.getMem a := fun a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hrA : ∀ r, r ≠ .x1 → ((s0.setReg .x1 0x1004#64).setPC G).getReg r = s0.getReg r := fun r hr => by
    rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ .x1 r _ (Ne.symm hr)
  obtain ⟨t, st, hpct, hspt, hselt, hmemt, hregst⟩ := gen_spec hc hjw htgt hr12 hr20 _ rfl
    (by rw [hrA .x2 (by decide)]; exact hsp) (by rw [hrA .x6 (by decide)]; exact hx6)
    (by rw [hrA .x29 (by decide)]; exact hx29) (by rw [hrA .x30 (by decide)]; exact hx30)
    (fun i hi => by rw [getByte_of_mem hmA]; exact htok i hi)
  have hmem : MemEqOutside [(SEL_LO, 2 ^ 24)] s0 t := fun a ha => (hmemt a ha).trans (hmA a)
  refine ⟨t, hj.trans st, hpct, ?_, hspt, hselt, fun a ha => hmem a ?_, hmem⟩
  · rw [hregst .x1 (by decide), MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_eq (by decide)
  · intro rng hrng
    simp only [List.mem_singleton] at hrng
    subst hrng
    exact Or.inl ha

end Run

/-! ### 9. Loading the stream -/

theorem egData_getElem_toNat (i : Nat) (hi : i < egData.length) : (egData[i]).toNat = egB i := by
  have h := natToBytes_getD egNat 1560 i (by rw [egData_length] at hi; exact hi)
  rw [← egData_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h, BitVec.toNat_ofNat]
  rfl

theorem byte_setReg (s : MachineState) (r : Reg) (v a : Word) : (s.setReg r v).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [MachineState.getMem_setReg]

/-- A write that ends `8` bytes below `a` leaves the byte at `a` alone. -/
theorem getByte_writeBytesAsWords_above (s : MachineState) (base : Word) (bs : List (BitVec 8)) (a : Word)
    (h : base.toNat + bs.length + 8 ≤ a.toNat) :
    (s.writeBytesAsWords base bs).getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [getMem_writeBytesAsWords_ne s base bs (alignToDword a) (by
    intro k hk heq
    have h1 := congrArg BitVec.toNat heq
    rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have := a.isLt
    omega)]

/-- Whole dwords written at a dword-aligned base leave every byte past them alone. -/
theorem getByte_writeBytesAsWords_past (s : MachineState) (base : Word) (bs : List (BitVec 8)) (a : Word)
    (hal : base.toNat % 8 = 0) (hlen : bs.length % 8 = 0) (hb : base.toNat + bs.length < 2 ^ 64)
    (h : base.toNat + bs.length ≤ a.toNat) :
    (s.writeBytesAsWords base bs).getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [getMem_writeBytesAsWords_ne s base bs (alignToDword a) (by
    intro k hk heq
    have h1 := congrArg BitVec.toNat heq
    rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have := a.isLt
    omega)]

theorem extractByte_zero_toNat (k : Nat) : (extractByte 0#64 k).toNat = 0 := by
  simp [extractByte]

/-- The stream as `initialState` loads it at `dataBase = DB_N`; the `4` bytes the decoder reads past `egData`
lie in the dword above it, which must be zero. -/
theorem tok_of_load (s : MachineState) (hz : s.getMem (BitVec.ofNat 64 (DB_N + 1560)) = 0#64)
    (i : Nat) (hi : i < NBT) :
    ((s.writeBytesAsWords (BitVec.ofNat 64 DB_N) egData).getByte (BitVec.ofNat 64 (DB_N + i))).toNat =
      egB i := by
  have hlen := egData_length
  by_cases h1 : i < 1560
  · rw [← bv_ofNat_add, getByte_writeBytesAsWords_eq s (BitVec.ofNat 64 DB_N) egData (by decide)
      (by rw [hlen]; decide) i (by omega)]
    exact egData_getElem_toNat i (by omega)
  · have hAt : (BitVec.ofNat 64 (DB_N + i)).toNat = DB_N + i :=
      bv_ofNat_toNat_of_lt (by unfold DB_N; unfold NBT at hi; omega)
    rw [getByte_writeBytesAsWords_past s _ egData _ (by decide) (by rw [hlen]; all_goals decide)
      (by rw [hlen]; decide) (by rw [hlen, hAt, BitVec.toNat_ofNat]; unfold DB_N; omega)]
    have hal : alignToDword (BitVec.ofNat 64 (DB_N + i)) = BitVec.ofNat 64 (DB_N + 1560) := by
      apply BitVec.eq_of_toNat_eq
      rw [alignToDword_toNat, hAt, bv_ofNat_toNat_of_lt (by unfold DB_N; omega)]
      unfold DB_N; unfold NBT at hi; omega
    have ht := egB_tail (i - 1560) (by unfold NBT at hi; omega)
    rw [show 1560 + (i - 1560) = i by omega] at ht
    unfold MachineState.getByte
    rw [hal, hz, ht]
    exact extractByte_zero_toNat _

end ShrincsGolfCandidate.Bgs4.Machine.EgGen
