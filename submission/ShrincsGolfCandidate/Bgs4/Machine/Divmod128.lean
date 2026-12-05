import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# `S = 2,889 B` `divmod_128_by_u32` (`Divmod128.lean`)

Relocatable RV64IM specification of `divmod_128_by_u32` (`27` instructions at
`AutoLayout.SG_PC_divmod_128_by_u32 = 0x2d00`). Used by `SignPrecomp` (`precompute_t3`),
`SignHt` (`sht_pre_mod`), and `SigPack` (the 5 `carryCompress` divisions).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.Divmod128

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def divmod128Code : List (BitVec 32) := signCode_divmod_128_by_u32
theorem divmod128Code_len : divmod128Code.length = 27 := rfl

-- Four small blocks (each has 1 divu/remu pair so symbolic evaluation is instant):
def dmBlk0 : List (BitVec 32) := divmod128Code.take 3
def dmBlk1 : List (BitVec 32) := (divmod128Code.drop 3).take 8
def dmBlk2 : List (BitVec 32) := (divmod128Code.drop 11).take 5
def dmBlk3 : List (BitVec 32) := (divmod128Code.drop 16).take 10

shrincs_block dmSym0 := symRun {} dmBlk0 0x1000#64 6
shrincs_block dmSym1 := symRun {} dmBlk1 0x1000#64 12
shrincs_block dmSym2 := symRun {} dmBlk2 0x1000#64 8
shrincs_block dmSym3 := symRun {} dmBlk3 0x1000#64 14

theorem dmIndep0 : allPcIndep dmBlk0 = true := rfl
theorem dmIndep1 : allPcIndep dmBlk1 = true := rfl
theorem dmIndep2 : allPcIndep dmBlk2 = true := rfl
theorem dmIndep3 : allPcIndep dmBlk3 = true := rfl

theorem dmPres0 : regFilePreserved [.x5, .x6, .x7] dmSym0.res.st.regs = true := rfl
theorem dmPres1 : regFilePreserved [.x6, .x7, .x15, .x28, .x29, .x5] dmSym1.res.st.regs = true := rfl
theorem dmPres2 : regFilePreserved [.x5, .x6, .x7, .x28] dmSym2.res.st.regs = true := rfl
theorem dmPres3 : regFilePreserved [.x5, .x6, .x7, .x10, .x14, .x16, .x28, .x29] dmSym3.res.st.regs = true := rfl

theorem dmMem0 : dmSym0.res.st.mem = [] := rfl
theorem dmMem1 : dmSym1.res.st.mem = [] := rfl
theorem dmMem2 : dmSym2.res.st.mem = [] := rfl
theorem dmMem3 : dmSym3.res.st.mem = [] := rfl

def divmod128Clob : List Reg := [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x28, .x29]

def DIVMOD128_STEPS : Nat :=
  dmSym0.res.steps + dmSym1.res.steps + dmSym2.res.steps + dmSym3.res.steps + 1
def DIVMOD128_CYCLES : Nat :=
  dmSym0.res.cycles + dmSym1.res.cycles + dmSym2.res.cycles + dmSym3.res.cycles + 1

/-! ### Arithmetic helpers -/

private theorem rv64_divu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hdne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd, show (0#64 : Word).toNat = 0 from rfl] at this; exact absurd this (by omega)
  rw [hdne]; simp only [Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

private theorem rv64_remu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hdne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd, show (0#64 : Word).toNat = 0 from rfl] at this; exact absurd this (by omega)
  rw [hdne]; simp only [Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hd0) hd)]

private theorem bv_shl32_or_lo32 (hi lo : Nat) (hhi : hi < 2 ^ 32) (hlo : lo < 2 ^ 32) :
    (BitVec.ofNat 64 hi <<< ((32#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 lo =
      BitVec.ofNat 64 (hi * 2 ^ 32 + lo) := by
  have hsh : (32#64 : Word).toNat % 64 = 32 := rfl
  rw [hsh, BitVec.or_comm]
  have := bv_or_shift_eq_add (a := lo) (b := hi) (k := 32) hlo (by decide) (by omega)
  rw [this, Nat.add_comm]

private theorem bv_lo32_of_shl_shr (x : Word) :
    (x <<< ((32#64 : Word).toNat % 64)) >>> ((32#64 : Word).toNat % 64) =
      BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  rw [show (32#64 : Word).toNat % 64 = 32 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have := x.isLt; omega

private theorem bv_hi32_of_shr (x : Word) :
    x >>> ((32#64 : Word).toNat % 64) = BitVec.ofNat 64 (x.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (32#64 : Word).toNat % 64 = 32 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (by have := x.isLt; omega)]

private theorem divmod64_step (rIn x d : Nat) (hr : rIn < d) (hd0 : 0 < d) (hd : d < 2 ^ 32) (hx : x < 2 ^ 64) :
    let hi := x / 2 ^ 32
    let lo := x % 2 ^ 32
    let u1 := rIn * 2 ^ 32 + hi
    let q1 := u1 / d
    let r1 := u1 % d
    let u0 := r1 * 2 ^ 32 + lo
    let q0 := u0 / d
    let r0 := u0 % d
    u1 < 2 ^ 64 ∧ q1 < 2 ^ 32 ∧ r1 < d ∧ u0 < 2 ^ 64 ∧ q0 < 2 ^ 32 ∧
    q1 * 2 ^ 32 + q0 = (rIn * 2 ^ 64 + x) / d ∧
    r0 = (rIn * 2 ^ 64 + x) % d := by
  dsimp only
  have hhi : x / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hu1_lt_d : rIn * 2 ^ 32 + x / 2 ^ 32 < d * 2 ^ 32 := by
    calc rIn * 2 ^ 32 + x / 2 ^ 32 < rIn * 2 ^ 32 + 2 ^ 32 := by omega
      _ = (rIn + 1) * 2 ^ 32 := by ring
      _ ≤ d * 2 ^ 32 := Nat.mul_le_mul_right _ hr
  have hu1_64 : rIn * 2 ^ 32 + x / 2 ^ 32 < 2 ^ 64 :=
    lt_of_lt_of_le hu1_lt_d (Nat.mul_le_mul_right _ (by omega : d ≤ 2 ^ 32))
  have hq1_32 : (rIn * 2 ^ 32 + x / 2 ^ 32) / d < 2 ^ 32 :=
    (Nat.div_lt_iff_lt_mul hd0).mpr (by rw [Nat.mul_comm (2 ^ 32) d]; exact hu1_lt_d)
  have hr1_d : (rIn * 2 ^ 32 + x / 2 ^ 32) % d < d := Nat.mod_lt _ hd0
  have hu0_lt_d : (rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32 < d * 2 ^ 32 := by
    calc (rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32
        < (rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + 2 ^ 32 := Nat.add_lt_add_left hlo _
      _ = ((rIn * 2 ^ 32 + x / 2 ^ 32) % d + 1) * 2 ^ 32 := by ring
      _ ≤ d * 2 ^ 32 := Nat.mul_le_mul_right _ hr1_d
  have hu0_64 : (rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32 < 2 ^ 64 :=
    lt_of_lt_of_le hu0_lt_d (Nat.mul_le_mul_right _ (by omega : d ≤ 2 ^ 32))
  have hq0_32 : ((rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32) / d < 2 ^ 32 :=
    (Nat.div_lt_iff_lt_mul hd0).mpr (by rw [Nat.mul_comm (2 ^ 32) d]; exact hu0_lt_d)
  have hdiv1 := Nat.div_add_mod (rIn * 2 ^ 32 + x / 2 ^ 32) d
  have hdiv0 := Nat.div_add_mod ((rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32) d
  have hdecomp : rIn * 2 ^ 64 + x =
      d * (((rIn * 2 ^ 32 + x / 2 ^ 32) / d) * 2 ^ 32 + ((rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32) / d) +
      ((rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32) % d := by
    have hstep1 : rIn * 2 ^ 64 + x = (rIn * 2 ^ 32 + x / 2 ^ 32) * 2 ^ 32 + x % 2 ^ 32 := by omega
    calc rIn * 2 ^ 64 + x
        = (rIn * 2 ^ 32 + x / 2 ^ 32) * 2 ^ 32 + x % 2 ^ 32 := hstep1
      _ = (d * ((rIn * 2 ^ 32 + x / 2 ^ 32) / d) + (rIn * 2 ^ 32 + x / 2 ^ 32) % d) * 2 ^ 32 + x % 2 ^ 32 := by
            rw [hdiv1]
      _ = d * ((rIn * 2 ^ 32 + x / 2 ^ 32) / d) * 2 ^ 32 +
            ((rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32) := by ring
      _ = d * ((rIn * 2 ^ 32 + x / 2 ^ 32) / d) * 2 ^ 32 +
            (d * (((rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32) / d) +
             ((rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32) % d) := by rw [hdiv0]
      _ = _ := by ring
  have hr0_lt : ((rIn * 2 ^ 32 + x / 2 ^ 32) % d * 2 ^ 32 + x % 2 ^ 32) % d < d := Nat.mod_lt _ hd0
  refine ⟨hu1_64, hq1_32, hr1_d, hu0_64, hq0_32, ?_, ?_⟩
  · rw [hdecomp, Nat.mul_add_div hd0, Nat.div_eq_of_lt hr0_lt, Nat.add_zero]
  · rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0_lt]

private theorem bv_reloc_dm_idx (base : Word) (i j : Nat) :
    (0x1000#64 + BitVec.ofNat 64 (4 * j)) + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64) =
      base + BitVec.ofNat 64 (4 * (i + j)) := by
  have h1 : (0x1000#64 + BitVec.ofNat 64 (4 * j)) + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64) =
      base + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j)) := by bv_omega
  rw [h1, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]

/-- Full relocatable RV64IM specification for `divmod_128_by_u32`.
    Given `a4 = lo`, `a5 = hi`, `a0 = d` (`0 < d < 2^32`), computes `(q, r) = (v / d, v % d)`
    for `v = lo.toNat + 2^64 * hi.toNat`, returning `a0 = r`, `a4 = q % 2^64`, `a5 = q / 2^64`,
    `a6 = 0`, preserving all registers outside `divmod128Clob` and all memory. -/
theorem divmod128ByU32_spec {image : Image} {base : Word}
    (hcode : CodeAt image base divmod128Code)
    (lo hi : Word) (d : Nat) (hd0 : 0 < d) (hd : d < 2 ^ 32)
    (s : MachineState) (hpc : s.pc = base)
    (ha4 : s.getReg .x14 = lo) (ha5 : s.getReg .x15 = hi) (ha0 : s.getReg .x10 = BitVec.ofNat 64 d) :
    let v := lo.toNat + 2 ^ 64 * hi.toNat
    ∃ t : MachineState,
      Steps image s DIVMOD128_STEPS DIVMOD128_CYCLES t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (v % d) ∧
      t.getReg .x14 = BitVec.ofNat 64 ((v / d) % 2 ^ 64) ∧
      t.getReg .x15 = BitVec.ofNat 64 ((v / d) / 2 ^ 64) ∧
      t.getReg .x16 = 0#64 ∧
      RegsPreserved divmod128Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image base dmBlk0 := by
    have := CodeAt.sub hcode 0 3 (by decide); simpa [dmBlk0] using this
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) dmBlk1 := CodeAt.sub hcode 3 8 (by decide)
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) dmBlk2 := CodeAt.sub hcode 11 5 (by decide)
  have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) dmBlk3 := CodeAt.sub hcode 16 10 (by decide)
  have hret_w : divmod128Code[26]? = some 0x00008067#32 := rfl
  have hstepHi := divmod64_step 0 hi.toNat d hd0 hd0 hd hi.isLt
  simp only [Nat.zero_mul, Nat.zero_add] at hstepHi
  obtain ⟨hu1H, hq1H, hr1H, hu0H, hq0H, hqH_eq, hrH_eq⟩ := hstepHi
  have hstepLo := divmod64_step (hi.toNat % d) lo.toNat d (Nat.mod_lt _ hd0) hd0 hd lo.isLt
  obtain ⟨hu1L, hq1L, hr1L, hu0L, hq0L, hqL_eq, hrL_eq⟩ := hstepLo
  -- Block 0 (`w[0..2]`): `t0 := hi32 / d`, `t1 := hi32 % d`
  have hst0 := symRun_reloc dmSym0 dmIndep0 hsub0 s hpc trivial
  set s1 := dmSym0.res.st.toState s (dmSym0.res.pc.eval s + (base - 0x1000#64))
  have hreg0 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved dmPres0 s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dmMem0 s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 3) := by
    simp only [s1, SymState.toState_pc, dmSym0.res, E.eval]; bv_omega
  have hs1_t0 : s1.getReg .x5 = BitVec.ofNat 64 ((hi.toNat / 2 ^ 32) / d) := by
    simp only [s1, SymState.toState_getReg, dmSym0.res, RegFile.get, E.eval, BinOp.eval,
      ha5, ha0, bv_hi32_of_shr, rv64_divu_ofNat _ d hu1H hd0 (by omega)]
  have hs1_t1 : s1.getReg .x6 = BitVec.ofNat 64 ((hi.toNat / 2 ^ 32) % d) := by
    simp only [s1, SymState.toState_getReg, dmSym0.res, RegFile.get, E.eval, BinOp.eval,
      ha5, ha0, bv_hi32_of_shr, rv64_remu_ofNat _ d hu1H hd0 (by omega)]
  have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 d := (hreg0 .x10 (by decide)).trans ha0
  have hs1_a4 : s1.getReg .x14 = lo := (hreg0 .x14 (by decide)).trans ha4
  have hs1_a5 : s1.getReg .x15 = hi := (hreg0 .x15 (by decide)).trans ha5
  -- Block 1 (`w[3..10]`): `a5 := hi / d`, `t1 := hi % d`
  have hst1 := symRun_reloc dmSym1 dmIndep1 hsub1 s1 hs1_pc trivial
  set s2 := dmSym1.res.st.toState s1 (dmSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
  have hreg1 : RegsPreserved [.x6, .x7, .x15, .x28, .x29, .x5] s1 s2 := SymState.regsPreserved dmPres1 s1 _
  have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil dmMem1 s1 _
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [s2, SymState.toState_pc, dmSym1.res, E.eval]; exact bv_reloc_dm_idx base 3 8
  have hhi_t2 : BitVec.ofNat 64 (hi.toNat % 2 ^ 32) |||
      (BitVec.ofNat 64 ((hi.toNat / 2 ^ 32) % d) <<< ((32#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 ((hi.toNat / 2 ^ 32) % d * 2 ^ 32 + hi.toNat % 2 ^ 32) := by
    rw [BitVec.or_comm]; exact bv_shl32_or_lo32 _ _ (by omega) (Nat.mod_lt _ (by decide))
  have hs2_a5 : s2.getReg .x15 = BitVec.ofNat 64 (hi.toNat / d) := by
    simp only [s2, SymState.toState_getReg, dmSym1.res, RegFile.get, E.eval, BinOp.eval,
      hs1_t0, hs1_t1, hs1_a5, hs1_a0, bv_lo32_of_shl_shr, hhi_t2,
      rv64_divu_ofNat _ d hu0H hd0 (by omega)]
    rw [bv_shl32_or_lo32 _ _ hq1H hq0H, hqH_eq]
  have hs2_t1 : s2.getReg .x6 = BitVec.ofNat 64 (hi.toNat % d) := by
    simp only [s2, SymState.toState_getReg, dmSym1.res, RegFile.get, E.eval, BinOp.eval,
      hs1_t1, hs1_a5, hs1_a0, bv_lo32_of_shl_shr, hhi_t2,
      rv64_remu_ofNat _ d hu0H hd0 (by omega), hrH_eq]
  have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 d := (hreg1 .x10 (by decide)).trans hs1_a0
  have hs2_a4 : s2.getReg .x14 = lo := (hreg1 .x14 (by decide)).trans hs1_a4
  -- Block 2 (`w[11..15]`): `t0 := u1L / d`, `t1 := u1L % d`
  have hst2 := symRun_reloc dmSym2 dmIndep2 hsub2 s2 hs2_pc trivial
  set s3 := dmSym2.res.st.toState s2 (dmSym2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  have hreg2 : RegsPreserved [.x5, .x6, .x7, .x28] s2 s3 := SymState.regsPreserved dmPres2 s2 _
  have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil dmMem2 s2 _
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [s3, SymState.toState_pc, dmSym2.res, E.eval]; exact bv_reloc_dm_idx base 11 5
  have hlo_t2a : BitVec.ofNat 64 (lo.toNat / 2 ^ 32) |||
      (BitVec.ofNat 64 (hi.toNat % d) <<< ((32#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 (hi.toNat % d * 2 ^ 32 + lo.toNat / 2 ^ 32) := by
    rw [BitVec.or_comm]
    exact bv_shl32_or_lo32 _ _ (lt_trans (Nat.mod_lt _ hd0) hd) (by have := lo.isLt; omega)
  have hs3_t0 : s3.getReg .x5 = BitVec.ofNat 64 ((hi.toNat % d * 2 ^ 32 + lo.toNat / 2 ^ 32) / d) := by
    simp only [s3, SymState.toState_getReg, dmSym2.res, RegFile.get, E.eval, BinOp.eval,
      hs2_a4, hs2_t1, hs2_a0, bv_hi32_of_shr, hlo_t2a, rv64_divu_ofNat _ d hu1L hd0 (by omega)]
  have hs3_t1 : s3.getReg .x6 = BitVec.ofNat 64 ((hi.toNat % d * 2 ^ 32 + lo.toNat / 2 ^ 32) % d) := by
    simp only [s3, SymState.toState_getReg, dmSym2.res, RegFile.get, E.eval, BinOp.eval,
      hs2_a4, hs2_t1, hs2_a0, bv_hi32_of_shr, hlo_t2a, rv64_remu_ofNat _ d hu1L hd0 (by omega)]
  have hs3_a0 : s3.getReg .x10 = BitVec.ofNat 64 d := (hreg2 .x10 (by decide)).trans hs2_a0
  have hs3_a4 : s3.getReg .x14 = lo := (hreg2 .x14 (by decide)).trans hs2_a4
  have hs3_a5 : s3.getReg .x15 = BitVec.ofNat 64 (hi.toNat / d) := (hreg2 .x15 (by decide)).trans hs2_a5
  -- Block 3 (`w[16..25]`): `a4 := q % 2^64`, `a6 := 0`, `a0 := r`
  have hst3 := symRun_reloc dmSym3 dmIndep3 hsub3 s3 hs3_pc trivial
  set s4 := dmSym3.res.st.toState s3 (dmSym3.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have hreg3 : RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x16, .x28, .x29] s3 s4 :=
    SymState.regsPreserved dmPres3 s3 _
  have hmem3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil dmMem3 s3 _
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 26) := by
    simp only [s4, SymState.toState_pc, dmSym3.res, E.eval]; exact bv_reloc_dm_idx base 16 10
  have hlo_t2b : BitVec.ofNat 64 (lo.toNat % 2 ^ 32) |||
      (BitVec.ofNat 64 ((hi.toNat % d * 2 ^ 32 + lo.toNat / 2 ^ 32) % d) <<< ((32#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 ((hi.toNat % d * 2 ^ 32 + lo.toNat / 2 ^ 32) % d * 2 ^ 32 + lo.toNat % 2 ^ 32) := by
    rw [BitVec.or_comm]; exact bv_shl32_or_lo32 _ _ (by omega) (Nat.mod_lt _ (by decide))
  have hv_eq : lo.toNat + 2 ^ 64 * hi.toNat =
      d * ((hi.toNat / d) * 2 ^ 64 + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d) +
      ((hi.toNat % d) * 2 ^ 64 + lo.toNat) % d := by
    have hhi_d := Nat.div_add_mod hi.toNat d
    have hlo_d := Nat.div_add_mod ((hi.toNat % d) * 2 ^ 64 + lo.toNat) d
    calc lo.toNat + 2 ^ 64 * hi.toNat
        = lo.toNat + 2 ^ 64 * (d * (hi.toNat / d) + hi.toNat % d) := by rw [hhi_d]
      _ = d * ((hi.toNat / d) * 2 ^ 64) + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) := by ring
      _ = d * ((hi.toNat / d) * 2 ^ 64) +
            (d * (((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d) + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) % d) := by rw [hlo_d]
      _ = _ := by ring
  have hrem_lt : ((hi.toNat % d) * 2 ^ 64 + lo.toNat) % d < d := Nat.mod_lt _ hd0
  have hqlo_lt : ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d < 2 ^ 64 := by
    rw [← hqL_eq]
    have h1 := Nat.mul_le_mul_right (2 ^ 32) (Nat.le_pred_of_lt hq1L)
    exact lt_of_lt_of_le (Nat.add_lt_add_left hq0L _) (by
      calc _ ≤ (2 ^ 32 - 1) * 2 ^ 32 + 2 ^ 32 := Nat.add_le_add_right h1 _
        _ = 2 ^ 64 := by decide)
  have hv_div : (lo.toNat + 2 ^ 64 * hi.toNat) / d =
      (hi.toNat / d) * 2 ^ 64 + ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d := by
    rw [hv_eq, Nat.mul_add_div hd0, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hv_mod : (lo.toNat + 2 ^ 64 * hi.toNat) % d = ((hi.toNat % d) * 2 ^ 64 + lo.toNat) % d := by
    rw [hv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hv_div_mod64 : ((lo.toNat + 2 ^ 64 * hi.toNat) / d) % 2 ^ 64 =
      ((hi.toNat % d) * 2 ^ 64 + lo.toNat) / d := by
    rw [hv_div, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod, Nat.mod_eq_of_lt hqlo_lt]
  have hv_div_div64 : ((lo.toNat + 2 ^ 64 * hi.toNat) / d) / 2 ^ 64 = hi.toNat / d := by
    rw [hv_div, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (by decide), Nat.div_eq_of_lt hqlo_lt, Nat.add_zero]
  have hs4_a4 : s4.getReg .x14 = BitVec.ofNat 64 (((lo.toNat + 2 ^ 64 * hi.toNat) / d) % 2 ^ 64) := by
    simp only [s4, SymState.toState_getReg, dmSym3.res, RegFile.get, E.eval, BinOp.eval,
      hs3_t0, hs3_t1, hs3_a4, hs3_a0, bv_lo32_of_shl_shr, hlo_t2b,
      rv64_divu_ofNat _ d hu0L hd0 (by omega)]
    rw [bv_shl32_or_lo32 _ _ hq1L hq0L, hqL_eq, hv_div_mod64]
  have hs4_a0 : s4.getReg .x10 = BitVec.ofNat 64 ((lo.toNat + 2 ^ 64 * hi.toNat) % d) := by
    simp only [s4, SymState.toState_getReg, dmSym3.res, RegFile.get, E.eval, BinOp.eval,
      hs3_t1, hs3_a4, hs3_a0, bv_lo32_of_shl_shr, hlo_t2b,
      rv64_remu_ofNat _ d hu0L hd0 (by omega), hrL_eq, BitVec.add_zero, hv_mod]
  have hs4_a5 : s4.getReg .x15 = BitVec.ofNat 64 (((lo.toNat + 2 ^ 64 * hi.toNat) / d) / 2 ^ 64) := by
    rw [hreg3 .x15 (by decide), hs3_a5, hv_div_div64]
  have hs4_a6 : s4.getReg .x16 = 0#64 := by
    simp only [s4, SymState.toState_getReg, dmSym3.res, RegFile.get, E.eval]
  -- `ret` (`word 26`)
  have hstRet := Steps.of_ret hcode 26 hret_w s4 hs4_pc
  set t := s4.setPC (s4.getReg .x1 &&& ~~~1#64)
  have hreg_all : RegsPreserved divmod128Clob s s4 :=
    ((hreg0.trans hreg1 (by decide) (by decide)).trans hreg2 (fun _ h => h) (by decide)).trans hreg3 (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hstRet) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s4.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
    rw [hreg_all .x1 (by decide)]
  · rw [show t.getReg .x10 = s4.getReg .x10 from MachineState.getReg_setPC]; exact hs4_a0
  · rw [show t.getReg .x14 = s4.getReg .x14 from MachineState.getReg_setPC]; exact hs4_a4
  · rw [show t.getReg .x15 = s4.getReg .x15 from MachineState.getReg_setPC]; exact hs4_a5
  · rw [show t.getReg .x16 = s4.getReg .x16 from MachineState.getReg_setPC]; exact hs4_a6
  · intro r hr; rw [show t.getReg r = s4.getReg r from MachineState.getReg_setPC]; exact hreg_all r hr
  · intro a; rw [show t.getMem a = s4.getMem a from MachineState.getMem_setPC, hmem3, hmem2, hmem1, hmem0]

/-- Any `Node` with `nd.toNat < 2^128` reconstructs from `nodeLo0 nd` and `nodeLo1 nd`. -/
theorem node_toNat_eq_lo0_lo1 (nd : Node) (h : nd.toNat < 2 ^ 128) :
    (nodeLo0 nd).toNat + 2 ^ 64 * (nodeLo1 nd).toNat = nd.toNat := by
  rw [nodeLo0_toNat, nodeLo1_toNat, Nat.mod_eq_of_lt (by omega : nd.toNat / 2 ^ 64 < 2 ^ 64)]
  omega

theorem merkleNodeOf_toNat_lt (ans : BitVec 256) : (merkleNodeOf ans).toNat < 2 ^ 128 := by
  rw [merkleNodeOf_toNat]
  have h := Nat.mod_lt (ans.extractLsb' 120 64).toNat (show 0 < 134 by decide)
  have hlo : (ans.extractLsb' 0 120).toNat < 2 ^ 120 := (ans.extractLsb' 0 120).isLt
  omega

/-- Specialization of `divmod128ByU32_spec` for a `Node` with `nd.toNat < 2^128`, outputting
    `BitVec.ofNat 129 (nd.toNat / d)` in `(a4, a5, a6)` and `nd.toNat % d` in `a0`. -/
theorem divmod128ByU32_node {image : Image} {base : Word}
    (hcode : CodeAt image base divmod128Code)
    (nd : Node) (hnd : nd.toNat < 2 ^ 128) (d : Nat) (hd0 : 0 < d) (hd : d < 2 ^ 32)
    (s : MachineState) (hpc : s.pc = base)
    (ha4 : s.getReg .x14 = nodeLo0 nd) (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 d) :
    let q : Node := BitVec.ofNat 129 (nd.toNat / d)
    ∃ t : MachineState,
      Steps image s DIVMOD128_STEPS DIVMOD128_CYCLES t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (nd.toNat % d) ∧
      t.getReg .x14 = nodeLo0 q ∧
      t.getReg .x15 = nodeLo1 q ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit q) ∧
      RegsPreserved divmod128Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, hst, hpc', ha0', ha4', ha5', ha6', hreg, hmem⟩ :=
    divmod128ByU32_spec hcode (nodeLo0 nd) (nodeLo1 nd) d hd0 hd s hpc ha4 ha5 ha0
  rw [node_toNat_eq_lo0_lo1 nd hnd] at ha0' ha4' ha5'
  have hq_lt : nd.toNat / d < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) hnd
  have hq_toNat : (BitVec.ofNat 129 (nd.toNat / d)).toNat = nd.toNat / d := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_trans hq_lt (by decide))
  obtain ⟨hq0, hq1, hqh⟩ := node_regs_of_toNat (BitVec.ofNat 129 (nd.toNat / d)) (nd.toNat / d) hq_toNat
  refine ⟨t, hst, hpc', ha0', ?_, ?_, ?_, hreg, hmem⟩
  · rw [ha4', hq0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  · rw [ha5', hq1]
  · rw [ha6', hqh, Nat.div_eq_of_lt hq_lt]

end ShrincsGolfCandidate.Bgs4.Machine.Divmod128
