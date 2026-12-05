import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# `S = 2,889 B` verify carry helpers (`CarryVerify.lean`)

The two leaf routines that the `2,889 B` carry adds to `verify`:

* `swap_narr_pair` (`18` insns): swaps the three dwords of `NARR[a0]` and `NARR[a1]`. `swap_carried_narr`
  calls it five times to move the carried Merkle slots between the wire tail order and the canonical order.
* `muladd_128_check` (`31` insns, calls `read_sig_node` / `write_sig_node`): `NARR[a0] ← NARR[a0]·a1 + a2`
  over `(a4, a5)` with the hi bit cleared; returns `a0 = 1` iff the result is below
  `MERKLE_RADIX = 134·2^120` (`hi64 < 134·2^56`), else `a0 = 0` and `NARR` is unchanged.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryVerify

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.Images

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ### 1. `swap_narr_pair` -/

theorem swapNarrPairCode_len : swapNarrPairCode.length = 18 := by decide

/-- Registers clobbered by `swap_narr_pair` (`t0`, `t1`, `t2`, `a0`, `a1`). -/
def swapNarrPairClob : List Reg := [.x5, .x6, .x7, .x10, .x11]

private def snpBlk0 : List (BitVec 32) := (swapNarrPairCode.drop 0).take 17
shrincs_block snpSym0 := symRun { noAlias := true } snpBlk0 0x1000#64 40
private theorem snpIndep0 : allPcIndep snpBlk0 = true := rfl
private theorem snpPres0 : regFilePreserved swapNarrPairClob snpSym0.res.st.regs = true := rfl

set_option maxHeartbeats 4000000 in
/-- `swap_narr_pair` on dword level: for `k ∈ {0, 8, 16}`, `NARR[i]` and `NARR[j]` exchange dword `k`;
    every other dword is unchanged. -/
theorem swapNarrPair_spec {image : Image} {base : Word}
    (hcode : CodeAt image base swapNarrPairCode) (s : MachineState) (hpc : s.pc = base)
    (i j : Nat) (hi : i < N_NARR) (hj : j < N_NARR) (hij : i ≠ j)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 i) (ha1 : s.getReg .x11 = BitVec.ofNat 64 j) :
    ∃ t : MachineState,
      Steps image s 18 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ k, k = 0 ∨ k = 8 ∨ k = 16 →
        t.getMem (narrW i k) = s.getMem (narrW j k) ∧ t.getMem (narrW j k) = s.getMem (narrW i k)) ∧
      (∀ a : Word, (∀ k, k = 0 ∨ k = 8 ∨ k = 16 → a ≠ narrW i k ∧ a ≠ narrW j k) →
        t.getMem a = s.getMem a) ∧
      RegsPreserved swapNarrPairClob s t := by
  have hsub : CodeAt image base snpBlk0 := by
    have := CodeAt.sub hcode 0 17 (by decide)
    simpa [snpBlk0] using this
  have ei0 : BitVec.ofNat 64 i <<< 5 + 12288#64 = narrW i 0 := narr_shl5_eq hi 0 (by decide)
  have ei8 : BitVec.ofNat 64 i <<< 5 + 12296#64 = narrW i 8 := narr_shl5_eq hi 8 (by decide)
  have ei16 : BitVec.ofNat 64 i <<< 5 + 12304#64 = narrW i 16 := narr_shl5_eq hi 16 (by decide)
  have ej0 : BitVec.ofNat 64 j <<< 5 + 12288#64 = narrW j 0 := narr_shl5_eq hj 0 (by decide)
  have ej8 : BitVec.ofNat 64 j <<< 5 + 12296#64 = narrW j 8 := narr_shl5_eq hj 8 (by decide)
  have ej16 : BitVec.ofNat 64 j <<< 5 + 12304#64 = narrW j 16 := narr_shl5_eq hj 16 (by decide)
  have h5 : (5#64).toNat % 64 = 5 := rfl
  have hobl : snpSym0.res.obligs s := by
    simp only [Result.obligs, snpSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, ha1,
      h5, ei0, ei8, ei16, ej0, ej8, ej16]
    and_intros <;>
      first
      | exact narrW_valid hi (by decide) (by decide)
      | exact narrW_valid hj (by decide) (by decide)
      | exact narrW_ne hi hj (by decide) (by decide) (Or.inl hij)
      | exact narrW_ne hj hi (by decide) (by decide) (Or.inl (Ne.symm hij))
      | exact narrW_ne hi hi (by decide) (by decide) (Or.inr (by decide))
      | exact narrW_ne hj hj (by decide) (by decide) (Or.inr (by decide))
  have hst := symRun_reloc snpSym0 snpIndep0 hsub s hpc hobl
  set u := snpSym0.res.st.toState s (snpSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [hu, SymState.toState_pc, snpSym0.res, E.eval]; exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 17))
  have hret := Steps.of_ret hcode 17 rfl u hupc
  have hregs : RegsPreserved swapNarrPairClob s u := SymState.regsPreserved snpPres0 s _
  have hne : ∀ k₁ k₂, k₁ < 32 → k₂ < 32 → narrW i k₁ ≠ narrW j k₂ := fun k₁ k₂ h₁ h₂ =>
    narrW_ne hi hj h₁ h₂ (Or.inl hij)
  have hmem_eval : ∀ a, u.getMem a =
      if a = narrW j 16 then s.getMem (narrW i 16) else
      if a = narrW i 16 then s.getMem (narrW j 16) else
      if a = narrW j 8 then s.getMem (narrW i 8) else
      if a = narrW i 8 then s.getMem (narrW j 8) else
      if a = narrW j 0 then s.getMem (narrW i 0) else
      if a = narrW i 0 then s.getMem (narrW j 0) else s.getMem a := by
    intro a
    rw [hu, SymState.toState_getMem]
    simp only [snpSym0.res, memEval, Addr.eval, E.eval, BinOp.eval, ha0, ha1, h5, ei0, ei8, ei16, ej0, ej8,
      ej16, hne 0 0 (by decide) (by decide), hne 8 8 (by decide) (by decide),
      hne 16 16 (by decide) (by decide), hne 0 8 (by decide) (by decide), hne 8 0 (by decide) (by decide),
      hne 0 16 (by decide) (by decide), hne 16 0 (by decide) (by decide), hne 8 16 (by decide) (by decide),
      hne 16 8 (by decide) (by decide)]
  refine ⟨_, Steps.of_eq (hst.trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · intro k hk
    have nij := fun k₂ (h₂ : k₂ < 32) => hne k k₂ (by omega) h₂
    have nji := fun k₂ (h₂ : k₂ < 32) => (hne k₂ k h₂ (by omega)).symm
    have nii : ∀ k₂, k₂ < 32 → k₂ ≠ k → narrW i k ≠ narrW i k₂ := fun k₂ h₂ hk₂ =>
      narrW_ne hi hi (by omega) h₂ (Or.inr (Ne.symm hk₂))
    have njj : ∀ k₂, k₂ < 32 → k₂ ≠ k → narrW j k ≠ narrW j k₂ := fun k₂ h₂ hk₂ =>
      narrW_ne hj hj (by omega) h₂ (Or.inr (Ne.symm hk₂))
    rcases hk with rfl | rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;> rw [MachineState.getMem_setPC, hmem_eval] <;>
      simp [nij, nji, nii, njj]
  · intro a ha
    obtain ⟨a0i, a0j⟩ := ha 0 (Or.inl rfl)
    obtain ⟨a8i, a8j⟩ := ha 8 (Or.inr (Or.inl rfl))
    obtain ⟨a16i, a16j⟩ := ha 16 (Or.inr (Or.inr rfl))
    rw [MachineState.getMem_setPC, hmem_eval]
    simp [a0i, a0j, a8i, a8j, a16i, a16j]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr

/-! ### 2. `muladd_128_check`: arithmetic -/

theorem mulhu_toNat (a b : Word) : (rv64_mulhu a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  unfold rv64_mulhu
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by norm_num
  have hdiv : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; calc _ < 2 ^ 128 := hprod
      _ = 2 ^ 64 * 2 ^ 64 := by norm_num
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth]
  have ha' : a.toNat < 2 ^ 128 := lt_trans ha (by norm_num)
  have hb' : b.toNat < 2 ^ 128 := lt_trans hb (by norm_num)
  rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hdiv]

/-- The `(a4, a5)` update of `muladd_128_check` is exact when the result fits in `128` bits
    (`a4 = lo(A·P) + pay`, carry `c = [a4 < lo(A·P)]`, `a5 = lo(B·P) + hi(A·P) + c`). -/
theorem muladd_arith (A B P pay : Nat) (hpay : pay < 2 ^ 64)
    (hv : (A + 2 ^ 64 * B) * P + pay < 2 ^ 128) :
    (A * P % 2 ^ 64 + pay) % 2 ^ 64 = ((A + 2 ^ 64 * B) * P + pay) % 2 ^ 64 ∧
    ((B * P % 2 ^ 64 + A * P / 2 ^ 64) % 2 ^ 64 +
        (if (A * P % 2 ^ 64 + pay) % 2 ^ 64 < A * P % 2 ^ 64 then 1 else 0)) % 2 ^ 64 =
      ((A + 2 ^ 64 * B) * P + pay) / 2 ^ 64 := by
  have e : (A + 2 ^ 64 * B) * P = A * P + 2 ^ 64 * (B * P) := by ring
  rw [e] at hv ⊢
  generalize A * P = X at *
  generalize B * P = Y at *
  constructor
  · omega
  · split_ifs <;> omega

/-- `jal ra, off` at word `idx` of a code slice (local copy of `BgsTree.Steps.of_jal_ra_code`, so this file
    does not depend on `BgsTree`). -/
theorem Steps.of_jal_ra_code' {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (next target : Word)
    (hnext : base + BitVec.ofNat 64 (4 * idx) + 4#64 = next)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 off = target)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x1 next).setPC target) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hst := Steps.of_jal_ra hf
  rwa [hpc, hnext, htgt] at hst

/-! ### 3. `muladd_128_check`: blocks -/

theorem mulAdd128CheckCode_len : mulAdd128CheckCode.length = 31 := by decide

private def mcB0 : List (BitVec 32) := (mulAdd128CheckCode.drop 0).take 8
shrincs_block mcS0 := symRun {} mcB0 0x1000#64 20
private def mcB1 : List (BitVec 32) := (mulAdd128CheckCode.drop 9).take 10
shrincs_block mcS1 := symRun {} mcB1 0x1000#64 20
private def mcB2 : List (BitVec 32) := (mulAdd128CheckCode.drop 19).take 2
shrincs_block mcS2 := symRun {} mcB2 0x1000#64 8
private def mcB3 : List (BitVec 32) := (mulAdd128CheckCode.drop 22).take 2
shrincs_block mcS3 := symRun {} mcB3 0x1000#64 8
private def mcB4 : List (BitVec 32) := (mulAdd128CheckCode.drop 24).take 1
shrincs_block mcS4 := symRun {} mcB4 0x1000#64 8
private def mcB5 : List (BitVec 32) := (mulAdd128CheckCode.drop 25).take 5
shrincs_block mcS5 := symRun {} mcB5 0x1000#64 16

private theorem mcI0 : allPcIndep mcB0 = true := rfl
private theorem mcI1 : allPcIndep mcB1 = true := rfl
private theorem mcI2 : allPcIndep mcB2 = true := rfl
private theorem mcI3 : allPcIndep mcB3 = true := rfl
private theorem mcI4 : allPcIndep mcB4 = true := rfl
private theorem mcI5 : allPcIndep mcB5 = true := rfl
private theorem mcP0 : regFilePreserved [.x2, .x8, .x9, .x18] mcS0.res.st.regs = true := rfl
private theorem mcP1 : regFilePreserved [.x5, .x6, .x7, .x14, .x15, .x28, .x29] mcS1.res.st.regs = true := rfl
private theorem mcP2 : regFilePreserved [.x10, .x16] mcS2.res.st.regs = true := rfl
private theorem mcP3 : regFilePreserved [.x10] mcS3.res.st.regs = true := rfl
private theorem mcP4 : regFilePreserved [.x10] mcS4.res.st.regs = true := rfl
private theorem mcP5 : regFilePreserved [.x1, .x2, .x8, .x9, .x18] mcS5.res.st.regs = true := rfl
private theorem mcM1 : mcS1.res.st.mem = [] := rfl
private theorem mcM2 : mcS2.res.st.mem = [] := rfl
private theorem mcM3 : mcS3.res.st.mem = [] := rfl
private theorem mcM4 : mcS4.res.st.mem = [] := rfl
private theorem mcM5 : mcS5.res.st.mem = [] := rfl

private abbrev MC : Word := AutoLayout.VR_PC_muladd_128_check

private theorem mcSub (i len : Nat) (h : i + len ≤ 31) :
    CodeAt verifyImage (MC + BitVec.ofNat 64 (4 * i)) ((mulAdd128CheckCode.drop i).take len) :=
  CodeAt.sub codeAt_mulAdd128Check_verify i len (by rw [mulAdd128CheckCode_len]; exact h)

private theorem mcCallRsn : ∀ s : MachineState, s.pc = MC + BitVec.ofNat 64 (4 * 8) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (MC + BitVec.ofNat 64 (4 * 9))).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code' codeAt_mulAdd128Check_verify 8 0x9d5ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem mcCallWsn : ∀ s : MachineState, s.pc = MC + BitVec.ofNat 64 (4 * 21) →
    Steps verifyImage s 1 1
      ((s.setReg .x1 (MC + BitVec.ofNat 64 (4 * 22))).setPC AutoLayout.VR_PC_write_sig_node) :=
  Steps.of_jal_ra_code' codeAt_mulAdd128Check_verify 21 0x985ff0ef#32 _ rfl rfl _ _ rfl (by decide)


/-! ### 4. `muladd_128_check`: prologue / epilogue -/

private theorem spc_toNat {sp : Word} (hlo : 32 ≤ sp.toNat) (c : Nat) (hc1 : 2 ^ 64 - 32 ≤ c)
    (hc2 : c < 2 ^ 64) : (sp + BitVec.ofNat 64 c).toNat = sp.toNat + c - 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2]
  have := sp.isLt
  omega

private theorem spc_valid {sp : Word} (hal : sp.toNat % 8 = 0) (hlo : 32 ≤ sp.toNat)
    (hhi : sp.toNat ≤ MEMORY_BYTES) (c : Nat) (hc1 : 2 ^ 64 - 32 ≤ c) (hc2 : c < 2 ^ 64)
    (hc8 : c % 8 = 0) : accessValid (sp + BitVec.ofNat 64 c) 8 = true :=
  accessValid_of_nat _ 8 (by rw [spc_toNat hlo c hc1 hc2]; omega) (by rw [spc_toNat hlo c hc1 hc2]; omega)

private theorem spc_ne {sp : Word} (hlo : 32 ≤ sp.toNat) {c₁ c₂ : Nat} (h₁ : 2 ^ 64 - 32 ≤ c₁)
    (h₁' : c₁ < 2 ^ 64) (h₂ : 2 ^ 64 - 32 ≤ c₂) (h₂' : c₂ < 2 ^ 64) (hne : c₁ ≠ c₂) :
    sp + BitVec.ofNat 64 c₁ ≠ sp + BitVec.ofNat 64 c₂ := by
  intro h; have := congrArg BitVec.toNat h
  rw [spc_toNat hlo c₁ h₁ h₁', spc_toNat hlo c₂ h₂ h₂'] at this; omega

/-- Frame of `muladd_128_check`: `[sp - 32, sp)` holds `ra, s0, s1, s2`. -/
def mcFrame (sp : Word) : List (Nat × Nat) := [(sp.toNat - 32, sp.toNat)]

private theorem mc_phase0 (s : MachineState) (hpc : s.pc = MC)
    (hal : (s.getReg .x2).toNat % 8 = 0) (hlo : 32 ≤ (s.getReg .x2).toNat)
    (hhi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps verifyImage s mcS0.res.steps mcS0.res.cycles t ∧
      t.pc = MC + BitVec.ofNat 64 (4 * 8) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffe0#64 ∧
      t.getReg .x8 = s.getReg .x10 ∧ t.getReg .x9 = s.getReg .x11 ∧ t.getReg .x18 = s.getReg .x12 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffe0#64) = s.getReg .x1 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffe8#64) = s.getReg .x8 ∧
      t.getMem (s.getReg .x2 + 0xfffffffffffffff0#64) = s.getReg .x9 ∧
      t.getMem (s.getReg .x2 + 0xfffffffffffffff8#64) = s.getReg .x18 ∧
      RegsPreserved [.x2, .x8, .x9, .x18] s t ∧
      MemEqOutside (mcFrame (s.getReg .x2)) s t := by
  have hsub : CodeAt verifyImage MC mcB0 := by simpa [mcB0] using mcSub 0 8 (by decide)
  have hobl : mcS0.res.obligs s := by
    simp only [Result.obligs, mcS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    and_intros <;> exact spc_valid hal hlo hhi _ (by norm_num) (by norm_num) (by norm_num)
  have hst := symRun_reloc mcS0 mcI0 hsub s hpc hobl
  set u := mcS0.res.st.toState s (mcS0.res.pc.eval s + (MC - 0x1000#64)) with hu
  have sp := s.getReg .x2
  have n08 := spc_ne (sp := s.getReg .x2) hlo (c₁ := 0xffffffffffffffe0) (c₂ := 0xffffffffffffffe8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n016 := spc_ne (sp := s.getReg .x2) hlo (c₁ := 0xffffffffffffffe0) (c₂ := 0xfffffffffffffff0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n024 := spc_ne (sp := s.getReg .x2) hlo (c₁ := 0xffffffffffffffe0) (c₂ := 0xfffffffffffffff8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n816 := spc_ne (sp := s.getReg .x2) hlo (c₁ := 0xffffffffffffffe8) (c₂ := 0xfffffffffffffff0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n824 := spc_ne (sp := s.getReg .x2) hlo (c₁ := 0xffffffffffffffe8) (c₂ := 0xfffffffffffffff8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n1624 := spc_ne (sp := s.getReg .x2) hlo (c₁ := 0xfffffffffffffff0) (c₂ := 0xfffffffffffffff8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmem : ∀ a, u.getMem a = memEval s mcS0.res.st.mem a := fun a => by
    rw [hu, SymState.toState_getMem]
  have hmo : MemEqOutside (mcFrame (s.getReg .x2)) s u := by
    intro a ha
    have h := ha _ (List.mem_singleton_self _)
    simp only at h
    have hne : ∀ c : Nat, 2 ^ 64 - 32 ≤ c → c < 2 ^ 64 → a ≠ s.getReg .x2 + BitVec.ofNat 64 c := by
      intro c h1 h2 heq; rw [heq, spc_toNat hlo c h1 h2] at h; omega
    rw [hmem]
    simp only [mcS0.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hne 0xffffffffffffffe0 (by norm_num) (by norm_num), hne 0xffffffffffffffe8 (by norm_num) (by norm_num),
      hne 0xfffffffffffffff0 (by norm_num) (by norm_num), hne 0xfffffffffffffff8 (by norm_num) (by norm_num),
      ↓reduceIte]
  refine ⟨u, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved mcP0 s _, hmo⟩
  · simp only [hu, SymState.toState_pc, mcS0.res, E.eval]; decide
  all_goals first
    | (simp only [hu, SymState.toState_getReg, mcS0.res, RegFile.get, E.eval, BinOp.eval]; done)
    | skip
  all_goals first
    | (rw [hmem]; simp only [mcS0.res, memEval, Addr.eval, E.eval, BinOp.eval, n08, n016, n024, n816, n824,
        n1624, Ne.symm n08, Ne.symm n016, Ne.symm n024, Ne.symm n816, Ne.symm n824, Ne.symm n1624,
        ↓reduceIte]; done)
    | skip

private theorem fk_toNat {F : Word} (hF : F.toNat + 32 ≤ MEMORY_BYTES) (k : Nat) (hk : k ≤ 24) :
    (F + BitVec.ofNat 64 k).toNat = F.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold MEMORY_BYTES at hF
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; exact Nat.mod_eq_of_lt (by omega)

private theorem mc_phase5 (u : MachineState) (hpc : u.pc = MC + BitVec.ofNat 64 (4 * 25))
    (hal : (u.getReg .x2).toNat % 8 = 0) (hF : (u.getReg .x2).toNat + 32 ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps verifyImage u (mcS5.res.steps + 1) (mcS5.res.cycles + 1) t ∧
      t.pc = u.getMem (u.getReg .x2) &&& ~~~1#64 ∧
      t.getReg .x1 = u.getMem (u.getReg .x2) ∧
      t.getReg .x8 = u.getMem (u.getReg .x2 + 8#64) ∧
      t.getReg .x9 = u.getMem (u.getReg .x2 + 16#64) ∧
      t.getReg .x18 = u.getMem (u.getReg .x2 + 24#64) ∧
      t.getReg .x2 = u.getReg .x2 + 32#64 ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18] u t ∧
      (∀ a, t.getMem a = u.getMem a) := by
  have hsub : CodeAt verifyImage (MC + BitVec.ofNat 64 (4 * 25)) mcB5 := by
    simpa [mcB5] using mcSub 25 5 (by decide)
  have hv : ∀ k, k ≤ 24 → k % 8 = 0 → accessValid (u.getReg .x2 + BitVec.ofNat 64 k) 8 = true :=
    fun k hk hk8 => accessValid_of_nat _ 8 (by rw [fk_toNat hF k hk]; omega) (by rw [fk_toNat hF k hk]; omega)
  have hobl : mcS5.res.obligs u := by
    simp only [Result.obligs, mcS5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    and_intros
    all_goals first
      | exact hv 0 (by decide) (by decide)
      | exact hv 8 (by decide) (by decide)
      | exact hv 16 (by decide) (by decide)
      | exact hv 24 (by decide) (by decide)
      | (simpa using hv 0 (by decide) (by decide))
  have hst := symRun_reloc mcS5 mcI5 hsub u hpc hobl
  set v := mcS5.res.st.toState u (mcS5.res.pc.eval u + (MC + BitVec.ofNat 64 (4 * 25) - 0x1000#64)) with hv'
  have hvpc : v.pc = MC + BitVec.ofNat 64 (4 * 25) + BitVec.ofNat 64 (4 * 5) := by
    simp only [hv', SymState.toState_pc, mcS5.res, E.eval]
    exact bv_reloc_pc0 (MC + BitVec.ofNat 64 (4 * 25)) (BitVec.ofNat 64 (4 * 5))
  have hret := Steps.of_ret codeAt_mulAdd128Check_verify 30 rfl v (by rw [hvpc, BitVec.add_assoc]; rfl)
  have hregs : RegsPreserved [.x1, .x2, .x8, .x9, .x18] u v := SymState.regsPreserved mcP5 u _
  have hreg : ∀ r, v.getReg r = (mcS5.res.st.regs.get r).eval u := fun r => by
    rw [hv', SymState.toState_getReg]
  have hx1 : v.getReg .x1 = u.getMem (u.getReg .x2) := by
    simp only [hreg, mcS5.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, Addr.eval, LoadKind.fromWord]
  refine ⟨_, hst.trans hret, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show v.getReg .x1 &&& ~~~1#64 = _; rw [hx1]
  · rw [MachineState.getReg_setPC, hx1]
  all_goals first
    | (simp only [MachineState.getReg_setPC, MachineState.getMem_setPC, hreg, mcS5.res, RegFile.get, E.eval,
        BinOp.eval, UnOp.eval, Addr.eval, LoadKind.fromWord]; done)
    | skip
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil mcM5 u _ a

private theorem ite_decide_toNat (P : Prop) [Decidable P] :
    (if decide P = true then (1 : Word) else (0 : Word)).toNat = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

private theorem mc_phase1 (u : MachineState) (hpc : u.pc = MC + BitVec.ofNat 64 (4 * 9)) :
    ∃ t : MachineState,
      Steps verifyImage u mcS1.res.steps mcS1.res.cycles t ∧
      (t.getReg .x14).toNat = ((u.getReg .x14).toNat * (u.getReg .x9).toNat % 2 ^ 64 +
        (u.getReg .x18).toNat) % 2 ^ 64 ∧
      (t.getReg .x15).toNat =
        (((u.getReg .x15).toNat * (u.getReg .x9).toNat % 2 ^ 64 +
            (u.getReg .x14).toNat * (u.getReg .x9).toNat / 2 ^ 64) % 2 ^ 64 +
          (if ((u.getReg .x14).toNat * (u.getReg .x9).toNat % 2 ^ 64 + (u.getReg .x18).toNat) % 2 ^ 64 <
              (u.getReg .x14).toNat * (u.getReg .x9).toNat % 2 ^ 64 then 1 else 0)) % 2 ^ 64 ∧
      t.pc = (if BitVec.ult (t.getReg .x15) 9655717601082343424#64 then MC + BitVec.ofNat 64 (4 * 19)
        else MC + BitVec.ofNat 64 (4 * 24)) ∧
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x28, .x29] u t ∧
      (∀ a, t.getMem a = u.getMem a) := by
  have hsub : CodeAt verifyImage (MC + BitVec.ofNat 64 (4 * 9)) mcB1 := by
    simpa [mcB1] using mcSub 9 10 (by decide)
  have hst := symRun_reloc mcS1 mcI1 hsub u hpc trivial
  set v := mcS1.res.st.toState u (mcS1.res.pc.eval u + (MC + BitVec.ofNat 64 (4 * 9) - 0x1000#64)) with hv'
  have hreg : ∀ r, v.getReg r = (mcS1.res.st.regs.get r).eval u := fun r => by
    rw [hv', SymState.toState_getReg]
  refine ⟨v, hst, ?_, ?_, ?_, SymState.regsPreserved mcP1 u _, SymState.memEq_of_nil mcM1 u _⟩
  · simp only [hreg, mcS1.res, RegFile.get, E.eval, BinOp.eval, BitVec.toNat_add, BitVec.toNat_mul]
  · simp only [hreg, mcS1.res, RegFile.get, E.eval, BinOp.eval, BitVec.toNat_add, BitVec.toNat_mul,
      mulhu_toNat, BitVec.ult]
    by_cases h : ((u.getReg .x14).toNat * (u.getReg .x9).toNat % 2 ^ 64 + (u.getReg .x18).toNat) % 2 ^ 64 <
        (u.getReg .x14).toNat * (u.getReg .x9).toNat % 2 ^ 64 <;>
      simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> rfl
  · rw [hreg .x15]
    simp only [hv', SymState.toState_pc, mcS1.res, E.eval, CmpOp.eval, RegFile.get]
    by_cases hb : (BinOp.add.eval
        (BinOp.add.eval (BinOp.mul.eval (u.getReg .x15) (u.getReg .x9))
          (BinOp.mulhu.eval (u.getReg .x14) (u.getReg .x9)))
        (BinOp.sltu.eval (BinOp.add.eval (BinOp.mul.eval (u.getReg .x14) (u.getReg .x9)) (u.getReg .x18))
          (BinOp.mul.eval (u.getReg .x14) (u.getReg .x9)))).ult 9655717601082343424#64 = true
    · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; bv_omega
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; bv_omega

private theorem mc_phase2 (u : MachineState) (hpc : u.pc = MC + BitVec.ofNat 64 (4 * 19)) :
    ∃ t : MachineState,
      Steps verifyImage u mcS2.res.steps mcS2.res.cycles t ∧
      t.pc = MC + BitVec.ofNat 64 (4 * 21) ∧
      t.getReg .x16 = 0#64 ∧ t.getReg .x10 = u.getReg .x8 ∧
      RegsPreserved [.x10, .x16] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hsub : CodeAt verifyImage (MC + BitVec.ofNat 64 (4 * 19)) mcB2 := by
    simpa [mcB2] using mcSub 19 2 (by decide)
  have hst := symRun_reloc mcS2 mcI2 hsub u hpc trivial
  set v := mcS2.res.st.toState u (mcS2.res.pc.eval u + (MC + BitVec.ofNat 64 (4 * 19) - 0x1000#64)) with hv'
  have hreg : ∀ r, v.getReg r = (mcS2.res.st.regs.get r).eval u := fun r => by
    rw [hv', SymState.toState_getReg]
  refine ⟨v, hst, ?_, ?_, ?_, SymState.regsPreserved mcP2 u _, SymState.memEq_of_nil mcM2 u _⟩
  · simp only [hv', SymState.toState_pc, mcS2.res, E.eval]; bv_omega
  · simp only [hreg, mcS2.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [hreg, mcS2.res, RegFile.get, E.eval, BinOp.eval]

private theorem mc_phase3 (u : MachineState) (hpc : u.pc = MC + BitVec.ofNat 64 (4 * 22)) :
    ∃ t : MachineState,
      Steps verifyImage u mcS3.res.steps mcS3.res.cycles t ∧
      t.pc = MC + BitVec.ofNat 64 (4 * 25) ∧ t.getReg .x10 = 1#64 ∧
      RegsPreserved [.x10] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hsub : CodeAt verifyImage (MC + BitVec.ofNat 64 (4 * 22)) mcB3 := by
    simpa [mcB3] using mcSub 22 2 (by decide)
  have hst := symRun_reloc mcS3 mcI3 hsub u hpc trivial
  set v := mcS3.res.st.toState u (mcS3.res.pc.eval u + (MC + BitVec.ofNat 64 (4 * 22) - 0x1000#64)) with hv'
  have hreg : ∀ r, v.getReg r = (mcS3.res.st.regs.get r).eval u := fun r => by
    rw [hv', SymState.toState_getReg]
  refine ⟨v, hst, ?_, ?_, SymState.regsPreserved mcP3 u _, SymState.memEq_of_nil mcM3 u _⟩
  · simp only [hv', SymState.toState_pc, mcS3.res, E.eval]; bv_omega
  · simp only [hreg, mcS3.res, RegFile.get, E.eval, BinOp.eval]

private theorem mc_phase4 (u : MachineState) (hpc : u.pc = MC + BitVec.ofNat 64 (4 * 24)) :
    ∃ t : MachineState,
      Steps verifyImage u mcS4.res.steps mcS4.res.cycles t ∧
      t.pc = MC + BitVec.ofNat 64 (4 * 25) ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hsub : CodeAt verifyImage (MC + BitVec.ofNat 64 (4 * 24)) mcB4 := by
    simpa [mcB4] using mcSub 24 1 (by decide)
  have hst := symRun_reloc mcS4 mcI4 hsub u hpc trivial
  set v := mcS4.res.st.toState u (mcS4.res.pc.eval u + (MC + BitVec.ofNat 64 (4 * 24) - 0x1000#64)) with hv'
  have hreg : ∀ r, v.getReg r = (mcS4.res.st.regs.get r).eval u := fun r => by
    rw [hv', SymState.toState_getReg]
  refine ⟨v, hst, ?_, ?_, SymState.regsPreserved mcP4 u _, SymState.memEq_of_nil mcM4 u _⟩
  · simp only [hv', SymState.toState_pc, mcS4.res, E.eval]; bv_omega
  · simp only [hreg, mcS4.res, RegFile.get, E.eval, BinOp.eval]

/-! ### 5. `muladd_128_check`: specification -/

private theorem nodeHiBit_of_lt {x : Node} (h : x.toNat < 2 ^ 128) : nodeHiBit x = 0 := by
  unfold nodeHiBit nodeHi
  rw [BitVec.getLsbD, Nat.testBit_lt_two_pow h]; rfl

/-- Registers clobbered by `muladd_128_check`. -/
def mulAddClob : List Reg := [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x28, .x29]

/-- Memory a `muladd_128_check` run may change: `NARR[idx]` words 0..2 and the 32-byte frame. -/
def mcRanges (s : MachineState) (idx : Nat) : List (Nat × Nat) :=
  [(0x3000 + 32 * idx, 0x3000 + 32 * idx + 24), ((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat)]

/-- Invariant between the prologue and the epilogue of `muladd_128_check`. -/
private def MInv (s w : MachineState) (idx P pay : Nat) : Prop :=
  w.getReg .x2 = s.getReg .x2 + 0xffffffffffffffe0#64 ∧
  w.getReg .x8 = BitVec.ofNat 64 idx ∧ w.getReg .x9 = BitVec.ofNat 64 P ∧
  w.getReg .x18 = BitVec.ofNat 64 pay ∧
  w.getMem (s.getReg .x2 + 0xffffffffffffffe0#64) = s.getReg .x1 ∧
  w.getMem (s.getReg .x2 + 0xffffffffffffffe8#64) = s.getReg .x8 ∧
  w.getMem (s.getReg .x2 + 0xfffffffffffffff0#64) = s.getReg .x9 ∧
  w.getMem (s.getReg .x2 + 0xfffffffffffffff8#64) = s.getReg .x18 ∧
  RegsPreserved (.x1 :: .x2 :: .x8 :: .x9 :: .x18 :: mulAddClob) s w ∧
  MemEqOutside (mcRanges s idx) s w

private theorem MInv.step {s u w : MachineState} {idx P pay : Nat} {c : List Reg}
    (hidx : idx < 181) (hlo : 0x6000 ≤ (s.getReg .x2).toNat)
    (h : MInv s u idx P pay) (hr : RegsPreserved c u w) (hc : ∀ r ∈ c, r ∈ Reg.x1 :: mulAddClob)
    (hm : ∀ a : Word, (a.toNat < 0x3000 + 32 * idx ∨ 0x3000 + 32 * idx + 24 ≤ a.toNat) →
      w.getMem a = u.getMem a) :
    MInv s w idx P pay := by
  obtain ⟨h2, h8, h9, h18, f0, f8, f16, f24, hR, hM⟩ := h
  have hfr : ∀ c : Nat, 2 ^ 64 - 32 ≤ c → c < 2 ^ 64 →
      w.getMem (s.getReg .x2 + BitVec.ofNat 64 c) = u.getMem (s.getReg .x2 + BitVec.ofNat 64 c) :=
    fun c h1 h2 => hm _ (by right; rw [spc_toNat (by omega) c h1 h2]; omega)
  have hn : ∀ r, r ∉ Reg.x1 :: mulAddClob → w.getReg r = u.getReg r :=
    fun r hr' => hr r (fun hm' => hr' (hc r hm'))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn .x2 (by decide), h2]
  · rw [hn .x8 (by decide), h8]
  · rw [hn .x9 (by decide), h9]
  · rw [hn .x18 (by decide), h18]
  · rw [← f0]; exact hfr 0xffffffffffffffe0 (by norm_num) (by norm_num)
  · rw [← f8]; exact hfr 0xffffffffffffffe8 (by norm_num) (by norm_num)
  · rw [← f16]; exact hfr 0xfffffffffffffff0 (by norm_num) (by norm_num)
  · rw [← f24]; exact hfr 0xfffffffffffffff8 (by norm_num) (by norm_num)
  · intro r hr'
    rw [hn r (fun hm' => hr' ?_), hR r hr']
    rcases List.mem_cons.mp hm' with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
  · intro a ha
    rw [hm a (ha _ List.mem_cons_self)]; exact hM a ha

private theorem jal_regs (u : MachineState) (v p : Word) :
    RegsPreserved [.x1] u ((u.setReg .x1 v).setPC p) := fun r hr => by
  rw [MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne u .x1 r v (fun h => hr (h ▸ List.mem_singleton_self _))]

private theorem narrAt_congr {u w : MachineState} {j : Nat} {nd : Node}
    (h : ∀ a, w.getMem a = u.getMem a) (hn : NarrAt u j nd) : NarrAt w j nd :=
  ⟨(h _).trans hn.1, (h _).trans hn.2.1, (h _).trans hn.2.2⟩

private theorem narrAt_of_meo {s t : MachineState} {idx j : Nat} {nd : Node}
    (hj : j < N_NARR) (hne : j ≠ idx) (hlo : 0x6000 ≤ (s.getReg .x2).toNat)
    (h : MemEqOutside (mcRanges s idx) s t) (hn : NarrAt s j nd) : NarrAt t j nd := by
  have hj' : j < 181 := hj
  have hk : ∀ k, k ≤ 16 → t.getMem (narrW j k) = s.getMem (narrW j k) := fun k hk => h _ (by
    intro rng hrng
    simp only [mcRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;> rw [narrW_toNat hj (by omega)] <;> omega)
  exact ⟨(hk 0 (by decide)).trans hn.1, (hk 8 (by decide)).trans hn.2.1, (hk 16 (by decide)).trans hn.2.2⟩

/-- `muladd_128_check` (`NARR[a0] ← NARR[a0]·a1 + a2`, accept iff below `MERKLE_RADIX`). -/
theorem mulAdd128Check_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_muladd_128_check)
    (idx : Nat) (hidx : idx < N_NARR) (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx)
    (P pay : Nat) (hP : P < 2 ^ 64) (hpay : pay < 2 ^ 64)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 P) (ha2 : s.getReg .x12 = BitVec.ofNat 64 pay)
    (nd : Node) (hnd : NarrAt s idx nd) (hnd128 : nd.toNat < 2 ^ 128)
    (hv : nd.toNat * P + pay < 2 ^ 128)
    (hal : (s.getReg .x2).toNat % 8 = 0) (hlo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hhi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ (t : MachineState) (k c : Nat),
      Steps verifyImage s k c t ∧ k ≤ 44 ∧ c ≤ 44 + 4 * 64 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if nd.toNat * P + pay < MERKLE_RADIX then 1#64 else 0#64) ∧
      (nd.toNat * P + pay < MERKLE_RADIX → NarrAt t idx (BitVec.ofNat 129 (nd.toNat * P + pay))) ∧
      (∀ j nd', j < N_NARR → j ≠ idx → NarrAt s j nd' → NarrAt t j nd') ∧
      MemEqOutside [(0x3000 + 32 * idx, 0x3000 + 32 * idx + 24),
        ((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat)] s t ∧
      RegsPreserved mulAddClob s t := by
  have hidx' : idx < 181 := hidx
  -- phase 0: prologue
  obtain ⟨s1, hst0, hpc1, h1sp, h1s0, h1s1, h1s2, m1ra, m1s0, m1s1, m1s2, hr1, hm1⟩ :=
    mc_phase0 s hpc hal (by omega) hhi
  -- jal read_sig_node
  have hst1 := mcCallRsn s1 hpc1
  set s2 := (s1.setReg .x1 (MC + BitVec.ofNat 64 (4 * 9))).setPC AutoLayout.VR_PC_read_sig_node with hs2
  have hnd2 : NarrAt s2 idx nd := by
    have hk : ∀ k, k < 32 → s1.getMem (narrW idx k) = s.getMem (narrW idx k) := fun k hk => by
      apply hm1; intro rng hrng
      simp only [mcFrame, List.mem_singleton] at hrng; subst hrng
      rw [narrW_toNat hidx hk]; left; omega
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg]
    · rw [hk 0 (by decide)]; exact hnd.1
    · rw [hk 8 (by decide)]; exact hnd.2.1
    · rw [hk 16 (by decide)]; exact hnd.2.2
  have h2a0 : s2.getReg .x10 = BitVec.ofNat 64 idx := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide),
      hr1 .x10 (by decide), ha0]
  obtain ⟨s3, hst2, hpc3, r14, r15, r16, hm3, hr3⟩ :=
    readSigNode_narr codeAt_readSigNode_verify s2 rfl idx hidx h2a0 nd hnd2
  have hpc3' : s3.pc = MC + BitVec.ofNat 64 (4 * 9) := by
    rw [hpc3, hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; rfl
  -- invariant through the call
  have I1 : MInv s s1 idx P pay := by
    refine ⟨h1sp, h1s0.trans ha0, h1s1.trans ha1, h1s2.trans ha2, m1ra, m1s0, m1s1, m1s2,
      hr1.mono (by decide), fun a ha => hm1 a (fun rng hrng => ?_)⟩
    simp only [mcFrame, List.mem_singleton] at hrng; subst hrng
    exact ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have I2 : MInv s s2 idx P pay := I1.step hidx' hlo (jal_regs s1 _ _) (by decide)
    (fun a _ => by rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg])
  have I3 : MInv s s3 idx P pay := I2.step hidx' hlo hr3 (by decide) (fun a _ => hm3 a)
  -- phase 1: arithmetic
  obtain ⟨s4, hst3, h4x14, h4x15, hpc4, hr4, hm4⟩ := mc_phase1 s3 hpc3'
  have I4 : MInv s s4 idx P pay := I3.step hidx' hlo hr4 (by decide) (fun a _ => hm4 a)
  have hPn : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hP
  have hpayn : (BitVec.ofNat 64 pay).toNat = pay := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hpay
  have hndAB : nd.toNat = nd.toNat % 2 ^ 64 + 2 ^ 64 * (nd.toNat / 2 ^ 64) := by omega
  have h3x14 : (s3.getReg .x14).toNat = nd.toNat % 2 ^ 64 := by rw [r14, nodeLo0_toNat]
  have h3x15 : (s3.getReg .x15).toNat = nd.toNat / 2 ^ 64 := by rw [r15, nodeLo1_toNat]; omega
  have h3x9 : (s3.getReg .x9).toNat = P := by rw [I3.2.2.1, hPn]
  have h3x18 : (s3.getReg .x18).toNat = pay := by rw [I3.2.2.2.1, hpayn]
  rw [h3x14, h3x9, h3x18] at h4x14
  rw [h3x14, h3x15, h3x9, h3x18] at h4x15
  obtain ⟨ar1, ar2⟩ := muladd_arith (nd.toNat % 2 ^ 64) (nd.toNat / 2 ^ 64) P pay hpay
    (by rw [← hndAB]; exact hv)
  rw [ar1, ← hndAB] at h4x14
  rw [ar2, ← hndAB] at h4x15
  -- common epilogue
  have hdone : ∀ (u : MachineState) (ku cu : Nat), Steps verifyImage s ku cu u →
      u.pc = MC + BitVec.ofNat 64 (4 * 25) → MInv s u idx P pay →
      ∃ t, Steps verifyImage s (ku + (mcS5.res.steps + 1)) (cu + (mcS5.res.cycles + 1)) t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = u.getReg .x10 ∧
        (∀ a, t.getMem a = u.getMem a) ∧ MemEqOutside (mcRanges s idx) s t ∧
        RegsPreserved mulAddClob s t := by
    intro u ku cu hsu hpcu Iu
    obtain ⟨u2, -, -, -, f0, f8, f16, f24, hR, hM⟩ := Iu
    have hu2n : (u.getReg .x2).toNat = (s.getReg .x2).toNat - 32 := by
      rw [u2, spc_toNat (by omega) _ (by norm_num) (by norm_num)]; omega
    obtain ⟨t, hst5, tpc, t1, t8, t9, t18, t2, tR, tM⟩ :=
      mc_phase5 u hpcu (by rw [hu2n]; omega) (by rw [hu2n]; omega)
    have e8 : u.getReg .x2 + 8#64 = s.getReg .x2 + 0xffffffffffffffe8#64 := by rw [u2]; bv_omega
    have e16 : u.getReg .x2 + 16#64 = s.getReg .x2 + 0xfffffffffffffff0#64 := by rw [u2]; bv_omega
    have e24 : u.getReg .x2 + 24#64 = s.getReg .x2 + 0xfffffffffffffff8#64 := by rw [u2]; bv_omega
    refine ⟨t, hsu.trans hst5, ?_, tR .x10 (by decide), tM, fun a ha => (tM a).trans (hM a ha), ?_⟩
    · rw [tpc, u2, f0]
    · intro r hr
      by_cases q1 : r = .x1
      · subst q1; rw [t1, u2, f0]
      by_cases q2 : r = .x2
      · subst q2; rw [t2, u2]; bv_omega
      by_cases q8 : r = .x8
      · subst q8; rw [t8, e8, f8]
      by_cases q9 : r = .x9
      · subst q9; rw [t9, e16, f16]
      by_cases q18 : r = .x18
      · subst q18; rw [t18, e24, f24]
      rw [tR r (by simp [q1, q2, q8, q9, q18]),
        hR r (by simp only [List.mem_cons, not_or]; exact ⟨q1, q2, q8, q9, q18, hr⟩)]
  have hothers : ∀ t, MemEqOutside (mcRanges s idx) s t →
      ∀ j nd', j < N_NARR → j ≠ idx → NarrAt s j nd' → NarrAt t j nd' :=
    fun t ht j nd' hj hne hn => narrAt_of_meo hj hne hlo ht hn
  by_cases hm : nd.toNat * P + pay < MERKLE_RADIX
  · -- accept: write the node back, return 1
    have hult : (s4.getReg .x15).ult 9655717601082343424#64 = true := by
      unfold MERKLE_RADIX at hm
      simp only [BitVec.ult, decide_eq_true_eq, h4x15, BitVec.toNat_ofNat]; omega
    simp only [hult, ↓reduceIte] at hpc4
    obtain ⟨s5, hst4, hpc5, r5x16, r5x10, hr5, hm5⟩ := mc_phase2 s4 hpc4
    have I5 := I4.step hidx' hlo hr5 (by decide) (fun a _ => hm5 a)
    have hst5 := mcCallWsn s5 hpc5
    set s6 := (s5.setReg .x1 (MC + BitVec.ofNat 64 (4 * 22))).setPC AutoLayout.VR_PC_write_sig_node
      with hs6
    have I6 : MInv s s6 idx P pay := I5.step hidx' hlo (jal_regs s5 _ _) (by decide)
      (fun a _ => by simp only [hs6, MachineState.getMem_setPC, MachineState.getMem_setReg])
    have hnvn : (BitVec.ofNat 129 (nd.toNat * P + pay)).toNat = nd.toNat * P + pay := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have g6 : ∀ r, Reg.x1 ≠ r → s6.getReg r = s5.getReg r := fun r hr => by
      rw [hs6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s5 .x1 r _ hr]
    have w10 : s6.getReg .x10 = BitVec.ofNat 64 idx := by rw [g6 _ (by decide), r5x10, I4.2.1]
    have w14 : s6.getReg .x14 = nodeLo0 (BitVec.ofNat 129 (nd.toNat * P + pay)) := by
      apply BitVec.eq_of_toNat_eq
      rw [g6 _ (by decide), hr5 _ (by decide), h4x14, nodeLo0_toNat, hnvn]
    have w15 : s6.getReg .x15 = nodeLo1 (BitVec.ofNat 129 (nd.toNat * P + pay)) := by
      apply BitVec.eq_of_toNat_eq
      rw [g6 _ (by decide), hr5 _ (by decide), h4x15, nodeLo1_toNat, hnvn]; omega
    have w16 : s6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (BitVec.ofNat 129 (nd.toNat * P + pay))) := by
      rw [g6 _ (by decide), r5x16, nodeHiBit_of_lt (by rw [hnvn]; exact hv)]
    obtain ⟨s7, hst6, hpc7, hn7, -, hm7, hr7⟩ :=
      writeSigNode_narr codeAt_writeSigNode_verify s6 rfl idx hidx w10 _ w14 w15 w16
    have hpc7' : s7.pc = MC + BitVec.ofNat 64 (4 * 22) := by
      rw [hpc7, hs6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; rfl
    have I7 := I6.step hidx' hlo hr7 (by decide) hm7
    obtain ⟨s8, hst7, hpc8, r8x10, hr8, hm8⟩ := mc_phase3 s7 hpc7'
    have I8 := I7.step hidx' hlo hr8 (by decide) (fun a _ => hm8 a)
    obtain ⟨t, hstt, tpc, t10, tM, tMO, tR⟩ := hdone s8 _ _
      (hst0.trans (hst1.trans (hst2.trans (hst3.trans (hst4.trans (hst5.trans (hst6.trans hst7)))))))
      hpc8 I8
    refine ⟨t, _, _, hstt, by decide, by decide, tpc, by rw [t10, r8x10, if_pos hm],
      fun _ => narrAt_congr (fun a => (tM a).trans (hm8 a)) hn7, hothers t tMO, tMO, tR⟩
  · -- reject: return 0
    have hult : (s4.getReg .x15).ult 9655717601082343424#64 = false := by
      unfold MERKLE_RADIX at hm
      simp only [BitVec.ult, decide_eq_false_iff_not, h4x15, BitVec.toNat_ofNat]; omega
    simp only [hult, Bool.false_eq_true, ↓reduceIte] at hpc4
    obtain ⟨s8, hst4, hpc8, r8x10, hr8, hm8⟩ := mc_phase4 s4 hpc4
    have I8 := I4.step hidx' hlo hr8 (by decide) (fun a _ => hm8 a)
    obtain ⟨t, hstt, tpc, t10, tM, tMO, tR⟩ := hdone s8 _ _
      (hst0.trans (hst1.trans (hst2.trans (hst3.trans hst4)))) hpc8 I8
    refine ⟨t, _, _, hstt, by decide, by decide, tpc, by rw [t10, r8x10, if_neg hm],
      fun h => absurd h hm, hothers t tMO, tMO, tR⟩

/-! ### 6. `swap_carried_narr` -/

theorem swapCarriedNarrCode_len : swapCarriedNarrCode.length = 20 := by decide

/-- Exchange `p` and `q`, fix everything else. -/
def swapPair (p q i : Nat) : Nat := if i = p then q else if i = q then p else i

/-- The `NARR` slot `swap_carried_narr` moves into slot `i`: the five pairs
    `144↔176, 153↔177, 162↔178, 172↔179, 173↔180`. -/
def carryNarrSwap (i : Nat) : Nat :=
  swapPair 144 176 (swapPair 153 177 (swapPair 162 178 (swapPair 172 179 (swapPair 173 180 i))))

private def scB0 : List (BitVec 32) := (swapCarriedNarrCode.drop 0).take 4
shrincs_block scS0 := symRun {} scB0 0x1000#64 8
private def scB1 : List (BitVec 32) := (swapCarriedNarrCode.drop 5).take 2
shrincs_block scS1 := symRun {} scB1 0x1000#64 8
private def scB2 : List (BitVec 32) := (swapCarriedNarrCode.drop 8).take 2
shrincs_block scS2 := symRun {} scB2 0x1000#64 8
private def scB3 : List (BitVec 32) := (swapCarriedNarrCode.drop 11).take 2
shrincs_block scS3 := symRun {} scB3 0x1000#64 8
private def scB4 : List (BitVec 32) := (swapCarriedNarrCode.drop 14).take 2
shrincs_block scS4 := symRun {} scB4 0x1000#64 8
private def scB5 : List (BitVec 32) := (swapCarriedNarrCode.drop 17).take 2
shrincs_block scS5 := symRun {} scB5 0x1000#64 8

private theorem scI0 : allPcIndep scB0 = true := rfl
private theorem scI1 : allPcIndep scB1 = true := rfl
private theorem scI2 : allPcIndep scB2 = true := rfl
private theorem scI3 : allPcIndep scB3 = true := rfl
private theorem scI4 : allPcIndep scB4 = true := rfl
private theorem scI5 : allPcIndep scB5 = true := rfl
private theorem scP0 : regFilePreserved [.x2, .x10, .x11] scS0.res.st.regs = true := rfl
private theorem scP1 : regFilePreserved [.x10, .x11] scS1.res.st.regs = true := rfl
private theorem scP2 : regFilePreserved [.x10, .x11] scS2.res.st.regs = true := rfl
private theorem scP3 : regFilePreserved [.x10, .x11] scS3.res.st.regs = true := rfl
private theorem scP4 : regFilePreserved [.x10, .x11] scS4.res.st.regs = true := rfl
private theorem scP5 : regFilePreserved [.x1, .x2] scS5.res.st.regs = true := rfl
private theorem scM1 : scS1.res.st.mem = [] := rfl
private theorem scM2 : scS2.res.st.mem = [] := rfl
private theorem scM3 : scS3.res.st.mem = [] := rfl
private theorem scM4 : scS4.res.st.mem = [] := rfl
private theorem scM5 : scS5.res.st.mem = [] := rfl

private theorem scSub {image : Image} {base : Word} (hcode : CodeAt image base swapCarriedNarrCode)
    (i len : Nat) (h : i + len ≤ 20) :
    CodeAt image (base + BitVec.ofNat 64 (4 * i)) ((swapCarriedNarrCode.drop i).take len) :=
  CodeAt.sub hcode i len (by rw [swapCarriedNarrCode_len]; exact h)

private theorem and_not_one_of_even {x : Word} (h : x.toNat % 2 = 0) : x &&& ~~~1#64 = x := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_one]
  by_cases h0 : i = 0
  · subst h0
    have : x[0] = false := by
      rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD, Nat.testBit_zero]; simp [h]
    simp [this]
  · simp [h0]

private theorem sc_phase0 {image : Image} {base : Word} (hcode : CodeAt image base swapCarriedNarrCode)
    (s : MachineState) (hpc : s.pc = base)
    (hal : (s.getReg .x2).toNat % 8 = 0) (hlo : 32 ≤ (s.getReg .x2).toNat)
    (hhi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps image s scS0.res.steps scS0.res.cycles t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 4) ∧
      t.getReg .x2 = s.getReg .x2 + 0xfffffffffffffff0#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 144 ∧ t.getReg .x11 = BitVec.ofNat 64 176 ∧
      t.getMem (s.getReg .x2 + 0xfffffffffffffff0#64) = s.getReg .x1 ∧
      RegsPreserved [.x2, .x10, .x11] s t ∧
      (∀ a, a ≠ s.getReg .x2 + 0xfffffffffffffff0#64 → t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base scB0 := by simpa [scB0] using scSub hcode 0 4 (by decide)
  have hobl : scS0.res.obligs s := by
    simp only [Result.obligs, scS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    (try and_intros) <;> exact spc_valid hal hlo hhi _ (by norm_num) (by norm_num) (by norm_num)
  have hst := symRun_reloc scS0 scI0 hsub s hpc hobl
  set u := scS0.res.st.toState s (scS0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hmem : ∀ a, u.getMem a = memEval s scS0.res.st.mem a := fun a => by
    rw [hu, SymState.toState_getMem]
  refine ⟨u, hst, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved scP0 s _, ?_⟩
  · simp only [hu, SymState.toState_pc, scS0.res, E.eval]; bv_omega
  · simp only [hu, SymState.toState_getReg, scS0.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [hu, SymState.toState_getReg, scS0.res, RegFile.get, E.eval, BinOp.eval] <;> rfl
  · simp only [hu, SymState.toState_getReg, scS0.res, RegFile.get, E.eval, BinOp.eval] <;> rfl
  · rw [hmem]; simp [scS0.res, memEval, Addr.eval, E.eval, BinOp.eval]
  · intro a ha; rw [hmem]; simp [scS0.res, memEval, Addr.eval, E.eval, BinOp.eval, ha]

private theorem sc_li1 {image : Image} {base : Word} (hcode : CodeAt image base swapCarriedNarrCode)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * 5)) :
    ∃ t : MachineState, Steps image u scS1.res.steps scS1.res.cycles t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 7) ∧
      t.getReg .x10 = BitVec.ofNat 64 153 ∧ t.getReg .x11 = BitVec.ofNat 64 177 ∧
      RegsPreserved [.x10, .x11] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hsub := scSub hcode 5 2 (by decide)
  have hst := symRun_reloc scS1 scI1 hsub u hpc trivial
  set v := scS1.res.st.toState u (scS1.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 5) - 0x1000#64)) with hv'
  have hreg : ∀ r, v.getReg r = (scS1.res.st.regs.get r).eval u := fun r => by
    rw [hv', SymState.toState_getReg]
  refine ⟨v, hst, ?_, ?_, ?_, SymState.regsPreserved scP1 u _, SymState.memEq_of_nil scM1 u _⟩
  · simp only [hv', SymState.toState_pc, scS1.res, E.eval]; bv_omega
  · simp only [hreg, scS1.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [hreg, scS1.res, RegFile.get, E.eval, BinOp.eval]

private theorem sc_li2 {image : Image} {base : Word} (hcode : CodeAt image base swapCarriedNarrCode)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * 8)) :
    ∃ t : MachineState, Steps image u scS2.res.steps scS2.res.cycles t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 10) ∧
      t.getReg .x10 = BitVec.ofNat 64 162 ∧ t.getReg .x11 = BitVec.ofNat 64 178 ∧
      RegsPreserved [.x10, .x11] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hsub := scSub hcode 8 2 (by decide)
  have hst := symRun_reloc scS2 scI2 hsub u hpc trivial
  set v := scS2.res.st.toState u (scS2.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64)) with hv'
  have hreg : ∀ r, v.getReg r = (scS2.res.st.regs.get r).eval u := fun r => by
    rw [hv', SymState.toState_getReg]
  refine ⟨v, hst, ?_, ?_, ?_, SymState.regsPreserved scP2 u _, SymState.memEq_of_nil scM2 u _⟩
  · simp only [hv', SymState.toState_pc, scS2.res, E.eval]; bv_omega
  · simp only [hreg, scS2.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [hreg, scS2.res, RegFile.get, E.eval, BinOp.eval]

private theorem sc_li3 {image : Image} {base : Word} (hcode : CodeAt image base swapCarriedNarrCode)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * 11)) :
    ∃ t : MachineState, Steps image u scS3.res.steps scS3.res.cycles t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 13) ∧
      t.getReg .x10 = BitVec.ofNat 64 172 ∧ t.getReg .x11 = BitVec.ofNat 64 179 ∧
      RegsPreserved [.x10, .x11] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hsub := scSub hcode 11 2 (by decide)
  have hst := symRun_reloc scS3 scI3 hsub u hpc trivial
  set v := scS3.res.st.toState u (scS3.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64)) with hv'
  have hreg : ∀ r, v.getReg r = (scS3.res.st.regs.get r).eval u := fun r => by
    rw [hv', SymState.toState_getReg]
  refine ⟨v, hst, ?_, ?_, ?_, SymState.regsPreserved scP3 u _, SymState.memEq_of_nil scM3 u _⟩
  · simp only [hv', SymState.toState_pc, scS3.res, E.eval]; bv_omega
  · simp only [hreg, scS3.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [hreg, scS3.res, RegFile.get, E.eval, BinOp.eval]

private theorem sc_li4 {image : Image} {base : Word} (hcode : CodeAt image base swapCarriedNarrCode)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * 14)) :
    ∃ t : MachineState, Steps image u scS4.res.steps scS4.res.cycles t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 16) ∧
      t.getReg .x10 = BitVec.ofNat 64 173 ∧ t.getReg .x11 = BitVec.ofNat 64 180 ∧
      RegsPreserved [.x10, .x11] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hsub := scSub hcode 14 2 (by decide)
  have hst := symRun_reloc scS4 scI4 hsub u hpc trivial
  set v := scS4.res.st.toState u (scS4.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64)) with hv'
  have hreg : ∀ r, v.getReg r = (scS4.res.st.regs.get r).eval u := fun r => by
    rw [hv', SymState.toState_getReg]
  refine ⟨v, hst, ?_, ?_, ?_, SymState.regsPreserved scP4 u _, SymState.memEq_of_nil scM4 u _⟩
  · simp only [hv', SymState.toState_pc, scS4.res, E.eval]; bv_omega
  · simp only [hreg, scS4.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [hreg, scS4.res, RegFile.get, E.eval, BinOp.eval]

private theorem sc_phase5 {image : Image} {base : Word} (hcode : CodeAt image base swapCarriedNarrCode)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * 17))
    (hal : (u.getReg .x2).toNat % 8 = 0) (hF : (u.getReg .x2).toNat + 8 ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps image u (scS5.res.steps + 1) (scS5.res.cycles + 1) t ∧
      t.pc = u.getMem (u.getReg .x2) &&& ~~~1#64 ∧
      t.getReg .x1 = u.getMem (u.getReg .x2) ∧
      t.getReg .x2 = u.getReg .x2 + 16#64 ∧
      RegsPreserved [.x1, .x2] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hsub := scSub hcode 17 2 (by decide)
  have hv0 : accessValid (u.getReg .x2) 8 = true := accessValid_of_nat _ 8 hF hal
  have hobl : scS5.res.obligs u := by
    simp only [Result.obligs, scS5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    first | exact hv0 | simpa using hv0
  have hst := symRun_reloc scS5 scI5 hsub u hpc hobl
  set v := scS5.res.st.toState u (scS5.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64)) with hv'
  have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 19) := by
    simp only [hv', SymState.toState_pc, scS5.res, E.eval]; bv_omega
  have hret := Steps.of_ret hcode 19 rfl v hvpc
  have hreg : ∀ r, v.getReg r = (scS5.res.st.regs.get r).eval u := fun r => by
    rw [hv', SymState.toState_getReg]
  have hx1 : v.getReg .x1 = u.getMem (u.getReg .x2) := by
    simp [hreg, scS5.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, Addr.eval, LoadKind.fromWord]
  refine ⟨_, hst.trans hret, ?_, ?_, ?_, ?_, ?_⟩
  · show v.getReg .x1 &&& ~~~1#64 = _; rw [hx1]
  · rw [MachineState.getReg_setPC, hx1]
  · rw [MachineState.getReg_setPC]
    simp only [hreg, scS5.res, RegFile.get, E.eval, BinOp.eval]
  · intro r hr; rw [MachineState.getReg_setPC]; exact SymState.regsPreserved scP5 u _ r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil scM5 u _ a

/-- Invariant of `swap_carried_narr` between the calls: `f` is the swap applied so far. -/
private def SInv (s w : MachineState) (f : Nat → Nat) : Prop :=
  w.getReg .x2 = s.getReg .x2 + 0xfffffffffffffff0#64 ∧
  w.getMem (s.getReg .x2 + 0xfffffffffffffff0#64) = s.getReg .x1 ∧
  RegsPreserved (.x1 :: .x2 :: swapNarrPairClob) s w ∧
  (∀ i k, i < N_NARR → (k = 0 ∨ k = 8 ∨ k = 16) →
    w.getMem (narrW i k) = s.getMem (narrW (f i) k)) ∧
  (∀ a : Word, a ≠ s.getReg .x2 + 0xfffffffffffffff0#64 →
    (∀ i k, (k = 0 ∨ k = 8 ∨ k = 16) → carryNarrSwap i ≠ i → a ≠ narrW i k) →
    w.getMem a = s.getMem a)

private theorem sc_regs {c : List Reg} {s w t : MachineState}
    (h : RegsPreserved (.x1 :: .x2 :: swapNarrPairClob) s w) (hr : RegsPreserved c w t)
    (hc : ∀ r ∈ c, r ∈ Reg.x1 :: swapNarrPairClob) :
    RegsPreserved (.x1 :: .x2 :: swapNarrPairClob) s t :=
  RegsPreserved.trans h hr (fun _ h => h) (fun r hr' => by
    rcases List.mem_cons.mp (hc r hr') with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

private theorem SInv.plain {s w t : MachineState} {f : Nat → Nat} {c : List Reg}
    (h : SInv s w f) (hr : RegsPreserved c w t) (hc : ∀ r ∈ c, r ∈ Reg.x1 :: swapNarrPairClob)
    (hm : ∀ a, t.getMem a = w.getMem a) : SInv s t f := by
  obtain ⟨h2, hf, hR, hN, hO⟩ := h
  refine ⟨?_, (hm _).trans hf, sc_regs hR hr hc, fun i k hi hk => (hm _).trans (hN i k hi hk),
    fun a h1 h2 => (hm _).trans (hO a h1 h2)⟩
  rw [hr .x2 (fun h => absurd (hc _ h) (by decide)), h2]

private theorem frame_ne_narr {sp : Word} (hlo : 0x5000 ≤ sp.toNat) {i k : Nat} (hi : i < N_NARR)
    (hk : k = 0 ∨ k = 8 ∨ k = 16) : sp + 0xfffffffffffffff0#64 ≠ narrW i k := by
  intro heq
  have := congrArg BitVec.toNat heq
  have hi' : i < 181 := hi
  rw [spc_toNat (by omega) 0xfffffffffffffff0 (by norm_num) (by norm_num),
    narrW_toNat hi (by omega)] at this
  omega

private theorem SInv.swap {s w t : MachineState} {f : Nat → Nat} {c : List Reg} {p q : Nat}
    (h : SInv s w f) (hp : p < N_NARR) (hq : q < N_NARR) (hpq : p ≠ q)
    (hcp : carryNarrSwap p ≠ p) (hcq : carryNarrSwap q ≠ q) (hlo : 0x5000 ≤ (s.getReg .x2).toNat)
    (hsw : ∀ k, k = 0 ∨ k = 8 ∨ k = 16 →
      t.getMem (narrW p k) = w.getMem (narrW q k) ∧ t.getMem (narrW q k) = w.getMem (narrW p k))
    (hoth : ∀ a : Word, (∀ k, k = 0 ∨ k = 8 ∨ k = 16 → a ≠ narrW p k ∧ a ≠ narrW q k) →
      t.getMem a = w.getMem a)
    (hr : RegsPreserved c w t) (hc : ∀ r ∈ c, r ∈ Reg.x1 :: swapNarrPairClob) :
    SInv s t (fun i => f (swapPair p q i)) := by
  obtain ⟨h2, hf, hR, hN, hO⟩ := h
  have hkk : ∀ k, (k = 0 ∨ k = 8 ∨ k = 16) → k < 32 := by intro k hk; omega
  refine ⟨?_, ?_, sc_regs hR hr hc, ?_, ?_⟩
  · rw [hr .x2 (fun h => absurd (hc _ h) (by decide)), h2]
  · rw [hoth _ (fun k hk => ⟨frame_ne_narr hlo hp hk, frame_ne_narr hlo hq hk⟩), hf]
  · intro i k hi hk
    by_cases hip : i = p
    · subst hip; rw [(hsw k hk).1, hN q k hq hk]; simp [swapPair]
    by_cases hiq : i = q
    · subst hiq; rw [(hsw k hk).2, hN p k hp hk]; simp [swapPair, Ne.symm hpq]
    rw [hoth _ (fun k' hk' => ⟨narrW_ne hi hp (hkk k hk) (hkk k' hk') (Or.inl hip),
      narrW_ne hi hq (hkk k hk) (hkk k' hk') (Or.inl hiq)⟩), hN i k hi hk]
    simp [swapPair, hip, hiq]
  · intro a h1 ha
    rw [hoth a (fun k hk => ⟨ha p k hk hcp, ha q k hk hcq⟩)]; exact hO a h1 ha

/-- One `li a0, p; li a1, q` already done; `jal ra, swap_narr_pair` at word `wi` and the call. -/
private theorem sc_call {image : Image} {base : Word} (hcode : CodeAt image base swapCarriedNarrCode)
    (hpair : CodeAt image (base + 80#64) swapNarrPairCode) (hbase : base.toNat % 4 = 0)
    {s w : MachineState} {f : Nat → Nat} (wi : Nat) (word : BitVec 32) (off : BitVec 21)
    (hw : swapCarriedNarrCode[wi]? = some word) (hdec : decodeInstruction word = some (.base (.JAL .x1 off)))
    (hnext : base + BitVec.ofNat 64 (4 * wi) + 4#64 = base + BitVec.ofNat 64 (4 * (wi + 1)))
    (htgt : base + BitVec.ofNat 64 (4 * wi) + signExtend21 off = base + 80#64)
    (p q : Nat) (hp : p < N_NARR) (hq : q < N_NARR) (hpq : p ≠ q)
    (hcp : carryNarrSwap p ≠ p) (hcq : carryNarrSwap q ≠ q) (hlo : 0x5000 ≤ (s.getReg .x2).toNat)
    (hpcw : w.pc = base + BitVec.ofNat 64 (4 * wi))
    (h10 : w.getReg .x10 = BitVec.ofNat 64 p) (h11 : w.getReg .x11 = BitVec.ofNat 64 q)
    (h : SInv s w f) :
    ∃ t : MachineState, Steps image w 19 19 t ∧ t.pc = base + BitVec.ofNat 64 (4 * (wi + 1)) ∧
      SInv s t (fun i => f (swapPair p q i)) := by
  have hj := Steps.of_jal_ra_code' hcode wi word off hw hdec _ _ hnext htgt w hpcw
  set u := (w.setReg .x1 (base + BitVec.ofNat 64 (4 * (wi + 1)))).setPC (base + 80#64) with hu
  have u10 : u.getReg .x10 = BitVec.ofNat 64 p := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne w .x1 .x10 _ (by decide), h10]
  have u11 : u.getReg .x11 = BitVec.ofNat 64 q := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne w .x1 .x11 _ (by decide), h11]
  have Iu : SInv s u f := h.plain (jal_regs w _ _) (by decide)
    (fun a => by rw [hu, MachineState.getMem_setPC, MachineState.getMem_setReg])
  obtain ⟨t, hst, tpc, hsw, hoth, hr⟩ := swapNarrPair_spec hpair u rfl p q hp hq hpq u10 u11
  refine ⟨t, hj.trans hst, ?_, Iu.swap hp hq hpq hcp hcq hlo hsw hoth hr (by decide)⟩
  rw [tpc, hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  apply and_not_one_of_even
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 4000000 in
/-- `swap_carried_narr`: `NARR[i] ← NARR[carryNarrSwap i]` (dwords 0, 8, 16), nothing else outside the
    16-byte frame changes; `ra`/`sp` restored, `swap_narr_pair`'s clobbers. -/
theorem swapCarriedNarr_spec {image : Image} {base : Word}
    (hcode : CodeAt image base swapCarriedNarrCode)
    (hpair : CodeAt image (base + 80#64) swapNarrPairCode) (hbase : base.toNat % 4 = 0)
    (s : MachineState) (hpc : s.pc = base)
    (hal : (s.getReg .x2).toNat % 8 = 0) (hlo : 0x5000 ≤ (s.getReg .x2).toNat)
    (hhi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ (t : MachineState) (k c : Nat),
      Steps image s k c t ∧ k = 110 ∧ c = 110 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ i k, i < N_NARR → (k = 0 ∨ k = 8 ∨ k = 16) →
        t.getMem (narrW i k) = s.getMem (narrW (carryNarrSwap i) k)) ∧
      (∀ a : Word, (a.toNat < (s.getReg .x2).toNat - 16 ∨ (s.getReg .x2).toNat ≤ a.toNat) →
        (∀ i k, (k = 0 ∨ k = 8 ∨ k = 16) → carryNarrSwap i ≠ i → a ≠ narrW i k) →
        t.getMem a = s.getMem a) ∧
      RegsPreserved swapNarrPairClob s t := by
  have hfr : (s.getReg .x2 + 0xfffffffffffffff0#64).toNat = (s.getReg .x2).toNat - 16 := by
    rw [spc_toNat (by omega) 0xfffffffffffffff0 (by norm_num) (by norm_num)]; omega
  obtain ⟨s1, hst0, hpc1, h1sp, h1a0, h1a1, h1ra, hr1, hm1⟩ := sc_phase0 hcode s hpc hal (by omega) hhi
  have I1 : SInv s s1 id := by
    refine ⟨h1sp, h1ra, hr1.mono (by decide), fun i k hi hk => hm1 _ (frame_ne_narr hlo hi hk).symm,
      fun a h1 _ => hm1 a h1⟩
  obtain ⟨s2, hst1, hpc2, I2⟩ := sc_call hcode hpair hbase 4 _ _ rfl rfl
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    144 176 (by decide) (by decide) (by decide) (by decide) (by decide) hlo hpc1 h1a0 h1a1 I1
  obtain ⟨s3, hst2, hpc3, r3a0, r3a1, hr3, hm3⟩ := sc_li1 hcode s2 hpc2
  obtain ⟨s4, hst3, hpc4, I4⟩ := sc_call hcode hpair hbase 7 _ _ rfl rfl
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    153 177 (by decide) (by decide) (by decide) (by decide) (by decide) hlo hpc3 r3a0 r3a1
    (I2.plain hr3 (by decide) hm3)
  obtain ⟨s5, hst4, hpc5, r5a0, r5a1, hr5, hm5⟩ := sc_li2 hcode s4 hpc4
  obtain ⟨s6, hst5, hpc6, I6⟩ := sc_call hcode hpair hbase 10 _ _ rfl rfl
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    162 178 (by decide) (by decide) (by decide) (by decide) (by decide) hlo hpc5 r5a0 r5a1
    (I4.plain hr5 (by decide) hm5)
  obtain ⟨s7, hst6, hpc7, r7a0, r7a1, hr7, hm7⟩ := sc_li3 hcode s6 hpc6
  obtain ⟨s8, hst7, hpc8, I8⟩ := sc_call hcode hpair hbase 13 _ _ rfl rfl
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    172 179 (by decide) (by decide) (by decide) (by decide) (by decide) hlo hpc7 r7a0 r7a1
    (I6.plain hr7 (by decide) hm7)
  obtain ⟨s9, hst8, hpc9, r9a0, r9a1, hr9, hm9⟩ := sc_li4 hcode s8 hpc8
  obtain ⟨s10, hst9, hpc10, I10⟩ := sc_call hcode hpair hbase 16 _ _ rfl rfl
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    173 180 (by decide) (by decide) (by decide) (by decide) (by decide) hlo hpc9 r9a0 r9a1
    (I8.plain hr9 (by decide) hm9)
  obtain ⟨u2, uf, uR, uN, uO⟩ := I10
  obtain ⟨t, hst10, tpc, t1, t2, tR, tM⟩ := sc_phase5 hcode s10 hpc10
    (by rw [u2, hfr]; omega) (by rw [u2, hfr]; omega)
  refine ⟨t, _, _, hst0.trans (hst1.trans (hst2.trans (hst3.trans (hst4.trans (hst5.trans
    (hst6.trans (hst7.trans (hst8.trans (hst9.trans hst10))))))))), by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [tpc, u2, uf]
  · intro i k hi hk; rw [tM, uN i k hi hk]; rfl
  · intro a h1 h2
    rw [tM]; refine uO a (fun heq => ?_) h2
    rw [heq, hfr] at h1; omega
  · intro r hr
    by_cases q1 : r = .x1
    · subst q1; rw [t1, u2, uf]
    by_cases q2 : r = .x2
    · subst q2; rw [t2, u2]; bv_omega
    rw [tR r (by simp [q1, q2]),
      uR r (by simp only [List.mem_cons, not_or]; exact ⟨q1, q2, hr⟩)]

/-- `swap_carried_narr` in `verify` (`swap_narr_pair` follows it directly). -/
theorem codeAt_swapNarrPair_after_verify :
    CodeAt verifyImage (AutoLayout.VR_PC_swap_carried_narr + 80#64) swapNarrPairCode := by
  have h : AutoLayout.VR_PC_swap_carried_narr + 80#64 = AutoLayout.VR_PC_swap_narr_pair := by decide
  rw [h]; exact codeAt_swapNarrPair_verify
end ShrincsGolfCandidate.Bgs4.Machine.CarryVerify
