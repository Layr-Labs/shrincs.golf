import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem

/-!
# `Cubic3S` Shared Leaf Subroutines (`LeafOps.lean`)

Proves exact `Steps` / `SimRun` specifications ONCE for the 5 word-for-word shared
leaf subroutines across `keygenImage`, `verifyImage`, and `signImage`:
1. `hout_red`    (`15` insns): `chainNodeOf`, `merkleNodeOf`, `step1NodeOf` from `HOUT`.
2. `read_narr`   (`7` insns):  load `NARR[idx]` into `(a4, a5, a6)`.
3. `write_narr`  (`8` insns):  store `(a4, a5, a6)` into `NARR[idx]`.
4. `store_child` (`17` insns): ordered write of `(cur, sib)` into `CHILD`.
5. `hash_pair`   (`20` insns): 1-block pair `HASH` query into `HOUT`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.LeafOps

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem

/-! ### `packWords` / `mkQuery` (definitionally `rfl`-equal to `Cubic3S.Wire.{packWords,mkQuery}`) -/

def packWords (k : Nat) (w : Nat → BitVec 64) : BitVec (64 * k) :=
  BitVec.ofNat (64 * k) (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i))

def unpackWord {n : Nat} (v : BitVec n) (j : Nat) : BitVec 64 :=
  v.extractLsb' (64 * j) 64

private theorem sum_lt_pow (k : Nat) (w : Nat → BitVec 64) :
    (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) < 2 ^ (64 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hw : (w k).toNat + 1 ≤ 2 ^ 64 := (w k).isLt
    calc
      (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) + (w k).toNat * 2 ^ (64 * k)
        < 2 ^ (64 * k) + (w k).toNat * 2 ^ (64 * k) := Nat.add_lt_add_right ih _
      _ = ((w k).toNat + 1) * 2 ^ (64 * k) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * k) := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (64 * k) * 2 ^ 64 := Nat.mul_comm _ _

theorem packWords_toNat (k : Nat) (w : Nat → BitVec 64) :
    (packWords k w).toNat = ∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i) := by
  simp only [packWords, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (sum_lt_pow k w)

theorem unpackWord_packWords (k : Nat) (w : Nat → BitVec 64) {j : Nat} (hj : j < k) :
    unpackWord (packWords k w) j = w j := by
  apply BitVec.eq_of_toNat_eq
  simp only [unpackWord, BitVec.extractLsb'_toNat, packWords_toNat, Nat.shiftRight_eq_div_pow]
  have hsplit : (∑ i ∈ Finset.range k, (w i).toNat * 2 ^ (64 * i)) =
      (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      (w j).toNat * 2 ^ (64 * j) +
      (∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * (j + 1 + i))) := by
    have h1 : k = (j + 1) + (k - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit]
  have hlo : (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) < 2 ^ (64 * j) := sum_lt_pow j w
  have hhi : ∃ q, (∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * (j + 1 + i))) =
      q * 2 ^ 64 * 2 ^ (64 * j) := by
    refine ⟨∑ i ∈ Finset.range (k - (j + 1)), (w (j + 1 + i)).toNat * 2 ^ (64 * i), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    have hexp : 64 * (j + 1 + i) = 64 * i + 64 + 64 * j := by omega
    rw [hexp, pow_add, pow_add]; ring
  rcases hhi with ⟨q, hq⟩
  rw [hq]
  have hcomb : (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      (w j).toNat * 2 ^ (64 * j) + q * 2 ^ 64 * 2 ^ (64 * j) =
      (∑ i ∈ Finset.range j, (w i).toNat * 2 ^ (64 * i)) +
      ((w j).toNat + q * 2 ^ 64) * 2 ^ (64 * j) := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (64 * j)),
      Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (w j).isLt

def mkQuery (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) : Query :=
  ⟨b - 1, BitVec.cast (by omega) (packWords (8 * b) w)⟩

theorem readBuffer_eq_packWords (s : MachineState) (src : Word) (k : Nat)
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 8 * k < 2 ^ 64) :
    readBuffer s src.toNat (8 * k) =
      BitVec.cast (by ring) (packWords k (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j)))) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD s src.toNat (8 * k) i hi]
  set wIdx := i / 64
  set bIdx := (i / 8) % 8
  set bitIdx := i % 8
  have hwIdx : wIdx < k := by omega
  have hbIdx : bIdx < 8 := Nat.mod_lt _ (by decide)
  have hbitIdx : bitIdx < 8 := Nat.mod_lt _ (by decide)
  have hdiv : i / 8 = 8 * wIdx + bIdx := by omega
  rw [hdiv, getByte_aligned_eq s src hal wIdx bIdx hbIdx (by omega), extractByte_getLsbD]
  simp only [hbitIdx, decide_true, Bool.true_and]
  have hunp := unpackWord_packWords k (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) hwIdx
  have hbit := congrArg (fun w : Word => w.getLsbD (bIdx * 8 + bitIdx)) hunp
  have hlt64 : bIdx * 8 + bitIdx < 64 := by omega
  have heq_i : 64 * wIdx + (bIdx * 8 + bitIdx) = i := by omega
  rw [← hbit]
  simp [unpackWord, BitVec.getLsbD_cast, hlt64, heq_i]

theorem hashInput_eq_mkQuery (s : MachineState) (src : Word) (b : Nat) (hb : 1 ≤ b)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b))
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 64 * b < 2 ^ 64) :
    hashInput s = mkQuery b hb (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) := by
  unfold hashInput mkQuery
  have h64b : 64 * b < 2 ^ 64 := by omega
  have hn : (s.getReg .x11).toNat / 64 - 1 = b - 1 := by
    rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b]; omega
  dsimp only
  rw [h10]
  generalize (s.getReg .x11).toNat / 64 - 1 = N at hn ⊢
  subst hn
  have hrb := readBuffer_eq_packWords s src (8 * b) hal (by omega)
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi_eq : 8 * (64 * (b - 1 + 1)) = 8 * (8 * (8 * b)) := by omega
  have hi' : i < 8 * (8 * (8 * b)) := hi_eq ▸ hi
  have hbit := congrArg (fun v : Bytes (8 * (8 * b)) => v.getLsbD i) hrb
  have hrb_cast : (readBuffer s src.toNat (64 * (b - 1 + 1))).getLsbD i =
      (readBuffer s src.toNat (8 * (8 * b))).getLsbD i := by
    rw [readBuffer_getLsbD s src.toNat _ i hi, readBuffer_getLsbD s src.toNat _ i hi']
  rw [hrb_cast, hbit]
  simp [BitVec.getLsbD_cast]

theorem mkQuery_congr {b : Nat} {hb : 1 ≤ b} {w₁ w₂ : Nat → BitVec 64}
    (h : ∀ j < 8 * b, w₁ j = w₂ j) :
    mkQuery b hb w₁ = mkQuery b hb w₂ := by
  unfold mkQuery packWords
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem bv_or_shift_eq_add {a b k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 64)
    (hb : b * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 a) ||| ((BitVec.ofNat 64 b) <<< k) = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  have halt : a < 2 ^ 64 := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hk)
  have hblt : b < 2 ^ 64 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right b (by omega)) hb
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift ha]
  have hsum : a + b * 2 ^ k < 2 ^ 64 := by
    have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
    obtain ⟨q, hq⟩ := hdvd
    rw [hq] at hb ⊢
    have : b < q := by nlinarith [Nat.one_le_pow k 2 (by decide)]
    nlinarith [Nat.one_le_pow k 2 (by decide)]
  rw [Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt hsum).symm

/-! ============================================================================
    1. `hout_red` (`15` insns): `a0 = lo_bits`, `a1 = hi_radix` → `(a4, a5, a6)`
    ============================================================================ -/

private def hrBlk0 : List (BitVec 32) := (houtRedCode.drop 0).take 14
set_option maxRecDepth 100000 in shrincs_block hrSym0 := symRun {} hrBlk0 0x1000#64 20
private theorem hrIndep0 : allPcIndep hrBlk0 = true := rfl

def houtRedClob : List Reg := [.x5, .x6, .x7, .x14, .x15, .x16, .x28]
private theorem hrPres0 : regFilePreserved houtRedClob hrSym0.res.st.regs = true := rfl
private theorem hrMemNil0 : hrSym0.res.st.mem = [] := rfl

private theorem houtRed_core {image : Image} {base : Word}
    (hcode : CodeAt image base houtRedCode) (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 15 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = s.getMem ADDR_HOUT ∧
      t.getReg .x15 =
        (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (s.getReg .x11) <<<
          ((s.getReg .x10 + 0xffffffffffffffc0#64).toNat % 64)) |||
        ((s.getMem (ADDR_HOUT + 8#64) <<<
          ((64#64 - (s.getReg .x10 + 0xffffffffffffffc0#64)).toNat % 64)) >>>
          ((64#64 - (s.getReg .x10 + 0xffffffffffffffc0#64)).toNat % 64)) ∧
      t.getReg .x16 =
        rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (s.getReg .x11) >>>
          ((64#64 - (s.getReg .x10 + 0xffffffffffffffc0#64)).toNat % 64) ∧
      RegsPreserved houtRedClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hrBlk0 := by
    have := CodeAt.sub hcode 0 14 (by decide); simpa [hrBlk0] using this
  have hobl : hrSym0.res.obligs s := trivial
  have hst := symRun_reloc hrSym0 hrIndep0 hsub s hpc hobl
  set u := hrSym0.res.st.toState s (hrSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, hrSym0.res, E.eval]
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 14))
  have hret := Steps.of_ret hcode 14 rfl u hupc
  have hregs : RegsPreserved houtRedClob s u := SymState.regsPreserved hrPres0 s _
  refine ⟨_, Steps.of_eq (hst.trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hrSym0.res, RegFile.get, E.eval, ADDR_HOUT]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hrSym0.res, RegFile.get, E.eval, BinOp.eval, ADDR_HOUT]; rfl
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hrSym0.res, RegFile.get, E.eval, BinOp.eval, ADDR_HOUT]; rfl
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hrMemNil0 s _ a

theorem houtRed_chain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base houtRedCode) (s : MachineState) (hpc : s.pc = base) (a : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64)
    (ha0 : s.getReg .x10 = 121#64) (ha1 : s.getReg .x11 = 134#64) :
    ∃ t : MachineState,
      Steps image s 15 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 (chainNodeOf a) ∧
      t.getReg .x15 = nodeLo1 (chainNodeOf a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf a)) ∧
      RegsPreserved houtRedClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, hst, hpc', h14, h15, h16, hregs, hmem⟩ := houtRed_core hcode s hpc
  obtain ⟨e0, e1, e2⟩ := chainNodeOf_regs a
  refine ⟨t, hst, hpc', ?_, ?_, ?_, hregs, hmem⟩
  · rw [h14, hm0, e0]
  · rw [h15, hm8, hm16, ha0, ha1, e1, BitVec.or_comm]; rfl
  · rw [h16, hm16, ha0, ha1, e2]; rfl

theorem houtRed_merkle_spec {image : Image} {base : Word}
    (hcode : CodeAt image base houtRedCode) (s : MachineState) (hpc : s.pc = base) (a : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64)
    (ha0 : s.getReg .x10 = 120#64) (ha1 : s.getReg .x11 = 134#64) :
    ∃ t : MachineState,
      Steps image s 15 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x15 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf a)) ∧
      RegsPreserved houtRedClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, hst, hpc', h14, h15, h16, hregs, hmem⟩ := houtRed_core hcode s hpc
  obtain ⟨e0, e1, e2⟩ := merkleNodeOf_regs a
  refine ⟨t, hst, hpc', ?_, ?_, ?_, hregs, hmem⟩
  · rw [h14, hm0, e0]
  · rw [h15, hm8, hm16, ha0, ha1, e1, BitVec.or_comm]; rfl
  · rw [h16, hm16, ha0, ha1, e2]; rfl

theorem houtRed_step1_spec {image : Image} {base : Word}
    (hcode : CodeAt image base houtRedCode) (s : MachineState) (hpc : s.pc = base) (a : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64)
    (ha0 : s.getReg .x10 = 121#64) (ha1 : s.getReg .x11 = 141#64) :
    ∃ t : MachineState,
      Steps image s 15 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 (step1NodeOf a) ∧
      t.getReg .x15 = nodeLo1 (step1NodeOf a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (step1NodeOf a)) ∧
      RegsPreserved houtRedClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, hst, hpc', h14, h15, h16, hregs, hmem⟩ := houtRed_core hcode s hpc
  obtain ⟨e0, e1, e2⟩ := step1NodeOf_regs a
  refine ⟨t, hst, hpc', ?_, ?_, ?_, hregs, hmem⟩
  · rw [h14, hm0, e0]
  · rw [h15, hm8, hm16, ha0, ha1, e1, BitVec.or_comm]; rfl
  · rw [h16, hm16, ha0, ha1, e2]; rfl

/-! ============================================================================
    2. `read_narr` (`7` insns) & `write_narr` (`8` insns)
    ============================================================================ -/

private def rnBlk0 : List (BitVec 32) := (readNarrCode.drop 0).take 6
set_option maxRecDepth 100000 in shrincs_block rnSym0 := symRun {} rnBlk0 0x1000#64 10
private theorem rnIndep0 : allPcIndep rnBlk0 = true := rfl

def readNarrClob : List Reg := [.x5, .x6, .x14, .x15, .x16]
private theorem rnPres0 : regFilePreserved readNarrClob rnSym0.res.st.regs = true := rfl
private theorem rnMemNil0 : rnSym0.res.st.mem = [] := rfl

private theorem narrAddr_off (idx k : Nat) (_hidx : idx < 180) (_hk : k < 32) :
    (BitVec.ofNat 64 idx <<< 5) + BitVec.ofNat 64 (0x2000 + k) = narrAddr idx + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    BitVec.toNat_add, BitVec.toNat_ofNat, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem readNarr_spec {image : Image} {base : Word}
    (hcode : CodeAt image base readNarrCode) (s : MachineState) (hpc : s.pc = base)
    (idx : Nat) (hidx : idx < 180) (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t : MachineState,
      Steps image s 7 7 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = s.getMem (narrAddr idx) ∧
      t.getReg .x15 = s.getMem (narrAddr idx + 8#64) ∧
      t.getReg .x16 = s.getMem (narrAddr idx + 16#64) ∧
      RegsPreserved readNarrClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base rnBlk0 := by
    have := CodeAt.sub hcode 0 6 (by decide); simpa [rnBlk0] using this
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have haddr0 : (s.getReg .x10 <<< 5) + 0x2000#64 = narrAddr idx := by
    rw [ha0]; simpa using narrAddr_off idx 0 hidx (by decide)
  have haddr8 : (s.getReg .x10 <<< 5) + 0x2008#64 = narrAddr idx + 8#64 := by
    rw [ha0]; exact narrAddr_off idx 8 hidx (by decide)
  have haddr16 : (s.getReg .x10 <<< 5) + 0x2010#64 = narrAddr idx + 16#64 := by
    rw [ha0]; exact narrAddr_off idx 16 hidx (by decide)
  have hobl : rnSym0.res.obligs s := by
    simp only [Result.obligs, rnSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h5, haddr0, haddr8, haddr16]
    refine ⟨accessValid_of_nat _ 8 (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
        (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      accessValid_of_nat _ 8 (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
        (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      accessValid_of_nat _ 8 (by simp only [narrAddr, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
        (by simp only [narrAddr, BitVec.toNat_ofNat]; omega)⟩
  have hst := symRun_reloc rnSym0 rnIndep0 hsub s hpc hobl
  set u := rnSym0.res.st.toState s (rnSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, rnSym0.res, E.eval]
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 6))
  have hret := Steps.of_ret hcode 6 rfl u hupc
  have hregs : RegsPreserved readNarrClob s u := SymState.regsPreserved rnPres0 s _
  refine ⟨_, Steps.of_eq (hst.trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, rnSym0.res, RegFile.get, E.eval, BinOp.eval, h5, haddr0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, rnSym0.res, RegFile.get, E.eval, BinOp.eval, h5, haddr8]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, rnSym0.res, RegFile.get, E.eval, BinOp.eval, h5, haddr16]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rnMemNil0 s _ a

private def wnBlk0 : List (BitVec 32) := (writeNarrCode.drop 0).take 7
set_option maxRecDepth 100000 in shrincs_block wnSym0 := symRun {} wnBlk0 0x1000#64 12
private theorem wnIndep0 : allPcIndep wnBlk0 = true := rfl

def writeNarrClob : List Reg := [.x5, .x6]
private theorem wnPres0 : regFilePreserved writeNarrClob wnSym0.res.st.regs = true := rfl

theorem writeNarr_spec {image : Image} {base : Word}
    (hcode : CodeAt image base writeNarrCode) (s : MachineState) (hpc : s.pc = base)
    (idx : Nat) (hidx : idx < 180) (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t : MachineState,
      Steps image s 8 8 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getMem (narrAddr idx) = s.getReg .x14 ∧
      t.getMem (narrAddr idx + 8#64) = s.getReg .x15 ∧
      t.getMem (narrAddr idx + 16#64) = s.getReg .x16 ∧
      t.getMem (narrAddr idx + 24#64) = 0#64 ∧
      RegsPreserved writeNarrClob s t ∧
      MemEqOutside [(0x2000 + 32 * idx, 0x2000 + 32 * idx + 32)] s t := by
  have hsub : CodeAt image base wnBlk0 := by
    have := CodeAt.sub hcode 0 7 (by decide); simpa [wnBlk0] using this
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have haddr0 : (s.getReg .x10 <<< 5) + 0x2000#64 = narrAddr idx := by
    rw [ha0]; simpa using narrAddr_off idx 0 hidx (by decide)
  have haddr8 : (s.getReg .x10 <<< 5) + 0x2008#64 = narrAddr idx + 8#64 := by
    rw [ha0]; exact narrAddr_off idx 8 hidx (by decide)
  have haddr16 : (s.getReg .x10 <<< 5) + 0x2010#64 = narrAddr idx + 16#64 := by
    rw [ha0]; exact narrAddr_off idx 16 hidx (by decide)
  have haddr24 : (s.getReg .x10 <<< 5) + 0x2018#64 = narrAddr idx + 24#64 := by
    rw [ha0]; exact narrAddr_off idx 24 hidx (by decide)
  have hobl : wnSym0.res.obligs s := by
    simp only [Result.obligs, wnSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h5, haddr0, haddr8, haddr16, haddr24]
    refine ⟨accessValid_of_nat _ 8 (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
        (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      accessValid_of_nat _ 8 (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
        (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      accessValid_of_nat _ 8 (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
        (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      accessValid_of_nat _ 8 (by simp only [narrAddr, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
        (by simp only [narrAddr, BitVec.toNat_ofNat]; omega)⟩
  have hst := symRun_reloc wnSym0 wnIndep0 hsub s hpc hobl
  set u := wnSym0.res.st.toState s (wnSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 7) := by
    simp only [hu, SymState.toState_pc, wnSym0.res, E.eval]
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 7))
  have hret := Steps.of_ret hcode 7 rfl u hupc
  have hregs : RegsPreserved writeNarrClob s u := SymState.regsPreserved wnPres0 s _
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  refine ⟨_, Steps.of_eq (hst.trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp only [MachineState.getMem_setPC, hu, SymState.toState_getMem, wnSym0.res, memEval,
      Addr.eval, E.eval, BinOp.eval, h5, haddr0, haddr8, haddr16, haddr24]
    rw [if_neg (hne _ _ (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
      if_neg (hne _ _ (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
      if_neg (hne _ _ (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)), ite_true]
  · simp only [MachineState.getMem_setPC, hu, SymState.toState_getMem, wnSym0.res, memEval,
      Addr.eval, E.eval, BinOp.eval, h5, haddr0, haddr8, haddr16, haddr24]
    rw [if_neg (hne _ _ (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
      if_neg (hne _ _ (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)), ite_true]
  · simp only [MachineState.getMem_setPC, hu, SymState.toState_getMem, wnSym0.res, memEval,
      Addr.eval, E.eval, BinOp.eval, h5, haddr0, haddr8, haddr16, haddr24]
    rw [if_neg (hne _ _ (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)), ite_true]
  · simp only [MachineState.getMem_setPC, hu, SymState.toState_getMem, wnSym0.res, memEval,
      Addr.eval, E.eval, BinOp.eval, h5, haddr0, haddr8, haddr16, haddr24]
    rw [ite_true]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a ha
    rw [MachineState.getMem_setPC]
    apply SymState.memEqOutside (ranges := [(0x2000 + 32 * idx, 0x2000 + 32 * idx + 32)]) s _ (by
      intro kv hkv addr had
      have hdisj := had (0x2000 + 32 * idx, 0x2000 + 32 * idx + 32) List.mem_cons_self
      simp only [wnSym0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval, E.eval, BinOp.eval, h5, haddr0, haddr8, haddr16, haddr24];
         exact hne _ _ (by simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    exact ha

/-! ============================================================================
    3. `store_child` (`17` insns): write `(cur=a4..a6, sib=t3..t5)` into `CHILD`
    ============================================================================ -/

private def scBlkBr : List (BitVec 32) := (storeChildCode.drop 0).take 3
private def scBlkL  : List (BitVec 32) := (storeChildCode.drop 3).take 6
private def scBlkR  : List (BitVec 32) := (storeChildCode.drop 10).take 6

set_option maxRecDepth 100000 in shrincs_block scSymBr := symRun {} scBlkBr 0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block scSymL  := symRun {} scBlkL  0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block scSymR  := symRun {} scBlkR  0x1000#64 10

private theorem scIndepBr : allPcIndep scBlkBr = true := rfl
private theorem scIndepL  : allPcIndep scBlkL  = true := rfl
private theorem scIndepR  : allPcIndep scBlkR  = true := rfl

def storeChildClob : List Reg := [.x5]
private theorem scPresBr : regFilePreserved storeChildClob scSymBr.res.st.regs = true := rfl
private theorem scPresL  : regFilePreserved storeChildClob scSymL.res.st.regs = true := rfl
private theorem scPresR  : regFilePreserved storeChildClob scSymR.res.st.regs = true := rfl
private theorem scMemNilBr : scSymBr.res.st.mem = [] := rfl

theorem storeChild_spec {image : Image} {base : Word}
    (hcode : CodeAt image base storeChildCode) (s : MachineState) (hpc : s.pc = base)
    (cur sib : Node) (isRight : Bool)
    (ha0 : s.getReg .x10 = if isRight then 1#64 else 0#64)
    (hc0 : s.getReg .x14 = nodeLo0 cur) (hc1 : s.getReg .x15 = nodeLo1 cur)
    (hc2 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (hs0 : s.getReg .x28 = nodeLo0 sib) (hs1 : s.getReg .x29 = nodeLo1 sib)
    (hs2 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit sib)) :
    ∃ t : MachineState,
      Steps image s 10 10 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      ChildAt t (if isRight then sib else cur) (if isRight then cur else sib) ∧
      RegsPreserved storeChildClob s t ∧
      MemEqOutside [(0x1380, 0x13C0)] s t := by
  have hsubBr : CodeAt image base scBlkBr := by
    have := CodeAt.sub hcode 0 3 (by decide); simpa [scBlkBr] using this
  have hstBr := symRun_reloc scSymBr scIndepBr hsubBr s hpc trivial
  set u := scSymBr.res.st.toState s (scSymBr.res.pc.eval s + (base - 0x1000#64)) with hu
  have hu5 : u.getReg .x5 = ADDR_CHILD := by
    simp only [hu, SymState.toState_getReg, scSymBr.res, RegFile.get, E.eval, ADDR_CHILD]
  have hregsBr : RegsPreserved storeChildClob s u := SymState.regsPreserved scPresBr s _
  have hmemBr : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil scMemNilBr s _
  have hu14 : u.getReg .x14 = nodeLo0 cur := (hregsBr .x14 (by decide)).trans hc0
  have hu15 : u.getReg .x15 = nodeLo1 cur := (hregsBr .x15 (by decide)).trans hc1
  have hu16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) := (hregsBr .x16 (by decide)).trans hc2
  have hu28 : u.getReg .x28 = nodeLo0 sib := (hregsBr .x28 (by decide)).trans hs0
  have hu29 : u.getReg .x29 = nodeLo1 sib := (hregsBr .x29 (by decide)).trans hs1
  have hu30 : u.getReg .x30 = BitVec.ofNat 64 (nodeHiBit sib) := (hregsBr .x30 (by decide)).trans hs2
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  cases isRight with
  | false =>
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu, SymState.toState_pc, scSymBr.res, E.eval, CmpOp.eval, ha0]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 3))
    have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) scBlkL :=
      CodeAt.sub hcode 3 6 (by decide)
    have hoblL : scSymL.res.obligs u := by
      simp only [Result.obligs, scSymL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hu5, ADDR_CHILD, accessValid, rangeValid, MEMORY_BYTES]
      decide
    have hstL := symRun_reloc scSymL scIndepL hsubL u hupc hoblL
    set v := scSymL.res.st.toState u (scSymL.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64)) with hv
    have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 9) := by
      simp only [hv, SymState.toState_pc, scSymL.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 3)) (BitVec.ofNat 64 (4 * 6))
    have hret := Steps.of_ret hcode 9 rfl v hvpc
    have hregsL : RegsPreserved storeChildClob u v := SymState.regsPreserved scPresL u _
    have hregsAll : RegsPreserved storeChildClob s v := hregsBr.trans hregsL (fun _ h => h) (fun _ h => h)
    refine ⟨_, Steps.of_eq ((hstBr.trans hstL).trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_⟩
    · change v.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)]
    · constructor <;> refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [MachineState.getMem_setPC, hv, SymState.toState_getMem, scSymL.res, memEval,
          Addr.eval, E.eval, hu5, ADDR_CHILD, hu14, hu15, hu16, hu28, hu29, hu30, BitVec.add_zero,
          show (0x1380#64 + 8#64 = 0x1388#64) from rfl,
          show (0x1380#64 + 16#64 = 0x1390#64) from rfl,
          show (0x1380#64 + 32#64 = 0x13a0#64) from rfl,
          show (0x13a0#64 + 8#64 = 0x13a8#64) from rfl,
          show (0x13a0#64 + 16#64 = 0x13b0#64) from rfl,
          show (0x1380#64 + 40#64 = 0x13a8#64) from rfl,
          show (0x1380#64 + 48#64 = 0x13b0#64) from rfl,
          Bool.false_eq_true, ite_true, ite_false]; repeat rw [if_neg (by decide)])
    · intro r hr; rw [MachineState.getReg_setPC]; exact hregsAll r hr
    · intro a ha
      rw [MachineState.getMem_setPC]
      have hm : MemEqOutside [(0x1380, 0x13C0)] u v := SymState.memEqOutside u _ (by
        intro kv hkv addr had
        have hdisj := had (0x1380, 0x13C0) List.mem_cons_self
        simp only [scSymL.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval, E.eval, hu5, ADDR_CHILD];
           exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
      exact (hm a ha).trans (hmemBr a)
  | true =>
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 10) := by
      simp only [hu, SymState.toState_pc, scSymBr.res, E.eval, CmpOp.eval, ha0]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 10))
    have hsubR : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) scBlkR :=
      CodeAt.sub hcode 10 6 (by decide)
    have hoblR : scSymR.res.obligs u := by
      simp only [Result.obligs, scSymR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hu5, ADDR_CHILD, accessValid, rangeValid, MEMORY_BYTES]
      decide
    have hstR := symRun_reloc scSymR scIndepR hsubR u hupc hoblR
    set v := scSymR.res.st.toState u (scSymR.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64)) with hv
    have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 16) := by
      simp only [hv, SymState.toState_pc, scSymR.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) (BitVec.ofNat 64 (4 * 6))
    have hret := Steps.of_ret hcode 16 rfl v hvpc
    have hregsR : RegsPreserved storeChildClob u v := SymState.regsPreserved scPresR u _
    have hregsAll : RegsPreserved storeChildClob s v := hregsBr.trans hregsR (fun _ h => h) (fun _ h => h)
    refine ⟨_, Steps.of_eq ((hstBr.trans hstR).trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_⟩
    · change v.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)]
    · constructor <;> refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [MachineState.getMem_setPC, hv, SymState.toState_getMem, scSymR.res, memEval,
          Addr.eval, E.eval, hu5, ADDR_CHILD, hu14, hu15, hu16, hu28, hu29, hu30, BitVec.add_zero,
          show (0x1380#64 + 8#64 = 0x1388#64) from rfl,
          show (0x1380#64 + 16#64 = 0x1390#64) from rfl,
          show (0x1380#64 + 32#64 = 0x13a0#64) from rfl,
          show (0x13a0#64 + 8#64 = 0x13a8#64) from rfl,
          show (0x13a0#64 + 16#64 = 0x13b0#64) from rfl,
          show (0x1380#64 + 40#64 = 0x13a8#64) from rfl,
          show (0x1380#64 + 48#64 = 0x13b0#64) from rfl,
          ite_true]; repeat rw [if_neg (by decide)])
    · intro r hr; rw [MachineState.getReg_setPC]; exact hregsAll r hr
    · intro a ha
      rw [MachineState.getMem_setPC]
      have hm : MemEqOutside [(0x1380, 0x13C0)] u v := SymState.memEqOutside u _ (by
        intro kv hkv addr had
        have hdisj := had (0x1380, 0x13C0) List.mem_cons_self
        simp only [scSymR.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval, E.eval, hu5, ADDR_CHILD];
           exact hne _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
      exact (hm a ha).trans (hmemBr a)

/-! ============================================================================
    4. `hash_pair` (`20` insns): 1-block pair `HASH` query `(left, right)` → `HOUT`
    ============================================================================ -/

private def hpBlk0 : List (BitVec 32) := (hashPairCode.drop 0).take 18
set_option maxRecDepth 100000 in shrincs_block hpSym0 := symRun {} hpBlk0 0x1000#64 24
private theorem hpIndep0 : allPcIndep hpBlk0 = true := rfl

def hashPairClob : List Reg := [.x5, .x6, .x10, .x11, .x12]
private theorem hpPres0 : regFilePreserved hashPairClob hpSym0.res.st.regs = true := rfl

def pairQuery (w0Base tree : Nat) (left right : Node) : Query :=
  mkQuery 1 (by decide) fun j =>
    match j with
    | 0 => BitVec.ofNat 64 (w0Base + nodeHiBit left * 2 ^ 40 + nodeHiBit right * 2 ^ 41)
    | 1 => BitVec.ofNat 64 tree
    | 2 => nodeLo0 left
    | 3 => nodeLo1 left
    | 4 => nodeLo0 right
    | 5 => nodeLo1 right
    | _ => 0

theorem hashPair_spec {image : Image} {base : Word}
    (hcode : CodeAt image base hashPairCode) (s : MachineState) (hpc : s.pc = base)
    (w0Base tree : Nat) (hw0 : w0Base < 2 ^ 40) (left right : Node)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 w0Base)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (hl0 : s.getReg .x14 = nodeLo0 left) (hl1 : s.getReg .x15 = nodeLo1 left)
    (hl2 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left))
    (hr0 : s.getReg .x28 = nodeLo0 right) (hr1 : s.getReg .x29 = nodeLo1 right)
    (hr2 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit right)) :
    SimRun image s (HashSpec.query (pairQuery w0Base tree left right)) 20
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashPairClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsub0 : CodeAt image base hpBlk0 := by
    have := CodeAt.sub hcode 0 18 (by decide); simpa [hpBlk0] using this
  have hobl0 : hpSym0.res.obligs s := trivial
  have hst0 := symRun_reloc hpSym0 hpIndep0 hsub0 s hpc hobl0
  set u := hpSym0.res.st.toState s (hpSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu, SymState.toState_pc, hpSym0.res, E.eval]
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 18))
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 18 0x00000073#32 (by decide) u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp only [hu, SymState.toState_getReg, hpSym0.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp only [hu, SymState.toState_getReg, hpSym0.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp only [hu, SymState.toState_getReg, hpSym0.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp only [hu, SymState.toState_getReg, hpSym0.res, RegFile.get, E.eval, ADDR_HOUT]
  have hhv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hlhb : nodeHiBit left < 2 := by unfold nodeHiBit; split_ifs <;> omega
  have hrhb : nodeHiBit right < 2 := by unfold nodeHiBit; split_ifs <;> omega
  have hw0eq : (s.getReg .x10 ||| (s.getReg .x16 <<< 40)) ||| (s.getReg .x30 <<< 41) =
      BitVec.ofNat 64 (w0Base + nodeHiBit left * 2 ^ 40 + nodeHiBit right * 2 ^ 41) := by
    rw [ha0, hl2, hr2]
    rw [bv_or_shift_eq_add hw0 (by decide) (by omega)]
    rw [bv_or_shift_eq_add (by omega : w0Base + nodeHiBit left * 2 ^ 40 < 2 ^ 41) (by decide) (by omega)]
  have hq : hashInput u = pairQuery w0Base tree left right := by
    rw [hashInput_eq_mkQuery u ADDR_HBUF 1 (by decide) hu10 hu11 (by decide) (by decide)]
    apply mkQuery_congr; intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [hu, hpSym0.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 0) = 0x1000#64) from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 1) = 0x1008#64) from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 2) = 0x1010#64) from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 3) = 0x1018#64) from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 4) = 0x1020#64) from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 5) = 0x1028#64) from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 6) = 0x1030#64) from rfl,
          show (0x1000#64 + BitVec.ofNat 64 (8 * 7) = 0x1038#64) from rfl]
       repeat first | rw [if_pos rfl] | rw [if_neg (by decide)]) <;>
      first | exact ha1 | exact hl0 | exact hl1 | exact hr0 | exact hr1 | rfl |
        (simp only [show (40#64 : Word).toNat % 64 = 40 from rfl,
          show (41#64 : Word).toNat % 64 = 41 from rfl]; exact hw0eq)
  have hhash := SimRun.of_hash hf_ec hu5 hhv hq
  have hregs0 : RegsPreserved hashPairClob s u := SymState.regsPreserved hpPres0 s _
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  have hmem0 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s u := SymState.memEqOutside s _ (by
    intro kv hkv addr had
    have hdisj := had (0x1000, 0x1040) (by simp)
    simp only [hpSym0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; exact hne _ _ (by simp only [BitVec.toNat_ofNat]; omega)))
  have hrun := (SimRun.steps_then hst0 hhash).then_steps (fun v ans c ⟨_, ⟨hv_eq, _⟩, _, _⟩ _ => by
    have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 19) := by
      rw [hv_eq]; change u.pc + 4#64 = _; rw [hupc, BitVec.add_assoc]; rfl
    exact Steps.of_ret hcode 19 rfl v hvpc)
  refine hrun.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c0, ⟨hv_eq, hc0_eq⟩, _, hc1_eq⟩, _, ht_eq, hc_eq⟩ _
  subst hv_eq hc0_eq hc1_eq ht_eq hc_eq
  have hwh := writeHash_getMem_eq u ans
  rw [hu12] at hwh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs0 .x1 (by decide)]
  · simpa [MachineState.getMem_setPC] using hwh.1
  · simpa [MachineState.getMem_setPC] using hwh.2.1
  · simpa [MachineState.getMem_setPC] using hwh.2.2.1
  · simpa [MachineState.getMem_setPC] using hwh.2.2.2
  · intro r hr
    rw [MachineState.getReg_setPC, writeHash_getReg]
    exact hregs0 r hr
  · intro a ha
    rw [MachineState.getMem_setPC]
    have hdisj := ha (0x1200, 0x1220) (by simp)
    rw [writeHash_getMem_ne u ans a
      (by rw [hu12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
      (by rw [hu12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
      (by rw [hu12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))
      (by rw [hu12]; exact hne _ _ (by simp [ADDR_HOUT]; omega))]
    exact hmem0 a ha

end ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
