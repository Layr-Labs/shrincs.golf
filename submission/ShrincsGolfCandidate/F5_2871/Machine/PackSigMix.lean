import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers
import ShrincsGolfCandidate.F5_2871.CtrMix

/-!
# n2850: `pk_mix` — the mixed-radix part of the `pack_sig` tail (msign, ercument tree, Radix-19)

`pack_sig[111]` jumps to `pk_mix` (msign `n2851/msign/mk_images_2851.py`, `SG_CODE_pk_mix`, 88 words @0x2f64):
```
[0..1]    t4 = MIDBUF + 119;  [2] lbu t4 (remMid byte);  [3] andi t4, 63
[4..31]   t0 = ADDR_TAIL, t3 = ADDR_SALT; limbs 0..4 := topBits = remMid + 2^6 * salt
          (r0 = s0 << 6 | remMid, r1 = s1 << 6 | s0 >> 58, r2 = s2 << 6 | s1 >> 58); t1 = TAIL+40, t2 = TAIL+256
[32..34]  pk_zero: limbs 5..31 := 0
[35..43]  t1 = [NARR[169].hi] >>> 32; a1 = t1 / T_3; a0 = M_3   [44] jal muladd_u32   (l = 3)
[45..54]  l = 2, [55..64] l = 1, [65..74] l = 0
[75..79]  s1 = DATA_BASE + 384; s2 = ADDR_CTRS + 24; s3 = 4
[80..86]  pk_loop: a0 = cap l; a1 = ctr l; jal muladd_u32; s1 -= 128; s2 -= 8; s3 -= 1; bne   (l = 3..0)
[87]      j pack_sig[168]
```
Result: `TailLimbsHold t (ctrPack c + CTR_PROD * digitPack d topBits)` with `topBits = remMid + 64 * salt`
(`remMid = MIDBUF[119] % 64`), `d l = hi_l / 2^32 / T_l`, `T = 46611/46611/40393/33093`,
`rankM = 2880/2880/3323/4056`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.CtrMix
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ### Arithmetic -/

/-- Chain value after `k` cap steps (layers `3, 2, ..` in turn), starting from `n0`. -/
def mixIter (n0 : Nat) (c : Fin 4 → Nat) : Nat → Nat
  | 0 => n0
  | k + 1 => mixIter n0 c k * htCtrCap ⟨3 - k % 4, by omega⟩ + c ⟨3 - k % 4, by omega⟩

theorem mixIter_succ (n0 : Nat) (c : Fin 4 → Nat) (k : Nat) (hk : k < 4) :
    mixIter n0 c (k + 1) = mixIter n0 c k * htCtrCap ⟨3 - k, by omega⟩ + c ⟨3 - k, by omega⟩ := by
  show mixIter n0 c k * htCtrCap ⟨3 - k % 4, _⟩ + c ⟨3 - k % 4, _⟩ = _
  simp only [Nat.mod_eq_of_lt hk]

theorem mixIter_four (n0 : Nat) (c : Fin 4 → Nat) : mixIter n0 c 4 = ctrPack c + CTR_PROD * n0 := by
  rw [mixIter_succ _ _ 3 (by decide), mixIter_succ _ _ 2 (by decide), mixIter_succ _ _ 1 (by decide),
    mixIter_succ _ _ 0 (by decide)]
  show (((n0 * htCtrCap ⟨3, _⟩ + c ⟨3, _⟩) * htCtrCap ⟨2, _⟩ + c ⟨2, _⟩) * htCtrCap ⟨1, _⟩ + c ⟨1, _⟩) *
      htCtrCap ⟨0, _⟩ + c ⟨0, _⟩ = _
  unfold ctrPack CTR_PROD
  ring

/-! ### Blocks -/

private def pmBlkA : List (BitVec 32) := (SG_CODE_pk_mix.drop 0).take 2
private def pmBlkRaw : List (BitVec 32) := (SG_CODE_pk_mix.drop 3).take 29
private def pmBlkZ : List (BitVec 32) := (SG_CODE_pk_mix.drop 32).take 3
private def pmBlkM3 : List (BitVec 32) := (SG_CODE_pk_mix.drop 35).take 9
private def pmBlkM2 : List (BitVec 32) := (SG_CODE_pk_mix.drop 45).take 9
private def pmBlkM1 : List (BitVec 32) := (SG_CODE_pk_mix.drop 55).take 9
private def pmBlkM0 : List (BitVec 32) := (SG_CODE_pk_mix.drop 65).take 9
private def pmBlkInit : List (BitVec 32) := (SG_CODE_pk_mix.drop 75).take 5
private def pmBlkLd : List (BitVec 32) := (SG_CODE_pk_mix.drop 80).take 2
private def pmBlkStep : List (BitVec 32) := (SG_CODE_pk_mix.drop 83).take 4
private def pmBlkOut : List (BitVec 32) := (SG_CODE_pk_mix.drop 87).take 1

shrincs_block pmSymA := symRun {} pmBlkA 0x1000#64 4
shrincs_block pmSymRaw := symRun {} pmBlkRaw 0x1000#64 33
shrincs_block pmSymZ := symRun {} pmBlkZ 0x1000#64 6
shrincs_block pmSymM3 := symRun {} pmBlkM3 0x1000#64 12
shrincs_block pmSymM2 := symRun {} pmBlkM2 0x1000#64 12
shrincs_block pmSymM1 := symRun {} pmBlkM1 0x1000#64 12
shrincs_block pmSymM0 := symRun {} pmBlkM0 0x1000#64 12
shrincs_block pmSymInit := symRun {} pmBlkInit 0x1000#64 8
shrincs_block pmSymLd := symRun {} pmBlkLd 0x1000#64 5
shrincs_block pmSymStep := symRun {} pmBlkStep 0x1000#64 6
shrincs_block pmSymOut := symRun {} pmBlkOut 0x1000#64 3

private theorem pmIndepA : allPcIndep pmBlkA = true := by decide
private theorem pmIndepRaw : allPcIndep pmBlkRaw = true := by decide
private theorem pmIndepZ : allPcIndep pmBlkZ = true := by decide
private theorem pmIndepM3 : allPcIndep pmBlkM3 = true := by decide
private theorem pmIndepM2 : allPcIndep pmBlkM2 = true := by decide
private theorem pmIndepM1 : allPcIndep pmBlkM1 = true := by decide
private theorem pmIndepM0 : allPcIndep pmBlkM0 = true := by decide
private theorem pmIndepInit : allPcIndep pmBlkInit = true := by decide
private theorem pmIndepLd : allPcIndep pmBlkLd = true := by decide
private theorem pmIndepStep : allPcIndep pmBlkStep = true := by decide
private theorem pmIndepOut : allPcIndep pmBlkOut = true := by decide

private theorem pmMemNilA : pmSymA.res.st.mem = [] := rfl
private theorem pmMemNilM3 : pmSymM3.res.st.mem = [] := rfl
private theorem pmMemNilM2 : pmSymM2.res.st.mem = [] := rfl
private theorem pmMemNilM1 : pmSymM1.res.st.mem = [] := rfl
private theorem pmMemNilM0 : pmSymM0.res.st.mem = [] := rfl
private theorem pmMemNilInit : pmSymInit.res.st.mem = [] := rfl
private theorem pmMemNilLd : pmSymLd.res.st.mem = [] := rfl
private theorem pmMemNilStep : pmSymStep.res.st.mem = [] := rfl
private theorem pmMemNilOut : pmSymOut.res.st.mem = [] := rfl

private theorem pmStepsLd : pmSymLd.res.steps = 2 ∧ pmSymLd.res.cycles = 2 := ⟨rfl, rfl⟩
private theorem pmStepsStep : pmSymStep.res.steps = 4 ∧ pmSymStep.res.cycles = 4 := ⟨rfl, rfl⟩

private theorem pmCode (k n : Nat) (blk : List (BitVec 32)) (h : blk = (SG_CODE_pk_mix.drop k).take n)
    (hle : k + n ≤ 88) : CodeAt signImage (SG_PC_pk_mix + BitVec.ofNat 64 (4 * k)) blk := by
  rw [h]; exact CodeAt.sub codeAt_SG_pk_mix k n hle

private theorem bv_succ_add_neg1 (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 from (bv_ofNat_add n 1).symm,
    BitVec.add_assoc, show (1#64 : Word) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]

private theorem cap32 (l : Fin 4) : htCtrCap l < 2 ^ 32 := by fin_cases l <;> decide

/-! ### Raw limbs: `topBits = remMid + 2^6 * salt` (135 bits) in limbs 0..4 -/

/-- `(x <<< 6) ||| c` with `c < 2^6` is an addition. -/
private theorem shl6_or_toNat (x c : Word) (hc : c.toNat < 64) :
    ((x <<< 6) ||| c).toNat = x.toNat * 64 % 2 ^ 64 + c.toNat := by
  have hand : (x <<< 6) &&& c = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h6 : i < 6
    · simp [h6]
    · have hci : c.getLsbD i = false := by
        rw [← BitVec.testBit_toNat]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hc
          (le_trans (by decide : (64 : Nat) ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))))
      simp [hci]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hx := x.isLt
  omega

private theorem salt_lo_toNat (salt : BitVec 129) : (salt.extractLsb' 0 64).toNat = salt.toNat % 2 ^ 64 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

private theorem salt_mid_toNat (salt : BitVec 129) :
    (salt.extractLsb' 64 64).toNat = salt.toNat / 2 ^ 64 % 2 ^ 64 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem salt_top_toNat (salt : BitVec 129) :
    ((salt.extractLsb' 128 1).zeroExtend 64).toNat = salt.toNat / 2 ^ 128 := by
  have hx := salt.isLt
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem shr58_toNat (x : Word) : (x >>> 58).toNat = x.toNat / 2 ^ 58 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem shr58_lt (x : Word) : (x >>> 58).toNat < 64 := by
  rw [shr58_toNat]; have := x.isLt; omega

private theorem pm_limb0 (salt : BitVec 129) (rmw : Word) (hrm : rmw.toNat < 64) :
    (((salt.extractLsb' 0 64 <<< 6) ||| rmw) <<< 32) >>> 32 =
      BitVec.ofNat 64 (((rmw.toNat + 64 * salt.toNat) / 2 ^ (32 * 0)) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ 32 (by decide), shl6_or_toNat _ _ hrm, salt_lo_toNat,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.div_one]
  omega

private theorem pm_limb1 (salt : BitVec 129) (rmw : Word) (hrm : rmw.toNat < 64) :
    ((salt.extractLsb' 0 64 <<< 6) ||| rmw) >>> 32 =
      BitVec.ofNat 64 (((rmw.toNat + 64 * salt.toNat) / 2 ^ (32 * 1)) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, shl6_or_toNat _ _ hrm, salt_lo_toNat,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

private theorem pm_limb2 (salt : BitVec 129) (rmw : Word) (hrm : rmw.toNat < 64) :
    (((salt.extractLsb' 64 64 <<< 6) ||| (salt.extractLsb' 0 64 >>> 58)) <<< 32) >>> 32 =
      BitVec.ofNat 64 (((rmw.toNat + 64 * salt.toNat) / 2 ^ (32 * 2)) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ 32 (by decide), shl6_or_toNat _ _ (shr58_lt _), shr58_toNat, salt_mid_toNat, salt_lo_toNat,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow]
  omega

private theorem pm_limb3 (salt : BitVec 129) (rmw : Word) (hrm : rmw.toNat < 64) :
    ((salt.extractLsb' 64 64 <<< 6) ||| (salt.extractLsb' 0 64 >>> 58)) >>> 32 =
      BitVec.ofNat 64 (((rmw.toNat + 64 * salt.toNat) / 2 ^ (32 * 3)) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, shl6_or_toNat _ _ (shr58_lt _), shr58_toNat,
    salt_mid_toNat, salt_lo_toNat, bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

private theorem pm_limb4 (salt : BitVec 129) (rmw : Word) (hrm : rmw.toNat < 64) :
    (((salt.extractLsb' 128 1).zeroExtend 64 <<< 6) ||| (salt.extractLsb' 64 64 >>> 58)) =
      BitVec.ofNat 64 (((rmw.toNat + 64 * salt.toNat) / 2 ^ (32 * 4)) % 2 ^ 32) := by
  have hx := salt.isLt
  apply BitVec.eq_of_toNat_eq
  rw [shl6_or_toNat _ _ (shr58_lt _), shr58_toNat, salt_top_toNat, salt_mid_toNat,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  simp only [Nat.reduceMul, Nat.reducePow] at hx ⊢
  omega

/-- `divu (hi >>> 32) T` = the rank digit of a cleared node. -/
private theorem divu_digit (hi : Word) (T : Nat) (hT0 : 0 < T) (hT : T < 2 ^ 32) :
    rv64_divu (hi >>> 32) (BitVec.ofNat 64 T) = BitVec.ofNat 64 (hi.toNat / 2 ^ 32 / T) := by
  have hq : hi.toNat / 2 ^ 32 / T < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) hi.isLt)
  apply BitVec.eq_of_toNat_eq
  rw [rv64_divu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt (n := T) (by omega)]; omega),
    bv_ofNat_toNat_of_lt (n := T) (by omega), bv_ofNat_toNat_of_lt (n := hi.toNat / 2 ^ 32 / T) hq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ### `pk_zero` (`[32..34]`) -/

private theorem pm_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 27) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 32) →
      s.getReg .x6 = ADDR_TAIL + BitVec.ofNat 64 (8 * (5 + i)) →
      s.getReg .x7 = ADDR_TAIL + 256#64 →
      ∃ t, Steps signImage s (3 * rem) (3 * rem) t ∧
        t.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 35) ∧
        (∀ k : Nat, 5 + i ≤ k → k < 32 → t.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k)) = 0#64) ∧
        RegsPreserved [.x6] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat + 8 * (5 + i), ADDR_TAIL.toNat + 256)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h6 h7
    have hi_lt : i < 28 := by omega
    have hobl : pmSymZ.res.obligs s := by
      simp only [Result.obligs, pmSymZ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc pmSymZ pmIndepZ (pmCode 32 3 pmBlkZ rfl (by decide)) s hpc hobl
    set s1 := pmSymZ.res.st.toState s (pmSymZ.res.pc.eval s + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x6] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : MemEqOutside [(ADDR_TAIL.toNat + 8 * (5 + i), ADDR_TAIL.toNat + 8 * (5 + i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_TAIL.toNat + 8 * (5 + i), ADDR_TAIL.toNat + 8 * (5 + i + 1)) (by simp)
      simp only [pmSymZ.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h6, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs1_z : s1.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * (5 + i))) = 0#64 := by
      rw [hs1, SymState.toState_getMem]; simp only [pmSymZ.res, memEval, Addr.eval, E.eval, h6, BitVec.add_zero, ↓reduceIte]
    have hnext : ADDR_TAIL + BitVec.ofNat 64 (8 * (5 + i)) + 8#64 = ADDR_TAIL + BitVec.ofNat 64 (8 * (5 + (i + 1))) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_TAIL, BitVec.toNat_add]; omega
    have hcmp : (ADDR_TAIL + BitVec.ofNat 64 (8 * (5 + i)) + 8#64).ult (ADDR_TAIL + 256#64) = decide (i + 1 < 27) := by
      rw [hnext, bv_ult_eq]; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 27 <;> (simp [hlt]; omega)
    have hst3 : pmSymZ.res.steps = 3 ∧ pmSymZ.res.cycles = 3 := ⟨rfl, rfl⟩
    cases m with
    | zero =>
      have hs1_pc : s1.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 35) := by
        rw [hs1, SymState.toState_pc]; simp only [pmSymZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h6, h7, hcmp, show ¬ (i + 1 < 27) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      refine ⟨s1, Steps.of_eq hst (by rw [hst3.1]) (by rw [hst3.2]), hs1_pc, ?_, hreg1, ?_⟩
      · intro k hk1 hk2; have hkEq : k = 5 + i := by omega
        subst hkEq; exact hs1_z
      · exact hmem1.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * (5 + i), ADDR_TAIL.toNat + 256) (by simp); omega)
    | succ m' =>
      have hs1_pc : s1.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 32) := by
        rw [hs1, SymState.toState_pc]; simp only [pmSymZ.res, E.eval, BinOp.eval, CmpOp.eval,
          h6, h7, hcmp, show i + 1 < 27 by omega, decide_true, ↓reduceIte]; decide
      obtain ⟨t, hstT, htpc, htz, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [pmSymZ.res, RegFile.get, E.eval, BinOp.eval, h6, hnext])
          (by rw [hreg1 .x7 (by decide), h7])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by rw [hst3.1]; omega) (by rw [hst3.2]; omega),
        htpc, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hgt : 5 + (i + 1) ≤ k
        · exact htz k hgt hk2
        · have hkEq : k = 5 + i := by omega
          subst hkEq
          rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
          exact hs1_z
      · refine (hmem1.mono ?_).trans (hmemT.mono ?_) <;>
          (intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
           have h0 := ha (ADDR_TAIL.toNat + 8 * (5 + i), ADDR_TAIL.toNat + 256) (by simp); omega)

/-! ### `pk_loop` (`[80..86]`, 4 iterations) -/

def pkMixClob : List Reg := [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x18, .x19, .x28, .x29, .x30]

/-- `[35..36]`: `a0 = HT_PARAMS[3-i].cap`, `a1 = ctr (3-i)`. -/
private theorem pm_ld (c : Fin 4 → Nat) (i : Nat) (hi4 : i < 4) (s : MachineState)
    (hpc : s.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 80))
    (h9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (3 - i)))
    (h18 : s.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * (3 - i)))
    (hro : RodataAt s)
    (hctr : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (c l)) :
    ∃ s1, Steps signImage s 2 2 s1 ∧
      s1.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 82) ∧
      s1.getReg .x10 = BitVec.ofNat 64 (htCtrCap ⟨3 - i, by omega⟩) ∧
      s1.getReg .x11 = BitVec.ofNat 64 (c ⟨3 - i, by omega⟩) ∧
      RegsPreserved [.x10, .x11] s s1 ∧ (∀ a, s1.getMem a = s.getMem a) := by
  have hl3 : 3 - i < 4 := by omega
  have hcapl : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * (3 - i) + 8 * 13)) =
      BitVec.ofNat 64 (htCtrCap ⟨3 - i, hl3⟩) := by
    have h := hro.htParam ⟨3 - i, hl3⟩ ⟨13, by decide⟩
    exact h
  have h104 : DATA_BASE + BitVec.ofNat 64 (128 * (3 - i)) + 104#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * (3 - i) + 8 * 13) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hobl : pmSymLd.res.obligs s := by
    simp only [Result.obligs, pmSymLd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, h18, h104, BitVec.add_zero]
    refine ⟨?_, ?_⟩ <;>
      (apply accessValid_of_nat <;> (simp only [DATA_BASE, ADDR_CTRS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hstL := symRun_reloc pmSymLd pmIndepLd (pmCode 80 2 pmBlkLd rfl (by decide)) s hpc hobl
  set s1 := pmSymLd.res.st.toState s (pmSymLd.res.pc.eval s + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 80)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 82) := by
    rw [hs1, SymState.toState_pc]; simp only [pmSymLd.res, E.eval]; decide
  have hreg1 : RegsPreserved [.x10, .x11] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil pmMemNilLd s _
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (htCtrCap ⟨3 - i, hl3⟩) := by
    rw [hs1, SymState.toState_getReg]
    simp only [pmSymLd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h9, h104, hcapl]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (c ⟨3 - i, hl3⟩) := by
    rw [hs1, SymState.toState_getReg]
    simp only [pmSymLd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, BitVec.add_zero]
    exact hctr ⟨3 - i, hl3⟩
  exact ⟨s1, Steps.of_eq hstL pmStepsLd.1 pmStepsLd.2, hs1_pc, hs1_10, hs1_11, hreg1, hmem1⟩

private theorem pm_fetch82 (s : MachineState) (hpc : s.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 82)) :
    fetch signImage s = some (.base (.JAL .x1 (-5320#21))) := by
  rw [CodeAt.fetch_at codeAt_SG_pk_mix 82 0xb39fe0ef#32 rfl s hpc]; rfl

private theorem pm_tgt82 : SG_PC_pk_mix + BitVec.ofNat 64 (4 * 82) + signExtend21 (-5320#21) = 0x1658#64 := by
  decide

private theorem pm_ret82 :
    (SG_PC_pk_mix + BitVec.ofNat 64 (4 * 82) + 4#64) &&& ~~~1#64 = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 83) := by
  decide

/-- `[35..37]` + `muladd_u32`: one cap step, from the loop head to `[38]`. -/
private theorem pm_call (n0 : Nat) (c : Fin 4 → Nat) (hc : ∀ l, c l < htCtrCap l) (i : Nat) (hi4 : i < 4)
    (s : MachineState)
    (hpc : s.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 80))
    (h9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (3 - i)))
    (h18 : s.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * (3 - i)))
    (hro : RodataAt s)
    (hctr : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (c l))
    (htail : TailLimbsHold s (mixIter n0 c i)) :
    ∃ s3, Steps signImage s 297 393 s3 ∧
      s3.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 83) ∧
      TailLimbsHold s3 (mixIter n0 c (i + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s s3 ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s s3 := by
  obtain ⟨s1, hstL, hs1_pc, hs1_10, hs1_11, hreg1, hmem1⟩ := pm_ld c i hi4 s hpc h9 h18 hro hctr
  have hstJ := Steps.of_jal_ra (pm_fetch82 s1 hs1_pc)
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-5320#21)) with hs2
  have hs2_pc : s2.pc = 0x1658#64 := by
    change s1.pc + signExtend21 (-5320#21) = _; rw [hs1_pc]; exact pm_tgt82
  obtain ⟨s3, hstM, hs3_pc, hs3_tail, hregM, hmemM⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 s2 hs2_pc
      (mixIter n0 c i) (htCtrCap ⟨3 - i, by omega⟩) (c ⟨3 - i, by omega⟩) (htCtrCap_pos _) (cap32 _) (hc _)
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1_10])
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1_11])
      (fun k => by rw [hs2, jal_getMem, hmem1]; exact htail k)
  refine ⟨s3, Steps.of_eq ((hstL.trans hstJ).trans hstM) rfl rfl, ?_, ?_, ?_, ?_⟩
  · rw [hs3_pc, hs2, jal_getReg_x1, hs1_pc]; exact pm_ret82
  · rw [mixIter_succ n0 c i hi4]; exact hs3_tail
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, jal_getReg_ne _ _ _ hr1,
      hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha; rw [hmemM a ha, hs2, jal_getMem, hmem1]

private theorem pm_dec (i : Nat) (hi4 : i < 4) :
    BitVec.ofNat 64 (4 - i) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (i + 1)) := by
  rw [show 4 - i = (4 - (i + 1)) + 1 by omega, bv_succ_add_neg1]

private theorem pm_x9 (i : Nat) (hi3 : i < 3) :
    DATA_BASE + BitVec.ofNat 64 (128 * (3 - i)) + 0xffffffffffffff80#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * (3 - (i + 1))) := by
  rw [show 128 * (3 - i) = 128 * (3 - (i + 1)) + 128 by omega, ← bv_ofNat_add, BitVec.add_assoc,
    BitVec.add_assoc, show (BitVec.ofNat 64 128 : Word) + 0xffffffffffffff80#64 = 0#64 from rfl, BitVec.add_zero]

private theorem pm_x18 (i : Nat) (hi3 : i < 3) :
    ADDR_CTRS + BitVec.ofNat 64 (8 * (3 - i)) + 0xfffffffffffffff8#64 =
      ADDR_CTRS + BitVec.ofNat 64 (8 * (3 - (i + 1))) := by
  rw [show 8 * (3 - i) = 8 * (3 - (i + 1)) + 8 by omega, ← bv_ofNat_add, BitVec.add_assoc,
    BitVec.add_assoc, show (BitVec.ofNat 64 8 : Word) + 0xfffffffffffffff8#64 = 0#64 from rfl, BitVec.add_zero]

/-- `bne s3, zero` with `s3 = 4 - (i + 1)`. -/
private theorem pm_bne_last : (BitVec.ofNat 64 (4 - (3 + 1)) != 0#64) = false := by decide

private theorem pm_bne_more (i : Nat) (hi3 : i < 3) : (BitVec.ofNat 64 (4 - (i + 1)) != 0#64) = true := by
  rw [bne_iff_ne]; intro h
  have h' := congrArg BitVec.toNat h
  rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at h'; omega

/-- `[83..86]`: `s1 -= 128; s2 -= 8; s3 -= 1; bne s3, zero, pk_loop`. -/
private theorem pm_post (i : Nat) (hi4 : i < 4) (s3 : MachineState)
    (hpc : s3.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 83))
    (h9 : s3.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (3 - i)))
    (h18 : s3.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * (3 - i)))
    (h19 : s3.getReg .x19 = BitVec.ofNat 64 (4 - i)) :
    ∃ t, Steps signImage s3 4 4 t ∧
      t.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * (if i = 3 then 87 else 80)) ∧
      (i < 3 → t.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (3 - (i + 1))) ∧
        t.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * (3 - (i + 1)))) ∧
      t.getReg .x19 = BitVec.ofNat 64 (4 - (i + 1)) ∧
      RegsPreserved [.x9, .x18, .x19] s3 t ∧ (∀ a, t.getMem a = s3.getMem a) := by
  have hstS := symRun_reloc pmSymStep pmIndepStep (pmCode 83 4 pmBlkStep rfl (by decide)) s3 hpc
    (by simp [Result.obligs, pmSymStep.res, Oblig.all])
  set t := pmSymStep.res.st.toState s3 (pmSymStep.res.pc.eval s3 + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 83)) - 0x1000#64)) with ht
  have hreg4 : RegsPreserved [.x9, .x18, .x19] s3 t := SymState.regsPreserved (by decide) s3 _
  have hmem4 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil pmMemNilStep s3 _
  have ht19 : t.getReg .x19 = BitVec.ofNat 64 (4 - (i + 1)) := by
    rw [ht, SymState.toState_getReg]; simp only [pmSymStep.res, RegFile.get, E.eval, BinOp.eval, h19]
    exact pm_dec i hi4
  have hpcv : t.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * (if i = 3 then 87 else 80)) := by
    rw [ht, SymState.toState_pc]
    simp only [pmSymStep.res, E.eval, BinOp.eval, CmpOp.eval, h19, pm_dec i hi4]
    by_cases hi3 : i = 3
    · subst hi3
      rw [pm_bne_last, if_pos rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      decide
    · rw [pm_bne_more i (by omega), if_neg hi3]
      simp only [↓reduceIte]
      decide
  refine ⟨t, Steps.of_eq hstS pmStepsStep.1 pmStepsStep.2, hpcv, fun hi3 => ⟨?_, ?_⟩, ht19, hreg4, hmem4⟩
  · rw [ht, SymState.toState_getReg]; simp only [pmSymStep.res, RegFile.get, E.eval, BinOp.eval, h9]
    exact pm_x9 i hi3
  · rw [ht, SymState.toState_getReg]; simp only [pmSymStep.res, RegFile.get, E.eval, BinOp.eval, h18]
    exact pm_x18 i hi3

/-- One iteration at loop index `i < 4` (layer `3 - i`). -/
private theorem pm_iter (n0 : Nat) (c : Fin 4 → Nat) (hc : ∀ l, c l < htCtrCap l) (i : Nat) (hi4 : i < 4)
    (s : MachineState)
    (hpc : s.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 80))
    (h9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (3 - i)))
    (h18 : s.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * (3 - i)))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (4 - i))
    (hro : RodataAt s)
    (hctr : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (c l))
    (htail : TailLimbsHold s (mixIter n0 c i)) :
    ∃ t, Steps signImage s 301 397 t ∧
      t.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * (if i = 3 then 87 else 80)) ∧
      (i < 3 → t.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (3 - (i + 1))) ∧
        t.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * (3 - (i + 1)))) ∧
      t.getReg .x19 = BitVec.ofNat 64 (4 - (i + 1)) ∧
      TailLimbsHold t (mixIter n0 c (i + 1)) ∧
      RegsPreserved pkMixClob s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s t := by
  obtain ⟨s3, hstC, hs3_pc, hs3_tail, hregC, hmemC⟩ := pm_call n0 c hc i hi4 s hpc h9 h18 hro hctr htail
  obtain ⟨t, hstP, htpc, ht918, ht19, hregP, hmemP⟩ := pm_post i hi4 s3 hs3_pc
    ((hregC .x9 (by decide)).trans h9) ((hregC .x18 (by decide)).trans h18) ((hregC .x19 (by decide)).trans h19)
  refine ⟨t, Steps.of_eq (hstC.trans hstP) rfl rfl, htpc, ht918, ht19, fun k => ?_,
    hregC.trans hregP (fun r hm => reg_mem_of_subset rfl hm) (fun r hm => reg_mem_of_subset rfl hm),
    fun a ha => (hmemP a).trans (hmemC a ha)⟩
  rw [hmemP]; exact hs3_tail k

private theorem pm_loop (n0 : Nat) (c : Fin 4 → Nat) (hc : ∀ l, c l < htCtrCap l) :
    ∀ (n i : Nat) (_hin : i + n = 4) (_hpos : 0 < n) (s : MachineState),
      s.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 80) →
      s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (3 - i)) →
      s.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * (3 - i)) →
      s.getReg .x19 = BitVec.ofNat 64 (4 - i) →
      RodataAt s →
      (∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (c l)) →
      TailLimbsHold s (mixIter n0 c i) →
      ∃ t, Steps signImage s (301 * n) (397 * n) t ∧
        t.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 87) ∧
        TailLimbsHold t (mixIter n0 c (i + n)) ∧
        RegsPreserved pkMixClob s t ∧
        MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s t := by
  intro n
  induction n with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hin _ s hpc h9 h18 h19 hro hctr htail
    obtain ⟨t1, hst1, ht1pc, ht1_918, ht1_19, ht1tail, hreg1, hmem1⟩ :=
      pm_iter n0 c hc i (by omega) s hpc h9 h18 h19 hro hctr htail
    cases m with
    | zero =>
      have hi3 : i = 3 := by omega
      refine ⟨t1, Steps.of_eq hst1 (by omega) (by omega), by rw [ht1pc, if_pos hi3], ht1tail, hreg1, hmem1⟩
    | succ m' =>
      have hi3 : i ≠ 3 := by omega
      obtain ⟨ht1_9, ht1_18⟩ := ht1_918 (by omega)
      have hro1 : RodataAt t1 := hro.of_memEqOutside hmem1 (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_TAIL, RODATA_LO])
      have hctr1 : ∀ l : Fin 4, t1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (c l) :=
        fun l' => by
          rw [hmem1 _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            simp only [ADDR_CTRS, ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]; have := l'.isLt; omega)]
          exact hctr l'
      obtain ⟨t, hstT, htpc, httail, hregTT, hmemTT⟩ :=
        ih (i + 1) (by omega) (by omega) t1 (by rw [ht1pc, if_neg hi3]) ht1_9 ht1_18 ht1_19 hro1 hctr1 ht1tail
      refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, ?_,
        hreg1.trans hregTT (fun _ h => h) (fun _ h => h), hmem1.trans hmemTT⟩
      rw [show i + (m' + 1 + 1) = i + 1 + (m' + 1) by omega]; exact httail

/-! ### `pk_mix` (whole) -/

/-- One digit step: `[k..k+4]` loads `a0 = M`, `a1 = [D]`, then `jal muladd_u32` at `[k+5]`. Stated per block below. -/
private theorem pm_mul_eq (N : Nat) (d : Fin 4 → Nat) :
    (((N * 4056 + d ⟨3, by decide⟩) * 3323 + d ⟨2, by decide⟩) * 2880 + d ⟨1, by decide⟩) * 2880 + d ⟨0, by decide⟩ =
      digitPack d N := by
  unfold digitPack
  show _ = d ⟨0, _⟩ + 2880 * (d ⟨1, _⟩ + 2880 * (d ⟨2, _⟩ + 3323 * (d ⟨3, _⟩ + 4056 * N)))
  ring

theorem pkMix_spec (salt : BitVec 129) (b : BitVec 8) (c : Fin 4 → Nat) (hc : ∀ l, c l < htCtrCap l) (h0 h1 h2 h3 : Word)
    (hx0 : h0.toNat / 2 ^ 32 / 46611 < 2880) (hx1 : h1.toNat / 2 ^ 32 / 46611 < 2880)
    (hx2 : h2.toNat / 2 ^ 32 / 40393 < 3323) (hx3 : h3.toNat / 2 ^ 32 / 33093 < 4056)
    (d : Fin 4 → Nat) (hd0 : d ⟨0, by decide⟩ = h0.toNat / 2 ^ 32 / 46611) (hd1 : d ⟨1, by decide⟩ = h1.toNat / 2 ^ 32 / 46611)
    (hd2 : d ⟨2, by decide⟩ = h2.toNat / 2 ^ 32 / 40393) (hd3 : d ⟨3, by decide⟩ = h3.toNat / 2 ^ 32 / 33093)
    (s : MachineState)
    (hpc : s.pc = SG_PC_pk_mix)
    (hrm : s.getByte 0x1877#64 = b)
    (hs0 : s.getMem 0x10a0#64 = salt.extractLsb' 0 64)
    (hs1 : s.getMem 0x10a8#64 = salt.extractLsb' 64 64)
    (hs2 : s.getMem 0x10b0#64 = (salt.extractLsb' 128 1).zeroExtend 64)
    (hn0 : s.getMem 0x3188#64 = h0) (hn1 : s.getMem 0x32c8#64 = h1)
    (hn2 : s.getMem 0x3408#64 = h2) (hn3 : s.getMem 0x3528#64 = h3)
    (hctr : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (c l))
    (hro : RodataAt s) :
    ∃ st cyc t, st ≤ 2700 ∧ cyc ≤ 3600 ∧ Steps signImage s st cyc t ∧
      t.pc = 0x1708#64 + BitVec.ofNat 64 (4 * 168) ∧
      TailLimbsHold t (ctrPack c + CTR_PROD * digitPack d (b.toNat % 64 + 64 * salt.toNat)) ∧
      RegsPreserved pkMixClob s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s t := by
  -- `[0..1]` t4 = MIDBUF + 119
  have hstA := symRun_reloc pmSymA pmIndepA (pmCode 0 2 pmBlkA rfl (by decide)) s (by rw [hpc]; decide)
    (by simp [Result.obligs, pmSymA.res, Oblig.all])
  set sA := pmSymA.res.st.toState s (pmSymA.res.pc.eval s + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hsAd
  have hsA_pc : sA.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 2) := by
    rw [hsAd, SymState.toState_pc]; simp only [pmSymA.res, E.eval]; decide
  have hregA : RegsPreserved [.x29] s sA := SymState.regsPreserved (by decide) s _
  have hmemA : ∀ a, sA.getMem a = s.getMem a := SymState.memEq_of_nil pmMemNilA s _
  have hsA_29 : sA.getReg .x29 = 0x1877#64 := by
    rw [hsAd, SymState.toState_getReg]; simp [pmSymA.res, RegFile.get, E.eval, BinOp.eval]
  -- `[2]` lbu t4, 0(t4)
  have hfB : fetch signImage sA = some (.base (.LBU .x29 .x29 0#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_pk_mix 2 0x000ece83#32 rfl sA hsA_pc]; rfl
  have hstB := Steps.of_lbu hfB (by
    rw [hsA_29, show (0x1877#64 : Word) + signExtend12 0#12 = 0x1877#64 from rfl]
    exact accessValid_of_nat _ 1 (by simp [MEMORY_BYTES]) (by omega))
  set sB := (sA.setReg .x29 ((sA.getByte (sA.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (sA.pc + 4#64)
    with hsBd
  have hsB_pc : sB.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 3) := by
    change sA.pc + 4#64 = _; rw [hsA_pc]; decide
  have hmemB : ∀ a, sB.getMem a = s.getMem a := fun a => by
    rw [hsBd, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemA]
  have hsB_29 : sB.getReg .x29 = b.zeroExtend 64 := by
    rw [hsBd, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hsA_29,
      show (0x1877#64 : Word) + signExtend12 0#12 = 0x1877#64 from rfl]
    have hby : sA.getByte 0x1877#64 = s.getByte 0x1877#64 := by unfold MachineState.getByte; rw [hmemA]
    rw [hby, hrm]
  have hregAB : RegsPreserved [.x29] s sB := fun r hr => by
    rw [hsBd, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; exact hr (by simp)),
      hregA r hr]
  have hs0B : sB.getMem 0x10a0#64 = salt.extractLsb' 0 64 := by rw [hmemB, hs0]
  have hs1B : sB.getMem 0x10a8#64 = salt.extractLsb' 64 64 := by rw [hmemB, hs1]
  have hs2B : sB.getMem 0x10b0#64 = (salt.extractLsb' 128 1).zeroExtend 64 := by rw [hmemB, hs2]
  have hrmw : (sB.getReg .x29 &&& 63#64).toNat = b.toNat % 64 := by
    rw [hsB_29, show (63#64 : Word) = BitVec.ofNat 64 (2 ^ 6 - 1) from rfl, bv_and_mask_toNat _ 6 (by decide),
      BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans b.isLt (by decide)),
      show (2 : Nat) ^ 6 = 64 from rfl]
  have hrm64 : (sB.getReg .x29 &&& 63#64).toNat < 64 := by rw [hrmw]; exact Nat.mod_lt _ (by decide)
  -- `[3..31]` topBits limbs 0..4; t1 = TAIL+40, t2 = TAIL+256
  have hst0 := symRun_reloc pmSymRaw pmIndepRaw (pmCode 3 29 pmBlkRaw rfl (by decide)) sB hsB_pc
    (by simp [Result.obligs, pmSymRaw.res, Oblig.all])
  set s1 := pmSymRaw.res.st.toState sB (pmSymRaw.res.pc.eval sB + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with hs1d
  have hs1_pc : s1.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 32) := by
    rw [hs1d, SymState.toState_pc]; simp only [pmSymRaw.res, E.eval]; decide
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] sB s1 := SymState.regsPreserved (by decide) sB _
  have hmem1 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 40)] sB s1 := by
    rw [hs1d]; apply SymState.memEqOutside sB _
    intro kv hkv a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 40) (by simp)
    simp only [pmSymRaw.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq
       have := congrArg BitVec.toNat heq; simp only [ADDR_TAIL, BitVec.toNat_ofNat] at h0 this; omega)
  have hlimb0 : ∀ k : Nat, k < 5 → s1.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k)) =
      BitVec.ofNat 64 ((((sB.getReg .x29 &&& 63#64).toNat + 64 * salt.toNat) / 2 ^ (32 * k)) % 2 ^ 32) := fun k hk => by
    have h5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases h5 with h | h | h | h | h <;> subst h <;>
      (rw [hs1d, SymState.toState_getMem]
       simp only [pmSymRaw.res, memEval, Addr.eval, E.eval, BinOp.eval, hs0B, hs1B, hs2B, ADDR_TAIL, BitVec.add_zero,
         show (32#64 : Word).toNat % 64 = 32 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
         show (58#64 : Word).toNat % 64 = 58 from rfl])
    · exact pm_limb0 salt _ hrm64
    · exact pm_limb1 salt _ hrm64
    · exact pm_limb2 salt _ hrm64
    · exact pm_limb3 salt _ hrm64
    · exact pm_limb4 salt _ hrm64
  have hlimb : ∀ k : Nat, k < 5 → s1.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k)) =
      BitVec.ofNat 64 (((b.toNat % 64 + 64 * salt.toNat) / 2 ^ (32 * k)) % 2 ^ 32) := fun k hk => by
    rw [← hrmw]; exact hlimb0 k hk
  have hR : b.toNat % 64 + 64 * salt.toNat < 2 ^ 135 := by
    have := salt.isLt; have := Nat.mod_lt b.toNat (show 64 > 0 by decide); omega
  -- `[32..34]` zero limbs 5..32
  obtain ⟨s2, hstZ, hs2_pc, hs2_z, hregZ, hmemZ⟩ := pm_zero_loop 27 0 (by decide) (by decide) s1 hs1_pc
    (by rw [hs1d, SymState.toState_getReg]; simp [pmSymRaw.res, RegFile.get, E.eval, ADDR_TAIL])
    (by rw [hs1d, SymState.toState_getReg]; simp [pmSymRaw.res, RegFile.get, E.eval, ADDR_TAIL])
  have htail2 : TailLimbsHold s2 (b.toNat % 64 + 64 * salt.toNat) := fun k => by
    have hk := k.isLt
    by_cases h5 : k.val < 5
    · rw [hmemZ _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
      exact hlimb k.val h5
    · rw [hs2_z k.val (by omega) hk]
      have hdiv0 : (b.toNat % 64 + 64 * salt.toNat) / 2 ^ (32 * k.val) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hR (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hdiv0]; rfl
  have hmem02 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s s2 := fun a ha => by
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    rw [hmemZ a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmem1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmemB]
  have hout : ∀ a : Word, ADDR_TAIL.toNat + 256 ≤ a.toNat →
      ∀ rng ∈ [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
    intro a ha rng hrng
    simp only [List.mem_singleton] at hrng; subst hrng; right; exact ha
  -- digit l = 3: [23..31] + jal [32]
  have hstM3 := symRun_reloc pmSymM3 pmIndepM3 (pmCode 35 9 pmBlkM3 rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, pmSymM3.res, Oblig.all])
  set u3 := pmSymM3.res.st.toState s2 (pmSymM3.res.pc.eval s2 + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 35)) - 0x1000#64)) with hu3
  have hu3_pc : u3.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 44) := by
    rw [hu3, SymState.toState_pc]; simp only [pmSymM3.res, E.eval]; decide
  have hregM3 : RegsPreserved [.x6, .x7, .x10, .x11, .x28] s2 u3 := SymState.regsPreserved (by decide) s2 _
  have hmemM3 : ∀ a, u3.getMem a = s2.getMem a := SymState.memEq_of_nil pmMemNilM3 s2 _
  have hfjM3 : fetch signImage u3 = some (.base (.JAL .x1 (-5168#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_pk_mix 44 0xbd1fe0ef#32 rfl u3 hu3_pc]; rfl
  have hstJM3 := Steps.of_jal_ra hfjM3
  set u3a := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 (-5168#21)) with hu3a
  obtain ⟨v3, hstMM3, hv3_pc, hv3_tail, hregMM3, hmemMM3⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 u3a (by change u3.pc + _ = _; rw [hu3_pc]; decide)
      (b.toNat % 64 + 64 * salt.toNat) 4056 (h3.toNat / 2 ^ 32 / 33093) (by decide) (by decide) hx3
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide), hu3, SymState.toState_getReg]; simp [pmSymM3.res, RegFile.get, E.eval])
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide), hu3, SymState.toState_getReg]
          simp only [pmSymM3.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, show (32#64 : Word).toNat % 64 = 32 from rfl]
          rw [hmem02 0x3528#64 (hout _ (by decide)), hn3]
          exact divu_digit _ 33093 (by decide) (by decide))
      (fun k => by rw [hu3a, jal_getMem, hmemM3]; exact htail2 k)
  have hv3_pc' : v3.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 45) := by
    rw [hv3_pc, hu3a, jal_getReg_x1, hu3_pc]; decide
  have hmemS3 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s v3 := fun a ha => by
    rw [hmemMM3 a ha, hu3a, jal_getMem, hmemM3, hmem02 a ha]
  -- digit l = 2: [33..41] + jal [42]
  have hstM2 := symRun_reloc pmSymM2 pmIndepM2 (pmCode 45 9 pmBlkM2 rfl (by decide)) v3 hv3_pc'
    (by simp [Result.obligs, pmSymM2.res, Oblig.all])
  set u2 := pmSymM2.res.st.toState v3 (pmSymM2.res.pc.eval v3 + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 45)) - 0x1000#64)) with hu2
  have hu2_pc : u2.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 54) := by
    rw [hu2, SymState.toState_pc]; simp only [pmSymM2.res, E.eval]; decide
  have hregM2 : RegsPreserved [.x6, .x7, .x10, .x11, .x28] v3 u2 := SymState.regsPreserved (by decide) v3 _
  have hmemM2 : ∀ a, u2.getMem a = v3.getMem a := SymState.memEq_of_nil pmMemNilM2 v3 _
  have hfjM2 : fetch signImage u2 = some (.base (.JAL .x1 (-5208#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_pk_mix 54 0xba9fe0ef#32 rfl u2 hu2_pc]; rfl
  have hstJM2 := Steps.of_jal_ra hfjM2
  set u2a := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 (-5208#21)) with hu2a
  obtain ⟨v2, hstMM2, hv2_pc, hv2_tail, hregMM2, hmemMM2⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 u2a (by change u2.pc + _ = _; rw [hu2_pc]; decide)
      ((b.toNat % 64 + 64 * salt.toNat) * 4056 + h3.toNat / 2 ^ 32 / 33093) 3323 (h2.toNat / 2 ^ 32 / 40393) (by decide) (by decide) hx2
      (by rw [hu2a, jal_getReg_ne _ _ _ (by decide), hu2, SymState.toState_getReg]; simp [pmSymM2.res, RegFile.get, E.eval])
      (by rw [hu2a, jal_getReg_ne _ _ _ (by decide), hu2, SymState.toState_getReg]
          simp only [pmSymM2.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, show (32#64 : Word).toNat % 64 = 32 from rfl]
          rw [hmemS3 0x3408#64 (hout _ (by decide)), hn2]
          exact divu_digit _ 40393 (by decide) (by decide))
      (fun k => by rw [hu2a, jal_getMem, hmemM2]; exact hv3_tail k)
  have hv2_pc' : v2.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 55) := by
    rw [hv2_pc, hu2a, jal_getReg_x1, hu2_pc]; decide
  have hmemS2 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s v2 := fun a ha => by
    rw [hmemMM2 a ha, hu2a, jal_getMem, hmemM2, hmemS3 a ha]
  -- digit l = 1: [43..51] + jal [52]
  have hstM1 := symRun_reloc pmSymM1 pmIndepM1 (pmCode 55 9 pmBlkM1 rfl (by decide)) v2 hv2_pc'
    (by simp [Result.obligs, pmSymM1.res, Oblig.all])
  set u1 := pmSymM1.res.st.toState v2 (pmSymM1.res.pc.eval v2 + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 55)) - 0x1000#64)) with hu1
  have hu1_pc : u1.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 64) := by
    rw [hu1, SymState.toState_pc]; simp only [pmSymM1.res, E.eval]; decide
  have hregM1 : RegsPreserved [.x6, .x7, .x10, .x11, .x28] v2 u1 := SymState.regsPreserved (by decide) v2 _
  have hmemM1 : ∀ a, u1.getMem a = v2.getMem a := SymState.memEq_of_nil pmMemNilM1 v2 _
  have hfjM1 : fetch signImage u1 = some (.base (.JAL .x1 (-5248#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_pk_mix 64 0xb81fe0ef#32 rfl u1 hu1_pc]; rfl
  have hstJM1 := Steps.of_jal_ra hfjM1
  set u1a := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 (-5248#21)) with hu1a
  obtain ⟨v1, hstMM1, hv1_pc, hv1_tail, hregMM1, hmemMM1⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 u1a (by change u1.pc + _ = _; rw [hu1_pc]; decide)
      (((b.toNat % 64 + 64 * salt.toNat) * 4056 + h3.toNat / 2 ^ 32 / 33093) * 3323 + h2.toNat / 2 ^ 32 / 40393) 2880 (h1.toNat / 2 ^ 32 / 46611) (by decide) (by decide) hx1
      (by rw [hu1a, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]; simp [pmSymM1.res, RegFile.get, E.eval])
      (by rw [hu1a, jal_getReg_ne _ _ _ (by decide), hu1, SymState.toState_getReg]
          simp only [pmSymM1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, show (32#64 : Word).toNat % 64 = 32 from rfl]
          rw [hmemS2 0x32c8#64 (hout _ (by decide)), hn1]
          exact divu_digit _ 46611 (by decide) (by decide))
      (fun k => by rw [hu1a, jal_getMem, hmemM1]; exact hv2_tail k)
  have hv1_pc' : v1.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 65) := by
    rw [hv1_pc, hu1a, jal_getReg_x1, hu1_pc]; decide
  have hmemS1 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s v1 := fun a ha => by
    rw [hmemMM1 a ha, hu1a, jal_getMem, hmemM1, hmemS2 a ha]
  -- digit l = 0: [53..61] + jal [62]
  have hstM0 := symRun_reloc pmSymM0 pmIndepM0 (pmCode 65 9 pmBlkM0 rfl (by decide)) v1 hv1_pc'
    (by simp [Result.obligs, pmSymM0.res, Oblig.all])
  set u0 := pmSymM0.res.st.toState v1 (pmSymM0.res.pc.eval v1 + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 65)) - 0x1000#64)) with hu0
  have hu0_pc : u0.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 74) := by
    rw [hu0, SymState.toState_pc]; simp only [pmSymM0.res, E.eval]; decide
  have hregM0 : RegsPreserved [.x6, .x7, .x10, .x11, .x28] v1 u0 := SymState.regsPreserved (by decide) v1 _
  have hmemM0 : ∀ a, u0.getMem a = v1.getMem a := SymState.memEq_of_nil pmMemNilM0 v1 _
  have hfjM0 : fetch signImage u0 = some (.base (.JAL .x1 (-5288#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_pk_mix 74 0xb59fe0ef#32 rfl u0 hu0_pc]; rfl
  have hstJM0 := Steps.of_jal_ra hfjM0
  set u0a := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 (-5288#21)) with hu0a
  obtain ⟨v0, hstMM0, hv0_pc, hv0_tail, hregMM0, hmemMM0⟩ :=
    muladdU32_spec codeAt_SG_muladd_u32 u0a (by change u0.pc + _ = _; rw [hu0_pc]; decide)
      ((((b.toNat % 64 + 64 * salt.toNat) * 4056 + h3.toNat / 2 ^ 32 / 33093) * 3323 + h2.toNat / 2 ^ 32 / 40393) * 2880 + h1.toNat / 2 ^ 32 / 46611) 2880 (h0.toNat / 2 ^ 32 / 46611) (by decide) (by decide) hx0
      (by rw [hu0a, jal_getReg_ne _ _ _ (by decide), hu0, SymState.toState_getReg]; simp [pmSymM0.res, RegFile.get, E.eval])
      (by rw [hu0a, jal_getReg_ne _ _ _ (by decide), hu0, SymState.toState_getReg]
          simp only [pmSymM0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, show (32#64 : Word).toNat % 64 = 32 from rfl]
          rw [hmemS1 0x3188#64 (hout _ (by decide)), hn0]
          exact divu_digit _ 46611 (by decide) (by decide))
      (fun k => by rw [hu0a, jal_getMem, hmemM0]; exact hv1_tail k)
  have hv0_pc' : v0.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 75) := by
    rw [hv0_pc, hu0a, jal_getReg_x1, hu0_pc]; decide
  have hmemS0 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s v0 := fun a ha => by
    rw [hmemMM0 a ha, hu0a, jal_getMem, hmemM0, hmemS1 a ha]
  -- `[63..67]`
  have hstI := symRun_reloc pmSymInit pmIndepInit (pmCode 75 5 pmBlkInit rfl (by decide)) v0 hv0_pc'
    (by simp [Result.obligs, pmSymInit.res, Oblig.all])
  set s3 := pmSymInit.res.st.toState v0 (pmSymInit.res.pc.eval v0 + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 75)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = SG_PC_pk_mix + BitVec.ofNat 64 (4 * 80) := by
    rw [hs3, SymState.toState_pc]; simp only [pmSymInit.res, E.eval]; decide
  have hregI : RegsPreserved [.x9, .x18, .x19] v0 s3 := SymState.regsPreserved (by decide) v0 _
  have hmemI : ∀ a, s3.getMem a = v0.getMem a := SymState.memEq_of_nil pmMemNilInit v0 _
  have hmem03 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s s3 := fun a ha => by
    rw [hmemI, hmemS0 a ha]
  -- `[68..74]` four cap steps
  obtain ⟨s4, hstL, hs4_pc, hs4_tail, hregL, hmemL⟩ :=
    pm_loop (digitPack d (b.toNat % 64 + 64 * salt.toNat)) c hc 4 0 (by decide) (by decide) s3 hs3_pc
      (by rw [hs3, SymState.toState_getReg]; simp [pmSymInit.res, RegFile.get, E.eval]; decide)
      (by rw [hs3, SymState.toState_getReg]; simp [pmSymInit.res, RegFile.get, E.eval]; decide)
      (by rw [hs3, SymState.toState_getReg]; simp [pmSymInit.res, RegFile.get, E.eval])
      (hro.of_memEqOutside hmem03 (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; simp [ADDR_TAIL, RODATA_LO]))
      (fun l => by
        rw [hmem03 _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          simp only [ADDR_CTRS, ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]; have := l.isLt; omega)]
        exact hctr l)
      (fun k => by rw [hmemI, ← pm_mul_eq, hd0, hd1, hd2, hd3]; exact hv0_tail k)
  -- `[75]` j pack_sig[168]
  have hstO := symRun_reloc pmSymOut pmIndepOut (pmCode 87 1 pmBlkOut rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, pmSymOut.res, Oblig.all])
  set t := pmSymOut.res.st.toState s4 (pmSymOut.res.pc.eval s4 + ((SG_PC_pk_mix + BitVec.ofNat 64 (4 * 87)) - 0x1000#64)) with ht
  have hmemO : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil pmMemNilOut s4 _
  have hregs4 : ∀ r, r ∉ pkMixClob → s4.getReg r = s.getReg r := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregL r hr, hregI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMM0 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu0a, jal_getReg_ne _ _ _ hr1,
      hregM0 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMM1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu1a, jal_getReg_ne _ _ _ hr1,
      hregM1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMM2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu2a, jal_getReg_ne _ _ _ hr1,
      hregM2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMM3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hu3a, jal_getReg_ne _ _ _ hr1,
      hregM3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregZ r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregAB r (fun hm => hr (reg_mem_of_subset rfl hm))]
  refine ⟨_, _, t, ?_, ?_, (hstA.trans hstB |>.trans hst0 |>.trans hstZ |>.trans hstM3 |>.trans hstJM3 |>.trans hstMM3 |>.trans hstM2 |>.trans hstJM2
      |>.trans hstMM2 |>.trans hstM1 |>.trans hstJM1 |>.trans hstMM1 |>.trans hstM0 |>.trans hstJM0 |>.trans hstMM0
      |>.trans hstI |>.trans hstL |>.trans hstO),
    ?_, ?_, ?_, ?_⟩
  · simp only [pmSymA.res, pmSymRaw.res, pmSymM3.res, pmSymM2.res, pmSymM1.res, pmSymM0.res, pmSymInit.res, pmSymOut.res]; omega
  · simp only [pmSymA.res, pmSymRaw.res, pmSymM3.res, pmSymM2.res, pmSymM1.res, pmSymM0.res, pmSymInit.res, pmSymOut.res]; omega
  · rw [ht, SymState.toState_pc]; simp only [pmSymOut.res, E.eval]; decide
  · intro k; rw [hmemO, ← mixIter_four]; exact hs4_tail k
  · intro r hr
    rw [ht, SymState.toState_getReg]
    have h1 : (pmSymOut.res.st.regs.get r).eval s4 = s4.getReg r := by cases r <;> rfl
    rw [h1, hregs4 r hr]
  · intro a ha; rw [hmemO, hmemL a ha, hmem03 a ha]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
