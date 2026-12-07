import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR2

/-!
# `M167_2832` Ultra-Compact Self-Contained `unpack_sig` Helpers (`GolfUnpackSigHelpers.lean`)

Provides:
1. `CODE_golf_unpack_sig` (`123` insns = `492 B`, down from `307` insns = `1,228 B`,
   saving `184` insns = **`736 B`**!), 100% self-contained & PC-independent, zero stack frame.
2. Pure math & deterministic 48-batch greedy `< 2^32` schedule verification (`guWalkBatches_ok`).
3. Unified chain/merkle bit-packing and `mid[0..2]` bit-extraction lemmas.
4. Self-contained local subroutine specifications:
   - `gu_load_le_spec` (`[106..114]`, 9 insns, backwards `5 + 5*n` cyc, auto-advancing `a0`)
   - `gu_ld_pair_spec` (`[96..105]`, 10 insns, `54 + 5*hiLen` cyc with caller `jal t5`)
   - `gu_get_rad_spec` (`[115..122]`, 8 insns, `≤ 9` cyc with caller `jal ra`)
5. Phase 1 specification `gu_phase1_spec` (`[0..19]`, Region 2 `r`, `mid0`, `mid1` + 42 limbs).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfUnpackSigHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR2

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

abbrev guSlice (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

/-! ============================================================================
    SECTION 0: Compact 123-Instruction Self-Contained `CODE_golf_unpack_sig`
    ============================================================================ -/

/-- Self-contained, PC-independent, zero-stack-frame RV64IM `unpack_sig` (`123` insns = `492 B`). -/
def CODE_golf_unpack_sig : List (BitVec 32) := [
  0x00008f93#32, 0x00002837#32, 0x84880893#32, 0x00000e93#32, 0x00001537#32, 0xa9650513#32, 0x81888713#32, 0x00400613#32,
  0x15800f6f#32, 0xfe880713#32, 0x00800613#32, 0x14c00f6f#32, 0xff880693#32, 0x14880713#32, 0x00400593#32, 0x00868693#32,
  0x160000ef#32, 0x0066b023#32, 0xfee6eae3#32, 0x010007b7#32, 0xfb000713#32, 0x55800593#32, 0x00100613#32, 0x00070f13#32,
  0x000f0293#32, 0x160000ef#32, 0x02660333#32, 0x02035e13#32, 0x000e1863#32, 0x00030613#32, 0x008f0f13#32, 0xfebf42e3#32,
  0x00068293#32, 0x00000393#32, 0x0002be03#32, 0x02039393#32, 0x01c3e3b3#32, 0x02c3deb3#32, 0x02c3f3b3#32, 0x01d2b023#32,
  0xff828293#32, 0xff02f2e3#32, 0x01068863#32, 0x0006be03#32, 0x000e1463#32, 0xff868693#32, 0x00070293#32, 0x108000ef#32,
  0x0263fe33#32, 0x0263d3b3#32, 0x00e882b3#32, 0x01c2b423#32, 0x00075463#32, 0x87c2bc23#32, 0x00870713#32, 0xfde74ee3#32,
  0xf6b74ce3#32, 0x001eb513#32, 0x08050663#32, 0x0008b283#32, 0xfe583c23#32, 0x05000513#32, 0x00000693#32, 0x00080713#32,
  0x00888793#32, 0x00700613#32, 0x0ab00e13#32, 0x0007be83#32, 0x0866b293#32, 0x02028263#32, 0x0066d293#32, 0x00329293#32,
  0x005802b3#32, 0xfe82b283#32, 0x00d2d2b3#32, 0x0012f293#32, 0x001e9e93#32, 0x005eeeb3#32, 0x04000f6f#32, 0x008ed393#32,
  0x00773823#32, 0x00878793#32, 0x02070713#32, 0x00168693#32, 0xfbc6eee3#32, 0x84888713#32, 0xfd888793#32, 0x00500613#32,
  0x0007be83#32, 0x01400f6f#32, 0x00878793#32, 0x01070713#32, 0xff17e8e3#32, 0x000f8067#32, 0x00800593#32, 0x024000ef#32,
  0x00673023#32, 0x00060593#32, 0x018000ef#32, 0x00361293#32, 0x005e92b3#32, 0x00536333#32, 0x00673423#32, 0x000f0067#32,
  0x00b502b3#32, 0x00000313#32, 0xfff28293#32, 0x0002c383#32, 0x00831313#32, 0x00736333#32, 0xfea298e3#32, 0x00b50533#32,
  0x00008067#32, 0x08500313#32, 0x02800e13#32, 0x01c2da63#32, 0x08b00313#32, 0x0002d663#32, 0x00578e33#32, 0x000e3303#32,
  0x00008067#32
]

theorem CODE_golf_unpack_sig_length : CODE_golf_unpack_sig.length = 121 := rfl

/-! ### Generic `JAL` / `JALR` Steppers & Memory Predicates -/

theorem gu_jal {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (rd : Reg) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL rd imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) := by
  have hf : fetch image s = some (.base (.JAL rd imm)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JAL rd imm)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem gu_jr {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (rs : Reg)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JALR .x0 rs 0#12)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 rs 0#12)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0#12)) =
      some (s.setPC (s.getReg rs &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-- `n` 32-bit limbs representing `N < 2^(32*n)` stored at `ADDR_NARR + 8*i` (`0x2000..0x2150`). -/
def GuLimbsAt (s : MachineState) (n N : Nat) : Prop :=
  N < 2 ^ (32 * n) ∧
  ∀ i < n, s.getMem (ADDR_NARR + BitVec.ofNat 64 (8 * i)) =
    BitVec.ofNat 64 ((N / 2 ^ (32 * i)) % 2 ^ 32)

theorem GuLimbsAt.shrink {s : MachineState} {n n' N : Nat}
    (h : GuLimbsAt s n N) (hle : n' ≤ n) (hlt : N < 2 ^ (32 * n')) : GuLimbsAt s n' N :=
  ⟨hlt, fun i hi => h.2 i (by omega)⟩

theorem GuLimbsAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {n N : Nat}
    (hl : GuLimbsAt s n N) (hn : n ≤ 42) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x2000 ∨ 0x2150 ≤ rng.1) : GuLimbsAt t n N := by
  refine ⟨hl.1, fun i hi => ?_⟩
  have ha : (ADDR_NARR + BitVec.ofNat 64 (8 * i)).toNat = 0x2000 + 8 * i := by
    rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  exact (hm _ fun rng hrng => by rcases hr rng hrng with h | h <;> omega).trans (hl.2 i hi)

/-- First `k` decoded `SMALL167` digits stored at `ADDR_SMALL_LIMBS + 8*i` (`0x1800..0x1da8`). -/
def GuDigsAt (s : MachineState) (digs : List Nat) (k : Nat) : Prop :=
  ∀ i < k, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
    BitVec.ofNat 64 (digs.getD i 0)

theorem GuDigsAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {digs : List Nat} {k : Nat} (hd : GuDigsAt s digs k) (hk : k ≤ 181)
    (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x1800 ∨ 0x1da8 ≤ rng.1) :
    GuDigsAt t digs k := by
  intro i hi
  have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
    rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  exact (hm _ fun rng hrng => by rcases hr rng hrng with h | h <;> omega).trans (hd i hi)

/-- Contiguous 3-word `mid` bit-array at `0x1fe8, 0x1ff0, 0x1ff8`. -/
def GuMidAt (s : MachineState) (raw : Sig) (mid6 : Nat) : Prop :=
  s.getMem 0x1fe8#64 = raw.extractLsb' BIT_OFF_MID 64 ∧
  s.getMem 0x1ff0#64 = raw.extractLsb' (BIT_OFF_MID + 64) 64 ∧
  s.getMem 0x1ff8#64 = BitVec.ofNat 64 mid6

theorem GuMidAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {raw : Sig} {mid6 : Nat} (hm0 : GuMidAt s raw mid6) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x1fe8 ∨ 0x2000 ≤ rng.1) : GuMidAt t raw mid6 :=
  ⟨(hm 0x1fe8#64 fun rng hrng => by
      rcases hr rng hrng with h | h <;> (rw [show (0x1fe8#64 : Word).toNat = 0x1fe8 from rfl]; omega)).trans hm0.1,
   (hm 0x1ff0#64 fun rng hrng => by
      rcases hr rng hrng with h | h <;> (rw [show (0x1ff0#64 : Word).toNat = 0x1ff0 from rfl]; omega)).trans hm0.2.1,
   (hm 0x1ff8#64 fun rng hrng => by
      rcases hr rng hrng with h | h <;> (rw [show (0x1ff8#64 : Word).toNat = 0x1ff8 from rfl]; omega)).trans hm0.2.2⟩

/-! ============================================================================
    SECTION 1: Pure Math & Deterministic 48-Batch Greedy `< 2^32` Schedule
    ============================================================================ -/

/-- Fast kernel-evaluable mirror of `smallRadList.getD k 0`. -/
def guRadFast (k : Nat) : Nat :=
  if k < 10 then
    match k with
    | 0 => 571792 | 1 => 571792 | 2 => 622086 | 3 => 1388725 | 4 => 67
    | 5 => 212 | 6 => 212 | 7 => 253 | 8 => 209 | _ => 64
  else if k < 15 then 139
  else if k < 181 then 133
  else 0

theorem guRadFast_eq_smallRadList (k : Nat) (hk : k < 181) :
    smallRadList.getD k 0 = guRadFast k := by
  by_cases h10 : k < 10
  · have h : ∀ j : Fin 10, smallRadList.getD j.val 0 = guRadFast j.val := by decide +kernel
    exact h ⟨k, h10⟩
  · rw [smallRadList_eq_split, List.append_assoc]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [smallHeadList_len]; omega), smallHeadList_len]
    by_cases h15 : k < 15
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [guRadFast, h10, h15, show k - 10 < 5 by omega]
    · rw [List.getElem?_append_right (by simp; omega), List.length_replicate, List.getElem?_replicate]
      simp [guRadFast, h10, h15, hk, show k - 10 - 5 < 166 by omega]

theorem guRadFast_bounds (k : Nat) (hk : k < 181) :
    0 < guRadFast k ∧ guRadFast k < 2 ^ 22 := by
  unfold guRadFast
  split_ifs with h10 h15
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide

theorem smallRadList_getD_eq_head (k : Nat) (_hk : k < 10) :
    smallRadList.getD k 0 = smallHeadRad k := rfl

theorem guRadFast_eq_smallHeadRad (k : Nat) (hk : k < 10) :
    smallHeadRad k = guRadFast k := guRadFast_eq_smallRadList k (by omega)

/-- Greedy batch extension matching `CODE_golf_unpack_sig[25..32]`. -/
def guExtendFast : Nat → Nat → Nat → Nat × Nat
  | 0, j, D => (j, D)
  | fuel + 1, j, D =>
    if j < 181 then
      let p := D * guRadFast j
      if p < 2 ^ 32 then guExtendFast fuel (j + 1) p else (j, D)
    else (j, D)

def guNextFast (k : Nat) : Nat × Nat := guExtendFast (181 - k) k 1

theorem guExtendFast_prod : ∀ (fuel j D : Nat), j + fuel = 181 →
    let res := guExtendFast fuel j D
    j ≤ res.1 ∧ res.1 ≤ 181 ∧
    res.2 = D * ((smallRadList.drop j).take (res.1 - j)).prod := by
  intro fuel
  induction fuel with
  | zero =>
    intro j D hj
    simp [guExtendFast]; omega
  | succ f ih =>
    intro j D hj
    have hjlt : j < 181 := by omega
    unfold guExtendFast
    rw [if_pos hjlt]
    dsimp only
    by_cases hlt : D * guRadFast j < 2 ^ 32
    · rw [if_pos hlt]
      obtain ⟨h1, h2, h3⟩ := ih (j + 1) (D * guRadFast j) (by omega)
      refine ⟨by omega, h2, ?_⟩
      rw [h3, Nat.mul_assoc]
      congr 1
      set len := (guExtendFast f (j + 1) (D * guRadFast j)).1 - (j + 1)
      have hlen : (guExtendFast f (j + 1) (D * guRadFast j)).1 - j = len + 1 := by omega
      rw [hlen]
      have hdrop : smallRadList.drop j = smallRadList.getD j 0 :: smallRadList.drop (j + 1) := by
        have hltL : j < smallRadList.length := by rw [smallRadList_length]; unfold SMALL_DIGITS; omega
        rw [List.drop_eq_getElem_cons hltL]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltL]
      rw [hdrop, List.take_succ_cons, List.prod_cons, guRadFast_eq_smallRadList j hjlt]
    · rw [if_neg hlt]
      simp; omega

theorem guNextFast_spec (k : Nat) (hk : k < 181) :
    let res := guNextFast k
    k < res.1 ∧ res.1 ≤ 181 ∧
    res.2 = ((smallRadList.drop k).take (res.1 - k)).prod ∧
    0 < res.2 ∧ res.2 < 2 ^ 32 := by
  have h1 := guExtendFast_prod (181 - k) k 1 (by omega)
  dsimp only [guNextFast]
  have hstep : 181 - k = (181 - (k + 1)) + 1 := by omega
  have hrad := guRadFast_bounds k hk
  have hlt1 : 1 * guRadFast k < 2 ^ 32 := by omega
  have hfirst : guExtendFast (181 - k) k 1 = guExtendFast (181 - (k + 1)) (k + 1) (1 * guRadFast k) := by
    conv_lhs => rw [hstep]; unfold guExtendFast; rw [if_pos hk]; dsimp only; rw [if_pos hlt1]
  have hposlt : ∀ (f j D : Nat), 0 < D → D < 2 ^ 32 →
      0 < (guExtendFast f j D).2 ∧ (guExtendFast f j D).2 < 2 ^ 32 := by
    intro f; induction f with
    | zero => intro j D h1 h2; exact ⟨h1, h2⟩
    | succ f ih =>
      intro j D h1 h2; unfold guExtendFast
      by_cases hj : j < 181
      · rw [if_pos hj]; dsimp only
        by_cases hp : D * guRadFast j < 2 ^ 32
        · rw [if_pos hp]; exact ih (j + 1) (D * guRadFast j) (Nat.mul_pos h1 (guRadFast_bounds j hj).1) hp
        · rw [if_neg hp]; exact ⟨h1, h2⟩
      · rw [if_neg hj]; exact ⟨h1, h2⟩
  have hge : k + 1 ≤ (guExtendFast (181 - (k + 1)) (k + 1) (1 * guRadFast k)).1 :=
    (guExtendFast_prod (181 - (k + 1)) (k + 1) (1 * guRadFast k) (by omega)).1
  have hpl := hposlt (181 - k) k 1 (by decide) (by decide)
  exact ⟨by rw [hfirst]; omega, h1.2.1, by simpa using h1.2.2, hpl.1, hpl.2⟩

theorem take_prod_extend (k k' : Nat) (hkk : k ≤ k') (_hk' : k' ≤ 181) :
    (smallRadList.take k').prod =
      (smallRadList.take k).prod * ((smallRadList.drop k).take (k' - k)).prod := by
  have hsplit : smallRadList.take k' = smallRadList.take k ++ (smallRadList.drop k).take (k' - k) := by
    have h1 := List.take_add (l := smallRadList) (i := k) (j := k' - k)
    rw [show k + (k' - k) = k' by omega] at h1
    exact h1
  rw [hsplit, List.prod_append]

/-- Minimal limb count `m ≥ 1` such that `2^1328 ≤ P * 2^(32*m)`. -/
def guMinLimbs (P : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, m => m
    | fuel + 1, m => if 2 ^ 1328 ≤ P * 2 ^ (32 * m) then m else go fuel (m + 1)
  go 42 1

/-- Deterministic 48-batch schedule verifier returning `(numBatches, sumMaxLimbs, endK, endM, ok)`. -/
def guWalkBatches : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Bool
  | 0, k, _, nb, sm => (nb, sm, k, 0, false)
  | fuel + 1, k, P, nb, sm =>
    if k < 181 then
      let res := guNextFast k
      let k' := res.1
      let D := res.2
      let m := guMinLimbs P
      let P' := P * D
      let m' := guMinLimbs P'
      let stepOk := decide (k < k' ∧ k' ≤ 181 ∧ 0 < D ∧ D < 2 ^ 32 ∧
        1 ≤ m ∧ m ≤ 42 ∧ 2 ^ 1328 ≤ P * 2 ^ (32 * m) ∧ m ≤ m' + 1)
      if stepOk then
        if k' = 181 then (nb + 1, sm + m, k', m', decide (m' = 1 ∧ 2 ^ 1328 ≤ P' * 2 ^ 32))
        else guWalkBatches fuel k' P' (nb + 1) (sm + m)
      else (nb, sm, k, m, false)
    else (nb, sm, k, 1, true)

theorem guWalkBatches_ok : guWalkBatches 50 0 1 0 0 = (48, 1058, 181, 1, true) := by
  decide +kernel

/-! ============================================================================
    SECTION 2: Unified Chain/Merkle & Region 2 Bit-Level Bridge Lemmas
    ============================================================================ -/

theorem gu_rLo_of_readBuffer {s : MachineState} {raw : Sig} {digs : List Nat}
    (hraw : readBuffer s 80 S_BYTES = raw) :
    BitVec.ofNat 64 (readBuffer s 0xa96 8).toNat = (mkDecodedSig raw digs).r.extractLsb' 0 64 := by
  have hsub := readBuffer_sub_raw hraw 2630 8 (by unfold S_BYTES; decide)
  rw [show (0xa96 : Nat) = 80 + 2630 by decide, hsub]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold mkDecodedSig; dsimp only
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', BitVec.testBit_toNat,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hb, show b < 8 * 8 by omega, show b < 96 by omega, show b < R_BITS by unfold R_BITS; omega,
    decide_true, Bool.true_and, Nat.zero_add]
  exact congrArg raw.getLsbD (by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega)

theorem gu_rHi_of_readBuffer {s : MachineState} {raw : Sig} {digs : List Nat}
    (hraw : readBuffer s 80 S_BYTES = raw) :
    BitVec.ofNat 64 (readBuffer s 0xa9e 4).toNat =
      ((mkDecodedSig raw digs).r.extractLsb' 64 32).setWidth 64 := by
  have hsub := readBuffer_sub_raw hraw 2638 4 (by unfold S_BYTES; decide)
  rw [show (0xa9e : Nat) = 80 + 2638 by decide, hsub]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold mkDecodedSig; dsimp only
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_extractLsb', BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases hb32 : b < 32
  · simp only [hb, hb32, show b < 8 * 4 by omega, show 64 + b < 96 by omega,
      show 64 + b < R_BITS by unfold R_BITS; omega, decide_true, Bool.true_and]
    exact congrArg raw.getLsbD (by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega)
  · simp only [hb, hb32, show ¬(b < 8 * 4) by omega, decide_false, Bool.false_and, Bool.and_false]

theorem gu_mid0_of_readBuffer {s : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 S_BYTES = raw) :
    BitVec.ofNat 64 (readBuffer s 0xaa2 8).toNat = raw.extractLsb' BIT_OFF_MID 64 := by
  have hsub := readBuffer_sub_raw hraw 2642 8 (by unfold S_BYTES; decide)
  rw [show (0xaa2 : Nat) = 80 + 2642 by decide, hsub]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hb, show b < 8 * 8 by omega, decide_true, Bool.true_and]
  exact congrArg raw.getLsbD (by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega)

theorem gu_mid1_of_readBuffer {s : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 S_BYTES = raw) :
    BitVec.ofNat 64 (readBuffer s 0xaaa 8).toNat = raw.extractLsb' (BIT_OFF_MID + 64) 64 := by
  have hsub := readBuffer_sub_raw hraw 2650 8 (by unfold S_BYTES; decide)
  rw [show (0xaaa : Nat) = 80 + 2650 by decide, hsub]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hb, show b < 8 * 8 by omega, decide_true, Bool.true_and]
  exact congrArg raw.getLsbD (by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega)

theorem gu_lo120_parts_of_readBuffer {s : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 S_BYTES = raw) (k : Nat) (hk : k < 171) :
    let lo120 := raw.extractLsb' (120 * k) 120
    BitVec.ofNat 64 (readBuffer s (80 + 15 * k) 8).toNat = lo120.extractLsb' 0 64 ∧
    BitVec.ofNat 64 (readBuffer s (80 + 15 * k + 8) 7).toNat = (lo120.extractLsb' 64 56).zeroExtend 64 := by
  have hsub0 := readBuffer_sub_raw hraw (15 * k) 8 (by unfold S_BYTES; omega)
  have hsub1 := readBuffer_sub_raw hraw (15 * k + 8) 7 (by unfold S_BYTES; omega)
  rw [show (80 + 15 * k + 8 : Nat) = 80 + (15 * k + 8) by omega, hsub1, hsub0]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hb, show b < 8 * 8 by omega, show b < 120 by omega, decide_true, Bool.true_and, Nat.zero_add]
    exact congrArg raw.getLsbD (by omega)
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    by_cases hb56 : b < 56
    · simp only [hb, hb56, show b < 8 * 7 by omega, show 64 + b < 120 by omega, decide_true, Bool.true_and]
      exact congrArg raw.getLsbD (by omega)
    · simp only [hb, hb56, show ¬(b < 8 * 7) by omega, decide_false, Bool.false_and, Bool.and_false]

/-- Branchless `mid[i/64] >> (i % 64) & 1` extraction from `GuMidAt`. -/
theorem gu_mid_bit_extract {s : MachineState} {raw : Sig} {mid6 : Nat}
    (hmid : GuMidAt s raw mid6) (i : Nat) (hi : i < 134) :
    let wAddr := (ADDR_NARR + ((BitVec.ofNat 64 i >>> 6) <<< 3)) + 0xffffffffffffffe8#64
    let b120 := if i < 128 then raw.getLsbD (BIT_OFF_MID + i) else mid6.testBit (i - 128)
    accessValid wAddr 8 = true ∧
    ((s.getMem wAddr >>> (i % 64)) &&& 1#64) = BitVec.ofNat 64 (if b120 then 1 else 0) := by
  intro wAddr b120
  have hsh6 : BitVec.ofNat 64 i >>> 6 = BitVec.ofNat 64 (i / 64) :=
    bv_shr_ofNat_eq i 6 (by omega)
  have hsh3 : BitVec.ofNat 64 (i / 64) <<< 3 = BitVec.ofNat 64 (8 * (i / 64)) := by
    rw [bv_shl_ofNat_eq (i / 64) 3 (by decide) (by omega), show (i / 64) * 2 ^ 3 = 8 * (i / 64) by omega]
  have hwAddr : wAddr = if i < 64 then 0x1fe8#64 else if i < 128 then 0x1ff0#64 else 0x1ff8#64 := by
    dsimp only [wAddr]; rw [hsh6, hsh3]
    by_cases h64 : i < 64
    · rw [if_pos h64, show i / 64 = 0 by omega]; decide
    · by_cases h128 : i < 128
      · rw [if_neg h64, if_pos h128, show i / 64 = 1 by omega]; decide
      · rw [if_neg h64, if_neg h128, show i / 64 = 2 by omega]; decide
  have hbit_eq : ∀ (x : Word) (sh : Nat) (hsh : sh < 64) (b : Bool),
      x.getLsbD sh = b → ((x >>> sh) &&& 1#64) = BitVec.ofNat 64 (if b then 1 else 0) := by
    intro x sh hsh b hxb
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [show (0 : Nat) < 64 by decide, show sh + 0 = sh by omega, hxb,
        show Nat.testBit 1 0 = true from rfl, decide_true, Bool.true_and, Bool.and_true]
      cases b <;> rfl
    · have h10 : Nat.testBit 1 j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
      have hb0 : (if b then 1 else 0).testBit j = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (by cases b <;> decide : (if b then 1 else 0) < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [hj, h10, hb0, decide_true, Bool.and_false, Bool.true_and]
  by_cases h64 : i < 64
  · have hmod : i % 64 = i := by omega
    rw [hwAddr, if_pos h64, hmod]
    refine ⟨by decide, hbit_eq _ i h64 b120 ?_⟩
    rw [hmid.1, BitVec.getLsbD_extractLsb']
    simp only [h64, decide_true, Bool.true_and, b120, show i < 128 by omega, ↓reduceIte]
  · by_cases h128 : i < 128
    · have hmod : i % 64 = i - 64 := by omega
      rw [hwAddr, if_neg h64, if_pos h128, hmod]
      refine ⟨by decide, hbit_eq _ (i - 64) (by omega) b120 ?_⟩
      rw [hmid.2.1, BitVec.getLsbD_extractLsb']
      simp only [show i - 64 < 64 by omega, decide_true, Bool.true_and, b120, h128, ↓reduceIte,
        show BIT_OFF_MID + 64 + (i - 64) = BIT_OFF_MID + i by omega]
    · have hmod : i % 64 = i - 128 := by omega
      rw [hwAddr, if_neg h64, if_neg h128, hmod]
      refine ⟨by decide, hbit_eq _ (i - 128) (by omega) b120 ?_⟩
      rw [hmid.2.2, BitVec.getLsbD_ofNat]
      simp only [show i - 128 < 64 by omega, decide_true, Bool.true_and, b120, h128, ↓reduceIte]

/-- Unified chain-node packing matching `r0_loop`: `top = (hiDig << 1) | b120`. -/
theorem gu_mkChainNode_unified (lo120 : BitVec 120) (b120 : Bool) (hiDig : Nat) (hhi : hiDig < 256) :
    let nd := mkChainNode lo120 b120 hiDig
    let top : Word := (BitVec.ofNat 64 hiDig <<< 1) ||| BitVec.ofNat 64 (if b120 then 1 else 0)
    lo120.extractLsb' 0 64 = nodeLo0 nd ∧
    ((lo120.extractLsb' 64 56).zeroExtend 64 ||| (top <<< 56)) = nodeLo1 nd ∧
    (top >>> 8) = BitVec.ofNat 64 (nodeHiBit nd) := by
  intro nd top
  obtain ⟨h0, h1, h2⟩ := mkChainNode_parts lo120 b120 hiDig hhi
  refine ⟨h0, ?_, ?_⟩
  · rw [← h1]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    dsimp only [top]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
    by_cases hb56 : b < 56
    · simp [hb56, show b < 57 by omega]
    · by_cases hb56eq : b = 56
      · subst hb56eq
        simp only [show ¬(56 < 56) by decide, show (56 : Nat) < 57 by decide,
          show (56 - 56 : Nat) = 0 from rfl, show (0 : Nat) < 1 by decide,
          show (0 : Nat) < 64 by decide, decide_true, decide_false,
          Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]
      · simp only [show ¬(b < 56) by omega, show ¬(b < 57) by omega, show ¬(b - 56 < 1) by omega,
          show b - 56 - 1 = b - 57 by omega, show b - 56 < 64 by omega, show b - 57 < 64 by omega,
          decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.or_assoc]
        congr 1; exact Bool.or_comm _ _
  · rw [← h2]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    dsimp only [top]
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    have hb1 : (if b120 then 1 else 0).testBit (8 + b) = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (by cases b120 <;> decide : (if b120 then 1 else 0) < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases h8b : 8 + b < 64
    · simp only [h8b, show 7 + b < 64 by omega, show ¬(8 + b < 1) by omega,
        show 8 + b - 1 = 7 + b by omega, hb1, decide_true, decide_false,
        Bool.not_false, Bool.true_and, Bool.and_false, Bool.or_false]
    · have hhi0 : hiDig.testBit (7 + b) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show hiDig < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [h8b, hhi0, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]

theorem gu_merkle_hiBit_eq (hiDig : Nat) (hhi : hiDig < 256) :
    (BitVec.ofNat 64 hiDig >>> 8) = 0#64 := by
  rw [bv_shr_ofNat_eq hiDig 8 (by omega), Nat.div_eq_of_lt (by omega : hiDig < 2 ^ 8)]

/-! ============================================================================
    SECTION 3: Local Subroutines `load_le`, `ld_pair`, `get_rad`
    ============================================================================ -/

/-! ### 3.1 `load_le` (`[106..114]`, 9 insns, backwards `5 + 5*n` cyc) -/

private def guLlbInit : List (BitVec 32) := guSlice CODE_golf_unpack_sig 104 2
private def guLlbDec  : List (BitVec 32) := guSlice CODE_golf_unpack_sig 106 1
private def guLlbBody : List (BitVec 32) := guSlice CODE_golf_unpack_sig 108 3
private def guLlbFin  : List (BitVec 32) := guSlice CODE_golf_unpack_sig 111 1

shrincs_block guSymLlbInit := symRun {} guLlbInit 0x1000#64 6
shrincs_block guSymLlbDec  := symRun {} guLlbDec  0x1000#64 4
shrincs_block guSymLlbBody := symRun {} guLlbBody 0x1000#64 6
shrincs_block guSymLlbFin  := symRun {} guLlbFin  0x1000#64 4

private theorem guIndepLlbInit : allPcIndep guLlbInit = true := rfl
private theorem guIndepLlbDec  : allPcIndep guLlbDec  = true := rfl
private theorem guIndepLlbBody : allPcIndep guLlbBody = true := rfl
private theorem guIndepLlbFin  : allPcIndep guLlbFin  = true := rfl

private theorem guMemLlbInit : guSymLlbInit.res.st.mem = [] := rfl
private theorem guMemLlbDec  : guSymLlbDec.res.st.mem  = [] := rfl
private theorem guMemLlbBody : guSymLlbBody.res.st.mem = [] := rfl
private theorem guMemLlbFin  : guSymLlbFin.res.st.mem  = [] := rfl

private theorem gu_lbu_109 : CODE_golf_unpack_sig[107]? = some 0x0002c383#32 := by decide
private theorem gu_ret_114 : CODE_golf_unpack_sig[112]? = some 0x00008067#32 := by decide

def guLoadLeClob : List Reg := [.x5, .x6, .x7, .x10]

private theorem gu_readBytes_lt (s : MachineState) (base n : Nat) :
    ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hb : (s.getByte (BitVec.ofNat 64 (base + k))).toNat ≤ 2 ^ 8 - 1 := Nat.le_pred_of_lt (BitVec.isLt _)
    have hmul : (s.getByte (BitVec.ofNat 64 (base + k))).toNat * 2 ^ (8 * k) ≤ (2 ^ 8 - 1) * 2 ^ (8 * k) :=
      Nat.mul_le_mul_right _ hb
    have hpow : (2 : Nat) ^ (8 * (k + 1)) = 2 ^ 8 * 2 ^ (8 * k) := by rw [← pow_add]; congr 1; omega
    have hsub : (2 ^ 8 - 1) * 2 ^ (8 * k) + 1 * 2 ^ (8 * k) = 2 ^ 8 * 2 ^ (8 * k) := by rw [← Nat.add_mul]; rfl
    rw [Nat.one_mul] at hsub; omega

private theorem gu_shl8_or_byte {acc : Nat} {b : BitVec 8} (hacc : acc < 2 ^ 56) :
    (BitVec.ofNat 64 acc <<< 8) ||| b.zeroExtend 64 =
      BitVec.ofNat 64 (b.toNat + acc * 2 ^ 8) := by
  have hb_eq : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [hb_eq, BitVec.or_comm]
  have hmul : acc * 2 ^ 8 < 2 ^ 64 := by
    have : 2 ^ 56 * 2 ^ 8 = 2 ^ 64 := by decide
    nlinarith
  exact bv_or_shift_eq_add b.isLt (by decide) hmul

private theorem gu_llb_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig)
    (ptr0 n : Nat) (hn8 : n ≤ 8) (hmem : ptr0 + n ≤ 0x1000000) :
    ∀ (rem : Nat) (_hrem : rem + 1 ≤ n) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 106) →
      s.getReg .x5 = BitVec.ofNat 64 (ptr0 + (rem + 1)) →
      s.getReg .x6 = BitVec.ofNat 64
        (∑ i ∈ Finset.range (n - (rem + 1)),
          (s.getByte (BitVec.ofNat 64 (ptr0 + (rem + 1) + i))).toNat * 2 ^ (8 * i)) →
      s.getReg .x10 = BitVec.ofNat 64 ptr0 →
      ∃ t : MachineState,
        Steps image s (5 * (rem + 1)) (5 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 111) ∧
        t.getReg .x6 = BitVec.ofNat 64
          (∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) ∧
        RegsPreserved [.x5, .x6, .x7] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro hrem s hpc hx5 hx6 hx10
    have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 106)) guLlbDec := by
      simpa [guLlbDec, guSlice] using CodeAt.sub hcode 106 1 (by decide)
    have hstD := symRun_reloc guSymLlbDec guIndepLlbDec hsubD s hpc
      (by simp [Result.obligs, guSymLlbDec.res, Oblig.all])
    set u1 := guSymLlbDec.res.st.toState s _ with hu1
    have hregD : RegsPreserved [.x5] s u1 := SymState.regsPreserved (by decide) s _
    have hmemD : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemLlbDec s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 107) := by
      simp only [hu1, SymState.toState_pc, guSymLlbDec.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 ptr0 := by
      simp only [hu1, SymState.toState_getReg, guSymLlbDec.res, RegFile.get, E.eval, BinOp.eval, hx5]
      exact bv_add_neg_one (by omega)
    have hf_lbu : fetch image u1 = some (.base (.LBU .x7 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 107 _ gu_lbu_109 u1 hu1pc]; rfl
    have haddr : u1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 ptr0 := by
      rw [hu1_5]; simp [signExtend12]
    have hval : accessValid (u1.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf_lbu hval
    set u2 := (u1.setReg .x7 ((u1.getByte (u1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 108) := by
      rw [hu2]; change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 108)) guLlbBody := by
      simpa [guLlbBody, guSlice] using CodeAt.sub hcode 108 3 (by decide)
    have hstB := symRun_reloc guSymLlbBody guIndepLlbBody hsubB u2 hu2pc
      (by simp [Result.obligs, guSymLlbBody.res, Oblig.all])
    set u3 := guSymLlbBody.res.st.toState u2 _ with hu3
    have hregB : RegsPreserved [.x6] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemB : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil guMemLlbBody u2 _
    have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 ptr0 := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_5]
    have hu2_6 : u2.getReg .x6 = s.getReg .x6 := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregD .x6 (by decide)]
    have hu2_7 : u2.getReg .x7 = (s.getByte (BitVec.ofNat 64 ptr0)).zeroExtend 64 := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
      unfold MachineState.getByte; rw [hmemD]
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 ptr0 := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregD .x10 (by decide), hx10]
    have haccLt : ∑ i ∈ Finset.range (n - 1),
        (s.getByte (BitVec.ofNat 64 (ptr0 + 1 + i))).toNat * 2 ^ (8 * i) < 2 ^ 56 :=
      lt_of_lt_of_le (gu_readBytes_lt s (ptr0 + 1) (n - 1)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hsum : (s.getByte (BitVec.ofNat 64 ptr0)).toNat +
        (∑ i ∈ Finset.range (n - 1), (s.getByte (BitVec.ofNat 64 (ptr0 + 1 + i))).toNat * 2 ^ (8 * i)) * 2 ^ 8 =
        ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i) := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
      rw [Nat.add_comm, Finset.sum_mul]
      simp only [Nat.add_zero, Nat.mul_zero, pow_zero, Nat.mul_one]
      refine congrArg (· + (s.getByte (BitVec.ofNat 64 ptr0)).toNat) (Finset.sum_congr rfl fun i _ => ?_)
      rw [show ptr0 + (i + 1) = ptr0 + 1 + i by omega, Nat.mul_assoc, ← pow_add, show 8 * i + 8 = 8 * (i + 1) by omega]
    refine ⟨u3, Steps.of_eq (hstD.trans (hstLbu.trans hstB))
        (by rw [show guSymLlbDec.res.steps = 1 from rfl, show guSymLlbBody.res.steps = 3 from rfl])
        (by rw [show guSymLlbDec.res.cycles = 1 from rfl, show guSymLlbBody.res.cycles = 3 from rfl]),
      by simp only [hu3, SymState.toState_pc, guSymLlbBody.res, E.eval, CmpOp.eval, hu2_5, hu2_10,
           bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu3, SymState.toState_getReg, guSymLlbBody.res, RegFile.get, E.eval, BinOp.eval,
           hu2_6, hu2_7, hx6, show (8#64 : Word).toNat % 64 = 8 from rfl]
         rw [gu_shl8_or_byte haccLt, hsum],
      fun r hr => by
        rw [hregB r (by intro h; apply hr; simp at h; subst h; decide),
            hu2, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide),
            hregD r (by intro h; apply hr; simp at h; subst h; decide)],
      fun a => by rw [hmemB, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemD]⟩
  | succ r ih =>
    intro hrem s hpc hx5 hx6 hx10
    have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 106)) guLlbDec := by
      simpa [guLlbDec, guSlice] using CodeAt.sub hcode 106 1 (by decide)
    have hstD := symRun_reloc guSymLlbDec guIndepLlbDec hsubD s hpc
      (by simp [Result.obligs, guSymLlbDec.res, Oblig.all])
    set u1 := guSymLlbDec.res.st.toState s _ with hu1
    have hregD : RegsPreserved [.x5] s u1 := SymState.regsPreserved (by decide) s _
    have hmemD : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemLlbDec s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 107) := by
      simp only [hu1, SymState.toState_pc, guSymLlbDec.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (ptr0 + (r + 1)) := by
      simp only [hu1, SymState.toState_getReg, guSymLlbDec.res, RegFile.get, E.eval, BinOp.eval, hx5]
      rw [show ptr0 + (r + 1 + 1) = (ptr0 + (r + 1)) + 1 by omega]
      exact bv_add_neg_one (by omega)
    have hf_lbu : fetch image u1 = some (.base (.LBU .x7 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 107 _ gu_lbu_109 u1 hu1pc]; rfl
    have haddr : u1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + (r + 1)) := by
      rw [hu1_5]; simp [signExtend12]
    have hval : accessValid (u1.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf_lbu hval
    set u2 := (u1.setReg .x7 ((u1.getByte (u1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 108) := by
      rw [hu2]; change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 108)) guLlbBody := by
      simpa [guLlbBody, guSlice] using CodeAt.sub hcode 108 3 (by decide)
    have hstB := symRun_reloc guSymLlbBody guIndepLlbBody hsubB u2 hu2pc
      (by simp [Result.obligs, guSymLlbBody.res, Oblig.all])
    set u3 := guSymLlbBody.res.st.toState u2 _ with hu3
    have hregB : RegsPreserved [.x6] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemB : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil guMemLlbBody u2 _
    have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by
      rw [hmemB, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemD]
    have hbyte3 : ∀ a, u3.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmem3]
    have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (ptr0 + (r + 1)) := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_5]
    have hu2_6 : u2.getReg .x6 = s.getReg .x6 := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregD .x6 (by decide)]
    have hu2_7 : u2.getReg .x7 = (s.getByte (BitVec.ofNat 64 (ptr0 + (r + 1)))).zeroExtend 64 := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
      unfold MachineState.getByte; rw [hmemD]
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 ptr0 := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregD .x10 (by decide), hx10]
    have hne : (BitVec.ofNat 64 (ptr0 + (r + 1)) != BitVec.ofNat 64 ptr0) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h
      have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; omega
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 106) := by
      simp only [hu3, SymState.toState_pc, guSymLlbBody.res, E.eval, CmpOp.eval, hu2_5, hu2_10, hne, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have haccLt : ∑ i ∈ Finset.range (n - (r + 1 + 1)),
        (s.getByte (BitVec.ofNat 64 (ptr0 + (r + 1 + 1) + i))).toNat * 2 ^ (8 * i) < 2 ^ 56 :=
      lt_of_lt_of_le (gu_readBytes_lt s (ptr0 + (r + 1 + 1)) (n - (r + 1 + 1)))
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hsum : (s.getByte (BitVec.ofNat 64 (ptr0 + (r + 1)))).toNat +
        (∑ i ∈ Finset.range (n - (r + 1 + 1)),
          (s.getByte (BitVec.ofNat 64 (ptr0 + (r + 1 + 1) + i))).toNat * 2 ^ (8 * i)) * 2 ^ 8 =
        ∑ i ∈ Finset.range (n - (r + 1)),
          (s.getByte (BitVec.ofNat 64 (ptr0 + (r + 1) + i))).toNat * 2 ^ (8 * i) := by
      conv_rhs => rw [show n - (r + 1) = (n - (r + 1 + 1)) + 1 by omega, Finset.sum_range_succ']
      rw [Nat.add_comm, Finset.sum_mul]
      simp only [Nat.add_zero, Nat.mul_zero, pow_zero, Nat.mul_one]
      refine congrArg (· + (s.getByte (BitVec.ofNat 64 (ptr0 + (r + 1)))).toNat) (Finset.sum_congr rfl fun i _ => ?_)
      rw [show ptr0 + (r + 1) + (i + 1) = ptr0 + (r + 1 + 1) + i by omega,
        Nat.mul_assoc, ← pow_add, show 8 * i + 8 = 8 * (i + 1) by omega]
    have hu3_6 : u3.getReg .x6 = BitVec.ofNat 64
        (∑ i ∈ Finset.range (n - (r + 1)),
          (u3.getByte (BitVec.ofNat 64 (ptr0 + (r + 1) + i))).toNat * 2 ^ (8 * i)) := by
      simp only [hbyte3]
      simp only [hu3, SymState.toState_getReg, guSymLlbBody.res, RegFile.get, E.eval, BinOp.eval,
        hu2_6, hu2_7, hx6, show (8#64 : Word).toNat % 64 = 8 from rfl]
      rw [gu_shl8_or_byte haccLt, hsum]
    have hreg3 : RegsPreserved [.x5, .x6, .x7] s u3 := fun reg hreg => by
      rw [hregB reg (by intro h; apply hreg; simp at h; subst h; decide),
          hu2, MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hreg; decide),
          hregD reg (by intro h; apply hreg; simp at h; subst h; decide)]
    obtain ⟨t, hstT, htpc, ht6, hregT, hmemT⟩ := ih (by omega) u3 hu3pc
      (by rw [hregB .x5 (by decide), hu2_5]) hu3_6 (by rw [hreg3 .x10 (by decide), hx10])
    refine ⟨t, Steps.of_eq (hstD.trans (hstLbu.trans (hstB.trans hstT)))
        (by rw [show guSymLlbDec.res.steps = 1 from rfl, show guSymLlbBody.res.steps = 3 from rfl]; omega)
        (by rw [show guSymLlbDec.res.cycles = 1 from rfl, show guSymLlbBody.res.cycles = 3 from rfl]; omega),
      htpc, by simpa [hbyte3] using ht6,
      hreg3.trans hregT (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemT, hmem3]⟩

/-- Specification of local `load_le` (`[106..114]`, `4 + 5*n` cyc, auto-advances `a0`, returns in `t1`). -/
theorem gu_load_le_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 104))
    (ptr : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hmem : ptr.toNat + n ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (4 + 5 * n) (4 + 5 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = ptr + BitVec.ofNat 64 n ∧
      t.getReg .x6 = BitVec.ofNat 64 (readBuffer s ptr.toNat n).toNat ∧
      RegsPreserved guLoadLeClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hptr_eq : ptr = BitVec.ofNat 64 ptr.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 104)) guLlbInit := by
    simpa [guLlbInit, guSlice] using CodeAt.sub hcode 104 2 (by decide)
  have hstI := symRun_reloc guSymLlbInit guIndepLlbInit hsubI s hpc
    (by simp [Result.obligs, guSymLlbInit.res, Oblig.all])
  set u1 := guSymLlbInit.res.st.toState s _ with hu1
  have hregI : RegsPreserved [.x5, .x6] s u1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemLlbInit s _
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (ptr.toNat + ((n - 1) + 1)) := by
    simp only [hu1, SymState.toState_getReg, guSymLlbInit.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1]
    rw [show (n - 1) + 1 = n by omega]; conv_lhs => rw [hptr_eq]; exact bv_ofNat_add _ _
  have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64
      (∑ i ∈ Finset.range (n - ((n - 1) + 1)),
        (u1.getByte (BitVec.ofNat 64 (ptr.toNat + ((n - 1) + 1) + i))).toNat * 2 ^ (8 * i)) := by
    rw [show n - ((n - 1) + 1) = 0 by omega, Finset.range_zero, Finset.sum_empty]
    simp [hu1, guSymLlbInit.res, RegFile.get, E.eval]
  obtain ⟨u2, hstL, hu2pc, hu2_6, hregL, hmemL⟩ :=
    gu_llb_loop hcode ptr.toNat n hn8 hmem (n - 1) (by omega) u1
      (by simp only [hu1, SymState.toState_pc, guSymLlbInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      hu1_5 hu1_6 (((hregI .x10 (by decide)).trans ha0).trans hptr_eq)
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) guLlbFin := by
    simpa [guLlbFin, guSlice] using CodeAt.sub hcode 111 1 (by decide)
  have hstF := symRun_reloc guSymLlbFin guIndepLlbFin hsubF u2 hu2pc
    (by simp [Result.obligs, guSymLlbFin.res, Oblig.all])
  set u3 := guSymLlbFin.res.st.toState u2 _ with hu3
  have hregF : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemF : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil guMemLlbFin u2 _
  have hret := Steps.of_ret hcode 112 gu_ret_114 u3
    (by simp only [hu3, SymState.toState_pc, guSymLlbFin.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
  set t := u3.setPC (u3.getReg .x1 &&& ~~~1#64) with ht
  have hregAll : RegsPreserved guLoadLeClob s u3 :=
    (hregI.mono (by decide)).trans
      ((hregL.mono (by decide)).trans (hregF.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have hbuf : (readBuffer s ptr.toNat n).toNat =
      ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i) := by
    unfold readBuffer
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (gu_readBytes_lt s ptr.toNat n)]
  have hbyte1 : ∀ a, u1.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmemI]
  refine ⟨t, Steps.of_eq (hstI.trans (hstL.trans (hstF.trans hret)))
      (by rw [show guSymLlbInit.res.steps = 2 from rfl, show guSymLlbFin.res.steps = 1 from rfl]; omega)
      (by rw [show guSymLlbInit.res.cycles = 2 from rfl, show guSymLlbFin.res.cycles = 1 from rfl]; omega),
    by change u3.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
    by rw [ht, MachineState.getReg_setPC]
       simp only [hu3, SymState.toState_getReg, guSymLlbFin.res, RegFile.get, E.eval, BinOp.eval,
         hregL .x10 (by decide), hregL .x11 (by decide), hregI .x10 (by decide), hregI .x11 (by decide), ha0, ha1],
    by rw [ht, MachineState.getReg_setPC, hregF .x6 (by decide), hu2_6, hbuf]; simp only [hbyte1],
    fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hregAll r hr,
    fun a => by rw [ht, MachineState.getMem_setPC, hmemF, hmemL, hmemI]⟩

/-- Call wrapper for `jal ra, load_le` (`5 + 5*n` cyc). -/
theorem gu_call_load_le {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21) (hidx : 4 * (idx + 1) < 2 ^ 64)
    (hw : CODE_golf_unpack_sig[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : BitVec.ofNat 64 (4 * idx) + signExtend21 imm = BitVec.ofNat 64 (4 * 104))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (ptr : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hmem : ptr.toNat + n ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (5 + 5 * n) (5 + 5 * n) t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x10 = ptr + BitVec.ofNat 64 n ∧
      t.getReg .x6 = BitVec.ofNat 64 (readBuffer s ptr.toNat n).toNat ∧
      RegsPreserved (.x1 :: guLoadLeClob) s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hjal := gu_jal hcode idx w .x1 imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 104) := by
    rw [hs1]; change s.pc + signExtend21 imm = _; rw [hpc, BitVec.add_assoc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, ht10, ht6, hreg, hmem'⟩ :=
    gu_load_le_spec hcode s1 hs1pc ptr n hn1 hn8 hmem
      ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1)
  have hrb : readBuffer s1 ptr.toNat n = readBuffer s ptr.toNat n := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD s1 ptr.toNat n b hb, readBuffer_getLsbD s ptr.toNat n b hb]
    unfold MachineState.getByte; rw [hs1m]
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by omega) (by omega),
    by rw [htpc, hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
       exact jal_ret_pc_eq hbase4 idx hidx,
    ht10, by rwa [hrb] at ht6,
    fun r hr => by
      have hne : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
      have hnot : r ∉ guLoadLeClob := fun h => hr (List.mem_cons_of_mem _ h)
      rw [hreg r hnot, hs1r r hne],
    fun a => (hmem' a).trans (hs1m a)⟩

/-! ### 3.2 `ld_pair` (`[96..105]`, 10 insns, `54 + 5*hiLen` cyc with caller `jal t5`) -/

private def guLpA : List (BitVec 32) := guSlice CODE_golf_unpack_sig 94 1
private def guLpB : List (BitVec 32) := guSlice CODE_golf_unpack_sig 96 2
private def guLpC : List (BitVec 32) := guSlice CODE_golf_unpack_sig 99 4

shrincs_block guSymLpA := symRun {} guLpA 0x1000#64 4
shrincs_block guSymLpB := symRun {} guLpB 0x1000#64 4
shrincs_block guSymLpC := symRun {} guLpC 0x1000#64 8

private theorem guIndepLpA : allPcIndep guLpA = true := rfl
private theorem guIndepLpB : allPcIndep guLpB = true := rfl
private theorem guIndepLpC : allPcIndep guLpC = true := rfl
private theorem guMemLpA   : guSymLpA.res.st.mem = [] := rfl

private theorem gu_jal_97  : CODE_golf_unpack_sig[95]?  = some 0x024000ef#32 := by decide
private theorem gu_jal_100 : CODE_golf_unpack_sig[98]? = some 0x018000ef#32 := by decide
private theorem gu_jr_105  : CODE_golf_unpack_sig[103]? = some 0x000f0067#32 := by decide

def guLdPairClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11]

/-- Specification of local `ld_pair` (`[96..105]`, `53 + 5*hiLen` cyc inside, returns via `jr t5`). -/
theorem gu_ld_pair_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 94))
    (ptr dst hiVal : Word) (hiLen : Nat) (hhi1 : 1 ≤ hiLen) (hhi8 : hiLen ≤ 8)
    (hptrHi : ptr.toNat + 8 + hiLen ≤ 0x1000000)
    (hdstAl : dst.toNat % 8 = 0) (hdstHi : dst.toNat + 16 ≤ 0x1000000)
    (hdisj : dst.toNat + 8 ≤ ptr.toNat + 8 ∨ ptr.toNat + 8 + hiLen ≤ dst.toNat)
    (ha0 : s.getReg .x10 = ptr) (ha2 : s.getReg .x12 = BitVec.ofNat 64 hiLen)
    (ha4 : s.getReg .x14 = dst) (ht4 : s.getReg .x29 = hiVal) :
    ∃ t : MachineState,
      Steps image s (58 + 5 * hiLen) (58 + 5 * hiLen) t ∧
      t.pc = s.getReg .x30 &&& ~~~1#64 ∧
      t.getReg .x10 = ptr + BitVec.ofNat 64 (8 + hiLen) ∧
      t.getMem dst = BitVec.ofNat 64 (readBuffer s ptr.toNat 8).toNat ∧
      t.getMem (dst + 8#64) =
        BitVec.ofNat 64 (readBuffer s (ptr.toNat + 8) hiLen).toNat ||| (hiVal <<< ((8 * hiLen) % 64)) ∧
      RegsPreserved guLdPairClob s t ∧
      MemEqOutside [(dst.toNat, dst.toNat + 16)] s t := by
  have hdst8N : (dst + 8#64).toNat = dst.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
  have hptr8N : (ptr + 8#64).toNat = ptr.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
  -- `[96]`: li a1, 8
  have hstA := symRun_reloc guSymLpA guIndepLpA
    (by simpa [guLpA, guSlice] using CodeAt.sub hcode 94 1 (by decide)) s hpc
    (by simp [Result.obligs, guSymLpA.res, Oblig.all])
  set u1 := guSymLpA.res.st.toState s _ with hu1
  have hregA : RegsPreserved [.x11] s u1 := SymState.regsPreserved (by decide) s _
  have hmemA : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemLpA s _
  -- `[97]`: jal ra, load_le (8 B)
  obtain ⟨u2, hstL1, hu2pc, hu2_10, hu2_6, hregL1, hmemL1⟩ :=
    gu_call_load_le hcode hbase4 95 0x024000ef#32 0x24#21 (by decide) gu_jal_97 rfl (by decide) u1
      (by simp only [hu1, SymState.toState_pc, guSymLpA.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      ptr 8 (by decide) (by decide) (by omega)
      ((hregA .x10 (by decide)).trans ha0)
      (by simp [hu1, guSymLpA.res, RegFile.get, E.eval])
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (hmemL1 a).trans (hmemA a)
  have hrb1 : readBuffer u1 ptr.toNat 8 = readBuffer s ptr.toNat 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u1 _ _ b hb, readBuffer_getLsbD s _ _ b hb]; unfold MachineState.getByte; rw [hmemA]
  rw [hrb1] at hu2_6
  -- `[98..99]`: sd t1, 0(a4); mv a1, a2
  have hu2_14 : u2.getReg .x14 = dst := (hregL1 .x14 (by decide)).trans ((hregA .x14 (by decide)).trans ha4)
  have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 hiLen := (hregL1 .x12 (by decide)).trans ((hregA .x12 (by decide)).trans ha2)
  have hstB := symRun_reloc guSymLpB guIndepLpB
    (by simpa [guLpB, guSlice] using CodeAt.sub hcode 96 2 (by decide)) u2 hu2pc
    (by simp only [Result.obligs, guSymLpB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_14, BitVec.add_zero, and_true]
        exact accessValid_of_nat dst 8 (by unfold MEMORY_BYTES; omega) hdstAl)
  set u3 := guSymLpB.res.st.toState u2 _ with hu3
  have hregB : RegsPreserved [.x11] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemB : MemEqOutside [(dst.toNat, dst.toNat + 8)] u2 u3 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
      intro kv hkv; simp only [guSymLpB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hu2_14, BitVec.add_zero] at h1; omega)]
  have hu3_dst : u3.getMem dst = BitVec.ofNat 64 (readBuffer s ptr.toNat 8).toNat := by
    simp only [hu3, SymState.toState_getMem, guSymLpB.res, memEval, Addr.eval, E.eval, hu2_14, hu2_6, BitVec.add_zero, ↓reduceIte]
  -- `[100]`: jal ra, load_le (hiLen B)
  obtain ⟨u4, hstL2, hu4pc, hu4_10, hu4_6, hregL2, hmemL2⟩ :=
    gu_call_load_le hcode hbase4 98 0x018000ef#32 0x18#21 (by decide) gu_jal_100 rfl (by decide) u3
      (by simp only [hu3, SymState.toState_pc, guSymLpB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (ptr + 8#64) hiLen hhi1 hhi8 (by omega)
      ((hregB .x10 (by decide)).trans hu2_10)
      (by simp only [hu3, SymState.toState_getReg, guSymLpB.res, RegFile.get, E.eval, BinOp.eval, hu2_12, BitVec.add_zero])
  have hrb2 : readBuffer u3 (ptr + 8#64).toNat hiLen = readBuffer s (ptr.toNat + 8) hiLen := by
    rw [hptr8N]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u3 _ _ b hb, readBuffer_getLsbD s _ _ b hb]
    unfold MachineState.getByte
    rw [hmemB _ (by intro r hr; simp at hr; subst hr
                    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
                    rcases hdisj with h | h <;> omega), hmem2]
  rw [hrb2] at hu4_6
  -- `[101..104]`: slli t0, a2, 3; sll t0, t4, t0; or t1, t1, t0; sd t1, 8(a4)
  have hu4_12 : u4.getReg .x12 = BitVec.ofNat 64 hiLen :=
    (hregL2 .x12 (by decide)).trans ((hregB .x12 (by decide)).trans hu2_12)
  have hu4_14 : u4.getReg .x14 = dst :=
    (hregL2 .x14 (by decide)).trans ((hregB .x14 (by decide)).trans hu2_14)
  have hu4_29 : u4.getReg .x29 = hiVal :=
    (hregL2 .x29 (by decide)).trans ((hregB .x29 (by decide)).trans ((hregL1 .x29 (by decide)).trans ((hregA .x29 (by decide)).trans ht4)))
  have hstC := symRun_reloc guSymLpC guIndepLpC
    (by simpa [guLpC, guSlice] using CodeAt.sub hcode 99 4 (by decide)) u4 hu4pc
    (by simp only [Result.obligs, guSymLpC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu4_14, and_true]
        exact accessValid_of_nat (dst + 8#64) 8 (by rw [hdst8N]; unfold MEMORY_BYTES; omega) (by rw [hdst8N]; omega))
  set u5 := guSymLpC.res.st.toState u4 _ with hu5
  have hregC : RegsPreserved [.x5, .x6] u4 u5 := SymState.regsPreserved (by decide) u4 _
  have hmemC : MemEqOutside [(dst.toNat + 8, dst.toNat + 16)] u4 u5 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu5, SymState.toState_getMem, memEval_eq_of_ne u4 _ a (by
      intro kv hkv; simp only [guSymLpC.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu4_14] at h1; rw [hdst8N] at h1; omega)]
  -- `[105]`: jr t5
  have hjr := gu_jr hcode 103 0x000f0067#32 .x30 gu_jr_105 rfl u5
    (by simp only [hu5, SymState.toState_pc, guSymLpC.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
  set t := u5.setPC (u5.getReg .x30 &&& ~~~1#64) with ht
  have hregAll : RegsPreserved guLdPairClob s u5 :=
    (hregA.mono (by decide)).trans
      ((hregL1.mono (by decide)).trans
        ((hregB.mono (by decide)).trans
          ((hregL2.mono (by decide)).trans (hregC.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have hsh3 : (BitVec.ofNat 64 hiLen <<< 3).toNat % 64 = (8 * hiLen) % 64 := by
    rw [bv_shl_ofNat_toNat hiLen 3 (by decide) (by omega), show hiLen * 2 ^ 3 = 8 * hiLen by omega]
  have hptrAdd : ptr + 8#64 + BitVec.ofNat 64 hiLen = ptr + BitVec.ofNat 64 (8 + hiLen) := by
    rw [BitVec.add_assoc]; congr 1; exact bv_ofNat_add 8 hiLen
  refine ⟨t, Steps.of_eq (hstA.trans (hstL1.trans (hstB.trans (hstL2.trans (hstC.trans hjr)))))
      (by rw [show guSymLpA.res.steps = 1 from rfl, show guSymLpB.res.steps = 2 from rfl,
              show guSymLpC.res.steps = 4 from rfl]; omega)
      (by rw [show guSymLpA.res.cycles = 1 from rfl, show guSymLpB.res.cycles = 2 from rfl,
              show guSymLpC.res.cycles = 4 from rfl]; omega),
    by change u5.getReg .x30 &&& ~~~1#64 = _; rw [hregAll .x30 (by decide)],
    by rw [ht, MachineState.getReg_setPC, hregC .x10 (by decide), hu4_10, hptrAdd],
    by rw [ht, MachineState.getMem_setPC,
           hmemC dst (by intro r hr; simp at hr; subst hr; omega), hmemL2, hu3_dst],
    by rw [ht, MachineState.getMem_setPC]
       simp only [hu5, SymState.toState_getMem, guSymLpC.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu4_14, hu4_12, hu4_29, hu4_6, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh3, ↓reduceIte],
    fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hregAll r hr,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [ht, MachineState.getMem_setPC,
          hmemC a (by intro r hr; simp at hr; subst hr; omega), hmemL2,
          hmemB a (by intro r hr; simp at hr; subst hr; omega), hmem2]⟩

/-- Call wrapper for `jal t5, ld_pair` (`59 + 5*hiLen` cyc). -/
theorem gu_call_ld_pair {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21) (hidx : 4 * (idx + 1) < 2 ^ 64)
    (hw : CODE_golf_unpack_sig[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x30 imm)))
    (htgt : BitVec.ofNat 64 (4 * idx) + signExtend21 imm = BitVec.ofNat 64 (4 * 94))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (ptr dst hiVal : Word) (hiLen : Nat) (hhi1 : 1 ≤ hiLen) (hhi8 : hiLen ≤ 8)
    (hptrHi : ptr.toNat + 8 + hiLen ≤ 0x1000000)
    (hdstAl : dst.toNat % 8 = 0) (hdstHi : dst.toNat + 16 ≤ 0x1000000)
    (hdisj : dst.toNat + 8 ≤ ptr.toNat + 8 ∨ ptr.toNat + 8 + hiLen ≤ dst.toNat)
    (ha0 : s.getReg .x10 = ptr) (ha2 : s.getReg .x12 = BitVec.ofNat 64 hiLen)
    (ha4 : s.getReg .x14 = dst) (ht4 : s.getReg .x29 = hiVal) :
    ∃ t : MachineState,
      Steps image s (59 + 5 * hiLen) (59 + 5 * hiLen) t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x10 = ptr + BitVec.ofNat 64 (8 + hiLen) ∧
      t.getMem dst = BitVec.ofNat 64 (readBuffer s ptr.toNat 8).toNat ∧
      t.getMem (dst + 8#64) =
        BitVec.ofNat 64 (readBuffer s (ptr.toNat + 8) hiLen).toNat ||| (hiVal <<< ((8 * hiLen) % 64)) ∧
      RegsPreserved (.x30 :: guLdPairClob) s t ∧
      MemEqOutside [(dst.toNat, dst.toNat + 16)] s t := by
  have hjal := gu_jal hcode idx w .x30 imm hw hdec s hpc
  set s1 := (s.setReg .x30 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 94) := by
    rw [hs1]; change s.pc + signExtend21 imm = _; rw [hpc, BitVec.add_assoc, htgt]
  have hs1r : ∀ r, r ≠ .x30 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, ht10, hmd0, hmd8, hreg, hmem'⟩ :=
    gu_ld_pair_spec hcode hbase4 s1 hs1pc ptr dst hiVal hiLen hhi1 hhi8 hptrHi hdstAl hdstHi hdisj
      ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x12 (by decide)).trans ha2)
      ((hs1r .x14 (by decide)).trans ha4) ((hs1r .x29 (by decide)).trans ht4)
  have hrb0 : readBuffer s1 ptr.toNat 8 = readBuffer s ptr.toNat 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD s1 _ _ b hb, readBuffer_getLsbD s _ _ b hb]; unfold MachineState.getByte; rw [hs1m]
  have hrb1 : readBuffer s1 (ptr.toNat + 8) hiLen = readBuffer s (ptr.toNat + 8) hiLen := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD s1 _ _ b hb, readBuffer_getLsbD s _ _ b hb]; unfold MachineState.getByte; rw [hs1m]
  rw [hrb0] at hmd0; rw [hrb1] at hmd8
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by omega) (by omega),
    by rw [htpc, hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
       exact jal_ret_pc_eq hbase4 idx hidx,
    ht10, hmd0, hmd8,
    fun r hr => by
      have hne : r ≠ .x30 := fun h => hr (h ▸ List.mem_cons_self ..)
      have hnot : r ∉ guLdPairClob := fun h => hr (List.mem_cons_of_mem _ h)
      rw [hreg r hnot, hs1r r hne],
    fun a ha => (hmem' a ha).trans (hs1m a)⟩

/-! ### 3.3 `get_rad` (`[115..122]`, 8 insns, `≤ 8` cyc inside, `≤ 9` with caller `jal ra`) -/

private def guGrA : List (BitVec 32) := guSlice CODE_golf_unpack_sig 113 3
private def guGrB : List (BitVec 32) := guSlice CODE_golf_unpack_sig 116 2
private def guGrC : List (BitVec 32) := guSlice CODE_golf_unpack_sig 118 2

shrincs_block guSymGrA := symRun {} guGrA 0x1000#64 6
shrincs_block guSymGrB := symRun {} guGrB 0x1000#64 4
shrincs_block guSymGrC := symRun {} guGrC 0x1000#64 4

private theorem guIndepGrA : allPcIndep guGrA = true := rfl
private theorem guIndepGrB : allPcIndep guGrB = true := rfl
private theorem guIndepGrC : allPcIndep guGrC = true := rfl
private theorem guMemGrA   : guSymGrA.res.st.mem = [] := rfl
private theorem guMemGrB   : guSymGrB.res.st.mem = [] := rfl
private theorem guMemGrC   : guSymGrC.res.st.mem = [] := rfl

private theorem gu_ret_122 : CODE_golf_unpack_sig[120]? = some 0x00008067#32 := by decide

def guGetRadClob : List Reg := [.x6, .x28]

/-- Signed offset `8*k - 80` as a 64-bit `Word` (for `k ∈ 0..181`). -/
abbrev guKOff (k : Nat) : Word := BitVec.ofNat 64 (8 * k) - 80#64

theorem guKOff_add8 (k : Nat) : guKOff k + 8#64 = guKOff (k + 1) := by
  unfold guKOff
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-80#64) 8#64, ← BitVec.add_assoc,
    show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
    show 8 * k + 8 = 8 * (k + 1) by omega, ← BitVec.sub_eq_add_neg]

theorem guKOff_slt (a b : Nat) (ha : a ≤ 181) (hb : b ≤ 181) :
    (guKOff a).slt (guKOff b) = decide (a < b) := by
  have htoInt : ∀ k ≤ 181, (guKOff k).toInt = (8 * k : Int) - 80 := by
    intro k hk
    unfold guKOff
    by_cases h10 : k < 10
    · have hsub : BitVec.ofNat 64 (8 * k) - 80#64 = BitVec.ofNat 64 (2 ^ 64 - (80 - 8 * k)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [hsub, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega)]
      split_ifs <;> omega
    · have hsub : BitVec.ofNat 64 (8 * k) - 80#64 = BitVec.ofNat 64 (8 * k - 80) := by
        rw [show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, bv_ofNat_sub (by omega) (by omega)]
      rw [hsub, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega)]
      split_ifs <;> omega
  simp only [BitVec.slt, htoInt a ha, htoInt b hb]
  by_cases h : a < b <;> simp [h]

theorem guKOff_add_rodata (k : Nat) (hk : k < 10) :
    0x1000000#64 + guKOff k = DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * k) := by
  unfold guKOff
  have hsub : BitVec.ofNat 64 (8 * k) - 80#64 = BitVec.ofNat 64 (2 ^ 64 - (80 - 8 * k)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hsub]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_SMALL_HEAD]
  omega

/-- Specification of local `get_rad` (`[115..122]`, `≤ 8` cyc inside). -/
theorem gu_get_rad_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig)
    (k : Nat) (hk : k < 181) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 113))
    (hro : RodataAt s)
    (ht0 : s.getReg .x5 = guKOff k) (ha5 : s.getReg .x15 = 0x1000000#64) :
    ∃ t : MachineState, ∃ st : Nat,
      st ≤ 8 ∧ Steps image s st st t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (guRadFast k) ∧
      RegsPreserved guGetRadClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have h40 : (40#64 : Word) = guKOff 15 := by decide
  have h0  : (0#64  : Word) = guKOff 10 := by decide
  have hstA := symRun_reloc guSymGrA guIndepGrA
    (by simpa [guGrA, guSlice] using CodeAt.sub hcode 113 3 (by decide)) s hpc
    (by simp [Result.obligs, guSymGrA.res, Oblig.all])
  set u1 := guSymGrA.res.st.toState s _ with hu1
  have hregA : RegsPreserved guGetRadClob s u1 := SymState.regsPreserved (by decide) s _
  have hmemA : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemGrA s _
  by_cases h15 : 15 ≤ k
  · have hge15 : (!((guKOff k).slt 40#64)) = true := by
      rw [h40, guKOff_slt k 15 (by omega) (by decide), decide_eq_false (by omega)]; rfl
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 120) := by
      simp only [hu1, SymState.toState_pc, guSymGrA.res, E.eval, CmpOp.eval, ht0, hge15, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hret := Steps.of_ret hcode 120 gu_ret_122 u1 hu1pc
    set t := u1.setPC (u1.getReg .x1 &&& ~~~1#64) with ht
    refine ⟨t, 4, by decide, Steps.of_eq (hstA.trans hret)
        (by rw [show guSymGrA.res.steps = 3 from rfl]) (by rw [show guSymGrA.res.cycles = 3 from rfl]),
      by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hregA .x1 (by decide)],
      by rw [ht, MachineState.getReg_setPC]
         simp only [hu1, SymState.toState_getReg, guSymGrA.res, RegFile.get, E.eval]
         have : guRadFast k = 133 := by unfold guRadFast; rw [if_neg (by omega), if_neg (by omega), if_pos hk]
         rw [this],
      fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hregA r hr,
      fun a => by rw [ht, MachineState.getMem_setPC, hmemA]⟩
  · have hge15 : (!((guKOff k).slt 40#64)) = false := by
      rw [h40, guKOff_slt k 15 (by omega) (by decide), decide_eq_true (by omega)]; rfl
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 116) := by
      simp only [hu1, SymState.toState_pc, guSymGrA.res, E.eval, CmpOp.eval, ht0, hge15,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hstB := symRun_reloc guSymGrB guIndepGrB
      (by simpa [guGrB, guSlice] using CodeAt.sub hcode 116 2 (by decide)) u1 hu1pc
      (by simp [Result.obligs, guSymGrB.res, Oblig.all])
    set u2 := guSymGrB.res.st.toState u1 _ with hu2
    have hregB : RegsPreserved [.x6] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hmemB : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil guMemGrB u1 _
    have hu1_5 : u1.getReg .x5 = guKOff k := (hregA .x5 (by decide)).trans ht0
    by_cases h10 : 10 ≤ k
    · have hge10 : (!((guKOff k).slt 0#64)) = true := by
        rw [h0, guKOff_slt k 10 (by omega) (by decide), decide_eq_false (by omega)]; rfl
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 120) := by
        simp only [hu2, SymState.toState_pc, guSymGrB.res, E.eval, CmpOp.eval, hu1_5, hge10, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hret := Steps.of_ret hcode 120 gu_ret_122 u2 hu2pc
      set t := u2.setPC (u2.getReg .x1 &&& ~~~1#64) with ht
      have hregAB : RegsPreserved guGetRadClob s u2 :=
        hregA.trans (hregB.mono (by decide)) (fun _ h => h) (fun _ h => h)
      refine ⟨t, 6, by decide, Steps.of_eq (hstA.trans (hstB.trans hret))
          (by rw [show guSymGrA.res.steps = 3 from rfl, show guSymGrB.res.steps = 2 from rfl])
          (by rw [show guSymGrA.res.cycles = 3 from rfl, show guSymGrB.res.cycles = 2 from rfl]),
        by change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregAB .x1 (by decide)],
        by rw [ht, MachineState.getReg_setPC]
           simp only [hu2, SymState.toState_getReg, guSymGrB.res, RegFile.get, E.eval]
           have : guRadFast k = 139 := by unfold guRadFast; rw [if_neg (by omega), if_pos (by omega)]
           rw [this],
        fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hregAB r hr,
        fun a => by rw [ht, MachineState.getMem_setPC, hmemB, hmemA]⟩
    · have hge10 : (!((guKOff k).slt 0#64)) = false := by
        rw [h0, guKOff_slt k 10 (by omega) (by decide), decide_eq_true (by omega)]; rfl
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 118) := by
        simp only [hu2, SymState.toState_pc, guSymGrB.res, E.eval, CmpOp.eval, hu1_5, hge10,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hu2_5 : u2.getReg .x5 = guKOff k := (hregB .x5 (by decide)).trans hu1_5
      have hu2_15 : u2.getReg .x15 = 0x1000000#64 := (hregB .x15 (by decide)).trans ((hregA .x15 (by decide)).trans ha5)
      have hroAddr := guKOff_add_rodata k (by omega)
      have hroToNat : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * k)).toNat = 0xffffb0 + 8 * k := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RO_SMALL_HEAD]; omega
      have hstC := symRun_reloc guSymGrC guIndepGrC
        (by simpa [guGrC, guSlice] using CodeAt.sub hcode 118 2 (by decide)) u2 hu2pc
        (by simp only [Result.obligs, guSymGrC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu2_5, hu2_15, hroAddr, BitVec.add_zero, and_true]
            exact accessValid_of_nat _ 8 (by rw [hroToNat]; unfold MEMORY_BYTES; omega) (by rw [hroToNat]; omega))
      set u3 := guSymGrC.res.st.toState u2 _ with hu3
      have hregC : RegsPreserved guGetRadClob u2 u3 := SymState.regsPreserved (by decide) u2 _
      have hmemC : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil guMemGrC u2 _
      have hret := Steps.of_ret hcode 120 gu_ret_122 u3
        (by simp only [hu3, SymState.toState_pc, guSymGrC.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      set t := u3.setPC (u3.getReg .x1 &&& ~~~1#64) with ht
      have hregAll : RegsPreserved guGetRadClob s u3 :=
        hregA.trans ((hregB.mono (by decide)).trans hregC (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
      refine ⟨t, 8, le_rfl, Steps.of_eq (hstA.trans (hstB.trans (hstC.trans hret)))
          (by rw [show guSymGrA.res.steps = 3 from rfl, show guSymGrB.res.steps = 2 from rfl,
                  show guSymGrC.res.steps = 2 from rfl])
          (by rw [show guSymGrA.res.cycles = 3 from rfl, show guSymGrB.res.cycles = 2 from rfl,
                  show guSymGrC.res.cycles = 2 from rfl]),
        by change u3.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
        by rw [ht, MachineState.getReg_setPC]
           simp only [hu3, SymState.toState_getReg, guSymGrC.res, RegFile.get, E.eval, BinOp.eval,
             hu2_5, hu2_15, hroAddr, BitVec.add_zero, hmemB, hmemA]
           rw [hro.smallHead k (by omega), guRadFast_eq_smallHeadRad k (by omega)],
        fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hregAll r hr,
        fun a => by rw [ht, MachineState.getMem_setPC, hmemC, hmemB, hmemA]⟩

/-- Call wrapper for `jal ra, get_rad` (`≤ 9` cyc). -/
theorem gu_call_get_rad {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21) (hidx : 4 * (idx + 1) < 2 ^ 64)
    (hw : CODE_golf_unpack_sig[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : BitVec.ofNat 64 (4 * idx) + signExtend21 imm = BitVec.ofNat 64 (4 * 113))
    (k : Nat) (hk : k < 181) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (hro : RodataAt s)
    (ht0 : s.getReg .x5 = guKOff k) (ha5 : s.getReg .x15 = 0x1000000#64) :
    ∃ t : MachineState, ∃ st : Nat,
      st ≤ 9 ∧ Steps image s st st t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (guRadFast k) ∧
      RegsPreserved (.x1 :: guGetRadClob) s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hjal := gu_jal hcode idx w .x1 imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 113) := by
    rw [hs1]; change s.pc + signExtend21 imm = _; rw [hpc, BitVec.add_assoc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, st0, hst0_le, hst, htpc, ht6, hreg, hmem'⟩ :=
    gu_get_rad_spec hcode k hk s1 hs1pc (rodataAt_of_memEq hro hs1m)
      ((hs1r .x5 (by decide)).trans ht0) ((hs1r .x15 (by decide)).trans ha5)
  refine ⟨t, 1 + st0, by omega, hjal.trans hst,
    by rw [htpc, hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
       exact jal_ret_pc_eq hbase4 idx hidx,
    ht6,
    fun r hr => by
      have hne : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
      have hnot : r ∉ guGetRadClob := fun h => hr (List.mem_cons_of_mem _ h)
      rw [hreg r hnot, hs1r r hne],
    fun a => (hmem' a).trans (hs1m a)⟩

/-! ============================================================================
    SECTION 4: Phase 1 (`[0..19]`): Region 2 (`r`, `mid0`, `mid1`) + 42 Limbs
    ============================================================================ -/

private def guP1A     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 0 8
private def guP1B     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 9 2
private def guP1C     : List (BitVec 32) := guSlice CODE_golf_unpack_sig 12 3
private def guLimPre  : List (BitVec 32) := guSlice CODE_golf_unpack_sig 15 1
private def guLimPost : List (BitVec 32) := guSlice CODE_golf_unpack_sig 17 2

shrincs_block guSymP1A     := symRun {} guP1A     0x1000#64 12
shrincs_block guSymP1B     := symRun {} guP1B     0x1000#64 4
shrincs_block guSymP1C     := symRun {} guP1C     0x1000#64 4
shrincs_block guSymLimPre  := symRun {} guLimPre  0x1000#64 6
shrincs_block guSymLimPost := symRun {} guLimPost 0x1000#64 4

private theorem guIndepP1A     : allPcIndep guP1A     = true := rfl
private theorem guIndepP1B     : allPcIndep guP1B     = true := rfl
private theorem guIndepP1C     : allPcIndep guP1C     = true := rfl
private theorem guIndepLimPre  : allPcIndep guLimPre  = true := rfl
private theorem guIndepLimPost : allPcIndep guLimPost = true := rfl

private theorem guMemP1A    : guSymP1A.res.st.mem    = [] := rfl
private theorem guMemP1B    : guSymP1B.res.st.mem    = [] := rfl
private theorem guMemP1C    : guSymP1C.res.st.mem    = [] := rfl
private theorem guMemLimPre : guSymLimPre.res.st.mem = [] := rfl

private theorem gu_jal_8  : CODE_golf_unpack_sig[8]?  = some 0x15800f6f#32 := by decide
private theorem gu_jal_11 : CODE_golf_unpack_sig[11]? = some 0x14c00f6f#32 := by decide
private theorem gu_jal_16 : CODE_golf_unpack_sig[16]? = some 0x160000ef#32 := by decide

private theorem gu_small_limb41_of_readBuffer {s : MachineState} {raw : Sig}
    (hraw : readBuffer s 80 S_BYTES = raw) (hz : s.getMem 0xb58#64 = 0#64) :
    (readBuffer s 0xb56 4).toNat =
      ((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * 41)) % 2 ^ 32 := by
  rw [← small_limb3_of_readBuffer hraw]
  have hb2 : s.getByte (BitVec.ofNat 64 (0xb56 + 2)) = 0#8 := by
    unfold MachineState.getByte
    rw [show alignToDword (BitVec.ofNat 64 (0xb56 + 2)) = 0xb58#64 by decide, hz]; rfl
  have hb3 : s.getByte (BitVec.ofNat 64 (0xb56 + 3)) = 0#8 := by
    unfold MachineState.getByte
    rw [show alignToDword (BitVec.ofNat 64 (0xb56 + 3)) = 0xb58#64 by decide, hz]; rfl
  unfold readBuffer
  have hsum4 : ∑ i ∈ Finset.range 4, (s.getByte (BitVec.ofNat 64 (0xb56 + i))).toNat * 2 ^ (8 * i) =
      ∑ i ∈ Finset.range 2, (s.getByte (BitVec.ofNat 64 (0xb56 + i))).toNat * 2 ^ (8 * i) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hb3, hb2]; simp
  rw [hsum4]
  have hlt2 : ∑ i ∈ Finset.range 2, (s.getByte (BitVec.ofNat 64 (0xb56 + i))).toNat * 2 ^ (8 * i) < 2 ^ 16 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 := (s.getByte (BitVec.ofNat 64 (0xb56 + 0))).isLt
    have h1 := (s.getByte (BitVec.ofNat 64 (0xb56 + 1))).isLt
    omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : _ < 2 ^ (8 * 4)), Nat.mod_eq_of_lt (by omega : _ < 2 ^ (8 * 2))]

private theorem gu_load_limbs_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) :
    let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 42) (s : MachineState),
      readBuffer s 80 S_BYTES = raw →
      s.getMem 0xb58#64 = 0#64 →
      s.pc = base + BitVec.ofNat 64 (4 * 15) →
      s.getReg .x10 = BitVec.ofNat 64 (0xab2 + 4 * k) →
      s.getReg .x11 = 4#64 →
      s.getReg .x13 = BitVec.ofNat 64 (0x1ff8 + 8 * k) →
      s.getReg .x14 = 0x2148#64 →
      (∀ i < k, s.getMem (ADDR_NARR + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 ((smallVal / 2 ^ (32 * i)) % 2 ^ 32)) →
      ∃ t : MachineState, ∃ st : Nat,
        st ≤ 28 * (rem + 1) ∧ Steps image s st st t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 19) ∧
        t.getReg .x13 = 0x2148#64 ∧
        GuLimbsAt t 42 smallVal ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x13] s t ∧
        MemEqOutside [(0x2000 + 8 * k, 0x2150)] s t := by
  intro smallVal rem
  induction rem with
  | zero =>
    intro k hkr s hraw hzb58 hpc ha0 ha1 ha3 ha4 hprev
    have hk : k = 41 := by omega
    subst hk
    have hstP := symRun_reloc guSymLimPre guIndepLimPre
      (by simpa [guLimPre, guSlice] using CodeAt.sub hcode 15 1 (by decide)) s hpc
      (by simp [Result.obligs, guSymLimPre.res, Oblig.all])
    set u1 := guSymLimPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x13] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemLimPre s _
    have hu1_13 : u1.getReg .x13 = 0x2148#64 := by
      simp only [hu1, SymState.toState_getReg, guSymLimPre.res, RegFile.get, E.eval, BinOp.eval, ha3]; decide
    have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 4 := (hregP .x11 (by decide)).trans ha1
    obtain ⟨u2, hstL, hu2pc, _, hu2_6, hregL, hmemL⟩ :=
      gu_call_load_le hcode hbase4 16 0x160000ef#32 0x160#21 (by decide) gu_jal_16 rfl (by decide) u1
        (by simp only [hu1, SymState.toState_pc, guSymLimPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (BitVec.ofNat 64 0xb56) 4 (by decide) (by decide) (by decide)
        (by rw [hregP .x10 (by decide), ha0]) hu1_11
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (hmemL a).trans (hmemP a)
    have hu2_6' : u2.getReg .x6 = BitVec.ofNat 64 ((smallVal / 2 ^ (32 * 41)) % 2 ^ 32) := by
      rw [hu2_6, show (BitVec.ofNat 64 0xb56).toNat = 0xb56 by decide]
      exact congrArg (BitVec.ofNat 64)
        (gu_small_limb41_of_readBuffer (readBuffer_of_memEq hraw hmemP) ((hmemP 0xb58#64).trans hzb58))
    have hu2_13 : u2.getReg .x13 = 0x2148#64 := (hregL .x13 (by decide)).trans hu1_13
    have hu2_14 : u2.getReg .x14 = 0x2148#64 := (hregL .x14 (by decide)).trans ((hregP .x14 (by decide)).trans ha4)
    have hstQ := symRun_reloc guSymLimPost guIndepLimPost
      (by simpa [guLimPost, guSlice] using CodeAt.sub hcode 17 2 (by decide)) u2 hu2pc
      (by simp only [Result.obligs, guSymLimPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_13, BitVec.add_zero, and_true]; decide)
    set t := guSymLimPost.res.st.toState u2 _ with ht
    have hregQ : RegsPreserved [] u2 t := SymState.regsPreserved (by decide) u2 _
    have hmemQ : MemEqOutside [(0x2148, 0x2150)] u2 t := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [ht, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [guSymLimPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, hu2_13, BitVec.add_zero] at h1; change a.toNat = 0x2148 at h1; omega)]
    have hregAll : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x13] s t :=
      (hregP.mono (by decide)).trans
        ((hregL.mono (by decide)).trans (hregQ.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    refine ⟨t, 28, by decide, Steps.of_eq (hstP.trans (hstL.trans hstQ))
        (by rw [show guSymLimPre.res.steps = 1 from rfl, show guSymLimPost.res.steps = 2 from rfl])
        (by rw [show guSymLimPre.res.cycles = 1 from rfl, show guSymLimPost.res.cycles = 2 from rfl]),
      by simp only [ht, SymState.toState_pc, guSymLimPost.res, E.eval, CmpOp.eval, hu2_13, hu2_14]
         rw [show BitVec.ult 0x2148#64 0x2148#64 = false by decide]
         simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by rw [hregQ .x13 (by decide), hu2_13],
      ⟨lt_trans (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).isLt (by decide), fun i hi => by
        by_cases hi41 : i = 41
        · subst hi41
          simp only [ht, SymState.toState_getMem, guSymLimPost.res, memEval, Addr.eval, E.eval,
            hu2_13, hu2_6', BitVec.add_zero]
          rw [if_pos (by decide)]
        · have ha : (ADDR_NARR + BitVec.ofNat 64 (8 * i)).toNat = 0x2000 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmemQ _ (by intro r hr; simp at hr; subst hr; omega), hmem2]
          exact hprev i (by omega)⟩,
      hregAll,
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega), hmem2]⟩
  | succ r ih =>
    intro k hkr s hraw hzb58 hpc ha0 ha1 ha3 ha4 hprev
    have hk41 : k < 41 := by omega
    have hstP := symRun_reloc guSymLimPre guIndepLimPre
      (by simpa [guLimPre, guSlice] using CodeAt.sub hcode 15 1 (by decide)) s hpc
      (by simp [Result.obligs, guSymLimPre.res, Oblig.all])
    set u1 := guSymLimPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x13] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemLimPre s _
    have haddrK : BitVec.ofNat 64 (0x1ff8 + 8 * k) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (8 * k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
    have haddrK_toNat : (ADDR_NARR + BitVec.ofNat 64 (8 * k)).toNat = 0x2000 + 8 * k := by
      rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hu1_13 : u1.getReg .x13 = ADDR_NARR + BitVec.ofNat 64 (8 * k) := by
      simp only [hu1, SymState.toState_getReg, guSymLimPre.res, RegFile.get, E.eval, BinOp.eval, ha3, haddrK]
    have hultT : (ADDR_NARR + BitVec.ofNat 64 (8 * k)).ult 0x2148#64 = true := by
      rw [BitVec.ult, haddrK_toNat, show (0x2148#64 : Word).toNat = 0x2148 from rfl, decide_eq_true (by omega)]
    have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 4 := (hregP .x11 (by decide)).trans ha1
    obtain ⟨u2, hstL, hu2pc, hu2_10, hu2_6, hregL, hmemL⟩ :=
      gu_call_load_le hcode hbase4 16 0x160000ef#32 0x160#21 (by decide) gu_jal_16 rfl (by decide) u1
        (by simp only [hu1, SymState.toState_pc, guSymLimPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (BitVec.ofNat 64 (0xab2 + 4 * k)) 4 (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        ((hregP .x10 (by decide)).trans ha0) hu1_11
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (hmemL a).trans (hmemP a)
    have hu2_6' : u2.getReg .x6 = BitVec.ofNat 64 ((smallVal / 2 ^ (32 * k)) % 2 ^ 32) := by
      rw [hu2_6, bv_ofNat_toNat_of_lt (by omega)]
      exact congrArg (BitVec.ofNat 64) (small_limb4_of_readBuffer (readBuffer_of_memEq hraw hmemP) k hk41)
    have hu2_13 : u2.getReg .x13 = ADDR_NARR + BitVec.ofNat 64 (8 * k) := (hregL .x13 (by decide)).trans hu1_13
    have hu2_14 : u2.getReg .x14 = 0x2148#64 := (hregL .x14 (by decide)).trans ((hregP .x14 (by decide)).trans ha4)
    have hstQ := symRun_reloc guSymLimPost guIndepLimPost
      (by simpa [guLimPost, guSlice] using CodeAt.sub hcode 17 2 (by decide)) u2 hu2pc
      (by simp only [Result.obligs, guSymLimPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_13, BitVec.add_zero, and_true]
          exact accessValid_of_nat _ 8 (by rw [haddrK_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddrK_toNat]; omega))
    set u3 := guSymLimPost.res.st.toState u2 _ with hu3
    have hregQ : RegsPreserved [] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemQ : MemEqOutside [(0x2000 + 8 * k, 0x2000 + 8 * (k + 1))] u2 u3 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [guSymLimPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, hu2_13, BitVec.add_zero] at h1; rw [haddrK_toNat] at h1; omega)]
    have hmem3 : MemEqOutside [(0x2000 + 8 * k, 0x2000 + 8 * (k + 1))] s u3 := fun a ha =>
      (hmemQ a ha).trans (hmem2 a)
    have hreg3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x13] s u3 :=
      (hregP.mono (by decide)).trans
        ((hregL.mono (by decide)).trans (hregQ.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 15) := by
      simp only [hu3, SymState.toState_pc, guSymLimPost.res, E.eval, CmpOp.eval, hu2_13, hu2_14, hultT, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 (0xab2 + 4 * (k + 1)) := by
      rw [hregQ .x10 (by decide), hu2_10, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 (0x1ff8 + 8 * (k + 1)) := by
      rw [hregQ .x13 (by decide), hu2_13]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
    have hprev3 : ∀ i < k + 1, u3.getMem (ADDR_NARR + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 ((smallVal / 2 ^ (32 * i)) % 2 ^ 32) := fun i hi => by
      by_cases hik : i = k
      · subst hik
        simp only [hu3, SymState.toState_getMem, guSymLimPost.res, memEval, Addr.eval, E.eval,
          hu2_13, hu2_6', BitVec.add_zero, ↓reduceIte]
      · have ha : (ADDR_NARR + BitVec.ofNat 64 (8 * i)).toNat = 0x2000 + 8 * i := by
          rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [hmem3 _ (by intro r hr; simp at hr; subst hr; omega)]
        exact hprev i (by omega)
    obtain ⟨t, stT, hstT_le, hstT, htpc, ht13, hlimT, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u3
        (readBuffer_of_memEqOutside hraw hmem3 (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; omega))
        ((hmem3 0xb58#64 (by intro r hr; simp at hr; subst hr; left; change (0xb58 : Nat) < _; omega)).trans hzb58)
        hu3pc hu3_10 ((hregQ .x11 (by decide)).trans ((hregL .x11 (by decide)).trans hu1_11))
        hu3_13 ((hregQ .x14 (by decide)).trans hu2_14) hprev3
    refine ⟨t, 28 + stT, by omega,
      Steps.of_eq (hstP.trans (hstL.trans (hstQ.trans hstT)))
        (by rw [show guSymLimPre.res.steps = 1 from rfl, show guSymLimPost.res.steps = 2 from rfl]; omega)
        (by rw [show guSymLimPre.res.cycles = 1 from rfl, show guSymLimPost.res.cycles = 2 from rfl]; omega),
      htpc, ht13, hlimT,
      hreg3.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
            hmem3 a (by intro r hr; simp at hr; subst hr; omega)]⟩

/-- Phase 1 (`[0..19]`): save `ra` in `t6`, load `rLo`/`rHi` into `ADDR_R97`, `mid0`/`mid1` into
    `0x1fe8..0x1ff8`, and 42 `SMALL167` limbs into `ADDR_NARR[0..41]`. -/
theorem gu_phase1_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_unpack_sig) (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) (s : MachineState) (hpc : s.pc = base)
    (hraw : readBuffer s 80 S_BYTES = raw)
    (hzb58 : s.getMem 0xb58#64 = 0#64) :
    let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
    ∃ t : MachineState, ∃ st : Nat,
      st ≤ 1450 ∧ Steps image s st st t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 19) ∧
      t.getReg .x31 = s.getReg .x1 ∧
      t.getReg .x16 = ADDR_NARR ∧
      t.getReg .x17 = 0x1848#64 ∧
      t.getReg .x13 = 0x2148#64 ∧
      (∀ digs, t.getMem ADDR_R97 = (mkDecodedSig raw digs).r.extractLsb' 0 64 ∧
               t.getMem (ADDR_R97 + 8#64) = ((mkDecodedSig raw digs).r.extractLsb' 64 32).setWidth 64) ∧
      t.getMem 0x1fe8#64 = raw.extractLsb' BIT_OFF_MID 64 ∧
      t.getMem 0x1ff0#64 = raw.extractLsb' (BIT_OFF_MID + 64) 64 ∧
      GuLimbsAt t 42 smallVal ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1060, 0x1070), (0x1fe8, 0x2150)] s t := by
  intro smallVal
  -- `[0..7]` setup
  have hstA := symRun_reloc guSymP1A guIndepP1A
    (by simpa [guP1A, guSlice] using CodeAt.sub hcode 0 8 (by decide)) s hpc
    (by simp [Result.obligs, guSymP1A.res, Oblig.all])
  set u1 := guSymP1A.res.st.toState s _ with hu1
  have hregA : RegsPreserved [.x10, .x12, .x14, .x16, .x17, .x29, .x31] s u1 := SymState.regsPreserved (by decide) s _
  have hmemA : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil guMemP1A s _
  have hu1_31 : u1.getReg .x31 = s.getReg .x1 := by
    simp only [hu1, SymState.toState_getReg, guSymP1A.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  have hu1_16 : u1.getReg .x16 = ADDR_NARR := by
    simp only [hu1, SymState.toState_getReg, guSymP1A.res, RegFile.get, E.eval]
  have hu1_17 : u1.getReg .x17 = 0x1848#64 := by
    simp only [hu1, SymState.toState_getReg, guSymP1A.res, RegFile.get, E.eval, BinOp.eval]
  -- `[8]` jal t5, ld_pair (`rLo` -> `0x1060`, `rHi` -> `0x1068`)
  obtain ⟨u2, hstR, hu2pc, hu2_10, hu2_r0, hu2_r8, hregR, hmemR⟩ :=
    gu_call_ld_pair hcode hbase4 8 0x15800f6f#32 0x158#21 (by decide) gu_jal_8 rfl (by decide) u1
      (by simp only [hu1, SymState.toState_pc, guSymP1A.res, E.eval]; exact bv_reloc_eq base _ _ rfl)
      0xa96#64 ADDR_R97 0#64 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp only [hu1, SymState.toState_getReg, guSymP1A.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu1, guSymP1A.res, RegFile.get, E.eval])
      (by simp only [hu1, SymState.toState_getReg, guSymP1A.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu1, guSymP1A.res, RegFile.get, E.eval])
  have hraw1 : readBuffer u1 80 S_BYTES = raw := readBuffer_of_memEq hraw hmemA
  have hu2_r : ∀ digs, u2.getMem ADDR_R97 = (mkDecodedSig raw digs).r.extractLsb' 0 64 ∧
      u2.getMem (ADDR_R97 + 8#64) = ((mkDecodedSig raw digs).r.extractLsb' 64 32).setWidth 64 := fun digs => by
    refine ⟨?_, ?_⟩
    · rw [hu2_r0]; exact gu_rLo_of_readBuffer hraw1
    · rw [hu2_r8, show (0#64 : Word) <<< ((8 * 4) % 64) = 0#64 from by decide, BitVec.or_zero]
      exact gu_rHi_of_readBuffer hraw1
  -- `[9..10]` setup mid
  have hu2_16 : u2.getReg .x16 = ADDR_NARR := (hregR .x16 (by decide)).trans hu1_16
  have hstB := symRun_reloc guSymP1B guIndepP1B
    (by simpa [guP1B, guSlice] using CodeAt.sub hcode 9 2 (by decide)) u2 hu2pc
    (by simp [Result.obligs, guSymP1B.res, Oblig.all])
  set u3 := guSymP1B.res.st.toState u2 _ with hu3
  have hregB : RegsPreserved [.x12, .x14] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemB : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil guMemP1B u2 _
  -- `[11]` jal t5, ld_pair (`mid0` -> `0x1fe8`, `mid1` -> `0x1ff0`)
  obtain ⟨u4, hstM, hu4pc, hu4_10, hu4_m0, hu4_m8, hregM, hmemM⟩ :=
    gu_call_ld_pair hcode hbase4 11 0x14c00f6f#32 0x14c#21 (by decide) gu_jal_11 rfl (by decide) u3
      (by simp only [hu3, SymState.toState_pc, guSymP1B.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      0xaa2#64 0x1fe8#64 0#64 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hregB .x10 (by decide), hu2_10]; decide)
      (by simp [hu3, guSymP1B.res, RegFile.get, E.eval])
      (by simp only [hu3, SymState.toState_getReg, guSymP1B.res, RegFile.get, E.eval, BinOp.eval, hu2_16]; decide)
      (by rw [hregB .x29 (by decide), hregR .x29 (by decide)]; simp [hu1, guSymP1A.res, RegFile.get, E.eval])
  have hraw3 : readBuffer u3 80 S_BYTES = raw :=
    readBuffer_of_memEqOutside hraw1 (fun a ha => (hmemB a).trans (hmemR a ha))
      (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; decide)
  have hu4_m0' : u4.getMem 0x1fe8#64 = raw.extractLsb' BIT_OFF_MID 64 := by
    rw [hu4_m0]; exact gu_mid0_of_readBuffer hraw3
  have hu4_m1' : u4.getMem 0x1ff0#64 = raw.extractLsb' (BIT_OFF_MID + 64) 64 := by
    rw [show (0x1ff0#64 : Word) = 0x1fe8#64 + 8#64 from by decide, hu4_m8,
      show (0#64 : Word) <<< ((8 * 8) % 64) = 0#64 from by decide, BitVec.or_zero]
    exact gu_mid1_of_readBuffer hraw3
  -- `[12..13]` setup load_limbs
  have hu4_16 : u4.getReg .x16 = ADDR_NARR := (hregM .x16 (by decide)).trans ((hregB .x16 (by decide)).trans hu2_16)
  have hstC := symRun_reloc guSymP1C guIndepP1C
    (by simpa [guP1C, guSlice] using CodeAt.sub hcode 12 3 (by decide)) u4 hu4pc
    (by simp [Result.obligs, guSymP1C.res, Oblig.all])
  set u5 := guSymP1C.res.st.toState u4 _ with hu5
  have hregC : RegsPreserved [.x11, .x13, .x14] u4 u5 := SymState.regsPreserved (by decide) u4 _
  have hmemC : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil guMemP1C u4 _
  have hraw5 : readBuffer u5 80 S_BYTES = raw :=
    readBuffer_of_memEqOutside hraw3 (fun a ha => (hmemC a).trans (hmemM a ha))
      (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; decide)
  have hzb58_5 : u5.getMem 0xb58#64 = 0#64 := by
    rw [hmemC, hmemM 0xb58#64 (by intro r hr; simp at hr; subst hr; left; decide),
        hmemB, hmemR 0xb58#64 (by intro r hr; simp at hr; subst hr; left; decide), hmemA, hzb58]
  -- `[15..18]` load 42 limbs
  obtain ⟨t, stL, hstL_le, hstL, htpc, ht13, hlimT, hregL, hmemL⟩ :=
    gu_load_limbs_loop hcode hbase4 raw 41 0 (by decide) u5 hraw5 hzb58_5
      (by simp only [hu5, SymState.toState_pc, guSymP1C.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by rw [hregC .x10 (by decide), hu4_10]; decide)
      (by simp [hu5, guSymP1C.res, RegFile.get, E.eval])
      (by simp only [hu5, SymState.toState_getReg, guSymP1C.res, RegFile.get, E.eval, BinOp.eval, hu4_16]; decide)
      (by simp only [hu5, SymState.toState_getReg, guSymP1C.res, RegFile.get, E.eval, BinOp.eval, hu4_16]; decide)
      (fun i hi => by omega)
  have hregAll : RegsPreserved callerClob s t :=
    (hregA.mono (by decide)).trans
      ((hregR.mono (by decide)).trans
        ((hregB.mono (by decide)).trans
          ((hregM.mono (by decide)).trans
            ((hregC.mono (by decide)).trans (hregL.mono (by decide)) (fun _ h => h) (fun _ h => h))
            (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have hkeep31 : t.getReg .x31 = s.getReg .x1 :=
    (hregL .x31 (by decide)).trans ((hregC .x31 (by decide)).trans ((hregM .x31 (by decide)).trans
      ((hregB .x31 (by decide)).trans ((hregR .x31 (by decide)).trans hu1_31))))
  have hkeep16 : t.getReg .x16 = ADDR_NARR :=
    (hregL .x16 (by decide)).trans ((hregC .x16 (by decide)).trans hu4_16)
  have hkeep17 : t.getReg .x17 = 0x1848#64 :=
    (hregL .x17 (by decide)).trans ((hregC .x17 (by decide)).trans ((hregM .x17 (by decide)).trans
      ((hregB .x17 (by decide)).trans ((hregR .x17 (by decide)).trans hu1_17))))
  refine ⟨t, 8 + 79 + 2 + 99 + 3 + stL, by omega,
    Steps.of_eq (hstA.trans (hstR.trans (hstB.trans (hstM.trans (hstC.trans hstL)))))
      (by rw [show guSymP1A.res.steps = 8 from rfl, show guSymP1B.res.steps = 2 from rfl,
              show guSymP1C.res.steps = 3 from rfl]; omega)
      (by rw [show guSymP1A.res.cycles = 8 from rfl, show guSymP1B.res.cycles = 2 from rfl,
              show guSymP1C.res.cycles = 3 from rfl]; omega),
    htpc, hkeep31, hkeep16, hkeep17, ht13,
    fun digs => ⟨by rw [hmemL _ (by intro r hr; simp at hr; subst hr; decide), hmemC,
                        hmemM _ (by intro r hr; simp at hr; subst hr; decide), hmemB]
                    exact (hu2_r digs).1,
                 by rw [hmemL _ (by intro r hr; simp at hr; subst hr; decide), hmemC,
                        hmemM _ (by intro r hr; simp at hr; subst hr; decide), hmemB]
                    exact (hu2_r digs).2⟩,
    by rw [hmemL _ (by intro r hr; simp at hr; subst hr; decide), hmemC]; exact hu4_m0',
    by rw [hmemL _ (by intro r hr; simp at hr; subst hr; decide), hmemC]; exact hu4_m1',
    hlimT, hregAll,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemL a (by intro r hr; simp at hr; subst hr; omega), hmemC,
          hmemM a (by intro r hr; simp at hr; subst hr; omega), hmemB,
          hmemR a (by intro r hr; simp at hr; subst hr; omega), hmemA]⟩

end ShrincsGolfCandidate.M167_2832.Machine.GolfUnpackSigHelpers
