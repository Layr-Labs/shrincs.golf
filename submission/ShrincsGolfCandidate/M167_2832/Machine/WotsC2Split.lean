import ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof

/-!
# `M167_2832` W19 Shared `C = 2` MITM Split Helper (`WotsC2Split.lean`)

Proves `wots_mitm_split_c2_spec` for `CODE_wots_mitm_split_c2` (114 instructions, shared verbatim
between `verifyImage` at `0x2918` and `signImage` at `0x3520`):
- Selects Shape A (`ly ≠ 2`, `CKPT_A @ DATA_BASE + 0x5e0`, `16` buckets, step `26`) or
  Shape B (`ly = 2`, `CKPT_B @ DATA_BASE + 0x9a8`, `8` buckets, step `66`).
- Runs exact 4-iter / 3-iter binary search over RODATA checkpoints, subtracts `CKPT[lo]`,
  and scans `≤ 26` / `≤ 66` values of `s0` testing `L0*R2`, `L1*R1`, `L2*R0`.
- Returns `(s0, cL, rRem, rCnt)` in `(x23, x24, (x10, x11), x12)` matching `WotsCode.mitmFindS0`
  and `WotsCode.unrankMitm` bit-for-bit.
- Writes ZERO memory (`∀ a, t.getMem a = s.getMem a`) and preserves `x1..x4, x8, x9, x18..x22, x25..x27`.
- Sharp bounds: Shape A `st ≤ 1350, cyc ≤ 2550`; Shape B `st ≤ 3250, cyc ≤ 6250`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.WotsC2Split

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
open ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

def wotsSplitClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x28, .x29, .x30, .x31]

private def spSelB    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 0   2
private def spInitA   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 2   7
private def spInitB   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 9   6
private def spBsInit  : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 15  2
private def spBsChk   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 17  2
private def spBsMid   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 19  6
private def spBsC1    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 25  1
private def spBsC2    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 26  1
private def spBsC3    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 27  1
private def spBsLo    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 28  2
private def spBsHi    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 30  2
private def spBsSub   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 32  8
private def spScInit  : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 40  12
private def spScR     : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 52  9
private def spScT0    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 61  3
private def spScC0a   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 64  1
private def spScC0b   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 65  1
private def spScC0c   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 66  1
private def spScSub0  : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 67  4
private def spScT1    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 71  5
private def spScC1a   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 76  1
private def spScC1b   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 77  1
private def spScC1c   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 78  1
private def spScSub1  : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 79  4
private def spScT2    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 83  5
private def spScC2a   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 88  1
private def spScC2b   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 89  1
private def spScC2c   : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 90  1
private def spScSub2N : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 91  8
private def spHit0    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 99  4
private def spHit1    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 104 4
private def spHit2    : List (BitVec 32) := sliceCode CODE_wots_mitm_split_c2 109 4

shrincs_block spSymSelB    := symRun {} spSelB    0x1000#64 4
shrincs_block spSymInitA   := symRun {} spInitA   0x1000#64 8
shrincs_block spSymInitB   := symRun {} spInitB   0x1000#64 8
shrincs_block spSymBsInit  := symRun {} spBsInit  0x1000#64 4
shrincs_block spSymBsChk   := symRun {} spBsChk   0x1000#64 4
shrincs_block spSymBsMid   := symRun {} spBsMid   0x1000#64 8
shrincs_block spSymBsC1    := symRun {} spBsC1    0x1000#64 2
shrincs_block spSymBsC2    := symRun {} spBsC2    0x1000#64 2
shrincs_block spSymBsC3    := symRun {} spBsC3    0x1000#64 2
shrincs_block spSymBsLo    := symRun {} spBsLo    0x1000#64 4
shrincs_block spSymBsHi    := symRun {} spBsHi    0x1000#64 4
shrincs_block spSymBsSub   := symRun {} spBsSub   0x1000#64 10
shrincs_block spSymScInit  := symRun {} spScInit  0x1000#64 14
shrincs_block spSymScR     := symRun {} spScR     0x1000#64 12
shrincs_block spSymScT0    := symRun {} spScT0    0x1000#64 4
shrincs_block spSymScC0a   := symRun {} spScC0a   0x1000#64 2
shrincs_block spSymScC0b   := symRun {} spScC0b   0x1000#64 2
shrincs_block spSymScC0c   := symRun {} spScC0c   0x1000#64 2
shrincs_block spSymScSub0  := symRun {} spScSub0  0x1000#64 6
shrincs_block spSymScT1    := symRun {} spScT1    0x1000#64 6
shrincs_block spSymScC1a   := symRun {} spScC1a   0x1000#64 2
shrincs_block spSymScC1b   := symRun {} spScC1b   0x1000#64 2
shrincs_block spSymScC1c   := symRun {} spScC1c   0x1000#64 2
shrincs_block spSymScSub1  := symRun {} spScSub1  0x1000#64 6
shrincs_block spSymScT2    := symRun {} spScT2    0x1000#64 6
shrincs_block spSymScC2a   := symRun {} spScC2a   0x1000#64 2
shrincs_block spSymScC2b   := symRun {} spScC2b   0x1000#64 2
shrincs_block spSymScC2c   := symRun {} spScC2c   0x1000#64 2
shrincs_block spSymScSub2N := symRun {} spScSub2N 0x1000#64 10
shrincs_block spSymHit0    := symRun {} spHit0    0x1000#64 6
shrincs_block spSymHit1    := symRun {} spHit1    0x1000#64 6
shrincs_block spSymHit2    := symRun {} spHit2    0x1000#64 6

private theorem spIndepSelB    : allPcIndep spSelB    = true := rfl
private theorem spIndepInitA   : allPcIndep spInitA   = true := rfl
private theorem spIndepInitB   : allPcIndep spInitB   = true := rfl
private theorem spIndepBsInit  : allPcIndep spBsInit  = true := rfl
private theorem spIndepBsChk   : allPcIndep spBsChk   = true := rfl
private theorem spIndepBsMid   : allPcIndep spBsMid   = true := rfl
private theorem spIndepBsC1    : allPcIndep spBsC1    = true := rfl
private theorem spIndepBsC2    : allPcIndep spBsC2    = true := rfl
private theorem spIndepBsC3    : allPcIndep spBsC3    = true := rfl
private theorem spIndepBsLo    : allPcIndep spBsLo    = true := rfl
private theorem spIndepBsHi    : allPcIndep spBsHi    = true := rfl
private theorem spIndepBsSub   : allPcIndep spBsSub   = true := rfl
private theorem spIndepScInit  : allPcIndep spScInit  = true := rfl
private theorem spIndepScR     : allPcIndep spScR     = true := rfl
private theorem spIndepScT0    : allPcIndep spScT0    = true := rfl
private theorem spIndepScC0a   : allPcIndep spScC0a   = true := rfl
private theorem spIndepScC0b   : allPcIndep spScC0b   = true := rfl
private theorem spIndepScC0c   : allPcIndep spScC0c   = true := rfl
private theorem spIndepScSub0  : allPcIndep spScSub0  = true := rfl
private theorem spIndepScT1    : allPcIndep spScT1    = true := rfl
private theorem spIndepScC1a   : allPcIndep spScC1a   = true := rfl
private theorem spIndepScC1b   : allPcIndep spScC1b   = true := rfl
private theorem spIndepScC1c   : allPcIndep spScC1c   = true := rfl
private theorem spIndepScSub1  : allPcIndep spScSub1  = true := rfl
private theorem spIndepScT2    : allPcIndep spScT2    = true := rfl
private theorem spIndepScC2a   : allPcIndep spScC2a   = true := rfl
private theorem spIndepScC2b   : allPcIndep spScC2b   = true := rfl
private theorem spIndepScC2c   : allPcIndep spScC2c   = true := rfl
private theorem spIndepScSub2N : allPcIndep spScSub2N = true := rfl
private theorem spIndepHit0    : allPcIndep spHit0    = true := rfl
private theorem spIndepHit1    : allPcIndep spHit1    = true := rfl
private theorem spIndepHit2    : allPcIndep spHit2    = true := rfl

private theorem spMemSelB    : spSymSelB.res.st.mem    = [] := rfl
private theorem spMemInitA   : spSymInitA.res.st.mem   = [] := rfl
private theorem spMemInitB   : spSymInitB.res.st.mem   = [] := rfl
private theorem spMemBsInit  : spSymBsInit.res.st.mem  = [] := rfl
private theorem spMemBsChk   : spSymBsChk.res.st.mem   = [] := rfl
private theorem spMemBsMid   : spSymBsMid.res.st.mem   = [] := rfl
private theorem spMemBsC1    : spSymBsC1.res.st.mem    = [] := rfl
private theorem spMemBsC2    : spSymBsC2.res.st.mem    = [] := rfl
private theorem spMemBsC3    : spSymBsC3.res.st.mem    = [] := rfl
private theorem spMemBsLo    : spSymBsLo.res.st.mem    = [] := rfl
private theorem spMemBsHi    : spSymBsHi.res.st.mem    = [] := rfl
private theorem spMemBsSub   : spSymBsSub.res.st.mem   = [] := rfl
private theorem spMemScInit  : spSymScInit.res.st.mem  = [] := rfl
private theorem spMemScR     : spSymScR.res.st.mem     = [] := rfl
private theorem spMemScT0    : spSymScT0.res.st.mem    = [] := rfl
private theorem spMemScC0a   : spSymScC0a.res.st.mem   = [] := rfl
private theorem spMemScC0b   : spSymScC0b.res.st.mem   = [] := rfl
private theorem spMemScC0c   : spSymScC0c.res.st.mem   = [] := rfl
private theorem spMemScSub0  : spSymScSub0.res.st.mem  = [] := rfl
private theorem spMemScT1    : spSymScT1.res.st.mem    = [] := rfl
private theorem spMemScC1a   : spSymScC1a.res.st.mem   = [] := rfl
private theorem spMemScC1b   : spSymScC1b.res.st.mem   = [] := rfl
private theorem spMemScC1c   : spSymScC1c.res.st.mem   = [] := rfl
private theorem spMemScSub1  : spSymScSub1.res.st.mem  = [] := rfl
private theorem spMemScT2    : spSymScT2.res.st.mem    = [] := rfl
private theorem spMemScC2a   : spSymScC2a.res.st.mem   = [] := rfl
private theorem spMemScC2b   : spSymScC2b.res.st.mem   = [] := rfl
private theorem spMemScC2c   : spSymScC2c.res.st.mem   = [] := rfl
private theorem spMemScSub2N : spSymScSub2N.res.st.mem = [] := rfl
private theorem spMemHit0    : spSymHit0.res.st.mem    = [] := rfl
private theorem spMemHit1    : spSymHit1.res.st.mem    = [] := rfl
private theorem spMemHit2    : spSymHit2.res.st.mem    = [] := rfl

/-! ### Arithmetic, Address & `mitmFindS0` Helpers -/

theorem mitmFindS0_shift (w b l0 l1 V : Nat) :
    ∀ k rk, k ≤ V + 1 → mitmPref w b l0 l1 V k ≤ rk → rk < mitmPref w b l0 l1 V (V + 1) →
      mitmFindS0 w b l0 l1 V rk 0 =
        mitmFindS0 w b l0 l1 V (rk - mitmPref w b l0 l1 V k) k := by
  intro k
  induction k with
  | zero => intro rk _ _ _; simp [mitmPref]
  | succ k ih =>
    intro rk hk hle hlt
    have hkLe : mitmPref w b l0 l1 V k ≤ rk := le_trans (mitmPref_mono w b l0 l1 V (Nat.le_succ k)) hle
    rw [ih rk (by omega) hkLe hlt]
    rw [mitmFindS0, if_pos (by omega : k ≤ V)]
    have hnotLt : ¬ (rk - mitmPref w b l0 l1 V k < mitmCnt w b l0 l1 V k) := by
      rw [mitmPref] at hle; omega
    rw [if_neg hnotLt, show rk - mitmPref w b l0 l1 V k - mitmCnt w b l0 l1 V k =
      rk - mitmPref w b l0 l1 V (k + 1) by rw [mitmPref]; omega]

private theorem bv_sub8_ofNat {n : Nat} (h1 : 8 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := by
  rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
    bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt h2]; omega), bv_ofNat_toNat_of_lt h2]

private theorem bv_shl3 (n : Nat) (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 8 * n < 2 ^ 64)]
  change (n <<< 3) % 2 ^ 64 = 8 * n
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring

private theorem bv_shl4 (n : Nat) (hn : n < 2 ^ 59) :
    BitVec.ofNat 64 n <<< ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 16 * n < 2 ^ 64)]
  change (n <<< 4) % 2 ^ 64 = 16 * n
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring

private theorem bv_shl13 (n : Nat) (hn : n < 2 ^ 50) :
    BitVec.ofNat 64 n <<< ((13#64 : Word).toNat % 64) = BitVec.ofNat 64 (8192 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 8192 * n < 2 ^ 64)]
  change (n <<< 13) % 2 ^ 64 = 8192 * n
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring

private theorem bv_shr1 (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt (by omega : n / 2 < 2 ^ 64)]
  change n >>> 1 = n / 2
  rw [Nat.shiftRight_eq_div_pow]

private theorem dp0_addr_toNat {tblBase : Word} (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv d : Nat} (hk : k ≤ 11) (hsv : sv ≤ 540) (hd : d ≤ 128) :
    (tblBase + BitVec.ofNat 64 (8192 * k + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * d)).toNat =
      tblBase.toNat + (8192 * k + 1024 + 8 * sv - 8 * d) := by
  rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)

private theorem dp0_valid {tblBase : Word} (htbl8 : tblBase.toNat % 8 = 0)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv d : Nat} (hk : k ≤ 11) (hsv : sv ≤ 540) (hd : d ≤ 128) :
    accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * d)) 8 = true := by
  have h := dp0_addr_toNat htblHi hk hsv hd
  exact accessValid_of_nat _ 8 (by rw [h]; unfold MEMORY_BYTES at *; omega) (by rw [h]; omega)

private theorem dp0_valid0 {tblBase : Word} (htbl8 : tblBase.toNat % 8 = 0)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv : Nat} (hk : k ≤ 11) (hsv : sv ≤ 540) :
    accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 1024 + 8 * sv)) 8 = true := by
  have h := dp0_valid htbl8 htblHi hk hsv (d := 0) (by decide)
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] using h

private theorem dp0_sub1_eq (tblBase : Word) {k sv b : Nat} (hk : 1 ≤ k) :
    tblBase + BitVec.ofNat 64 (8192 * k + 1024 + 8 * sv) - BitVec.ofNat 64 (8192 + 8 * b) =
      tblBase + BitVec.ofNat 64 (8192 * (k - 1) + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * b) := by
  have h1 : BitVec.ofNat 64 (8192 * k + 1024 + 8 * sv) =
      BitVec.ofNat 64 (8192 * (k - 1) + 1024 + 8 * sv) + BitVec.ofNat 64 8192 := by
    rw [bv_ofNat_add]; congr 1; omega
  have h2 : BitVec.ofNat 64 (8192 + 8 * b) = BitVec.ofNat 64 8192 + BitVec.ofNat 64 (8 * b) :=
    (bv_ofNat_add _ _).symm
  rw [h1, h2]; abel

private theorem dp0_sub2_eq (tblBase : Word) {k sv b : Nat} (hk : 2 ≤ k) :
    tblBase + BitVec.ofNat 64 (8192 * (k - 1) + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * b) -
        BitVec.ofNat 64 (8192 + 8 * b) =
      tblBase + BitVec.ofNat 64 (8192 * (k - 2) + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * (2 * b)) := by
  have h1 : BitVec.ofNat 64 (8192 * (k - 1) + 1024 + 8 * sv) =
      BitVec.ofNat 64 (8192 * (k - 2) + 1024 + 8 * sv) + BitVec.ofNat 64 8192 := by
    rw [bv_ofNat_add]; congr 1; omega
  have h2 : BitVec.ofNat 64 (8192 + 8 * b) = BitVec.ofNat 64 8192 + BitVec.ofNat 64 (8 * b) :=
    (bv_ofNat_add _ _).symm
  have h3 : BitVec.ofNat 64 (8 * (2 * b)) = BitVec.ofNat 64 (8 * b) + BitVec.ofNat 64 (8 * b) := by
    rw [bv_ofNat_add]; congr 1; omega
  rw [h1, h2, h3]; abel

private theorem ckpt_addr_valid (ckptBase : Word) (N : Nat) (hBase8 : ckptBase.toNat % 8 = 0)
    (hBaseHi : ckptBase.toNat + 16 * N ≤ MEMORY_BYTES) (k : Nat) (hk : k < N) :
    accessValid (ckptBase + BitVec.ofNat 64 (16 * k)) 8 = true ∧
    accessValid (ckptBase + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true := by
  have h0 : (ckptBase + BitVec.ofNat 64 (16 * k)).toNat = ckptBase.toNat + 16 * k := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hBaseHi; omega)]
    exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hBaseHi; omega)
  have h1 : (ckptBase + BitVec.ofNat 64 (16 * k) + 8#64).toNat = ckptBase.toNat + 16 * k + 8 := by
    rw [BitVec.toNat_add, h0, show (8#64 : Word).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hBaseHi; omega)
  exact ⟨accessValid_of_nat _ 8 (by rw [h0]; unfold MEMORY_BYTES at *; omega) (by rw [h0]; omega),
         accessValid_of_nat _ 8 (by rw [h1]; unfold MEMORY_BYTES at *; omega) (by rw [h1]; omega)⟩

private theorem u128_mul_lo_hi {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 ((a * b) % 2 ^ 64) ∧
    rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 ((a * b) / 2 ^ 64) := by
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
      bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
  · apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
      bv_ofNat_toNat_of_lt (by
        have h1 : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
        omega)]

private theorem u128_sub_lo_hi {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 128) :
    let aLo := BitVec.ofNat 64 (a % 2 ^ 64)
    let aHi := BitVec.ofNat 64 (a / 2 ^ 64)
    let bLo := BitVec.ofNat 64 (b % 2 ^ 64)
    let bHi := BitVec.ofNat 64 (b / 2 ^ 64)
    let borrow : Word := if BitVec.ult aLo bLo then 1#64 else 0#64
    aLo - bLo = BitVec.ofNat 64 ((a - b) % 2 ^ 64) ∧
    aHi - bHi - borrow = BitVec.ofNat 64 ((a - b) / 2 ^ 64) := by
  intro aLo aHi bLo bHi borrow
  have hsub := u128_sub_eq hba ha
  simpa [aLo, aHi, bLo, bHi, borrow] using hsub

/-! ### Part 1: Checkpoint Binary Search Loop (`[17..31] → [32]`) -/

private theorem sp_bs_loop {image : Image} {base ckptBase : Word} {N : Nat}
    (hcode : CodeAt image base CODE_wots_mitm_split_c2)
    (hBase8 : ckptBase.toNat % 8 = 0) (hBaseHi : ckptBase.toNat + 16 * N ≤ MEMORY_BYTES)
    (hN : N ≤ 16) (f : Nat → Nat)
    (hf128 : ∀ i < N, f i < 2 ^ 128)
    (s : MachineState)
    (hmemCkpt : ∀ i < N,
      s.getMem (ckptBase + BitVec.ofNat 64 (16 * i)) = BitVec.ofNat 64 (f i % 2 ^ 64) ∧
      s.getMem (ckptBase + BitVec.ofNat 64 (16 * i) + 8#64) = BitVec.ofNat 64 (f i / 2 ^ 64))
    {rk : Nat} (hrk128 : rk < 2 ^ 128) :
    ∀ k lo hi : Nat, hi - lo = 2 ^ k → hi ≤ N → f lo ≤ rk → (hi < N → rk < f hi) →
      ∀ u : MachineState, (∀ a, u.getMem a = s.getMem a) →
      u.pc = base + BitVec.ofNat 64 (4 * 17) →
      u.getReg .x5 = BitVec.ofNat 64 lo →
      u.getReg .x6 = BitVec.ofNat 64 hi →
      u.getReg .x7 = ckptBase →
      u.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) →
      u.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) →
      u.getReg .x13 = 1#64 →
      ∃ lo' : Nat, ∃ st cyc : Nat, ∃ t : MachineState,
        lo' < N ∧ f lo' ≤ rk ∧ (lo' + 1 < N → rk < f (lo' + 1)) ∧
        st ≤ 13 * k + 2 ∧ cyc ≤ 15 * k + 2 ∧
        Steps image u st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 32) ∧
        t.getReg .x5 = BitVec.ofNat 64 lo' ∧
        RegsPreserved [.x5, .x6, .x14, .x15, .x28, .x29] u t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro k
  induction k with
  | zero =>
    intro lo hi hdiff hhi hlo hhiLt u hmemU hupc hu5 hu6 hu7 hu11 hu12 hu13
    have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) spBsChk := by
      simpa [spBsChk] using CodeAt.sub hcode 17 2 (by decide)
    have hstC := symRun_reloc spSymBsChk spIndepBsChk hsubC u hupc
      (by simp [Result.obligs, spSymBsChk.res, Oblig.all])
    set t := spSymBsChk.res.st.toState u _ with ht
    have hregC : RegsPreserved [.x28] u t := SymState.regsPreserved (by decide) u _
    have hdiff1 : hi - lo = 1 := by simpa using hdiff
    have hsubEq : BitVec.ofNat 64 hi - BitVec.ofNat 64 lo = 1#64 := by
      rw [bv_ofNat_sub (by omega) (by omega), hdiff1]
    refine ⟨lo, _, _, t, by omega, hlo, fun h => by rw [show lo + 1 = hi by omega]; exact hhiLt (by omega),
      by dsimp only [spSymBsChk.res]; omega, by dsimp only [spSymBsChk.res]; omega,
      hstC,
      by simp only [ht, SymState.toState_pc, spSymBsChk.res, E.eval, BinOp.eval, CmpOp.eval,
           hu5, hu6, hu13, hsubEq, beq_self_eq_true, ↓reduceIte]
         exact bv_reloc_off base _ _ _ rfl,
      by rw [hregC .x5 (by decide), hu5],
      hregC.mono (by decide),
      fun a => by rw [SymState.memEq_of_nil spMemBsChk, hmemU]⟩
  | succ k ih =>
    intro lo hi hdiff hhi hlo hhiLt u hmemU hupc hu5 hu6 hu7 hu11 hu12 hu13
    have hpow2 : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hsubNe : (BitVec.ofNat 64 hi - BitVec.ofNat 64 lo == 1#64) = false := by
      rw [bv_ofNat_sub (by omega) (by omega), beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega : hi - lo < 2 ^ 64), show (1#64 : Word).toNat = 1 from rfl] at this
      omega
    -- `[17..18]` chk not taken -> `[19]`
    have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) spBsChk := by
      simpa [spBsChk] using CodeAt.sub hcode 17 2 (by decide)
    have hstC := symRun_reloc spSymBsChk spIndepBsChk hsubC u hupc
      (by simp [Result.obligs, spSymBsChk.res, Oblig.all])
    set u1 := spSymBsChk.res.st.toState u _ with hu1
    have hregC : RegsPreserved [.x28] u u1 := SymState.regsPreserved (by decide) u _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemBsChk, hmemU]
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [hu1, SymState.toState_pc, spSymBsChk.res, E.eval, BinOp.eval, CmpOp.eval,
        hu5, hu6, hu13, hsubNe, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    -- `[19..24]` compute `mid = (lo + hi) / 2` and load `CKPT[mid]`
    set mid := (lo + hi) / 2
    have hmidLt : mid < N := by omega
    have hmidShr : (BitVec.ofNat 64 lo + BitVec.ofNat 64 hi) >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 mid := by
      rw [bv_ofNat_add, bv_shr1 (lo + hi) (by omega)]
    have hmidShl := bv_shl4 mid (by omega)
    have hmidVal := ckpt_addr_valid ckptBase N hBase8 hBaseHi mid hmidLt
    have hsubM : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) spBsMid := by
      simpa [spBsMid] using CodeAt.sub hcode 19 6 (by decide)
    have hstM := symRun_reloc spSymBsMid spIndepBsMid hsubM u1 hu1pc (by
      simp only [Result.obligs, spSymBsMid.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
        hregC .x5 (by decide), hregC .x6 (by decide), hregC .x7 (by decide), hu5, hu6, hu7,
        hmidShr, hmidShl, BitVec.add_zero]
      exact ⟨hmidVal.2, hmidVal.1⟩)
    set u2 := spSymBsMid.res.st.toState u1 _ with hu2
    have hregM : RegsPreserved [.x14, .x15, .x28, .x29] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemBsMid, hmem1]
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 25) := by
      simp only [hu2, SymState.toState_pc, spSymBsMid.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 mid := by
      simp only [hu2, SymState.toState_getReg, spSymBsMid.res, RegFile.get, E.eval, BinOp.eval,
        hregC .x5 (by decide), hregC .x6 (by decide), hu5, hu6, hmidShr]
    have hu2_14 : u2.getReg .x14 = BitVec.ofNat 64 (f mid % 2 ^ 64) := by
      simp only [hu2, SymState.toState_getReg, spSymBsMid.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        hregC .x5 (by decide), hregC .x6 (by decide), hregC .x7 (by decide), hu5, hu6, hu7,
        hmidShr, hmidShl, BitVec.add_zero, hmem1]
      exact (hmemCkpt mid hmidLt).1
    have hu2_15 : u2.getReg .x15 = BitVec.ofNat 64 (f mid / 2 ^ 64) := by
      simp only [hu2, SymState.toState_getReg, spSymBsMid.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        hregC .x5 (by decide), hregC .x6 (by decide), hregC .x7 (by decide), hu5, hu6, hu7,
        hmidShr, hmidShl, hmem1]
      exact (hmemCkpt mid hmidLt).2
    have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) := by
      rw [hregM .x11 (by decide), hregC .x11 (by decide), hu11]
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := by
      rw [hregM .x12 (by decide), hregC .x12 (by decide), hu12]
    -- `[25..27]` 128-bit compare `rk < f mid` -> `[30]` else `[28]`
    have hfMid128 := hf128 mid hmidLt
    have hcmp : ∃ stC cycC : Nat, ∃ u3 : MachineState,
        stC ≤ 3 ∧ cycC ≤ 3 ∧ Steps image u2 stC cycC u3 ∧
        u3.pc = base + BitVec.ofNat 64 (4 * (if rk < f mid then 30 else 28)) ∧
        (∀ r, u3.getReg r = u2.getReg r) ∧ (∀ a, u3.getMem a = s.getMem a) := by
      have hsubC1 : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) spBsC1 := by
        simpa [spBsC1] using CodeAt.sub hcode 25 1 (by decide)
      have hstC1 := symRun_reloc spSymBsC1 spIndepBsC1 hsubC1 u2 hu2pc
        (by simp [Result.obligs, spSymBsC1.res, Oblig.all])
      set c1 := spSymBsC1.res.st.toState u2 _ with hc1
      have hc1_regs : ∀ r, c1.getReg r = u2.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u2 _ r (by simp)
      have hc1_mem : ∀ a, c1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemBsC1, hmem2]
      have hhiUlt : BitVec.ult (BitVec.ofNat 64 (rk / 2 ^ 64)) (BitVec.ofNat 64 (f mid / 2 ^ 64)) =
          decide (rk / 2 ^ 64 < f mid / 2 ^ 64) := by
        rw [BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hhiLt' : rk / 2 ^ 64 < f mid / 2 ^ 64
      · have hlt : rk < f mid := by omega
        exact ⟨_, _, c1, by dsimp only [spSymBsC1.res]; omega, by dsimp only [spSymBsC1.res]; omega,
          hstC1,
          by simp only [hlt, ↓reduceIte, hc1, SymState.toState_pc, spSymBsC1.res, E.eval, CmpOp.eval,
               hu2_12, hu2_15, hhiUlt, hhiLt', decide_true]; exact bv_reloc_off base _ _ _ rfl,
          hc1_regs, hc1_mem⟩
      · have hc1pc : c1.pc = base + BitVec.ofNat 64 (4 * 26) := by
          simp only [hc1, SymState.toState_pc, spSymBsC1.res, E.eval, CmpOp.eval, hu2_12, hu2_15, hhiUlt,
            show decide (rk / 2 ^ 64 < f mid / 2 ^ 64) = false from decide_eq_false hhiLt',
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubC2 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) spBsC2 := by
          simpa [spBsC2] using CodeAt.sub hcode 26 1 (by decide)
        have hstC2 := symRun_reloc spSymBsC2 spIndepBsC2 hsubC2 c1 hc1pc
          (by simp [Result.obligs, spSymBsC2.res, Oblig.all])
        set c2 := spSymBsC2.res.st.toState c1 _ with hc2
        have hc2_regs : ∀ r, c2.getReg r = u2.getReg r := fun r =>
          (SymState.regsPreserved (clob := []) (by decide) c1 _ r (by simp)).trans (hc1_regs r)
        have hc2_mem : ∀ a, c2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemBsC2, hc1_mem]
        by_cases hhiEq : rk / 2 ^ 64 = f mid / 2 ^ 64
        · have hc2pc : c2.pc = base + BitVec.ofNat 64 (4 * 27) := by
            simp only [hc2, SymState.toState_pc, spSymBsC2.res, E.eval, CmpOp.eval, hc1_regs,
              hu2_12, hu2_15, hhiEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsubC3 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) spBsC3 := by
            simpa [spBsC3] using CodeAt.sub hcode 27 1 (by decide)
          have hstC3 := symRun_reloc spSymBsC3 spIndepBsC3 hsubC3 c2 hc2pc
            (by simp [Result.obligs, spSymBsC3.res, Oblig.all])
          set c3 := spSymBsC3.res.st.toState c2 _ with hc3
          have hc3_regs : ∀ r, c3.getReg r = u2.getReg r := fun r =>
            (SymState.regsPreserved (clob := []) (by decide) c2 _ r (by simp)).trans (hc2_regs r)
          have hc3_mem : ∀ a, c3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemBsC3, hc2_mem]
          have hloUlt : BitVec.ult (BitVec.ofNat 64 (rk % 2 ^ 64)) (BitVec.ofNat 64 (f mid % 2 ^ 64)) =
              decide (rk % 2 ^ 64 < f mid % 2 ^ 64) := by
            rw [BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)),
              bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
          have hiff : rk < f mid ↔ rk % 2 ^ 64 < f mid % 2 ^ 64 := by omega
          exact ⟨_, _, c3,
            by dsimp only [spSymBsC1.res, spSymBsC2.res, spSymBsC3.res]; omega,
            by dsimp only [spSymBsC1.res, spSymBsC2.res, spSymBsC3.res]; omega,
            hstC1.trans (hstC2.trans hstC3),
            by simp only [hc3, SymState.toState_pc, spSymBsC3.res, E.eval, CmpOp.eval, hc2_regs,
                 hu2_11, hu2_14, hloUlt]
               by_cases hlt : rk < f mid
               · simp only [hlt, ↓reduceIte, hiff.mp hlt, decide_true]; exact bv_reloc_off base _ _ _ rfl
               · simp only [hlt, ↓reduceIte, show decide (rk % 2 ^ 64 < f mid % 2 ^ 64) = false from
                   decide_eq_false (fun h => hlt (hiff.mpr h)), Bool.false_eq_true]
                 exact bv_reloc_off base _ _ _ rfl,
            hc3_regs, hc3_mem⟩
        · have hnotLt : ¬ rk < f mid := by omega
          have hhiNe : (BitVec.ofNat 64 (rk / 2 ^ 64) != BitVec.ofNat 64 (f mid / 2 ^ 64)) = true := by
            rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hhiEq this
          exact ⟨_, _, c2,
            by dsimp only [spSymBsC1.res, spSymBsC2.res]; omega,
            by dsimp only [spSymBsC1.res, spSymBsC2.res]; omega,
            hstC1.trans hstC2,
            by simp only [hnotLt, ↓reduceIte, hc2, SymState.toState_pc, spSymBsC2.res, E.eval, CmpOp.eval,
                 hc1_regs, hu2_12, hu2_15, hhiNe]; exact bv_reloc_off base _ _ _ rfl,
            hc2_regs, hc2_mem⟩
    obtain ⟨stC, cycC, u3, hstCLe, hcycCLe, hstCmp, hu3pc, hu3_regs, hu3_mem⟩ := hcmp
    have hregU3 : RegsPreserved [.x5, .x6, .x14, .x15, .x28, .x29] u u3 :=
      fun r hr => (hu3_regs r).trans ((hregM r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl <;> decide)).trans
        (hregC r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))))
    by_cases hlt : rk < f mid
    · -- `[30..31]` `hi := mid; j [17]`
      rw [if_pos hlt] at hu3pc
      have hsubHi : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) spBsHi := by
        simpa [spBsHi] using CodeAt.sub hcode 30 2 (by decide)
      have hstHi := symRun_reloc spSymBsHi spIndepBsHi hsubHi u3 hu3pc
        (by simp [Result.obligs, spSymBsHi.res, Oblig.all])
      set u4 := spSymBsHi.res.st.toState u3 _ with hu4
      have hregHi : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved (by decide) u3 _
      have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemBsHi, hu3_mem]
      obtain ⟨lo', stR, cycR, t, hlo'Lt, hlo'Le, hlo'Next, hstRLe, hcycRLe, hstR, htpc, ht5, hregR, hmemT⟩ :=
        ih lo mid (by rw [Nat.pow_succ] at hdiff; omega) (by omega) hlo (fun _ => hlt) u4 hmem4
          (by simp only [hu4, SymState.toState_pc, spSymBsHi.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (by rw [hregHi .x5 (by decide), hu3_regs, hregM .x5 (by decide), hregC .x5 (by decide), hu5])
          (by simp only [hu4, SymState.toState_getReg, spSymBsHi.res, RegFile.get, E.eval, BinOp.eval,
                hu3_regs, hu2_28, BitVec.add_zero])
          (by rw [hregHi .x7 (by decide), hregU3 .x7 (by decide), hu7])
          (by rw [hregHi .x11 (by decide), hregU3 .x11 (by decide), hu11])
          (by rw [hregHi .x12 (by decide), hregU3 .x12 (by decide), hu12])
          (by rw [hregHi .x13 (by decide), hregU3 .x13 (by decide), hu13])
      exact ⟨lo', _, _, t, hlo'Lt, hlo'Le, hlo'Next,
        by dsimp only [spSymBsChk.res, spSymBsMid.res, spSymBsHi.res]; omega,
        by dsimp only [spSymBsChk.res, spSymBsMid.res, spSymBsHi.res]; omega,
        (((hstC.trans hstM).trans hstCmp).trans hstHi).trans hstR,
        htpc, ht5,
        (hregU3.trans (hregHi.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregR (fun _ h => h) (fun _ h => h),
        hmemT⟩
    · -- `[28..29]` `lo := mid; j [17]`
      rw [if_neg hlt] at hu3pc
      have hsubLo : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) spBsLo := by
        simpa [spBsLo] using CodeAt.sub hcode 28 2 (by decide)
      have hstLo := symRun_reloc spSymBsLo spIndepBsLo hsubLo u3 hu3pc
        (by simp [Result.obligs, spSymBsLo.res, Oblig.all])
      set u4 := spSymBsLo.res.st.toState u3 _ with hu4
      have hregLo : RegsPreserved [.x5] u3 u4 := SymState.regsPreserved (by decide) u3 _
      have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemBsLo, hu3_mem]
      obtain ⟨lo', stR, cycR, t, hlo'Lt, hlo'Le, hlo'Next, hstRLe, hcycRLe, hstR, htpc, ht5, hregR, hmemT⟩ :=
        ih mid hi (by rw [Nat.pow_succ] at hdiff; omega) hhi (by omega) hhiLt u4 hmem4
          (by simp only [hu4, SymState.toState_pc, spSymBsLo.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (by simp only [hu4, SymState.toState_getReg, spSymBsLo.res, RegFile.get, E.eval, BinOp.eval,
                hu3_regs, hu2_28, BitVec.add_zero])
          (by rw [hregLo .x6 (by decide), hu3_regs, hregM .x6 (by decide), hregC .x6 (by decide), hu6])
          (by rw [hregLo .x7 (by decide), hregU3 .x7 (by decide), hu7])
          (by rw [hregLo .x11 (by decide), hregU3 .x11 (by decide), hu11])
          (by rw [hregLo .x12 (by decide), hregU3 .x12 (by decide), hu12])
          (by rw [hregLo .x13 (by decide), hregU3 .x13 (by decide), hu13])
      exact ⟨lo', _, _, t, hlo'Lt, hlo'Le, hlo'Next,
        by dsimp only [spSymBsChk.res, spSymBsMid.res, spSymBsLo.res]; omega,
        by dsimp only [spSymBsChk.res, spSymBsMid.res, spSymBsLo.res]; omega,
        (((hstC.trans hstM).trans hstCmp).trans hstLo).trans hstR,
        htpc, ht5,
        (hregU3.trans (hregLo.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregR (fun _ h => h) (fun _ h => h),
        hmemT⟩

/-! ### Part 2: Linear Scan Single Iteration (`[52..98]`) & Loop (`[52..113]`) -/

set_option maxHeartbeats 400000 in
private theorem sp_scan_iter {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_wots_mitm_split_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {l0 w V s0 rem : Nat}
    (hl0_2 : 2 ≤ l0) (hl0 : l0 ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 540)
    (hs0 : s0 ≤ V) (hrem128 : rem < 2 ^ 128)
    (s : MachineState) (hdp : Dp0InMem s tblBase l0 w V)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 52))
    (hx5 : s.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * l0 + 1024 + 8 * s0))
    (hx6 : s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * l0 + 1024 + 8 * (V - s0)))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (8192 + 8 * (w - 2)))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 l0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (rem / 2 ^ 64))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 s0)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (l0 * (l0 - 1) / 2)) :
    let b := w - 2
    let c0 := mitmCnt0 w b l0 l0 V s0
    let c1 := mitmCnt1 w b l0 l0 V s0
    let c2 := mitmCnt2 w b l0 l0 V s0
    let cTot := mitmCnt w b l0 l0 V s0
    if rem < cTot then
      ∃ st cyc : Nat, ∃ t : MachineState,
        st ≤ 44 ∧ cyc ≤ 90 ∧ Steps image s st cyc t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 s0 ∧
        (let cL := if rem < c0 then 0 else if rem - c0 < c1 then 1 else 2
         let rRem := if rem < c0 then rem else if rem - c0 < c1 then rem - c0 else rem - c0 - c1
         let rCnt := dpAtMost w b l0 (2 - cL) (V - s0)
         t.getReg .x24 = BitVec.ofNat 64 cL ∧
         t.getReg .x10 = BitVec.ofNat 64 (rRem % 2 ^ 64) ∧
         t.getReg .x11 = BitVec.ofNat 64 (rRem / 2 ^ 64) ∧
         t.getReg .x12 = BitVec.ofNat 64 rCnt) ∧
        RegsPreserved wotsSplitClob s t ∧
        (∀ a, t.getMem a = s.getMem a)
    else
      ∃ st cyc : Nat, ∃ t : MachineState,
        st ≤ 47 ∧ cyc ≤ 93 ∧ Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 52) ∧
        t.getReg .x23 = BitVec.ofNat 64 (s0 + 1) ∧
        t.getReg .x11 = BitVec.ofNat 64 ((rem - cTot) % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 ((rem - cTot) / 2 ^ 64) ∧
        (s0 + 1 ≤ V →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * l0 + 1024 + 8 * (s0 + 1)) ∧
          t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * l0 + 1024 + 8 * (V - (s0 + 1)))) ∧
        RegsPreserved [.x5, .x6, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x28, .x29, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro b c0 c1 c2 cTot
  set s1 := V - s0
  have hL0Lt : dpCnt w b l0 0 s0 < 2 ^ 64 := by
    have := dpAtMost_lt_2p63 w l0 2 s0 hw2 (by omega) hl0; dsimp only [b]; simp only [dpAtMost] at this; omega
  have hL1Lt : dpCnt w b l0 1 s0 < 2 ^ 64 := by
    have := dpAtMost_lt_2p63 w l0 2 s0 hw2 (by omega) hl0; dsimp only [b]; simp only [dpAtMost] at this; omega
  have hL2Lt : dpCnt w b l0 2 s0 < 2 ^ 64 := by
    have := dpAtMost_lt_2p63 w l0 2 s0 hw2 (by omega) hl0; dsimp only [b]; simp only [dpAtMost] at this; omega
  have hR0Lt : dpAtMost w b l0 0 s1 < 2 ^ 64 := by
    have := dpAtMost_lt_2p63 w l0 2 s1 hw2 (by omega) hl0; dsimp only [b]; simp only [dpAtMost] at this ⊢; omega
  have hR1Lt : dpAtMost w b l0 1 s1 < 2 ^ 64 := by
    have := dpAtMost_lt_2p63 w l0 2 s1 hw2 (by omega) hl0; dsimp only [b]; simp only [dpAtMost] at this ⊢; omega
  have hR2Lt : dpAtMost w b l0 2 s1 < 2 ^ 64 := by
    have := dpAtMost_lt_2p63 w l0 2 s1 hw2 (by omega) hl0; dsimp only [b]; simp only [dpAtMost] at this ⊢; omega
  -- Helper: `[52..60]` load `R0, R1, R2` into `x13, x14, x15`
  have hsubR1 : tblBase + BitVec.ofNat 64 (8192 * l0 + 1024 + 8 * s1) - BitVec.ofNat 64 (8192 + 8 * (w - 2)) = tblBase + BitVec.ofNat 64 (8192 * (l0 - 1) + 1024 + 8 * s1) - BitVec.ofNat 64 (8 * (w - 2)) := dp0_sub1_eq tblBase (by omega)
  have hsubR2 : tblBase + BitVec.ofNat 64 (8192 * (l0 - 1) + 1024 + 8 * s1) - BitVec.ofNat 64 (8 * (w - 2)) - BitVec.ofNat 64 (8192 + 8 * (w - 2)) = tblBase + BitVec.ofNat 64 (8192 * (l0 - 2) + 1024 + 8 * s1) - BitVec.ofNat 64 (8 * (2 * (w - 2))) := dp0_sub2_eq tblBase hl0_2
  have hsubL1 : tblBase + BitVec.ofNat 64 (8192 * l0 + 1024 + 8 * s0) - BitVec.ofNat 64 (8192 + 8 * (w - 2)) = tblBase + BitVec.ofNat 64 (8192 * (l0 - 1) + 1024 + 8 * s0) - BitVec.ofNat 64 (8 * (w - 2)) := dp0_sub1_eq tblBase (by omega)
  have hsubL2 : tblBase + BitVec.ofNat 64 (8192 * (l0 - 1) + 1024 + 8 * s0) - BitVec.ofNat 64 (8 * (w - 2)) - BitVec.ofNat 64 (8192 + 8 * (w - 2)) = tblBase + BitVec.ofNat 64 (8192 * (l0 - 2) + 1024 + 8 * s0) - BitVec.ofNat 64 (8 * (2 * (w - 2))) := dp0_sub2_eq tblBase hl0_2
  have hsubR : CodeAt image (base + BitVec.ofNat 64 (4 * 52)) spScR := by
    simpa [spScR] using CodeAt.sub hcode 52 9 (by decide)
  have hstR := symRun_reloc spSymScR spIndepScR hsubR s hpc (by
    simp only [Result.obligs, spSymScR.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
      hx6, hx7, hsubR1, hsubR2, BitVec.add_zero]
    refine ⟨dp0_valid htbl8 htblHi (by omega : l0 - 2 ≤ 11) (by omega : s1 ≤ 540) (by omega : 2 * b ≤ 128),
            dp0_valid htbl8 htblHi (by omega : l0 - 1 ≤ 11) (by omega : s1 ≤ 540) (by omega : b ≤ 128),
            dp0_valid0 htbl8 htblHi hl0 (by omega)⟩)
  set uR := spSymScR.res.st.toState s _ with huR
  have hregR : RegsPreserved [.x13, .x14, .x15, .x28, .x29] s uR := SymState.regsPreserved (by decide) s _
  have hmemR : ∀ a, uR.getMem a = s.getMem a := SymState.memEq_of_nil spMemScR s _
  have hread1 : ∀ sv ≤ V, s.getMem (tblBase + BitVec.ofNat 64 (8192 * (l0 - 1) + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * (w - 2))) *
      BitVec.ofNat 64 l0 = BitVec.ofNat 64 (dpCnt w b l0 1 sv) := by
    intro sv hsv
    rw [Dp0InMem.getMem_sub hdp (k := l0 - 1) (by omega) (by omega) (by omega),
      dpCnt_one_eq w b (by omega) l0 sv]
    split_ifs with hle
    · rw [bv_ofNat_mul, Nat.mul_comm]
    · simp
  have hread2 : ∀ sv ≤ V, s.getMem (tblBase + BitVec.ofNat 64 (8192 * (l0 - 2) + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * (2 * (w - 2)))) *
      BitVec.ofNat 64 (l0 * (l0 - 1) / 2) = BitVec.ofNat 64 (dpCnt w b l0 2 sv) := by
    intro sv hsv
    rw [Dp0InMem.getMem_sub hdp (k := l0 - 2) (by omega) (by omega) (by omega),
      dpCnt_two_eq_mul_zero w b (by omega) l0 sv]
    split_ifs with hle
    · rw [bv_ofNat_mul, Nat.mul_comm]
    · simp
  have huR_pc : uR.pc = base + BitVec.ofNat 64 (4 * 61) := by
    simp only [huR, SymState.toState_pc, spSymScR.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have huR_13 : uR.getReg .x13 = BitVec.ofNat 64 (dpAtMost w b l0 0 s1) := by
    simp only [huR, SymState.toState_getReg, spSymScR.res, RegFile.get, E.eval, Addr.eval, hx6, BitVec.add_zero]
    exact (hdp l0 le_rfl).2 s1 (by omega)
  have huR_14 : uR.getReg .x14 = BitVec.ofNat 64 (dpAtMost w b l0 1 s1) := by
    simp only [huR, SymState.toState_getReg, spSymScR.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hx6, hx7, hx10, hsubR1, BitVec.add_zero]
    rw [(hdp l0 le_rfl).2 s1 (by omega), hread1 s1 (by omega), bv_ofNat_add]; rfl
  have huR_15 : uR.getReg .x15 = BitVec.ofNat 64 (dpAtMost w b l0 2 s1) := by
    simp only [huR, SymState.toState_getReg, spSymScR.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hx6, hx7, hx10, hx30, hsubR1, hsubR2, BitVec.add_zero]
    rw [(hdp l0 le_rfl).2 s1 (by omega), hread1 s1 (by omega), hread2 s1 (by omega),
      bv_ofNat_add, bv_ofNat_add]; rfl
  -- Term 0 (`[61..66]`): `L0 * R2`
  have hsubT0 : CodeAt image (base + BitVec.ofNat 64 (4 * 61)) spScT0 := by
    simpa [spScT0] using CodeAt.sub hcode 61 3 (by decide)
  have hstT0 := symRun_reloc spSymScT0 spIndepScT0 hsubT0 uR huR_pc (by
    simp only [Result.obligs, spSymScT0.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
      hregR .x5 (by decide), hx5, BitVec.add_zero]
    exact dp0_valid0 htbl8 htblHi hl0 (by omega))
  set u0 := spSymScT0.res.st.toState uR _ with hu0
  have hregT0 : RegsPreserved [.x16, .x17, .x29] uR u0 := SymState.regsPreserved (by decide) uR _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScT0, hmemR]
  have hc0Mul := u128_mul_lo_hi hL0Lt hR2Lt
  have hu0_16 : u0.getReg .x16 = BitVec.ofNat 64 (c0 % 2 ^ 64) := by
    simp only [hu0, SymState.toState_getReg, spSymScT0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hregR .x5 (by decide), hx5, huR_15, BitVec.add_zero, hmemR, (hdp l0 le_rfl).2 s0 (by omega)]
    exact hc0Mul.1
  have hu0_17 : u0.getReg .x17 = BitVec.ofNat 64 (c0 / 2 ^ 64) := by
    simp only [hu0, SymState.toState_getReg, spSymScT0.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hregR .x5 (by decide), hx5, huR_15, BitVec.add_zero, hmemR, (hdp l0 le_rfl).2 s0 (by omega)]
    exact hc0Mul.2
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64) := by
    rw [hregT0 .x11 (by decide), hregR .x11 (by decide), hx11]
  have hu0_12 : u0.getReg .x12 = BitVec.ofNat 64 (rem / 2 ^ 64) := by
    rw [hregT0 .x12 (by decide), hregR .x12 (by decide), hx12]
  have hc0_128 : c0 < 2 ^ 128 := by
    change dpCnt w b l0 0 s0 * dpAtMost w b l0 2 s1 < 2 ^ 64 * 2 ^ 64
    exact Nat.mul_lt_mul'' hL0Lt hR2Lt
  -- Compare `rem < c0` (`[64..66]`)
  have hcmp0 : ∃ st cyc : Nat, ∃ v : MachineState,
      st ≤ 3 ∧ cyc ≤ 3 ∧ Steps image u0 st cyc v ∧
      v.pc = base + BitVec.ofNat 64 (4 * (if rem < c0 then 99 else 67)) ∧
      (∀ r, v.getReg r = u0.getReg r) ∧ (∀ a, v.getMem a = s.getMem a) := by
    have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) spScC0a := by
      simpa [spScC0a] using CodeAt.sub hcode 64 1 (by decide)
    have hstA := symRun_reloc spSymScC0a spIndepScC0a hsubA u0
      (by simp only [hu0, SymState.toState_pc, spSymScT0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [Result.obligs, spSymScC0a.res, Oblig.all])
    set a1 := spSymScC0a.res.st.toState u0 _ with ha1
    have ha1_r : ∀ r, a1.getReg r = u0.getReg r := fun r => SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)
    have ha1_m : ∀ a, a1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScC0a, hmem0]
    have hhiU : BitVec.ult (BitVec.ofNat 64 (rem / 2 ^ 64)) (BitVec.ofNat 64 (c0 / 2 ^ 64)) =
        decide (rem / 2 ^ 64 < c0 / 2 ^ 64) := by
      rw [BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hh : rem / 2 ^ 64 < c0 / 2 ^ 64
    · have hlt : rem < c0 := by omega
      exact ⟨_, _, a1, by dsimp only [spSymScC0a.res]; omega, by dsimp only [spSymScC0a.res]; omega, hstA,
        by simp only [hlt, ↓reduceIte, ha1, SymState.toState_pc, spSymScC0a.res, E.eval, CmpOp.eval,
             hu0_12, hu0_17, hhiU, hh, decide_true]; exact bv_reloc_off base _ _ _ rfl,
        ha1_r, ha1_m⟩
    · have ha1pc : a1.pc = base + BitVec.ofNat 64 (4 * 65) := by
        simp only [ha1, SymState.toState_pc, spSymScC0a.res, E.eval, CmpOp.eval, hu0_12, hu0_17, hhiU,
          show decide (rem / 2 ^ 64 < c0 / 2 ^ 64) = false from decide_eq_false hh, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 65)) spScC0b := by
        simpa [spScC0b] using CodeAt.sub hcode 65 1 (by decide)
      have hstB := symRun_reloc spSymScC0b spIndepScC0b hsubB a1 ha1pc
        (by simp [Result.obligs, spSymScC0b.res, Oblig.all])
      set a2 := spSymScC0b.res.st.toState a1 _ with ha2
      have ha2_r : ∀ r, a2.getReg r = u0.getReg r := fun r => (SymState.regsPreserved (clob := []) (by decide) a1 _ r (by simp)).trans (ha1_r r)
      have ha2_m : ∀ a, a2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScC0b, ha1_m]
      by_cases heq : rem / 2 ^ 64 = c0 / 2 ^ 64
      · have ha2pc : a2.pc = base + BitVec.ofNat 64 (4 * 66) := by
          simp only [ha2, SymState.toState_pc, spSymScC0b.res, E.eval, CmpOp.eval, ha1_r,
            hu0_12, hu0_17, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 66)) spScC0c := by
          simpa [spScC0c] using CodeAt.sub hcode 66 1 (by decide)
        have hstC := symRun_reloc spSymScC0c spIndepScC0c hsubC a2 ha2pc
          (by simp [Result.obligs, spSymScC0c.res, Oblig.all])
        set a3 := spSymScC0c.res.st.toState a2 _ with ha3
        have ha3_r : ∀ r, a3.getReg r = u0.getReg r := fun r => (SymState.regsPreserved (clob := []) (by decide) a2 _ r (by simp)).trans (ha2_r r)
        have ha3_m : ∀ a, a3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScC0c, ha2_m]
        have hloU : BitVec.ult (BitVec.ofNat 64 (rem % 2 ^ 64)) (BitVec.ofNat 64 (c0 % 2 ^ 64)) =
            decide (rem % 2 ^ 64 < c0 % 2 ^ 64) := by
          rw [BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)),
            bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
        have hiff : rem < c0 ↔ rem % 2 ^ 64 < c0 % 2 ^ 64 := by omega
        exact ⟨_, _, a3,
          by dsimp only [spSymScC0a.res, spSymScC0b.res, spSymScC0c.res]; omega,
          by dsimp only [spSymScC0a.res, spSymScC0b.res, spSymScC0c.res]; omega,
          hstA.trans (hstB.trans hstC),
          by simp only [ha3, SymState.toState_pc, spSymScC0c.res, E.eval, CmpOp.eval, ha2_r, hu0_11, hu0_16, hloU]
             by_cases hlt : rem < c0
             · simp only [hlt, ↓reduceIte, hiff.mp hlt, decide_true]; exact bv_reloc_off base _ _ _ rfl
             · simp only [hlt, ↓reduceIte, show decide (rem % 2 ^ 64 < c0 % 2 ^ 64) = false from
                 decide_eq_false (fun h => hlt (hiff.mpr h)), Bool.false_eq_true]
               exact bv_reloc_off base _ _ _ rfl,
          ha3_r, ha3_m⟩
      · have hnotLt : ¬ rem < c0 := by omega
        have hne : (BitVec.ofNat 64 (rem / 2 ^ 64) != BitVec.ofNat 64 (c0 / 2 ^ 64)) = true := by
          rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact heq this
        exact ⟨_, _, a2,
          by dsimp only [spSymScC0a.res, spSymScC0b.res]; omega,
          by dsimp only [spSymScC0a.res, spSymScC0b.res]; omega,
          hstA.trans hstB,
          by simp only [hnotLt, ↓reduceIte, ha2, SymState.toState_pc, spSymScC0b.res, E.eval, CmpOp.eval,
               ha1_r, hu0_12, hu0_17, hne]; exact bv_reloc_off base _ _ _ rfl,
          ha2_r, ha2_m⟩
  obtain ⟨stC0, cycC0, v0, hstC0Le, hcycC0Le, hstC0, hv0pc, hv0_r, hv0_m⟩ := hcmp0
  have hregV0 : RegsPreserved [.x5, .x6, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x28, .x29, .x31] s v0 :=
    fun r hr => (hv0_r r).trans ((hregT0 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl <;> decide)).trans
      (hregR r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)))
  by_cases hlt0 : rem < c0
  · have hltTot : rem < cTot := by dsimp only [cTot, mitmCnt]; omega
    rw [if_pos hltTot]
    rw [if_pos hlt0] at hv0pc
    have hsubH0 : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) spHit0 := by
      simpa [spHit0] using CodeAt.sub hcode 99 4 (by decide)
    have hstH0 := symRun_reloc spSymHit0 spIndepHit0 hsubH0 v0 hv0pc
      (by simp [Result.obligs, spSymHit0.res, Oblig.all])
    set e0 := spSymHit0.res.st.toState v0 _ with he0
    have hregH0 : RegsPreserved [.x10, .x11, .x12, .x24] v0 e0 := SymState.regsPreserved (by decide) v0 _
    have he0pc : e0.pc = base + BitVec.ofNat 64 (4 * 103) := by
      simp only [he0, SymState.toState_pc, spSymHit0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hret := Steps.of_ret hcode 103 rfl e0 he0pc
    set t := e0.setPC (e0.getReg .x1 &&& ~~~1#64)
    have hregAll : RegsPreserved wotsSplitClob s t := fun r hr => by
      change e0.getReg r = s.getReg r
      rw [hregH0 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl <;> decide)]
      exact hregV0 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    refine ⟨_, _, t,
      by dsimp only [spSymScR.res, spSymScT0.res, spSymHit0.res]; omega,
      by dsimp only [spSymScR.res, spSymScT0.res, spSymHit0.res]; omega,
      (((hstR.trans hstT0).trans hstC0).trans hstH0).trans hret,
      by change e0.getReg .x1 &&& ~~~1#64 = _; have hx1 : e0.getReg .x1 = s.getReg .x1 := hregAll .x1 (by decide); rw [hx1],
      by change e0.getReg .x23 = _; rw [hregH0 .x23 (by decide), hv0_r, hregT0 .x23 (by decide), hregR .x23 (by decide), hx23],
      ⟨by simp only [hlt0, ↓reduceIte]; change e0.getReg .x24 = _; simp only [he0, SymState.toState_getReg, spSymHit0.res, RegFile.get, E.eval],
       by simp only [hlt0, ↓reduceIte]; change e0.getReg .x10 = _; simp only [he0, SymState.toState_getReg, spSymHit0.res, RegFile.get, E.eval, BinOp.eval, hv0_r, hu0_11, BitVec.add_zero],
       by simp only [hlt0, ↓reduceIte]; change e0.getReg .x11 = _; simp only [he0, SymState.toState_getReg, spSymHit0.res, RegFile.get, E.eval, BinOp.eval, hv0_r, hu0_12, BitVec.add_zero],
       by simp only [hlt0, ↓reduceIte, Nat.sub_zero]; change e0.getReg .x12 = _; simp only [he0, SymState.toState_getReg, spSymHit0.res, RegFile.get, E.eval, BinOp.eval, hv0_r, hregT0 .x15 (by decide), huR_15, BitVec.add_zero]⟩,
      hregAll,
      fun a => by change e0.getMem a = s.getMem a; rw [SymState.memEq_of_nil spMemHit0, hv0_m]⟩
  · -- `rem ≥ c0`: `[67..70]` sub c0, then `[71..78]` Term 1 `L1 * R1`
    rw [if_neg hlt0] at hv0pc
    have hsubSub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 67)) spScSub0 := by
      simpa [spScSub0] using CodeAt.sub hcode 67 4 (by decide)
    have hstSub0 := symRun_reloc spSymScSub0 spIndepScSub0 hsubSub0 v0 hv0pc
      (by simp [Result.obligs, spSymScSub0.res, Oblig.all])
    set w1 := spSymScSub0.res.st.toState v0 _ with hw1
    have hregSub0 : RegsPreserved [.x11, .x12, .x31] v0 w1 := SymState.regsPreserved (by decide) v0 _
    have hmemW1 : ∀ a, w1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScSub0, hv0_m]
    set rem1 := rem - c0
    have hsub0_lh := u128_sub_lo_hi (by omega : c0 ≤ rem) hrem128
    have hw1_11 : w1.getReg .x11 = BitVec.ofNat 64 (rem1 % 2 ^ 64) := by
      simp only [hw1, SymState.toState_getReg, spSymScSub0.res, RegFile.get, E.eval, BinOp.eval,
        hv0_r, hu0_11, hu0_16]; exact hsub0_lh.1
    have hw1_12 : w1.getReg .x12 = BitVec.ofNat 64 (rem1 / 2 ^ 64) := by
      simp only [hw1, SymState.toState_getReg, spSymScSub0.res, RegFile.get, E.eval, BinOp.eval,
        hv0_r, hu0_11, hu0_12, hu0_16, hu0_17]; exact hsub0_lh.2
    have hregW1 : RegsPreserved [.x5, .x6, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x28, .x29, .x31] s w1 :=
      hregV0.trans (hregSub0.mono (by decide)) (fun _ h => h) (fun _ h => h)
    -- `[71..75]` Term 1: `L1 * R1`
    have hsubT1 : CodeAt image (base + BitVec.ofNat 64 (4 * 71)) spScT1 := by
      simpa [spScT1] using CodeAt.sub hcode 71 5 (by decide)
    have hstT1 := symRun_reloc spSymScT1 spIndepScT1 hsubT1 w1
      (by simp only [hw1, SymState.toState_pc, spSymScSub0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [Result.obligs, spSymScT1.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
            hregSub0 .x5 (by decide), hregSub0 .x7 (by decide), hv0_r, hregT0 .x5 (by decide), hregT0 .x7 (by decide),
            hregR .x5 (by decide), hregR .x7 (by decide), hx5, hx7, hsubL1, BitVec.add_zero]
          exact dp0_valid htbl8 htblHi (by omega : l0 - 1 ≤ 11) (by omega : s0 ≤ 540) (by omega : b ≤ 128))
    set u1 := spSymScT1.res.st.toState w1 _ with hu1
    have hregT1 : RegsPreserved [.x16, .x17, .x28, .x29] w1 u1 := SymState.regsPreserved (by decide) w1 _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScT1, hmemW1]
    have hc1Mul := u128_mul_lo_hi hL1Lt hR1Lt
    have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (c1 % 2 ^ 64) := by
      simp only [hu1, SymState.toState_getReg, spSymScT1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        hregSub0 .x5 (by decide), hregSub0 .x7 (by decide), hregSub0 .x10 (by decide), hregSub0 .x14 (by decide),
        hv0_r, hregT0 .x5 (by decide), hregT0 .x7 (by decide), hregT0 .x10 (by decide), hregT0 .x14 (by decide),
        hregR .x5 (by decide), hregR .x7 (by decide), hregR .x10 (by decide), hx5, hx7, hx10, huR_14,
        hsubL1, BitVec.add_zero, hmemW1, hread1 s0 hs0]
      exact hc1Mul.1
    have hu1_17 : u1.getReg .x17 = BitVec.ofNat 64 (c1 / 2 ^ 64) := by
      simp only [hu1, SymState.toState_getReg, spSymScT1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        hregSub0 .x5 (by decide), hregSub0 .x7 (by decide), hregSub0 .x10 (by decide), hregSub0 .x14 (by decide),
        hv0_r, hregT0 .x5 (by decide), hregT0 .x7 (by decide), hregT0 .x10 (by decide), hregT0 .x14 (by decide),
        hregR .x5 (by decide), hregR .x7 (by decide), hregR .x10 (by decide), hx5, hx7, hx10, huR_14,
        hsubL1, BitVec.add_zero, hmemW1, hread1 s0 hs0]
      exact hc1Mul.2
    have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (rem1 % 2 ^ 64) := by rw [hregT1 .x11 (by decide), hw1_11]
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 (rem1 / 2 ^ 64) := by rw [hregT1 .x12 (by decide), hw1_12]
    have hu1_28 : u1.getReg .x28 = tblBase + BitVec.ofNat 64 (8192 * (l0 - 1) + 1024 + 8 * s0) - BitVec.ofNat 64 (8 * (w - 2)) := by
      simp only [hu1, SymState.toState_getReg, spSymScT1.res, RegFile.get, E.eval, BinOp.eval,
        hregSub0 .x5 (by decide), hregSub0 .x7 (by decide), hv0_r, hregT0 .x5 (by decide), hregT0 .x7 (by decide),
        hregR .x5 (by decide), hregR .x7 (by decide), hx5, hx7, hsubL1]
    have hc1_128 : c1 < 2 ^ 128 := by
      change dpCnt w b l0 1 s0 * dpAtMost w b l0 1 s1 < 2 ^ 64 * 2 ^ 64
      exact Nat.mul_lt_mul'' hL1Lt hR1Lt
    -- Compare `rem1 < c1` (`[76..78]`)
    have hcmp1 : ∃ st cyc : Nat, ∃ v : MachineState,
        st ≤ 3 ∧ cyc ≤ 3 ∧ Steps image u1 st cyc v ∧
        v.pc = base + BitVec.ofNat 64 (4 * (if rem1 < c1 then 104 else 79)) ∧
        (∀ r, v.getReg r = u1.getReg r) ∧ (∀ a, v.getMem a = s.getMem a) := by
      have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 76)) spScC1a := by
        simpa [spScC1a] using CodeAt.sub hcode 76 1 (by decide)
      have hstA := symRun_reloc spSymScC1a spIndepScC1a hsubA u1
        (by simp only [hu1, SymState.toState_pc, spSymScT1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by simp [Result.obligs, spSymScC1a.res, Oblig.all])
      set a1 := spSymScC1a.res.st.toState u1 _ with ha1
      have ha1_r : ∀ r, a1.getReg r = u1.getReg r := fun r => SymState.regsPreserved (clob := []) (by decide) u1 _ r (by simp)
      have ha1_m : ∀ a, a1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScC1a, hmem1]
      have hhiU : BitVec.ult (BitVec.ofNat 64 (rem1 / 2 ^ 64)) (BitVec.ofNat 64 (c1 / 2 ^ 64)) =
          decide (rem1 / 2 ^ 64 < c1 / 2 ^ 64) := by
        rw [BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hh : rem1 / 2 ^ 64 < c1 / 2 ^ 64
      · have hlt : rem1 < c1 := by omega
        exact ⟨_, _, a1, by dsimp only [spSymScC1a.res]; omega, by dsimp only [spSymScC1a.res]; omega, hstA,
          by simp only [hlt, ↓reduceIte, ha1, SymState.toState_pc, spSymScC1a.res, E.eval, CmpOp.eval,
               hu1_12, hu1_17, hhiU, hh, decide_true]; exact bv_reloc_off base _ _ _ rfl,
          ha1_r, ha1_m⟩
      · have ha1pc : a1.pc = base + BitVec.ofNat 64 (4 * 77) := by
          simp only [ha1, SymState.toState_pc, spSymScC1a.res, E.eval, CmpOp.eval, hu1_12, hu1_17, hhiU,
            show decide (rem1 / 2 ^ 64 < c1 / 2 ^ 64) = false from decide_eq_false hh, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 77)) spScC1b := by
          simpa [spScC1b] using CodeAt.sub hcode 77 1 (by decide)
        have hstB := symRun_reloc spSymScC1b spIndepScC1b hsubB a1 ha1pc
          (by simp [Result.obligs, spSymScC1b.res, Oblig.all])
        set a2 := spSymScC1b.res.st.toState a1 _ with ha2
        have ha2_r : ∀ r, a2.getReg r = u1.getReg r := fun r => (SymState.regsPreserved (clob := []) (by decide) a1 _ r (by simp)).trans (ha1_r r)
        have ha2_m : ∀ a, a2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScC1b, ha1_m]
        by_cases heq : rem1 / 2 ^ 64 = c1 / 2 ^ 64
        · have ha2pc : a2.pc = base + BitVec.ofNat 64 (4 * 78) := by
            simp only [ha2, SymState.toState_pc, spSymScC1b.res, E.eval, CmpOp.eval, ha1_r,
              hu1_12, hu1_17, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 78)) spScC1c := by
            simpa [spScC1c] using CodeAt.sub hcode 78 1 (by decide)
          have hstC := symRun_reloc spSymScC1c spIndepScC1c hsubC a2 ha2pc
            (by simp [Result.obligs, spSymScC1c.res, Oblig.all])
          set a3 := spSymScC1c.res.st.toState a2 _ with ha3
          have ha3_r : ∀ r, a3.getReg r = u1.getReg r := fun r => (SymState.regsPreserved (clob := []) (by decide) a2 _ r (by simp)).trans (ha2_r r)
          have ha3_m : ∀ a, a3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScC1c, ha2_m]
          have hloU : BitVec.ult (BitVec.ofNat 64 (rem1 % 2 ^ 64)) (BitVec.ofNat 64 (c1 % 2 ^ 64)) =
              decide (rem1 % 2 ^ 64 < c1 % 2 ^ 64) := by
            rw [BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)),
              bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
          have hiff : rem1 < c1 ↔ rem1 % 2 ^ 64 < c1 % 2 ^ 64 := by omega
          exact ⟨_, _, a3,
            by dsimp only [spSymScC1a.res, spSymScC1b.res, spSymScC1c.res]; omega,
            by dsimp only [spSymScC1a.res, spSymScC1b.res, spSymScC1c.res]; omega,
            hstA.trans (hstB.trans hstC),
            by simp only [ha3, SymState.toState_pc, spSymScC1c.res, E.eval, CmpOp.eval, ha2_r, hu1_11, hu1_16, hloU]
               by_cases hlt : rem1 < c1
               · simp only [hlt, ↓reduceIte, hiff.mp hlt, decide_true]; exact bv_reloc_off base _ _ _ rfl
               · simp only [hlt, ↓reduceIte, show decide (rem1 % 2 ^ 64 < c1 % 2 ^ 64) = false from
                   decide_eq_false (fun h => hlt (hiff.mpr h)), Bool.false_eq_true]
                 exact bv_reloc_off base _ _ _ rfl,
            ha3_r, ha3_m⟩
        · have hnotLt : ¬ rem1 < c1 := by omega
          have hne : (BitVec.ofNat 64 (rem1 / 2 ^ 64) != BitVec.ofNat 64 (c1 / 2 ^ 64)) = true := by
            rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact heq this
          exact ⟨_, _, a2,
            by dsimp only [spSymScC1a.res, spSymScC1b.res]; omega,
            by dsimp only [spSymScC1a.res, spSymScC1b.res]; omega,
            hstA.trans hstB,
            by simp only [hnotLt, ↓reduceIte, ha2, SymState.toState_pc, spSymScC1b.res, E.eval, CmpOp.eval,
                 ha1_r, hu1_12, hu1_17, hne]; exact bv_reloc_off base _ _ _ rfl,
            ha2_r, ha2_m⟩
    obtain ⟨stC1, cycC1, v1, hstC1Le, hcycC1Le, hstC1, hv1pc, hv1_r, hv1_m⟩ := hcmp1
    have hregV1 : RegsPreserved [.x5, .x6, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x28, .x29, .x31] s v1 :=
      fun r hr => (hv1_r r).trans ((hregT1 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl <;> decide)).trans (hregW1 r hr))
    by_cases hlt1 : rem1 < c1
    · have hltTot : rem < cTot := by dsimp only [cTot, mitmCnt]; omega
      rw [if_pos hltTot]
      rw [if_pos hlt1] at hv1pc
      have hsubH1 : CodeAt image (base + BitVec.ofNat 64 (4 * 104)) spHit1 := by
        simpa [spHit1] using CodeAt.sub hcode 104 4 (by decide)
      have hstH1 := symRun_reloc spSymHit1 spIndepHit1 hsubH1 v1 hv1pc
        (by simp [Result.obligs, spSymHit1.res, Oblig.all])
      set e1 := spSymHit1.res.st.toState v1 _ with he1
      have hregH1 : RegsPreserved [.x10, .x11, .x12, .x24] v1 e1 := SymState.regsPreserved (by decide) v1 _
      have he1pc : e1.pc = base + BitVec.ofNat 64 (4 * 108) := by
        simp only [he1, SymState.toState_pc, spSymHit1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hret := Steps.of_ret hcode 108 rfl e1 he1pc
      set t := e1.setPC (e1.getReg .x1 &&& ~~~1#64)
      have hregAll : RegsPreserved wotsSplitClob s t := fun r hr => by
        change e1.getReg r = s.getReg r
        rw [hregH1 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl <;> decide)]
        exact hregV1 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      refine ⟨_, _, t,
        by dsimp only [spSymScR.res, spSymScT0.res, spSymScSub0.res, spSymScT1.res, spSymHit1.res]; omega,
        by dsimp only [spSymScR.res, spSymScT0.res, spSymScSub0.res, spSymScT1.res, spSymHit1.res]; omega,
        ((((((hstR.trans hstT0).trans hstC0).trans hstSub0).trans hstT1).trans hstC1).trans hstH1).trans hret,
        by change e1.getReg .x1 &&& ~~~1#64 = _; have hx1 : e1.getReg .x1 = s.getReg .x1 := hregAll .x1 (by decide); rw [hx1],
        by change e1.getReg .x23 = _; rw [hregH1 .x23 (by decide), hv1_r, hregT1 .x23 (by decide), hregSub0 .x23 (by decide), hv0_r, hregT0 .x23 (by decide), hregR .x23 (by decide), hx23],
        ⟨by simp only [hlt0, hlt1, ↓reduceIte]; change e1.getReg .x24 = _; simp only [he1, SymState.toState_getReg, spSymHit1.res, RegFile.get, E.eval],
         by simp only [hlt0, hlt1, ↓reduceIte]; change e1.getReg .x10 = _; simp only [he1, SymState.toState_getReg, spSymHit1.res, RegFile.get, E.eval, BinOp.eval, hv1_r, hu1_11, BitVec.add_zero],
         by simp only [hlt0, hlt1, ↓reduceIte]; change e1.getReg .x11 = _; simp only [he1, SymState.toState_getReg, spSymHit1.res, RegFile.get, E.eval, BinOp.eval, hv1_r, hu1_12, BitVec.add_zero],
         by simp only [hlt0, hlt1, ↓reduceIte]; change e1.getReg .x12 = _; simp only [he1, SymState.toState_getReg, spSymHit1.res, RegFile.get, E.eval, BinOp.eval, hv1_r, hregT1 .x14 (by decide), hregSub0 .x14 (by decide), hv0_r, hregT0 .x14 (by decide), huR_14, BitVec.add_zero]⟩,
        hregAll,
        fun a => by change e1.getMem a = s.getMem a; rw [SymState.memEq_of_nil spMemHit1, hv1_m]⟩
    · -- `rem1 ≥ c1`: `[79..82]` sub c1, then `[83..90]` Term 2 `L2 * R0`
      rw [if_neg hlt1] at hv1pc
      have hsubSub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) spScSub1 := by
        simpa [spScSub1] using CodeAt.sub hcode 79 4 (by decide)
      have hstSub1 := symRun_reloc spSymScSub1 spIndepScSub1 hsubSub1 v1 hv1pc
        (by simp [Result.obligs, spSymScSub1.res, Oblig.all])
      set w2 := spSymScSub1.res.st.toState v1 _ with hw2'
      have hregSub1 : RegsPreserved [.x11, .x12, .x31] v1 w2 := SymState.regsPreserved (by decide) v1 _
      have hmemW2 : ∀ a, w2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScSub1, hv1_m]
      set rem2 := rem1 - c1
      have hsub1_lh := u128_sub_lo_hi (by omega : c1 ≤ rem1) (by omega : rem1 < 2 ^ 128)
      have hw2_11 : w2.getReg .x11 = BitVec.ofNat 64 (rem2 % 2 ^ 64) := by
        simp only [hw2', SymState.toState_getReg, spSymScSub1.res, RegFile.get, E.eval, BinOp.eval,
          hv1_r, hu1_11, hu1_16]; exact hsub1_lh.1
      have hw2_12 : w2.getReg .x12 = BitVec.ofNat 64 (rem2 / 2 ^ 64) := by
        simp only [hw2', SymState.toState_getReg, spSymScSub1.res, RegFile.get, E.eval, BinOp.eval,
          hv1_r, hu1_11, hu1_12, hu1_16, hu1_17]; exact hsub1_lh.2
      have hregW2 : RegsPreserved [.x5, .x6, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x28, .x29, .x31] s w2 :=
        hregV1.trans (hregSub1.mono (by decide)) (fun _ h => h) (fun _ h => h)
      -- `[83..87]` Term 2: `L2 * R0`
      have hsubT2 : CodeAt image (base + BitVec.ofNat 64 (4 * 83)) spScT2 := by
        simpa [spScT2] using CodeAt.sub hcode 83 5 (by decide)
      have hstT2 := symRun_reloc spSymScT2 spIndepScT2 hsubT2 w2
        (by simp only [hw2', SymState.toState_pc, spSymScSub1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by simp only [Result.obligs, spSymScT2.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
              hregSub1 .x28 (by decide), hregSub1 .x7 (by decide), hv1_r, hu1_28,
              hregT1 .x7 (by decide), hregSub0 .x7 (by decide), hv0_r, hregT0 .x7 (by decide), hregR .x7 (by decide),
              hx7, hsubL2, BitVec.add_zero]
            exact dp0_valid htbl8 htblHi (by omega : l0 - 2 ≤ 11) (by omega : s0 ≤ 540) (by omega : 2 * b ≤ 128))
      set u2 := spSymScT2.res.st.toState w2 _ with hu2
      have hregT2 : RegsPreserved [.x16, .x17, .x28, .x29] w2 u2 := SymState.regsPreserved (by decide) w2 _
      have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScT2, hmemW2]
      have hc2Mul := u128_mul_lo_hi hL2Lt hR0Lt
      have hu2_16 : u2.getReg .x16 = BitVec.ofNat 64 (c2 % 2 ^ 64) := by
        simp only [hu2, SymState.toState_getReg, spSymScT2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
          hregSub1 .x28 (by decide), hregSub1 .x7 (by decide), hregSub1 .x30 (by decide), hregSub1 .x13 (by decide),
          hv1_r, hu1_28, hregT1 .x7 (by decide), hregT1 .x30 (by decide), hregT1 .x13 (by decide),
          hregSub0 .x7 (by decide), hregSub0 .x30 (by decide), hregSub0 .x13 (by decide),
          hv0_r, hregT0 .x7 (by decide), hregT0 .x30 (by decide), hregT0 .x13 (by decide),
          hregR .x7 (by decide), hregR .x30 (by decide), hx7, hx30, huR_13, hsubL2, BitVec.add_zero, hmemW2,
          hread2 s0 hs0]
        exact hc2Mul.1
      have hu2_17 : u2.getReg .x17 = BitVec.ofNat 64 (c2 / 2 ^ 64) := by
        simp only [hu2, SymState.toState_getReg, spSymScT2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
          hregSub1 .x28 (by decide), hregSub1 .x7 (by decide), hregSub1 .x30 (by decide), hregSub1 .x13 (by decide),
          hv1_r, hu1_28, hregT1 .x7 (by decide), hregT1 .x30 (by decide), hregT1 .x13 (by decide),
          hregSub0 .x7 (by decide), hregSub0 .x30 (by decide), hregSub0 .x13 (by decide),
          hv0_r, hregT0 .x7 (by decide), hregT0 .x30 (by decide), hregT0 .x13 (by decide),
          hregR .x7 (by decide), hregR .x30 (by decide), hx7, hx30, huR_13, hsubL2, BitVec.add_zero, hmemW2,
          hread2 s0 hs0]
        exact hc2Mul.2
      have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (rem2 % 2 ^ 64) := by rw [hregT2 .x11 (by decide), hw2_11]
      have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (rem2 / 2 ^ 64) := by rw [hregT2 .x12 (by decide), hw2_12]
      have hc2_128 : c2 < 2 ^ 128 := by
        change dpCnt w b l0 2 s0 * dpAtMost w b l0 0 s1 < 2 ^ 64 * 2 ^ 64
        exact Nat.mul_lt_mul'' hL2Lt hR0Lt
      -- Compare `rem2 < c2` (`[88..90]`)
      have hcmp2 : ∃ st cyc : Nat, ∃ v : MachineState,
          st ≤ 3 ∧ cyc ≤ 3 ∧ Steps image u2 st cyc v ∧
          v.pc = base + BitVec.ofNat 64 (4 * (if rem2 < c2 then 109 else 91)) ∧
          (∀ r, v.getReg r = u2.getReg r) ∧ (∀ a, v.getMem a = s.getMem a) := by
        have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 88)) spScC2a := by
          simpa [spScC2a] using CodeAt.sub hcode 88 1 (by decide)
        have hstA := symRun_reloc spSymScC2a spIndepScC2a hsubA u2
          (by simp only [hu2, SymState.toState_pc, spSymScT2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (by simp [Result.obligs, spSymScC2a.res, Oblig.all])
        set a1 := spSymScC2a.res.st.toState u2 _ with ha1
        have ha1_r : ∀ r, a1.getReg r = u2.getReg r := fun r => SymState.regsPreserved (clob := []) (by decide) u2 _ r (by simp)
        have ha1_m : ∀ a, a1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScC2a, hmem2]
        have hhiU : BitVec.ult (BitVec.ofNat 64 (rem2 / 2 ^ 64)) (BitVec.ofNat 64 (c2 / 2 ^ 64)) =
            decide (rem2 / 2 ^ 64 < c2 / 2 ^ 64) := by
          rw [BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
        by_cases hh : rem2 / 2 ^ 64 < c2 / 2 ^ 64
        · have hlt : rem2 < c2 := by omega
          exact ⟨_, _, a1, by dsimp only [spSymScC2a.res]; omega, by dsimp only [spSymScC2a.res]; omega, hstA,
            by simp only [hlt, ↓reduceIte, ha1, SymState.toState_pc, spSymScC2a.res, E.eval, CmpOp.eval,
                 hu2_12, hu2_17, hhiU, hh, decide_true]; exact bv_reloc_off base _ _ _ rfl,
            ha1_r, ha1_m⟩
        · have ha1pc : a1.pc = base + BitVec.ofNat 64 (4 * 89) := by
            simp only [ha1, SymState.toState_pc, spSymScC2a.res, E.eval, CmpOp.eval, hu2_12, hu2_17, hhiU,
              show decide (rem2 / 2 ^ 64 < c2 / 2 ^ 64) = false from decide_eq_false hh, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 89)) spScC2b := by
            simpa [spScC2b] using CodeAt.sub hcode 89 1 (by decide)
          have hstB := symRun_reloc spSymScC2b spIndepScC2b hsubB a1 ha1pc
            (by simp [Result.obligs, spSymScC2b.res, Oblig.all])
          set a2 := spSymScC2b.res.st.toState a1 _ with ha2
          have ha2_r : ∀ r, a2.getReg r = u2.getReg r := fun r => (SymState.regsPreserved (clob := []) (by decide) a1 _ r (by simp)).trans (ha1_r r)
          have ha2_m : ∀ a, a2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScC2b, ha1_m]
          by_cases heq : rem2 / 2 ^ 64 = c2 / 2 ^ 64
          · have ha2pc : a2.pc = base + BitVec.ofNat 64 (4 * 90) := by
              simp only [ha2, SymState.toState_pc, spSymScC2b.res, E.eval, CmpOp.eval, ha1_r,
                hu2_12, hu2_17, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 90)) spScC2c := by
              simpa [spScC2c] using CodeAt.sub hcode 90 1 (by decide)
            have hstC := symRun_reloc spSymScC2c spIndepScC2c hsubC a2 ha2pc
              (by simp [Result.obligs, spSymScC2c.res, Oblig.all])
            set a3 := spSymScC2c.res.st.toState a2 _ with ha3
            have ha3_r : ∀ r, a3.getReg r = u2.getReg r := fun r => (SymState.regsPreserved (clob := []) (by decide) a2 _ r (by simp)).trans (ha2_r r)
            have ha3_m : ∀ a, a3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScC2c, ha2_m]
            have hloU : BitVec.ult (BitVec.ofNat 64 (rem2 % 2 ^ 64)) (BitVec.ofNat 64 (c2 % 2 ^ 64)) =
                decide (rem2 % 2 ^ 64 < c2 % 2 ^ 64) := by
              rw [BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)),
                bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
            have hiff : rem2 < c2 ↔ rem2 % 2 ^ 64 < c2 % 2 ^ 64 := by omega
            exact ⟨_, _, a3,
              by dsimp only [spSymScC2a.res, spSymScC2b.res, spSymScC2c.res]; omega,
              by dsimp only [spSymScC2a.res, spSymScC2b.res, spSymScC2c.res]; omega,
              hstA.trans (hstB.trans hstC),
              by simp only [ha3, SymState.toState_pc, spSymScC2c.res, E.eval, CmpOp.eval, ha2_r, hu2_11, hu2_16, hloU]
                 by_cases hlt : rem2 < c2
                 · simp only [hlt, ↓reduceIte, hiff.mp hlt, decide_true]; exact bv_reloc_off base _ _ _ rfl
                 · simp only [hlt, ↓reduceIte, show decide (rem2 % 2 ^ 64 < c2 % 2 ^ 64) = false from
                     decide_eq_false (fun h => hlt (hiff.mpr h)), Bool.false_eq_true]
                   exact bv_reloc_off base _ _ _ rfl,
              ha3_r, ha3_m⟩
          · have hnotLt : ¬ rem2 < c2 := by omega
            have hne : (BitVec.ofNat 64 (rem2 / 2 ^ 64) != BitVec.ofNat 64 (c2 / 2 ^ 64)) = true := by
              rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
              rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact heq this
            exact ⟨_, _, a2,
              by dsimp only [spSymScC2a.res, spSymScC2b.res]; omega,
              by dsimp only [spSymScC2a.res, spSymScC2b.res]; omega,
              hstA.trans hstB,
              by simp only [hnotLt, ↓reduceIte, ha2, SymState.toState_pc, spSymScC2b.res, E.eval, CmpOp.eval,
                   ha1_r, hu2_12, hu2_17, hne]; exact bv_reloc_off base _ _ _ rfl,
              ha2_r, ha2_m⟩
      obtain ⟨stC2, cycC2, v2, hstC2Le, hcycC2Le, hstC2, hv2pc, hv2_r, hv2_m⟩ := hcmp2
      have hregV2 : RegsPreserved [.x5, .x6, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x28, .x29, .x31] s v2 :=
        fun r hr => (hv2_r r).trans ((hregT2 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl <;> decide)).trans (hregW2 r hr))
      by_cases hlt2 : rem2 < c2
      · have hltTot : rem < cTot := by dsimp only [cTot, mitmCnt]; omega
        rw [if_pos hltTot]
        rw [if_pos hlt2] at hv2pc
        have hsubH2 : CodeAt image (base + BitVec.ofNat 64 (4 * 109)) spHit2 := by
          simpa [spHit2] using CodeAt.sub hcode 109 4 (by decide)
        have hstH2 := symRun_reloc spSymHit2 spIndepHit2 hsubH2 v2 hv2pc
          (by simp [Result.obligs, spSymHit2.res, Oblig.all])
        set e2 := spSymHit2.res.st.toState v2 _ with he2
        have hregH2 : RegsPreserved [.x10, .x11, .x12, .x24] v2 e2 := SymState.regsPreserved (by decide) v2 _
        have he2pc : e2.pc = base + BitVec.ofNat 64 (4 * 113) := by
          simp only [he2, SymState.toState_pc, spSymHit2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hret := Steps.of_ret hcode 113 rfl e2 he2pc
        set t := e2.setPC (e2.getReg .x1 &&& ~~~1#64)
        have hregAll : RegsPreserved wotsSplitClob s t := fun r hr => by
          change e2.getReg r = s.getReg r
          rw [hregH2 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl <;> decide)]
          exact hregV2 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        refine ⟨_, _, t,
          by dsimp only [spSymScR.res, spSymScT0.res, spSymScSub0.res, spSymScT1.res, spSymScSub1.res, spSymScT2.res, spSymHit2.res]; omega,
          by dsimp only [spSymScR.res, spSymScT0.res, spSymScSub0.res, spSymScT1.res, spSymScSub1.res, spSymScT2.res, spSymHit2.res]; omega,
          (((((((((hstR.trans hstT0).trans hstC0).trans hstSub0).trans hstT1).trans hstC1).trans hstSub1).trans hstT2).trans hstC2).trans hstH2).trans hret,
          by change e2.getReg .x1 &&& ~~~1#64 = _; have hx1 : e2.getReg .x1 = s.getReg .x1 := hregAll .x1 (by decide); rw [hx1],
          by change e2.getReg .x23 = _; rw [hregH2 .x23 (by decide), hv2_r, hregT2 .x23 (by decide), hregSub1 .x23 (by decide), hv1_r, hregT1 .x23 (by decide), hregSub0 .x23 (by decide), hv0_r, hregT0 .x23 (by decide), hregR .x23 (by decide), hx23],
          ⟨by simp only [hlt0, hlt1, ↓reduceIte]; change e2.getReg .x24 = _; simp only [he2, SymState.toState_getReg, spSymHit2.res, RegFile.get, E.eval],
           by simp only [hlt0, hlt1, ↓reduceIte]; change e2.getReg .x10 = _; simp only [he2, SymState.toState_getReg, spSymHit2.res, RegFile.get, E.eval, BinOp.eval, hv2_r, hu2_11, BitVec.add_zero],
           by simp only [hlt0, hlt1, ↓reduceIte]; change e2.getReg .x11 = _; simp only [he2, SymState.toState_getReg, spSymHit2.res, RegFile.get, E.eval, BinOp.eval, hv2_r, hu2_12, BitVec.add_zero],
           by simp only [hlt0, hlt1, ↓reduceIte]; change e2.getReg .x12 = _; simp only [he2, SymState.toState_getReg, spSymHit2.res, RegFile.get, E.eval, BinOp.eval, hv2_r, hregT2 .x13 (by decide), hregSub1 .x13 (by decide), hv1_r, hregT1 .x13 (by decide), hregSub0 .x13 (by decide), hv0_r, hregT0 .x13 (by decide), huR_13, BitVec.add_zero]⟩,
          hregAll,
          fun a => by change e2.getMem a = s.getMem a; rw [SymState.memEq_of_nil spMemHit2, hv2_m]⟩
      · -- `rem ≥ cTot`: `[91..98]` sub c2, advance `s7++, x5+=8, x6-=8`, jump `[52]`
        have hnotTot : ¬ rem < cTot := by dsimp only [cTot, mitmCnt]; omega
        rw [if_neg hnotTot]
        rw [if_neg hlt2] at hv2pc
        have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 91)) spScSub2N := by
          simpa [spScSub2N] using CodeAt.sub hcode 91 8 (by decide)
        have hstN := symRun_reloc spSymScSub2N spIndepScSub2N hsubN v2 hv2pc
          (by simp [Result.obligs, spSymScSub2N.res, Oblig.all])
        set t := spSymScSub2N.res.st.toState v2 _ with ht
        have hregN : RegsPreserved [.x5, .x6, .x11, .x12, .x23, .x31] v2 t := SymState.regsPreserved (by decide) v2 _
        have hsub2_lh := u128_sub_lo_hi (by omega : c2 ≤ rem2) (by omega : rem2 < 2 ^ 128)
        have hremEq : rem2 - c2 = rem - cTot := by dsimp only [rem2, rem1, cTot, mitmCnt]; omega
        have hv2_5 : v2.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * l0 + 1024 + 8 * s0) := by
          rw [hv2_r, hregT2 .x5 (by decide), hregSub1 .x5 (by decide), hv1_r, hregT1 .x5 (by decide),
            hregSub0 .x5 (by decide), hv0_r, hregT0 .x5 (by decide), hregR .x5 (by decide), hx5]
        have hv2_6 : v2.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * l0 + 1024 + 8 * (V - s0)) := by
          rw [hv2_r, hregT2 .x6 (by decide), hregSub1 .x6 (by decide), hv1_r, hregT1 .x6 (by decide),
            hregSub0 .x6 (by decide), hv0_r, hregT0 .x6 (by decide), hregR .x6 (by decide), hx6]
        have hv2_23 : v2.getReg .x23 = BitVec.ofNat 64 s0 := by
          rw [hv2_r, hregT2 .x23 (by decide), hregSub1 .x23 (by decide), hv1_r, hregT1 .x23 (by decide),
            hregSub0 .x23 (by decide), hv0_r, hregT0 .x23 (by decide), hregR .x23 (by decide), hx23]
        refine ⟨_, _, t,
          by dsimp only [spSymScR.res, spSymScT0.res, spSymScSub0.res, spSymScT1.res, spSymScSub1.res, spSymScT2.res, spSymScSub2N.res]; omega,
          by dsimp only [spSymScR.res, spSymScT0.res, spSymScSub0.res, spSymScT1.res, spSymScSub1.res, spSymScT2.res, spSymScSub2N.res]; omega,
          ((((((((hstR.trans hstT0).trans hstC0).trans hstSub0).trans hstT1).trans hstC1).trans hstSub1).trans hstT2).trans hstC2).trans hstN,
          by simp only [ht, SymState.toState_pc, spSymScSub2N.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [ht, SymState.toState_getReg, spSymScSub2N.res, RegFile.get, E.eval, BinOp.eval,
               hv2_23, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
          by simp only [ht, SymState.toState_getReg, spSymScSub2N.res, RegFile.get, E.eval, BinOp.eval,
               hv2_r, hu2_11, hu2_16]; rw [← hremEq]; exact hsub2_lh.1,
          by simp only [ht, SymState.toState_getReg, spSymScSub2N.res, RegFile.get, E.eval, BinOp.eval,
               hv2_r, hu2_11, hu2_12, hu2_16, hu2_17]; rw [← hremEq]; exact hsub2_lh.2,
          fun hs1' => ⟨
            by simp only [ht, SymState.toState_getReg, spSymScSub2N.res, RegFile.get, E.eval, BinOp.eval, hv2_5]
               rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show 8192 * l0 + 1024 + 8 * s0 + 8 = 8192 * l0 + 1024 + 8 * (s0 + 1) by omega],
            by simp only [ht, SymState.toState_getReg, spSymScSub2N.res, RegFile.get, E.eval, BinOp.eval, hv2_6]
               rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega)]; congr 2; omega⟩,
          hregV2.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil spMemScSub2N, hv2_m]⟩

private theorem sp_scan_loop {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_wots_mitm_split_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {l0 w V : Nat} (hl0_2 : 2 ≤ l0) (hl0 : l0 ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 540)
    (htot128 : mitmPref w (w - 2) l0 l0 V (V + 1) < 2 ^ 128) :
    ∀ budget s0 rem : Nat,
      s0 ≤ V →
      mitmPref w (w - 2) l0 l0 V s0 + rem < mitmPref w (w - 2) l0 l0 V (min (s0 + budget) (V + 1)) →
      ∀ s : MachineState, Dp0InMem s tblBase l0 w V →
      s.pc = base + BitVec.ofNat 64 (4 * 52) →
      s.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * l0 + 1024 + 8 * s0) →
      s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * l0 + 1024 + 8 * (V - s0)) →
      s.getReg .x7 = BitVec.ofNat 64 (8192 + 8 * (w - 2)) →
      s.getReg .x10 = BitVec.ofNat 64 l0 →
      s.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (rem / 2 ^ 64) →
      s.getReg .x23 = BitVec.ofNat 64 s0 →
      s.getReg .x30 = BitVec.ofNat 64 (l0 * (l0 - 1) / 2) →
      let b := w - 2
      let res := mitmFindS0 w b l0 l0 V rem s0
      let c0 := mitmCnt0 w b l0 l0 V res.1
      let c1 := mitmCnt1 w b l0 l0 V res.1
      let cL := if res.2 < c0 then 0 else if res.2 - c0 < c1 then 1 else 2
      let rRem := if res.2 < c0 then res.2 else if res.2 - c0 < c1 then res.2 - c0 else res.2 - c0 - c1
      let rCnt := dpAtMost w b l0 (2 - cL) (V - res.1)
      ∃ st cyc : Nat, ∃ t : MachineState,
        st ≤ 47 * budget ∧ cyc ≤ 93 * budget ∧
        Steps image s st cyc t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x24 = BitVec.ofNat 64 cL ∧
        t.getReg .x10 = BitVec.ofNat 64 (rRem % 2 ^ 64) ∧
        t.getReg .x11 = BitVec.ofNat 64 (rRem / 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 rCnt ∧
        RegsPreserved wotsSplitClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro budget
  induction budget with
  | zero =>
    intro s0 rem hs0 hlt
    have hmin : min (s0 + 0) (V + 1) = s0 := by omega
    rw [hmin] at hlt; omega
  | succ budget ih =>
    intro s0 rem hs0 hlt s hdp hpc hx5 hx6 hx7 hx10 hx11 hx12 hx23 hx30
    have hrem128 : rem < 2 ^ 128 := by
      have hm := mitmPref_mono w (w - 2) l0 l0 V (show min (s0 + (budget + 1)) (V + 1) ≤ V + 1 by omega)
      omega
    have hiter := sp_scan_iter hcode htbl8 htblHi hl0_2 hl0 hw2 hw hV hs0 hrem128
      s hdp hpc hx5 hx6 hx7 hx10 hx11 hx12 hx23 hx30
    by_cases hhit : rem < mitmCnt w (w - 2) l0 l0 V s0
    · rw [if_pos hhit] at hiter
      obtain ⟨st, cyc, t, hstLe, hcycLe, hst, htpc, ht23, ⟨ht24, ht10, ht11, ht12⟩, hreg, hmem⟩ := hiter
      have hfind : mitmFindS0 w (w - 2) l0 l0 V rem s0 = (s0, rem) := by
        rw [mitmFindS0, if_pos hs0, if_pos hhit]
      exact ⟨st, cyc, t, by omega, by omega, hst, htpc,
        by simpa only [hfind] using ht23,
        by simpa only [hfind] using ht24,
        by simpa only [hfind] using ht10,
        by simpa only [hfind] using ht11,
        by simpa only [hfind] using ht12,
        hreg, hmem⟩
    · rw [if_neg hhit] at hiter
      obtain ⟨st1, cyc1, u, hst1Le, hcyc1Le, hst1, hupc, hu23, hu11, hu12, huPtr, hreg1, hmem1⟩ := hiter
      have hs1V : s0 + 1 ≤ V := by
        by_contra hgt
        have hs0Eq : s0 = V := by omega
        have hmin : min (s0 + (budget + 1)) (V + 1) = V + 1 := by omega
        rw [hmin, hs0Eq, mitmPref] at hlt; rw [hs0Eq] at hhit; omega
      have hnextLt : mitmPref w (w - 2) l0 l0 V (s0 + 1) + (rem - mitmCnt w (w - 2) l0 l0 V s0) <
          mitmPref w (w - 2) l0 l0 V (min (s0 + 1 + budget) (V + 1)) := by
        rw [mitmPref, show s0 + 1 + budget = s0 + (budget + 1) by omega]
        have hnotLt' : mitmCnt w (w - 2) l0 l0 V s0 ≤ rem := by omega
        omega
      obtain ⟨hu5, hu6⟩ := huPtr hs1V
      obtain ⟨st2, cyc2, t, hst2Le, hcyc2Le, hst2, htpc, ht23, ht24, ht10, ht11, ht12, hreg2, hmem2⟩ :=
        ih (s0 + 1) (rem - mitmCnt w (w - 2) l0 l0 V s0) hs1V hnextLt u
          (fun k hk => ⟨fun i hi => (hmem1 _).trans ((hdp k hk).1 i hi),
                        fun sv hsv => (hmem1 _).trans ((hdp k hk).2 sv hsv)⟩)
          hupc hu5 hu6
          (by rw [hreg1 .x7 (by decide), hx7])
          (by rw [hreg1 .x10 (by decide), hx10])
          hu11 hu12 hu23
          (by rw [hreg1 .x30 (by decide), hx30])
      have hfind : mitmFindS0 w (w - 2) l0 l0 V rem s0 =
          mitmFindS0 w (w - 2) l0 l0 V (rem - mitmCnt w (w - 2) l0 l0 V s0) (s0 + 1) := by
        rw [mitmFindS0, if_pos hs0, if_neg hhit]
      exact ⟨st1 + st2, cyc1 + cyc2, t, by omega, by omega, hst1.trans hst2,
        by rw [htpc, hreg1 .x1 (by decide)],
        by simpa only [hfind] using ht23,
        by simpa only [hfind] using ht24,
        by simpa only [hfind] using ht10,
        by simpa only [hfind] using ht11,
        by simpa only [hfind] using ht12,
        (hreg1.mono (by decide)).trans hreg2 (fun _ h => h) (fun _ h => h),
        fun a => (hmem2 a).trans (hmem1 a)⟩

/-! ### Part 3: Complete `CODE_wots_mitm_split_c2` Specification -/

theorem wots_mitm_split_c2_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_wots_mitm_split_c2)
    {ly rk : Nat} (hly : ly < 4) (hrk : rk < N_HTX ly)
    (s : MachineState) (hro : RodataAt s)
    (hdp : Dp0InMem s (htDp0Base ly) (htHalfL0 ly) (htW ly) (htV ly))
    (hpc  : s.pc = base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (htV ly))
    (hx19 : s.getReg .x19 = htDp0Base ly)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (htHalfL0 ly))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2)) :
    let w := htW ly
    let b := w - 2
    let l0 := htHalfL0 ly
    let V := htV ly
    let res := mitmFindS0 w b l0 l0 V rk 0
    let c0 := mitmCnt0 w b l0 l0 V res.1
    let c1 := mitmCnt1 w b l0 l0 V res.1
    let cL := if res.2 < c0 then 0 else if res.2 - c0 < c1 then 1 else 2
    let rRem := if res.2 < c0 then res.2 else if res.2 - c0 < c1 then res.2 - c0 else res.2 - c0 - c1
    let rCnt := dpAtMost w b l0 (2 - cL) (V - res.1)
    ∃ st cyc : Nat, ∃ t : MachineState,
      st ≤ (if ly = 2 then 3250 else 1350) ∧
      cyc ≤ (if ly = 2 then 6250 else 2550) ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x23 = BitVec.ofNat 64 res.1 ∧
      t.getReg .x24 = BitVec.ofNat 64 cL ∧
      t.getReg .x10 = BitVec.ofNat 64 (rRem % 2 ^ 64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (rRem / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 rCnt ∧
      RegsPreserved wotsSplitClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro w b l0 V res c0 c1 cL rRem rCnt
  -- Unify Shape A (ly ∈ {0,1,3}) and Shape B (ly = 2) at `[15]` (`spBsInit`)
  have runFrom15 : ∀ (ckptBase : Word) (bsK N step : Nat) (u0 : MachineState) (st0 cyc0 : Nat),
      st0 ≤ 9 → cyc0 ≤ 9 →
      Steps image s st0 cyc0 u0 →
      u0.pc = base + BitVec.ofNat 64 (4 * 15) →
      ckptBase.toNat % 8 = 0 → ckptBase.toNat + 16 * N ≤ MEMORY_BYTES →
      N = 2 ^ bsK → N ≤ 16 → step * (N - 1) ≤ V → V + 1 ≤ step * N →
      (htDp0Base ly).toNat % 8 = 0 → (htDp0Base ly).toNat + 12 * 8192 ≤ MEMORY_BYTES →
      2 ≤ l0 → l0 ≤ 11 → 2 ≤ w → w ≤ 65 → V ≤ 540 →
      mitmPref w b l0 l0 V (V + 1) = N_HTX ly →
      mitmPref w b l0 l0 V (V + 1) < 2 ^ 128 →
      (∀ i < N, s.getMem (ckptBase + BitVec.ofNat 64 (16 * i)) = BitVec.ofNat 64 (mitmPref w b l0 l0 V (step * i) % 2 ^ 64) ∧
                s.getMem (ckptBase + BitVec.ofNat 64 (16 * i) + 8#64) = BitVec.ofNat 64 (mitmPref w b l0 l0 V (step * i) / 2 ^ 64)) →
      u0.getReg .x6 = BitVec.ofNat 64 N →
      u0.getReg .x7 = ckptBase →
      u0.getReg .x10 = BitVec.ofNat 64 l0 →
      u0.getReg .x30 = BitVec.ofNat 64 (l0 * (l0 - 1) / 2) →
      u0.getReg .x31 = BitVec.ofNat 64 step →
      RegsPreserved wotsSplitClob s u0 →
      (∀ r ∈ ([.x11, .x12, .x18, .x19, .x20, .x22] : List Reg), u0.getReg r = s.getReg r) →
      (∀ a, u0.getMem a = s.getMem a) →
      ∃ st cyc : Nat, ∃ t : MachineState,
        st ≤ 33 + 13 * bsK + 47 * step ∧ cyc ≤ 40 + 15 * bsK + 93 * step ∧
        Steps image s st cyc t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x24 = BitVec.ofNat 64 cL ∧
        t.getReg .x10 = BitVec.ofNat 64 (rRem % 2 ^ 64) ∧
        t.getReg .x11 = BitVec.ofNat 64 (rRem / 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 rCnt ∧
        RegsPreserved wotsSplitClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro ckptBase bsK N step u0 st0 cyc0 hst0 hcyc0 hstU0 hu0pc hBase8 hBaseHi hNPow hN16 hStepLo hStepHi
      hdp8 hdpHi hl0_2 hl0_11 hw2 hw65 hV540 hTotEq hTot128 hCkpt hu0_6 hu0_7 hu0_10 hu0_30 hu0_31 hregU0 hkeepU0 hmemU0
    have hrkPref : rk < mitmPref w b l0 l0 V (V + 1) := by omega
    have hrk128 : rk < 2 ^ 128 := by omega
    -- `[15..16]` bsInit
    have hsubBI : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) spBsInit := by
      simpa [spBsInit] using CodeAt.sub hcode 15 2 (by decide)
    have hstBI := symRun_reloc spSymBsInit spIndepBsInit hsubBI u0 hu0pc
      (by simp [Result.obligs, spSymBsInit.res, Oblig.all])
    set u1 := spSymBsInit.res.st.toState u0 _ with hu1
    have hregBI : RegsPreserved [.x5, .x13] u0 u1 := SymState.regsPreserved (by decide) u0 _
    have hmemU1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemBsInit, hmemU0]
    -- `[17..31]` binary search
    obtain ⟨lo, stB, cycB, u2, hloLt, hloLe, hloNext, hstBLe, hcycBLe, hstB, hu2pc, hu2_5, hregB, hmemU2⟩ :=
      sp_bs_loop hcode hBase8 hBaseHi hN16 (fun i => mitmPref w b l0 l0 V (step * i))
        (fun i hi => lt_of_le_of_lt (mitmPref_mono w b l0 l0 V (by
          have : i ≤ N - 1 := by omega
          have : step * i ≤ step * (N - 1) := Nat.mul_le_mul_left step this
          omega)) hTot128)
        s hCkpt hrk128 bsK 0 N (by omega) le_rfl
        (by simp [mitmPref]) (fun h => by omega) u1 hmemU1
        (by simp only [hu1, SymState.toState_pc, spSymBsInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu1, SymState.toState_getReg, spSymBsInit.res, RegFile.get, E.eval])
        (by rw [hregBI .x6 (by decide), hu0_6])
        (by rw [hregBI .x7 (by decide), hu0_7])
        (by rw [hregBI .x11 (by decide), hkeepU0 .x11 (by decide), hx11])
        (by rw [hregBI .x12 (by decide), hkeepU0 .x12 (by decide), hx12])
        (by simp only [hu1, SymState.toState_getReg, spSymBsInit.res, RegFile.get, E.eval])
    -- `[32..39]` subtract `CKPT[lo]` from `(x11, x12)`
    have hloShl := bv_shl4 lo (by omega)
    have hloVal := ckpt_addr_valid ckptBase N hBase8 hBaseHi lo hloLt
    have hsubSub : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) spBsSub := by
      simpa [spBsSub] using CodeAt.sub hcode 32 8 (by decide)
    have hstSub := symRun_reloc spSymBsSub spIndepBsSub hsubSub u2 hu2pc (by
      simp only [Result.obligs, spSymBsSub.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
        hu2_5, hregB .x7 (by decide), hregBI .x7 (by decide), hu0_7, hloShl, BitVec.add_zero]
      exact ⟨hloVal.2, hloVal.1⟩)
    set u3 := spSymBsSub.res.st.toState u2 _ with hu3
    have hregSub : RegsPreserved [.x11, .x12, .x14, .x15, .x28, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemU3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemBsSub, hmemU2]
    set s0Start := step * lo
    have hs0StartLe : s0Start ≤ V := by
      have : lo ≤ N - 1 := by omega
      have : step * lo ≤ step * (N - 1) := Nat.mul_le_mul_left step this
      omega
    have hsubLo := u128_sub_lo_hi hloLe hrk128
    have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 ((rk - mitmPref w b l0 l0 V s0Start) % 2 ^ 64) := by
      simp only [hu3, SymState.toState_getReg, spSymBsSub.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        hu2_5, hregB .x7 (by decide), hregB .x11 (by decide), hregBI .x7 (by decide), hregBI .x11 (by decide),
        hu0_7, hkeepU0 .x11 (by decide), hx11, hloShl, BitVec.add_zero, hmemU2, (hCkpt lo hloLt).1]
      exact hsubLo.1
    have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 ((rk - mitmPref w b l0 l0 V s0Start) / 2 ^ 64) := by
      simp only [hu3, SymState.toState_getReg, spSymBsSub.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
        hu2_5, hregB .x7 (by decide), hregB .x11 (by decide), hregB .x12 (by decide),
        hregBI .x7 (by decide), hregBI .x11 (by decide), hregBI .x12 (by decide),
        hu0_7, hkeepU0 .x11 (by decide), hkeepU0 .x12 (by decide), hx11, hx12, hloShl, BitVec.add_zero,
        hmemU2, (hCkpt lo hloLt).1, (hCkpt lo hloLt).2]
      exact hsubLo.2
    -- `[40..51]` scanInit
    have hsubSI : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) spScInit := by
      simpa [spScInit] using CodeAt.sub hcode 40 12 (by decide)
    have hstSI := symRun_reloc spSymScInit spIndepScInit hsubSI u3
      (by simp only [hu3, SymState.toState_pc, spSymBsSub.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [Result.obligs, spSymScInit.res, Oblig.all])
    set u4 := spSymScInit.res.st.toState u3 _ with hu4
    have hregSI : RegsPreserved [.x5, .x6, .x7, .x23, .x28] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemU4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil spMemScInit, hmemU3]
    have hmulS0 : BitVec.ofNat 64 lo * BitVec.ofNat 64 step = BitVec.ofNat 64 s0Start := by
      rw [bv_ofNat_mul, Nat.mul_comm]
    have hl0Shl := bv_shl13 l0 (by omega)
    have hs0Shl := bv_shl3 s0Start (by omega)
    have hs1Shl := bv_shl3 (V - s0Start) (by omega)
    have hbShl := bv_shl3 b (by omega)
    have hu3_18 : u3.getReg .x18 = BitVec.ofNat 64 V := by
      rw [hregSub .x18 (by decide), hregB .x18 (by decide), hregBI .x18 (by decide), hkeepU0 .x18 (by decide), hx18]
    have hu3_19 : u3.getReg .x19 = htDp0Base ly := by
      rw [hregSub .x19 (by decide), hregB .x19 (by decide), hregBI .x19 (by decide), hkeepU0 .x19 (by decide), hx19]
    have hu3_20 : u3.getReg .x20 = BitVec.ofNat 64 l0 := by
      rw [hregSub .x20 (by decide), hregB .x20 (by decide), hregBI .x20 (by decide), hkeepU0 .x20 (by decide), hx20]
    have hu3_22 : u3.getReg .x22 = BitVec.ofNat 64 b := by
      rw [hregSub .x22 (by decide), hregB .x22 (by decide), hregBI .x22 (by decide), hkeepU0 .x22 (by decide), hx22]
    have hu3_31 : u3.getReg .x31 = BitVec.ofNat 64 step := by
      rw [hregSub .x31 (by decide), hregB .x31 (by decide), hregBI .x31 (by decide), hu0_31]
    have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 lo := by rw [hregSub .x5 (by decide), hu2_5]
    have hltBound : mitmPref w b l0 l0 V s0Start + (rk - mitmPref w b l0 l0 V s0Start) <
        mitmPref w b l0 l0 V (min (s0Start + step) (V + 1)) := by
      rw [Nat.add_sub_of_le hloLe]
      by_cases hlast : lo + 1 < N
      · have h1 := hloNext hlast
        have hstepEq : step * (lo + 1) = s0Start + step := by dsimp only [s0Start]; ring
        have hleV : s0Start + step ≤ V + 1 := by
          have : lo + 1 ≤ N - 1 := by omega
          have : step * (lo + 1) ≤ step * (N - 1) := Nat.mul_le_mul_left step this
          omega
        rw [min_eq_left hleV, ← hstepEq]; exact h1
      · have hgeV : V + 1 ≤ s0Start + step := by
          have : lo + 1 = N := by omega
          have : step * N = s0Start + step := by dsimp only [s0Start]; rw [← this]; ring
          omega
        rw [min_eq_right hgeV]; exact hrkPref
    -- `[52..113]` linear scan (at most `step` iters!)
    obtain ⟨stS, cycS, t, hstSLe, hcycSLe, hstS, htpc, ht23, ht24, ht10, ht11, ht12, hregS, hmemT⟩ :=
      sp_scan_loop hcode hdp8 hdpHi hl0_2 hl0_11 hw2 hw65 hV540 hTot128 step s0Start
        (rk - mitmPref w b l0 l0 V s0Start) hs0StartLe hltBound u4
        (fun k hk => ⟨fun i hi => (hmemU4 _).trans ((hdp k hk).1 i hi),
                      fun sv hsv => (hmemU4 _).trans ((hdp k hk).2 sv hsv)⟩)
        (by simp only [hu4, SymState.toState_pc, spSymScInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu4, SymState.toState_getReg, spSymScInit.res, RegFile.get, E.eval, BinOp.eval,
              hu3_5, hu3_19, hu3_20, hu3_31, hmulS0, hl0Shl, hs0Shl]
            rw [BitVec.add_assoc, BitVec.add_assoc, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl,
              bv_ofNat_add, bv_ofNat_add]; congr 2; omega)
        (by simp only [hu4, SymState.toState_getReg, spSymScInit.res, RegFile.get, E.eval, BinOp.eval,
              hu3_5, hu3_18, hu3_19, hu3_20, hu3_31, hmulS0, hl0Shl, bv_ofNat_sub hs0StartLe (by omega), hs1Shl]
            rw [BitVec.add_assoc, BitVec.add_assoc, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl,
              bv_ofNat_add, bv_ofNat_add]; congr 2; omega)
        (by simp only [hu4, SymState.toState_getReg, spSymScInit.res, RegFile.get, E.eval, BinOp.eval,
              hu3_22, hbShl]
            rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add]; congr 1; omega)
        (by rw [hregSI .x10 (by decide), hregSub .x10 (by decide), hregB .x10 (by decide), hregBI .x10 (by decide), hu0_10])
        (by rw [hregSI .x11 (by decide), hu3_11])
        (by rw [hregSI .x12 (by decide), hu3_12])
        (by simp only [hu4, SymState.toState_getReg, spSymScInit.res, RegFile.get, E.eval, BinOp.eval, hu3_5, hu3_31, hmulS0])
        (by rw [hregSI .x30 (by decide), hregSub .x30 (by decide), hregB .x30 (by decide), hregBI .x30 (by decide), hu0_30])
    have hshift : res = mitmFindS0 w b l0 l0 V (rk - mitmPref w b l0 l0 V s0Start) s0Start :=
      mitmFindS0_shift w b l0 l0 V s0Start rk (by omega) hloLe hrkPref
    have hreg04 : RegsPreserved wotsSplitClob s u4 :=
      (((hregU0.trans (hregBI.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregB.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregSub.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregSI.mono (by decide)) (fun _ h => h) (fun _ h => h)
    exact ⟨_, _, t,
      by dsimp only [spSymBsInit.res, spSymBsSub.res, spSymScInit.res]; omega,
      by dsimp only [spSymBsInit.res, spSymBsSub.res, spSymScInit.res]; omega,
      ((((hstU0.trans hstBI).trans hstB).trans hstSub).trans hstSI).trans hstS,
      by rw [htpc, hreg04 .x1 (by decide)],
      by rw [hshift]; exact ht23,
      by simp only [cL, c0, c1, hshift]; exact ht24,
      by simp only [rRem, c0, c1, hshift]; exact ht10,
      by simp only [rRem, c0, c1, hshift]; exact ht11,
      by simp only [rCnt, cL, c0, c1, hshift]; exact ht12,
      hreg04.trans hregS (fun _ h => h) (fun _ h => h),
      fun a => (hmemT a).trans (hmemU4 a)⟩
  -- Dispatch `[0..14]` by `ly = 2` vs `ly ∈ {0, 1, 3}`
  have hsubSel : CodeAt image (base + BitVec.ofNat 64 (4 * 0)) spSelB := by
    simpa [spSelB, sliceCode] using CodeAt.sub hcode 0 2 (by decide)
  have hstSel := symRun_reloc spSymSelB spIndepSelB hsubSel s (by simpa using hpc)
    (by simp [Result.obligs, spSymSelB.res, Oblig.all])
  set p0 := spSymSelB.res.st.toState s _ with hp0
  have hregSel : RegsPreserved [.x5] s p0 := SymState.regsPreserved (by decide) s _
  have hmemP0 : ∀ a, p0.getMem a = s.getMem a := SymState.memEq_of_nil spMemSelB s _
  by_cases hly2 : ly = 2
  · subst hly2
    have hp0pc : p0.pc = base + BitVec.ofNat 64 (4 * 9) := by
      simp only [hp0, SymState.toState_pc, spSymSelB.res, E.eval, CmpOp.eval, hx10,
        show (BitVec.ofNat 64 2 == 2#64) = true from by decide, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubIB : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) spInitB := by
      simpa [spInitB] using CodeAt.sub hcode 9 6 (by decide)
    have hstIB := symRun_reloc spSymInitB spIndepInitB hsubIB p0 hp0pc
      (by simp [Result.obligs, spSymInitB.res, Oblig.all])
    set u0 := spSymInitB.res.st.toState p0 _ with hu0
    have hregIB : RegsPreserved [.x6, .x7, .x10, .x30, .x31] p0 u0 := SymState.regsPreserved (by decide) p0 _
    obtain ⟨st, cyc, t, hstLe, hcycLe, hst, htpc, ht23, ht24, ht10, ht11, ht12, hreg, hmem⟩ :=
      runFrom15 (DATA_BASE + 0x9a8#64) 3 8 66 u0 _ _
        (by dsimp only [spSymSelB.res, spSymInitB.res]; omega)
        (by dsimp only [spSymSelB.res, spSymInitB.res]; omega)
        (hstSel.trans hstIB)
        (by simp only [hu0, SymState.toState_pc, spSymInitB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        mitmPref_B_528 (mitmPref_lt_2p128_B 528 (by decide))
        (fun i hi => RodataAt.getCkptB hro i hi)
        (by simp only [hu0, SymState.toState_getReg, spSymInitB.res, RegFile.get, E.eval])
        (by simp only [hu0, SymState.toState_getReg, spSymInitB.res, RegFile.get, E.eval, BinOp.eval]; decide)
        (by simp only [hu0, SymState.toState_getReg, spSymInitB.res, RegFile.get, E.eval]; decide)
        (by simp only [hu0, SymState.toState_getReg, spSymInitB.res, RegFile.get, E.eval]; decide)
        (by simp only [hu0, SymState.toState_getReg, spSymInitB.res, RegFile.get, E.eval])
        ((hregSel.mono (by decide)).trans (hregIB.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun r hr => by
          rw [hregIB r (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hr; rcases hm with rfl | rfl | rfl | rfl | rfl <;> rcases hr with h | h | h | h | h | h <;> cases h),
              hregSel r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; simp at hr)])
        (fun a => by rw [SymState.memEq_of_nil spMemInitB, hmemP0])
    exact ⟨st, cyc, t, by simp; omega, by simp; omega, hst, htpc, ht23, ht24, ht10, ht11, ht12, hreg, hmem⟩
  · have hlyA : ly = 0 ∨ ly = 1 ∨ ly = 3 := by omega
    have hne2 : (BitVec.ofNat 64 ly == 2#64) = false := by
      rcases hlyA with rfl | rfl | rfl <;> decide
    have hp0pc : p0.pc = base + BitVec.ofNat 64 (4 * 2) := by
      simp only [hp0, SymState.toState_pc, spSymSelB.res, E.eval, CmpOp.eval, hx10, hne2,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubIA : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) spInitA := by
      simpa [spInitA] using CodeAt.sub hcode 2 7 (by decide)
    have hstIA := symRun_reloc spSymInitA spIndepInitA hsubIA p0 hp0pc
      (by simp [Result.obligs, spSymInitA.res, Oblig.all])
    set u0 := spSymInitA.res.st.toState p0 _ with hu0
    have hregIA : RegsPreserved [.x6, .x7, .x10, .x30, .x31] p0 u0 := SymState.regsPreserved (by decide) p0 _
    have hwA : w = 43 := by rcases hlyA with rfl | rfl | rfl <;> rfl
    have hbA : b = 41 := by omega
    have hl0A : l0 = 11 := by rcases hlyA with rfl | rfl | rfl <;> rfl
    have hVA : V = 404 := by rcases hlyA with rfl | rfl | rfl <;> rfl
    have hdpA : htDp0Base ly = ADDR_DP0_A := by rcases hlyA with rfl | rfl | rfl <;> rfl
    have hNA : N_HTX ly = N_HTX 0 := by rcases hlyA with rfl | rfl | rfl <;> rfl
    obtain ⟨st, cyc, t, hstLe, hcycLe, hst, htpc, ht23, ht24, ht10, ht11, ht12, hreg, hmem⟩ :=
      runFrom15 (DATA_BASE + 0x5e0#64) 4 16 26 u0 _ _
        (by dsimp only [spSymSelB.res, spSymInitA.res]; omega)
        (by dsimp only [spSymSelB.res, spSymInitA.res]; omega)
        (hstSel.trans hstIA)
        (by simp only [hu0, SymState.toState_pc, spSymInitA.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by decide) (by decide) (by decide) (by decide) (by rw [hVA]; decide) (by rw [hVA]; decide)
        (by rw [hdpA]; decide) (by rw [hdpA]; decide)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hwA, hbA, hl0A, hVA, hNA]; exact mitmPref_A_405)
        (by rw [hwA, hbA, hl0A, hVA]; exact mitmPref_lt_2p128_A 405 (by decide))
        (fun i hi => by rw [hwA, hbA, hl0A, hVA]; exact RodataAt.getCkptA hro i hi)
        (by simp only [hu0, SymState.toState_getReg, spSymInitA.res, RegFile.get, E.eval])
        (by simp only [hu0, SymState.toState_getReg, spSymInitA.res, RegFile.get, E.eval, BinOp.eval]; decide)
        (by rw [hl0A]; simp only [hu0, SymState.toState_getReg, spSymInitA.res, RegFile.get, E.eval])
        (by rw [hl0A]; simp only [hu0, SymState.toState_getReg, spSymInitA.res, RegFile.get, E.eval])
        (by simp only [hu0, SymState.toState_getReg, spSymInitA.res, RegFile.get, E.eval])
        ((hregSel.mono (by decide)).trans (hregIA.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun r hr => by
          rw [hregIA r (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hr; rcases hm with rfl | rfl | rfl | rfl | rfl <;> rcases hr with h | h | h | h | h | h <;> cases h),
              hregSel r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; simp at hr)])
        (fun a => by rw [SymState.memEq_of_nil spMemInitA, hmemP0])
    exact ⟨st, cyc, t, by simp [hly2]; omega, by simp [hly2]; omega, hst, htpc, ht23, ht24, ht10, ht11, ht12, hreg, hmem⟩

end ShrincsGolfCandidate.M167_2832.Machine.WotsC2Split
