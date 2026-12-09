import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath

/-!
# `M167_2832` WOTS+C MitM Split Math & Shape A Binary Search (`SgWotsSplitBsearch.lean`)

Proves MitM split properties (`C = [2, 2, 1, 2]`), 128-bit comparison/subtraction helpers,
and the Shape A (`ly ∈ {0, 1, 3}`) binary search + `cL ∈ {0, 1, 2}` dispatch
(`CODE_SG_unrank_wots_mitm[27]` → `CODE_SG_uwm_shape_a_c2`, 80 insns at `0x37e8`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsSplitBsearch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: MitM Split Specification & 128-Bit Comparison/Subtraction Helpers -/

/-- Unique characterization of `WotsCode.mitmFindS0` from a prefix interval. -/
theorem mitmFindS0_eq_of_interval (w b l0 l1 maxC V r s0 : Nat) (hs0 : s0 ≤ V)
    (hlo : mitmPref w b l0 l1 maxC V s0 ≤ r) (hhi : r < mitmPref w b l0 l1 maxC V (s0 + 1)) :
    mitmFindS0 w b l0 l1 maxC V r 0 = (s0, r - mitmPref w b l0 l1 maxC V s0) := by
  suffices h : ∀ d k, k + d = s0 →
      mitmFindS0 w b l0 l1 maxC V (r - mitmPref w b l0 l1 maxC V k) k =
        (s0, r - mitmPref w b l0 l1 maxC V s0) by
    simpa [mitmPref] using h s0 0 (Nat.zero_add s0)
  intro d; induction d with
  | zero =>
    intro k hk; have hks : k = s0 := by omega
    subst hks; rw [mitmFindS0, if_pos hs0, if_pos (by rw [mitmPref] at hhi; omega)]
  | succ d' ih =>
    intro k hk
    have hks : k + 1 ≤ s0 := by omega
    have hpk1 : mitmPref w b l0 l1 maxC V (k + 1) ≤ r :=
      le_trans (mitmPref_mono w b l0 l1 maxC V hks) hlo
    rw [mitmFindS0, if_pos (by omega), if_neg (by rw [mitmPref] at hpk1; omega)]
    rw [show r - mitmPref w b l0 l1 maxC V k - mitmCnt w b l0 l1 maxC V k =
        r - mitmPref w b l0 l1 maxC V (k + 1) by rw [mitmPref]; omega]
    exact ih (k + 1) (by omega)

/-- Exact MitM split `(s0, c0, rem, rCnt)` matching `WotsCode.unrankMitm` for `maxC ∈ {1, 2}`. -/
def mitmSplit (ly rank : Nat) : Nat × Nat × Nat × Nat :=
  let w := htW ly; let b := w - 2; let l0 := htHalfL0 ly; let l1 := htHalfL1 ly
  let maxC := htC ly; let V := htV ly
  let p := mitmFindS0 w b l0 l1 maxC V rank 0
  let cnt0 := mitmCnt0 w b l0 l1 maxC V p.1
  if p.2 < cnt0 then (p.1, 0, p.2, dpAtMost w b l1 maxC (V - p.1))
  else
    let rem1 := p.2 - cnt0
    let cnt1 := mitmCnt1 w b l0 l1 maxC V p.1
    if rem1 < cnt1 then (p.1, 1, rem1, dpAtMost w b l1 (maxC - 1) (V - p.1))
    else (p.1, 2, rem1 - cnt1, dpAtMost w b l1 (maxC - 2) (V - p.1))

theorem mitmSplit_from_cumA {ly rank s0 : Nat} (hly : ly < 4) (hne2 : ly ≠ 2)
    (hs0 : s0 < 399) (hle : cumAVal s0 ≤ rank) (hlt : rank < cumAVal (s0 + 1)) :
    let rem := rank - cumAVal s0
    let cnt0 := mitmCnt0 43 41 11 11 2 398 s0
    let cnt1 := mitmCnt1 43 41 11 11 2 398 s0
    mitmSplit ly rank =
      if rem < cnt0 then (s0, 0, rem, dpAtMost 43 41 11 2 (398 - s0))
      else if rem - cnt0 < cnt1 then (s0, 1, rem - cnt0, dpAtMost 43 41 11 1 (398 - s0))
      else (s0, 2, rem - cnt0 - cnt1, dpAtMost 43 41 11 0 (398 - s0)) := by
  have hsh : htW ly = 43 ∧ htHalfL0 ly = 11 ∧ htHalfL1 ly = 11 ∧ htC ly = 2 ∧ htV ly = 398 := by
    rcases ly with _ | _ | _ | _ | k <;> simp_all [htW, htHalfL0, htHalfL1, htC, htV]
  rcases hsh with ⟨hw, hl0, hl1, hC, hV⟩
  unfold mitmSplit; simp only [hw, hl0, hl1, hC, hV, show 43 - 2 = 41 from rfl]
  have hfind := mitmFindS0_eq_of_interval 43 41 11 11 2 398 rank s0 (by omega) hle hlt
  rw [hfind]; rfl

theorem mitmSplit_from_sb {rank s0 c0 rem : Nat} (hs0 : s0 ≤ 516) (hc0 : c0 ≤ 1)
    (hrem_eq : mitmPref 66 64 9 11 1 516 s0 + (if c0 = 0 then 0 else mitmCnt0 66 64 9 11 1 516 s0) + rem = rank)
    (hrem_lt : rem < if c0 = 0 then mitmCnt0 66 64 9 11 1 516 s0 else mitmCnt1 66 64 9 11 1 516 s0) :
    mitmSplit 2 rank = (s0, c0, rem, dpAtMost 66 64 11 (1 - c0) (516 - s0)) := by
  unfold mitmSplit; simp only [htW, htHalfL0, htHalfL1, htC, htV, show 66 - 2 = 64 from rfl]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0 with rfl | rfl
  · simp only [↓reduceIte, Nat.add_zero] at hrem_eq hrem_lt
    have hhi : rank < mitmPref 66 64 9 11 1 516 (s0 + 1) := by rw [mitmPref, mitmCnt]; omega
    have hfind := mitmFindS0_eq_of_interval 66 64 9 11 1 516 rank s0 hs0 (by omega) hhi
    rw [hfind]; dsimp only
    rw [if_pos (by omega)]; simp [show rank - mitmPref 66 64 9 11 1 516 s0 = rem by omega]
  · simp only [Nat.one_ne_zero, ↓reduceIte] at hrem_eq hrem_lt
    have hhi : rank < mitmPref 66 64 9 11 1 516 (s0 + 1) := by rw [mitmPref, mitmCnt]; omega
    have hfind := mitmFindS0_eq_of_interval 66 64 9 11 1 516 rank s0 hs0 (by omega) hhi
    rw [hfind]; dsimp only
    rw [if_neg (by omega), if_pos (by omega)]
    simp only [Nat.sub_self, show rank - mitmPref 66 64 9 11 1 516 s0 - mitmCnt0 66 64 9 11 1 516 s0 = rem by omega]

theorem mitmSplit_props (ly rank : Nat) (hly : ly < 4) (hrk : rank < N_HTX ly) :
    let sp := mitmSplit ly rank
    let s0 := sp.1; let c0 := sp.2.1; let rem := sp.2.2.1; let rCnt := sp.2.2.2
    s0 ≤ htV ly ∧ c0 ≤ htC ly ∧ rem < 2 ^ 128 ∧ 0 < rCnt ∧ rCnt < 2 ^ 63 ∧
    rem / rCnt < dpCnt (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 ∧
    rem % rCnt < dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - c0) (htV ly - s0) ∧
    unrankMitm (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) rank =
      unrankExact (htW ly) (htW ly - 2) (htHalfL0 ly) c0 s0 (rem / rCnt) ++
      unrankAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - c0) (htV ly - s0) (rem % rCnt) := by
  have hrk' : rank < mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) (htV ly + 1) := by
    rw [mitmPref_total ly]; exact hrk
  have hw2 : 2 ≤ htW ly := htW_ge_2 ly
  have hw66 : htW ly ≤ 66 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htW]
  have hl1 : htHalfL1 ly ≤ 11 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL1]
  have hCpos : 1 ≤ htC ly := htC_pos ly
  have hspec : let p := mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) rank 0
      p.1 ≤ htV ly ∧ p.2 < mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 ∧
      mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 + p.2 = rank := by
    suffices h : ∀ d s0 r, s0 + d = htV ly + 1 →
        mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) s0 + r <
          mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) (htV ly + 1) →
        let p := mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) r s0
        p.1 ≤ htV ly ∧ p.2 < mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 ∧
        mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 + p.2 =
          mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) s0 + r by
      simpa [mitmPref] using h (htV ly + 1) 0 rank (Nat.zero_add _) (by simpa [mitmPref] using hrk')
    intro d; induction d with
    | zero => intro s0 r hs0 hr; have : s0 = htV ly + 1 := by omega
              subst this; omega
    | succ d' ih =>
      intro s0 r hs0 hr
      rw [mitmFindS0, if_pos (by omega)]
      by_cases hlt : r < mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) s0
      · rw [if_pos hlt]; exact ⟨by omega, hlt, rfl⟩
      · rw [if_neg hlt]
        have hstep := ih (s0 + 1) (r - mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) s0)
          (by omega) (by rw [mitmPref]; omega)
        rw [mitmPref] at hstep; exact ⟨hstep.1, hstep.2.1, by omega⟩
  dsimp only [mitmSplit, unrankMitm]
  set p := mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) rank 0
  dsimp only at hspec
  have hp2_lt : p.2 < 2 ^ 128 := by
    have := hspec.2.2; have h128 : rank < 2 ^ 128 := lt_trans hrk (nhtx_lt_pow128 ly); omega
  by_cases hlt0 : p.2 < mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1
  · rw [if_pos hlt0, if_pos hlt0]; dsimp only
    have hpos : 0 < dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly) (htV ly - p.1) := by
      by_contra h0; push Not at h0
      have : dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly) (htV ly - p.1) = 0 := by omega
      unfold mitmCnt0 at hlt0; rw [this, mul_zero] at hlt0; omega
    exact ⟨hspec.1, Nat.zero_le _, hp2_lt, hpos, dpAtMost_lt_pow63 hw2 hw66 hl1,
      (Nat.div_lt_iff_lt_mul hpos).mpr hlt0, Nat.mod_lt _ hpos, rfl⟩
  · rw [if_neg hlt0, if_neg hlt0]
    by_cases hlt1 : p.2 - mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 <
        mitmCnt1 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1
    · rw [if_pos hlt1, if_pos hlt1]; dsimp only
      have hlt1' : p.2 - mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 <
          dpCnt (htW ly) (htW ly - 2) (htHalfL0 ly) 1 p.1 *
            dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - 1) (htV ly - p.1) := by
        simpa [mitmCnt1, hCpos] using hlt1
      have hpos : 0 < dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - 1) (htV ly - p.1) := by
        by_contra h0; push Not at h0
        have : dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - 1) (htV ly - p.1) = 0 := by omega
        rw [this, mul_zero] at hlt1'; omega
      exact ⟨hspec.1, hCpos, by omega, hpos, dpAtMost_lt_pow63 hw2 hw66 hl1,
        (Nat.div_lt_iff_lt_mul hpos).mpr hlt1', Nat.mod_lt _ hpos, rfl⟩
    · rw [if_neg hlt1, if_neg hlt1]; dsimp only
      have hrem2 : p.2 - mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 -
          mitmCnt1 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 <
          mitmCnt2 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 := by
        have := hspec.2.1; unfold mitmCnt at this; omega
      have hC2 : 2 ≤ htC ly := by
        by_contra hlt2; unfold mitmCnt2 at hrem2; rw [if_neg hlt2] at hrem2; omega
      have hrem2' : p.2 - mitmCnt0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 -
          mitmCnt1 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htC ly) (htV ly) p.1 <
          dpCnt (htW ly) (htW ly - 2) (htHalfL0 ly) 2 p.1 *
            dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - 2) (htV ly - p.1) := by
        simpa [mitmCnt2, hC2] using hrem2
      have hpos : 0 < dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - 2) (htV ly - p.1) := by
        by_contra h0; push Not at h0
        have : dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (htC ly - 2) (htV ly - p.1) = 0 := by omega
        rw [this, mul_zero] at hrem2'; omega
      exact ⟨hspec.1, hC2, by omega, hpos, dpAtMost_lt_pow63 hw2 hw66 hl1,
        (Nat.div_lt_iff_lt_mul hpos).mpr hrem2', Nat.mod_lt _ hpos, rfl⟩

/-- Exact 128-bit unsigned subtraction `(r_lo, r_hi) - (c_lo, c_hi)` matching `sltu/sub/sub/sub`. -/
theorem u128_sub_words {r c : Nat} (hcr : c ≤ r) (hr : r < 2 ^ 128) :
    let rLo := BitVec.ofNat 64 r
    let rHi := BitVec.ofNat 64 (r / 2 ^ 64)
    let cLo := BitVec.ofNat 64 c
    let cHi := BitVec.ofNat 64 (c / 2 ^ 64)
    let borrow := if BitVec.ult rLo cLo then (1#64 : Word) else 0#64
    rLo - cLo = BitVec.ofNat 64 (r - c) ∧
    rHi - cHi - borrow = BitVec.ofNat 64 ((r - c) / 2 ^ 64) := by
  dsimp only
  have h1 : BitVec.ofNat 64 r - BitVec.ofNat 64 c = BitVec.ofNat 64 (r - c) := by
    have hsum : BitVec.ofNat 64 (r - c) + BitVec.ofNat 64 c = BitVec.ofNat 64 r := by
      rw [bv_ofNat_add]; congr 1; omega
    rw [← hsum]; abel
  refine ⟨h1, ?_⟩
  have hrc : r / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hr)
  have hcc : c / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; omega)
  have hsubc : (r - c) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; omega)
  have hr_eq := Nat.div_add_mod r (2 ^ 64)
  have hc_eq := Nat.div_add_mod c (2 ^ 64)
  have hrc_eq := Nat.div_add_mod (r - c) (2 ^ 64)
  have hrm := Nat.mod_lt r (by decide : 0 < 2 ^ 64)
  have hcm := Nat.mod_lt c (by decide : 0 < 2 ^ 64)
  have hult : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 c) = true ↔ r % 2 ^ 64 < c % 2 ^ 64 := by
    rw [bv_ult_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  by_cases hlt : r % 2 ^ 64 < c % 2 ^ 64
  · rw [if_pos (hult.mpr hlt)]
    have hdiv : (r - c) / 2 ^ 64 + c / 2 ^ 64 + 1 = r / 2 ^ 64 := by omega
    have hsum : BitVec.ofNat 64 ((r - c) / 2 ^ 64) + BitVec.ofNat 64 (c / 2 ^ 64) + 1#64 =
        BitVec.ofNat 64 (r / 2 ^ 64) := by
      rw [bv_ofNat_add, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, hdiv]
    rw [← hsum]; abel
  · rw [if_neg (mt hult.mp hlt), BitVec.sub_zero]
    have hdiv : (r - c) / 2 ^ 64 + c / 2 ^ 64 = r / 2 ^ 64 := by omega
    have hsum : BitVec.ofNat 64 ((r - c) / 2 ^ 64) + BitVec.ofNat 64 (c / 2 ^ 64) =
        BitVec.ofNat 64 (r / 2 ^ 64) := by rw [bv_ofNat_add, hdiv]
    rw [← hsum]; abel

theorem u128_lt_hi_lo {r c : Nat} (_hr : r < 2 ^ 128) (_hc : c < 2 ^ 128) :
    r < c ↔ r / 2 ^ 64 < c / 2 ^ 64 ∨ (r / 2 ^ 64 = c / 2 ^ 64 ∧ r % 2 ^ 64 < c % 2 ^ 64) := by
  have h1 := Nat.div_add_mod r (2 ^ 64); have h2 := Nat.div_add_mod c (2 ^ 64)
  have hm1 := Nat.mod_lt r (by decide : 0 < 2 ^ 64); have hm2 := Nat.mod_lt c (by decide : 0 < 2 ^ 64)
  omega

/-! ### Section 2: Basic Blocks for Shape A Binary Search & `cL` Dispatch (`CODE_SG_uwm_shape_a_c2`) -/

private def uwmBsInit  : List (BitVec 32) := CODE_SG_uwm_shape_a_c2.take 3
private def uwmBsChk   : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 3).take 3
private def uwmBsCmp0  : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 6).take 7
private def uwmBsCmp1  : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 13).take 1
private def uwmBsCmp2  : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 14).take 1
private def uwmBsLo    : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 15).take 2
private def uwmBsHi    : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 17).take 2
private def uwmBsRem   : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 19).take 9
private def uwmBsLd0   : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 28).take 9
private def uwmBsLd1   : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 37).take 10
private def uwmBsLd2   : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 47).take 7
private def uwmBsC0p   : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 54).take 3
private def uwmBsC0a   : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 57).take 1
private def uwmBsC0b   : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 58).take 1
private def uwmBsSub0  : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 59).take 7
private def uwmBsC1a   : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 66).take 1
private def uwmBsC1b   : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 67).take 1
private def uwmBsSub1  : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 68).take 7
private def uwmBsHit0  : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 75).take 2
private def uwmBsHit1  : List (BitVec 32) := (CODE_SG_uwm_shape_a_c2.drop 77).take 3

shrincs_block uwmBsInitSym := symRun {} uwmBsInit 0x1000#64 6
shrincs_block uwmBsChkSym  := symRun {} uwmBsChk  0x1000#64 6
shrincs_block uwmBsCmp0Sym := symRun {} uwmBsCmp0 0x1000#64 12
shrincs_block uwmBsCmp1Sym := symRun {} uwmBsCmp1 0x1000#64 4
shrincs_block uwmBsCmp2Sym := symRun {} uwmBsCmp2 0x1000#64 4
shrincs_block uwmBsLoSym   := symRun {} uwmBsLo   0x1000#64 5
shrincs_block uwmBsHiSym   := symRun {} uwmBsHi   0x1000#64 5
shrincs_block uwmBsRemSym  := symRun {} uwmBsRem  0x1000#64 14
shrincs_block uwmBsLd0Sym  := symRun {} uwmBsLd0  0x1000#64 14
shrincs_block uwmBsLd1Sym  := symRun {} uwmBsLd1  0x1000#64 15
shrincs_block uwmBsLd2Sym  := symRun {} uwmBsLd2  0x1000#64 12
shrincs_block uwmBsC0pSym  := symRun {} uwmBsC0p  0x1000#64 6
shrincs_block uwmBsC0aSym  := symRun {} uwmBsC0a  0x1000#64 4
shrincs_block uwmBsC0bSym  := symRun {} uwmBsC0b  0x1000#64 4
shrincs_block uwmBsSub0Sym := symRun {} uwmBsSub0 0x1000#64 12
shrincs_block uwmBsC1aSym  := symRun {} uwmBsC1a  0x1000#64 4
shrincs_block uwmBsC1bSym  := symRun {} uwmBsC1b  0x1000#64 4
shrincs_block uwmBsSub1Sym := symRun {} uwmBsSub1 0x1000#64 12
shrincs_block uwmBsHit0Sym := symRun {} uwmBsHit0 0x1000#64 5
shrincs_block uwmBsHit1Sym := symRun {} uwmBsHit1 0x1000#64 6

private theorem uwmIndepBsInit : allPcIndep uwmBsInit = true := rfl
private theorem uwmIndepBsChk  : allPcIndep uwmBsChk  = true := rfl
private theorem uwmIndepBsCmp0 : allPcIndep uwmBsCmp0 = true := rfl
private theorem uwmIndepBsCmp1 : allPcIndep uwmBsCmp1 = true := rfl
private theorem uwmIndepBsCmp2 : allPcIndep uwmBsCmp2 = true := rfl
private theorem uwmIndepBsLo   : allPcIndep uwmBsLo   = true := rfl
private theorem uwmIndepBsHi   : allPcIndep uwmBsHi   = true := rfl
private theorem uwmIndepBsRem  : allPcIndep uwmBsRem  = true := rfl
private theorem uwmIndepBsLd0  : allPcIndep uwmBsLd0  = true := rfl
private theorem uwmIndepBsLd1  : allPcIndep uwmBsLd1  = true := rfl
private theorem uwmIndepBsLd2  : allPcIndep uwmBsLd2  = true := rfl
private theorem uwmIndepBsC0p  : allPcIndep uwmBsC0p  = true := rfl
private theorem uwmIndepBsC0a  : allPcIndep uwmBsC0a  = true := rfl
private theorem uwmIndepBsC0b  : allPcIndep uwmBsC0b  = true := rfl
private theorem uwmIndepBsSub0 : allPcIndep uwmBsSub0 = true := rfl
private theorem uwmIndepBsC1a  : allPcIndep uwmBsC1a  = true := rfl
private theorem uwmIndepBsC1b  : allPcIndep uwmBsC1b  = true := rfl
private theorem uwmIndepBsSub1 : allPcIndep uwmBsSub1 = true := rfl
private theorem uwmIndepBsHit0 : allPcIndep uwmBsHit0 = true := rfl
private theorem uwmIndepBsHit1 : allPcIndep uwmBsHit1 = true := rfl

/-- Registers preserved across the entire split phase (`x1, x2`, `s0..s6`, `s9..s11` after meta load). -/
def uwmSplitKeepClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x28, .x29, .x30, .x31]

private def uwmBsClob : List Reg := [.x5, .x6, .x28, .x29, .x30, .x31]

private theorem uwmPresBsInit : regFilePreserved uwmSplitKeepClob uwmBsInitSym.res.st.regs = true := rfl
private theorem uwmPresBsChk  : regFilePreserved [.x28, .x29]     uwmBsChkSym.res.st.regs  = true := rfl
private theorem uwmPresBsCmp0 : regFilePreserved [.x28, .x29, .x30, .x31] uwmBsCmp0Sym.res.st.regs = true := rfl
private theorem uwmPresBsCmp1 : regFilePreserved []               uwmBsCmp1Sym.res.st.regs = true := rfl
private theorem uwmPresBsCmp2 : regFilePreserved []               uwmBsCmp2Sym.res.st.regs = true := rfl
private theorem uwmPresBsLo   : regFilePreserved [.x5]            uwmBsLoSym.res.st.regs   = true := rfl
private theorem uwmPresBsHi   : regFilePreserved [.x6]            uwmBsHiSym.res.st.regs   = true := rfl
private theorem uwmPresBsRem  : regFilePreserved uwmSplitKeepClob uwmBsRemSym.res.st.regs  = true := rfl
private theorem uwmPresBsLd0  : regFilePreserved uwmSplitKeepClob uwmBsLd0Sym.res.st.regs  = true := rfl
private theorem uwmPresBsLd1  : regFilePreserved uwmSplitKeepClob uwmBsLd1Sym.res.st.regs  = true := rfl
private theorem uwmPresBsLd2  : regFilePreserved uwmSplitKeepClob uwmBsLd2Sym.res.st.regs  = true := rfl
private theorem uwmPresBsC0p  : regFilePreserved [.x29, .x30]     uwmBsC0pSym.res.st.regs  = true := rfl
private theorem uwmPresBsC0a  : regFilePreserved []               uwmBsC0aSym.res.st.regs  = true := rfl
private theorem uwmPresBsC0b  : regFilePreserved []               uwmBsC0bSym.res.st.regs  = true := rfl
private theorem uwmPresBsSub0 : regFilePreserved [.x10, .x11, .x28, .x29, .x30] uwmBsSub0Sym.res.st.regs = true := rfl
private theorem uwmPresBsC1a  : regFilePreserved []               uwmBsC1aSym.res.st.regs  = true := rfl
private theorem uwmPresBsC1b  : regFilePreserved []               uwmBsC1bSym.res.st.regs  = true := rfl
private theorem uwmPresBsSub1 : regFilePreserved [.x10, .x11, .x12, .x24, .x28] uwmBsSub1Sym.res.st.regs = true := rfl
private theorem uwmPresBsHit0 : regFilePreserved [.x24]           uwmBsHit0Sym.res.st.regs = true := rfl
private theorem uwmPresBsHit1 : regFilePreserved [.x12, .x24]     uwmBsHit1Sym.res.st.regs = true := rfl

private theorem uwmMemBsInit : uwmBsInitSym.res.st.mem = [] := rfl
private theorem uwmMemBsChk  : uwmBsChkSym.res.st.mem  = [] := rfl
private theorem uwmMemBsCmp0 : uwmBsCmp0Sym.res.st.mem = [] := rfl
private theorem uwmMemBsCmp1 : uwmBsCmp1Sym.res.st.mem = [] := rfl
private theorem uwmMemBsCmp2 : uwmBsCmp2Sym.res.st.mem = [] := rfl
private theorem uwmMemBsLo   : uwmBsLoSym.res.st.mem   = [] := rfl
private theorem uwmMemBsHi   : uwmBsHiSym.res.st.mem   = [] := rfl
private theorem uwmMemBsRem  : uwmBsRemSym.res.st.mem  = [] := rfl
private theorem uwmMemBsLd0  : uwmBsLd0Sym.res.st.mem  = [] := rfl
private theorem uwmMemBsLd1  : uwmBsLd1Sym.res.st.mem  = [] := rfl
private theorem uwmMemBsLd2  : uwmBsLd2Sym.res.st.mem  = [] := rfl
private theorem uwmMemBsC0p  : uwmBsC0pSym.res.st.mem  = [] := rfl
private theorem uwmMemBsC0a  : uwmBsC0aSym.res.st.mem  = [] := rfl
private theorem uwmMemBsC0b  : uwmBsC0bSym.res.st.mem  = [] := rfl
private theorem uwmMemBsSub0 : uwmBsSub0Sym.res.st.mem = [] := rfl
private theorem uwmMemBsC1a  : uwmBsC1aSym.res.st.mem  = [] := rfl
private theorem uwmMemBsC1b  : uwmBsC1bSym.res.st.mem  = [] := rfl
private theorem uwmMemBsSub1 : uwmBsSub1Sym.res.st.mem = [] := rfl
private theorem uwmMemBsHit0 : uwmBsHit0Sym.res.st.mem = [] := rfl
private theorem uwmMemBsHit1 : uwmBsHit1Sym.res.st.mem = [] := rfl

theorem sh_1 : ((1#64 : Word).toNat % 64) = 1 := rfl
theorem sh_7 : ((7#64 : Word).toNat % 64) = 7 := rfl

/-! ### Section 3: Shape A Binary Search Loop (`uwm2_bs`, insns `3..18`) -/

private theorem uwm_bsearch_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_SG_uwm_shape_a_c2) (rank : Nat) (hrk : rank < N_HTX 0) :
    ∀ (d lo hi : Nat), hi - lo ≤ d → lo < hi → hi ≤ 399 →
    cumAVal lo ≤ rank → rank < cumAVal hi →
    ∀ (s : MachineState),
      s.pc = base + 0x0c#64 →
      CumATableAt s →
      s.getReg .x5 = BitVec.ofNat 64 lo →
      s.getReg .x6 = BitVec.ofNat 64 hi →
      s.getReg .x7 = ADDR_CUM_A →
      s.getReg .x11 = BitVec.ofNat 64 rank →
      s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) →
      ∃ st cyc t lo',
        Steps image s st cyc t ∧
        cyc ≤ 16 * d + 3 ∧
        t.pc = base + 0x4c#64 ∧
        RegsPreserved uwmBsClob s t ∧
        MemEqOutside [] s t ∧
        lo' < 399 ∧ cumAVal lo' ≤ rank ∧ rank < cumAVal (lo' + 1) ∧
        t.getReg .x5 = BitVec.ofNat 64 lo' ∧
        t.getReg .x7 = ADDR_CUM_A := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hr128 : rank < 2 ^ 128 := lt_trans hrk (nhtx_lt_pow128 0)
  have hr_hi_lt : rank / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hr128)
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hle hlt hhi hcmLo hcmHi s hpc hcum h5 h6 h7 h11 h12
    have hblkChk := symRun_reloc uwmBsChkSym uwmIndepBsChk (CodeAt.sub hcode 3 3 (by decide)) s hpc (by trivial)
    set s1 := uwmBsChkSym.res.st.toState s (uwmBsChkSym.res.pc.eval s + ((base + 0x0c#64) - 0x1000#64))
    have hs1_mem : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemBsChk s _
    have hs1_pres : RegsPreserved [.x28, .x29] s s1 := regsPreserved_of_sym uwmPresBsChk s _
    have hdiff : s.getReg .x6 - s.getReg .x5 = BitVec.ofNat 64 (hi - lo) := by
      rw [h6, h5, bv_ofNat_sub (by omega) (by omega)]
    by_cases hdone : hi - lo = 1
    · have hs1_pc : s1.pc = base + 0x4c#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsChkSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hdiff, hdone]; rfl)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x0c#64 0x1040#64 0x4c#64 (by decide)
      refine ⟨_, _, s1, lo, hblkChk, by dsimp only [uwmBsChkSym.res]; omega, hs1_pc,
        hs1_pres.sgWeaken (by decide), hs1_mem, by omega, hcmLo, by rwa [show lo + 1 = hi by omega],
        (hs1_pres .x5 (by simp)).trans h5, (hs1_pres .x7 (by simp)).trans h7⟩
    · have hs1_pc : s1.pc = base + 0x18#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsChkSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hdiff]
                                 simp only [beq_eq_false_iff_ne, ne_eq]
                                 intro heq; have := congrArg BitVec.toNat heq
                                 rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x0c#64 0x100c#64 0x18#64 (by decide)
      set mid := (lo + hi) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hs1_5  : s1.getReg .x5  = BitVec.ofNat 64 lo := (hs1_pres .x5 (by simp)).trans h5
      have hs1_6  : s1.getReg .x6  = BitVec.ofNat 64 hi := (hs1_pres .x6 (by simp)).trans h6
      have hs1_7  : s1.getReg .x7  = ADDR_CUM_A := (hs1_pres .x7 (by simp)).trans h7
      have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 rank := (hs1_pres .x11 (by simp)).trans h11
      have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := (hs1_pres .x12 (by simp)).trans h12
      have hmid_bv : (s1.getReg .x5 + s1.getReg .x6) >>> 1 = BitVec.ofNat 64 mid := by
        rw [hs1_5, hs1_6, bv_ofNat_add]; apply BitVec.eq_of_toNat_eq
        rw [bv_shr_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
      have hmid16 : (s1.getReg .x5 + s1.getReg .x6) >>> 1 <<< 4 = BitVec.ofNat 64 (16 * mid) := by
        rw [hmid_bv]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
      have haddr0_nat : (ADDR_CUM_A + BitVec.ofNat 64 (16 * mid)).toNat = 0x40000 + 16 * mid := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
      have haddr8_nat : (ADDR_CUM_A + BitVec.ofNat 64 (16 * mid) + 8#64).toNat = 0x40000 + 16 * mid + 8 := by
        rw [BitVec.toNat_add, haddr0_nat, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hblkC0 := symRun_reloc uwmBsCmp0Sym uwmIndepBsCmp0 (CodeAt.sub hcode 6 7 (by decide)) s1 hs1_pc
        (by dsimp only [Result.obligs, Oblig.all, uwmBsCmp0Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            rw [sh_1, sh_4, hs1_7, hmid16, BitVec.add_zero]
            exact ⟨accessValid_of_align8 (by rw [haddr8_nat]; omega) (by rw [haddr8_nat]; omega),
                   accessValid_of_align8 (by rw [haddr0_nat]; omega) (by rw [haddr0_nat]; omega)⟩)
      set s2 := uwmBsCmp0Sym.res.st.toState s1 (uwmBsCmp0Sym.res.pc.eval s1 + ((base + 0x18#64) - 0x1000#64))
      have hs2_mem : MemEqOutside [] s1 s2 := memEqOutside_of_sym_empty uwmMemBsCmp0 s1 _
      have hs2_pres : RegsPreserved [.x28, .x29, .x30, .x31] s1 s2 := regsPreserved_of_sym uwmPresBsCmp0 s1 _
      have hcm_mid : cumAVal mid < 2 ^ 128 := cumAVal_lt_pow128 (by omega)
      have hcm_hi_lt : cumAVal mid / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hcm_mid)
      have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 mid := by
        rw [SymState.toState_getReg]; dsimp only [uwmBsCmp0Sym.res, RegFile.get, E.eval, BinOp.eval]
        rw [sh_1]; exact hmid_bv
      have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (cumAVal mid) := by
        rw [SymState.toState_getReg]; dsimp only [uwmBsCmp0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [sh_1, sh_4, hs1_7, hmid16, hs1_mem _ (by simp)]
        exact (hcum mid (by omega)).1
      have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 (cumAVal mid / 2 ^ 64) := by
        rw [SymState.toState_getReg]; dsimp only [uwmBsCmp0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [sh_1, sh_4, hs1_7, hmid16, hs1_mem _ (by simp), BitVec.add_assoc,
          show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        exact (hcum mid (by omega)).2
      have hhi_ult : BitVec.ult (s1.getReg .x12) (s2.getReg .x31) = true ↔ rank / 2 ^ 64 < cumAVal mid / 2 ^ 64 := by
        rw [bv_ult_iff, hs1_12, hs2_31, bv_ofNat_toNat_of_lt hr_hi_lt, bv_ofNat_toNat_of_lt hcm_hi_lt]
      have hhi_eq : (s1.getReg .x12 == s2.getReg .x31) = true ↔ rank / 2 ^ 64 = cumAVal mid / 2 ^ 64 := by
        rw [beq_iff_eq, hs1_12, hs2_31]
        constructor
        · intro heq; have := congrArg BitVec.toNat heq; rwa [bv_ofNat_toNat_of_lt hr_hi_lt, bv_ofNat_toNat_of_lt hcm_hi_lt] at this
        · intro heq; rw [heq]
      have hlo_ult : BitVec.ult (s1.getReg .x11) (s2.getReg .x30) = true ↔ rank % 2 ^ 64 < cumAVal mid % 2 ^ 64 := by
        rw [bv_ult_iff, hs1_11, hs2_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hstep_branch :
          ∃ stB cycB sN, Steps image s2 stB cycB sN ∧ cycB ≤ 5 ∧ sN.pc = base + 0x0c#64 ∧
            RegsPreserved [.x5, .x6] s2 sN ∧ MemEqOutside [] s2 sN ∧
            sN.getReg .x5 = BitVec.ofNat 64 (if rank < cumAVal mid then lo else mid) ∧
            sN.getReg .x6 = BitVec.ofNat 64 (if rank < cumAVal mid then mid else hi) := by
        have hgo_hi : ∀ sB, sB.pc = base + 0x44#64 → sB.getReg .x28 = BitVec.ofNat 64 mid →
            sB.getReg .x5 = BitVec.ofNat 64 lo →
            ∃ sN, Steps image sB 2 2 sN ∧ sN.pc = base + 0x0c#64 ∧
              RegsPreserved [.x5, .x6] sB sN ∧ MemEqOutside [] sB sN ∧
              sN.getReg .x5 = BitVec.ofNat 64 lo ∧ sN.getReg .x6 = BitVec.ofNat 64 mid := by
          intro sB hBpc hB28 hB5
          have hblk := symRun_reloc uwmBsHiSym uwmIndepBsHi (CodeAt.sub hcode 17 2 (by decide)) sB hBpc (by trivial)
          set sN := uwmBsHiSym.res.st.toState sB (uwmBsHiSym.res.pc.eval sB + ((base + 0x44#64) - 0x1000#64))
          have hNpc : sN.pc = base + 0x0c#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsHiSym.res, E.eval]
            exact bv_reloc_off base 0x44#64 0xfc8#64 0x0c#64 (by decide)
          have hNpres : RegsPreserved [.x6] sB sN := regsPreserved_of_sym uwmPresBsHi sB _
          exact ⟨sN, hblk, hNpc, hNpres.sgWeaken (by decide), memEqOutside_of_sym_empty uwmMemBsHi sB _,
            (hNpres .x5 (by simp)).trans hB5,
            by rw [SymState.toState_getReg]; dsimp only [uwmBsHiSym.res, RegFile.get, E.eval]; exact hB28⟩
        have hgo_lo : ∀ sB, sB.pc = base + 0x3c#64 → sB.getReg .x28 = BitVec.ofNat 64 mid →
            sB.getReg .x6 = BitVec.ofNat 64 hi →
            ∃ sN, Steps image sB 2 2 sN ∧ sN.pc = base + 0x0c#64 ∧
              RegsPreserved [.x5, .x6] sB sN ∧ MemEqOutside [] sB sN ∧
              sN.getReg .x5 = BitVec.ofNat 64 mid ∧ sN.getReg .x6 = BitVec.ofNat 64 hi := by
          intro sB hBpc hB28 hB6
          have hblk := symRun_reloc uwmBsLoSym uwmIndepBsLo (CodeAt.sub hcode 15 2 (by decide)) sB hBpc (by trivial)
          set sN := uwmBsLoSym.res.st.toState sB (uwmBsLoSym.res.pc.eval sB + ((base + 0x3c#64) - 0x1000#64))
          have hNpc : sN.pc = base + 0x0c#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsLoSym.res, E.eval]
            exact bv_reloc_off base 0x3c#64 0xfd0#64 0x0c#64 (by decide)
          have hNpres : RegsPreserved [.x5] sB sN := regsPreserved_of_sym uwmPresBsLo sB _
          exact ⟨sN, hblk, hNpc, hNpres.sgWeaken (by decide), memEqOutside_of_sym_empty uwmMemBsLo sB _,
            by rw [SymState.toState_getReg]; dsimp only [uwmBsLoSym.res, RegFile.get, E.eval]; exact hB28,
            (hNpres .x6 (by simp)).trans hB6⟩
        have hs2_5 : s2.getReg .x5 = BitVec.ofNat 64 lo := (hs2_pres .x5 (by simp)).trans hs1_5
        have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 hi := (hs2_pres .x6 (by simp)).trans hs1_6
        have hs2_11 : s2.getReg .x11 = s1.getReg .x11 := hs2_pres .x11 (by simp)
        have hs2_12 : s2.getReg .x12 = s1.getReg .x12 := hs2_pres .x12 (by simp)
        by_cases h1 : rank / 2 ^ 64 < cumAVal mid / 2 ^ 64
        · have hrc : rank < cumAVal mid := (u128_lt_hi_lo hr128 hcm_mid).mpr (Or.inl h1)
          have hs2_pc : s2.pc = base + 0x44#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsCmp0Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                    change BitVec.ult (s1.getReg .x12) (s2.getReg .x31) = true; exact hhi_ult.mpr h1)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x18#64 0x102c#64 0x44#64 (by decide)
          obtain ⟨sN, hst, hpcN, hprN, hmN, h5N, h6N⟩ := hgo_hi s2 hs2_pc hs2_28 hs2_5
          exact ⟨_, _, sN, hst, by decide, hpcN, hprN, hmN, by rw [if_pos hrc]; exact h5N, by rw [if_pos hrc]; exact h6N⟩
        · have hs2_pc : s2.pc = base + 0x34#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsCmp0Sym.res]
            rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                                            change BitVec.ult (s1.getReg .x12) (s2.getReg .x31) ≠ true
                                                            exact mt hhi_ult.mp h1))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x18#64 0x101c#64 0x34#64 (by decide)
          have hblkC1 := symRun_reloc uwmBsCmp1Sym uwmIndepBsCmp1 (CodeAt.sub hcode 13 1 (by decide)) s2 hs2_pc (by trivial)
          set s3 := uwmBsCmp1Sym.res.st.toState s2 (uwmBsCmp1Sym.res.pc.eval s2 + ((base + 0x34#64) - 0x1000#64))
          have hs3_mem : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty uwmMemBsCmp1 s2 _
          have hs3_pres : RegsPreserved [] s2 s3 := regsPreserved_of_sym uwmPresBsCmp1 s2 _
          by_cases h2 : rank / 2 ^ 64 = cumAVal mid / 2 ^ 64
          · have hs3_pc : s3.pc = base + 0x38#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmBsCmp1Sym.res]
              rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_12, bne_eq_false_iff_eq]
                                       exact beq_iff_eq.mp (hhi_eq.mpr h2))]
              dsimp only [E.eval]; exact bv_reloc_off base 0x34#64 0x1004#64 0x38#64 (by decide)
            have hblkC2 := symRun_reloc uwmBsCmp2Sym uwmIndepBsCmp2 (CodeAt.sub hcode 14 1 (by decide)) s3 hs3_pc (by trivial)
            set s4 := uwmBsCmp2Sym.res.st.toState s3 (uwmBsCmp2Sym.res.pc.eval s3 + ((base + 0x38#64) - 0x1000#64))
            have hs4_mem : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty uwmMemBsCmp2 s3 _
            have hs4_pres : RegsPreserved [] s3 s4 := regsPreserved_of_sym uwmPresBsCmp2 s3 _
            have hs3_11 : s3.getReg .x11 = s1.getReg .x11 := (hs3_pres .x11 (by simp)).trans hs2_11
            have hs3_30 : s3.getReg .x30 = s2.getReg .x30 := hs3_pres .x30 (by simp)
            by_cases h3 : rank % 2 ^ 64 < cumAVal mid % 2 ^ 64
            · have hrc : rank < cumAVal mid := (u128_lt_hi_lo hr128 hcm_mid).mpr (Or.inr ⟨h2, h3⟩)
              have hs4_pc : s4.pc = base + 0x44#64 := by
                rw [SymState.toState_pc]; dsimp only [uwmBsCmp2Sym.res]
                rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs3_11, hs3_30]; exact hlo_ult.mpr h3)]
                dsimp only [E.eval]; exact bv_reloc_off base 0x38#64 0x100c#64 0x44#64 (by decide)
              obtain ⟨sN, hst, hpcN, hprN, hmN, h5N, h6N⟩ := hgo_hi s4 hs4_pc
                ((hs4_pres .x28 (by simp)).trans ((hs3_pres .x28 (by simp)).trans hs2_28))
                ((hs4_pres .x5 (by simp)).trans ((hs3_pres .x5 (by simp)).trans hs2_5))
              exact ⟨_, _, sN, (hblkC1.trans hblkC2).trans hst, by dsimp only [uwmBsCmp1Sym.res, uwmBsCmp2Sym.res]; decide,
                hpcN, (((hs3_pres.sgWeaken (by simp)).sgComp (hs4_pres.sgWeaken (by simp))).sgComp hprN),
                (hs3_mem.trans hs4_mem).trans hmN, by rw [if_pos hrc]; exact h5N, by rw [if_pos hrc]; exact h6N⟩
            · have hrc : ¬ rank < cumAVal mid := fun h => by
                rcases (u128_lt_hi_lo hr128 hcm_mid).mp h with ha | ⟨_, hb⟩; exact h1 ha; exact h3 hb
              have hs4_pc : s4.pc = base + 0x3c#64 := by
                rw [SymState.toState_pc]; dsimp only [uwmBsCmp2Sym.res]
                rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval]; rw [hs3_11, hs3_30]; exact mt hlo_ult.mp h3))]
                dsimp only [E.eval]; exact bv_reloc_off base 0x38#64 0x1004#64 0x3c#64 (by decide)
              obtain ⟨sN, hst, hpcN, hprN, hmN, h5N, h6N⟩ := hgo_lo s4 hs4_pc
                ((hs4_pres .x28 (by simp)).trans ((hs3_pres .x28 (by simp)).trans hs2_28))
                ((hs4_pres .x6 (by simp)).trans ((hs3_pres .x6 (by simp)).trans hs2_6))
              exact ⟨_, _, sN, (hblkC1.trans hblkC2).trans hst, by dsimp only [uwmBsCmp1Sym.res, uwmBsCmp2Sym.res]; decide,
                hpcN, (((hs3_pres.sgWeaken (by simp)).sgComp (hs4_pres.sgWeaken (by simp))).sgComp hprN),
                (hs3_mem.trans hs4_mem).trans hmN, by rw [if_neg hrc]; exact h5N, by rw [if_neg hrc]; exact h6N⟩
          · have hrc : ¬ rank < cumAVal mid := fun h => by
              rcases (u128_lt_hi_lo hr128 hcm_mid).mp h with ha | ⟨hb, _⟩; exact h1 ha; exact h2 hb
            have hs3_pc : s3.pc = base + 0x3c#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmBsCmp1Sym.res]
              rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_12, bne_iff_ne, ne_eq]
                                      exact fun heq => h2 (hhi_eq.mp (beq_iff_eq.mpr heq)))]
              dsimp only [E.eval]; exact bv_reloc_off base 0x34#64 0x1008#64 0x3c#64 (by decide)
            obtain ⟨sN, hst, hpcN, hprN, hmN, h5N, h6N⟩ := hgo_lo s3 hs3_pc
              ((hs3_pres .x28 (by simp)).trans hs2_28) ((hs3_pres .x6 (by simp)).trans hs2_6)
            exact ⟨_, _, sN, hblkC1.trans hst, by dsimp only [uwmBsCmp1Sym.res]; decide,
              hpcN, (hs3_pres.sgWeaken (by simp)).sgComp hprN, hs3_mem.trans hmN,
              by rw [if_neg hrc]; exact h5N, by rw [if_neg hrc]; exact h6N⟩
      obtain ⟨stB, cycB, sN, hstepsB, hcycB, hNpc, hNpres2, hNmem2, hN5, hN6⟩ := hstep_branch
      have hNmem : MemEqOutside [] s sN := (hs1_mem.trans hs2_mem).trans hNmem2
      have hNpres : RegsPreserved uwmBsClob s sN :=
        ((hs1_pres.sgWeaken (by decide)).sgComp (hs2_pres.sgWeaken (by decide))).sgComp (hNpres2.sgWeaken (by decide))
      have hNcum : CumATableAt sN := hcum.of_memEqOutside hNmem (by simp)
      set loN := if rank < cumAVal mid then lo else mid
      set hiN := if rank < cumAVal mid then mid else hi
      have hdiff_lt : hiN - loN < d := by dsimp only [loN, hiN]; split_ifs <;> omega
      obtain ⟨stR, cycR, t, lo', hstepsR, hcycR, htpc, htpres, htmem, hlo'_lt, hlo'_le, hlo'_gt, ht5, ht7⟩ :=
        ih (hiN - loN) hdiff_lt loN hiN le_rfl (by dsimp only [loN, hiN]; split_ifs <;> omega)
          (by dsimp only [loN, hiN]; split_ifs <;> omega)
          (by dsimp only [loN]; split_ifs with h; exact hcmLo; omega)
          (by dsimp only [hiN]; split_ifs with h; exact h; exact hcmHi)
          sN hNpc hNcum hN5 hN6 ((hNpres .x7 (by simp [uwmBsClob])).trans h7)
          ((hNpres .x11 (by simp [uwmBsClob])).trans h11) ((hNpres .x12 (by simp [uwmBsClob])).trans h12)
      refine ⟨_, _, t, lo', ((hblkChk.trans hblkC0).trans hstepsB).trans hstepsR, ?_, htpc,
        hNpres.sgComp htpres, hNmem.trans htmem, hlo'_lt, hlo'_le, hlo'_gt, ht5, ht7⟩
      dsimp only [uwmBsChkSym.res, uwmBsCmp0Sym.res]; omega

/-! ### Section 4: Shape A Complete Split Phase (`0x1f14` → `0x37e8` → `0x2098`) -/

private theorem dpA_read1_mul' {s : MachineState} {t : Nat} (ht : t ≤ 398)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 398) :
    s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * t) - BitVec.ofNat 64 (8 * 41)) * 11#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 1 t) := by
  have hraw := (hdp 10 (by decide)).read_sub (t := t) (d := 41) (by unfold dp0RowLen; omega) (by decide)
  rw [hraw, dpCnt_one_eq 43 41 (by decide) 11 t]
  split_ifs with h41
  · apply BitVec.eq_of_toNat_eq
    have hlt1 : dpCnt 43 41 10 0 (t - 41) < 2 ^ 63 :=
      dpCnt_zero_lt_pow63 (w := 43) (k := 10) (s := t - 41) (by decide) (by decide) (by decide)
    have hlt2 : 11 * dpCnt 43 41 10 0 (t - 41) < 2 ^ 63 := by
      have h := dpCnt_one_lt_pow63 (w := 43) (k := 11) (s := t) (by decide) (by decide) (by decide)
      rwa [show 43 - 2 = 41 from rfl, dpCnt_one_eq 43 41 (by decide) 11 t, if_pos h41] at h
    rw [show 43 - 2 = 41 from rfl, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), show (11#64 : Word).toNat = 11 from rfl,
      show 11 - 1 = 10 from rfl, bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  · simp

private theorem dpA_read2_mul' {s : MachineState} {t : Nat} (ht : t ≤ 398)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 398) :
    s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * t) - BitVec.ofNat 64 (8 * 82)) * 55#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 2 t) := by
  have hraw := hdp.read_sub2 (k := 9) (t := t) (d := 82) (by decide) (by decide) (by decide)
    (by unfold dp0RowLen; omega) (by decide)
  rw [hraw, dpCnt_two_eq 43 41 (by decide) 11 t]
  split_ifs with h82
  · apply BitVec.eq_of_toNat_eq
    have hlt1 : dpCnt 43 41 9 0 (t - 82) < 2 ^ 63 :=
      dpCnt_zero_lt_pow63 (w := 43) (k := 9) (s := t - 82) (by decide) (by decide) (by decide)
    have hlt2 : 55 * dpCnt 43 41 9 0 (t - 82) < 2 ^ 63 := by
      have h := dpCnt_two_lt_pow63 (w := 43) (k := 11) (s := t) (by decide) (by decide) (by decide)
      rw [show 43 - 2 = 41 from rfl, dpCnt_two_eq 43 41 (by decide) 11 t, if_pos h82] at h
      simpa only [show 11 * (11 - 1) / 2 = 55 from rfl, show 11 - 2 = 9 from rfl, show 2 * 41 = 82 from rfl] using h
    rw [show 43 - 2 = 41 from rfl, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), show (55#64 : Word).toNat = 55 from rfl,
      show 11 * (11 - 1) / 2 = 55 from rfl, show 11 - 2 = 9 from rfl, show 2 * 41 = 82 from rfl,
      bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  · simp

/-- Complete Shape A (`ly ∈ {0, 1, 3}`) binary search & `cL ∈ {0, 1, 2}` dispatch
    (`SG_PC_unrank_wots_mitm + 0x6c` → `SG_PC_uwm_shape_a_c2` → `SG_PC_unrank_wots_mitm + 0x1f0`). -/
theorem uwm_bsearch_phase {image : Image}
    (hcode : CodeAt image SG_PC_unrank_wots_mitm CODE_SG_unrank_wots_mitm)
    (hcodeA : CodeAt image SG_PC_uwm_shape_a_c2 CODE_SG_uwm_shape_a_c2)
    (ly rank : Nat) (hly : ly < 4) (hly2 : ly ≠ 2) (hrk : rank < N_HTX ly)
    (s1 : MachineState) (hs1_pc : s1.pc = SG_PC_unrank_wots_mitm + 0x6c#64)
    (hdpA : Dp0TableAt s1 ADDR_DP0_A 11 43 398)
    (hcum : CumATableAt s1)
    (hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 rank)
    (hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64))
    (hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 (htV ly)) :
    ∃ st cyc t,
      Steps image s1 st cyc t ∧
      cyc ≤ 18500 ∧
      t.pc = SG_PC_unrank_wots_mitm + 0x1f0#64 ∧
      RegsPreserved uwmSplitKeepClob s1 t ∧
      MemEqOutside [] s1 t ∧
      let sp := mitmSplit ly rank
      t.getReg .x23 = BitVec.ofNat 64 sp.1 ∧
      t.getReg .x24 = BitVec.ofNat 64 sp.2.1 ∧
      t.getReg .x10 = BitVec.ofNat 64 sp.2.2.1 ∧
      t.getReg .x11 = BitVec.ofNat 64 (sp.2.2.1 / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 sp.2.2.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hrk0 : rank < N_HTX 0 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [N_HTX]
  have hV398 : htV ly = 398 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htV]
  have hr128 : rank < 2 ^ 128 := lt_trans hrk0 (nhtx_lt_pow128 0)
  set baseA := SG_PC_uwm_shape_a_c2
  -- 0. Jump at SG_PC_unrank_wots_mitm + 0x6c (idx 27) -> SG_PC_uwm_shape_a_c2
  have hfJ : fetch image s1 = some (.base (.JAL .x0 0x0018d4#21)) := by
    rw [CodeAt.fetch_at hcode 27 0x0d50106f#32 rfl s1 hs1_pc]; rfl
  have hsJ0 : ordinaryStep s1 (.base (.JAL .x0 0x0018d4#21)) = some (s1.setPC (s1.pc + signExtend21 0x0018d4#21)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  have hstJ : Steps image s1 1 1 (s1.setPC (s1.pc + signExtend21 0x0018d4#21)) :=
    Steps.step hfJ hsJ0 (Steps.refl _)
  set s1a := s1.setPC (s1.pc + signExtend21 0x0018d4#21)
  have hs1a_pc : s1a.pc = baseA + 0#64 := by
    change s1.pc + signExtend21 0x0018d4#21 = baseA + 0#64; rw [hs1_pc]; decide
  -- 1. BsInit (`0..2`)
  have hblkBI := symRun_reloc uwmBsInitSym uwmIndepBsInit (CodeAt.sub hcodeA 0 3 (by decide)) s1a hs1a_pc (by trivial)
  set s2 := uwmBsInitSym.res.st.toState s1a (uwmBsInitSym.res.pc.eval s1a + ((baseA + 0#64) - 0x1000#64))
  have hs2_pc : s2.pc = baseA + 0x0c#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmBsInitSym.res, E.eval]
    rw [BitVec.add_zero]; exact bv_reloc_pc0 baseA 0x0c#64
  have hs2_mem : MemEqOutside [] s1 s2 := fun a _ => (memEqOutside_of_sym_empty uwmMemBsInit s1a _ a (by simp)).trans MachineState.getMem_setPC
  have hs2_pres : RegsPreserved uwmSplitKeepClob s1 s2 := fun r hr =>
    (regsPreserved_of_sym uwmPresBsInit s1a _ r hr).trans MachineState.getReg_setPC
  have hs2_cum : CumATableAt s2 := hcum.of_memEqOutside hs2_mem (by simp)
  -- 2. Binary search (`3..18`)
  obtain ⟨stB, cycB, s3, s0, hstepsB, hcycB, hs3_pc, hs3_pres2, hs3_mem2, hs0_lt, hs0_le, hs0_gt, hs3_5, hs3_7⟩ :=
    uwm_bsearch_loop hcodeA rank hrk0 399 0 399 le_rfl (by decide) le_rfl
      (by simp [cumAVal, mitmPref]) (by rw [cumAVal_399]; exact hrk0) s2 hs2_pc hs2_cum
      rfl rfl rfl
      (by rw [SymState.toState_getReg]; dsimp only [uwmBsInitSym.res, RegFile.get, E.eval]; rw [MachineState.getReg_setPC]; exact hs1_11)
      (by rw [SymState.toState_getReg]; dsimp only [uwmBsInitSym.res, RegFile.get, E.eval]; rw [MachineState.getReg_setPC]; exact hs1_12)
  have hs3_mem : MemEqOutside [] s1 s3 := hs2_mem.trans hs3_mem2
  have hs3_pres : RegsPreserved uwmSplitKeepClob s1 s3 := hs2_pres.sgComp (hs3_pres2.sgWeaken (by decide))
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 rank :=
    (hs3_pres2 .x11 (by simp [uwmBsClob])).trans (by rw [SymState.toState_getReg]; dsimp only [uwmBsInitSym.res, RegFile.get, E.eval]; rw [MachineState.getReg_setPC]; exact hs1_11)
  have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) :=
    (hs3_pres2 .x12 (by simp [uwmBsClob])).trans (by rw [SymState.toState_getReg]; dsimp only [uwmBsInitSym.res, RegFile.get, E.eval]; rw [MachineState.getReg_setPC]; exact hs1_12)
  -- 3. BsRem (`19..27`): s7 = s0, (a0, a1) = rank - cumAVal s0
  have hs0_16 : BitVec.ofNat 64 s0 <<< 4 = BitVec.ofNat 64 (16 * s0) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have hs0_addr0 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * s0)).toNat = 0x40000 + 16 * s0 := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
  have hs0_addr8 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * s0) + 8#64).toNat = 0x40000 + 16 * s0 + 8 := by
    rw [BitVec.toNat_add, hs0_addr0, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hblkRem := symRun_reloc uwmBsRemSym uwmIndepBsRem (CodeAt.sub hcodeA 19 9 (by decide)) s3 hs3_pc
    (by dsimp only [Result.obligs, Oblig.all, uwmBsRemSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_4, hs3_5, hs3_7, hs0_16, BitVec.add_zero]
        exact ⟨accessValid_of_align8 (by rw [hs0_addr8]; omega) (by rw [hs0_addr8]; omega),
               accessValid_of_align8 (by rw [hs0_addr0]; omega) (by rw [hs0_addr0]; omega)⟩)
  set s4 := uwmBsRemSym.res.st.toState s3 (uwmBsRemSym.res.pc.eval s3 + ((baseA + 0x4c#64) - 0x1000#64))
  have hs4_pc : s4.pc = baseA + 0x70#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmBsRemSym.res, E.eval]
    exact bv_reloc_off baseA 0x4c#64 0x1024#64 0x70#64 (by decide)
  have hs4_mem : MemEqOutside [] s1 s4 := hs3_mem.trans (memEqOutside_of_sym_empty uwmMemBsRem s3 _)
  have hs4_pres : RegsPreserved uwmSplitKeepClob s1 s4 := hs3_pres.sgComp (regsPreserved_of_sym uwmPresBsRem s3 _)
  set rem := rank - cumAVal s0
  have hrem_128 : rem < 2 ^ 128 := by omega
  have hsubR := u128_sub_words hs0_le hr128
  have hs4_23 : s4.getReg .x23 = BitVec.ofNat 64 s0 := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsRemSym.res, RegFile.get, E.eval]; exact hs3_5
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 rem := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsRemSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_4, hs3_5, hs3_7, hs0_16, hs3_11, hs3_mem _ (by simp), (hcum s0 (by omega)).1]
    exact hsubR.1
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (rem / 2 ^ 64) := by
    rw [SymState.toState_getReg]
    change s3.getReg .x12 - s3.getMem (s3.getReg .x7 + (s3.getReg .x5 <<< ((4#64 : Word).toNat % 64)) + 8#64) -
      (if BitVec.ult (s3.getReg .x11) (s3.getMem (s3.getReg .x7 + (s3.getReg .x5 <<< ((4#64 : Word).toNat % 64)))) then 1#64 else 0#64) = _
    rw [sh_4, hs3_5, hs3_7, hs0_16, hs3_11, hs3_12, hs3_mem _ (by simp), hs3_mem _ (by simp),
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
      (hcum s0 (by omega)).1, (hcum s0 (by omega)).2]
    exact hsubR.2
  have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 398 := by
    rw [← hV398]; exact (hs4_pres .x18 (by simp [uwmSplitKeepClob])).trans hs1_18
  -- 4. Load R0, L0, R0+R1, L1, R0+R1+R2 (`28..53`)
  set s1_idx := 398 - s0
  have hs1_bv : s4.getReg .x18 - s4.getReg .x23 = BitVec.ofNat 64 s1_idx := by
    rw [hs4_18, hs4_23, bv_ofNat_sub (by omega) (by omega)]
  have hs1_sh3 : (s4.getReg .x18 - s4.getReg .x23) <<< 3 = BitVec.ofNat 64 (8 * s1_idx) := by
    rw [hs1_bv]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have hs0_sh3 : s4.getReg .x23 <<< 3 = BitVec.ofNat 64 (8 * s0) := by
    rw [hs4_23]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have haddr11 : ∀ t ≤ 398, BitVec.ofNat 64 (8 * t) + (0x26200#64 : Word) =
      ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * t) := fun t _ => by
    rw [BitVec.add_comm, show (0x26200#64 : Word) = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512) from by decide,
      BitVec.add_assoc, bv_ofNat_add]
  have haddr10 : ∀ t ≤ 398, BitVec.ofNat 64 (8 * t) + (0x240b8#64 : Word) =
      ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * t) - BitVec.ofNat 64 (8 * 41) := fun t ht => by
    apply BitVec.eq_of_toNat_eq
    have h1 : (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * t)).toNat = 0x10000 + (8192 * 10 + 512 + 8 * t) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_DP0_A]; omega
    rw [BitVec.toNat_add, BitVec.toNat_sub, h1, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    change (8 * t + 0x240b8) % 2 ^ 64 = (2 ^ 64 - 8 * 41 + (0x10000 + (8192 * 10 + 512 + 8 * t))) % 2 ^ 64
    omega
  have haddr9 : ∀ t ≤ 398, BitVec.ofNat 64 (8 * t) + (0x21f70#64 : Word) =
      ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * t) - BitVec.ofNat 64 (8 * 82) := fun t ht => by
    apply BitVec.eq_of_toNat_eq
    have h1 : (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * t)).toNat = 0x10000 + (8192 * 9 + 512 + 8 * t) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_DP0_A]; omega
    rw [BitVec.toNat_add, BitVec.toNat_sub, h1, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    change (8 * t + 0x21f70) % 2 ^ 64 = (2 ^ 64 - 8 * 82 + (0x10000 + (8192 * 9 + 512 + 8 * t))) % 2 ^ 64
    omega
  have hval_add : ∀ (c : Word) (t : Nat), c.toNat % 8 = 0 → c.toNat + 8 * t + 8 ≤ MEMORY_BYTES →
      accessValid (BitVec.ofNat 64 (8 * t) + c) 8 = true := fun c t h8 hhi => by
    have hnat : (BitVec.ofNat 64 (8 * t) + c).toNat = 8 * t + c.toNat := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact accessValid_of_align8 (by rw [hnat]; omega) (by rw [hnat]; omega)
  -- 4a. Ld0 (`28..36`)
  have hblkL0 := symRun_reloc uwmBsLd0Sym uwmIndepBsLd0 (CodeAt.sub hcodeA 28 9 (by decide)) s4 hs4_pc
    (by dsimp only [Result.obligs, Oblig.all, uwmBsLd0Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_3, hs1_sh3, hs0_sh3]
        exact ⟨hval_add _ s0 (by decide) (by simp; omega), hval_add _ s1_idx (by decide) (by simp; omega)⟩)
  set s5 := uwmBsLd0Sym.res.st.toState s4 (uwmBsLd0Sym.res.pc.eval s4 + ((baseA + 0x70#64) - 0x1000#64))
  have hs5_pc : s5.pc = baseA + 0x94#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmBsLd0Sym.res, E.eval]
    exact bv_reloc_off baseA 0x70#64 0x1024#64 0x94#64 (by decide)
  have hs5_mem : MemEqOutside [] s1 s5 := hs4_mem.trans (memEqOutside_of_sym_empty uwmMemBsLd0 s4 _)
  have hs5_pres : RegsPreserved uwmSplitKeepClob s1 s5 := hs4_pres.sgComp (regsPreserved_of_sym uwmPresBsLd0 s4 _)
  have hs5_7 : s5.getReg .x7 = BitVec.ofNat 64 (8 * s1_idx) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsLd0Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [sh_3]; exact hs1_sh3
  have hs5_15 : s5.getReg .x15 = BitVec.ofNat 64 (8 * s0) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsLd0Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [sh_3]; exact hs0_sh3
  have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsLd0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_3, hs1_sh3, haddr11 s1_idx (by omega), hs4_mem _ (by simp)]
    exact (hdpA 11 le_rfl).2.1 s1_idx (by unfold dp0RowLen; omega)
  have hs5_16 : s5.getReg .x16 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s0) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsLd0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_3, hs0_sh3, haddr11 s0 (by omega), hs4_mem _ (by simp)]
    exact (hdpA 11 le_rfl).2.1 s0 (by unfold dp0RowLen; omega)
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 rem := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsLd0Sym.res, RegFile.get, E.eval]; exact hs4_10
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (rem / 2 ^ 64) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsLd0Sym.res, RegFile.get, E.eval]; exact hs4_11
  have hs5_23 : s5.getReg .x23 = BitVec.ofNat 64 s0 := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsLd0Sym.res, RegFile.get, E.eval]; exact hs4_23
  -- 4b. Ld1 (`37..46`)
  have hblkL1 := symRun_reloc uwmBsLd1Sym uwmIndepBsLd1 (CodeAt.sub hcodeA 37 10 (by decide)) s5 hs5_pc
    (by dsimp only [Result.obligs, Oblig.all, uwmBsLd1Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hs5_7, hs5_15]
        exact ⟨hval_add _ s0 (by decide) (by simp; omega), hval_add _ s1_idx (by decide) (by simp; omega)⟩)
  set s6 := uwmBsLd1Sym.res.st.toState s5 (uwmBsLd1Sym.res.pc.eval s5 + ((baseA + 0x94#64) - 0x1000#64))
  have hs6_pc : s6.pc = baseA + 0xbc#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmBsLd1Sym.res, E.eval]
    exact bv_reloc_off baseA 0x94#64 0x1028#64 0xbc#64 (by decide)
  have hs6_mem : MemEqOutside [] s1 s6 := hs5_mem.trans (memEqOutside_of_sym_empty uwmMemBsLd1 s5 _)
  have hs6_pres : RegsPreserved uwmSplitKeepClob s1 s6 := hs5_pres.sgComp (regsPreserved_of_sym uwmPresBsLd1 s5 _)
  have hs6_14 : s6.getReg .x14 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_idx) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsLd1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hs5_13, hs5_7, haddr10 s1_idx (by omega), hs5_mem _ (by simp), dpA_read1_mul' (by omega) hdpA, bv_ofNat_add]; rfl
  have hs6_17 : s6.getReg .x17 = BitVec.ofNat 64 (dpCnt 43 41 11 1 s0) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsLd1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hs5_15, haddr10 s0 (by omega), hs5_mem _ (by simp)]; exact dpA_read1_mul' (by omega) hdpA
  have hs6_7  : s6.getReg .x7  = BitVec.ofNat 64 (8 * s1_idx) := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd1Sym.res, RegFile.get, E.eval]; exact hs5_7
  have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 rem := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd1Sym.res, RegFile.get, E.eval]; exact hs5_10
  have hs6_11 : s6.getReg .x11 = BitVec.ofNat 64 (rem / 2 ^ 64) := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd1Sym.res, RegFile.get, E.eval]; exact hs5_11
  have hs6_13 : s6.getReg .x13 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd1Sym.res, RegFile.get, E.eval]; exact hs5_13
  have hs6_16 : s6.getReg .x16 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s0) := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd1Sym.res, RegFile.get, E.eval]; exact hs5_16
  have hs6_23 : s6.getReg .x23 = BitVec.ofNat 64 s0 := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd1Sym.res, RegFile.get, E.eval]; exact hs5_23
  -- 4c. Ld2 (`47..53`)
  have hblkL2 := symRun_reloc uwmBsLd2Sym uwmIndepBsLd2 (CodeAt.sub hcodeA 47 7 (by decide)) s6 hs6_pc
    (by dsimp only [Result.obligs, Oblig.all, uwmBsLd2Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hs6_7]
        exact hval_add _ s1_idx (by decide) (by simp; omega))
  set s7 := uwmBsLd2Sym.res.st.toState s6 (uwmBsLd2Sym.res.pc.eval s6 + ((baseA + 0xbc#64) - 0x1000#64))
  have hs7_pc : s7.pc = baseA + 0xd8#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmBsLd2Sym.res, E.eval]
    exact bv_reloc_off baseA 0xbc#64 0x101c#64 0xd8#64 (by decide)
  have hs7_mem : MemEqOutside [] s1 s7 := hs6_mem.trans (memEqOutside_of_sym_empty uwmMemBsLd2 s6 _)
  have hs7_pres : RegsPreserved uwmSplitKeepClob s1 s7 := hs6_pres.sgComp (regsPreserved_of_sym uwmPresBsLd2 s6 _)
  have hs7_12 : s7.getReg .x12 = BitVec.ofNat 64 (dpAtMost 43 41 11 2 s1_idx) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsLd2Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hs6_14, hs6_7, haddr9 s1_idx (by omega), hs6_mem _ (by simp), dpA_read2_mul' (by omega) hdpA, bv_ofNat_add]; rfl
  have hs7_10 : s7.getReg .x10 = BitVec.ofNat 64 rem := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd2Sym.res, RegFile.get, E.eval]; exact hs6_10
  have hs7_11 : s7.getReg .x11 = BitVec.ofNat 64 (rem / 2 ^ 64) := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd2Sym.res, RegFile.get, E.eval]; exact hs6_11
  have hs7_13 : s7.getReg .x13 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd2Sym.res, RegFile.get, E.eval]; exact hs6_13
  have hs7_14 : s7.getReg .x14 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_idx) := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd2Sym.res, RegFile.get, E.eval]; exact hs6_14
  have hs7_16 : s7.getReg .x16 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s0) := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd2Sym.res, RegFile.get, E.eval]; exact hs6_16
  have hs7_17 : s7.getReg .x17 = BitVec.ofNat 64 (dpCnt 43 41 11 1 s0) := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd2Sym.res, RegFile.get, E.eval]; exact hs6_17
  have hs7_23 : s7.getReg .x23 = BitVec.ofNat 64 s0 := by rw [SymState.toState_getReg]; dsimp only [uwmBsLd2Sym.res, RegFile.get, E.eval]; exact hs6_23
  -- 5. Dispatch cL ∈ {0, 1, 2} (`54..79`)
  set cnt0 := mitmCnt0 43 41 11 11 2 398 s0
  set cnt1 := mitmCnt1 43 41 11 11 2 398 s0
  have hsp_eq := mitmSplit_from_cumA hly hly2 hs0_lt hs0_le hs0_gt
  dsimp only at hsp_eq
  have hl0_64 : dpCnt 43 41 11 0 s0 < 2 ^ 64 := lt_trans (dpCnt_zero_lt_pow63 (by decide) (by decide) (by decide)) (by decide)
  have hr2_64 : dpAtMost 43 41 11 2 s1_idx < 2 ^ 64 := lt_trans (dpAtMost_lt_pow63 (by decide) (by decide) (by decide)) (by decide)
  have hl1_64 : dpCnt 43 41 11 1 s0 < 2 ^ 64 := lt_trans (dpCnt_one_lt_pow63 (by decide) (by decide) (by decide)) (by decide)
  have hr1_64 : dpAtMost 43 41 11 1 s1_idx < 2 ^ 64 := lt_trans (dpAtMost_lt_pow63 (by decide) (by decide) (by decide)) (by decide)
  have hcnt0_128 : cnt0 < 2 ^ 128 := by
    have : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [this]; exact Nat.mul_lt_mul_of_lt_of_lt hl0_64 hr2_64
  have hcnt1_128 : cnt1 < 2 ^ 128 := by
    have : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [this]; simp only [cnt1, mitmCnt1, show 1 ≤ 2 by decide, ↓reduceIte]; exact Nat.mul_lt_mul_of_lt_of_lt hl1_64 hr1_64
  have hrem_hi : rem / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hrem_128)
  have hcnt0_hi : cnt0 / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hcnt0_128)
  have hcnt1_hi : cnt1 / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hcnt1_128)
  have hsteps_to_7 := (((((hstJ.trans hblkBI).trans hstepsB).trans hblkRem).trans hblkL0).trans hblkL1).trans hblkL2
  have hcyc_to_7 : 1 + uwmBsInitSym.res.cycles + cycB + uwmBsRemSym.res.cycles +
      uwmBsLd0Sym.res.cycles + uwmBsLd1Sym.res.cycles + uwmBsLd2Sym.res.cycles ≤ 18000 := by
    dsimp only [uwmBsInitSym.res, uwmBsRemSym.res, uwmBsLd0Sym.res, uwmBsLd1Sym.res, uwmBsLd2Sym.res]; omega
  -- 5a. C0p (`54..56`)
  have hblkC0p := symRun_reloc uwmBsC0pSym uwmIndepBsC0p (CodeAt.sub hcodeA 54 3 (by decide)) s7 hs7_pc (by trivial)
  set s8 := uwmBsC0pSym.res.st.toState s7 (uwmBsC0pSym.res.pc.eval s7 + ((baseA + 0xd8#64) - 0x1000#64))
  have hs8_m : MemEqOutside [] s7 s8 := memEqOutside_of_sym_empty uwmMemBsC0p s7 _
  have hs8_pr : RegsPreserved [.x29, .x30] s7 s8 := regsPreserved_of_sym uwmPresBsC0p s7 _
  have hs8_29 : s8.getReg .x29 = BitVec.ofNat 64 cnt0 := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsC0pSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs7_16, hs7_12]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt hl0_64, bv_ofNat_toNat_of_lt hr2_64, BitVec.toNat_ofNat]; rfl
  have hs8_30 : s8.getReg .x30 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by
    rw [SymState.toState_getReg]; dsimp only [uwmBsC0pSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs7_16, hs7_12]; apply BitVec.eq_of_toNat_eq
    rw [sg_mulhu_toNat, bv_ofNat_toNat_of_lt hl0_64, bv_ofNat_toNat_of_lt hr2_64, bv_ofNat_toNat_of_lt hcnt0_hi]; rfl
  have hhi0_ult : BitVec.ult (s7.getReg .x11) (s8.getReg .x30) = true ↔ rem / 2 ^ 64 < cnt0 / 2 ^ 64 := by
    rw [bv_ult_iff, hs7_11, hs8_30, bv_ofNat_toNat_of_lt hrem_hi, bv_ofNat_toNat_of_lt hcnt0_hi]
  have hhi0_eq : (s7.getReg .x11 == s8.getReg .x30) = true ↔ rem / 2 ^ 64 = cnt0 / 2 ^ 64 := by
    rw [beq_iff_eq, hs7_11, hs8_30]
    constructor
    · intro heq; have := congrArg BitVec.toNat heq; rwa [bv_ofNat_toNat_of_lt hrem_hi, bv_ofNat_toNat_of_lt hcnt0_hi] at this
    · intro heq; rw [heq]
  have hlo0_ult : BitVec.ult (s7.getReg .x10) (s8.getReg .x29) = true ↔ rem % 2 ^ 64 < cnt0 % 2 ^ 64 := by
    rw [bv_ult_iff, hs7_10, hs8_29, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  -- Helper for hit_c0 (`75..76`)
  have hhit0 : ∀ (sH : MachineState), rem < cnt0 → sH.pc = baseA + 0x12c#64 →
      RegsPreserved uwmSplitKeepClob s1 sH → MemEqOutside [] s1 sH →
      sH.getReg .x23 = BitVec.ofNat 64 s0 → sH.getReg .x10 = BitVec.ofNat 64 rem →
      sH.getReg .x11 = BitVec.ofNat 64 (rem / 2 ^ 64) → sH.getReg .x12 = BitVec.ofNat 64 (dpAtMost 43 41 11 2 s1_idx) →
      ∃ t, Steps image sH 2 2 t ∧ t.pc = SG_PC_unrank_wots_mitm + 0x1f0#64 ∧
        RegsPreserved uwmSplitKeepClob s1 t ∧ MemEqOutside [] s1 t ∧
        t.getReg .x23 = BitVec.ofNat 64 (mitmSplit ly rank).1 ∧
        t.getReg .x24 = BitVec.ofNat 64 (mitmSplit ly rank).2.1 ∧
        t.getReg .x10 = BitVec.ofNat 64 (mitmSplit ly rank).2.2.1 ∧
        t.getReg .x11 = BitVec.ofNat 64 ((mitmSplit ly rank).2.2.1 / 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 (mitmSplit ly rank).2.2.2 := by
    intro sH hlt0 hHpc hHpr hHm hH23 hH10 hH11 hH12
    have hblk := symRun_reloc uwmBsHit0Sym uwmIndepBsHit0 (CodeAt.sub hcodeA 75 2 (by decide)) sH hHpc (by trivial)
    set t := uwmBsHit0Sym.res.st.toState sH (uwmBsHit0Sym.res.pc.eval sH + ((baseA + 0x12c#64) - 0x1000#64))
    have htpc : t.pc = SG_PC_unrank_wots_mitm + 0x1f0#64 := by
      rw [SymState.toState_pc]; dsimp only [uwmBsHit0Sym.res, E.eval, baseA]; decide
    have hpr : RegsPreserved [.x24] sH t := regsPreserved_of_sym uwmPresBsHit0 sH _
    refine ⟨t, hblk, htpc, hHpr.sgComp (hpr.sgWeaken (by decide)), hHm.trans (memEqOutside_of_sym_empty uwmMemBsHit0 sH _),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp_eq, if_pos hlt0]; exact (hpr .x23 (by simp)).trans hH23
    · rw [hsp_eq, if_pos hlt0]; rw [SymState.toState_getReg]; rfl
    · rw [hsp_eq, if_pos hlt0]; exact (hpr .x10 (by simp)).trans hH10
    · rw [hsp_eq, if_pos hlt0]; exact (hpr .x11 (by simp)).trans hH11
    · rw [hsp_eq, if_pos hlt0]; exact (hpr .x12 (by simp)).trans hH12
  by_cases hlt0 : rem < cnt0
  · rcases (u128_lt_hi_lo hrem_128 hcnt0_128).mp hlt0 with hlt_hi | ⟨heq_hi, hlt_lo⟩
    · have hs8_pc : s8.pc = baseA + 0x12c#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsC0pSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; change BitVec.ult (s7.getReg .x11) (s8.getReg .x30) = true; exact hhi0_ult.mpr hlt_hi)]
        dsimp only [E.eval]; exact bv_reloc_off baseA 0xd8#64 0x1054#64 0x12c#64 (by decide)
      obtain ⟨t, hstH, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩ :=
        hhit0 s8 hlt0 hs8_pc (hs7_pres.sgComp (hs8_pr.sgWeaken (by decide))) (hs7_mem.trans hs8_m)
          ((hs8_pr .x23 (by simp)).trans hs7_23) ((hs8_pr .x10 (by simp)).trans hs7_10)
          ((hs8_pr .x11 (by simp)).trans hs7_11) ((hs8_pr .x12 (by simp)).trans hs7_12)
      exact ⟨_, _, t, (hsteps_to_7.trans hblkC0p).trans hstH, by dsimp only [uwmBsC0pSym.res]; omega, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩
    · have hs8_pc : s8.pc = baseA + 0xe4#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsC0pSym.res]
        rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; change BitVec.ult (s7.getReg .x11) (s8.getReg .x30) ≠ true; exact mt hhi0_ult.mp (by omega)))]
        dsimp only [E.eval]; exact bv_reloc_off baseA 0xd8#64 0x100c#64 0xe4#64 (by decide)
      have hblkC0a := symRun_reloc uwmBsC0aSym uwmIndepBsC0a (CodeAt.sub hcodeA 57 1 (by decide)) s8 hs8_pc (by trivial)
      set s8a := uwmBsC0aSym.res.st.toState s8 (uwmBsC0aSym.res.pc.eval s8 + ((baseA + 0xe4#64) - 0x1000#64))
      have hs8a_pr : RegsPreserved [] s8 s8a := regsPreserved_of_sym uwmPresBsC0a s8 _
      have hs8a_pc : s8a.pc = baseA + 0xe8#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsC0aSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs8_pr .x11 (by simp), bne_eq_false_iff_eq]; exact beq_iff_eq.mp (hhi0_eq.mpr heq_hi))]
        dsimp only [E.eval]; exact bv_reloc_off baseA 0xe4#64 0x1004#64 0xe8#64 (by decide)
      have hblkC0b := symRun_reloc uwmBsC0bSym uwmIndepBsC0b (CodeAt.sub hcodeA 58 1 (by decide)) s8a hs8a_pc (by trivial)
      set s8b := uwmBsC0bSym.res.st.toState s8a (uwmBsC0bSym.res.pc.eval s8a + ((baseA + 0xe8#64) - 0x1000#64))
      have hs8b_pr : RegsPreserved [] s8a s8b := regsPreserved_of_sym uwmPresBsC0b s8a _
      have hs8b_pc : s8b.pc = baseA + 0x12c#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsC0bSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs8a_pr .x10 (by simp), hs8a_pr .x29 (by simp), hs8_pr .x10 (by simp)]; exact hlo0_ult.mpr hlt_lo)]
        dsimp only [E.eval]; exact bv_reloc_off baseA 0xe8#64 0x1044#64 0x12c#64 (by decide)
      have hpr8b : RegsPreserved uwmSplitKeepClob s1 s8b :=
        ((hs7_pres.sgComp (hs8_pr.sgWeaken (by decide))).sgComp (hs8a_pr.sgWeaken (by simp))).sgComp (hs8b_pr.sgWeaken (by simp))
      have hm8b : MemEqOutside [] s1 s8b :=
        ((hs7_mem.trans hs8_m).trans (memEqOutside_of_sym_empty uwmMemBsC0a s8 _)).trans (memEqOutside_of_sym_empty uwmMemBsC0b s8a _)
      obtain ⟨t, hstH, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩ :=
        hhit0 s8b hlt0 hs8b_pc hpr8b hm8b
          ((hs8b_pr .x23 (by simp)).trans ((hs8a_pr .x23 (by simp)).trans ((hs8_pr .x23 (by simp)).trans hs7_23)))
          ((hs8b_pr .x10 (by simp)).trans ((hs8a_pr .x10 (by simp)).trans ((hs8_pr .x10 (by simp)).trans hs7_10)))
          ((hs8b_pr .x11 (by simp)).trans ((hs8a_pr .x11 (by simp)).trans ((hs8_pr .x11 (by simp)).trans hs7_11)))
          ((hs8b_pr .x12 (by simp)).trans ((hs8a_pr .x12 (by simp)).trans ((hs8_pr .x12 (by simp)).trans hs7_12)))
      exact ⟨_, _, t, (((hsteps_to_7.trans hblkC0p).trans hblkC0a).trans hblkC0b).trans hstH,
        by dsimp only [uwmBsC0pSym.res, uwmBsC0aSym.res, uwmBsC0bSym.res]; omega, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩
  · -- rem ≥ cnt0 -> reach sub_c0 (+0xec)
    have hto_sub0 : ∃ stC cycC sA, Steps image s8 stC cycC sA ∧ cycC ≤ 2 ∧ sA.pc = baseA + 0xec#64 ∧
        RegsPreserved [] s8 sA ∧ MemEqOutside [] s8 sA := by
      have hnot_hi : ¬ rem / 2 ^ 64 < cnt0 / 2 ^ 64 := fun h => hlt0 ((u128_lt_hi_lo hrem_128 hcnt0_128).mpr (Or.inl h))
      have hs8_pc : s8.pc = baseA + 0xe4#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsC0pSym.res]
        rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; change BitVec.ult (s7.getReg .x11) (s8.getReg .x30) ≠ true; exact mt hhi0_ult.mp hnot_hi))]
        dsimp only [E.eval]; exact bv_reloc_off baseA 0xd8#64 0x100c#64 0xe4#64 (by decide)
      have hblkC0a := symRun_reloc uwmBsC0aSym uwmIndepBsC0a (CodeAt.sub hcodeA 57 1 (by decide)) s8 hs8_pc (by trivial)
      set s8a := uwmBsC0aSym.res.st.toState s8 (uwmBsC0aSym.res.pc.eval s8 + ((baseA + 0xe4#64) - 0x1000#64))
      have hs8a_pr : RegsPreserved [] s8 s8a := regsPreserved_of_sym uwmPresBsC0a s8 _
      have hs8a_m : MemEqOutside [] s8 s8a := memEqOutside_of_sym_empty uwmMemBsC0a s8 _
      by_cases heq_hi : rem / 2 ^ 64 = cnt0 / 2 ^ 64
      · have hnot_lo : ¬ rem % 2 ^ 64 < cnt0 % 2 ^ 64 := fun h => hlt0 ((u128_lt_hi_lo hrem_128 hcnt0_128).mpr (Or.inr ⟨heq_hi, h⟩))
        have hs8a_pc : s8a.pc = baseA + 0xe8#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmBsC0aSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs8_pr .x11 (by simp), bne_eq_false_iff_eq]; exact beq_iff_eq.mp (hhi0_eq.mpr heq_hi))]
          dsimp only [E.eval]; exact bv_reloc_off baseA 0xe4#64 0x1004#64 0xe8#64 (by decide)
        have hblkC0b := symRun_reloc uwmBsC0bSym uwmIndepBsC0b (CodeAt.sub hcodeA 58 1 (by decide)) s8a hs8a_pc (by trivial)
        set s8b := uwmBsC0bSym.res.st.toState s8a (uwmBsC0bSym.res.pc.eval s8a + ((baseA + 0xe8#64) - 0x1000#64))
        have hs8b_pc : s8b.pc = baseA + 0xec#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmBsC0bSym.res]
          rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval]; rw [hs8a_pr .x10 (by simp), hs8a_pr .x29 (by simp), hs8_pr .x10 (by simp)]; exact mt hlo0_ult.mp hnot_lo))]
          dsimp only [E.eval]; exact bv_reloc_off baseA 0xe8#64 0x1004#64 0xec#64 (by decide)
        exact ⟨_, _, s8b, hblkC0a.trans hblkC0b, by dsimp only [uwmBsC0aSym.res, uwmBsC0bSym.res]; decide, hs8b_pc,
          hs8a_pr.sgComp (regsPreserved_of_sym uwmPresBsC0b s8a _), hs8a_m.trans (memEqOutside_of_sym_empty uwmMemBsC0b s8a _)⟩
      · have hs8a_pc : s8a.pc = baseA + 0xec#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmBsC0aSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs8_pr .x11 (by simp), bne_iff_ne, ne_eq]
                                  exact fun heq => heq_hi (hhi0_eq.mp (beq_iff_eq.mpr heq)))]
          dsimp only [E.eval]; exact bv_reloc_off baseA 0xe4#64 0x1008#64 0xec#64 (by decide)
        exact ⟨_, _, s8a, hblkC0a, by dsimp only [uwmBsC0aSym.res]; decide, hs8a_pc, hs8a_pr, hs8a_m⟩
    obtain ⟨stC0, cycC0, sA, hstC0, hcycC0, hsApc, hsApr, hsAm⟩ := hto_sub0
    -- 5b. Sub0 + cnt1 (`59..65`)
    have hblkS0 := symRun_reloc uwmBsSub0Sym uwmIndepBsSub0 (CodeAt.sub hcodeA 59 7 (by decide)) sA hsApc (by trivial)
    set sB := uwmBsSub0Sym.res.st.toState sA (uwmBsSub0Sym.res.pc.eval sA + ((baseA + 0xec#64) - 0x1000#64))
    have hsBm : MemEqOutside [] sA sB := memEqOutside_of_sym_empty uwmMemBsSub0 sA _
    have hsBpr : RegsPreserved [.x10, .x11, .x28, .x29, .x30] sA sB := regsPreserved_of_sym uwmPresBsSub0 sA _
    set rem1 := rem - cnt0
    have hrem1_128 : rem1 < 2 ^ 128 := by omega
    have hrem1_hi : rem1 / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hrem1_128)
    have hsub0 := u128_sub_words (r := rem) (c := cnt0) (by omega) hrem_128
    have hsA_10 : sA.getReg .x10 = BitVec.ofNat 64 rem := (hsApr .x10 (by simp)).trans ((hs8_pr .x10 (by simp)).trans hs7_10)
    have hsA_11 : sA.getReg .x11 = BitVec.ofNat 64 (rem / 2 ^ 64) := (hsApr .x11 (by simp)).trans ((hs8_pr .x11 (by simp)).trans hs7_11)
    have hsA_29 : sA.getReg .x29 = BitVec.ofNat 64 cnt0 := (hsApr .x29 (by simp)).trans hs8_29
    have hsA_30 : sA.getReg .x30 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := (hsApr .x30 (by simp)).trans hs8_30
    have hsA_13 : sA.getReg .x13 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := (hsApr .x13 (by simp)).trans ((hs8_pr .x13 (by simp)).trans hs7_13)
    have hsA_14 : sA.getReg .x14 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_idx) := (hsApr .x14 (by simp)).trans ((hs8_pr .x14 (by simp)).trans hs7_14)
    have hsA_17 : sA.getReg .x17 = BitVec.ofNat 64 (dpCnt 43 41 11 1 s0) := (hsApr .x17 (by simp)).trans ((hs8_pr .x17 (by simp)).trans hs7_17)
    have hsA_23 : sA.getReg .x23 = BitVec.ofNat 64 s0 := (hsApr .x23 (by simp)).trans ((hs8_pr .x23 (by simp)).trans hs7_23)
    have hsB_10 : sB.getReg .x10 = BitVec.ofNat 64 rem1 := by
      rw [SymState.toState_getReg]; dsimp only [uwmBsSub0Sym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hsA_10, hsA_29]; exact hsub0.1
    have hsB_11 : sB.getReg .x11 = BitVec.ofNat 64 (rem1 / 2 ^ 64) := by
      rw [SymState.toState_getReg]
      change sA.getReg .x11 - sA.getReg .x30 - (if BitVec.ult (sA.getReg .x10) (sA.getReg .x29) then 1#64 else 0#64) = _
      rw [hsA_10, hsA_11, hsA_29, hsA_30]; exact hsub0.2
    have hsB_29 : sB.getReg .x29 = BitVec.ofNat 64 cnt1 := by
      rw [SymState.toState_getReg]; dsimp only [uwmBsSub0Sym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hsA_17, hsA_14]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt hl1_64, bv_ofNat_toNat_of_lt hr1_64, BitVec.toNat_ofNat]
      simp [cnt1, mitmCnt1, s1_idx]
    have hsB_30 : sB.getReg .x30 = BitVec.ofNat 64 (cnt1 / 2 ^ 64) := by
      rw [SymState.toState_getReg]; dsimp only [uwmBsSub0Sym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hsA_17, hsA_14]; apply BitVec.eq_of_toNat_eq
      rw [sg_mulhu_toNat, bv_ofNat_toNat_of_lt hl1_64, bv_ofNat_toNat_of_lt hr1_64, bv_ofNat_toNat_of_lt hcnt1_hi]
      simp [cnt1, mitmCnt1, s1_idx]
    have hhi1_ult : BitVec.ult (sB.getReg .x11) (sB.getReg .x30) = true ↔ rem1 / 2 ^ 64 < cnt1 / 2 ^ 64 := by
      rw [bv_ult_iff, hsB_11, hsB_30, bv_ofNat_toNat_of_lt hrem1_hi, bv_ofNat_toNat_of_lt hcnt1_hi]
    have hhi1_eq : (sB.getReg .x11 == sB.getReg .x30) = true ↔ rem1 / 2 ^ 64 = cnt1 / 2 ^ 64 := by
      rw [beq_iff_eq, hsB_11, hsB_30]
      constructor
      · intro heq; have := congrArg BitVec.toNat heq; rwa [bv_ofNat_toNat_of_lt hrem1_hi, bv_ofNat_toNat_of_lt hcnt1_hi] at this
      · intro heq; rw [heq]
    have hlo1_ult : BitVec.ult (sB.getReg .x10) (sB.getReg .x29) = true ↔ rem1 % 2 ^ 64 < cnt1 % 2 ^ 64 := by
      rw [bv_ult_iff, hsB_10, hsB_29, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hsteps_to_B := ((hsteps_to_7.trans hblkC0p).trans hstC0).trans hblkS0
    have hpr_1_B : RegsPreserved uwmSplitKeepClob s1 sB :=
      ((hs7_pres.sgComp (hs8_pr.sgWeaken (by decide))).sgComp (hsApr.sgWeaken (by simp))).sgComp (hsBpr.sgWeaken (by decide))
    have hm_1_B : MemEqOutside [] s1 sB := ((hs7_mem.trans hs8_m).trans hsAm).trans hsBm
    have hhit1 : ∀ (sH : MachineState), rem1 < cnt1 → sH.pc = baseA + 0x134#64 →
        RegsPreserved uwmSplitKeepClob s1 sH → MemEqOutside [] s1 sH →
        sH.getReg .x23 = BitVec.ofNat 64 s0 → sH.getReg .x10 = BitVec.ofNat 64 rem1 →
        sH.getReg .x11 = BitVec.ofNat 64 (rem1 / 2 ^ 64) → sH.getReg .x14 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_idx) →
        ∃ t, Steps image sH 3 3 t ∧ t.pc = SG_PC_unrank_wots_mitm + 0x1f0#64 ∧
          RegsPreserved uwmSplitKeepClob s1 t ∧ MemEqOutside [] s1 t ∧
          t.getReg .x23 = BitVec.ofNat 64 (mitmSplit ly rank).1 ∧
          t.getReg .x24 = BitVec.ofNat 64 (mitmSplit ly rank).2.1 ∧
          t.getReg .x10 = BitVec.ofNat 64 (mitmSplit ly rank).2.2.1 ∧
          t.getReg .x11 = BitVec.ofNat 64 ((mitmSplit ly rank).2.2.1 / 2 ^ 64) ∧
          t.getReg .x12 = BitVec.ofNat 64 (mitmSplit ly rank).2.2.2 := by
      intro sH hlt1 hHpc hHpr hHm hH23 hH10 hH11 hH14
      have hblk := symRun_reloc uwmBsHit1Sym uwmIndepBsHit1 (CodeAt.sub hcodeA 77 3 (by decide)) sH hHpc (by trivial)
      set t := uwmBsHit1Sym.res.st.toState sH (uwmBsHit1Sym.res.pc.eval sH + ((baseA + 0x134#64) - 0x1000#64))
      have htpc : t.pc = SG_PC_unrank_wots_mitm + 0x1f0#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsHit1Sym.res, E.eval, baseA]; decide
      have hpr : RegsPreserved [.x12, .x24] sH t := regsPreserved_of_sym uwmPresBsHit1 sH _
      refine ⟨t, hblk, htpc, hHpr.sgComp (hpr.sgWeaken (by decide)), hHm.trans (memEqOutside_of_sym_empty uwmMemBsHit1 sH _),
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsp_eq, if_neg hlt0, if_pos hlt1]; exact (hpr .x23 (by simp)).trans hH23
      · rw [hsp_eq, if_neg hlt0, if_pos hlt1]; rw [SymState.toState_getReg]; rfl
      · rw [hsp_eq, if_neg hlt0, if_pos hlt1]; exact (hpr .x10 (by simp)).trans hH10
      · rw [hsp_eq, if_neg hlt0, if_pos hlt1]; exact (hpr .x11 (by simp)).trans hH11
      · rw [hsp_eq, if_neg hlt0, if_pos hlt1]; rw [SymState.toState_getReg]; dsimp only [uwmBsHit1Sym.res, RegFile.get, E.eval]; exact hH14
    by_cases hlt1 : rem1 < cnt1
    · rcases (u128_lt_hi_lo hrem1_128 hcnt1_128).mp hlt1 with hlt_hi | ⟨heq_hi, hlt_lo⟩
      · have hsB_pc : sB.pc = baseA + 0x134#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmBsSub0Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; change BitVec.ult (sB.getReg .x11) (sB.getReg .x30) = true; exact hhi1_ult.mpr hlt_hi)]
          dsimp only [E.eval]; exact bv_reloc_off baseA 0xec#64 0x1048#64 0x134#64 (by decide)
        obtain ⟨t, hstH, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩ :=
          hhit1 sB hlt1 hsB_pc hpr_1_B hm_1_B ((hsBpr .x23 (by simp)).trans hsA_23) hsB_10 hsB_11 ((hsBpr .x14 (by simp)).trans hsA_14)
        exact ⟨_, _, t, hsteps_to_B.trans hstH, by dsimp only [uwmBsC0pSym.res, uwmBsSub0Sym.res]; omega, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩
      · have hsB_pc : sB.pc = baseA + 0x108#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmBsSub0Sym.res]
          rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; change BitVec.ult (sB.getReg .x11) (sB.getReg .x30) ≠ true; exact mt hhi1_ult.mp (by omega)))]
          dsimp only [E.eval]; exact bv_reloc_off baseA 0xec#64 0x101c#64 0x108#64 (by decide)
        have hblkC1a := symRun_reloc uwmBsC1aSym uwmIndepBsC1a (CodeAt.sub hcodeA 66 1 (by decide)) sB hsB_pc (by trivial)
        set sC := uwmBsC1aSym.res.st.toState sB (uwmBsC1aSym.res.pc.eval sB + ((baseA + 0x108#64) - 0x1000#64))
        have hsCpr : RegsPreserved [] sB sC := regsPreserved_of_sym uwmPresBsC1a sB _
        have hsC_pc : sC.pc = baseA + 0x10c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmBsC1aSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [bne_eq_false_iff_eq]; exact beq_iff_eq.mp (hhi1_eq.mpr heq_hi))]
          dsimp only [E.eval]; exact bv_reloc_off baseA 0x108#64 0x1004#64 0x10c#64 (by decide)
        have hblkC1b := symRun_reloc uwmBsC1bSym uwmIndepBsC1b (CodeAt.sub hcodeA 67 1 (by decide)) sC hsC_pc (by trivial)
        set sD := uwmBsC1bSym.res.st.toState sC (uwmBsC1bSym.res.pc.eval sC + ((baseA + 0x10c#64) - 0x1000#64))
        have hsDpr : RegsPreserved [] sC sD := regsPreserved_of_sym uwmPresBsC1b sC _
        have hsD_pc : sD.pc = baseA + 0x134#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmBsC1bSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hsCpr .x10 (by simp), hsCpr .x29 (by simp)]; exact hlo1_ult.mpr hlt_lo)]
          dsimp only [E.eval]; exact bv_reloc_off baseA 0x10c#64 0x1028#64 0x134#64 (by decide)
        obtain ⟨t, hstH, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩ :=
          hhit1 sD hlt1 hsD_pc ((hpr_1_B.sgComp (hsCpr.sgWeaken (by simp))).sgComp (hsDpr.sgWeaken (by simp)))
            ((hm_1_B.trans (memEqOutside_of_sym_empty uwmMemBsC1a sB _)).trans (memEqOutside_of_sym_empty uwmMemBsC1b sC _))
            ((hsDpr .x23 (by simp)).trans ((hsCpr .x23 (by simp)).trans ((hsBpr .x23 (by simp)).trans hsA_23)))
            ((hsDpr .x10 (by simp)).trans ((hsCpr .x10 (by simp)).trans hsB_10))
            ((hsDpr .x11 (by simp)).trans ((hsCpr .x11 (by simp)).trans hsB_11))
            ((hsDpr .x14 (by simp)).trans ((hsCpr .x14 (by simp)).trans ((hsBpr .x14 (by simp)).trans hsA_14)))
        exact ⟨_, _, t, ((hsteps_to_B.trans hblkC1a).trans hblkC1b).trans hstH,
          by dsimp only [uwmBsC0pSym.res, uwmBsSub0Sym.res, uwmBsC1aSym.res, uwmBsC1bSym.res]; omega,
          htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩
    · -- rem1 ≥ cnt1 -> cL = 2: reach sub_c1 (+0x110)
      have hto_sub1 : ∃ stC cycC sC, Steps image sB stC cycC sC ∧ cycC ≤ 2 ∧ sC.pc = baseA + 0x110#64 ∧
          RegsPreserved [] sB sC ∧ MemEqOutside [] sB sC := by
        have hnot_hi : ¬ rem1 / 2 ^ 64 < cnt1 / 2 ^ 64 := fun h => hlt1 ((u128_lt_hi_lo hrem1_128 hcnt1_128).mpr (Or.inl h))
        have hsB_pc : sB.pc = baseA + 0x108#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmBsSub0Sym.res]
          rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; change BitVec.ult (sB.getReg .x11) (sB.getReg .x30) ≠ true; exact mt hhi1_ult.mp hnot_hi))]
          dsimp only [E.eval]; exact bv_reloc_off baseA 0xec#64 0x101c#64 0x108#64 (by decide)
        have hblkC1a := symRun_reloc uwmBsC1aSym uwmIndepBsC1a (CodeAt.sub hcodeA 66 1 (by decide)) sB hsB_pc (by trivial)
        set sC := uwmBsC1aSym.res.st.toState sB (uwmBsC1aSym.res.pc.eval sB + ((baseA + 0x108#64) - 0x1000#64))
        have hsCpr : RegsPreserved [] sB sC := regsPreserved_of_sym uwmPresBsC1a sB _
        have hsCm : MemEqOutside [] sB sC := memEqOutside_of_sym_empty uwmMemBsC1a sB _
        by_cases heq_hi : rem1 / 2 ^ 64 = cnt1 / 2 ^ 64
        · have hnot_lo : ¬ rem1 % 2 ^ 64 < cnt1 % 2 ^ 64 := fun h => hlt1 ((u128_lt_hi_lo hrem1_128 hcnt1_128).mpr (Or.inr ⟨heq_hi, h⟩))
          have hsC_pc : sC.pc = baseA + 0x10c#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsC1aSym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [bne_eq_false_iff_eq]; exact beq_iff_eq.mp (hhi1_eq.mpr heq_hi))]
            dsimp only [E.eval]; exact bv_reloc_off baseA 0x108#64 0x1004#64 0x10c#64 (by decide)
          have hblkC1b := symRun_reloc uwmBsC1bSym uwmIndepBsC1b (CodeAt.sub hcodeA 67 1 (by decide)) sC hsC_pc (by trivial)
          set sD := uwmBsC1bSym.res.st.toState sC (uwmBsC1bSym.res.pc.eval sC + ((baseA + 0x10c#64) - 0x1000#64))
          have hsD_pc : sD.pc = baseA + 0x110#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsC1bSym.res]
            rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval]; rw [hsCpr .x10 (by simp), hsCpr .x29 (by simp)]; exact mt hlo1_ult.mp hnot_lo))]
            dsimp only [E.eval]; exact bv_reloc_off baseA 0x10c#64 0x1004#64 0x110#64 (by decide)
          exact ⟨_, _, sD, hblkC1a.trans hblkC1b, by dsimp only [uwmBsC1aSym.res, uwmBsC1bSym.res]; decide, hsD_pc,
            hsCpr.sgComp (regsPreserved_of_sym uwmPresBsC1b sC _), hsCm.trans (memEqOutside_of_sym_empty uwmMemBsC1b sC _)⟩
        · have hsC_pc : sC.pc = baseA + 0x110#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmBsC1aSym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [bne_iff_ne, ne_eq]
                                    exact fun heq => heq_hi (hhi1_eq.mp (beq_iff_eq.mpr heq)))]
            dsimp only [E.eval]; exact bv_reloc_off baseA 0x108#64 0x1008#64 0x110#64 (by decide)
          exact ⟨_, _, sC, hblkC1a, by dsimp only [uwmBsC1aSym.res]; decide, hsC_pc, hsCpr, hsCm⟩
      obtain ⟨stC1, cycC1, sC, hstC1, hcycC1, hsCpc, hsCpr, hsCm⟩ := hto_sub1
      -- Sub1 + s8=2, a2=a3, j 0x2098 (`68..74`)
      have hblkS1 := symRun_reloc uwmBsSub1Sym uwmIndepBsSub1 (CodeAt.sub hcodeA 68 7 (by decide)) sC hsCpc (by trivial)
      set t := uwmBsSub1Sym.res.st.toState sC (uwmBsSub1Sym.res.pc.eval sC + ((baseA + 0x110#64) - 0x1000#64))
      have htpc : t.pc = SG_PC_unrank_wots_mitm + 0x1f0#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmBsSub1Sym.res, E.eval, baseA]; decide
      have htprC : RegsPreserved [.x10, .x11, .x12, .x24, .x28] sC t := regsPreserved_of_sym uwmPresBsSub1 sC _
      have hsub1 := u128_sub_words (r := rem1) (c := cnt1) (by omega) hrem1_128
      have hsC_10 : sC.getReg .x10 = BitVec.ofNat 64 rem1 := (hsCpr .x10 (by simp)).trans hsB_10
      have hsC_11 : sC.getReg .x11 = BitVec.ofNat 64 (rem1 / 2 ^ 64) := (hsCpr .x11 (by simp)).trans hsB_11
      have hsC_29 : sC.getReg .x29 = BitVec.ofNat 64 cnt1 := (hsCpr .x29 (by simp)).trans hsB_29
      have hsC_30 : sC.getReg .x30 = BitVec.ofNat 64 (cnt1 / 2 ^ 64) := (hsCpr .x30 (by simp)).trans hsB_30
      have hsC_13 : sC.getReg .x13 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := (hsCpr .x13 (by simp)).trans ((hsBpr .x13 (by simp)).trans hsA_13)
      have hsC_23 : sC.getReg .x23 = BitVec.ofNat 64 s0 := (hsCpr .x23 (by simp)).trans ((hsBpr .x23 (by simp)).trans hsA_23)
      refine ⟨_, _, t, (hsteps_to_B.trans hstC1).trans hblkS1,
        by dsimp only [uwmBsC0pSym.res, uwmBsSub0Sym.res, uwmBsSub1Sym.res]; omega,
        htpc, (hpr_1_B.sgComp (hsCpr.sgWeaken (by simp))).sgComp (htprC.sgWeaken (by decide)),
        (hm_1_B.trans hsCm).trans (memEqOutside_of_sym_empty uwmMemBsSub1 sC _), ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsp_eq, if_neg hlt0, if_neg hlt1]; exact (htprC .x23 (by simp)).trans hsC_23
      · rw [hsp_eq, if_neg hlt0, if_neg hlt1]; rw [SymState.toState_getReg]; rfl
      · rw [hsp_eq, if_neg hlt0, if_neg hlt1]; rw [SymState.toState_getReg]; dsimp only [uwmBsSub1Sym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hsC_10, hsC_29]; exact hsub1.1
      · rw [hsp_eq, if_neg hlt0, if_neg hlt1]; rw [SymState.toState_getReg]
        change sC.getReg .x11 - sC.getReg .x30 - (if BitVec.ult (sC.getReg .x10) (sC.getReg .x29) then 1#64 else 0#64) = _
        rw [hsC_10, hsC_11, hsC_29, hsC_30]; exact hsub1.2
      · rw [hsp_eq, if_neg hlt0, if_neg hlt1]; rw [SymState.toState_getReg]; dsimp only [uwmBsSub1Sym.res, RegFile.get, E.eval]
        exact hsC_13

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsSplitBsearch
