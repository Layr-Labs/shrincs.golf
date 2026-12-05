import ShrincsGolf
import ShrincsGolfCandidate.V3.BgsCode
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ShrincsGolfCandidate.V3.NumericBounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# V3 Heterogeneous Two-Block Constant-Sum BGS-CC Occupancy & Coverage Bound

Interface module for V3 (`S = 2,944 B`, `u = 4`, `T = 419 * 2^28`, `r = 8`, `q_s ≤ 2^40`):
- Rounds `0..6` (`L = 6`, 64 leaves): `c6 = [4, 5, 5 | 6, 7, 7, 11]`, `E_A6 = 5 (N_A6 = 20)`,
  `E_B6 = 14 (N_B6 = 324)`, `N6 = 7,640`.
- Round `7` (`L = 5`, 32 leaves): `c5 = [5, 6, 7 | 8, 10, 13]`, `E_A5 = 8 (N_A5 = 35)`,
  `E_B5 = 16 (N_B5 = 90)`, `N5 = 3,150`.

Provides:
1. Exact per-coordinate, per-round (`L = 6` and `L = 5`), and 8-round BGS-CC coverage predicates (`bgsCovered`).
2. `Fintype HMsgDecoded`, `SampleableType HMsgDecoded`, and exact uniformity of `decodeHMsg` conditioned on `hmsgAccept`.
3. Exact 8-round DP bound proving `Pr[hmsgAccept x ∧ bgsCovered hist (decodeHMsg x)] ≤ 1 / 2^128` for all `n ≤ 2^40`.
-/

namespace ShrincsGolfCandidate.V3.BgsOccupancy

open ShrincsGolf OracleComp OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.V3.BgsCode
open scoped ENNReal

/-- Equivalence exposing `HMsgDecoded` as a finite product type. -/
def hmsgDecodedEquiv :
    HMsgDecoded ≃
      Fin HT_TOTAL_TREES × Fin 16 × (Fin 7 → Fin 64) × Fin 32 × (Fin 7 → Fin 6804) × Fin 3404 where
  toFun d := (d.treeIdx, d.uIdx, d.leaves6, d.leaf7, d.cws6, d.cw7)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv d := by cases d; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _⟩; rfl

noncomputable instance : Fintype HMsgDecoded :=
  Fintype.ofEquiv _ hmsgDecodedEquiv.symm

instance : Inhabited HMsgDecoded :=
  ⟨⟨⟨0, by unfold HT_TOTAL_TREES; decide⟩, ⟨0, by decide⟩,
    fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩,
    fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

instance : NeZero HT_TOTAL_TREES := ⟨by unfold HT_TOTAL_TREES; decide⟩

noncomputable instance : SampleableType HMsgDecoded := by
  classical
  exact SampleableType.ofEquiv hmsgDecodedEquiv.symm

/-- Exact round-`ri` owner index (`uIdx` at round `0`, `leaves6 (ri - 1)` at rounds `1..7`). -/
def bgsOwnerOf (d : HMsgDecoded) (ri : Fin 8) : Fin 64 :=
  if h0 : ri.val = 0 then ⟨d.uIdx.val, by omega⟩
  else d.leaves6 ⟨ri.val - 1, by omega⟩

/-- Per-coordinate BGS-CC coverage in rounds `0..6` (`L = 6`, 64 leaves, `N6 = 7,640`):
- coordinate `j = 6` (leaf guard): covered iff `srcLf = candLf ∧ e*(6) ≤ e(6)`
- coordinate `j = d < 6` (depth-`d` sibling edge): covered iff either
  - same depth-`(d+1)` subtree (`srcLf / 2^(5-d) = candLf / 2^(5-d)`) and `e*(d) ≤ e(d)`, or
  - sibling subtree (`srcLf / 2^(5-d) = (candLf / 2^(5-d)) ^^^ 1`). -/
def bgsCoord6CoveredBy (candLf : Fin 64) (candCw : Fin 6804) (j : Fin 7)
    (srcLf : Fin 64) (srcCw : Fin 6804) : Prop :=
  if j.val = 6 then
    srcLf = candLf ∧ unrankCw6 candCw j ≤ unrankCw6 srcCw j
  else
    let shift := 2 ^ (5 - j.val)
    (srcLf.val / shift = candLf.val / shift ∧ unrankCw6 candCw j ≤ unrankCw6 srcCw j) ∨
    (srcLf.val / shift = (candLf.val / shift) ^^^ 1)

instance (candLf : Fin 64) (candCw : Fin 6804) (j : Fin 7) (srcLf : Fin 64) (srcCw : Fin 6804) :
    Decidable (bgsCoord6CoveredBy candLf candCw j srcLf srcCw) := by
  unfold bgsCoord6CoveredBy; infer_instance

/-- Per-coordinate BGS-CC coverage in round `7` (`L = 5`, 32 leaves, `N5 = 3,150`):
- coordinate `j = 5` (leaf guard): covered iff `srcLf = candLf ∧ e*(5) ≤ e(5)`
- coordinate `j = d < 5` (depth-`d` sibling edge): covered iff either
  - same depth-`(d+1)` subtree (`srcLf / 2^(4-d) = candLf / 2^(4-d)`) and `e*(d) ≤ e(d)`, or
  - sibling subtree (`srcLf / 2^(4-d) = (candLf / 2^(4-d)) ^^^ 1`). -/
def bgsCoord5CoveredBy (candLf : Fin 32) (candCw : Fin 3404) (j : Fin 6)
    (srcLf : Fin 32) (srcCw : Fin 3404) : Prop :=
  if j.val = 5 then
    srcLf = candLf ∧ unrankCw5 candCw j ≤ unrankCw5 srcCw j
  else
    let shift := 2 ^ (4 - j.val)
    (srcLf.val / shift = candLf.val / shift ∧ unrankCw5 candCw j ≤ unrankCw5 srcCw j) ∨
    (srcLf.val / shift = (candLf.val / shift) ^^^ 1)

instance (candLf : Fin 32) (candCw : Fin 3404) (j : Fin 6) (srcLf : Fin 32) (srcCw : Fin 3404) :
    Decidable (bgsCoord5CoveredBy candLf candCw j srcLf srcCw) := by
  unfold bgsCoord5CoveredBy; infer_instance

/-- Single-round coverage for rounds `0..6` (`L = 6`). -/
def bgsRound6Covered (hist : List (Fin 64 × Fin 6804)) (lf : Fin 64) (cw : Fin 6804) : Prop :=
  ∀ j : Fin 7, ∃ p ∈ hist, bgsCoord6CoveredBy lf cw j p.1 p.2

instance (hist : List (Fin 64 × Fin 6804)) (lf : Fin 64) (cw : Fin 6804) :
    Decidable (bgsRound6Covered hist lf cw) := by
  unfold bgsRound6Covered; infer_instance

/-- Single-round coverage for round `7` (`L = 5`). -/
def bgsRound5Covered (hist : List (Fin 32 × Fin 3404)) (lf : Fin 32) (cw : Fin 3404) : Prop :=
  ∀ j : Fin 6, ∃ p ∈ hist, bgsCoord5CoveredBy lf cw j p.1 p.2

instance (hist : List (Fin 32 × Fin 3404)) (lf : Fin 32) (cw : Fin 3404) :
    Decidable (bgsRound5Covered hist lf cw) := by
  unfold bgsRound5Covered; infer_instance

/-- Full 8-round BGS-CC coverage of `cand` by a history `hist : List HMsgDecoded`. -/
def bgsCovered (hist : List HMsgDecoded) (cand : HMsgDecoded) : Prop :=
  (∀ ri : Fin 7,
    bgsRound6Covered
      ((hist.filter (fun d =>
          decide (d.treeIdx = cand.treeIdx ∧ bgsOwnerOf d ⟨ri.val, by omega⟩ = bgsOwnerOf cand ⟨ri.val, by omega⟩))).map
        (fun d => (d.leaves6 ri, d.cws6 ri)))
      (cand.leaves6 ri) (cand.cws6 ri)) ∧
  bgsRound5Covered
    ((hist.filter (fun d =>
        decide (d.treeIdx = cand.treeIdx ∧ bgsOwnerOf d ⟨7, by decide⟩ = bgsOwnerOf cand ⟨7, by decide⟩))).map
      (fun d => (d.leaf7, d.cw7)))
    cand.leaf7 cand.cw7

instance (hist : List HMsgDecoded) (cand : HMsgDecoded) :
    Decidable (bgsCovered hist cand) := by
  unfold bgsCovered; infer_instance

/-- Multiplicity of each `HMsgDecoded` value among accepted 256-bit `H_MSG` outputs:
`BGS_DELTA * 2^8 (w1 spare) * 2^12 (w2 spare) * 2^13 (w3 spare) = BGS_DELTA * 2^33`. -/
def HMSG_MULT : Nat := BGS_DELTA * 2 ^ 35

theorem bgsCovered_mono {h₁ h₂ : List HMsgDecoded} (hsub : ∀ d ∈ h₁, d ∈ h₂)
    {cand : HMsgDecoded} (hc : bgsCovered h₁ cand) : bgsCovered h₂ cand := by
  refine ⟨fun ri j => ?_, fun j => ?_⟩
  · obtain ⟨p, hp, hcov⟩ := hc.1 ri j
    rw [List.mem_map] at hp
    obtain ⟨d, hd, rfl⟩ := hp
    rw [List.mem_filter] at hd
    exact ⟨(d.leaves6 ri, d.cws6 ri), List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hsub d hd.1, hd.2⟩, rfl⟩, hcov⟩
  · obtain ⟨p, hp, hcov⟩ := hc.2 j
    rw [List.mem_map] at hp
    obtain ⟨d, hd, rfl⟩ := hp
    rw [List.mem_filter] at hd
    exact ⟨(d.leaf7, d.cw7), List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hsub d hd.1, hd.2⟩, rfl⟩, hcov⟩

/-! ## Accepted decoder fibers -/

private def splitWords : BitVec 256 ≃ (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64) :=
    { toFun := fun x =>
        ((x.extractLsb' 0 64, x.extractLsb' 64 64),
         (x.extractLsb' 128 64, x.extractLsb' 192 64))
      invFun := fun ⟨⟨w0, w1⟩, ⟨w2, w3⟩⟩ => (w3 ++ w2) ++ (w1 ++ w0)
      left_inv := fun x => by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_append]
        by_cases h1 : i < 128
        · rw [if_pos h1, BitVec.getLsbD_append]
          by_cases h2 : i < 64
          · rw [if_pos h2, BitVec.getLsbD_extractLsb']; simp [h2]
          · rw [if_neg h2, BitVec.getLsbD_extractLsb']
            have h3 : i - 64 < 64 := by omega
            have h4 : 64 + (i - 64) = i := by omega
            simp [h3, h4]
        · rw [if_neg h1, BitVec.getLsbD_append]
          by_cases h2 : i - 128 < 64
          · rw [if_pos h2, BitVec.getLsbD_extractLsb']
            have h4 : 128 + (i - 128) = i := by omega
            simp [h2, h4]
          · rw [if_neg h2, BitVec.getLsbD_extractLsb']
            have h3 : i - 128 - 64 < 64 := by omega
            have h4 : 192 + (i - 128 - 64) = i := by omega
            simp [h3, h4]
      right_inv := fun ⟨⟨w0, w1⟩, ⟨w2, w3⟩⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
          rw [BitVec.getLsbD_append, if_pos (by omega : i < 128),
              BitVec.getLsbD_append, if_pos hi]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
          rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128),
              BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)),
              Nat.add_sub_cancel_left]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
          rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)),
              Nat.add_sub_cancel_left,
              BitVec.getLsbD_append, if_pos hi]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
          have h1 : 192 + i - 128 = 64 + i := by omega
          rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i < 128)), h1,
              BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)),
              Nat.add_sub_cancel_left] }

private def radix (a b : Nat) : Fin (a * b) ≃ Fin a × Fin b :=
  ((finCongr (Nat.mul_comm a b)).trans finProdFinEquiv.symm).trans (Equiv.prodComm _ _)

private theorem radix_lo (a b : Nat) (x : Fin (a * b)) :
    ((radix a b x).1 : Nat) = x.val % a := by
  simp [radix, finProdFinEquiv_symm_apply, Fin.modNat]

private theorem radix_hi (a b : Nat) (x : Fin (a * b)) :
    ((radix a b x).2 : Nat) = x.val / a := by
  simp [radix, finProdFinEquiv_symm_apply, Fin.divNat]


set_option maxRecDepth 4096

private def wordParts (k l : Nat) (h : k + l = 64) :
    BitVec 64 ≃ Fin (2 ^ k) × Fin (2 ^ l) :=
  BitVec.equivFin.toEquiv.trans <|
    (finCongr (show 2 ^ 64 = 2 ^ k * 2 ^ l by rw [← pow_add, h])).trans (radix _ _)

private theorem wordParts_lo (k l : Nat) (h : k + l = 64) (w : BitVec 64) :
    (wordParts k l h w).1.val = w.toNat % 2 ^ k := by
  simp only [wordParts, Equiv.trans_apply, radix_lo]
  rfl

private theorem wordParts_hi (k l : Nat) (h : k + l = 64) (w : BitVec 64) :
    (wordParts k l h w).2.val = w.toNat / 2 ^ k := by
  simp only [wordParts, Equiv.trans_apply, radix_hi]
  rfl

private def wordFields := splitWords.trans <|
  Equiv.prodCongr (Equiv.prodCongr (wordParts 32 32 (by decide)) (wordParts 56 8 (by decide)))
    (Equiv.prodCongr (wordParts 51 13 (by decide)) (wordParts 50 14 (by decide)))

private abbrev WordFields := ((Fin (2 ^ 32) × Fin (2 ^ 32)) × (Fin (2 ^ 56) × Fin (2 ^ 8))) ×
  ((Fin (2 ^ 51) × Fin (2 ^ 13)) × (Fin (2 ^ 50) × Fin (2 ^ 14)))

private def treeTop (d : HMsgDecoded) : Nat := d.treeIdx.val / 2 ^ 28
private def treeMiddle (d : HMsgDecoded) : Nat := d.treeIdx.val / 2 ^ 19 % 512
private def treeBottom (d : HMsgDecoded) : Nat := d.treeIdx.val / 512 % 1024
private def treeLow (d : HMsgDecoded) : Nat := d.treeIdx.val % 512

private theorem split_tree (d : HMsgDecoded) (a b c e : Nat)
    (ha : a < 512) (hb : b < 1024) (hc : c < 512) :
    a + 2 ^ 9 * b + 2 ^ 19 * c + 2 ^ 28 * e = d.treeIdx.val ↔
      a = treeLow d ∧ b = treeBottom d ∧ c = treeMiddle d ∧ e = treeTop d := by
  unfold treeLow treeBottom treeMiddle treeTop
  omega

private def ownerWord (d : HMsgDecoded) : Nat :=
    treeTop d +
    512 * treeMiddle d +
    262144 * treeBottom d +
    268435456 * d.uIdx.val

private theorem ownerWord_lt (d : HMsgDecoded) : ownerWord d < 2 ^ 32 := by
  have ht := d.treeIdx.isLt
  change d.treeIdx.val < 419 * 2 ^ 28 at ht
  have h0 : treeTop d < 419 := by unfold treeTop; omega
  have h0' : treeTop d < 512 := h0.trans (by decide)
  have h1 : treeMiddle d < 512 := Nat.mod_lt _ (by decide)
  have h2 : treeBottom d < 1024 := Nat.mod_lt _ (by decide)
  have h3 := d.uIdx.isLt
  unfold ownerWord
  omega

private theorem ownerWord_digits (d : HMsgDecoded) (w : Nat)
    (hw : w < 2 ^ 32) :
    w = ownerWord d ↔
      w % 512 = treeTop d ∧
      w / 512 % 512 = treeMiddle d ∧
      w / 262144 % 1024 = treeBottom d ∧
      w / 268435456 % 16 = d.uIdx.val := by
  have ht := d.treeIdx.isLt
  change d.treeIdx.val < 419 * 2 ^ 28 at ht
  have h0 : treeTop d < 419 := by unfold treeTop; omega
  have h0' : treeTop d < 512 := h0.trans (by decide)
  have h1 : treeMiddle d < 512 := Nat.mod_lt _ (by decide)
  have h2 : treeBottom d < 1024 := Nat.mod_lt _ (by decide)
  have h3 := d.uIdx.isLt
  unfold ownerWord
  omega

private def leafWord (d : HMsgDecoded) : Nat :=
    treeLow d +
    512 * (d.leaves6 0).val +
    32768 * (d.leaves6 1).val +
    2097152 * (d.leaves6 2).val +
    134217728 * (d.leaves6 3).val +
    8589934592 * (d.leaves6 4).val +
    549755813888 * (d.leaves6 5).val +
    35184372088832 * (d.leaves6 6).val +
    2251799813685248 * d.leaf7.val

private theorem leafWord_lt (d : HMsgDecoded) : leafWord d < 2 ^ 56 := by
  have h0 : treeLow d < 512 := Nat.mod_lt _ (by decide)
  have h1 := (d.leaves6 0).isLt
  have h2 := (d.leaves6 1).isLt
  have h3 := (d.leaves6 2).isLt
  have h4 := (d.leaves6 3).isLt
  have h5 := (d.leaves6 4).isLt
  have h6 := (d.leaves6 5).isLt
  have h7 := (d.leaves6 6).isLt
  have h8 := d.leaf7.isLt
  unfold leafWord
  omega

private theorem leafWord_digits (d : HMsgDecoded) (w : Nat)
    (hw : w < 2 ^ 56) :
    w = leafWord d ↔
      w % 512 = treeLow d ∧
      w / 512 % 64 = (d.leaves6 0).val ∧
      w / 32768 % 64 = (d.leaves6 1).val ∧
      w / 2097152 % 64 = (d.leaves6 2).val ∧
      w / 134217728 % 64 = (d.leaves6 3).val ∧
      w / 8589934592 % 64 = (d.leaves6 4).val ∧
      w / 549755813888 % 64 = (d.leaves6 5).val ∧
      w / 35184372088832 % 64 = (d.leaves6 6).val ∧
      w / 2251799813685248 % 32 = d.leaf7.val := by
  have h0 : treeLow d < 512 := Nat.mod_lt _ (by decide)
  have h1 := (d.leaves6 0).isLt
  have h2 := (d.leaves6 1).isLt
  have h3 := (d.leaves6 2).isLt
  have h4 := (d.leaves6 3).isLt
  have h5 := (d.leaves6 4).isLt
  have h6 := (d.leaves6 5).isLt
  have h7 := (d.leaves6 6).isLt
  have h8 := d.leaf7.isLt
  unfold leafWord
  omega

private def codeWordLow (d : HMsgDecoded) : Nat :=
    (d.cws6 0).val +
    6804 * (d.cws6 1).val +
    46294416 * (d.cws6 2).val +
    314987206464 * (d.cws6 3).val

private theorem codeWordLow_lt (d : HMsgDecoded) : codeWordLow d < BGS_N6_4 := by
  have h0 := (d.cws6 0).isLt
  have h1 := (d.cws6 1).isLt
  have h2 := (d.cws6 2).isLt
  have h3 := (d.cws6 3).isLt
  unfold codeWordLow BGS_N6_4 BGS_N6
  omega

private theorem codeWordLow_digits (d : HMsgDecoded) (w : Nat)
    (hw : w < BGS_N6_4) :
    w = codeWordLow d ↔
      w % 6804 = (d.cws6 0).val ∧
      w / 6804 % 6804 = (d.cws6 1).val ∧
      w / 46294416 % 6804 = (d.cws6 2).val ∧
      w / 314987206464 % 6804 = (d.cws6 3).val := by
  have h0 := (d.cws6 0).isLt
  have h1 := (d.cws6 1).isLt
  have h2 := (d.cws6 2).isLt
  have h3 := (d.cws6 3).isLt
  unfold BGS_N6_4 BGS_N6 at hw
  unfold codeWordLow
  omega

private def codeWordHigh (d : HMsgDecoded) : Nat :=
    (d.cws6 4).val +
    6804 * (d.cws6 5).val +
    46294416 * (d.cws6 6).val +
    314987206464 * d.cw7.val

private theorem codeWordHigh_lt (d : HMsgDecoded) : codeWordHigh d < BGS_N6_3_N5 := by
  have h0 := (d.cws6 4).isLt
  have h1 := (d.cws6 5).isLt
  have h2 := (d.cws6 6).isLt
  have h3 := d.cw7.isLt
  unfold codeWordHigh BGS_N6_3_N5 BGS_N6 BGS_N5
  omega

private theorem codeWordHigh_digits (d : HMsgDecoded) (w : Nat)
    (hw : w < BGS_N6_3_N5) :
    w = codeWordHigh d ↔
      w % 6804 = (d.cws6 4).val ∧
      w / 6804 % 6804 = (d.cws6 5).val ∧
      w / 46294416 % 6804 = (d.cws6 6).val ∧
      w / 314987206464 % 3404 = d.cw7.val := by
  have h0 := (d.cws6 4).isLt
  have h1 := (d.cws6 5).isLt
  have h2 := (d.cws6 6).isLt
  have h3 := d.cw7.isLt
  unfold BGS_N6_3_N5 BGS_N6 BGS_N5 at hw
  unfold codeWordHigh
  omega

private def fixedFields (d : HMsgDecoded) (p : WordFields) : Prop :=
  p.1.1.1.val < BGS_DELTA ∧ p.1.1.2.val = ownerWord d ∧
    p.1.2.1.val = leafWord d ∧ p.2.1.1.val = codeWordLow d ∧
    p.2.2.1.val = codeWordHigh d

private theorem fixedFields_iff (d : HMsgDecoded) (x : BitVec 256) :
    fixedFields d (wordFields x) ↔ hmsgAccept x = true ∧ decodeHMsg x = d := by
  let a := (x.extractLsb' 0 64).toNat
  let b := (x.extractLsb' 64 64).toNat
  let c := (x.extractLsb' 128 64).toNat % 2 ^ 51
  let e := (x.extractLsb' 192 64).toNat % 2 ^ 50
  have ha : a / 2 ^ 32 < 2 ^ 32 := by
    have h := (wordFields x).1.1.2.isLt
    change (wordParts 32 32 (by decide) (x.extractLsb' 0 64)).2.val < _ at h
    rwa [wordParts_hi] at h
  have hb : b % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by decide)
  have hacc : hmsgAccept x = true ↔
      a % 2 ^ 32 < BGS_DELTA ∧ a / 2 ^ 32 % 512 < 419 ∧ c < BGS_N6_4 ∧ e < BGS_N6_3_N5 := by
    simp only [hmsgAccept, Bool.and_eq_true, decide_eq_true_eq, a, c, e]
    tauto
  have htree (h : a / 2 ^ 32 % 512 < 419) :
      (decodeHMsg x).treeIdx.val =
        b % 512 + 2 ^ 9 * (a / 2 ^ 50 % 1024) + 2 ^ 19 * (a / 2 ^ 41 % 512) +
          2 ^ 28 * (a / 2 ^ 32 % 512) := by
    exact congrArg (fun t => b % 512 + 2 ^ 9 * (a / 2 ^ 50 % 1024) +
      2 ^ 19 * (a / 2 ^ 41 % 512) + 2 ^ 28 * t) (if_pos h)
  have ho : a / 2 ^ 32 = ownerWord d ↔
      a / 2 ^ 32 % 512 = treeTop d ∧ a / 2 ^ 41 % 512 = treeMiddle d ∧
      a / 2 ^ 50 % 1024 = treeBottom d ∧ a / 2 ^ 60 % 16 = d.uIdx.val := by
    rw [ownerWord_digits d (a / 2 ^ 32) ha]
    simp only [Nat.div_div_eq_div_mul]
    rfl

  have htr (h : a / 2 ^ 32 % 512 < 419) :
      (decodeHMsg x).treeIdx.val = d.treeIdx.val ↔
      b % 512 = treeLow d ∧ a / 2 ^ 50 % 1024 = treeBottom d ∧
      a / 2 ^ 41 % 512 = treeMiddle d ∧ a / 2 ^ 32 % 512 = treeTop d := by
    rw [htree h]
    exact split_tree d _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))
  have hl : b % 2 ^ 56 = leafWord d ↔ b % 512 = treeLow d ∧
      (∀ i : Fin 7, (decodeHMsg x).leaves6 i = d.leaves6 i) ∧
      (decodeHMsg x).leaf7 = d.leaf7 := by
    rw [leafWord_digits d _ hb]
    simp only [Fin.forall_fin_succ, Fin.isValue, Fin.forall_fin_zero, and_true, ← Fin.val_inj]
    change _ ↔ b % 512 = treeLow d ∧
      ((b / 512 % 64 = (d.leaves6 0).val) ∧
       (b / 32768 % 64 = (d.leaves6 1).val) ∧
       (b / 2097152 % 64 = (d.leaves6 2).val) ∧
       (b / 134217728 % 64 = (d.leaves6 3).val) ∧
       (b / 8589934592 % 64 = (d.leaves6 4).val) ∧
       (b / 549755813888 % 64 = (d.leaves6 5).val) ∧
       (b / 35184372088832 % 64 = (d.leaves6 6).val)) ∧ b / 2 ^ 51 % 32 = d.leaf7.val
    rw [Nat.mod_mod_of_dvd _ (by decide : 512 ∣ 2 ^ 56)]
    have h512 : b % 2 ^ 56 / 512 % 64 = b / 512 % 64 := by omega
    have h32768 : b % 2 ^ 56 / 32768 % 64 = b / 32768 % 64 := by omega
    have h2097152 : b % 2 ^ 56 / 2097152 % 64 = b / 2097152 % 64 := by omega
    have h134217728 : b % 2 ^ 56 / 134217728 % 64 = b / 134217728 % 64 := by omega
    have h8589934592 : b % 2 ^ 56 / 8589934592 % 64 = b / 8589934592 % 64 := by omega
    have h549755813888 : b % 2 ^ 56 / 549755813888 % 64 = b / 549755813888 % 64 := by omega
    have h35184372088832 : b % 2 ^ 56 / 35184372088832 % 64 = b / 35184372088832 % 64 := by omega
    have h2251799813685248 : b % 2 ^ 56 / 2251799813685248 % 32 = b / 2251799813685248 % 32 := by omega
    rw [h512, h32768, h2097152, h134217728, h8589934592, h549755813888, h35184372088832, h2251799813685248]
    tauto
  have hc (hc : c < BGS_N6_4) (he : e < BGS_N6_3_N5) :
      (c = codeWordLow d ∧ e = codeWordHigh d) ↔
      (∀ i : Fin 7, (decodeHMsg x).cws6 i = d.cws6 i) ∧ (decodeHMsg x).cw7 = d.cw7 := by
    rw [codeWordLow_digits d c hc, codeWordHigh_digits d e he]
    have hcw (i : Fin 7) : ((decodeHMsg x).cws6 i).val =
        if i.val < 4 then c / 6804 ^ i.val % 6804 else e / 6804 ^ (i.val - 4) % 6804 := by
      change ((if i.val < 4 then ⟨_, _⟩ else ⟨_, _⟩ : Fin 6804)).val = _
      split <;> rfl
    have hlast : (decodeHMsg x).cw7.val = e / 6804 ^ 3 % 3404 := rfl
    simp only [← Fin.val_inj, hcw, hlast, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      Fin.val_succ, Fin.val_zero, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reducePow,
      if_true, if_false, Nat.div_one]
    constructor
    · rintro ⟨⟨h0,h1,h2,h3⟩, h4,h5,h6,h7⟩
      exact ⟨⟨h0,h1,h2,h3,h4,h5,h6⟩,h7⟩
    · rintro ⟨⟨h0,h1,h2,h3,h4,h5,h6⟩,h7⟩
      exact ⟨⟨h0,h1,h2,h3⟩,h4,h5,h6,h7⟩
  have hd : decodeHMsg x = d ↔ (decodeHMsg x).treeIdx.val = d.treeIdx.val ∧
      a / 2 ^ 60 % 16 = d.uIdx.val ∧
      (∀ i : Fin 7, (decodeHMsg x).leaves6 i = d.leaves6 i) ∧ (decodeHMsg x).leaf7 = d.leaf7 ∧
      (∀ i : Fin 7, (decodeHMsg x).cws6 i = d.cws6 i) ∧ (decodeHMsg x).cw7 = d.cw7 := by
    constructor
    · intro h
      subst d
      exact ⟨rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
    · rintro ⟨ht, hu, h6, h7, hw6, hw7⟩
      exact hmsgDecodedEquiv.injective
        (Prod.ext (Fin.ext ht) (Prod.ext (Fin.ext hu)
          (Prod.ext (funext h6) (Prod.ext h7 (Prod.ext (funext hw6) hw7)))))
  unfold fixedFields
  change ((wordParts 32 32 (by decide) (x.extractLsb' 0 64)).1.val < BGS_DELTA ∧
    (wordParts 32 32 (by decide) (x.extractLsb' 0 64)).2.val = ownerWord d ∧
    (wordParts 56 8 (by decide) (x.extractLsb' 64 64)).1.val = leafWord d ∧
    (wordParts 51 13 (by decide) (x.extractLsb' 128 64)).1.val = codeWordLow d ∧
    (wordParts 50 14 (by decide) (x.extractLsb' 192 64)).1.val = codeWordHigh d) ↔ _
  rw [wordParts_lo, wordParts_hi, wordParts_lo, wordParts_lo, wordParts_lo]
  change (a % 2 ^ 32 < BGS_DELTA ∧ a / 2 ^ 32 = ownerWord d ∧ b % 2 ^ 56 = leafWord d ∧
    c = codeWordLow d ∧ e = codeWordHigh d) ↔ _
  rw [hacc, hd, ho, hl]
  constructor
  · rintro ⟨hlo,⟨ht,hm,hb',hu⟩,⟨hl',h6,h7⟩,hc',he'⟩
    have htlt : a / 2 ^ 32 % 512 < 419 := by
      rw [ht]
      have ht' := d.treeIdx.isLt
      change d.treeIdx.val < 419 * 2 ^ 28 at ht'
      unfold treeTop
      omega
    have hclt : c < BGS_N6_4 := hc'.symm ▸ codeWordLow_lt d
    have helt : e < BGS_N6_3_N5 := he'.symm ▸ codeWordHigh_lt d
    rw [htr htlt, ← hc hclt helt]
    exact ⟨⟨hlo,htlt,hclt,helt⟩, ⟨hl',hb',hm,ht⟩, hu, h6, h7, hc', he'⟩
  · rintro ⟨⟨ha', htlt, hclt, helt⟩, h⟩
    rw [htr htlt, ← hc hclt helt] at h
    exact ⟨ha', ⟨h.1.2.2.2,h.1.2.2.1,h.1.2.1,h.2.1⟩,
      ⟨h.1.1,h.2.2.1,h.2.2.2.1⟩, h.2.2.2.2.1,h.2.2.2.2.2⟩

private def fiberEquiv (d : HMsgDecoded) :
    {x : BitVec 256 // hmsgAccept x = true ∧ decodeHMsg x = d} ≃
      Fin BGS_DELTA × Fin (2 ^ 8) × Fin (2 ^ 13) × Fin (2 ^ 14) :=
  let e : {x : BitVec 256 // hmsgAccept x = true ∧ decodeHMsg x = d} ≃
      {p : WordFields // fixedFields d p} :=
    Equiv.subtypeEquiv wordFields (fun x => (fixedFields_iff d x).symm)
  e.trans {
    toFun p := (⟨p.val.1.1.1.val, p.property.1⟩, p.val.1.2.2, p.val.2.1.2, p.val.2.2.2)
    invFun p := ⟨(((⟨p.1.val, p.1.isLt.trans (by decide)⟩, ⟨ownerWord d, ownerWord_lt d⟩),
        (⟨leafWord d, leafWord_lt d⟩, p.2.1)),
      ((⟨codeWordLow d, (codeWordLow_lt d).trans bgs_n6_4_lt⟩, p.2.2.1),
        (⟨codeWordHigh d, (codeWordHigh_lt d).trans bgs_n6_3_n5_lt⟩, p.2.2.2))),
      p.1.isLt, rfl, rfl, rfl, rfl⟩
    left_inv p := Subtype.ext (Prod.ext
      (Prod.ext (Prod.ext rfl (Fin.ext p.property.2.1.symm))
        (Prod.ext (Fin.ext p.property.2.2.1.symm) rfl))
      (Prod.ext (Prod.ext (Fin.ext p.property.2.2.2.1.symm) rfl)
        (Prod.ext (Fin.ext p.property.2.2.2.2.symm) rfl)))
    right_inv _ := rfl }
/-- Exact fiber cardinality: every `HMsgDecoded` has exact multiplicity `HMSG_MULT`
among accepted 256-bit `H_MSG` outputs. -/
theorem card_hmsgAccept_fiber (dec : HMsgDecoded) :
    (Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true ∧ decodeHMsg x = dec)).card =
      HMSG_MULT := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fiberEquiv dec)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rfl

/-! ## Finite uniform averages -/

private noncomputable def avg {α : Type} [Fintype α] (f : α → ℚ) : ℚ :=
  (∑ a, f a) / Fintype.card α

private def indic (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

private theorem avg_congr {α : Type} [Fintype α] {f g : α → ℚ} (h : ∀ a, f a = g a) :
    avg f = avg g := congrArg avg (funext h)

private theorem avg_mono {α : Type} [Fintype α] {f g : α → ℚ} (h : ∀ a, f a ≤ g a) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

private theorem avg_nonneg {α : Type} [Fintype α] {f : α → ℚ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ avg f := div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

private theorem avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℚ) :
    avg (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, mul_div_cancel_left₀, hc]

private theorem avg_mul {α : Type} [Fintype α] (c : ℚ) (f : α → ℚ) :
    avg (fun a => c * f a) = c * avg f := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc]
  rfl

private theorem avg_mul_right {α : Type} [Fintype α] (c : ℚ) (f : α → ℚ) :
    avg (fun a => f a * c) = avg f * c := by
  simp only [mul_comm _ c, avg_mul]

private theorem avg_sum {α β : Type} [Fintype α] (s : Finset β) (f : β → α → ℚ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, Finset.sum_div]
  exact Finset.sum_comm

private theorem avg_sub {α : Type} [Fintype α] (f g : α → ℚ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

private theorem avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    avg (fun a => f (e a)) = avg f := by
  simp only [avg, e.sum_comp, Fintype.card_congr e]

private theorem avg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.sum_div]
  ring

private theorem avg_prod_mul {α β : Type} [Fintype α] [Fintype β]
    (f : α → ℚ) (g : β → ℚ) :
    avg (fun p : α × β => f p.1 * g p.2) = avg f * avg g :=
  (avg_prod (fun p : α × β => f p.1 * g p.2)).trans
    ((avg_congr (fun a => avg_mul (f a) g)).trans (avg_mul_right (avg g) f))

private theorem avg_swap {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  rw [← avg_prod (fun p : α × β => f p.1 p.2), ← avg_prod (fun p : β × α => f p.2 p.1)]
  exact (avg_equiv (Equiv.prodComm β α) (fun p => f p.1 p.2)).symm

private theorem avg_indic {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    avg (fun a => indic (p a)) = ((Finset.univ.filter p).card : ℚ) / Fintype.card α := by
  simp only [avg, indic, Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

private theorem avg_weightFilter {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℚ) :
    avg (fun a => indic (p a) * f a) =
      (∑ a ∈ Finset.univ.filter p, f a) / Fintype.card α := by
  simp [avg, indic, Finset.sum_filter, ite_mul]

private theorem avg_prob {α : Type} [Fintype α] [SampleableType α] (p : α → Prop)
    [DecidablePred p] :
    Pr[p | $ᵗ α] = ENNReal.ofReal ((avg (fun a => indic (p a)) : ℚ) : ℝ) := by
  rw [probEvent_uniformSample, avg_indic]
  by_cases hc : Fintype.card α = 0
  · have he : (Finset.univ.filter p).card = 0 := by
      exact Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans (by simpa using hc.le))
    simp [hc, he]
  · push_cast
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hc)]
    simp

private theorem prob_sample_pair {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [DecidableEq α] [DecidableEq β] (p : α × β → Prop) [DecidablePred p] :
    Pr[p | do let a ← $ᵗ α; let b ← $ᵗ β; pure (a,b)] = Pr[p | $ᵗ (α × β)] := by
  rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite]
  apply tsum_congr
  intro ⟨a,b⟩
  have hp (u : α) (v : β) :
      Pr[= (a,b) | (pure (u,v) : ProbComp (α × β))] =
        if u = a then (if v = b then 1 else 0) else 0 := by
    rw [probOutput_pure]
    by_cases ha : u = a <;> by_cases hb : v = b <;>
      simp [Prod.mk.injEq, ha, hb, Ne.symm]
  congr 1
  simp_rw [probOutput_bind_eq_tsum, hp, probOutput_uniformSample, mul_ite, mul_one, mul_zero]
  have hi (u : α) : (∑' v : β, if u = a then if v = b then (↑(Fintype.card β) : ENNReal)⁻¹ else 0 else 0)
      = if u = a then (↑(Fintype.card β) : ENNReal)⁻¹ else 0 := by
    by_cases h : u = a <;> simp [h]
  simp_rw [hi, mul_ite, mul_zero]
  rw [tsum_ite_eq]
  rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv] <;> simp

private theorem avg_accept {f : HMsgDecoded → ℚ} :
    avg (fun x : BitVec 256 => indic (hmsgAccept x = true) * f (decodeHMsg x)) =
      (HMSG_ACCEPT_COUNT : ℚ) / 2 ^ 256 * avg f := by
  classical
  have hsum : ∀ g : HMsgDecoded → ℚ,
      (∑ x ∈ Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true),
        g (decodeHMsg x)) = (HMSG_MULT : ℚ) * ∑ d, g d := by
    intro g
    rw [← Finset.sum_fiberwise _ decodeHMsg (fun x => g (decodeHMsg x))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.filter_filter]
    calc
      _ = ∑ _x ∈ Finset.univ.filter (fun x => hmsgAccept x = true ∧ decodeHMsg x = d), g d :=
        Finset.sum_congr rfl (fun x hx => congrArg g (Finset.mem_filter.mp hx).2.2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_hmsgAccept_fiber]
  have hc : Fintype.card HMsgDecoded * HMSG_MULT = HMSG_ACCEPT_COUNT := by
    have h := hsum (fun _ => 1)
    rw [Finset.sum_const, Finset.sum_const, card_hmsgAccept] at h
    simp only [nsmul_eq_mul, mul_one, Finset.card_univ] at h
    rw [mul_comm] at h
    exact_mod_cast h.symm
  rw [avg_weightFilter, hsum]
  have h256 : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  simp only [avg, h256, Nat.cast_pow, Nat.cast_ofNat, ← hc, Nat.cast_mul]
  have hcard : (Fintype.card HMsgDecoded : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

private def hitSet {ι α : Type} [Fintype ι] (p : α → Prop) [DecidablePred p]
    (x : ι → α) : Finset ι := Finset.univ.filter (p ∘ x)

@[simp] private theorem mem_hitSet {ι α : Type} [Fintype ι] (p : α → Prop) [DecidablePred p]
    (x : ι → α) (i : ι) : i ∈ hitSet p x ↔ p (x i) := by simp [hitSet]

private def joinHits {ι α : Type} [Fintype ι] [DecidableEq ι] (p : α → Prop) (s : Finset ι)
    (x : (s → {a // p a}) × (↥sᶜ → {a // ¬ p a})) (i : ι) : α :=
  if h : i ∈ s then (x.1 ⟨i, h⟩).val else (x.2 ⟨i, Finset.mem_compl.mpr h⟩).val

@[simp] private theorem joinHits_hit {ι α : Type} [Fintype ι] [DecidableEq ι]
    (p : α → Prop) [DecidablePred p] (s : Finset ι)
    (x : (s → {a // p a}) × (↥sᶜ → {a // ¬ p a})) :
    hitSet p (joinHits p s x) = s := by
  ext i
  rw [mem_hitSet]
  by_cases h : i ∈ s
  · simpa [joinHits, h] using (x.1 ⟨i,h⟩).2
  · simpa [joinHits, h] using (x.2 ⟨i,Finset.mem_compl.mpr h⟩).2

private noncomputable def hitsEquiv {ι α : Type} [Fintype ι] [DecidableEq ι]
    (p : α → Prop) [DecidablePred p] :
    (Σ s : Finset ι, (s → {a // p a}) × (↥sᶜ → {a // ¬ p a})) ≃ (ι → α) := by
  apply Equiv.ofBijective (fun x => joinHits p x.1 x.2)
  constructor
  · intro ⟨s,x⟩ ⟨t,y⟩ h
    change joinHits p s x = joinHits p t y at h
    have hst := congrArg (hitSet p) h
    simp only [joinHits_hit] at hst
    subst t
    congr 1
    apply Prod.ext
    · funext i
      apply Subtype.ext
      simpa [joinHits, i.property] using congrFun h i.val
    · funext i
      apply Subtype.ext
      have hi := Finset.mem_compl.mp i.property
      simpa [joinHits, hi] using congrFun h i.val
  · intro f
    refine ⟨⟨hitSet p f, (fun i => ⟨f i, (mem_hitSet p f i).mp i.2⟩),
      (fun i => ⟨f i, fun h => Finset.mem_compl.mp i.2 ((mem_hitSet p f i).mpr h)⟩)⟩, ?_⟩
    funext i
    by_cases h : i ∈ hitSet p f <;> simp [joinHits, h]

private theorem avg_hits {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] (f : (ι → α) → ℚ) :
    avg f = ∑ s : Finset ι,
      ((Fintype.card {a // p a} : ℚ) / Fintype.card α) ^ s.card *
        ((Fintype.card {a // ¬ p a} : ℚ) / Fintype.card α) ^ (Fintype.card ι - s.card) *
        avg (fun x => f (joinHits p s x)) := by
  have hc : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc' (s : Finset ι) : s.card + (Fintype.card ι - s.card) = Fintype.card ι :=
    Nat.add_sub_of_le (Finset.card_le_univ s)
  unfold avg
  rw [← (hitsEquiv p).sum_comp f, Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcard : Fintype.card ((s → {a // p a}) × (↥sᶜ → {a // ¬ p a})) =
      Fintype.card {a // p a} ^ s.card *
        Fintype.card {a // ¬ p a} ^ (Fintype.card ι - s.card) := by
    simp [Fintype.card_prod, Fintype.card_coe]
  rw [Fintype.card_fun, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    div_pow, div_pow, div_mul_div_comm, ← pow_add, hc']
  generalize h : (Fintype.card {a // p a} : ℚ) ^ s.card *
    (Fintype.card {a // ¬ p a} : ℚ) ^ (Fintype.card ι - s.card) = t
  by_cases ht : t = 0
  · have hzero : Fintype.card ((s → {a // p a}) × (↥sᶜ → {a // ¬ p a})) = 0 := by
      rw [hcard]
      exact_mod_cast h.trans ht
    have := Fintype.card_eq_zero_iff.mp hzero
    simp [ht, Finset.univ_eq_empty]
  · change _ = t / _ * (_ / t)
    field_simp
    rfl

private theorem sum_card_sets {ι : Type} [Fintype ι] [DecidableEq ι] (g : Nat → ℚ) :
    (∑ s : Finset ι, g s.card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), (Nat.choose (Fintype.card ι) k : ℚ) * g k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card ι + 1))
    (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (Finset.univ.filter fun s : Finset ι => s.card = k) =
      (Finset.univ : Finset ι).powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard]
  calc
    _ = ∑ _s ∈ (Finset.univ.filter fun s : Finset ι => s.card = k), g k :=
      Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2])
    _ = _ := by rw [he, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]

private def binom (p : ℚ) (n k : Nat) : ℚ :=
  (n.choose k : ℚ) * p ^ k * (1 - p) ^ (n - k)

private theorem binom_nonneg {p : ℚ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : Nat) :
    0 ≤ binom p n k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

private theorem avg_hit_count {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] [Nonempty {a // p a}] [Nonempty {a // ¬p a}] (g : Nat → ℚ) :
    avg (fun x : ι → α => g (hitSet p x).card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        binom ((Fintype.card {a // p a} : ℚ) / Fintype.card α) (Fintype.card ι) k * g k := by
  rw [avg_hits p]
  simp only [joinHits_hit, avg_const]
  rw [sum_card_sets (fun k =>
    ((Fintype.card {a // p a} : ℚ) / Fintype.card α) ^ k *
    ((Fintype.card {a // ¬ p a} : ℚ) / Fintype.card α) ^ (Fintype.card ι - k) * g k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (Fintype.card {a // ¬ p a} : ℚ) / Fintype.card α =
      1 - (Fintype.card {a // p a} : ℚ) / Fintype.card α := by
    rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)]
    field_simp
  rw [he]
  unfold binom
  ring

private theorem card_singleton_pred {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {b // b = a} = 1 := by
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun b => b = a)) = {a} := by ext b; simp
  rw [he, Finset.card_singleton]

private theorem card_ne_pred {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {b // b ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, card_singleton_pred]

private theorem nonempty_ne_pred {α : Type} [Fintype α] [DecidableEq α]
    (a : α) (h : 1 < Fintype.card α) : Nonempty {b // b ≠ a} := by
  rw [← Fintype.card_pos_iff, card_ne_pred]
  omega

private theorem avg_hit_count_eq {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (a : α) (h : 1 < Fintype.card α) (g : Nat → ℚ) :
    avg (fun x : ι → α => g (hitSet (· = a) x).card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        binom (1 / Fintype.card α) (Fintype.card ι) k * g k := by
  let : Nonempty α := ⟨a⟩
  let : Nonempty {b // b = a} := ⟨⟨a, rfl⟩⟩
  let := nonempty_ne_pred a h
  rw [avg_hit_count (· = a)]
  congr 1
  funext k
  congr 2
  apply congrArg (fun x : ℚ => x / Fintype.card α)
  have hh : @Fintype.card {b // b = a} (Subtype.fintype (· = a)) = 1 :=
    (@Fintype.card_congr {b // b = a} {b // b = a} (Subtype.fintype (· = a))
      (Fintype.subtypeEq a) (Equiv.refl _)).trans (card_singleton_pred a)
  exact_mod_cast hh

private theorem avg_pi_prod {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (f : ι → α → ℚ) :
    avg (fun xs : ι → α => ∏ i, f i (xs i)) = ∏ i, avg (f i) := by
  simp only [avg, Fintype.card_fun, Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ]
  congr 1
  simpa only [Fintype.piFinset_univ] using
    Finset.sum_prod_piFinset (Finset.univ : Finset α) f

private theorem indic_and (a b : Prop) [Decidable a] [Decidable b] :
    indic (a ∧ b) = indic a * indic b := by by_cases a <;> by_cases b <;> simp [indic, *]

private theorem indic_not (a : Prop) [Decidable a] :
    indic (¬a) = 1 - indic a := by by_cases a <;> simp [indic, *]

private theorem indic_le_one (p : Prop) [Decidable p] : indic p ≤ 1 := by
  by_cases h : p <;> norm_num [indic, h]

private theorem indic_nonneg (p : Prop) [Decidable p] : 0 ≤ indic p := by
  by_cases h : p <;> norm_num [indic, h]

private theorem indic_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    indic p ≤ indic q := by
  by_cases hp : p
  · simp [indic, hp, h hp]
  · simpa only [indic, if_neg hp] using indic_nonneg q

private theorem indic_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    indic p = indic q := by
  by_cases hp : p
  · simp [indic, hp, h.mp hp]
  · simp [indic, hp, mt h.mpr hp]

private theorem indic_all {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (indic (∀ i ∈ s, p i)) = ∏ i ∈ s, indic (p i) := by
  by_cases h : ∀ i ∈ s, p i
  · rw [indic, if_pos h]
    exact (Finset.prod_eq_one (fun i hi => if_pos (h i hi))).symm
  · rw [indic, if_neg h]
    push Not at h
    obtain ⟨i, hi, hpi⟩ := h
    exact (Finset.prod_eq_zero hi (if_neg hpi)).symm

private theorem indic_exists_cover {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] :
    (indic (∀ i, p i)) =
      ∑ s ∈ (Finset.univ : Finset ι).powerset, (-1 : ℚ) ^ s.card *
        indic (∀ i ∈ s, ¬p i) := by
  calc
    _ = ∏ i : ι, (1 - indic (¬p i)) := by
      simp only [indic_not, sub_sub_cancel]
      simpa only [Finset.mem_univ, true_implies] using indic_all Finset.univ p
    _ = _ := by
      rw [Finset.prod_sub]
      simp only [Finset.prod_const_one, mul_one, indic_all]

/-! ## Inclusion–exclusion for a constant-sum block -/

private def zone (r : Fin 7) : Nat := if r.val = 0 then 2 else if r.val < 3 then 1 else 0
private def nearZone5 (r : Fin 3) : Nat := if r.val = 0 then 1 else 0

private def blockSame {a j : Nat} (exp : Fin a → Fin j → Nat) (c w : Fin a) (i : Fin j) : Prop :=
  exp c i ≤ exp w i

private instance {a j : Nat} (exp : Fin a → Fin j → Nat) (c w : Fin a) (i : Fin j) :
    Decidable (blockSame exp c w i) := inferInstanceAs (Decidable (_ ≤ _))

private def sameMiss {a j : Nat} (exp : Fin a → Fin j → Nat) (c : Fin a) (s : Finset (Fin j)) : Nat :=
  (Finset.univ.filter fun w : Fin a => ∀ i ∈ s, ¬ blockSame exp c w i).card

private def blockOther {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat)
    (c : Fin a) (w : Fin z × Fin a) (i : Fin j) : Prop :=
  i.val = depthOf w.1 ∨ (i.val < depthOf w.1 ∧ exp c i ≤ exp w.2 i)

private instance {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a) (w : Fin z × Fin a) (i : Fin j) :
    Decidable (blockOther depthOf exp c w i) := by unfold blockOther; infer_instance

private def blockCovered {a j z : Nat} {ι κ : Type} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat)
    (c : Fin a) (xs : ι → Fin a) (ys : κ → Fin z × Fin a) : Prop :=
  ∀ i, (∃ t, blockSame exp c (xs t) i) ∨ ∃ t, blockOther depthOf exp c (ys t) i

private instance {a j z : Nat} {ι κ : Type} [Fintype ι] [Fintype κ] (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat)
    (c : Fin a) (xs : ι → Fin a) (ys : κ → Fin z × Fin a) :
    Decidable (blockCovered depthOf exp c xs ys) := by
  unfold blockCovered
  infer_instance

private def otherMiss {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a) (s : Finset (Fin j)) : Nat :=
  (Finset.univ.filter fun w : Fin z × Fin a => ∀ i ∈ s, ¬ blockOther depthOf exp c w i).card

set_option maxHeartbeats 1500000 in
private theorem block_avg {a j z : Nat} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a) :
    avg (fun x : (ι → Fin a) × (κ → Fin z × Fin a) => indic (blockCovered depthOf exp c x.1 x.2)) =
      ∑ s ∈ (Finset.univ : Finset (Fin j)).powerset, (-1 : ℚ) ^ s.card *
        ((sameMiss exp c s : ℚ) / a) ^ Fintype.card ι *
        ((otherMiss depthOf exp c s : ℚ) / ((z : ℚ) * a)) ^ Fintype.card κ := by
  have ie (x : (ι → Fin a) × (κ → Fin z × Fin a)) :=
    indic_exists_cover (fun i : Fin j => (∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i)
  calc
    _ = avg (fun x : (ι → Fin a) × (κ → Fin z × Fin a) =>
      ∑ s ∈ (Finset.univ : Finset (Fin j)).powerset, (-1 : ℚ) ^ s.card *
        indic (∀ i ∈ s, ¬ ((∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i))) :=
      avg_congr (fun x => by
        convert ie x using 1
        · exact congrArg (fun d => @indic _ d) (Subsingleton.elim _ _)
        · apply Finset.sum_congr rfl
          intro s _
          congr 1
          by_cases h : ∀ i ∈ s, ¬ ((∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i)
          · simp only [indic, if_pos h]
          · simp only [indic, if_neg h])
    _ = _ := ?_
  rw [avg_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [avg_mul]
  rw [mul_assoc]
  congr 1
  have he (x : (ι → Fin a) × (κ → Fin z × Fin a)) :
      (∀ i ∈ s, ¬ ((∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i)) ↔
      (∀ t, ∀ i ∈ s, ¬ blockSame exp c (x.1 t) i) ∧
        ∀ t, ∀ i ∈ s, ¬ blockOther depthOf exp c (x.2 t) i := by
    constructor
    · intro h
      exact ⟨fun t i hi hh => h i hi (Or.inl ⟨t, hh⟩), fun t i hi hh => h i hi (Or.inr ⟨t, hh⟩)⟩
    · rintro ⟨h₁,h₂⟩ i hi (⟨t,ht⟩ | ⟨t,ht⟩)
      · exact h₁ t i hi ht
      · exact h₂ t i hi ht
  have hp {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p] :
      indic (∀ t, p t) = ∏ t, indic (p t) := by
    simpa only [Finset.mem_univ, true_implies] using indic_all Finset.univ p
  let A (_t : ι) (w : Fin a) := indic (∀ i ∈ s, ¬ blockSame exp c w i)
  let B (_t : κ) (w : Fin z × Fin a) := indic (∀ i ∈ s, ¬ blockOther depthOf exp c w i)
  have he' (x : (ι → Fin a) × (κ → Fin z × Fin a)) :
      indic (∀ i ∈ s, ¬ ((∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i)) =
      (∏ t, A t (x.1 t)) * ∏ t, B t (x.2 t) := by
    calc
      _ = indic ((∀ t, ∀ i ∈ s, ¬ blockSame exp c (x.1 t) i) ∧
          (∀ t, ∀ i ∈ s, ¬ blockOther depthOf exp c (x.2 t) i)) := indic_iff (he x)
      _ = _ := by
        rw [indic_and]
        exact congrArg₂ (· * ·) (hp (fun t => ∀ i ∈ s, ¬ blockSame exp c (x.1 t) i))
          (hp (fun t => ∀ i ∈ s, ¬ blockOther depthOf exp c (x.2 t) i))
  have heAvg : (avg fun x : (ι → Fin a) × (κ → Fin z × Fin a) =>
      indic (∀ i ∈ s, ¬ ((∃ t, blockSame exp c (x.1 t) i) ∨ ∃ t, blockOther depthOf exp c (x.2 t) i))) =
      avg (fun x : (ι → Fin a) × (κ → Fin z × Fin a) => (∏ t, A t (x.1 t)) * ∏ t, B t (x.2 t)) :=
    avg_congr he'
  have hA (t : ι) : avg (A t) = (sameMiss exp c s : ℚ) / a := by
    simpa only [A, sameMiss, Fintype.card_fin] using
      avg_indic (fun w : Fin a => ∀ i ∈ s, ¬ blockSame exp c w i)
  have hB (t : κ) : avg (B t) = (otherMiss depthOf exp c s : ℚ) / ((z : ℚ) * a) := by
    unfold B otherMiss
    rw [avg_indic]
    simp
  have hu : (avg fun x : ι → Fin a => ∏ t, A t (x t)) =
      (sameMiss exp c s / (a : ℚ)) ^ Fintype.card ι :=
    (avg_pi_prod A).trans (by simp only [hA, Finset.prod_const, Finset.card_univ])
  have hv : (avg fun x : κ → Fin z × Fin a => ∏ t, B t (x t)) =
      (otherMiss depthOf exp c s / ((z : ℚ) * a : ℚ)) ^ Fintype.card κ :=
    (avg_pi_prod B).trans (by simp only [hB, Finset.prod_const, Finset.card_univ])
  exact heAvg.trans ((avg_prod_mul (fun x : ι → Fin a => ∏ t, A t (x t))
    (fun x : κ → Fin z × Fin a => ∏ t, B t (x t))).trans (congrArg₂ (· * ·) hu hv))

private def blockCount {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (m v : Nat) : Int :=
  ∑ c : Fin a, ∑ s ∈ (Finset.univ : Finset (Fin j)).powerset, (-1 : Int) ^ s.card *
    (sameMiss exp c s : Int) ^ v * (otherMiss depthOf exp c s : Int) ^ (m - v)

private theorem block_count_avg {a j z : Nat} [NeZero z] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (ha : 0 < a) :
    avg (fun y : Fin a × ((ι → Fin a) × (κ → Fin z × Fin a)) =>
        indic (blockCovered depthOf exp y.1 y.2.1 y.2.2)) =
      (blockCount depthOf exp (Fintype.card ι + Fintype.card κ) (Fintype.card ι) : ℚ) /
        ((a : ℚ) ^ (Fintype.card ι + Fintype.card κ + 1) * (z : ℚ) ^ Fintype.card κ) := by
  rw [avg_prod, avg_congr (fun c => block_avg (ι := ι) (κ := κ) depthOf exp c)]
  simp only [avg, blockCount, Fintype.card_fin, Nat.add_sub_cancel_left]
  push_cast
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hz : (z : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne z
  simp only [Finset.sum_div, div_pow]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pow_succ, pow_add, mul_pow]
  field_simp


private def prodFunctionEquiv (ι α β : Type) :
    (ι → α × β) ≃ (ι → α) × (ι → β) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem avg_fun_prod {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (f : (ι → α) → (ι → β) → ℚ) :
    avg (fun x : ι → α × β => f (fun i => (x i).1) (fun i => (x i).2)) =
      avg (fun x => avg (f x)) :=
  (avg_equiv (prodFunctionEquiv ι α β) (fun x => f x.1 x.2)).trans (avg_prod _)

private def restrictFunEquiv {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (α : Type) :
    (ι → α) ≃ (s → α) × (↥sᶜ → α) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => α)).trans
    (Equiv.prodCongr (Equiv.refl _) <| Equiv.piCongrLeft (fun _ => α)
      (Equiv.subtypeEquiv (Equiv.refl _) (fun i => (Finset.mem_compl (a := i) (s := s)).symm)))

private theorem avg_restrict {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (s : Finset ι) (f : (s → α) → ℚ) :
    avg (fun x : ι → α => f (fun i => x i)) = avg f := by
  calc
    _ = avg (fun x : (s → α) × (↥sᶜ → α) => f x.1) :=
      avg_equiv (restrictFunEquiv s α) _
    _ = _ := by rw [avg_prod]; simp only [avg_const]

private theorem avg_split_indices {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (s : Finset ι) (f : (s → α) → (↥sᶜ → α) → ℚ) :
    avg (fun x : ι → α => f (fun i => x i) (fun i => x i)) = avg (fun x => avg (f x)) := by
  calc
    _ = avg (fun x : (s → α) × (↥sᶜ → α) => f x.1 x.2) :=
      avg_equiv (restrictFunEquiv s α) _
    _ = _ := avg_prod _

private def sumLeft {α β : Type} : α ≃ {x : α ⊕ β // x.isLeft = true} where
  toFun a := ⟨Sum.inl a, rfl⟩
  invFun x := match x with
    | ⟨Sum.inl a, _⟩ => a
    | ⟨Sum.inr _, h⟩ => nomatch h
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a | b, h⟩; rfl; contradiction

private def sumRight {α β : Type} : β ≃ {x : α ⊕ β // ¬ x.isLeft = true} where
  toFun b := ⟨Sum.inr b, Bool.noConfusion⟩
  invFun x := match x with
    | ⟨Sum.inr b, _⟩ => b
    | ⟨Sum.inl _, h⟩ => False.elim (h rfl)
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a | b, h⟩; exact (h rfl).elim; rfl

private def mergeSum {ι α β : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (x : s → α) (y : ↥sᶜ → β) (i : ι) : α ⊕ β :=
  if h : i ∈ s then Sum.inl (x ⟨i, h⟩) else Sum.inr (y ⟨i, Finset.mem_compl.mpr h⟩)

private theorem avg_sum_cases {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [Nonempty α] (f : (ι → α ⊕ β) → ℚ) :
    avg f = ∑ s : Finset ι,
      ((Fintype.card α : ℚ) / (Fintype.card α + Fintype.card β)) ^ s.card *
        ((Fintype.card β : ℚ) / (Fintype.card α + Fintype.card β)) ^ (Fintype.card ι - s.card) *
        avg (fun xy : (s → α) × (↥sᶜ → β) => f (mergeSum s xy.1 xy.2)) := by
  let p : α ⊕ β → Prop := (·.isLeft = true)
  let : DecidablePred p := fun _ => inferInstanceAs (Decidable (_ = true))
  rw [avg_hits p]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h₁ : Fintype.card {a // p a} = Fintype.card α := Fintype.card_congr sumLeft.symm
  have h₂ : Fintype.card {a // ¬ p a} = Fintype.card β := Fintype.card_congr sumRight.symm
  rw [h₁, h₂, Fintype.card_sum, Nat.cast_add]
  congr 1
  let e := Equiv.prodCongr (Equiv.piCongrRight (fun _ : s => @sumLeft α β))
    (Equiv.piCongrRight (fun _ : ↥sᶜ => @sumRight α β))
  refine (avg_equiv e (fun xy => f (joinHits p s xy))).symm.trans ?_
  refine avg_congr (fun xy => congrArg f ?_)
  funext i
  by_cases h : i ∈ s <;> simp [e, joinHits, mergeSum, h, sumLeft, sumRight]

private abbrev LeafWord := Fin 64 × Fin 6804

private abbrev RoundDraw (ι : Type) := (ι → LeafWord) × Fin 6804

private def coversRound {ι : Type} (s : Finset ι) (lf : Fin 64) (x : RoundDraw ι) : Prop :=
  ∀ j, ∃ i ∈ s, bgsCoord6CoveredBy lf x.2 j (x.1 i).1 (x.1 i).2

private instance {ι : Type} (s : Finset ι) (lf : Fin 64) (x : RoundDraw ι) :
    Decidable (coversRound s lf x) := by
  unfold coversRound
  infer_instance

private def leafHits {ι : Type} [Fintype ι] (lf : Fin 64) (f : ι → LeafWord) : Finset ι :=
  hitSet (fun w : LeafWord => w.1 = lf) f

private theorem coversRound_hasHit {ι : Type} [Fintype ι] (s : Finset ι) (lf : Fin 64)
    (x : RoundDraw ι) (h : coversRound s lf x) : ∃ i ∈ s, i ∈ leafHits lf x.1 := by
  obtain ⟨i, hi, hc⟩ := h (6 : Fin 7)
  refine ⟨i, hi, (mem_hitSet _ _ _).mpr ?_⟩
  exact (show (x.1 i).1 = lf ∧ _ from hc).1

private noncomputable def activeMass {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 64) (v : Nat) : ℚ :=
  avg (fun x : RoundDraw ι =>
    indic (coversRound Finset.univ lf x) * indic ((leafHits lf x.1).card = v))

private theorem avg_active_weighted {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 64) (g : Nat → ℚ) :
    avg (fun x : RoundDraw ι => indic (coversRound Finset.univ lf x) * g (leafHits lf x.1).card) =
      ∑ v ∈ Finset.range (Fintype.card ι + 1), activeMass (ι := ι) lf v * g v := by
  unfold activeMass
  simp only [← avg_mul_right, ← avg_sum]
  apply avg_congr
  intro x
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (leafHits lf x.1).card]
  · simp [indic]
  · intro v _ hv
    simp [indic, Ne.symm hv]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)))).elim

private theorem leafHits_split_card {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (lf : Fin 64) (f : ι → LeafWord) :
    (leafHits lf f).card = (leafHits (ι := s) lf (fun i => f i)).card +
      (leafHits (ι := ↥sᶜ) lf (fun i => f i)).card := by
  let L := leafHits lf f
  have h₁ : (L ∩ s).card = (leafHits (ι := s) lf (fun i => f i)).card := by
    refine Finset.card_bij (fun i hi => (⟨i, (Finset.mem_inter.mp hi).2⟩ : s)) ?_ ?_ ?_
    · intro i hi
      exact (mem_hitSet _ _ _).mpr ((mem_hitSet _ _ _).mp (Finset.mem_inter.mp hi).1)
    · intro i _ j _ h
      exact congrArg Subtype.val h
    · intro i hi
      exact ⟨i.val, Finset.mem_inter.mpr ⟨(mem_hitSet _ _ _).mpr ((mem_hitSet _ _ _).mp hi), i.2⟩, rfl⟩
  have h₂ : (L \ s).card = (leafHits (ι := ↥sᶜ) lf (fun i => f i)).card := by
    refine Finset.card_bij (fun i hi => (⟨i, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2⟩ : ↥sᶜ)) ?_ ?_ ?_
    · intro i hi
      exact (mem_hitSet _ _ _).mpr ((mem_hitSet _ _ _).mp (Finset.mem_sdiff.mp hi).1)
    · intro i _ j _ h
      exact congrArg Subtype.val h
    · intro i hi
      exact ⟨i.val, Finset.mem_sdiff.mpr ⟨(mem_hitSet _ _ _).mpr ((mem_hitSet _ _ _).mp hi),
        Finset.mem_compl.mp i.2⟩, rfl⟩
  rw [← h₁, ← h₂, add_comm, Finset.card_sdiff_add_card_inter]

private theorem avg_leaf_count {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 64) (g : Nat → ℚ) :
    avg (fun x : ι → LeafWord => g (leafHits lf x).card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), binom (1 / 64) (Fintype.card ι) k * g k := by
  have h := avg_hit_count_eq (ι := ι) lf (by simp) g
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have he (x : ι → LeafWord) :
      leafHits lf x = hitSet (· = lf) (fun i => (x i).1) := by
    ext i
    simp [leafHits]
  rw [avg_congr (fun x => congrArg (fun t : Finset ι => g t.card) (he x))]
  rw [avg_fun_prod (fun f : ι → Fin 64 => fun _ : ι → Fin 6804 => g (hitSet (· = lf) f).card)]
  simpa only [avg_const] using h

private theorem round_motion {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (lf : Fin 64) (g : Nat → ℚ) :
    avg (fun x : RoundDraw ι => indic (coversRound s lf x) * g (leafHits lf x.1).card) =
      ∑ v ∈ Finset.range (s.card + 1), activeMass (ι := s) lf v *
        (∑ e ∈ Finset.range (Fintype.card ι - s.card + 1),
          binom (1 / 64) (Fintype.card ι - s.card) e * g (v + e)) := by
  have he (x : RoundDraw ι) : coversRound s lf x ↔
      coversRound (ι := s) Finset.univ lf (fun i => x.1 i, x.2) := by
    constructor
    · intro h j
      obtain ⟨i, hi, hp⟩ := h j
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, hp⟩
    · intro h j
      obtain ⟨i, _, hp⟩ := h j
      exact ⟨i, i.2, hp⟩
  let F (a : s → LeafWord) (b : ↥sᶜ → LeafWord) (c : Fin 6804) :=
    indic (coversRound Finset.univ lf (a,c)) * g ((leafHits lf a).card + (leafHits lf b).card)
  calc
    _ = avg (fun all : ι → LeafWord => avg (fun c => F (fun i => all i) (fun i => all i) c)) := by
      rw [avg_prod]
      apply avg_congr
      intro all
      exact avg_congr (fun c => congrArg₂ (· * ·) (indic_iff (he (all,c)))
        (congrArg g (leafHits_split_card s lf all)))
    _ = avg (fun a : s → LeafWord => avg (fun c : Fin 6804 => avg (fun b => F a b c))) := by
      rw [avg_split_indices s (fun a b => avg (F a b))]
      exact avg_congr (fun a => avg_swap (F a))
    _ = avg (fun x : RoundDraw s => indic (coversRound Finset.univ lf x) *
        avg (fun b : ↥sᶜ → LeafWord => g ((leafHits lf x.1).card + (leafHits lf b).card))) := by
      rw [avg_prod]
      refine avg_congr fun a => avg_congr fun c => ?_
      exact avg_mul _ _
    _ = _ := by
      rw [avg_active_weighted lf (fun v => avg (fun b : ↥sᶜ → LeafWord => g (v + (leafHits lf b).card)))]
      simp only [Fintype.card_coe]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      simpa only [Fintype.card_coe, Finset.card_compl] using
        (avg_leaf_count (ι := ↥sᶜ) lf (fun e => g (v + e)))

private theorem xor_eq_iff (x y z : Nat) : x ^^^ y = z ↔ x = z ^^^ y := by
  constructor <;> intro h
  · rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private abbrev CodeA := Fin 21
private abbrev CodeB := Fin 324
private abbrev CodePair := CodeA × CodeB
private abbrev Near := Fin 7
private abbrev Far := Fin 7 × Fin 8
private abbrev LeafClass := Fin 1 ⊕ Near ⊕ Far

private def classes : Fin 64 ≃ LeafClass :=
  (finSumFinEquiv (m := 1) (n := 63)).symm.trans <| Equiv.sumCongr (Equiv.refl _) <|
    (finSumFinEquiv (m := 7) (n := 56)).symm.trans <|
      Equiv.sumCongr (Equiv.refl _) (finProdFinEquiv (m := 7) (n := 8)).symm

private def leafXor (lf : Fin 64) : Fin 64 ≃ Fin 64 where
  toFun x := ⟨x.val ^^^ lf.val, Nat.xor_lt_two_pow (n := 6) x.isLt lf.isLt⟩
  invFun x := ⟨x.val ^^^ lf.val, Nat.xor_lt_two_pow (n := 6) x.isLt lf.isLt⟩
  left_inv x := Fin.ext (by simp [Nat.xor_assoc])
  right_inv x := Fin.ext (by simp [Nat.xor_assoc])

private def depth : LeafClass → Nat
  | .inl _ => 7
  | .inr (.inl r) => 3 + zone r
  | .inr (.inr r) => zone r.1

private def relativeCovered (r : Fin 64) (j : Fin 7) (compare : Bool) : Prop :=
  if j.val = 6 then r = 0 ∧ compare = true
  else
    (r.val / 2 ^ (5 - j.val) = 0 ∧ compare = true) ∨ r.val / 2 ^ (5 - j.val) = 1

private instance (r : Fin 64) (j : Fin 7) (compare : Bool) :
    Decidable (relativeCovered r j compare) := by unfold relativeCovered; infer_instance

private theorem relativeCovered_depth (r : Fin 64) (j : Fin 7) (b : Bool) :
    relativeCovered r j b ↔ j.val = depth (classes r) ∨ (j.val < depth (classes r) ∧ b = true) := by
  revert r j b
  decide

private theorem classes_same (r : Fin 64) : (classes r).isLeft = true ↔ r = 0 := by
  revert r
  decide

private theorem leaf_class_coverage (cand src : Fin 64) (cc sc : Fin 6804) (j : Fin 7) :
    bgsCoord6CoveredBy cand cc j src sc ↔
      j.val = depth (classes (leafXor cand src)) ∨
        (j.val < depth (classes (leafXor cand src)) ∧ unrankCw6 cc j ≤ unrankCw6 sc j) := by
  have he := relativeCovered_depth (leafXor cand src) j (decide (unrankCw6 cc j ≤ unrankCw6 sc j))
  simp only [decide_eq_true_eq] at he
  rw [← he]
  unfold bgsCoord6CoveredBy relativeCovered
  by_cases hj : j.val = 6
  · rw [if_pos hj, if_pos hj, decide_eq_true_eq]
    have hn : leafXor cand src = 0 ↔ src = cand := by
      constructor
      · intro h
        apply Fin.ext
        exact (xor_eq_iff _ _ 0).mp (congrArg Fin.val h) |>.trans (Nat.zero_xor _)
      · intro h
        subst src
        apply Fin.ext
        exact Nat.xor_self _
    rw [hn]
  · rw [if_neg hj, if_neg hj, decide_eq_true_eq]
    dsimp only [leafXor, Equiv.coe_fn_mk]
    rw [show (src.val ^^^ cand.val) / 2 ^ (5 - j.val) =
        src.val / 2 ^ (5 - j.val) ^^^ (cand.val / 2 ^ (5 - j.val)) by
      simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib],
      xor_eq_iff _ _ 0, xor_eq_iff _ _ 1, Nat.zero_xor, Nat.xor_comm 1]

private def codePair : Fin 6804 ≃ CodePair := (finProdFinEquiv (m := 21) (n := 324)).symm

private theorem unrank_codeA (w : Fin 6804) (j : Fin 3) :
    unrankCw6 w (j.castLE (by decide)) = unrankA6 (codePair w).1 j := by
  simp only [unrankCw6, Fin.val_castLE, dif_pos j.isLt]
  rfl

private theorem unrank_codeB (w : Fin 6804) (j : Fin 4) :
    unrankCw6 w (j.natAdd 3) = unrankB6 (codePair w).2 j := by
  simp only [unrankCw6, Fin.val_natAdd, dif_neg (show ¬ 3 + j.val < 3 by omega), Nat.add_sub_cancel_left]
  rfl

private def sourceEquiv (lf : Fin 64) : LeafWord ≃ LeafClass × CodePair :=
  Equiv.prodCongr ((leafXor lf).trans classes) codePair

private theorem sourceEquiv_hit (lf : Fin 64) (p : LeafWord) :
    (sourceEquiv lf p).1.isLeft = true ↔ p.1 = lf := by
  rw [show (sourceEquiv lf p).1 = classes (leafXor lf p.1) from rfl, classes_same]
  constructor
  · intro h
    apply Fin.ext
    exact (xor_eq_iff _ _ 0).mp (congrArg Fin.val h) |>.trans (Nat.zero_xor _)
  · intro h
    apply Fin.ext
    change p.1.val ^^^ lf.val = 0
    rw [h, Nat.xor_self]

private abbrev SplitDraw := CodePair ⊕ (Near × CodePair) ⊕ (Far × CodePair)

private def splitDraw : LeafClass × CodePair ≃ SplitDraw where
  toFun x := match x with
    | (.inl _, c) => .inl c
    | (.inr (.inl l), c) => .inr (.inl (l,c))
    | (.inr (.inr l), c) => .inr (.inr (l,c))
  invFun x := match x with
    | .inl c => (.inl 0,c)
    | .inr (.inl (l,c)) => (.inr (.inl l),c)
    | .inr (.inr (l,c)) => (.inr (.inr l),c)
  left_inv x := by
    rcases x with ⟨(i | i | i), c⟩
    · have h : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · rfl
    · rfl
  right_inv x := by rcases x with (a | a | a) <;> rfl

private def coordClass (cand : CodePair) (j : Fin 7) (src : SplitDraw) : Prop :=
  let p := splitDraw.symm src
  j.val = depth p.1 ∨ (j.val < depth p.1 ∧
    unrankCw6 (codePair.symm cand) j ≤ unrankCw6 (codePair.symm p.2) j)

private instance (cand : CodePair) (j : Fin 7) (src : SplitDraw) :
    Decidable (coordClass cand j src) := by unfold coordClass; infer_instance

private abbrev coveredClass {ι : Type} (x : ι → SplitDraw) (c : CodePair) : Prop :=
  ∀ j, ∃ i, coordClass c j (x i)

private theorem exist_mergeSum {ι α β : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (x : s → α) (y : ↥sᶜ → β) (p : α ⊕ β → Prop) :
    (∃ i, p (mergeSum s x y i)) ↔ (∃ i, p (Sum.inl (x i))) ∨ ∃ i, p (Sum.inr (y i)) := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i ∈ s
    · exact Or.inl ⟨⟨i,h⟩, by simpa [mergeSum,h] using hi⟩
    · exact Or.inr ⟨⟨i,Finset.mem_compl.mpr h⟩, by simpa [mergeSum,h] using hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨i, by simpa [mergeSum,i.2] using hi⟩
    · exact ⟨i, by simpa [mergeSum,Finset.mem_compl.mp i.2] using hi⟩

private abbrev TripleInput (S H L : Type) :=
  CodePair × (S → CodePair) × (H → Near × CodePair) × (L → Far × CodePair)

private abbrev BlockInput (a : Nat) (S D : Type) :=
  Fin a × (S → Fin a) × (D → Fin 7 × Fin a)

private def splitTriple (S H L : Type) : TripleInput S H L ≃
    BlockInput 21 (S ⊕ H) L × BlockInput 324 S H × (L → Fin 8 × CodeB) where
  toFun p :=
    ((p.1.1, Sum.elim (fun i => (p.2.1 i).1) (fun i => (p.2.2.1 i).2.1),
      fun i => ((p.2.2.2 i).1.1, (p.2.2.2 i).2.1)),
     (p.1.2, fun i => (p.2.1 i).2, fun i => ((p.2.2.1 i).1, (p.2.2.1 i).2.2)),
     fun i => ((p.2.2.2 i).1.2, (p.2.2.2 i).2.2))
  invFun p :=
    ((p.1.1,p.2.1.1), fun i => (p.1.2.1 (Sum.inl i), p.2.1.2.1 i),
      fun i => ((p.2.1.2.2 i).1,(p.1.2.1 (Sum.inr i),(p.2.1.2.2 i).2)),
      fun i => (((p.1.2.2 i).1,(p.2.2 i).1), (p.1.2.2 i).2,(p.2.2 i).2))
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    funext i
    cases i <;> rfl

private def tripleCovered {S H L : Type} (p : TripleInput S H L) : Prop :=
  ∀ j, (∃ i, coordClass p.1 j (.inl (p.2.1 i))) ∨
    (∃ i, coordClass p.1 j (.inr (.inl (p.2.2.1 i)))) ∨
    ∃ i, coordClass p.1 j (.inr (.inr (p.2.2.2 i)))

private instance {S H L : Type} [Fintype S] [Fintype H] [Fintype L] (p : TripleInput S H L) :
    Decidable (tripleCovered p) := by unfold tripleCovered; infer_instance

private theorem depth_bounds (z : Fin 7) : zone z < 3 := by unfold zone; split <;> (first | decide | split <;> decide)

private theorem tripleCovered_blocks {S H L : Type} (p : TripleInput S H L) :
    tripleCovered p ↔
      blockCovered zone unrankA6 ((splitTriple S H L p).1.1) ((splitTriple S H L p).1.2.1)
        ((splitTriple S H L p).1.2.2) ∧
      blockCovered zone unrankB6 ((splitTriple S H L p).2.1.1) ((splitTriple S H L p).2.1.2.1)
        ((splitTriple S H L p).2.1.2.2) := by
  have hA (j : Fin 3) : ((∃ i, coordClass p.1 (j.castLE (by decide)) (.inl (p.2.1 i))) ∨
      (∃ i, coordClass p.1 (j.castLE (by decide)) (.inr (.inl (p.2.2.1 i)))) ∨
      ∃ i, coordClass p.1 (j.castLE (by decide)) (.inr (.inr (p.2.2.2 i)))) ↔
      (∃ t : S ⊕ H, blockSame unrankA6 p.1.1
        (Sum.elim (fun i => (p.2.1 i).1) (fun i => (p.2.2.1 i).2.1) t) j) ∨
      ∃ t : L, blockOther zone unrankA6 p.1.1 ((p.2.2.2 t).1.1, (p.2.2.2 t).2.1) j := by
    simp only [coordClass, splitDraw, Equiv.coe_fn_symm_mk, depth, Fin.val_castLE,
      unrank_codeA, Equiv.apply_symm_apply, blockOther, blockSame, Sum.exists,
      Sum.elim_inl, Sum.elim_inr, show j.val ≠ 7 by omega, show j.val < 7 by omega,
      show ∀ z, j.val ≠ 3 + zone z by intro z; omega,
      show ∀ z, j.val < 3 + zone z by intro z; omega, false_or, true_and, or_assoc]
  have hB (j : Fin 4) : ((∃ i, coordClass p.1 (j.natAdd 3) (.inl (p.2.1 i))) ∨
      (∃ i, coordClass p.1 (j.natAdd 3) (.inr (.inl (p.2.2.1 i)))) ∨
      ∃ i, coordClass p.1 (j.natAdd 3) (.inr (.inr (p.2.2.2 i)))) ↔
      (∃ t : S, blockSame unrankB6 p.1.2 (p.2.1 t).2 j) ∨
      ∃ t : H, blockOther zone unrankB6 p.1.2 ((p.2.2.1 t).1, (p.2.2.1 t).2.2) j := by
    simp only [coordClass, splitDraw, Equiv.coe_fn_symm_mk, depth, Fin.val_natAdd,
      unrank_codeB, Equiv.apply_symm_apply, blockOther, blockSame, show 3 + j.val ≠ 7 by omega,
      show 3 + j.val < 7 by omega, Nat.add_left_cancel_iff, Nat.add_lt_add_iff_left,
      show ∀ z, 3 + j.val ≠ zone z by intro z; have := depth_bounds z; omega,
      show ∀ z, ¬ 3 + j.val < zone z by intro z; have := depth_bounds z; omega,
      false_or, true_and, false_and, exists_false, or_false]
  constructor
  · intro h
    exact ⟨fun j => (hA j).mp (h _), fun j => (hB j).mp (h _)⟩
  · rintro ⟨h₁,h₂⟩ j
    by_cases hj : j.val < 3
    · exact (hA ⟨j.val, hj⟩).mpr (h₁ _)
    · have he : (⟨j.val - 3, by omega⟩ : Fin 4).natAdd 3 = j := by
        apply Fin.ext
        simp
        omega
      exact he ▸ (hB ⟨j.val - 3, by omega⟩).mpr (h₂ _)

private def blockRate {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (m v : Nat) : ℚ :=
  (blockCount depthOf exp m v : ℚ) / ((a : ℚ) ^ (m + 1) * (z : ℚ) ^ (m - v))

private theorem avg_triple {S H L : Type} [Fintype S] [Fintype H] [Fintype L]
    [DecidableEq S] [DecidableEq H] [DecidableEq L] :
    avg (fun p : TripleInput S H L => indic (tripleCovered p)) =
      blockRate zone unrankA6 (Fintype.card S + Fintype.card H + Fintype.card L) (Fintype.card S + Fintype.card H) *
        blockRate zone unrankB6 (Fintype.card S + Fintype.card H) (Fintype.card S) := by
  have he (p : TripleInput S H L) := (indic_iff (tripleCovered_blocks p)).trans (indic_and _ _)
  let F (a : BlockInput 21 (S ⊕ H) L) := indic (blockCovered zone unrankA6 a.1 a.2.1 a.2.2)
  let G (b : BlockInput 324 S H) := indic (blockCovered zone unrankB6 b.1 b.2.1 b.2.2)
  calc
    _ = avg (fun p : BlockInput 21 (S ⊕ H) L × BlockInput 324 S H × (L → Fin 8 × CodeB) =>
        F p.1 * G p.2.1) :=
      (avg_congr he).trans (avg_equiv (splitTriple S H L) (fun p => F p.1 * G p.2.1))
    _ = avg F * avg G := by
      rw [avg_prod]
      change (avg fun a => avg fun p : BlockInput 324 S H × (L → Fin 8 × CodeB) =>
        F a * G p.1) = _
      simp_rw [avg_prod (fun p : BlockInput 324 S H × (L → Fin 8 × CodeB) => _ * G p.1),
        avg_const, avg_mul, avg_mul_right]
    _ = _ := by
      unfold F G
      rw [block_count_avg zone unrankA6 (by decide), block_count_avg zone unrankB6 (by decide)]
      simp [blockRate, Fintype.card_sum]

private def coveredTwo {S O : Type} (c : CodePair) (s : S → CodePair)
    (o : O → (Near × CodePair) ⊕ (Far × CodePair)) : Prop :=
  ∀ j, (∃ i, coordClass c j (.inl (s i))) ∨ ∃ i, coordClass c j (.inr (o i))

private instance {S O : Type} [Fintype S] [Fintype O] (c : CodePair) (s : S → CodePair)
    (o : O → (Near × CodePair) ⊕ (Far × CodePair)) :
    Decidable (coveredTwo c s o) := by unfold coveredTwo; infer_instance

private def mixedRate (m v : Nat) : ℚ :=
  ∑ b ∈ Finset.range (m - v + 1), binom (1 / 9) (m - v) b *
    blockRate zone unrankA6 m (v + b) * blockRate zone unrankB6 (v + b) v

private theorem avg_mixed {S O : Type} [Fintype S] [Fintype O] [DecidableEq S] [DecidableEq O] :
    avg (fun c : CodePair => avg (fun s : S → CodePair =>
      avg (fun o : O → (Near × CodePair) ⊕ (Far × CodePair) => indic (coveredTwo c s o)))) =
      mixedRate (Fintype.card S + Fintype.card O) (Fintype.card S) := by
  let G (c : CodePair) (s : S → CodePair) (b : Finset O) :=
    avg (fun x : (b → Near × CodePair) × (↥bᶜ → Far × CodePair) =>
      indic (tripleCovered (c,s,x.1,x.2)))
  have he (c : CodePair) (s : S → CodePair) :
      avg (fun o : O → (Near × CodePair) ⊕ (Far × CodePair) => indic (coveredTwo c s o)) =
        ∑ b : Finset O, (1 / 9 : ℚ) ^ b.card * (8 / 9 : ℚ) ^ (Fintype.card O - b.card) *
          G c s b := by
    rw [avg_sum_cases]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h₁ : ((Fintype.card (Near × CodePair) : ℚ) /
        (Fintype.card (Near × CodePair) + Fintype.card (Far × CodePair))) = 1 / 9 := by
      norm_num [Fintype.card_prod]
    have h₂ : ((Fintype.card (Far × CodePair) : ℚ) /
        (Fintype.card (Near × CodePair) + Fintype.card (Far × CodePair))) = 8 / 9 := by
      norm_num [Fintype.card_prod]
    rw [h₁,h₂]
    congr 1
    apply avg_congr
    intro x
    apply indic_iff
    unfold coveredTwo tripleCovered
    exact forall_congr' (fun j => or_congr Iff.rfl (exist_mergeSum b x.1 x.2
      (fun p => coordClass c j (.inr p))))
  have hG (b : Finset O) : avg (fun c => avg (fun s => G c s b)) =
      blockRate zone unrankA6 (Fintype.card S + Fintype.card O) (Fintype.card S + b.card) *
        blockRate zone unrankB6 (Fintype.card S + b.card) (Fintype.card S) := by
    have hc : Fintype.card S + b.card + (Fintype.card O - b.card) =
        Fintype.card S + Fintype.card O := by have := Finset.card_le_univ b; omega
    rw [← hc]
    have h := avg_triple (S := S) (H := b) (L := ↥bᶜ)
    simp only [Fintype.card_coe, Finset.card_compl] at h
    rw [← h]
    exact (avg_congr (fun c : CodePair => (avg_prod (fun p : (S → CodePair) × (b → Near × CodePair) ×
      (↥bᶜ → Far × CodePair) => indic (tripleCovered (c,p.1,p.2.1,p.2.2)))).symm)).trans
      (avg_prod (fun p : TripleInput S b ↥bᶜ => indic (tripleCovered p))).symm
  rw [avg_congr (fun c => avg_congr (he c))]
  simp only [avg_sum, avg_mul, hG]
  rw [sum_card_sets (fun k =>
    (1 / 9 : ℚ) ^ k * (8 / 9 : ℚ) ^ (Fintype.card O - k) *
      (blockRate zone unrankA6 (Fintype.card S + Fintype.card O) (Fintype.card S + k) *
        blockRate zone unrankB6 (Fintype.card S + k) (Fintype.card S)))]
  unfold mixedRate
  rw [Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binom
  rw [show (1 : ℚ) - 1 / 9 = 8 / 9 by norm_num]
  ring

private theorem activeMass_eq {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 64)
    (v : Nat) (hv : v ≤ Fintype.card ι) :
    activeMass (ι := ι) lf v = binom (1 / 64) (Fintype.card ι) v * mixedRate (Fintype.card ι) v := by
  let E := (sourceEquiv lf).trans splitDraw
  have hh (p : LeafWord) : (E p).isLeft = true ↔ p.1 = lf := by
    rw [← sourceEquiv_hit]
    rcases h : sourceEquiv lf p with ⟨l,c⟩
    rcases l with (l | l | l) <;> simp [E, h, splitDraw]
  let F (c : CodePair) (x : ι → SplitDraw) :=
    indic (coveredClass x c) * indic ((hitSet (fun p : SplitDraw => p.isLeft = true) x).card = v)
  have he (p : RoundDraw ι) : coversRound Finset.univ lf p ↔
      coveredClass (fun i => E (p.1 i)) (codePair p.2) := by
    unfold coversRound
    simp only [Finset.mem_univ, true_and]
    refine forall_congr' fun j => exists_congr fun i => ?_
    simpa [coordClass, E, sourceEquiv] using leaf_class_coverage lf (p.1 i).1 p.2 (p.1 i).2 j
  have hcard (x : ι → LeafWord) :
      leafHits lf x = hitSet (fun p : SplitDraw => p.isLeft = true) (fun i => E (x i)) := by
    ext i
    simp only [leafHits, mem_hitSet, hh]
  have hprep : activeMass (ι := ι) lf v = avg (fun c : CodePair => avg (F c)) := by
    unfold activeMass
    let e := Equiv.prodCongr codePair (Equiv.piCongrRight (fun _ : ι => E))
    calc
      _ = avg (fun p : Fin 6804 × (ι → LeafWord) => F (codePair p.1) (fun i => E (p.2 i))) := by
        rw [← avg_equiv (Equiv.prodComm _ _)]
        exact avg_congr (fun p => congrArg₂ (· * ·) (indic_iff (he (p.2,p.1)))
          (indic_iff (by change (leafHits lf p.2).card = v ↔ _; rw [hcard])))
      _ = _ := (avg_equiv e (fun p => F p.1 p.2)).trans (avg_prod _)
  rw [hprep]
  let W (s : Finset ι) (c : CodePair) := avg (fun xy :
      (s → CodePair) × (↥sᶜ → (Near × CodePair) ⊕ (Far × CodePair)) =>
        indic (coveredTwo c xy.1 xy.2))
  have hs (c : CodePair) : avg (F c) =
      ∑ s : Finset ι, (1 / 64 : ℚ) ^ s.card * (63 / 64 : ℚ) ^ (Fintype.card ι - s.card) *
        (indic (s.card = v) * W s c) := by
    rw [avg_sum_cases]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h₁ : ((Fintype.card CodePair : ℚ) /
        (Fintype.card CodePair + Fintype.card ((Near × CodePair) ⊕ (Far × CodePair)))) = 1 / 64 := by
      norm_num [Fintype.card_prod, Fintype.card_sum]
    have h₂ : ((Fintype.card ((Near × CodePair) ⊕ (Far × CodePair)) : ℚ) /
        (Fintype.card CodePair + Fintype.card ((Near × CodePair) ⊕ (Far × CodePair)))) = 63 / 64 := by
      norm_num [Fintype.card_prod, Fintype.card_sum]
    rw [h₁,h₂]
    congr 1
    rw [← avg_mul]
    refine avg_congr fun xy => ?_
    have hhit :
        hitSet (fun p : SplitDraw => p.isLeft = true) (mergeSum s xy.1 xy.2) = s := by
      ext i
      by_cases hi : i ∈ s <;> simp [mergeSum, hi]
    unfold F
    rw [hhit, mul_comm]
    congr 1
    exact indic_iff (forall_congr' (fun j => exist_mergeSum s xy.1 xy.2 (coordClass c j)))
  have hW (s : Finset ι) :
      avg (W s) = mixedRate (Fintype.card ι) s.card := by
    have hc : s.card + (Fintype.card ι - s.card) = Fintype.card ι :=
      Nat.add_sub_of_le (Finset.card_le_univ s)
    have h := avg_mixed (S := s) (O := ↥sᶜ)
    simp only [Fintype.card_coe, Finset.card_compl, hc] at h
    calc
      _ = avg (fun c : CodePair => avg (fun s' : s → CodePair => avg (fun o =>
        indic (coveredTwo c s' o)))) :=
        avg_congr (fun c => avg_prod (fun xy => indic (coveredTwo c xy.1 xy.2)))
      _ = _ := h
  rw [avg_congr hs, avg_sum]
  simp only [avg_mul, hW]
  rw [sum_card_sets (fun k =>
    (1 / 64 : ℚ) ^ k * (63 / 64 : ℚ) ^ (Fintype.card ι - k) *
      (indic (k = v) * mixedRate (Fintype.card ι) k))]
  rw [Finset.sum_eq_single v]
  · unfold binom
    rw [show (1 : ℚ) - 1 / 64 = 63 / 64 by norm_num]
    simp only [indic, if_true, one_mul]
    ring
  · intro k _ h
    simp [indic, h]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hv))).elim


/-! ## The 32-leaf final round -/

private abbrev LeafWord5 := Fin 32 × Fin 3404

private abbrev RoundDraw5 (ι : Type) := (ι → LeafWord5) × Fin 3404

private def coversRound5 {ι : Type} (s : Finset ι) (lf : Fin 32) (x : RoundDraw5 ι) : Prop :=
  ∀ j, ∃ i ∈ s, bgsCoord5CoveredBy lf x.2 j (x.1 i).1 (x.1 i).2

private instance {ι : Type} (s : Finset ι) (lf : Fin 32) (x : RoundDraw5 ι) :
    Decidable (coversRound5 s lf x) := by
  unfold coversRound5
  infer_instance

private def leafHits5 {ι : Type} [Fintype ι] (lf : Fin 32) (f : ι → LeafWord5) : Finset ι :=
  hitSet (fun w : LeafWord5 => w.1 = lf) f

private theorem coversRound5_hasHit {ι : Type} [Fintype ι] (s : Finset ι) (lf : Fin 32)
    (x : RoundDraw5 ι) (h : coversRound5 s lf x) : ∃ i ∈ s, i ∈ leafHits5 lf x.1 := by
  obtain ⟨i, hi, hc⟩ := h (5 : Fin 6)
  refine ⟨i, hi, (mem_hitSet _ _ _).mpr ?_⟩
  exact (show (x.1 i).1 = lf ∧ _ from hc).1

private noncomputable def activeMass5 {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 32) (v : Nat) : ℚ :=
  avg (fun x : RoundDraw5 ι =>
    indic (coversRound5 Finset.univ lf x) * indic ((leafHits5 lf x.1).card = v))

private abbrev CodeA5 := Fin 46
private abbrev CodeB5 := Fin 74
private abbrev CodePair5 := CodeA5 × CodeB5
private abbrev Near5 := Fin 3
private abbrev Far5 := Fin 7 × Fin 4
private abbrev LeafClass5 := Fin 1 ⊕ Near5 ⊕ Far5

private def classes5 : Fin 32 ≃ LeafClass5 :=
  (finSumFinEquiv (m := 1) (n := 31)).symm.trans <| Equiv.sumCongr (Equiv.refl _) <|
    (finSumFinEquiv (m := 3) (n := 28)).symm.trans <|
      Equiv.sumCongr (Equiv.refl _) (finProdFinEquiv (m := 7) (n := 4)).symm

private def leafXor5 (lf : Fin 32) : Fin 32 ≃ Fin 32 where
  toFun x := ⟨x.val ^^^ lf.val, Nat.xor_lt_two_pow (n := 5) x.isLt lf.isLt⟩
  invFun x := ⟨x.val ^^^ lf.val, Nat.xor_lt_two_pow (n := 5) x.isLt lf.isLt⟩
  left_inv x := Fin.ext (by simp [Nat.xor_assoc])
  right_inv x := Fin.ext (by simp [Nat.xor_assoc])

private def depth5 : LeafClass5 → Nat
  | .inl _ => 6
  | .inr (.inl r) => 3 + nearZone5 r
  | .inr (.inr r) => zone r.1

private def relativeCovered5 (r : Fin 32) (j : Fin 6) (compare : Bool) : Prop :=
  if j.val = 5 then r = 0 ∧ compare = true
  else
    (r.val / 2 ^ (4 - j.val) = 0 ∧ compare = true) ∨ r.val / 2 ^ (4 - j.val) = 1

private instance (r : Fin 32) (j : Fin 6) (compare : Bool) :
    Decidable (relativeCovered5 r j compare) := by unfold relativeCovered5; infer_instance

private theorem relativeCovered_depth5 (r : Fin 32) (j : Fin 6) (b : Bool) :
    relativeCovered5 r j b ↔ j.val = depth5 (classes5 r) ∨ (j.val < depth5 (classes5 r) ∧ b = true) := by
  revert r j b
  decide

private theorem classes_same5 (r : Fin 32) : (classes5 r).isLeft = true ↔ r = 0 := by
  revert r
  decide

private theorem leaf_class_coverage5 (cand src : Fin 32) (cc sc : Fin 3404) (j : Fin 6) :
    bgsCoord5CoveredBy cand cc j src sc ↔
      j.val = depth5 (classes5 (leafXor5 cand src)) ∨
        (j.val < depth5 (classes5 (leafXor5 cand src)) ∧ unrankCw5 cc j ≤ unrankCw5 sc j) := by
  have he := relativeCovered_depth5 (leafXor5 cand src) j (decide (unrankCw5 cc j ≤ unrankCw5 sc j))
  simp only [decide_eq_true_eq] at he
  rw [← he]
  unfold bgsCoord5CoveredBy relativeCovered5
  by_cases hj : j.val = 5
  · rw [if_pos hj, if_pos hj, decide_eq_true_eq]
    have hn : leafXor5 cand src = 0 ↔ src = cand := by
      constructor
      · intro h
        apply Fin.ext
        exact (xor_eq_iff _ _ 0).mp (congrArg Fin.val h) |>.trans (Nat.zero_xor _)
      · intro h
        subst src
        apply Fin.ext
        exact Nat.xor_self _
    rw [hn]
  · rw [if_neg hj, if_neg hj, decide_eq_true_eq]
    dsimp only [leafXor5, Equiv.coe_fn_mk]
    rw [show (src.val ^^^ cand.val) / 2 ^ (4 - j.val) =
        src.val / 2 ^ (4 - j.val) ^^^ (cand.val / 2 ^ (4 - j.val)) by
      simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib],
      xor_eq_iff _ _ 0, xor_eq_iff _ _ 1, Nat.zero_xor, Nat.xor_comm 1]

private def codePair5 : Fin 3404 ≃ CodePair5 := (finProdFinEquiv (m := 46) (n := 74)).symm

private theorem unrank_codeA5 (w : Fin 3404) (j : Fin 3) :
    unrankCw5 w (j.castLE (by decide)) = unrankA5 (codePair5 w).1 j := by
  simp only [unrankCw5, Fin.val_castLE, dif_pos j.isLt]
  rfl

private theorem unrank_codeB5 (w : Fin 3404) (j : Fin 3) :
    unrankCw5 w (j.natAdd 3) = unrankB5 (codePair5 w).2 j := by
  simp only [unrankCw5, Fin.val_natAdd, dif_neg (show ¬ 3 + j.val < 3 by omega), Nat.add_sub_cancel_left]
  rfl

private def sourceEquiv5 (lf : Fin 32) : LeafWord5 ≃ LeafClass5 × CodePair5 :=
  Equiv.prodCongr ((leafXor5 lf).trans classes5) codePair5

private theorem sourceEquiv_hit5 (lf : Fin 32) (p : LeafWord5) :
    (sourceEquiv5 lf p).1.isLeft = true ↔ p.1 = lf := by
  rw [show (sourceEquiv5 lf p).1 = classes5 (leafXor5 lf p.1) from rfl, classes_same5]
  constructor
  · intro h
    apply Fin.ext
    exact (xor_eq_iff _ _ 0).mp (congrArg Fin.val h) |>.trans (Nat.zero_xor _)
  · intro h
    apply Fin.ext
    change p.1.val ^^^ lf.val = 0
    rw [h, Nat.xor_self]

private abbrev SplitDraw5 := CodePair5 ⊕ (Near5 × CodePair5) ⊕ (Far5 × CodePair5)

private def splitDraw5 : LeafClass5 × CodePair5 ≃ SplitDraw5 where
  toFun x := match x with
    | (.inl _, c) => .inl c
    | (.inr (.inl l), c) => .inr (.inl (l,c))
    | (.inr (.inr l), c) => .inr (.inr (l,c))
  invFun x := match x with
    | .inl c => (.inl 0,c)
    | .inr (.inl (l,c)) => (.inr (.inl l),c)
    | .inr (.inr (l,c)) => (.inr (.inr l),c)
  left_inv x := by
    rcases x with ⟨(i | i | i), c⟩
    · have h : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · rfl
    · rfl
  right_inv x := by rcases x with (a | a | a) <;> rfl

private def coordClass5 (cand : CodePair5) (j : Fin 6) (src : SplitDraw5) : Prop :=
  let p := splitDraw5.symm src
  j.val = depth5 p.1 ∨ (j.val < depth5 p.1 ∧
    unrankCw5 (codePair5.symm cand) j ≤ unrankCw5 (codePair5.symm p.2) j)

private instance (cand : CodePair5) (j : Fin 6) (src : SplitDraw5) :
    Decidable (coordClass5 cand j src) := by unfold coordClass5; infer_instance

private abbrev coveredClass5 {ι : Type} (x : ι → SplitDraw5) (c : CodePair5) : Prop :=
  ∀ j, ∃ i, coordClass5 c j (x i)

private abbrev TripleInput5 (S H L : Type) :=
  CodePair5 × (S → CodePair5) × (H → Near5 × CodePair5) × (L → Far5 × CodePair5)

private abbrev BlockInput5 (a z : Nat) (S D : Type) :=
  Fin a × (S → Fin a) × (D → Fin z × Fin a)

private def splitTriple5 (S H L : Type) : TripleInput5 S H L ≃
    BlockInput5 46 7 (S ⊕ H) L × BlockInput5 74 3 S H × (L → Fin 4 × CodeB5) where
  toFun p :=
    ((p.1.1, Sum.elim (fun i => (p.2.1 i).1) (fun i => (p.2.2.1 i).2.1),
      fun i => ((p.2.2.2 i).1.1, (p.2.2.2 i).2.1)),
     (p.1.2, fun i => (p.2.1 i).2, fun i => ((p.2.2.1 i).1, (p.2.2.1 i).2.2)),
     fun i => ((p.2.2.2 i).1.2, (p.2.2.2 i).2.2))
  invFun p :=
    ((p.1.1,p.2.1.1), fun i => (p.1.2.1 (Sum.inl i), p.2.1.2.1 i),
      fun i => ((p.2.1.2.2 i).1,(p.1.2.1 (Sum.inr i),(p.2.1.2.2 i).2)),
      fun i => (((p.1.2.2 i).1,(p.2.2 i).1), (p.1.2.2 i).2,(p.2.2 i).2))
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    funext i
    cases i <;> rfl

private def tripleCovered5 {S H L : Type} (p : TripleInput5 S H L) : Prop :=
  ∀ j, (∃ i, coordClass5 p.1 j (.inl (p.2.1 i))) ∨
    (∃ i, coordClass5 p.1 j (.inr (.inl (p.2.2.1 i)))) ∨
    ∃ i, coordClass5 p.1 j (.inr (.inr (p.2.2.2 i)))

private instance {S H L : Type} [Fintype S] [Fintype H] [Fintype L] (p : TripleInput5 S H L) :
    Decidable (tripleCovered5 p) := by unfold tripleCovered5; infer_instance

private theorem depth_bounds5 (z : Fin 7) : zone z < 3 := by unfold zone; split <;> (first | decide | split <;> decide)

private theorem tripleCovered_blocks5 {S H L : Type} (p : TripleInput5 S H L) :
    tripleCovered5 p ↔
      blockCovered zone unrankA5 ((splitTriple5 S H L p).1.1) ((splitTriple5 S H L p).1.2.1)
        ((splitTriple5 S H L p).1.2.2) ∧
      blockCovered nearZone5 unrankB5 ((splitTriple5 S H L p).2.1.1) ((splitTriple5 S H L p).2.1.2.1)
        ((splitTriple5 S H L p).2.1.2.2) := by
  have hA (j : Fin 3) : ((∃ i, coordClass5 p.1 (j.castLE (by decide)) (.inl (p.2.1 i))) ∨
      (∃ i, coordClass5 p.1 (j.castLE (by decide)) (.inr (.inl (p.2.2.1 i)))) ∨
      ∃ i, coordClass5 p.1 (j.castLE (by decide)) (.inr (.inr (p.2.2.2 i)))) ↔
      (∃ t : S ⊕ H, blockSame unrankA5 p.1.1
        (Sum.elim (fun i => (p.2.1 i).1) (fun i => (p.2.2.1 i).2.1) t) j) ∨
      ∃ t : L, blockOther zone unrankA5 p.1.1 ((p.2.2.2 t).1.1, (p.2.2.2 t).2.1) j := by
    simp only [coordClass5, splitDraw5, Equiv.coe_fn_symm_mk, depth5, Fin.val_castLE,
      unrank_codeA5, Equiv.apply_symm_apply, blockOther, blockSame, Sum.exists,
      Sum.elim_inl, Sum.elim_inr, show j.val ≠ 6 by omega, show j.val < 6 by omega,
      show ∀ z, j.val ≠ 3 + nearZone5 z by intro z; omega,
      show ∀ z, j.val < 3 + nearZone5 z by intro z; omega, false_or, true_and, or_assoc]
  have hB (j : Fin 3) : ((∃ i, coordClass5 p.1 (j.natAdd 3) (.inl (p.2.1 i))) ∨
      (∃ i, coordClass5 p.1 (j.natAdd 3) (.inr (.inl (p.2.2.1 i)))) ∨
      ∃ i, coordClass5 p.1 (j.natAdd 3) (.inr (.inr (p.2.2.2 i)))) ↔
      (∃ t : S, blockSame unrankB5 p.1.2 (p.2.1 t).2 j) ∨
      ∃ t : H, blockOther nearZone5 unrankB5 p.1.2 ((p.2.2.1 t).1, (p.2.2.1 t).2.2) j := by
    simp only [coordClass5, splitDraw5, Equiv.coe_fn_symm_mk, depth5, Fin.val_natAdd,
      unrank_codeB5, Equiv.apply_symm_apply, blockOther, blockSame, show 3 + j.val ≠ 6 by omega,
      show 3 + j.val < 6 by omega, Nat.add_left_cancel_iff, Nat.add_lt_add_iff_left,
      show ∀ z, 3 + j.val ≠ zone z by intro z; have := depth_bounds5 z; omega,
      show ∀ z, ¬ 3 + j.val < zone z by intro z; have := depth_bounds5 z; omega,
      false_or, true_and, false_and, exists_false, or_false]
  constructor
  · intro h
    exact ⟨fun j => (hA j).mp (h _), fun j => (hB j).mp (h _)⟩
  · rintro ⟨h₁,h₂⟩ j
    by_cases hj : j.val < 3
    · exact (hA ⟨j.val, hj⟩).mpr (h₁ _)
    · have he : (⟨j.val - 3, by omega⟩ : Fin 3).natAdd 3 = j := by
        apply Fin.ext
        simp
        omega
      exact he ▸ (hB ⟨j.val - 3, by omega⟩).mpr (h₂ _)

private theorem avg_triple5 {S H L : Type} [Fintype S] [Fintype H] [Fintype L]
    [DecidableEq S] [DecidableEq H] [DecidableEq L] :
    avg (fun p : TripleInput5 S H L => indic (tripleCovered5 p)) =
      blockRate zone unrankA5 (Fintype.card S + Fintype.card H + Fintype.card L) (Fintype.card S + Fintype.card H) *
        blockRate nearZone5 unrankB5 (Fintype.card S + Fintype.card H) (Fintype.card S) := by
  have he (p : TripleInput5 S H L) := (indic_iff (tripleCovered_blocks5 p)).trans (indic_and _ _)
  let F (a : BlockInput5 46 7 (S ⊕ H) L) := indic (blockCovered zone unrankA5 a.1 a.2.1 a.2.2)
  let G (b : BlockInput5 74 3 S H) := indic (blockCovered nearZone5 unrankB5 b.1 b.2.1 b.2.2)
  calc
    _ = avg (fun p : BlockInput5 46 7 (S ⊕ H) L × BlockInput5 74 3 S H × (L → Fin 4 × CodeB5) =>
        F p.1 * G p.2.1) :=
      (avg_congr he).trans (avg_equiv (splitTriple5 S H L) (fun p => F p.1 * G p.2.1))
    _ = avg F * avg G := by
      rw [avg_prod]
      change (avg fun a => avg fun p : BlockInput5 74 3 S H × (L → Fin 4 × CodeB5) =>
        F a * G p.1) = _
      simp_rw [avg_prod (fun p : BlockInput5 74 3 S H × (L → Fin 4 × CodeB5) => _ * G p.1),
        avg_const, avg_mul, avg_mul_right]
    _ = _ := by
      unfold F G
      rw [block_count_avg zone unrankA5 (by decide), block_count_avg nearZone5 unrankB5 (by decide)]
      simp [blockRate, Fintype.card_sum]

private def coveredTwo5 {S O : Type} (c : CodePair5) (s : S → CodePair5)
    (o : O → (Near5 × CodePair5) ⊕ (Far5 × CodePair5)) : Prop :=
  ∀ j, (∃ i, coordClass5 c j (.inl (s i))) ∨ ∃ i, coordClass5 c j (.inr (o i))

private instance {S O : Type} [Fintype S] [Fintype O] (c : CodePair5) (s : S → CodePair5)
    (o : O → (Near5 × CodePair5) ⊕ (Far5 × CodePair5)) :
    Decidable (coveredTwo5 c s o) := by unfold coveredTwo5; infer_instance

private def mixedRate5 (m v : Nat) : ℚ :=
  ∑ b ∈ Finset.range (m - v + 1), binom (3 / 31) (m - v) b *
    blockRate zone unrankA5 m (v + b) * blockRate nearZone5 unrankB5 (v + b) v

private theorem avg_mixed5 {S O : Type} [Fintype S] [Fintype O] [DecidableEq S] [DecidableEq O] :
    avg (fun c : CodePair5 => avg (fun s : S → CodePair5 =>
      avg (fun o : O → (Near5 × CodePair5) ⊕ (Far5 × CodePair5) => indic (coveredTwo5 c s o)))) =
      mixedRate5 (Fintype.card S + Fintype.card O) (Fintype.card S) := by
  let G (c : CodePair5) (s : S → CodePair5) (b : Finset O) :=
    avg (fun x : (b → Near5 × CodePair5) × (↥bᶜ → Far5 × CodePair5) =>
      indic (tripleCovered5 (c,s,x.1,x.2)))
  have he (c : CodePair5) (s : S → CodePair5) :
      avg (fun o : O → (Near5 × CodePair5) ⊕ (Far5 × CodePair5) => indic (coveredTwo5 c s o)) =
        ∑ b : Finset O, (3 / 31 : ℚ) ^ b.card * (28 / 31 : ℚ) ^ (Fintype.card O - b.card) *
          G c s b := by
    rw [avg_sum_cases]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h₁ : ((Fintype.card (Near5 × CodePair5) : ℚ) /
        (Fintype.card (Near5 × CodePair5) + Fintype.card (Far5 × CodePair5))) = 3 / 31 := by
      norm_num [Fintype.card_prod]
    have h₂ : ((Fintype.card (Far5 × CodePair5) : ℚ) /
        (Fintype.card (Near5 × CodePair5) + Fintype.card (Far5 × CodePair5))) = 28 / 31 := by
      norm_num [Fintype.card_prod]
    rw [h₁,h₂]
    congr 1
    apply avg_congr
    intro x
    apply indic_iff
    unfold coveredTwo5 tripleCovered5
    exact forall_congr' (fun j => or_congr Iff.rfl (exist_mergeSum b x.1 x.2
      (fun p => coordClass5 c j (.inr p))))
  have hG (b : Finset O) : avg (fun c => avg (fun s => G c s b)) =
      blockRate zone unrankA5 (Fintype.card S + Fintype.card O) (Fintype.card S + b.card) *
        blockRate nearZone5 unrankB5 (Fintype.card S + b.card) (Fintype.card S) := by
    have hc : Fintype.card S + b.card + (Fintype.card O - b.card) =
        Fintype.card S + Fintype.card O := by have := Finset.card_le_univ b; omega
    rw [← hc]
    have h := avg_triple5 (S := S) (H := b) (L := ↥bᶜ)
    simp only [Fintype.card_coe, Finset.card_compl] at h
    rw [← h]
    exact (avg_congr (fun c : CodePair5 => (avg_prod (fun p : (S → CodePair5) × (b → Near5 × CodePair5) ×
      (↥bᶜ → Far5 × CodePair5) => indic (tripleCovered5 (c,p.1,p.2.1,p.2.2)))).symm)).trans
      (avg_prod (fun p : TripleInput5 S b ↥bᶜ => indic (tripleCovered5 p))).symm
  rw [avg_congr (fun c => avg_congr (he c))]
  simp only [avg_sum, avg_mul, hG]
  rw [sum_card_sets (fun k =>
    (3 / 31 : ℚ) ^ k * (28 / 31 : ℚ) ^ (Fintype.card O - k) *
      (blockRate zone unrankA5 (Fintype.card S + Fintype.card O) (Fintype.card S + k) *
        blockRate nearZone5 unrankB5 (Fintype.card S + k) (Fintype.card S)))]
  unfold mixedRate5
  rw [Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binom
  rw [show (1 : ℚ) - 3 / 31 = 28 / 31 by norm_num]
  ring

private theorem activeMass_eq5 {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 32)
    (v : Nat) (hv : v ≤ Fintype.card ι) :
    activeMass5 (ι := ι) lf v = binom (1 / 32) (Fintype.card ι) v * mixedRate5 (Fintype.card ι) v := by
  let E := (sourceEquiv5 lf).trans splitDraw5
  have hh (p : LeafWord5) : (E p).isLeft = true ↔ p.1 = lf := by
    rw [← sourceEquiv_hit5]
    rcases h : sourceEquiv5 lf p with ⟨l,c⟩
    rcases l with (l | l | l) <;> simp [E, h, splitDraw5]
  let F (c : CodePair5) (x : ι → SplitDraw5) :=
    indic (coveredClass5 x c) * indic ((hitSet (fun p : SplitDraw5 => p.isLeft = true) x).card = v)
  have he (p : RoundDraw5 ι) : coversRound5 Finset.univ lf p ↔
      coveredClass5 (fun i => E (p.1 i)) (codePair5 p.2) := by
    unfold coversRound5
    simp only [Finset.mem_univ, true_and]
    refine forall_congr' fun j => exists_congr fun i => ?_
    simpa [coordClass5, E, sourceEquiv5] using leaf_class_coverage5 lf (p.1 i).1 p.2 (p.1 i).2 j
  have hcard (x : ι → LeafWord5) :
      leafHits5 lf x = hitSet (fun p : SplitDraw5 => p.isLeft = true) (fun i => E (x i)) := by
    ext i
    simp only [leafHits5, mem_hitSet, hh]
  have hprep : activeMass5 (ι := ι) lf v = avg (fun c : CodePair5 => avg (F c)) := by
    unfold activeMass5
    let e := Equiv.prodCongr codePair5 (Equiv.piCongrRight (fun _ : ι => E))
    calc
      _ = avg (fun p : Fin 3404 × (ι → LeafWord5) => F (codePair5 p.1) (fun i => E (p.2 i))) := by
        rw [← avg_equiv (Equiv.prodComm _ _)]
        exact avg_congr (fun p => congrArg₂ (· * ·) (indic_iff (he (p.2,p.1)))
          (indic_iff (by change (leafHits5 lf p.2).card = v ↔ _; rw [hcard])))
      _ = _ := (avg_equiv e (fun p => F p.1 p.2)).trans (avg_prod _)
  rw [hprep]
  let W (s : Finset ι) (c : CodePair5) := avg (fun xy :
      (s → CodePair5) × (↥sᶜ → (Near5 × CodePair5) ⊕ (Far5 × CodePair5)) =>
        indic (coveredTwo5 c xy.1 xy.2))
  have hs (c : CodePair5) : avg (F c) =
      ∑ s : Finset ι, (1 / 32 : ℚ) ^ s.card * (31 / 32 : ℚ) ^ (Fintype.card ι - s.card) *
        (indic (s.card = v) * W s c) := by
    rw [avg_sum_cases]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h₁ : ((Fintype.card CodePair5 : ℚ) /
        (Fintype.card CodePair5 + Fintype.card ((Near5 × CodePair5) ⊕ (Far5 × CodePair5)))) = 1 / 32 := by
      norm_num [Fintype.card_prod, Fintype.card_sum]
    have h₂ : ((Fintype.card ((Near5 × CodePair5) ⊕ (Far5 × CodePair5)) : ℚ) /
        (Fintype.card CodePair5 + Fintype.card ((Near5 × CodePair5) ⊕ (Far5 × CodePair5)))) = 31 / 32 := by
      norm_num [Fintype.card_prod, Fintype.card_sum]
    rw [h₁,h₂]
    congr 1
    rw [← avg_mul]
    refine avg_congr fun xy => ?_
    have hhit :
        hitSet (fun p : SplitDraw5 => p.isLeft = true) (mergeSum s xy.1 xy.2) = s := by
      ext i
      by_cases hi : i ∈ s <;> simp [mergeSum, hi]
    unfold F
    rw [hhit, mul_comm]
    congr 1
    exact indic_iff (forall_congr' (fun j => exist_mergeSum s xy.1 xy.2 (coordClass5 c j)))
  have hW (s : Finset ι) :
      avg (W s) = mixedRate5 (Fintype.card ι) s.card := by
    have hc : s.card + (Fintype.card ι - s.card) = Fintype.card ι :=
      Nat.add_sub_of_le (Finset.card_le_univ s)
    have h := avg_mixed5 (S := s) (O := ↥sᶜ)
    simp only [Fintype.card_coe, Finset.card_compl, hc] at h
    calc
      _ = avg (fun c : CodePair5 => avg (fun s' : s → CodePair5 => avg (fun o =>
        indic (coveredTwo5 c s' o)))) :=
        avg_congr (fun c => avg_prod (fun xy => indic (coveredTwo5 c xy.1 xy.2)))
      _ = _ := h
  rw [avg_congr hs, avg_sum]
  simp only [avg_mul, hW]
  rw [sum_card_sets (fun k =>
    (1 / 32 : ℚ) ^ k * (31 / 32 : ℚ) ^ (Fintype.card ι - k) *
      (indic (k = v) * mixedRate5 (Fintype.card ι) k))]
  rw [Finset.sum_eq_single v]
  · unfold binom
    rw [show (1 : ℚ) - 1 / 32 = 31 / 32 by norm_num]
    simp only [indic, if_true, one_mul]
    ring
  · intro k _ h
    simp [indic, h]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hv))).elim

private def areaCounts : Array Nat := #[
  21, 22414, 2541, 5021710, 731886,
  87987, 892299478, 134566578, 18719758, 2334153,
  146659311166, 22125499254, 3179942806, 437765622, 56002611,
  23231629496014, 3483109517730, 504560552014, 71417648538, 9828289174,
  1280862561]

private def guardCounts : Array Nat := #[
  324, 22653570, 5101656, 106630399690,
  23688598470, 3526576440, 330541304645022, 72115671615618,
  11648137246692, 1613176891008, 897217720394217802, 190351219868430282,
  31377574373139004, 4661397516184626, 636399367166664, 2291851932937250650590,
  474125562215555958258, 78213000626704272024, 11881139769701165982, 1714309044707070780,
  234031475690385216]

private def countAt (table : Array Nat) (m v : Nat) : Nat :=
  table.getD (m * (m - 1) / 2 + (v - 1)) 0

private def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

private theorem sumNat_eq (n : Nat) (f : Nat → Nat) :
    sumNat n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, Finset.sum_range_succ]

private def fastChoose (n k : Nat) : Nat := n.descFactorial k / k.factorial

private theorem fastChoose_eq (n k : Nat) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

private def roundWays (m v : Nat) : Nat :=
  if v = 0 then 0 else
    fastChoose m v * sumNat (m - v + 1) (fun b =>
      fastChoose (m - v) b * countAt areaCounts m (v + b) * countAt guardCounts (v + b) v *
        (8 * 324) ^ (m - v - b))

private def scaledDen : Nat := 2 ^ 128

private def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

private theorem div_le_ceilDiv (n d : Nat) (hd : 0 < d) :
    (n : ℚ) / d ≤ ceilDiv n d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast (show n ≤ ceilDiv n d * d by
    have h := Nat.mod_add_div (n + d - 1) d
    have hl := Nat.mod_lt (n + d - 1) hd
    unfold ceilDiv
    rw [Nat.mul_comm]
    omega)

private def smoothNat (b : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, i => f i
  | n + 1, i => b * smoothNat b f n i + smoothNat b f n (i + 1)

private def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

private theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) : withNat n k = k n := by cases n <;> rfl

private def pack (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + B * pack B n (fun i => f (i + 1))

private def lane (B x i : Nat) : Nat := x / B ^ i % B

private def packedSmooth (B b : Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n + 1 => withNat (packedSmooth B b x n) fun p => b * p + p / B

private theorem pack_add (B n : Nat) (f g : Nat → Nat) :
    pack B n (fun i => f i + g i) = pack B n f + pack B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack, ih]; ring

private theorem pack_mul (B n b : Nat) (f : Nat → Nat) :
    pack B n (fun i => b * f i) = b * pack B n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack, ih]; ring

private theorem pack_last (B n : Nat) (f : Nat → Nat) :
    pack B (n + 1) f = pack B n f + B ^ n * f n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    conv_lhs => rw [pack, ih]
    rw [pack, pow_succ]
    ring

private theorem pack_congr (B n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i = g i) :
    pack B n f = pack B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack, h 0 (Nat.zero_lt_succ n), ih _ _ (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

private theorem pack_lane (B n : Nat) (f : Nat → Nat) (hB : 0 < B) (hf : ∀ i < n, f i < B)
    (i : Nat) (hi : i < n) :
    lane B (pack B n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [lane, pack, pow_zero, Nat.div_one, Nat.mul_comm B, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (hf 0 (Nat.zero_lt_succ n))
    | succ i =>
      have hdiv : pack B (n + 1) f / B = pack B n (fun i => f (i + 1)) := by
        rw [pack, Nat.mul_comm B, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]
      rw [lane, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact ih _ (fun j hj => hf (j + 1) (by omega)) i (by omega)

private def laneBase (q : Nat) : Nat := 2 ^ (130 + 6 * q)

private theorem laneBase_pos (q : Nat) : 0 < laneBase q := by unfold laneBase; positivity

private theorem smoothNat_zero (b q : Nat) (f : Nat → Nat) (hf : ∀ i, q < i → f i = 0)
    (n i : Nat) (hi : q < i) : smoothNat b f n i = 0 := by
  induction n generalizing i with
  | zero => exact hf i hi
  | succ n ih => simp [smoothNat, ih i hi, ih (i + 1) (by omega)]

private theorem smoothNat_bound (b c : Nat) (f : Nat → Nat) (hf : ∀ i, f i ≤ c) (n i : Nat) :
    smoothNat b f n i ≤ c * (b + 1) ^ n := by
  induction n generalizing i with
  | zero => simpa [smoothNat] using hf i
  | succ n ih =>
    rw [smoothNat, pow_succ]
    calc
      _ ≤ b * (c * (b + 1) ^ n) + c * (b + 1) ^ n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (ih _)
      _ = _ := by ring

private theorem packedSmooth_eq (B b q : Nat) (f : Nat → Nat) (n : Nat)
    (hB : 0 < B) (hf : ∀ i, q < i → f i = 0)
    (hc : ∀ r ≤ n, ∀ i, smoothNat b f r i < B) :
    packedSmooth B b (pack B (q + 1) f) n = pack B (q + 1) (smoothNat b f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packedSmooth, withNat_eq, ih (fun r hr => hc r (Nat.le_succ_of_le hr))]
    have hdiv : pack B (q + 1) (smoothNat b f n) / B =
        pack B (q + 1) (fun i => smoothNat b f n (i + 1)) := by
      conv_lhs => rw [pack, Nat.mul_comm B, Nat.add_mul_div_right _ _ hB,
        Nat.div_eq_of_lt (hc n (Nat.le_succ n) 0), zero_add]
      rw [pack_last B q (fun i => smoothNat b f n (i + 1)), smoothNat_zero b q f hf n (q+1) (by omega),
        mul_zero, add_zero]
    rw [hdiv, ← pack_mul, ← pack_add]
    rfl

private theorem scaledDen_pos : 0 < scaledDen := by decide

private theorem smooth_fits (q b : Nat) (hb : b + 1 ≤ 64) (f : Nat → Nat)
    (hf : ∀ i, f i ≤ scaledDen) (r : Nat) (hr : r ≤ q) (i : Nat) :
    smoothNat b f r i < laneBase q := by
  apply (smoothNat_bound b scaledDen f hf r i).trans_lt
  calc
    _ ≤ scaledDen * 64 ^ q := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hb r).trans (Nat.pow_le_pow_right (by decide : 0 < 64) hr))
    _ = 2 ^ (128 + 6 * q) := by
      rw [scaledDen, pow_add, pow_mul]
      rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

private def padded (q : Nat) (f : Nat → Nat) (i : Nat) : Nat := if i ≤ q then f i else 0

private theorem pack_padded (B q : Nat) (f : Nat → Nat) :
    pack B (q + 1) (padded q f) = pack B (q + 1) f :=
  pack_congr _ _ _ _ (fun i hi => if_pos (by omega))

private theorem lane_smooth (q b : Nat) (hb : b + 1 ≤ 64) (f : Nat → Nat)
    (hf : ∀ i, f i ≤ scaledDen) (r i : Nat) (h : i + r ≤ q) :
    lane (laneBase q) (packedSmooth (laneBase q) b (pack (laneBase q) (q + 1) f) r) i =
      smoothNat b f r i := by
  have hn : r ≤ q := by omega
  have hf' (i : Nat) : padded q f i ≤ scaledDen := by
    unfold padded
    split
    · exact hf i
    · exact Nat.zero_le _
  have hz : ∀ i, q < i → padded q f i = 0 := fun j hj => if_neg (by omega)
  have hc : ∀ n ≤ r, ∀ j, smoothNat b (padded q f) n j < laneBase q :=
    fun n hnr j => smooth_fits q b hb _ hf' n (hnr.trans hn) j
  rw [← pack_padded, packedSmooth_eq _ _ q (padded q f) r (laneBase_pos q) hz hc,
    pack_lane _ _ _ (laneBase_pos q) (fun j _ => hc r le_rfl j) _ (by omega)]
  clear hc hn
  induction r generalizing i with
  | zero => exact if_pos (by omega)
  | succ r ih => rw [smoothNat, smoothNat, ih i (by omega), ih (i + 1) (by omega)]

private theorem smoothNat_sum (b : Nat) (f : Nat → Nat) (n i : Nat) :
    smoothNat b f n i = ∑ k ∈ Finset.range (n + 1), n.choose k * b ^ (n - k) * f (i + k) := by
  induction n generalizing i with
  | zero => simp [smoothNat]
  | succ n ih =>
    rw [smoothNat, ih, ih, Finset.mul_sum]
    let term (j k t : Nat) := j.choose k * b ^ (j - k) * f (t + k)
    have h (k : Nat) (hk : k ∈ Finset.range (n + 1 + 1)) :
        term (n + 1) k i =
          (if k < n + 1 then b * term n k i else 0) +
            (if k = 0 then 0 else term n (k - 1) (i + 1)) := by
      have hk := Finset.mem_range.mp hk
      cases k with
      | zero => simp [term, pow_succ]; ring
      | succ k =>
        by_cases hl : k + 1 < n + 1
        · rw [if_pos hl, if_neg (Nat.succ_ne_zero _)]
          simp only [term, Nat.choose_succ_succ, Nat.add_sub_add_right, Nat.add_sub_cancel]
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]
          rw [show i + 1 + k = i + (k + 1) by omega]
          ring
        · have hk' : k = n := by omega
          subst k
          simp [term, Nat.add_left_comm, Nat.add_comm]
    rw [show (∑ k ∈ Finset.range (n + 1 + 1), (n+1).choose k * b ^ (n + 1 - k) * f (i + k)) =
        ∑ k ∈ Finset.range (n + 1 + 1), term (n + 1) k i by rfl, Finset.sum_congr rfl h,
      Finset.sum_add_distrib]
    congr 1
    · symm
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, if_false, add_zero]
      exact Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.mp hk))
    · symm
      rw [Finset.sum_range_succ']
      simp only [if_true, add_zero]
      exact Finset.sum_congr rfl (fun k _ => by simp [term])

private theorem binom_as_nat (b n k : Nat) (hk : k ≤ n) :
    binom (1 / (b + 1 : ℚ)) n k =
      (n.choose k * b ^ (n - k) : Nat) / ((b + 1 : ℚ) ^ n) := by
  unfold binom
  have hn : (b + 1 : ℚ) ≠ 0 := by positivity
  rw [show (1 : ℚ) - 1 / (b + 1 : ℚ) = b / (b + 1 : ℚ) by field_simp; ring]
  push_cast
  rw [div_pow, div_pow, one_pow, mul_div_assoc, mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hk]
  simp

private theorem smooth_weighted (b n i : Nat) (f : Nat → Nat) :
    ∑ k ∈ Finset.range (n + 1), binom (1 / (b + 1 : ℚ)) n k *
        ((f (i + k) : ℚ) / scaledDen) =
      (smoothNat b f n i : ℚ) / ((b + 1 : ℚ) ^ n * scaledDen) := by
  rw [smoothNat_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [binom_as_nat _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), div_mul_div_comm]
  push_cast
  rfl

private def tablesCorrect : Prop :=
  ∀ m v : Nat, 1 ≤ v → v ≤ m → m ≤ 6 →
    blockCount zone unrankA6 m v = (countAt areaCounts m v : Int) ∧
    blockCount zone unrankB6 m v = (countAt guardCounts m v : Int)

private theorem roundWays_eq (ht : tablesCorrect) (m v : Nat) (hv : 1 ≤ v) (hvm : v ≤ m)
    (hm : m ≤ 6) :
    (roundWays m v : ℚ) / (64 ^ m * 6804 ^ (m + 1)) =
      binom (1 / 64) m v * mixedRate m v := by
  rw [roundWays, if_neg (by omega), sumNat_eq]
  push_cast
  rw [fastChoose_eq, Finset.mul_sum, Finset.sum_div, mixedRate, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b ≤ m - v := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  have he : v + b + (m - v - b) = m := by omega
  have he₁ : v + b - v = b := by omega
  have he₂ : m - (v + b) = m - v - b := by omega
  have he₃ : m - v - b + b = m - v := by omega
  rw [fastChoose_eq, blockRate, blockRate, (ht m (v+b) (by omega) (by omega) hm).1,
    (ht (v+b) v hv (by omega) (by omega)).2, he₁, he₂]
  have hw₁ : binom (1 / 64) m v = ((m.choose v * 63 ^ (m-v) : Nat) : ℚ) / 64 ^ m := by
    simpa only [Nat.cast_ofNat, show (63 : ℚ) + 1 = 64 by norm_num] using binom_as_nat 63 m v hvm
  have hw₂ : binom (1 / 9) (m-v) b = (((m-v).choose b * 8 ^ (m-v-b) : Nat) : ℚ) / 9 ^ (m-v) := by
    simpa only [Nat.cast_ofNat, show (8 : ℚ) + 1 = 9 by norm_num] using binom_as_nat 8 (m-v) b hb'
  rw [hw₁, hw₂]
  push_cast
  rw [show (2592 : ℚ) ^ (m - v - b) = 8 ^ (m - v - b) * 324 ^ (m - v - b) by rw [← mul_pow]; norm_num,
    show (6804 : ℚ) ^ (m + 1) = 21 ^ (m + 1) * 324 ^ (m + 1) by rw [← mul_pow]; norm_num,
    show (63 : ℚ) ^ (m - v) = 7 ^ (m - v) * 9 ^ (m - v) by rw [← mul_pow]; norm_num,
    show (324 : ℚ) ^ (m + 1) = 324 ^ (v + b + 1) * 324 ^ (m - v - b) by
      rw [← pow_add]; congr 1; omega,
    show (7 : ℚ) ^ (m - v) = 7 ^ (m - v - b) * 7 ^ b by rw [← pow_add, he₃]]
  field_simp

private theorem activeMass_zero {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 64) :
    activeMass (ι := ι) lf 0 = 0 := by
  unfold activeMass
  calc
    _ = avg (fun _ : RoundDraw ι => 0) := by
      refine avg_congr fun x => ?_
      by_cases h : coversRound Finset.univ lf x
      · obtain ⟨i, _, hi⟩ := coversRound_hasHit Finset.univ lf x h
        have hc : (leafHits lf x.1).card ≠ 0 :=
          (Finset.card_pos.mpr ⟨i,hi⟩).ne'
        simp [indic, h, hc]
      · simp [indic,h]
    _ = _ := avg_const 0

private def upperStepNat (q : Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  if m ≤ 6 then
    ceilDiv (sumNat (m + 1) (fun v => roundWays m v * smoothNat 63 f (q - m) v))
      (64 ^ q * 6804 ^ (m + 1))
  else
    ceilDiv (smoothNat 63 f q 0 - 63 ^ m * smoothNat 63 f (q - m) 0) (64 ^ q)

private theorem smooth_weighted64 (f : Nat → Nat) (n i : Nat) :
    ∑ k ∈ Finset.range (n + 1), binom (1 / 64) n k * ((f (i+k) : ℚ) / scaledDen) =
      (smoothNat 63 f n i : ℚ) / (64 ^ n * scaledDen) :=
  by simpa only [Nat.cast_ofNat, show (63 : ℚ) + 1 = 64 by norm_num] using smooth_weighted 63 n i f

private theorem round_nohit {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (lf : Fin 64)
    (g : Nat → ℚ) :
    avg (fun z : ι → LeafWord => indic ((leafHits (ι := s) lf (fun i => z i)).card = 0) *
        g (leafHits lf z).card) =
      (63 / 64 : ℚ) ^ s.card * avg (fun y : ↥sᶜ → LeafWord => g (leafHits lf y).card) := by
  calc
    _ = avg (fun z : ι → LeafWord => indic ((leafHits (ι := s) lf (fun i => z i)).card = 0) *
        g (leafHits (ι := ↥sᶜ) lf (fun i => z i)).card) := by
      refine avg_congr fun z => ?_
      by_cases h : (leafHits (ι := s) lf (fun i => z i)).card = 0
      · rw [leafHits_split_card s lf z, h, zero_add]
      · simp [indic, h]
    _ = _ := by
      rw [avg_split_indices s (fun a b => indic ((leafHits lf a).card = 0) * g (leafHits lf b).card)]
      simp only [avg_mul, avg_mul_right]
      congr 1
      rw [avg_leaf_count (ι := s) lf (fun k => indic (k = 0))]
      rw [Finset.sum_eq_single 0]
      · simp [indic, binom, Fintype.card_coe]
        norm_num
      · intro k _ hk
        simp [indic, hk]
      · simp

private theorem round_bound_nat {ι : Type} [Fintype ι] [DecidableEq ι] (ht : tablesCorrect)
    (s : Finset ι) (lf : Fin 64) (f : Nat → Nat) :
    avg (fun x : RoundDraw ι => indic (coversRound s lf x) *
        ((f (leafHits lf x.1).card : ℚ) / scaledDen)) ≤
      (upperStepNat (Fintype.card ι) f s.card : ℚ) / scaledDen := by
  let q := Fintype.card ι
  let m := s.card
  have hmq : m ≤ q := Finset.card_le_univ s
  have hD : (0 : ℚ) < scaledDen := by exact_mod_cast scaledDen_pos
  by_cases hm : m ≤ 6
  · rw [round_motion s lf (fun i => (f i : ℚ) / scaledDen), upperStepNat, if_pos hm]
    have hmass (v : Nat) (hv : v ∈ Finset.range (m+1)) :
        activeMass (ι := s) lf v = (roundWays m v : ℚ) / (64 ^ m * 6804 ^ (m+1)) := by
      cases v with
      | zero => rw [activeMass_zero, roundWays, if_pos rfl, Nat.cast_zero, zero_div]
      | succ v =>
        rw [activeMass_eq _ _ (by rw [Fintype.card_coe]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hv)),
          Fintype.card_coe, roundWays_eq ht _ _ (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) hm]
    have he : (∑ v ∈ Finset.range (m+1), activeMass (ι := s) lf v *
          (∑ e ∈ Finset.range (q-m+1), binom (1/64) (q-m) e * (f (v+e) / (scaledDen : ℚ)))) =
        ((sumNat (m+1) (fun v => roundWays m v * smoothNat 63 f (q-m) v) : ℚ) /
          (64 ^ q * 6804 ^ (m+1))) / scaledDen := by
      rw [sumNat_eq]
      push_cast
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hmass v hv, smooth_weighted64, div_mul_div_comm, div_div]
      congr 1
      calc
        _ = ((64 : ℚ) ^ m * 64 ^ (q - m)) * 6804 ^ (m+1) * scaledDen := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hmq]
    rw [he]
    apply div_le_div_of_nonneg_right _ hD.le
    have h := div_le_ceilDiv (sumNat (m+1) (fun v => roundWays m v * smoothNat 63 f (q-m) v))
      (64 ^ q * 6804 ^ (m+1)) (by positivity)
    push_cast at h
    exact h
  · let g (j : Nat) : ℚ := f j / scaledDen
    let bad (z : ι → LeafWord) : Prop := (leafHits (ι := s) lf (fun i => z i)).card = 0
    have hcov (x : RoundDraw ι) : coversRound s lf x → ¬ bad x.1 := by
      intro h hz
      obtain ⟨i,hi,hleaf⟩ := coversRound_hasHit s lf x h
      have he := (mem_hitSet (fun p : LeafWord => p.1 = lf) x.1 i).mp hleaf
      have hh : (⟨i,hi⟩ : s) ∈ leafHits lf (fun i : s => x.1 i) := (mem_hitSet _ _ _).mpr he
      exact (Finset.card_pos.mpr ⟨_,hh⟩).ne' hz
    have ha :
        avg (fun z : ι → LeafWord => indic (¬ bad z) * g (leafHits lf z).card) =
          (smoothNat 63 f q 0 : ℚ) / (64 ^ q * scaledDen) -
          (63 / 64 : ℚ) ^ m * ((smoothNat 63 f (q-m) 0 : ℚ) / (64 ^ (q-m) * scaledDen)) := by
      simp only [indic_not, sub_mul, one_mul, avg_sub]
      rw [round_nohit s lf g, avg_leaf_count (ι := ι) lf g, avg_leaf_count (ι := ↥sᶜ) lf g]
      simp only [Fintype.card_coe, Finset.card_compl, g]
      have h0 (n : Nat) := smooth_weighted64 f n 0
      simp only [zero_add] at h0
      rw [h0, h0]
    calc
      _ ≤ avg (fun x : RoundDraw ι => indic (¬ bad x.1) * g (leafHits lf x.1).card) :=
        avg_mono (fun x => mul_le_mul_of_nonneg_right (indic_mono (hcov x))
          (div_nonneg (Nat.cast_nonneg _) hD.le))
      _ = avg (fun z : ι → LeafWord => indic (¬ bad z) * g (leafHits lf z).card) := by
        rw [avg_prod]
        exact avg_congr (fun z => avg_const (α := Fin 6804)
          (indic (¬ bad z) * g (leafHits lf z).card))
      _ = _ - _ := ha
      _ ≤ _ := by
        rw [upperStepNat, if_neg hm]
        have he : (63 / 64 : ℚ) ^ m *
            ((smoothNat 63 f (q-m) 0 : ℚ) / (64 ^ (q-m) * scaledDen)) =
            ((63 ^ m * smoothNat 63 f (q-m) 0 : Nat) : ℚ) / (64 ^ q * scaledDen) := by
          rw [div_pow, div_mul_div_comm, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hmq]
          push_cast
          rfl
        rw [he, ← sub_div, ← div_div]
        apply div_le_div_of_nonneg_right _ hD.le
        let a := smoothNat 63 f q 0
        let b := 63 ^ m * smoothNat 63 f (q - m) 0
        apply le_trans _ (div_le_ceilDiv (a-b) (64^q) (by positivity))
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        apply div_le_div_of_nonneg_right _ (by positivity)
        change (a : ℚ) - b ≤ ((a-b : Nat) : ℚ)
        by_cases hab : b ≤ a
        · rw [Nat.cast_sub hab]
        · rw [Nat.sub_eq_zero_of_le (show a ≤ b by omega), Nat.cast_zero]
          exact sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by omega))

/-! ## Tree collision weights -/

private def signatures : Nat := 2 ^ 40
private def treeRate : ℚ := 1 / (HT_TOTAL_TREES : ℚ)
private def zeroHitBound : ℚ := (5699 / 10 ^ 8) * (1000001 / 1000000)
private def poissonTerm (q : Nat) : ℚ := (4096 / 419 : ℚ) ^ q / q.factorial
private def acceptRate : ℚ := (HMSG_ACCEPT_COUNT : ℚ) / 2 ^ 256

private theorem binom_sum (p : ℚ) (n : Nat) :
    ∑ k ∈ Finset.range (n + 1), binom p n k = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binom
  ring

private theorem binom_tail (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : Nat) (hk : k ≤ n) :
    (∑ q ∈ (Finset.range (n + 1)).filter (k ≤ ·), binom p n q) ≤
      (n.choose k : ℚ) * p ^ k := by
  calc
    _ ≤ ∑ q ∈ (Finset.range (n + 1)).filter (k ≤ ·), binom p n q * (q.choose k : ℚ) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hc : (1 : ℚ) ≤ q.choose k := by exact_mod_cast Nat.choose_pos (Finset.mem_filter.mp hq).2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (binom_nonneg hp hp1 n q)
    _ = ∑ r ∈ Finset.range (n - k + 1), ((n.choose k : ℚ) * p ^ k) * binom p (n - k) r := by
      refine Finset.sum_bij (fun q _ => q - k) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
        omega
      · intro q hq q' hq' he
        simp only [Finset.mem_filter, Finset.mem_range] at hq hq'
        omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        refine ⟨r + k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_range] at hq
        have hchoose : (n.choose q : ℚ) * q.choose k = (n.choose k : ℚ) * (n - k).choose (q - k) := by
          exact_mod_cast Nat.choose_mul hq.2
        have hexp : p ^ q = p ^ k * p ^ (q - k) := by rw [← pow_add, Nat.add_sub_of_le hq.2]
        unfold binom
        rw [show n - k - (q - k) = n - q by omega, hexp]
        calc
          _ = ((n.choose q : ℚ) * q.choose k) * p ^ k * p ^ (q - k) * (1 - p) ^ (n - q) := by ring
          _ = _ := by rw [hchoose]; ring
    _ = _ := by rw [← Finset.mul_sum, binom_sum, mul_one]

private theorem choose_rate_le (q : Nat) : (signatures.choose q : ℚ) * treeRate ^ q ≤ poissonTerm q := by
  have hf : (0 : ℚ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  apply (le_div_iff₀ hf).mpr
  calc
    _ = (signatures.descFactorial q : ℚ) * treeRate ^ q := by
      have h := congrArg (Nat.cast (R := ℚ)) (Nat.descFactorial_eq_factorial_mul_choose signatures q)
      push_cast at h
      rw [h]
      ring
    _ ≤ (signatures : ℚ) ^ q * treeRate ^ q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow signatures q)
        (pow_nonneg (by norm_num [treeRate, HT_TOTAL_TREES]) _)
    _ = _ := by rw [← mul_pow]; congr 1; norm_num [signatures, treeRate, HT_TOTAL_TREES]

private theorem zero_hits : (1 - treeRate) ^ signatures ≤ 5699 / 10 ^ 8 := by
  have hp : (0 : ℝ) ≤ 1 - (treeRate : ℝ) := by norm_num [treeRate, HT_TOTAL_TREES]
  have hpq : (0 : ℚ) ≤ 1 - treeRate := by norm_num [treeRate, HT_TOTAL_TREES]
  have hle1 : 1 - treeRate ≤ 1 := by norm_num [treeRate, HT_TOTAL_TREES]
  have hx := Real.add_one_le_exp (-(treeRate : ℝ))
  have hone : (1 - (treeRate : ℝ)) ^ HT_TOTAL_TREES ≤ (36788 : ℝ) / 100000 := by
    calc
      _ ≤ Real.exp (-(treeRate : ℝ)) ^ HT_TOTAL_TREES :=
        pow_le_pow_left₀ hp (by simpa only [neg_add_eq_sub] using hx) _
      _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num [treeRate, HT_TOTAL_TREES]
      _ ≤ _ := NumericBounds.exp_neg_one_upper.le.trans (by norm_num)
  have hq : (1 - treeRate) ^ HT_TOTAL_TREES ≤ 36788 / 100000 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hone
  have hnum : ((36788 : ℚ) / 100000) ^ 215 ≤ ((5699 : ℚ) / 10 ^ 8) ^ 22 := by decide +kernel
  have hc : ((1 - treeRate) ^ signatures) ^ 22 ≤ ((5699 : ℚ) / 10 ^ 8) ^ 22 := by
    rw [← pow_mul]
    have hpow : (1 - treeRate) ^ (signatures * 22) ≤ ((1 - treeRate) ^ HT_TOTAL_TREES) ^ 215 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hpq hle1 (by decide : HT_TOTAL_TREES * 215 ≤ signatures * 22)
    exact hpow.trans ((pow_le_pow_left₀ (by norm_num [treeRate, HT_TOTAL_TREES]) hq 215).trans hnum)
  exact le_of_not_gt fun h => (not_lt_of_ge hc) (pow_lt_pow_left₀ h (by norm_num) (by decide))

private theorem miss_power_bound : (1 - treeRate) ^ (signatures - 85) ≤ zeroHitBound := by
  have hp : 0 ≤ 1 - treeRate := by norm_num [treeRate, HT_TOTAL_TREES]
  have hm : (1000000 : ℚ) / 1000001 ≤ (1 - treeRate) ^ 85 := by
    calc
      _ ≤ 1 + 85 * (-treeRate) := by norm_num [treeRate, HT_TOTAL_TREES]
      _ ≤ _ := by
        simpa [sub_eq_add_neg, add_comm] using
          (one_add_mul_le_pow (show -2 ≤ -treeRate by norm_num [treeRate, HT_TOTAL_TREES]) 85)
  have he : (1 - treeRate) ^ (signatures - 85) * (1 - treeRate) ^ 85 =
      (1 - treeRate) ^ signatures := by
    rw [← pow_add, Nat.sub_add_cancel (by decide : 85 ≤ signatures)]
  have hh := (mul_le_mul_of_nonneg_left hm (pow_nonneg hp (signatures - 85))).trans
    (he ▸ zero_hits)
  unfold zeroHitBound
  linarith only [hh]

private theorem small_tree_weight (q : Nat) (hq : q ≤ 85) :
    binom treeRate signatures q ≤ poissonTerm q * zeroHitBound := by
  have hw : (1 - treeRate) ^ (signatures - q) ≤ (1 - treeRate) ^ (signatures - 85) :=
    pow_le_pow_of_le_one (by norm_num [treeRate, HT_TOTAL_TREES]) (by norm_num [treeRate, HT_TOTAL_TREES]) (Nat.sub_le_sub_left hq _)
  unfold binom
  exact mul_le_mul (choose_rate_le q) (hw.trans miss_power_bound)
    (pow_nonneg (by norm_num [treeRate, HT_TOTAL_TREES]) _) (by unfold poissonTerm; positivity)

-- Apply the small-count binomial bound through 85. The DP itself stops at 75.
-- The DP handles counts through 75. The zero-hit factor also bounds counts 76 through 85,
-- and the factorial-moment bound handles counts from 86 onward.
private theorem weighted_tree_bound (p : Nat → ℚ) (hp0 : ∀ q, 0 ≤ p q)
    (hp1 : ∀ q, p q ≤ 1) :
    (∑ q ∈ Finset.range (signatures + 1), binom treeRate signatures q * p q) ≤
      zeroHitBound * (∑ q ∈ Finset.range 86, poissonTerm q * p q) + poissonTerm 86 := by
  let s := Finset.range (signatures + 1)
  have he : s.filter (fun q => ¬ 86 ≤ q) = Finset.range 86 := by
    ext q
    simp only [s, Finset.mem_filter, Finset.mem_range, not_le]
    have : 86 ≤ signatures + 1 := by decide
    omega
  rw [← Finset.sum_filter_add_sum_filter_not (s := s) (p := (86 ≤ ·)), he, Finset.mul_sum, add_comm]
  apply add_le_add
  · refine Finset.sum_le_sum fun q hq => ?_
    have h := mul_le_mul_of_nonneg_right (small_tree_weight q (by
      have := Finset.mem_range.mp hq
      omega)) (hp0 q)
    linarith only [h, show poissonTerm q * zeroHitBound * p q =
      zeroHitBound * (poissonTerm q * p q) by ring]
  · calc
      _ ≤ ∑ q ∈ s.filter (86 ≤ ·), binom treeRate signatures q := by
        refine Finset.sum_le_sum fun q _ => ?_
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp1 q)
          (binom_nonneg (by norm_num [treeRate, HT_TOTAL_TREES]) (by norm_num [treeRate, HT_TOTAL_TREES]) _ _)
      _ ≤ (signatures.choose 86 : ℚ) * treeRate ^ 86 :=
        binom_tail treeRate (by norm_num [treeRate, HT_TOTAL_TREES]) (by norm_num [treeRate, HT_TOTAL_TREES]) _ _ (by decide)
      _ ≤ _ := choose_rate_le 86

/-! ## Exact block table certificates -/

private def box3 (a b c : Nat) : Finset (Nat × Nat × Nat) :=
  ((Finset.range a) ×ˢ (Finset.range b) ×ˢ (Finset.range c)).filter
    (fun p => p.1 + p.2.1 + p.2.2 = 5)

private def box4 (a b c d : Nat) : Finset (Nat × Nat × Nat × Nat) :=
  ((Finset.range a) ×ˢ (Finset.range b) ×ˢ (Finset.range c) ×ˢ (Finset.range d)).filter
    (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 13)

private theorem mem_box3 (a b c : Nat) (p : Nat × Nat × Nat) :
    p ∈ box3 a b c ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c ∧ p.1 + p.2.1 + p.2.2 = 5 := by
  simp [box3, and_assoc]

private theorem mem_box4 (a b c d : Nat) (p : Nat × Nat × Nat × Nat) :
    p ∈ box4 a b c d ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2.1 < c ∧ p.2.2.2 < d ∧
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 13 := by
  simp [box4, and_assoc]

private def countBox3 (a b c : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => if x + y ≤ 5 ∧ 5 - (x + y) < c then 1 else 0

private def countBox4 (a b c d : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => min c (14 - (x + y)) - (14 - (x + y) - d)

private theorem box3_card (a b c : Nat) : (box3 a b c).card = countBox3 a b c := by
  unfold box3 countBox3
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x + y ≤ 5 ∧ 5 - (x + y) < c
  · rw [if_pos h, Finset.sum_eq_single (5 - (x + y))]
    · rw [if_pos (by omega)]
    · intro z _ hz
      rw [if_neg (by omega)]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr h.2))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [if_neg (by omega)]

private theorem box4_tail (c d x y : Nat) :
    ((Finset.range c ×ˢ Finset.range d).filter (fun p => x + y + p.1 + p.2 = 13)).card =
      min c (14 - (x + y)) - (14 - (x + y) - d) := by
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro ⟨u,v⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp only [Finset.mem_Ico]
    have := h.1.1
    have := h.1.2
    have := h.2
    omega
  · intro ⟨u,v⟩ h ⟨u',v'⟩ h' e
    simp only [Finset.mem_filter] at h h'
    have h₁ := h.2
    have h₂ := h'.2
    exact Prod.ext e (by dsimp at *; omega)
  · intro u hu
    simp only [Finset.mem_Ico] at hu
    refine ⟨(u,13 - (x + y + u)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega

private theorem box4_card (a b c d : Nat) : (box4 a b c d).card = countBox4 a b c d := by
  unfold box4 countBox4
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact (by rw [← box4_tail c d x y, Finset.card_filter, Finset.sum_product])

private def tupleA (i : Fin 21) : Nat × Nat × Nat := (unrankA6 i 0, unrankA6 i 1, unrankA6 i 2)
private def tupleB (i : Fin 324) : Nat × Nat × Nat × Nat :=
  (unrankB6 i 0, unrankB6 i 1, unrankB6 i 2, unrankB6 i 3)

private theorem tupleA_mem (i : Fin 21) : tupleA i ∈ box3 6 6 6 := by
  rw [mem_box3]
  have h0 := unrankA6_bounds i 0
  have h1 := unrankA6_bounds i 1
  have h2 := unrankA6_bounds i 2
  have hs := unrankA6_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankA6 i 0 + (unrankA6 i 1 + unrankA6 i 2) = 5 at hs
  change unrankA6 i 0 ≤ 5 at h0
  change unrankA6 i 1 ≤ 5 at h1
  change unrankA6 i 2 ≤ 5 at h2
  unfold tupleA
  dsimp only
  omega

private theorem tupleB_mem (i : Fin 324) : tupleB i ∈ box4 6 8 8 12 := by
  rw [mem_box4]
  have h0 := unrankB6_bounds i 0
  have h1 := unrankB6_bounds i 1
  have h2 := unrankB6_bounds i 2
  have h3 := unrankB6_bounds i 3
  have hs := unrankB6_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankB6 i 0 + (unrankB6 i 1 + (unrankB6 i 2 + unrankB6 i 3)) = 13 at hs
  change unrankB6 i 0 ≤ 5 at h0
  change unrankB6 i 1 ≤ 7 at h1
  change unrankB6 i 2 ≤ 7 at h2
  change unrankB6 i 3 ≤ 11 at h3
  unfold tupleB
  dsimp only
  omega

private theorem tupleA_inj : Function.Injective tupleA := by
  intro i j h
  apply unrankA6_injective
  funext k
  fin_cases k
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.1) h
  · exact congrArg (fun x => x.2.2) h

private theorem tupleB_inj : Function.Injective tupleB := by
  intro i j h
  apply unrankB6_injective
  funext k
  fin_cases k
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.1) h
  · exact congrArg (fun x => x.2.2.1) h
  · exact congrArg (fun x => x.2.2.2) h

private theorem tupleA_surj (t : Nat × Nat × Nat) (ht : t ∈ box3 6 6 6) : ∃ i, tupleA i = t := by
  have h : Function.Surjective (fun i : Fin 21 => (⟨tupleA i, tupleA_mem i⟩ : ↥(box3 6 6 6))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleA_inj (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box3_card] at hc
    exact (by decide : ¬ 21 < countBox3 6 6 6) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private theorem tupleB_surj (t : Nat × Nat × Nat × Nat) (ht : t ∈ box4 6 8 8 12) : ∃ i, tupleB i = t := by
  have h : Function.Surjective (fun i : Fin 324 => (⟨tupleB i, tupleB_mem i⟩ : ↥(box4 6 8 8 12))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleB_inj (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box4_card] at hc
    exact (by decide : ¬ 324 < countBox4 6 8 8 12) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private def capFor {a j : Nat} (exp : Fin a → Fin j → Nat) (caps : Fin j → Nat)
    (c : Fin a) (s : Finset (Fin j)) (i : Fin j) : Nat :=
  if i ∈ s then exp c i else caps i

private def capsA : Fin 3 → Nat := ![6, 6, 6]
private def capsB : Fin 4 → Nat := ![6, 8, 8, 12]

private theorem miss_caps {a j : Nat} (exp : Fin a → Fin j → Nat) (caps : Fin j → Nat)
    (hcap : ∀ i w, exp w i < caps i) (c w : Fin a) (s : Finset (Fin j)) :
    (∀ i ∈ s, ¬ blockSame exp c w i) ↔ ∀ i, exp w i < capFor exp caps c s i := by
  constructor
  · intro h i
    by_cases hi : i ∈ s
    · simpa [capFor, hi, blockSame] using h i hi
    · simp [capFor, hi, hcap]
  · intro h i hi
    simpa [capFor, hi, blockSame] using h i

private theorem sameMissA_box (c : Fin 21) (s : Finset (Fin 3)) :
    sameMiss unrankA6 c s =
      countBox3 (capFor unrankA6 capsA c s 0) (capFor unrankA6 capsA c s 1) (capFor unrankA6 capsA c s 2) := by
  have hc : ∀ i w, unrankA6 w i < capsA i := by
    intro i w
    have h := unrankA6_bounds w i
    fin_cases i <;> exact Nat.lt_succ_of_le h
  unfold sameMiss
  rw [← box3_card]
  refine Finset.card_bij (fun w _ => tupleA w) ?_ (fun _ _ _ _ h => tupleA_inj h) ?_
  · intro w hw
    have hl := (miss_caps _ _ hc c w s).mp (Finset.mem_filter.mp hw).2
    exact (mem_box3 _ _ _ _).mpr ⟨hl 0, hl 1, hl 2, (mem_box3 _ _ _ _ |>.mp (tupleA_mem w)).2.2.2⟩
  · intro t ht
    have hb (i : Fin 3) : capFor unrankA6 capsA c s i ≤ capsA i := by
      unfold capFor
      split
      · exact (hc i c).le
      · rfl
    obtain ⟨h0,h1,h2,hs⟩ := (mem_box3 _ _ _ _).mp ht
    obtain ⟨w,rfl⟩ := tupleA_surj t ((mem_box3 _ _ _ _).mpr
      ⟨h0.trans_le (hb 0), h1.trans_le (hb 1), h2.trans_le (hb 2), hs⟩)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (miss_caps _ _ hc c w s).mpr ?_⟩, rfl⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private theorem sameMissB_box (c : Fin 324) (s : Finset (Fin 4)) :
    sameMiss unrankB6 c s =
      countBox4 (capFor unrankB6 capsB c s 0) (capFor unrankB6 capsB c s 1)
        (capFor unrankB6 capsB c s 2) (capFor unrankB6 capsB c s 3) := by
  have hc : ∀ i w, unrankB6 w i < capsB i := by
    intro i w
    have h := unrankB6_bounds w i
    fin_cases i <;> exact Nat.lt_succ_of_le h
  unfold sameMiss
  rw [← box4_card]
  refine Finset.card_bij (fun w _ => tupleB w) ?_ (fun _ _ _ _ h => tupleB_inj h) ?_
  · intro w hw
    have hl := (miss_caps _ _ hc c w s).mp (Finset.mem_filter.mp hw).2
    exact (mem_box4 _ _ _ _ _).mpr
      ⟨hl 0, hl 1, hl 2, hl 3, (mem_box4 _ _ _ _ _ |>.mp (tupleB_mem w)).2.2.2.2⟩
  · intro t ht
    have hb (i : Fin 4) : capFor unrankB6 capsB c s i ≤ capsB i := by
      unfold capFor
      split
      · exact (hc i c).le
      · rfl
    obtain ⟨h0,h1,h2,h3,hs⟩ := (mem_box4 _ _ _ _ _).mp ht
    obtain ⟨w,rfl⟩ := tupleB_surj t ((mem_box4 _ _ _ _ _).mpr
      ⟨h0.trans_le (hb 0),h1.trans_le (hb 1),h2.trans_le (hb 2),h3.trans_le (hb 3),hs⟩)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (miss_caps _ _ hc c w s).mpr ?_⟩, rfl⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private def box3A5 (a b c : Nat) : Finset (Nat × Nat × Nat) :=
  ((Finset.range a) ×ˢ (Finset.range b) ×ˢ (Finset.range c)).filter
    (fun p => p.1 + p.2.1 + p.2.2 = 9)

private theorem mem_box3A5 (a b c : Nat) (p : Nat × Nat × Nat) :
    p ∈ box3A5 a b c ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c ∧ p.1 + p.2.1 + p.2.2 = 9 := by
  simp [box3A5, and_assoc]

private def countBox3A5 (a b c : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => if x + y ≤ 9 ∧ 9 - (x + y) < c then 1 else 0

private theorem box3_cardA5 (a b c : Nat) : (box3A5 a b c).card = countBox3A5 a b c := by
  unfold box3A5 countBox3A5
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x + y ≤ 9 ∧ 9 - (x + y) < c
  · rw [if_pos h, Finset.sum_eq_single (9 - (x + y))]
    · rw [if_pos (by omega)]
    · intro z _ hz
      rw [if_neg (by omega)]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr h.2))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [if_neg (by omega)]

private def tupleA5 (i : Fin 46) : Nat × Nat × Nat := (unrankA5 i 0, unrankA5 i 1, unrankA5 i 2)
private theorem tupleA_memA5 (i : Fin 46) : tupleA5 i ∈ box3A5 8 8 8 := by
  rw [mem_box3A5]
  have h0 := unrankA5_bounds i 0
  have h1 := unrankA5_bounds i 1
  have h2 := unrankA5_bounds i 2
  have hs := unrankA5_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankA5 i 0 + (unrankA5 i 1 + unrankA5 i 2) = 9 at hs
  change unrankA5 i 0 ≤ 7 at h0
  change unrankA5 i 1 ≤ 7 at h1
  change unrankA5 i 2 ≤ 7 at h2
  unfold tupleA5
  dsimp only
  omega

private theorem tupleA_injA5 : Function.Injective tupleA5 := by
  intro i j h
  apply unrankA5_injective
  funext k
  fin_cases k
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.1) h
  · exact congrArg (fun x => x.2.2) h

private theorem tupleA_surjA5 (t : Nat × Nat × Nat) (ht : t ∈ box3A5 8 8 8) : ∃ i, tupleA5 i = t := by
  have h : Function.Surjective (fun i : Fin 46 => (⟨tupleA5 i, tupleA_memA5 i⟩ : ↥(box3A5 8 8 8))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleA_injA5 (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box3_cardA5] at hc
    exact (by decide : ¬ 46 < countBox3A5 8 8 8) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private def capsA5 : Fin 3 → Nat := ![8, 8, 8]
private theorem sameMissA5_box (c : Fin 46) (s : Finset (Fin 3)) :
    sameMiss unrankA5 c s =
      countBox3A5 (capFor unrankA5 capsA5 c s 0) (capFor unrankA5 capsA5 c s 1) (capFor unrankA5 capsA5 c s 2) := by
  have hc : ∀ i w, unrankA5 w i < capsA5 i := by
    intro i w
    have h := unrankA5_bounds w i
    fin_cases i <;> exact Nat.lt_succ_of_le h
  unfold sameMiss
  rw [← box3_cardA5]
  refine Finset.card_bij (fun w _ => tupleA5 w) ?_ (fun _ _ _ _ h => tupleA_injA5 h) ?_
  · intro w hw
    have hl := (miss_caps _ _ hc c w s).mp (Finset.mem_filter.mp hw).2
    exact (mem_box3A5 _ _ _ _).mpr ⟨hl 0, hl 1, hl 2, (mem_box3A5 _ _ _ _ |>.mp (tupleA_memA5 w)).2.2.2⟩
  · intro t ht
    have hb (i : Fin 3) : capFor unrankA5 capsA5 c s i ≤ capsA5 i := by
      unfold capFor
      split
      · exact (hc i c).le
      · rfl
    obtain ⟨h0,h1,h2,hs⟩ := (mem_box3A5 _ _ _ _).mp ht
    obtain ⟨w,rfl⟩ := tupleA_surjA5 t ((mem_box3A5 _ _ _ _).mpr
      ⟨h0.trans_le (hb 0), h1.trans_le (hb 1), h2.trans_le (hb 2), hs⟩)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (miss_caps _ _ hc c w s).mpr ?_⟩, rfl⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private def box3B5 (a b c : Nat) : Finset (Nat × Nat × Nat) :=
  ((Finset.range a) ×ˢ (Finset.range b) ×ˢ (Finset.range c)).filter
    (fun p => p.1 + p.2.1 + p.2.2 = 13)

private theorem mem_box3B5 (a b c : Nat) (p : Nat × Nat × Nat) :
    p ∈ box3B5 a b c ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c ∧ p.1 + p.2.1 + p.2.2 = 13 := by
  simp [box3B5, and_assoc]

private def countBox3B5 (a b c : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => if x + y ≤ 13 ∧ 13 - (x + y) < c then 1 else 0

private theorem box3_cardB5 (a b c : Nat) : (box3B5 a b c).card = countBox3B5 a b c := by
  unfold box3B5 countBox3B5
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x + y ≤ 13 ∧ 13 - (x + y) < c
  · rw [if_pos h, Finset.sum_eq_single (13 - (x + y))]
    · rw [if_pos (by omega)]
    · intro z _ hz
      rw [if_neg (by omega)]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr h.2))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [if_neg (by omega)]

private def tupleB5 (i : Fin 74) : Nat × Nat × Nat := (unrankB5 i 0, unrankB5 i 1, unrankB5 i 2)
private theorem tupleA_memB5 (i : Fin 74) : tupleB5 i ∈ box3B5 8 10 14 := by
  rw [mem_box3B5]
  have h0 := unrankB5_bounds i 0
  have h1 := unrankB5_bounds i 1
  have h2 := unrankB5_bounds i 2
  have hs := unrankB5_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankB5 i 0 + (unrankB5 i 1 + unrankB5 i 2) = 13 at hs
  change unrankB5 i 0 ≤ 7 at h0
  change unrankB5 i 1 ≤ 9 at h1
  change unrankB5 i 2 ≤ 13 at h2
  unfold tupleB5
  dsimp only
  omega

private theorem tupleA_injB5 : Function.Injective tupleB5 := by
  intro i j h
  apply unrankB5_injective
  funext k
  fin_cases k
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.1) h
  · exact congrArg (fun x => x.2.2) h

private theorem tupleA_surjB5 (t : Nat × Nat × Nat) (ht : t ∈ box3B5 8 10 14) : ∃ i, tupleB5 i = t := by
  have h : Function.Surjective (fun i : Fin 74 => (⟨tupleB5 i, tupleA_memB5 i⟩ : ↥(box3B5 8 10 14))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleA_injB5 (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box3_cardB5] at hc
    exact (by decide : ¬ 74 < countBox3B5 8 10 14) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private def capsB5 : Fin 3 → Nat := ![8, 10, 14]
private theorem sameMissB5_box (c : Fin 74) (s : Finset (Fin 3)) :
    sameMiss unrankB5 c s =
      countBox3B5 (capFor unrankB5 capsB5 c s 0) (capFor unrankB5 capsB5 c s 1) (capFor unrankB5 capsB5 c s 2) := by
  have hc : ∀ i w, unrankB5 w i < capsB5 i := by
    intro i w
    have h := unrankB5_bounds w i
    fin_cases i <;> exact Nat.lt_succ_of_le h
  unfold sameMiss
  rw [← box3_cardB5]
  refine Finset.card_bij (fun w _ => tupleB5 w) ?_ (fun _ _ _ _ h => tupleA_injB5 h) ?_
  · intro w hw
    have hl := (miss_caps _ _ hc c w s).mp (Finset.mem_filter.mp hw).2
    exact (mem_box3B5 _ _ _ _).mpr ⟨hl 0, hl 1, hl 2, (mem_box3B5 _ _ _ _ |>.mp (tupleA_memB5 w)).2.2.2⟩
  · intro t ht
    have hb (i : Fin 3) : capFor unrankB5 capsB5 c s i ≤ capsB5 i := by
      unfold capFor
      split
      · exact (hc i c).le
      · rfl
    obtain ⟨h0,h1,h2,hs⟩ := (mem_box3B5 _ _ _ _).mp ht
    obtain ⟨w,rfl⟩ := tupleA_surjB5 t ((mem_box3B5 _ _ _ _).mpr
      ⟨h0.trans_le (hb 0), h1.trans_le (hb 1), h2.trans_le (hb 2), hs⟩)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (miss_caps _ _ hc c w s).mpr ?_⟩, rfl⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private theorem otherMiss_split {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a) (s : Finset (Fin j)) :
    otherMiss depthOf exp c s = ∑ z : Fin z,
      if ∃ i ∈ s, i.val = depthOf z then 0 else sameMiss exp c (s.filter (fun i => i.val < depthOf z)) := by
  unfold otherMiss
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : ∃ i ∈ s, i.val = depthOf z
  · rw [if_pos hz]
    obtain ⟨i,hi,he⟩ := hz
    exact Finset.sum_eq_zero (fun w _ => if_neg (fun h => h i hi (Or.inl he)))
  · rw [if_neg hz, sameMiss, Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    apply propext
    simp only [Finset.mem_filter, blockOther]
    constructor
    · intro h i hi hp
      exact h i hi.1 (Or.inr ⟨hi.2,hp⟩)
    · intro h i hi hcov
      rcases hcov with he | ⟨he,hc⟩
      · exact hz ⟨i,hi,he⟩
      · exact h i ⟨hi,he⟩ hc

private def maskSet (j : Nat) (k : Nat) : Finset (Fin j) :=
  Finset.univ.filter (fun i => k.testBit i.val)

private theorem maskSet_injective (j : Nat) (hj : j = 3 ∨ j = 4) :
    Function.Injective (fun i : Fin (2 ^ j) => maskSet j i.val) := by
  rcases hj with rfl | rfl
  · intro a b
    revert a b
    decide
  · intro a b
    revert a b
    decide

private theorem maskSet_surjective (j : Nat) (hj : j = 3 ∨ j = 4) :
    Function.Surjective (fun i : Fin (2 ^ j) => maskSet j i.val) := by
  have hc : Fintype.card (Fin (2 ^ j)) = Fintype.card (Finset (Fin j)) := by simp
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hc)).mp
    (maskSet_injective j hj)

private theorem mask_filter (j : Nat) (hj : j = 3 ∨ j = 4) (k : Fin (2 ^ j)) (z : Fin 3) :
    (maskSet j k.val).filter (fun i => i.val < z.val) = maskSet j (k.val % 2 ^ z.val) := by
  rcases hj with rfl | rfl
  · revert k z
    decide
  · revert k z
    decide

private theorem mask_at_zone (j : Nat) (hj : j = 3 ∨ j = 4) (k : Fin (2 ^ j)) (z : Fin 3) :
    (∃ i ∈ maskSet j k.val, i.val = z.val) ↔ k.val.testBit (z.val) = true := by
  rcases hj with rfl | rfl
  · revert k z
    decide
  · revert k z
    decide

private def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

private theorem sumInt_eq (n : Nat) (f : Nat → Int) :
    sumInt n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, ih, Finset.sum_range_succ]

private def blockTerm {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a) (m v : Nat) : Int :=
  ∑ s ∈ (Finset.univ : Finset (Fin j)).powerset, (-1 : Int) ^ s.card *
    (sameMiss exp c s : Int) ^ v * (otherMiss depthOf exp c s : Int) ^ (m - v)

private theorem blockTerm_nonneg {a j z : Nat} [NeZero z] (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a)
    (m v : Nat) : 0 ≤ blockTerm depthOf exp c m v := by
  have hz : (0 : ℚ) < z := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne z)
  have ha : (0 : ℚ) < a := by exact_mod_cast (Nat.zero_lt_of_lt c.isLt)
  have he : avg (fun x : (Fin v → Fin a) × (Fin (m-v) → Fin z × Fin a) =>
      indic (blockCovered depthOf exp c x.1 x.2)) =
      (blockTerm depthOf exp c m v : ℚ) / ((a : ℚ) ^ v * ((z : ℚ) * a) ^ (m-v)) := by
    rw [block_avg (ι := Fin v) (κ := Fin (m-v)) depthOf exp c]
    simp only [blockTerm, Fintype.card_fin]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [div_pow, div_pow]
    ring
  have h := avg_nonneg (fun x : (Fin v → Fin a) × (Fin (m-v) → Fin z × Fin a) =>
    indic_nonneg (blockCovered depthOf exp c x.1 x.2))
  rw [he, le_div_iff₀ (by positivity), zero_mul] at h
  exact_mod_cast h

private def profileMiss {z : Nat} [NeZero z] (depthOf : Fin z → Nat) (p k : Nat) : Nat :=
  sumNat z fun i =>
    let l := depthOf (Fin.ofNat z i)
    if k.testBit l then 0 else lane 512 p (k % 2 ^ l)

private def maskSign (k : Nat) : Int :=
  if ((k.testBit 0 ^^ k.testBit 1) ^^ (k.testBit 2 ^^ k.testBit 3)) then -1 else 1

private theorem mask_sign (j : Nat) (hj : j = 3 ∨ j = 4) (k : Fin (2 ^ j)) :
    maskSign k.val = (-1 : Int) ^ (maskSet j k.val).card := by
  rcases hj with rfl | rfl <;> (revert k; decide)

private def profileTerm (j p d m v : Nat) : Nat :=
  (sumInt (2 ^ j) fun k => withNat (lane 512 p k) fun a =>
    if a = 0 ∧ v ≠ 0 then 0 else
      maskSign k * (a : Int) ^ v * (lane 4096 d k : Int) ^ (m - v)).toNat

private theorem profileTerm_eq (j p d m v : Nat) :
    profileTerm j p d m v =
      (sumInt (2 ^ j) fun k => maskSign k * (lane 512 p k : Int) ^ v *
        (lane 4096 d k : Int) ^ (m - v)).toNat := by
  unfold profileTerm
  congr 1
  apply congrArg (sumInt (2 ^ j))
  funext k
  rw [withNat_eq]
  split
  · rename_i h
    simp [h.1, zero_pow h.2]
  · rfl

private def fastTerm {a j z : Nat} [NeZero z] (depthOf : Fin z → Nat) (size : Fin a → Finset (Fin j) → Nat)
    (c : Fin a) (m v : Nat) : Nat :=
  withNat (pack 512 (2 ^ j) (fun k => size c (maskSet j k))) fun p =>
    withNat (pack 4096 (2 ^ j) (profileMiss depthOf p)) fun d => profileTerm j p d m v

private theorem fastTerm_sum_eq {a j z : Nat} [NeZero z] (hz : z ≤ 7)
    (depthOf : Fin z → Nat) (hdepth : ∀ i, depthOf i < 3) (ha : a ≤ 324) (hj : j = 3 ∨ j = 4)
    (exp : Fin a → Fin j → Nat) (size : Fin a → Finset (Fin j) → Nat)
    (hsize : ∀ c s, size c s = sameMiss exp c s) (c : Fin a) (m v : Nat) :
    let p := pack 512 (2 ^ j) (fun k => size c (maskSet j k))
    let d := pack 4096 (2 ^ j) (profileMiss depthOf p)
    (sumInt (2 ^ j) fun k =>
      maskSign k * (lane 512 p k : Int) ^ v * (lane 4096 d k : Int) ^ (m-v)) =
      blockTerm depthOf exp c m v := by
  let p := pack 512 (2 ^ j) (fun k => size c (maskSet j k))
  let d := pack 4096 (2 ^ j) (profileMiss depthOf p)
  have hL (k : Nat) (hk : k < 2 ^ j) :
      lane 512 (pack 512 (2 ^ j) (fun k => size c (maskSet j k))) k =
        sameMiss exp c (maskSet j k) := by
    rw [pack_lane _ _ _ (by decide) _ _ hk, hsize]
    intro i _
    rw [hsize]
    unfold sameMiss
    exact (Finset.card_le_univ _).trans_lt (by simp; omega)
  have hR (k : Fin (2 ^ j)) : profileMiss depthOf p k.val = otherMiss depthOf exp c (maskSet j k.val) := by
    rw [otherMiss_split, profileMiss, sumNat_eq]
    let f (z : Nat) := if k.val.testBit (depthOf (Fin.ofNat _ z)) then 0 else
        lane 512 (pack 512 (2 ^ j) (fun k => size c (maskSet j k))) (k.val % 2 ^ depthOf (Fin.ofNat _ z))
    rw [← Fin.sum_univ_eq_sum_range f]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hl : Fin.ofNat _ z.val = z := Fin.ext (Nat.mod_eq_of_lt z.isLt)
    dsimp only [f]
    rw [hl]
    by_cases h : k.val.testBit (depthOf z) = true
    · simp [h, (mask_at_zone j hj k ⟨depthOf z, hdepth z⟩).mpr h]
    · have hlt : k.val % 2 ^ depthOf z < 2 ^ j := by
        exact (Nat.mod_lt _ (by positivity)).trans_le
          (Nat.pow_le_pow_right (by decide) (by have := hdepth z; omega))
      rw [if_neg h, if_neg (mt (mask_at_zone j hj k ⟨depthOf z, hdepth z⟩).mp h), hL _ hlt, mask_filter j hj k ⟨depthOf z, hdepth z⟩]
  have hD (k : Fin (2 ^ j)) : lane 4096 d k.val = otherMiss depthOf exp c (maskSet j k.val) := by
    rw [pack_lane _ _ _ (by decide) _ _ k.isLt, hR]
    intro i hi
    rw [hR (⟨i,hi⟩ : Fin (2 ^ j))]
    unfold otherMiss
    refine (Finset.card_le_univ _).trans_lt ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul hz ha).trans_lt (by decide)
  have he : (sumInt (2 ^ j) fun k =>
      maskSign k * (lane 512 p k : Int) ^ v * (lane 4096 d k : Int) ^ (m-v)) =
      blockTerm depthOf exp c m v := by
    rw [sumInt_eq, ← Fin.sum_univ_eq_sum_range]
    unfold blockTerm
    refine Finset.sum_bij (fun k _ => maskSet j k.val) ?_ ?_ ?_ ?_
    · exact fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
    · exact fun _ _ _ _ h => maskSet_injective j hj h
    · intro s _
      obtain ⟨k,hk⟩ := maskSet_surjective j hj s
      exact ⟨k,Finset.mem_univ _,hk⟩
    · intro k _
      rw [mask_sign j hj k, hL k.val k.isLt, hD k]
  exact he

private theorem fastTerm_eq {a j z : Nat} [NeZero z] (hz : z ≤ 7)
    (depthOf : Fin z → Nat) (hdepth : ∀ i, depthOf i < 3) (ha : a ≤ 324) (hj : j = 3 ∨ j = 4)
    (exp : Fin a → Fin j → Nat) (size : Fin a → Finset (Fin j) → Nat)
    (hsize : ∀ c s, size c s = sameMiss exp c s) (c : Fin a) (m v : Nat) :
    (fastTerm depthOf size c m v : Int) = blockTerm depthOf exp c m v := by
  rw [fastTerm, withNat_eq, withNat_eq, profileTerm_eq,
    fastTerm_sum_eq hz depthOf hdepth ha hj exp size hsize c m v,
    Int.toNat_of_nonneg (blockTerm_nonneg depthOf exp c m v)]

private def blockPairs : Array (Nat × Nat) := #[
  (1,1), (2,1), (2,2), (3,1), (3,2), (3,3), (4,1), (4,2), (4,3), (4,4),
  (5,1), (5,2), (5,3), (5,4), (5,5), (6,1), (6,2), (6,3), (6,4), (6,5), (6,6)]

private def tableIndex (m v : Nat) : Nat := m * (m-1) / 2 + (v-1)

private theorem blockPairs_index (m v : Nat) (hm : m ≤ 6) (hv : 1 ≤ v) (hvm : v ≤ m) :
    tableIndex m v < 21 ∧ blockPairs.getD (tableIndex m v) (1,1) = (m,v) := by
  interval_cases m <;> interval_cases v <;> decide

private theorem blockPairs_valid (k : Nat) (hk : k < 21) :
    let p := blockPairs.getD k (1,1)
    1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 6 := by
  interval_cases k <;> decide

private def packedTableEntry {a j z : Nat} [NeZero a] [NeZero z]
    (depthOf : Fin z → Nat) (size : Fin a → Finset (Fin j) → Nat) (c : Nat) : Nat :=
  let w := Fin.ofNat a c
  withNat (pack 512 (2 ^ j) (fun k => size w (maskSet j k))) fun p =>
    withNat (pack 4096 (2 ^ j) (profileMiss depthOf p)) fun d =>
      pack (2 ^ 128) 21 fun k =>
        profileTerm j p d (blockPairs.getD k (1,1)).1 (blockPairs.getD k (1,1)).2

private def packedTable {a j z : Nat} [NeZero a] [NeZero z]
    (depthOf : Fin z → Nat) (size : Fin a → Finset (Fin j) → Nat) : Nat :=
  sumNat a (packedTableEntry depthOf size)

private theorem pack_sumNat (B n z : Nat) (f : Nat → Nat → Nat) :
    sumNat z (fun k => pack B n (f k)) = pack B n (fun i => sumNat z (fun k => f k i)) := by
  induction z with
  | zero =>
    change 0 = pack B n (fun _ => 0)
    induction n with
    | zero => rfl
    | succ n ih => rw [pack, ih.symm, mul_zero, add_zero]
  | succ z ih => rw [sumNat, ih, ← pack_add]; rfl

private theorem blockTerm_le {a j z : Nat} (hz : z ≤ 7) (depthOf : Fin z → Nat) (ha : a ≤ 324) (hj : j ≤ 4)
    (exp : Fin a → Fin j → Nat) (c : Fin a) (m v : Nat) (hm : m ≤ 6) (hvm : v ≤ m) :
    blockTerm depthOf exp c m v ≤ 16 * (7 * 324 : Int) ^ 6 := by
  have ha' (s : Finset (Fin j)) : sameMiss exp c s ≤ a := by
    unfold sameMiss
    exact (Finset.card_le_univ _).trans (by simp)
  have hb' (s : Finset (Fin j)) : otherMiss depthOf exp c s ≤ z * a := by
    unfold otherMiss
    exact (Finset.card_le_univ _).trans (by simp [Fintype.card_prod])
  unfold blockTerm
  calc
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin j)).powerset, (7 * 324 : Int) ^ 6 := by
      refine Finset.sum_le_sum fun s _ => ?_
      have hs : (-1 : Int) ^ s.card ≤ 1 := by
        have hb : |(-1 : Int) ^ s.card| = 1 := by rw [abs_pow]; norm_num
        exact (le_abs_self _).trans_eq hb
      calc
        _ ≤ 1 * (sameMiss exp c s : Int) ^ v * (otherMiss depthOf exp c s : Int) ^ (m-v) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)
        _ ≤ _ := by
          simp only [one_mul]
          have hA : (sameMiss exp c s : Int) ≤ 7 * 324 := by exact_mod_cast (ha' s).trans (ha.trans (by decide))
          have hB : (otherMiss depthOf exp c s : Int) ≤ 7 * 324 := by
            exact_mod_cast (hb' s).trans (Nat.mul_le_mul hz ha)
          have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) hA v)
            (pow_le_pow_left₀ (by positivity) hB (m-v)) (by positivity) (by positivity)
          rw [← pow_add, Nat.add_sub_of_le hvm] at hh
          exact hh.trans (pow_le_pow_right₀ (by norm_num) hm)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hj)
        (by positivity)

private theorem packedTable_correct {a j z : Nat} [NeZero a] [NeZero z] (hz : z ≤ 7)
    (depthOf : Fin z → Nat) (hdepth : ∀ i, depthOf i < 3) (ha : a ≤ 324) (hj : j = 3 ∨ j = 4)
    (exp : Fin a → Fin j → Nat) (size : Fin a → Finset (Fin j) → Nat)
    (hsize : ∀ c s, size c s = sameMiss exp c s) (m v : Nat) (hm : m ≤ 6) (hv : 1 ≤ v) (hvm : v ≤ m) :
    (lane (2 ^ 128) (packedTable depthOf size) (tableIndex m v) : Int) = blockCount depthOf exp m v := by
  have hidx := blockPairs_index m v hm hv hvm
  have hsum (k : Nat) (hk : k < 21) :
      sumNat a (fun c => fastTerm depthOf size (Fin.ofNat a c)
          (blockPairs.getD k (1,1)).1 (blockPairs.getD k (1,1)).2) < 2 ^ 128 := by
    have hvalid := blockPairs_valid k hk
    let p := blockPairs.getD k (1,1)
    have hbound (w : Fin a) : fastTerm depthOf size w p.1 p.2 ≤ 16 * (7 * 324) ^ 6 := by
      have hh := blockTerm_le hz depthOf ha (by rcases hj with rfl | rfl <;> decide) exp w p.1 p.2 hvalid.2.2 hvalid.2.1
      rw [← fastTerm_eq hz depthOf hdepth ha hj exp size hsize w p.1 p.2] at hh
      exact_mod_cast hh
    rw [sumNat_eq]
    exact (Finset.sum_le_sum (fun c _ => hbound (Fin.ofNat a c))).trans_lt (by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      exact (Nat.mul_le_mul_right _ ha).trans_lt (by decide))
  unfold packedTable packedTableEntry
  simp only [withNat_eq]
  rw [pack_sumNat, pack_lane _ _ _ (by decide) _ _ hidx.1]
  · simp only [hidx.2, sumNat_eq, Nat.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro w _
    have hw : Fin.ofNat a w.val = w := Fin.ext (Nat.mod_eq_of_lt w.isLt)
    rw [hw]
    simpa only [fastTerm, withNat_eq, blockTerm] using fastTerm_eq hz depthOf hdepth ha hj exp size hsize w m v
  · intro k hk
    simpa only [fastTerm, withNat_eq] using hsum k hk

private def triangle (n : Nat) : Int := fastChoose (n + 1) 2
private def tetrahedron (n : Nat) : Int := fastChoose (n + 2) 3

private theorem triangle_diff (n : Nat) : triangle n - triangle (n-1) = n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [triangle, fastChoose_eq, Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ (n + 1) 1, Nat.cast_add, Nat.choose_one_right]
    ring

private theorem tetrahedron_diff (n : Nat) : tetrahedron n - tetrahedron (n-1) = triangle n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [tetrahedron, triangle, fastChoose_eq, Nat.add_sub_cancel]
    rw [show n + 1 + 2 = (n+2)+1 by omega, Nat.choose_succ_succ (n+2) 2, Nat.cast_add]
    ring

private theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  simp only [sumInt_eq, Finset.sum_sub_distrib]

private theorem sumInt_telescope (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => f i - f (i+1)) = f 0 - f n := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, ih]; ring

private theorem triangle_sum (n a : Nat) :
    sumInt a (fun x => ((n-x : Nat) : Int)) = triangle n - triangle (n-a) := by
  calc
    _ = sumInt a (fun x => triangle (n-x) - triangle (n-(x+1))) := by
      congr 1
      funext x
      rw [← Nat.sub_sub, triangle_diff]
    _ = _ := sumInt_telescope a (fun x => triangle (n-x))

private theorem tetrahedron_sum (n a : Nat) :
    sumInt a (fun x => triangle (n-x)) = tetrahedron n - tetrahedron (n-a) := by
  calc
    _ = sumInt a (fun x => tetrahedron (n-x) - tetrahedron (n-(x+1))) := by
      congr 1
      funext x
      rw [← Nat.sub_sub, tetrahedron_diff]
    _ = _ := sumInt_telescope a (fun x => tetrahedron (n-x))

private def planeSum (n a b : Nat) : Int :=
  tetrahedron n - tetrahedron (n-a) - tetrahedron (n-b) + tetrahedron (n-a-b)

private theorem planeSum_eq (n a b : Nat) :
    sumInt a (fun x => sumInt b (fun y => ((n-(x+y) : Nat) : Int))) = planeSum n a b := by
  conv_lhs =>
    arg 2
    intro x
    simp only [← Nat.sub_sub, triangle_sum]
  rw [sumInt_sub, tetrahedron_sum]
  conv_lhs =>
    arg 2
    arg 2
    intro x
    rw [Nat.sub_right_comm]
  rw [tetrahedron_sum]
  unfold planeSum
  rw [Nat.sub_right_comm n b a]
  ring

private theorem cast_sumNat (n : Nat) (f : Nat → Nat) :
    (sumNat n f : Int) = sumInt n (fun i => f i) := by
  simp only [sumNat_eq, sumInt_eq, Nat.cast_sum]

private def countBox4IE (a b c d : Nat) : Int :=
  planeSum 14 a b - planeSum (14-c) a b - planeSum (14-d) a b + planeSum (14-c-d) a b

private theorem countBox4IE_eq (a b c d : Nat) :
    countBox4IE a b c d = (countBox4 a b c d : Int) := by
  have he (x y : Nat) :
      ((min c (14-(x+y)) - (14-(x+y)-d) : Nat) : Int) =
        ((14-(x+y) : Nat) : Int) - ((14-c-(x+y) : Nat) : Int) -
          ((14-d-(x+y) : Nat) : Int) + ((14-c-d-(x+y) : Nat) : Int) := by
    rw [Nat.sub_right_comm 14 c (x+y), Nat.sub_right_comm 14 d (x+y),
      Nat.sub_right_comm (14-c) d (x+y), Nat.sub_right_comm 14 c (x+y)]
    generalize 14-(x+y) = t
    omega
  unfold countBox4 countBox4IE
  rw [cast_sumNat]
  conv_rhs =>
    arg 2
    intro x
    rw [cast_sumNat]
    arg 2
    intro y
    rw [he]
  have hadd (n : Nat) (f g : Nat → Int) :
      sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
    simp only [sumInt_eq, Finset.sum_add_distrib]
  simp only [hadd, sumInt_sub, planeSum_eq]

private def sizeA (c : Fin 21) (s : Finset (Fin 3)) : Nat :=
  countBox3 (capFor unrankA6 capsA c s 0) (capFor unrankA6 capsA c s 1) (capFor unrankA6 capsA c s 2)

private def sizeB (c : Fin 324) (s : Finset (Fin 4)) : Nat :=
  (countBox4IE (capFor unrankB6 capsB c s 0) (capFor unrankB6 capsB c s 1)
    (capFor unrankB6 capsB c s 2) (capFor unrankB6 capsB c s 3)).toNat

private theorem sizeB_correct (c : Fin 324) (s : Finset (Fin 4)) : sizeB c s = sameMiss unrankB6 c s := by
  rw [sizeB, countBox4IE_eq, Int.toNat_natCast, sameMissB_box]

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem area_certificate :
    packedTable zone sizeA = pack (2 ^ 128) 21 (fun k => areaCounts.getD k 0) := by
  decide

private theorem sumNat_add (a b : Nat) (f : Nat → Nat) :
    sumNat (a+b) f = sumNat a f + sumNat b (fun i => f (a+i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ b ih =>
    rw [Nat.add_succ, sumNat, ih, sumNat, Nat.add_assoc]

private theorem sumNat_blocks (n w : Nat) (f : Nat → Nat) :
    sumNat (n*w) f = sumNat n (fun k => sumNat w (fun i => f (k*w+i))) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [Nat.succ_mul, sumNat_add, ih, sumNat]

-- Unrank each guard word once, then enumerate its upper-cap masks.
private def guardProfile (w : Fin 324) : Nat :=
  match unrankB6LoopE3 6 0 w.val with
  | (a,b,c,d) => pack 512 16 fun k => (countBox4IE
      (if k.testBit 0 then a else 6) (if k.testBit 1 then b else 8)
      (if k.testBit 2 then c else 8) (if k.testBit 3 then d else 12)).toNat

private theorem guardProfile_eq (w : Fin 324) :
    guardProfile w = pack 512 16 (fun k => sizeB w (maskSet 4 k)) := by
  unfold guardProfile sizeB capFor unrankB6
  generalize unrankB6LoopE3 6 0 w.val = t
  rcases t with ⟨a,b,c,d⟩
  apply pack_congr
  intro k _
  simp [capsB, maskSet]

private theorem cast_pack (B n : Nat) (f : Nat → Nat) :
    (pack B n f : Int) = ∑ i ∈ Finset.range n, (B : Int) ^ i * f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_last, Finset.sum_range_succ, Nat.cast_add, ih, Nat.cast_mul, Nat.cast_pow]

private def triangleVector (B a b : Nat) : Nat :=
  withNat a fun r1 =>
  withNat (b * r1 + B ^ 1 * a ^ 2) fun r2 =>
  withNat (b * r2 + B ^ 2 * a ^ 3) fun r3 =>
  withNat (b * r3 + B ^ 3 * a ^ 4) fun r4 =>
  withNat (b * r4 + B ^ 4 * a ^ 5) fun r5 =>
  withNat (b * r5 + B ^ 5 * a ^ 6) fun r6 =>
  r1 + B ^ 1 * r2 + B ^ 3 * r3 + B ^ 6 * r4 + B ^ 10 * r5 + B ^ 15 * r6

private theorem triangleVector_eq (B a b : Nat) :
    triangleVector B a b = pack B 21 (fun k =>
      let p := blockPairs.getD k (1,1)
      a ^ p.2 * b ^ (p.1 - p.2)) := by
  have h0 : blockPairs.getD 0 (1,1) = (1,1) := rfl
  have h1 : blockPairs.getD 1 (1,1) = (2,1) := rfl
  have h2 : blockPairs.getD 2 (1,1) = (2,2) := rfl
  have h3 : blockPairs.getD 3 (1,1) = (3,1) := rfl
  have h4 : blockPairs.getD 4 (1,1) = (3,2) := rfl
  have h5 : blockPairs.getD 5 (1,1) = (3,3) := rfl
  have h6 : blockPairs.getD 6 (1,1) = (4,1) := rfl
  have h7 : blockPairs.getD 7 (1,1) = (4,2) := rfl
  have h8 : blockPairs.getD 8 (1,1) = (4,3) := rfl
  have h9 : blockPairs.getD 9 (1,1) = (4,4) := rfl
  have h10 : blockPairs.getD 10 (1,1) = (5,1) := rfl
  have h11 : blockPairs.getD 11 (1,1) = (5,2) := rfl
  have h12 : blockPairs.getD 12 (1,1) = (5,3) := rfl
  have h13 : blockPairs.getD 13 (1,1) = (5,4) := rfl
  have h14 : blockPairs.getD 14 (1,1) = (5,5) := rfl
  have h15 : blockPairs.getD 15 (1,1) = (6,1) := rfl
  have h16 : blockPairs.getD 16 (1,1) = (6,2) := rfl
  have h17 : blockPairs.getD 17 (1,1) = (6,3) := rfl
  have h18 : blockPairs.getD 18 (1,1) = (6,4) := rfl
  have h19 : blockPairs.getD 19 (1,1) = (6,5) := rfl
  have h20 : blockPairs.getD 20 (1,1) = (6,6) := rfl
  simp only [triangleVector, withNat_eq, pack, Nat.reduceAdd,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
  ring


private def guardSigned (p d : Nat) : Int :=
  sumInt 16 fun k => withNat (lane 512 p k) fun a =>
    if a = 0 then 0 else
      maskSign k * triangleVector (2 ^ 128) a (lane 4096 d k)

private theorem guardSigned_eq (p d : Nat) :
    guardSigned p d =
      ∑ i ∈ Finset.range 21, (2 ^ 128 : Int) ^ i *
        (sumInt 16 fun k =>
          maskSign k * (lane 512 p k : Int) ^ (blockPairs.getD i (1,1)).2 *
            (lane 4096 d k : Int) ^ ((blockPairs.getD i (1,1)).1 - (blockPairs.getD i (1,1)).2)) := by
  unfold guardSigned
  simp only [sumInt_eq, withNat_eq, Finset.mul_sum]
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  let a := lane 512 p k
  let b := lane 4096 d k
  change (if a = 0 then 0 else maskSign k * (triangleVector (2 ^ 128) a b : Int)) = _
  by_cases ha : a = 0
  · rw [if_pos ha]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hv := (blockPairs_valid i (Finset.mem_range.mp hi)).1
    have ha' : (lane 512 p k : Int) = 0 := by exact_mod_cast ha
    simp only [ha', zero_pow (Nat.ne_of_gt hv), mul_zero, zero_mul]
  · rw [if_neg ha, triangleVector_eq, cast_pack, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

private def vectorGuardEntry (c : Nat) : Nat :=
  withNat (guardProfile (Fin.ofNat 324 c)) fun p =>
    withNat (pack 4096 16 (profileMiss zone p)) fun d =>
      (guardSigned p d).toNat

private def guardEntry (c : Nat) : Nat :=
  withNat (guardProfile (Fin.ofNat 324 c)) fun p =>
    withNat (pack 4096 16 (profileMiss zone p)) fun d =>
      (guardSigned p d).toNat

private theorem guardPacked_eq (w : Fin 324) :
    let p := pack 512 16 (fun k => sizeB w (maskSet 4 k))
    let d := pack 4096 16 (profileMiss zone p)
    (guardSigned p d).toNat = pack (2 ^ 128) 21 (fun i =>
      profileTerm 4 p d (blockPairs.getD i (1,1)).1 (blockPairs.getD i (1,1)).2) := by
  let p := pack 512 16 (fun k => sizeB w (maskSet 4 k))
  let d := pack 4096 16 (profileMiss zone p)
  let f (i : Nat) := profileTerm 4 p d (blockPairs.getD i (1,1)).1 (blockPairs.getD i (1,1)).2
  change (guardSigned p d).toNat = pack (2 ^ 128) 21 f
  rw [← Int.toNat_natCast (pack (2 ^ 128) 21 f)]
  apply congrArg Int.toNat
  rw [guardSigned_eq, cast_pack]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  let mv := blockPairs.getD i (1,1)
  have he := fastTerm_sum_eq (by decide : 7 ≤ 7) zone depth_bounds le_rfl (Or.inr rfl)
    unrankB6 sizeB sizeB_correct w mv.1 mv.2
  change (sumInt 16 fun k => maskSign k * (lane 512 p k : Int) ^ mv.2 *
    (lane 4096 d k : Int) ^ (mv.1 - mv.2)) = _ at he
  change _ = _ * (profileTerm 4 p d mv.1 mv.2 : Int)
  rw [profileTerm_eq, show (2 : Nat) ^ 4 = 16 by decide, he,
    Int.toNat_of_nonneg (blockTerm_nonneg zone unrankB6 w mv.1 mv.2)]

private theorem guardEntry_eq : guardEntry = packedTableEntry zone sizeB := by
  funext c
  simp only [guardEntry, packedTableEntry, guardProfile_eq, withNat_eq,
    show (2 : Nat) ^ 4 = 16 by decide]
  exact guardPacked_eq (Fin.ofNat 324 c)

-- Packed sums over consecutive chunks of guard codewords.
private def guardChunks : Array Nat := #[
  3145586812634289157106009907261224731825696563239162005837876322994318598238559510767236397330368740626047772733650240441101688094202660975905202795466609575866891955316988552890977517780299047789170733615753744853660485431168359737397239498096173177462867014971549770654474686404018602673489709193530624713325623076910341695160576509567316627151454661274175422417010156164154367046899298811878691217252363320193587212607856568123386719321525116156708235438727173366892803721647478400503770560936198452088622290630291101930572391707900123864031033836250062878011401760428208369667499325714941273258441962038046317601009439520226334433674015733736518037650927006400647300861978276278594308919850427298633282578353806684782250883843050282210234355998883033910624906149079253585632260259856,
  5085603269466535040479038662292129026225932563308129526490522651161571609494417843991080179120935716885331007240518040610262224459468305365729021011435674316583833009061164541974146645448676965315106033738118156719845633979031941261868229473190005805529015736927572528205233047146703268034507839656510631655682229916691338180047977488120967633779644123529760124258975768889390753339189504479019702424303673971458127135011285288070544943700938750455968475693082717549984199875408272006400672788826233923433196182558477020141410329853953441550354877271703143547217750025726400748135097704816718484291021211409993966945913410226006475310222200115563918516125208343474949499100921195277685636722059107438865373784202960708736014771551458283283528235434191652426562398217842303225539848044560,
  5571414695118150290279861397524521437711407010889955791631775095847229698494008175485324677272458676895122803454420967902565154728239482133633190962825485326346128099633905930681607957989228234235807553884753238345913859812406835232146574930093116499639394938068318144174234155438042105029330006357172570955676868894799718934730267222062105771959678729414218301534252351933286728720876115627737226252913498471361190861760738268053706893193195121030654242547793699663323290411710307010755305337686342998990616952373851644238858064621457006982491102810351282323423019659476968237546609872934492126639409987943946406777711234809188286374910949343189885113922957182600212922070217037936320042388645918974439556145211042497383958241516319924926372541384983549124233109380704443414654916493328,
  3388745961693326565291952224884969374190106881458883777753039491230702088287120093866725639670628052821588569586206815194670103343136512621251392567318250265413331642790398488788387834221357528212695207021013314576945657768390409453738381499829428372777554883664995051763279898437133860519301513348881117500153963497174715854297517219906323228152036741659032411642870701930310476557949108017639026811533433539211352046394858269991292643517449664854751013591336386655344331363360842001256100380434796291725916081428175569883083152199110855245726734339612971807768828406785487738440140091621949563917720258185822533422431956446768106143381727491037294431734988285576672179063933896185243369992178826916589225032508927170719803778053207341874951758580203495960002082195512049200857234800656,
  4483227485481518373850091941585292923821175518008534755845174897042821953210534740398227369955222787547307703204164769135173614437575014324161645782863108050367415016087367967625607364275035983389766686982524284135741686429654268381814971449203997194474031483342128927246144462590583607076901634322174220344957136548793123000758478006453172744477661743258355544336038951727984607529242531458969116415170193530969787421440039710846748671652349850999083521656986020685980445386623266498765152201926997018783591157686059144734011329944700199633871479635968922194576987205654844844337058357814681856912086197822157269174456932092073560974713078561118241987463276613770753980562486199974742479687250830585640681813797555102022635166510492777573090555098849635740472064088691620011701996355600,
  5937371441352555836217639922876195418459674937575854661122051415995184139044113195041808503974856935570944067935674476038885864035365663501453561044693495440531044347532496174742207588425187570291757136513653429319880886161166198911694906126059753945636599494324705112736286276188226248284797268188284391340769409439357865237787071170628333013559101458118208869908290770614521528405224629769367366877093284337599937279836640664536591028534709744208794832390388027720481650353064598128938169663990709852042305425246387683691570550663397968900265376189621219692930769265693855035698008707956779772798332222730746856292864960335663499091853519484576617757921386689518863681158983900583259682829082858359613788477125058818471272864028798602327399312179123833232320079991700321218262474948624,
  5604905628761922719735096216908332014673873586942717378249386907871983066377327448706907068218307830932113176685048265927662994919773733424329398554353661667474467153630572266780653457217381042565681263698353540638497031749883126243756412253160907194680349163716656404236389832800641713038719751462451180106385728884487808358798379699662542298879903148643070431585640324022725669492268670271364145326676010559857612909413844363874940458388861385046334017803950321217077052421884773146615995135640008308220852184980608272626102614971656434696355006133906081362098604082990796607007165341489491744212077057244102025561312816971346386607036529822570034948273962006790146241434667894363199082633267864083106298376357982220983075583593218272357469507573940145647782954187392568494608661610512,
  3797993290657946182734166386787126691440414472068607513984643443590028198814013547023420585932046833896377539123790745886919292757167901922724221190363474982672971209039455532046249453331505111617266961350130303540001259273515252742663727135221162314224713999917626397225414597939882713873606537165106177092195387523432372549226924181024671226930355459609293402404371557603479870177432519574994148570494409856416113843951543384871607163992761145094415542095175139154361560558855336772434649913272488519921301369083709231560997573786658964774500261637435416051414695057749455947922339515812802760218968515601568620434869607547191304474340552845279509417404962813114356741767435366172553729179738013783465193895396229043796863761297653638675439999655870110108662991312653441012144724246544,
  5392509979512400744398865228850342550577395144892543756590510891776403908626655034527641700747926670540617827664851690406611790809105079546203386040613120707258703283772694330704302926684603409773417824425173116022833136146077917834317138043810496822500766340388879633427263968938337168398220497121749142160200303301937541089935444517428332129523871992378672203411818799984293061636536257627184304771447638055548333965426577062289490408028994599191899262672878987809580524856529862195638624987716880226708506692839570906533874474021223790607890997818850613720365020885349073670400966031043413525807153807979882031287485225752519460725141911507039481117738293200133759842207057197014776178475828727833477360457744382160888015529560698026879089996732993930281195755551442889063126668410896,
  6342515699708498532656511554458891034047878412638430988351894963181284571715252799203882035860017501151106809538132947415595328245231640868642623519831169268014220343802926918754344553383340036541091069823788009547790846896688484791354259528561960960189420389100203719031469126731843417097810654266358859379596218506909662342334424616950623314179537518011649400105496056594668914650607681413243778956267803700813050147564742594947790765789467803406742083066142934148312701614964850286521082544281466692896480664416957217458700951269755764952925213744182134932714630801468126307513720119042961089425859974832375380188438319764321535190626016361418248329006440772999485225942297766747834005276419598236072723722113121365141730070857583281895011125548973249293412567174286901488292817010704,
  5490293173052755077120520129902014273623357171949708880170089802277275690586947407885776949997601748221195026765486216588961034519204053903232370698742316169874907753544557570199933525908589918096484136269318980576691151120086968804171207647610686026250710121975917336156230124805227566787856216364074585605782818140906184663686005463889244721541302036925453248076289438825900429768795265402288599869927353647008728939632011139544979763444113785417686060570632073070088793005326810945404885182587537706478884676708210528722379355394412836418928553153026481976661009827921279029795904934755385724847153609849896590385954917980863825909731018259505544887641354087171796196207407275732890838488306345769881281991855110709229108506186613064618776640864246579028997705118226036061751010656272,
  5096203463098252352276554528368661717864298356548684235795875603667386193522680285221775043119004541699018246833216054166037276552543038411110547998765070687138278524179640231469184421477235258303733764253906513291473385930821763678181439333988654445067959952678918600688337553094422027305493496653503759186000651888964114190094847432665737715505505336229663161472226741666076267907880429999298501329795987248196937622080659052681961982170269367283884060488304997960216033147301932751816555513476214298693673441618426554280953327274245539707238000173035407229499080258084496565992097761255512028950171860565079737395763932241330650494238465215343625094277020426568793037170269083419313614903170267001685934848221647953432035016463621763886658565962966653998907400103648391431047302086672,
  6291971091655907541754895867261012081024602958915969809516283371728725525166730734353978399615276627199615491569811908906401465421396448000437075903287403198918778524097060875108747276544097018161094368465749956594629080216033651174757027965162632230664639284573679408519191312265175822925816862820798498804290663490293274515784725267239081831228056845570675875824483299304166705643660024419693582549663440833082240138394433643927537226500794434405961513159538791596277447041285548420178807707955930642275176919945736292779100682471973149658446892300081434935095347374069279266881428190789225988794798388457730554437177610385422777066728474797266562622449899901086744944114638930310135378566111620118541515895984241650601522410833791699116396316099036813976437534741337091253449504325648,
  6403674343890319919612340929439578863902590050806957643014126082912480559952764210951019526427848670208197076595848272011481434134949254970401288839634259637027547120182564482130136631491272534847502932760900739786290084083375327754128268310680534680483253403508236317495351519631329985703565337035153084170971971327831203496159950696493274300577125386679780752212403799781735675401467746416763820924401156969858646696431101641534494873230789509815882609298311119569864468922577553758021253944553478044068636009820203873891048858700978263781915405301671862181812102511801790783383580730557857933970363045396219438275464425380547880862406301957197737528451126394274868902179249023669439348363173067319627857759442025216306978081499548613543137256159658829122614620404045166179007965691920,
  4615392453156265798859479298938436880330327532672870258983566642626639609647957621547475552889564605406796017828003587287739310547442038064524561600836599247633001666053422554953487065847167969576417964449559994979360547678448829525342160333147229712148293268126077114706823450956098707928970788090786313190045943447710192877234250999218260908177989914300404732504507357968722211166222354413502597619945936287765183451380851654443784635865727650129875774068813676060766190146369244516043427319428950322066999928207374327665950655397646578358760048281237389759093147571211808545891167452947174974959733023679724460711324189888889462743339427689739369609415812437662358211509340268563146500293314750918048803948850896964204373609340952490669635995870060657817666628691284893038976136380432,
  5583796475269338865480419942522818000992552371039591055737444597543992845734781030814485131822663673917809964619050931362591665858971767099036504849837502774692217418127947755787545874431575413020557680992330081677318527114860037048479794561089361532666681365796381119161707324237796370979170979766874160241548988113832636300302741389902636627021480388302026714484814267142829906893391895702974228595352517735304788654911883439566145789860135096449927312708943749983431199834756563470230922142214146176307123147225407846441100833938170792222679047150952715979023987084102291599166591010021154846075236574089599414685695436977194937420923401626456181590390370922874694863698016220549321399439428262987584185196886743445604941555483620184974064323140475349822391433222688975778258198986768,
  6335135146533970824323345661759060694859500507094699189572890751067038344895012245482763842359954662179104625563085423215519898937873236474062140811777845547682302396457776015897391470900747704013186203982650063929220000440443866933129396174750928637578028463748403062995958226521916943152039932764188564401147778037706058412702243532087955224385548719721215758299781289735901773026849427343952155826790815108967568385487422137066817759214958846461411973549736512033457777976998653952472703703521177196617151144213446747877672297306603822063651061309104106291680150072643099947902812966692386946291398147069762992389114201297287539807833330445623512795435237750301236667763244366198682833446100483235661660341616703254033278551390499829251726048609545331915720369153353958755936552091664,
  4146051459295036127297549267838586562027693156524216819608977591216794846037039794755043715886106251600863761859556122508509955828214824918946396163211127182667056716660404400909330576081963279907513169336898838207924120894542510937907310369122278011780903811890026972701333825948256744717736793078992386817231403033858217176134727099238118896690722308998737607967619146371776909413722089982509028376338083354717136508533099601679561417599135355027854691084097793612723435045111677367915445168815212671960844502169638961399484780927858328805071134475422334808704573719680966978218231970584864532215551909251777503677359378057997538817673831961653770267287060027941712270773535517207722027684658766869160859369367545568263057546542024010826337251229610920582400166294406113378857891397648,
  3840997781064576107972446735060744951097426996889869129136716800189640578031268239584811247838599770534910763440789655287276952917717312034493109374314703429554094239461548697816758290995189686989995366845893322791123483050051154563864764124585330637071674689751473471987018297896266940854928391334545966545190634943049837064011588751809833740912360687785929935151868595224907954750075304674456913831455945308569928990887338805737853889700712068285942405936633247090887395574727667404678011409637792311102847654750289301898532886868460469802643315673045293940090720175192775665827567734160417680402204325333346531106248287992875177385193286801663102089051456747424044280705916499718303741464698547993741861934516024067170922386109794674950964754511615416181766472753082371216300889341968,
  4229674370285650565374118295458068888178721437280448259363336129192149107967402982809640343164638145767049626631644863682559150544936854726567374581872300514798729187551257333621899190631358230046070823849627429801699800143962573166915037667262818818659460054366193196091384670904077709265042913408804363677934685073549761033183642761164668930712215801236401240425302383663957635956469548674965767277283279530270559950448912593209007419221350591313429233758487662665453071711892140054058033169856152436602783663515056735265250024549312423528949990295249319450768328280769996664353539664422872357902983644236953837073863693201742178901592580650975887910313219770791060661375589493064687649826501556046276902980145155816149616857987229639987995281936232670776173272114700711749350124945424,
  622823605906112317547505387331761121305273398787857661619381192924033402337336253289543998692244081405356048597038248635126714492239399729188313491886571055748619305858877939952972528787647005450277192009924443361871573776372182086031849266281926348047113139260181739805826973729797960528972085713721320564414891798649360905635389997129463971989910013727929249124712086171151979047618007618010201786188484285555131490762221462475188744349389183943126935853685678108642974175852067271841635188188990980656592627130352333530749120650175334719951046068801417541508149991484890451030638417490203755080861044589733682629582825827334970088576995168691688159130984407689322704581655658386801308355610211394649988333582514981070904916136661684951604212939562142679647843705758465626926573682692]

section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem guard_chunk_0 :
    sumNat 16 (fun i => guardEntry (0 + i)) =
      guardChunks.getD 0 0 := by decide +kernel

private theorem guard_chunk_1 :
    sumNat 16 (fun i => guardEntry (16 + i)) =
      guardChunks.getD 1 0 := by decide +kernel

private theorem guard_chunk_2 :
    sumNat 16 (fun i => guardEntry (32 + i)) =
      guardChunks.getD 2 0 := by decide +kernel

private theorem guard_chunk_3 :
    sumNat 16 (fun i => guardEntry (48 + i)) =
      guardChunks.getD 3 0 := by decide +kernel

private theorem guard_chunk_4 :
    sumNat 16 (fun i => guardEntry (64 + i)) =
      guardChunks.getD 4 0 := by decide +kernel

private theorem guard_chunk_5 :
    sumNat 16 (fun i => guardEntry (80 + i)) =
      guardChunks.getD 5 0 := by decide +kernel

private theorem guard_chunk_6 :
    sumNat 16 (fun i => guardEntry (96 + i)) =
      guardChunks.getD 6 0 := by decide +kernel

private theorem guard_chunk_7 :
    sumNat 16 (fun i => guardEntry (112 + i)) =
      guardChunks.getD 7 0 := by decide +kernel

private theorem guard_chunk_8 :
    sumNat 16 (fun i => guardEntry (128 + i)) =
      guardChunks.getD 8 0 := by decide +kernel

private theorem guard_chunk_9 :
    sumNat 16 (fun i => guardEntry (144 + i)) =
      guardChunks.getD 9 0 := by decide +kernel

private theorem guard_chunk_10 :
    sumNat 16 (fun i => guardEntry (160 + i)) =
      guardChunks.getD 10 0 := by decide +kernel

private theorem guard_chunk_11 :
    sumNat 16 (fun i => guardEntry (176 + i)) =
      guardChunks.getD 11 0 := by decide +kernel

private theorem guard_chunk_12 :
    sumNat 16 (fun i => guardEntry (192 + i)) =
      guardChunks.getD 12 0 := by decide +kernel

private theorem guard_chunk_13 :
    sumNat 16 (fun i => guardEntry (208 + i)) =
      guardChunks.getD 13 0 := by decide +kernel

private theorem guard_chunk_14 :
    sumNat 16 (fun i => guardEntry (224 + i)) =
      guardChunks.getD 14 0 := by decide +kernel

private theorem guard_chunk_15 :
    sumNat 16 (fun i => guardEntry (240 + i)) =
      guardChunks.getD 15 0 := by decide +kernel

private theorem guard_chunk_16 :
    sumNat 16 (fun i => guardEntry (256 + i)) =
      guardChunks.getD 16 0 := by decide +kernel

private theorem guard_chunk_17 :
    sumNat 16 (fun i => guardEntry (272 + i)) =
      guardChunks.getD 17 0 := by decide +kernel

private theorem guard_chunk_18 :
    sumNat 16 (fun i => guardEntry (288 + i)) =
      guardChunks.getD 18 0 := by decide +kernel

private theorem guard_chunk_19 :
    sumNat 16 (fun i => guardEntry (304 + i)) =
      guardChunks.getD 19 0 := by decide +kernel

private theorem guard_chunk_20 :
    sumNat 4 (fun i => guardEntry (320 + i)) =
      guardChunks.getD 20 0 := by decide +kernel

end

private theorem guard_chunks_correct (k : Nat) (hk : k < 20) :
    sumNat 16 (fun i => guardEntry (k*16+i)) =
      guardChunks.getD k 0 := by
  interval_cases k
  · exact guard_chunk_0
  · exact guard_chunk_1
  · exact guard_chunk_2
  · exact guard_chunk_3
  · exact guard_chunk_4
  · exact guard_chunk_5
  · exact guard_chunk_6
  · exact guard_chunk_7
  · exact guard_chunk_8
  · exact guard_chunk_9
  · exact guard_chunk_10
  · exact guard_chunk_11
  · exact guard_chunk_12
  · exact guard_chunk_13
  · exact guard_chunk_14
  · exact guard_chunk_15
  · exact guard_chunk_16
  · exact guard_chunk_17
  · exact guard_chunk_18
  · exact guard_chunk_19

private theorem guard_certificate :
    packedTable zone sizeB = pack (2 ^ 128) 21 (fun k => guardCounts.getD k 0) := by
  change sumNat (20*16+4) (packedTableEntry zone sizeB) = _
  rw [← guardEntry_eq]
  rw [sumNat_add, sumNat_blocks, guard_chunk_20]
  have h : sumNat 20 (fun k => sumNat 16 (fun i => guardEntry (k*16+i))) =
      sumNat 20 (fun k => guardChunks.getD k 0) := by
    rw [sumNat_eq, sumNat_eq]
    exact Finset.sum_congr rfl fun k hk => guard_chunks_correct k (Finset.mem_range.mp hk)
  rw [h]
  decide +kernel

private theorem tables_valid : tablesCorrect := by
  intro m v hv hvm hm
  have hi := (blockPairs_index m v hm hv hvm).1
  constructor
  · rw [← packedTable_correct (by decide) zone depth_bounds (by decide : 21 ≤ 324) (Or.inl rfl) unrankA6 sizeA
      (fun c s => (sameMissA_box c s).symm) m v hm hv hvm, area_certificate]
    rw [pack_lane _ _ _ (by decide) _ _ hi]
    · rfl
    · intro k hk
      interval_cases k <;> decide
  · rw [← packedTable_correct (by decide) zone depth_bounds le_rfl (Or.inr rfl) unrankB6 sizeB
      sizeB_correct m v hm hv hvm, guard_certificate]
    rw [pack_lane _ _ _ (by decide) _ _ hi]
    · rfl
    · intro k hk
      interval_cases k <;> decide

private def areaCounts5 : Array Nat := #[
  46, 208552, 24010, 108263824,
  16055892, 1902016, 43042526176, 6589723140,
  914894296, 112736806, 15677963446840, 2394230790024,
  344423779000, 47287731420, 5999900176, 5480990956968712,
  829861390677684, 120396029316568, 17035348849980, 2339631053872,
  303200100430]

private def guardCounts5 : Array Nat := #[
  74, 270508, 96950, 96866848,
  41658122, 12474098, 25570842400, 11348776502,
  4001538484, 1192741622, 6209467026784, 2748567075242,
  1006953637156, 338584888202, 102321820034, 1453602689795008,
  639669595289054, 236437714886020, 82064939482670, 27175411203388,
  8332696206950]

private def sizeA5 (c : Fin 46) (s : Finset (Fin 3)) : Nat :=
  countBox3A5 (capFor unrankA5 capsA5 c s 0) (capFor unrankA5 capsA5 c s 1)
    (capFor unrankA5 capsA5 c s 2)

private def sizeB5 (c : Fin 74) (s : Finset (Fin 3)) : Nat :=
  countBox3B5 (capFor unrankB5 capsB5 c s 0) (capFor unrankB5 capsB5 c s 1)
    (capFor unrankB5 capsB5 c s 2)

private theorem nearZone5_bound (i : Fin 3) : nearZone5 i < 3 := by
  unfold nearZone5
  split <;> decide

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem area5_certificate :
    packedTable zone sizeA5 = pack (2 ^ 128) 21 (fun k => areaCounts5.getD k 0) := by
  decide +kernel

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem guard5_certificate :
    packedTable nearZone5 sizeB5 = pack (2 ^ 128) 21 (fun k => guardCounts5.getD k 0) := by
  decide +kernel

private theorem tables5_valid (m v : Nat) (hv : 1 ≤ v) (hvm : v ≤ m) (hm : m ≤ 6) :
    blockCount zone unrankA5 m v = (countAt areaCounts5 m v : Int) ∧
    blockCount nearZone5 unrankB5 m v = (countAt guardCounts5 m v : Int) := by
  have hi := (blockPairs_index m v hm hv hvm).1
  constructor
  · rw [← packedTable_correct (by decide) zone depth_bounds (by decide : 46 ≤ 324)
      (Or.inl rfl) unrankA5 sizeA5 (fun c s => (sameMissA5_box c s).symm) m v hm hv hvm,
      area5_certificate]
    rw [pack_lane _ _ _ (by decide) _ _ hi]
    · rfl
    · intro k hk
      interval_cases k <;> decide
  · rw [← packedTable_correct (by decide) nearZone5 nearZone5_bound (by decide : 74 ≤ 324)
      (Or.inl rfl) unrankB5 sizeB5 (fun c s => (sameMissB5_box c s).symm) m v hm hv hvm,
      guard5_certificate]
    rw [pack_lane _ _ _ (by decide) _ _ hi]
    · rfl
    · intro k hk
      interval_cases k <;> decide

private def roundWays5 (m v : Nat) : Nat :=
  if v = 0 then 0 else
    fastChoose m v * sumNat (m - v + 1) (fun b =>
      fastChoose (m - v) b * countAt areaCounts5 m (v + b) * countAt guardCounts5 (v + b) v *
        (4 * 74) ^ (m - v - b))

private theorem roundWays5_eq (m v : Nat) (hv : 1 ≤ v) (hvm : v ≤ m) (hm : m ≤ 6) :
    (roundWays5 m v : ℚ) / (32 ^ m * 3404 ^ (m + 1)) =
      binom (1 / 32) m v * mixedRate5 m v := by
  rw [roundWays5, if_neg (by omega), sumNat_eq]
  push_cast
  rw [fastChoose_eq, Finset.mul_sum, Finset.sum_div, mixedRate5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b ≤ m - v := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  have he₁ : v + b - v = b := by omega
  have he₂ : m - (v + b) = m - v - b := by omega
  have he₃ : m - v - b + b = m - v := by omega
  rw [fastChoose_eq, blockRate, blockRate, (tables5_valid m (v+b) (by omega) (by omega) hm).1,
    (tables5_valid (v+b) v hv (by omega) (by omega)).2, he₁, he₂]
  have hw₁ : binom (1 / 32) m v = ((m.choose v * 31 ^ (m-v) : Nat) : ℚ) / 32 ^ m := by
    simpa only [Nat.cast_ofNat, show (31 : ℚ) + 1 = 32 by norm_num] using binom_as_nat 31 m v hvm
  rw [hw₁, binom, show (1 : ℚ) - 3 / 31 = 28 / 31 by norm_num]
  push_cast
  rw [show (296 : ℚ) ^ (m - v - b) = 4 ^ (m - v - b) * 74 ^ (m - v - b) by rw [← mul_pow]; norm_num,
    show (3404 : ℚ) ^ (m + 1) = 46 ^ (m + 1) * 74 ^ (m + 1) by rw [← mul_pow]; norm_num,
    show (74 : ℚ) ^ (m + 1) = 74 ^ (v + b + 1) * 74 ^ (m - v - b) by
      rw [← pow_add]; congr 1; omega,
    show (31 : ℚ) ^ (m - v) = 31 ^ (m - v - b) * 31 ^ b by rw [← pow_add, he₃],
    div_pow, div_pow,
    show (28 : ℚ) ^ (m - v - b) = 4 ^ (m - v - b) * 7 ^ (m - v - b) by rw [← mul_pow]; norm_num]
  field_simp

private theorem avg_active_weighted5 {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 32) (g : Nat → ℚ) :
    avg (fun x : RoundDraw5 ι => indic (coversRound5 Finset.univ lf x) * g (leafHits5 lf x.1).card) =
      ∑ v ∈ Finset.range (Fintype.card ι + 1), activeMass5 (ι := ι) lf v * g v := by
  unfold activeMass5
  simp only [← avg_mul_right, ← avg_sum]
  apply avg_congr
  intro x
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (leafHits5 lf x.1).card]
  · simp [indic]
  · intro v _ hv
    simp [indic, Ne.symm hv]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)))).elim

private theorem avg_leaf_count5 {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 32) (g : Nat → ℚ) :
    avg (fun x : ι → LeafWord5 => g (leafHits5 lf x).card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), binom (1 / 32) (Fintype.card ι) k * g k := by
  have h := avg_hit_count_eq (ι := ι) lf (by simp) g
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have he (x : ι → LeafWord5) :
      leafHits5 lf x = hitSet (· = lf) (fun i => (x i).1) := by
    ext i
    simp [leafHits5]
  rw [avg_congr (fun x => congrArg (fun t : Finset ι => g t.card) (he x))]
  rw [avg_fun_prod (fun f : ι → Fin 32 => fun _ : ι → Fin 3404 => g (hitSet (· = lf) f).card)]
  simpa only [avg_const] using h

private theorem activeMass_zero5 {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 32) :
    activeMass5 (ι := ι) lf 0 = 0 := by
  unfold activeMass5
  calc
    _ = avg (fun _ : RoundDraw5 ι => 0) := by
      refine avg_congr fun x => ?_
      by_cases h : coversRound5 Finset.univ lf x
      · obtain ⟨i, _, hi⟩ := coversRound5_hasHit Finset.univ lf x h
        have hc : (leafHits5 lf x.1).card ≠ 0 :=
          (Finset.card_pos.mpr ⟨i,hi⟩).ne'
        simp [indic, h, hc]
      · simp [indic,h]
    _ = _ := avg_const 0

-- Round 7 is the terminal value of the recurrence.
private def finalRoundUpper (m : Nat) : Nat :=
  min scaledDen <|
    if m ≤ 6 then
      ceilDiv (sumNat (m + 1) (roundWays5 m) * scaledDen) (32 ^ m * 3404 ^ (m + 1))
    else
      ceilDiv ((32 ^ m - 31 ^ m) * scaledDen) (32 ^ m)

private theorem finalRound_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (lf : Fin 32) :
    avg (fun x : RoundDraw5 ι => indic (coversRound5 s lf x)) ≤
      (finalRoundUpper s.card : ℚ) / scaledDen := by
  have hD : (0 : ℚ) < scaledDen := by exact_mod_cast scaledDen_pos
  unfold finalRoundUpper
  rw [Nat.cast_min, ← min_div_div_right hD.le, div_self hD.ne']
  refine le_min ((avg_mono (fun x => indic_le_one (coversRound5 s lf x))).trans_eq (avg_const 1)) ?_
  let m := s.card
  have hr :
      avg (fun x : RoundDraw5 ι => indic (coversRound5 s lf x)) =
        avg (fun x : RoundDraw5 s => indic (coversRound5 Finset.univ lf x)) := by
    let F (a : s → LeafWord5) (b : Fin 3404) := indic (coversRound5 Finset.univ lf (a,b))
    rw [avg_prod, avg_prod]
    have h (x : ι → LeafWord5) (y : Fin 3404) :
        indic (coversRound5 s lf (x,y)) = F (fun i : s => x i) y := by
      apply indic_iff
      unfold coversRound5
      exact forall_congr' fun j => by
        simp only [Finset.mem_univ, true_and]
        exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩, fun ⟨i,h⟩ => ⟨i.val,i.2,h⟩⟩
    simp_rw [h]
    exact avg_restrict s (fun a => avg (F a))
  rw [hr]
  by_cases hm : m ≤ 6
  · rw [if_pos hm]
    have hsum : avg (fun x : RoundDraw5 s => indic (coversRound5 Finset.univ lf x)) =
        (sumNat (m + 1) (roundWays5 m) : ℚ) / (32 ^ m * 3404 ^ (m + 1)) := by
      have hh := avg_active_weighted5 (ι := s) lf (fun _ => 1)
      simp only [mul_one, Fintype.card_coe] at hh
      rw [hh, sumNat_eq, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => ?_
      cases v with
      | zero => rw [activeMass_zero5, roundWays5, if_pos rfl, Nat.cast_zero, zero_div]
      | succ v =>
        rw [activeMass_eq5 _ _ (by rw [Fintype.card_coe]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hv)),
          Fintype.card_coe, roundWays5_eq _ _ (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) hm]
    rw [hsum]
    apply (le_div_iff₀ hD).mpr
    have h := div_le_ceilDiv (sumNat (m+1) (roundWays5 m) * scaledDen)
      (32 ^ m * 3404 ^ (m+1)) (by positivity)
    push_cast at h
    rw [div_mul_eq_mul_div]
    exact h
  · rw [if_neg hm]
    have he (x : RoundDraw5 s) : coversRound5 Finset.univ lf x → (leafHits5 lf x.1).card ≠ 0 := by
      intro hx
      obtain ⟨i, _, hi⟩ := coversRound5_hasHit Finset.univ lf x hx
      exact (Finset.card_pos.mpr ⟨i, hi⟩).ne'
    apply le_trans (avg_mono (fun x => indic_mono (he x)))
    have hh : avg (fun x : RoundDraw5 s => indic ((leafHits5 lf x.1).card ≠ 0)) =
        1 - (31 / 32 : ℚ) ^ m := by
      rw [avg_prod]
      have hi (a : s → LeafWord5) :
          (avg fun _ : Fin 3404 => indic ((leafHits5 lf a).card ≠ 0)) =
            indic ((leafHits5 lf a).card ≠ 0) := avg_const _
      simp_rw [hi, indic_not, avg_sub, avg_const]
      congr 1
      rw [avg_leaf_count5 (ι := s) lf (fun k => indic (k = 0))]
      rw [Finset.sum_eq_single 0]
      · simp [indic, binom, Fintype.card_coe, m]
        norm_num
      · intro k _ hk
        simp [indic, hk]
      · simp
    rw [hh]
    have hsub : 31 ^ m ≤ (32 : Nat) ^ m := Nat.pow_le_pow_left (by decide) _
    apply (le_div_iff₀ hD).mpr
    have h := div_le_ceilDiv ((32 ^ m - 31 ^ m) * scaledDen) (32 ^ m) (by positivity)
    push_cast [Nat.cast_sub hsub] at h
    refine le_trans (le_of_eq ?_) h
    rw [div_pow]
    field_simp

private theorem avg_acceptance (n : Nat) :
    Pr[fun p : (Fin n → HMsgDecoded) × BitVec 256 =>
        hmsgAccept p.2 = true ∧ bgsCovered (List.ofFn p.1) (decodeHMsg p.2) |
      do let hist ← $ᵗ (Fin n → HMsgDecoded); let x ← $ᵗ BitVec 256; pure (hist, x)] =
      ENNReal.ofReal ((acceptRate * avg (fun p : (Fin n → HMsgDecoded) × HMsgDecoded =>
        indic (bgsCovered (List.ofFn p.1) p.2)) : ℚ) : ℝ) := by
  let : DecidableEq (Fin n → HMsgDecoded) := Classical.decEq _
  let p (x : (Fin n → HMsgDecoded) × BitVec 256) :=
    hmsgAccept x.2 = true ∧ bgsCovered (List.ofFn x.1) (decodeHMsg x.2)
  change Pr[p | _] = _
  rw [prob_sample_pair p, avg_prob p]
  apply congrArg (fun t : ℚ => ENNReal.ofReal (t : ℝ))
  rw [avg_prod]
  have hi (hist : Fin n → HMsgDecoded) :
      avg (fun x => indic (p (hist,x))) =
        acceptRate * avg (fun d => indic (bgsCovered (List.ofFn hist) d)) := by
    let f (d : HMsgDecoded) := indic (bgsCovered (List.ofFn hist) d)
    calc
      _ = avg (fun x : BitVec 256 => indic (hmsgAccept x = true) * f (decodeHMsg x)) := by
        apply avg_congr
        intro x
        exact indic_and (hmsgAccept x = true) (bgsCovered (List.ofFn hist) (decodeHMsg x))
      _ = _ := @avg_accept f
  rw [avg_congr hi, avg_mul]
  exact congrArg (fun r : ℚ => acceptRate * r)
    (avg_prod (fun p : (Fin n → HMsgDecoded) × HMsgDecoded =>
      indic (bgsCovered (List.ofFn p.1) p.2))).symm

private theorem avg_history_mono {n N : Nat} (hn : n ≤ N) :
    avg (fun p : (Fin n → HMsgDecoded) × HMsgDecoded => indic (bgsCovered (List.ofFn p.1) p.2)) ≤
      avg (fun p : (Fin N → HMsgDecoded) × HMsgDecoded => indic (bgsCovered (List.ofFn p.1) p.2)) := by
  classical
  let e : Fin n ⊕ Fin (N - n) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have he (f : Fin N → HMsgDecoded) (c : HMsgDecoded) :
      indic (bgsCovered (List.ofFn (fun i : Fin n => f (Fin.castLE hn i))) c) ≤
        indic (bgsCovered (List.ofFn f) c) := by
    apply indic_mono
    apply bgsCovered_mono
    intro d hd
    rcases List.mem_ofFn.mp hd with ⟨i, rfl⟩
    exact List.mem_ofFn.mpr ⟨Fin.castLE hn i, rfl⟩
  have hs (i : Fin n) : Fin.castLE hn i = e (.inl i) := by
    apply Fin.ext
    simp [e, finSumFinEquiv_apply_left]
  let extEquiv : (Fin N → HMsgDecoded) ≃ (Fin n → HMsgDecoded) × (Fin (N - n) → HMsgDecoded) :=
    (Equiv.piCongrLeft (fun _ => HMsgDecoded) e.symm).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have hfst (f : Fin N → HMsgDecoded) : (extEquiv f).1 = fun i => f (Fin.castLE hn i) := by
    funext i
    rw [hs i]
    simp [extEquiv, Equiv.piCongrLeft_apply]
  rw [avg_prod, avg_prod]
  calc
    _ = avg (fun x : (Fin n → HMsgDecoded) × (Fin (N - n) → HMsgDecoded) =>
          avg (fun c : HMsgDecoded => indic (bgsCovered (List.ofFn x.1) c))) := by
      rw [avg_prod (fun x : (Fin n → HMsgDecoded) × (Fin (N - n) → HMsgDecoded) =>
          avg (fun c : HMsgDecoded => indic (bgsCovered (List.ofFn x.1) c)))]
      exact avg_congr (fun a => (avg_const _).symm)
    _ = avg (fun f : Fin N → HMsgDecoded => avg (fun c : HMsgDecoded =>
          indic (bgsCovered (List.ofFn (fun i : Fin n => f (Fin.castLE hn i))) c))) := by
      rw [← avg_equiv extEquiv (fun x => avg (fun c : HMsgDecoded =>
          indic (bgsCovered (List.ofFn x.1) c)))]
      exact avg_congr (fun f => by rw [hfst])
    _ ≤ _ := avg_mono (fun f => avg_mono (he f))

private def coversSixTape {ι : Type} [Fintype ι] : (r : Nat) → Finset ι →
    (Fin r → Fin 64) → (Fin r → RoundDraw ι) → Prop
  | 0, _, _, _ => True
  | r + 1, s, cand, x =>
    coversRound s (cand 0) (x 0) ∧
      coversSixTape r (leafHits (cand 0) (x 0).1) (fun i => cand i.succ) (fun i => x i.succ)

private instance coversSixTapeDec {ι : Type} [Fintype ι] : (r : Nat) → (s : Finset ι) →
    (cand : Fin r → Fin 64) → (x : Fin r → RoundDraw ι) →
    Decidable (coversSixTape r s cand x)
  | 0, _, _, _ => isTrue trivial
  | r + 1, s, cand, x => by
      letI := coversSixTapeDec r (leafHits (cand 0) (x 0).1) (fun i => cand i.succ) (fun i => x i.succ)
      exact inferInstanceAs (Decidable (coversRound s (cand 0) (x 0) ∧
        coversSixTape r (leafHits (cand 0) (x 0).1) (fun i => cand i.succ) (fun i => x i.succ)))

private theorem coversSixTape_iff {ι : Type} [Fintype ι] (r : Nat) (s : Finset ι)
    (cand : Fin r → Fin 64) (x : Fin r → RoundDraw ι) :
    coversSixTape r s cand x ↔ ∀ (i : Fin r),
      coversRound (if _h : i.val = 0 then s
        else leafHits (cand ⟨i.val - 1, by omega⟩) (x ⟨i.val - 1, by omega⟩).1) (cand i) (x i) := by
  induction r generalizing s with
  | zero => simp [coversSixTape]
  | succ r ih =>
    rw [coversSixTape, ih, Fin.forall_fin_succ]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
    apply and_congr Iff.rfl
    apply forall_congr'
    intro i
    by_cases h : i.val = 0
    · have h0 : i = ⟨0, by have := i.isLt; omega⟩ := Fin.ext h
      rw [dif_pos h]
      have hz : (⟨i.val, by omega⟩ : Fin (r+1)) = 0 := Fin.ext h
      rw [hz]
    · rw [dif_neg h]
      have he : (⟨i.val - 1, by omega⟩ : Fin r).succ = ⟨i.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [he]

/-! ## Coverage across rounds -/

private abbrev RoundTape (ι : Type) (r : Nat) := (Fin r → RoundDraw ι) × RoundDraw5 ι

private def finalOwnerHits {ι : Type} [Fintype ι] {r : Nat} (s : Finset ι)
    (cand : Fin r → Fin 64) (x : Fin r → RoundDraw ι) : Finset ι :=
  if h : 0 < r then leafHits (cand ⟨r - 1, by omega⟩) (x ⟨r - 1, by omega⟩).1 else s

private def coversTape {ι : Type} [Fintype ι] {r : Nat} (s : Finset ι)
    (cand : Fin r → Fin 64) (lf : Fin 32) (x : RoundTape ι r) : Prop :=
  coversSixTape r s cand x.1 ∧ coversRound5 (finalOwnerHits s cand x.1) lf x.2

private instance {ι : Type} [Fintype ι] {r : Nat} (s : Finset ι)
    (cand : Fin r → Fin 64) (lf : Fin 32) (x : RoundTape ι r) :
    Decidable (coversTape s cand lf x) := by
  unfold coversTape
  infer_instance

private theorem coversTape_zero {ι : Type} [Fintype ι] (s : Finset ι)
    (cand : Fin 0 → Fin 64) (lf : Fin 32) (x : RoundTape ι 0) :
    coversTape s cand lf x ↔ coversRound5 s lf x.2 := by
  simp [coversTape, coversSixTape, finalOwnerHits]

private theorem coversTape_succ {ι : Type} [Fintype ι] (r : Nat) (s : Finset ι)
    (cand : Fin (r + 1) → Fin 64) (lf : Fin 32) (x : RoundTape ι (r + 1)) :
    coversTape s cand lf x ↔ coversRound s (cand 0) (x.1 0) ∧
      coversTape (leafHits (cand 0) (x.1 0).1) (fun i : Fin r => cand i.succ)
        lf ((fun i => x.1 i.succ), x.2) := by
  have he : finalOwnerHits s cand x.1 =
      finalOwnerHits (leafHits (cand 0) (x.1 0).1)
        (fun i : Fin r => cand i.succ) (fun i => x.1 i.succ) := by
    cases r with
    | zero => rfl
    | succ r =>
      unfold finalOwnerHits
      rw [dif_pos (by omega : 0 < r + 1 + 1), dif_pos (by omega : 0 < r + 1)]
      have hj : (⟨r + 1 - 1, by omega⟩ : Fin (r + 1)).succ =
          (⟨r + 1 + 1 - 1, by omega⟩ : Fin (r + 1 + 1)) := Fin.ext (by simp)
      rw [← hj]
  simp only [coversTape, coversSixTape, he]
  exact and_assoc

private theorem coversTape_avg_succ {ι : Type} [Fintype ι] [DecidableEq ι] (r : Nat)
    (s : Finset ι) (cand : Fin (r + 1) → Fin 64) (lf : Fin 32) :
    avg (fun x : RoundTape ι (r + 1) => indic (coversTape s cand lf x)) =
      avg (fun head : RoundDraw ι => indic (coversRound s (cand 0) head) *
        avg (fun tail : RoundTape ι r =>
          indic (coversTape (leafHits (cand 0) head.1) (fun i => cand i.succ) lf tail))) := by
  let e : RoundDraw ι × RoundTape ι r ≃ RoundTape ι (r + 1) :=
    (Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (r+1) => RoundDraw ι)) (Equiv.refl _))
  rw [← avg_equiv e, avg_prod]
  apply avg_congr
  intro head
  rw [← avg_mul]
  apply avg_congr
  intro tail
  calc
    _ = indic (coversRound s (cand 0) head ∧
        coversTape (leafHits (cand 0) head.1) (fun i => cand i.succ) lf tail) := by
      apply indic_iff
      rw [coversTape_succ]
      simp [e, Fin.consEquiv]
    _ = _ := indic_and _ _

private abbrev TreeIndex := Fin HT_TOTAL_TREES
private abbrev OwnerIndex := Fin 16
private abbrev CandidateFields := TreeIndex × OwnerIndex × (Fin 7 → Fin 64) × Fin 32
private abbrev TapeFields (ι : Type) := (ι → TreeIndex) × (ι → OwnerIndex) × RoundTape ι 7

private def rearrangeHist (ι : Type) :
    (ι → HMsgDecoded) × HMsgDecoded ≃ CandidateFields × TapeFields ι where
  toFun p :=
    ((p.2.treeIdx, p.2.uIdx, p.2.leaves6, p.2.leaf7), (fun i => (p.1 i).treeIdx), (fun i => (p.1 i).uIdx),
      (fun r => (fun i => ((p.1 i).leaves6 r, (p.1 i).cws6 r), p.2.cws6 r)),
      (fun i => ((p.1 i).leaf7, (p.1 i).cw7), p.2.cw7))
  invFun x :=
    ((fun i => ⟨x.2.1 i, x.2.2.1 i, (fun r => (x.2.2.2.1 r).1 i |>.1),
      (x.2.2.2.2.1 i).1, (fun r => (x.2.2.2.1 r).1 i |>.2), (x.2.2.2.2.1 i).2⟩),
      ⟨x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2,fun r => (x.2.2.2.1 r).2,x.2.2.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bgs_as_tape {n : Nat} (h : Fin n → HMsgDecoded) (d : HMsgDecoded) :
    let T := hitSet (· = d.treeIdx) (fun i => (h i).treeIdx)
    let s := hitSet (· = d.uIdx) (fun i : T => (h i).uIdx)
    bgsCovered (List.ofFn h) d ↔
      coversTape s d.leaves6 d.leaf7
        ((fun r => (fun i : T => ((h i).leaves6 r,(h i).cws6 r), d.cws6 r)),
          (fun i : T => ((h i).leaf7, (h i).cw7), d.cw7)) := by
  dsimp only
  let T := hitSet (· = d.treeIdx) (fun i => (h i).treeIdx)
  let s := hitSet (· = d.uIdx) (fun i : T => (h i).uIdx)
  let active (r : Fin 8) : Finset T :=
    if hr : r.val = 0 then s
    else leafHits (d.leaves6 ⟨r.val-1, by omega⟩)
      (fun i => ((h i).leaves6 ⟨r.val-1, by omega⟩, (h i).cws6 ⟨r.val-1, by omega⟩))
  have howner (r : Fin 8) (i : T) : i ∈ active r ↔ bgsOwnerOf (h i) r = bgsOwnerOf d r := by
    by_cases hr : r.val = 0
    · simp only [active, dif_pos hr, s, mem_hitSet, bgsOwnerOf, Fin.mk.injEq, Fin.val_inj]
    · simp only [active, dif_neg hr, leafHits, mem_hitSet, bgsOwnerOf]
  have hmap {α : Type} (r : Fin 8) (w : HMsgDecoded → α) (P : α → Prop) :
      (∃ p ∈ ((List.ofFn h).filter (fun a =>
        decide (a.treeIdx = d.treeIdx ∧ bgsOwnerOf a r = bgsOwnerOf d r))).map w, P p) ↔
        ∃ i ∈ active r, P (w (h i)) := by
    constructor
    · rintro ⟨p,hp,hP⟩
      rw [List.mem_map] at hp
      obtain ⟨a,ha,rfl⟩ := hp
      rw [List.mem_filter, List.mem_ofFn, decide_eq_true_eq] at ha
      obtain ⟨⟨i,rfl⟩,ht,ho⟩ := ha
      let k : T := ⟨i,(mem_hitSet _ _ _).mpr ht⟩
      exact ⟨k, (howner r k).mpr ho, hP⟩
    · rintro ⟨i,hi,hP⟩
      have ht := (mem_hitSet (· = d.treeIdx) (fun k : Fin n => (h k).treeIdx) i.val).mp i.2
      refine ⟨w (h i), List.mem_map.mpr ⟨h i, ?_, rfl⟩, hP⟩
      rw [List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
      exact ⟨⟨i.val,rfl⟩,ht,(howner r i).mp hi⟩
  rw [coversTape, coversSixTape_iff]
  unfold bgsCovered bgsRound6Covered bgsRound5Covered
  refine and_congr (forall_congr' fun r => forall_congr' fun j => ?_)
    (forall_congr' fun j => ?_)
  · exact hmap ⟨r.val, by omega⟩ (fun a => (a.leaves6 r, a.cws6 r))
      (fun p => bgsCoord6CoveredBy (d.leaves6 r) (d.cws6 r) j p.1 p.2)
  · exact hmap ⟨7, by decide⟩ (fun a => (a.leaf7, a.cw7))
      (fun p => bgsCoord5CoveredBy d.leaf7 d.cw7 j p.1 p.2)

private def restrictTape (ι : Type) :
    RoundTape ι 7 ≃ (ι → (Fin 7 → LeafWord) × LeafWord5) × ((Fin 7 → Fin 6804) × Fin 3404) where
  toFun p := ((fun i => ((fun r => (p.1 r).1 i), p.2.1 i)), (fun r => (p.1 r).2), p.2.2)
  invFun p := ((fun r => ((fun i => (p.1 i).1 r), p.2.1 r)), (fun i => (p.1 i).2), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def sumRat : Nat → (Nat → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => sumRat n f + f n

private theorem sumRat_eq (n : Nat) (f : Nat → ℚ) :
    sumRat n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRat]
  | succ n ih => rw [sumRat, ih, Finset.sum_range_succ]

private def roundWaysTable : Array Nat := #[
  0, 0, 0, 0,
  0, 0, 0, 0,
  6804, 0, 0, 0,
  0, 0, 0, 152772355764,
  12963307896, 0, 0, 0,
  0, 0, 318789303366042810, 35287132911347286,
  310292881226280, 0, 0, 0,
  0, 331078750376987136896568, 42476734750887966740076, 793214843217437646864,
  3765401679676996224, 0, 0, 0,
  261387303275540567618441425590, 37400836383185064902585563500, 1035341879636540746429624200, 10457518429818606587901390,
  35640026200080856159704, 0, 0, 178565573531507292217677766558747572,
  27933946071827026717523818442037870, 1005031132725327707540787927913440, 15401177286742138496558462084610, 110448124589949241032289781352,
  299762155307396050842298176]

private def roundWaysFast (m v : Nat) : Nat := roundWaysTable.getD (7*m+v) 0

private theorem roundWaysFast_eq (m v : Nat) (hm : m ≤ 6) (hv : v ≤ m) :
    roundWaysFast m v = roundWays m v := by
  interval_cases m <;> interval_cases v <;> decide +kernel

private theorem roundWaysFast_sum (m : Nat) (hm : m ≤ 6) (f : Nat → Nat) :
    sumNat (m+1) (fun v => roundWaysFast m v * f v) =
      sumNat (m+1) (fun v => roundWays m v * f v) := by
  rw [sumNat_eq, sumNat_eq]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [roundWaysFast_eq m v hm (Nat.le_of_lt_succ (Finset.mem_range.mp hv))]

-- Traverse the smoothing levels in order so that each level is computed once.
private def packedStepLoop (B : Nat) (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | m + 1, x, acc =>
    withNat (63 * x + x / B) fun next =>
      withNat (f m x + B * acc) fun acc' =>
        packedStepLoop B f m next acc'

private theorem packedStepLoop_eq (B q x : Nat) (f : Nat → Nat → Nat) (n : Nat) (hn : n ≤ q + 1)
    (acc : Nat) :
    packedStepLoop B f n (packedSmooth B 63 x (q + 1 - n)) acc =
      pack B n (fun m => f m (packedSmooth B 63 x (q - m))) + B ^ n * acc := by
  induction n generalizing acc with
  | zero => simp [packedStepLoop, pack]
  | succ n ih =>
    rw [packedStepLoop, withNat_eq, withNat_eq]
    have hn' : q + 1 - (n + 1) = q - n := by omega
    have hs : q + 1 - n = q - n + 1 := by omega
    rw [hn', ← show packedSmooth B 63 x (q - n + 1) =
        63 * packedSmooth B 63 x (q - n) + packedSmooth B 63 x (q - n) / B by
      rw [packedSmooth, withNat_eq], ← hs, ih (by omega), pack_last, pow_succ]
    ring

private def packedStep (q : Nat) (x : Nat) : Nat :=
  let B := laneBase q
  withNat (packedSmooth B 63 x q) fun full =>
    packedStepLoop B (fun m r => min scaledDen <|
      if m ≤ 6 then
        ceilDiv (sumNat (m + 1) (fun v => roundWaysFast m v * lane B r v))
          (64 ^ q * 6804 ^ (m + 1))
      else
        ceilDiv (lane B full 0 - 63 ^ m * lane B r 0) (64 ^ q)) (q + 1) x 0

private theorem packedStep_eq (q x : Nat) :
    packedStep q x =
      let B := laneBase q
      let smooth := fun n => packedSmooth B 63 x n
      pack B (q + 1) (fun m =>
        let r := smooth (q-m)
        min scaledDen (if m ≤ 6 then
          ceilDiv (sumNat (m + 1) (fun v => roundWays m v * lane B r v))
            (64 ^ q * 6804 ^ (m + 1))
        else
          ceilDiv (lane B (smooth q) 0 - 63 ^ m * lane B r 0) (64 ^ q))) := by
  unfold packedStep
  simp only [withNat_eq]
  let f (m r : Nat) := min scaledDen <|
    if m ≤ 6 then
      ceilDiv (sumNat (m + 1) (fun v => roundWaysFast m v * lane (laneBase q) r v))
        (64 ^ q * 6804 ^ (m + 1))
    else
      ceilDiv (lane (laneBase q) (packedSmooth (laneBase q) 63 x q) 0 -
        63 ^ m * lane (laneBase q) r 0) (64 ^ q)
  have h := packedStepLoop_eq (laneBase q) q x f (q + 1) le_rfl 0
  simp only [Nat.sub_self, packedSmooth, mul_zero, add_zero] at h
  change packedStepLoop _ f _ _ _ = _
  rw [h]
  refine pack_congr _ _ _ _ fun m hm => ?_
  by_cases hs : m ≤ 6
  · simp only [f, if_pos hs, roundWaysFast_sum m hs]
  · simp only [f, if_neg hs]


private def packedDP (q : Nat) : Nat → Nat
  | 0 => pack (laneBase q) (q + 1) finalRoundUpper
  | r + 1 => withNat (packedDP q r) (packedStep q)

private def packedNumerator (q : Nat) : Nat :=
  withNat (packedDP q 7) fun x => ceilDiv (lane (laneBase q)
    (packedSmooth (laneBase q) 15 x q) 0) (16 ^ q)

private def upperDP (q : Nat) : Nat → Nat → Nat
  | 0, m => finalRoundUpper m
  | r + 1, m => min scaledDen (upperStepNat q (upperDP q r) m)

private theorem upperDP_le (q r m : Nat) : upperDP q r m ≤ scaledDen := by
  cases r
  · exact min_le_left _ _
  · exact min_le_left _ _

private theorem packedDP_correct (q r : Nat) :
    packedDP q r = pack (laneBase q) (q + 1) (upperDP q r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [packedDP, withNat_eq, ih]
    rw [packedStep_eq]
    refine pack_congr _ _ _ _ fun m hm => ?_
    have hmq : m ≤ q := by omega
    change min _ _ = min _ _
    congr 1
    unfold upperStepNat
    split_ifs with h
    · congr 1
      rw [sumNat_eq, sumNat_eq]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [lane_smooth q 63 (by decide) _ (upperDP_le q r) _ _ (by
        have := Finset.mem_range.mp hv
        omega)]
    · rw [lane_smooth q 63 (by decide) _ (upperDP_le q r) q 0 (by omega),
        lane_smooth q 63 (by decide) _ (upperDP_le q r) (q - m) 0 (by omega)]

private theorem packedNumerator_correct (q : Nat) :
    packedNumerator q = ceilDiv (smoothNat 15 (upperDP q 7) q 0) (16 ^ q) := by
  rw [packedNumerator, withNat_eq, packedDP_correct,
    lane_smooth q 15 (by decide) _ (upperDP_le q 7) q 0 (by omega)]

private theorem avg_tape_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (r : Nat) (s : Finset ι)
    (cand : Fin r → Fin 64) (lf : Fin 32) :
    avg (fun x : RoundTape ι r => indic (coversTape s cand lf x)) ≤ 1 :=
  (avg_mono (fun x => indic_le_one (coversTape s cand lf x))).trans_eq (avg_const 1)

private theorem avg_tape_dp {ι : Type} [Fintype ι] [DecidableEq ι] (ht : tablesCorrect)
    (r : Nat) (s : Finset ι) (cand : Fin r → Fin 64) (lf : Fin 32) :
    avg (fun x : RoundTape ι r => indic (coversTape s cand lf x)) ≤
      (upperDP (Fintype.card ι) r s.card : ℚ) / scaledDen := by
  induction r generalizing s with
  | zero =>
    rw [avg_congr (fun x : RoundTape ι 0 => indic_iff (coversTape_zero s cand lf x)), avg_prod]
    change (avg fun _ : Fin 0 → RoundDraw ι => avg fun x : RoundDraw5 ι =>
      indic (coversRound5 s lf x)) ≤ _
    rw [avg_const (α := Fin 0 → RoundDraw ι)]
    exact finalRound_bound s lf
  | succ r ih =>
    let q := Fintype.card ι
    have hD : (0 : ℚ) < scaledDen := by exact_mod_cast scaledDen_pos
    rw [upperDP, Nat.cast_min, ← min_div_div_right hD.le]
    refine le_min ?_ ?_
    · rw [div_self hD.ne']
      exact avg_tape_le_one (r+1) s cand lf
    · rw [coversTape_avg_succ]
      calc
        _ ≤ avg (fun head : RoundDraw ι => indic (coversRound s (cand 0) head) *
            ((upperDP q r (leafHits (cand 0) head.1).card : ℚ) / scaledDen)) :=
          avg_mono (fun head => mul_le_mul_of_nonneg_left (ih _ _) (indic_nonneg _))
        _ ≤ _ := round_bound_nat ht _ _ _

-- Each entry is checked against the rounded-up DP before summing the tree weights.
private def dpCounts : Array Nat := #[
  0, 1, 1, 1,
  2, 9, 34, 117,
  353, 967, 2443, 5771,
  12885, 27402, 55880, 109856,
  209145, 387049, 698535, 1232880,
  2133076, 3625333, 6063571, 9995986,
  16263901, 26147443, 41578701, 65451330,
  102067106, 157775561, 241884019, 367943955,
  555557909, 832902356, 1240230039, 1834705446,
  2697046288, 3940600724, 5723696161, 8266365280,
  11872907616, 16962204731, 24108305176, 34094572030,
  47985692344, 67223149947, 93751444727, 130184509834,
  180024569573, 247949268618, 340187508085, 465010325531,
  633370708710, 859735885345, 1163167950346, 1568724393402,
  2109270075999, 2827817613600, 3780545374387, 5040683204300,
  6703507778855, 8892754983072, 11768839456317, 15539375811910,
  20472627544643, 26914675115923, 35311302669790, 46235863861428,
  60424714496854, 78822209348853, 102637772747791, 133418192202105,
  173139082046067, 224320457717235, 290172597200930, 374779901520417]

section
set_option Elab.async false
set_option exponentiation.threshold 10000
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem dp_check_0 : packedNumerator 0 = 0 := by decide +kernel
private theorem dp_check_1 : packedNumerator 1 = 1 := by decide +kernel
private theorem dp_check_2 : packedNumerator 2 = 1 := by decide +kernel
private theorem dp_check_3 : packedNumerator 3 = 1 := by decide +kernel
private theorem dp_check_4 : packedNumerator 4 = 2 := by decide +kernel
private theorem dp_check_5 : packedNumerator 5 = 9 := by decide +kernel
private theorem dp_check_6 : packedNumerator 6 = 34 := by decide +kernel
private theorem dp_check_7 : packedNumerator 7 = 117 := by decide +kernel
private theorem dp_check_8 : packedNumerator 8 = 353 := by decide +kernel
private theorem dp_check_9 : packedNumerator 9 = 967 := by decide +kernel
private theorem dp_check_10 : packedNumerator 10 = 2443 := by decide +kernel
private theorem dp_check_11 : packedNumerator 11 = 5771 := by decide +kernel
private theorem dp_check_12 : packedNumerator 12 = 12885 := by decide +kernel
private theorem dp_check_13 : packedNumerator 13 = 27402 := by decide +kernel
private theorem dp_check_14 : packedNumerator 14 = 55880 := by decide +kernel
private theorem dp_check_15 : packedNumerator 15 = 109856 := by decide +kernel
private theorem dp_check_16 : packedNumerator 16 = 209145 := by decide +kernel
private theorem dp_check_17 : packedNumerator 17 = 387049 := by decide +kernel
private theorem dp_check_18 : packedNumerator 18 = 698535 := by decide +kernel
private theorem dp_check_19 : packedNumerator 19 = 1232880 := by decide +kernel
private theorem dp_check_20 : packedNumerator 20 = 2133076 := by decide +kernel
private theorem dp_check_21 : packedNumerator 21 = 3625333 := by decide +kernel
private theorem dp_check_22 : packedNumerator 22 = 6063571 := by decide +kernel
private theorem dp_check_23 : packedNumerator 23 = 9995986 := by decide +kernel
private theorem dp_check_24 : packedNumerator 24 = 16263901 := by decide +kernel
private theorem dp_check_25 : packedNumerator 25 = 26147443 := by decide +kernel
private theorem dp_check_26 : packedNumerator 26 = 41578701 := by decide +kernel
private theorem dp_check_27 : packedNumerator 27 = 65451330 := by decide +kernel
private theorem dp_check_28 : packedNumerator 28 = 102067106 := by decide +kernel
private theorem dp_check_29 : packedNumerator 29 = 157775561 := by decide +kernel
private theorem dp_check_30 : packedNumerator 30 = 241884019 := by decide +kernel
private theorem dp_check_31 : packedNumerator 31 = 367943955 := by decide +kernel
private theorem dp_check_32 : packedNumerator 32 = 555557909 := by decide +kernel
private theorem dp_check_33 : packedNumerator 33 = 832902356 := by decide +kernel
private theorem dp_check_34 : packedNumerator 34 = 1240230039 := by decide +kernel
private theorem dp_check_35 : packedNumerator 35 = 1834705446 := by decide +kernel
private theorem dp_check_36 : packedNumerator 36 = 2697046288 := by decide +kernel
private theorem dp_check_37 : packedNumerator 37 = 3940600724 := by decide +kernel
private theorem dp_check_38 : packedNumerator 38 = 5723696161 := by decide +kernel
private theorem dp_check_39 : packedNumerator 39 = 8266365280 := by decide +kernel
private theorem dp_check_40 : packedNumerator 40 = 11872907616 := by decide +kernel
private theorem dp_check_41 : packedNumerator 41 = 16962204731 := by decide +kernel
private theorem dp_check_42 : packedNumerator 42 = 24108305176 := by decide +kernel
private theorem dp_check_43 : packedNumerator 43 = 34094572030 := by decide +kernel
private theorem dp_check_44 : packedNumerator 44 = 47985692344 := by decide +kernel
private theorem dp_check_45 : packedNumerator 45 = 67223149947 := by decide +kernel
private theorem dp_check_46 : packedNumerator 46 = 93751444727 := by decide +kernel
private theorem dp_check_47 : packedNumerator 47 = 130184509834 := by decide +kernel
private theorem dp_check_48 : packedNumerator 48 = 180024569573 := by decide +kernel
private theorem dp_check_49 : packedNumerator 49 = 247949268618 := by decide +kernel
private theorem dp_check_50 : packedNumerator 50 = 340187508085 := by decide +kernel
private theorem dp_check_51 : packedNumerator 51 = 465010325531 := by decide +kernel
private theorem dp_check_52 : packedNumerator 52 = 633370708710 := by decide +kernel
private theorem dp_check_53 : packedNumerator 53 = 859735885345 := by decide +kernel
private theorem dp_check_54 : packedNumerator 54 = 1163167950346 := by decide +kernel
private theorem dp_check_55 : packedNumerator 55 = 1568724393402 := by decide +kernel
private theorem dp_check_56 : packedNumerator 56 = 2109270075999 := by decide +kernel
private theorem dp_check_57 : packedNumerator 57 = 2827817613600 := by decide +kernel
private theorem dp_check_58 : packedNumerator 58 = 3780545374387 := by decide +kernel
private theorem dp_check_59 : packedNumerator 59 = 5040683204300 := by decide +kernel
private theorem dp_check_60 : packedNumerator 60 = 6703507778855 := by decide +kernel
private theorem dp_check_61 : packedNumerator 61 = 8892754983072 := by decide +kernel
private theorem dp_check_62 : packedNumerator 62 = 11768839456317 := by decide +kernel
private theorem dp_check_63 : packedNumerator 63 = 15539375811910 := by decide +kernel
private theorem dp_check_64 : packedNumerator 64 = 20472627544643 := by decide +kernel
private theorem dp_check_65 : packedNumerator 65 = 26914675115923 := by decide +kernel
private theorem dp_check_66 : packedNumerator 66 = 35311302669790 := by decide +kernel
private theorem dp_check_67 : packedNumerator 67 = 46235863861428 := by decide +kernel
private theorem dp_check_68 : packedNumerator 68 = 60424714496854 := by decide +kernel
private theorem dp_check_69 : packedNumerator 69 = 78822209348853 := by decide +kernel
private theorem dp_check_70 : packedNumerator 70 = 102637772747791 := by decide +kernel
private theorem dp_check_71 : packedNumerator 71 = 133418192202105 := by decide +kernel
private theorem dp_check_72 : packedNumerator 72 = 173139082046067 := by decide +kernel
private theorem dp_check_73 : packedNumerator 73 = 224320457717235 := by decide +kernel
private theorem dp_check_74 : packedNumerator 74 = 290172597200930 := by decide +kernel
private theorem dp_check_75 : packedNumerator 75 = 374779901520417 := by decide +kernel

end

private theorem dpCounts_correct (q : Nat) (hq : q < 76) :
    packedNumerator q = dpCounts.getD q 0 := by
  interval_cases q
  · exact dp_check_0
  · exact dp_check_1
  · exact dp_check_2
  · exact dp_check_3
  · exact dp_check_4
  · exact dp_check_5
  · exact dp_check_6
  · exact dp_check_7
  · exact dp_check_8
  · exact dp_check_9
  · exact dp_check_10
  · exact dp_check_11
  · exact dp_check_12
  · exact dp_check_13
  · exact dp_check_14
  · exact dp_check_15
  · exact dp_check_16
  · exact dp_check_17
  · exact dp_check_18
  · exact dp_check_19
  · exact dp_check_20
  · exact dp_check_21
  · exact dp_check_22
  · exact dp_check_23
  · exact dp_check_24
  · exact dp_check_25
  · exact dp_check_26
  · exact dp_check_27
  · exact dp_check_28
  · exact dp_check_29
  · exact dp_check_30
  · exact dp_check_31
  · exact dp_check_32
  · exact dp_check_33
  · exact dp_check_34
  · exact dp_check_35
  · exact dp_check_36
  · exact dp_check_37
  · exact dp_check_38
  · exact dp_check_39
  · exact dp_check_40
  · exact dp_check_41
  · exact dp_check_42
  · exact dp_check_43
  · exact dp_check_44
  · exact dp_check_45
  · exact dp_check_46
  · exact dp_check_47
  · exact dp_check_48
  · exact dp_check_49
  · exact dp_check_50
  · exact dp_check_51
  · exact dp_check_52
  · exact dp_check_53
  · exact dp_check_54
  · exact dp_check_55
  · exact dp_check_56
  · exact dp_check_57
  · exact dp_check_58
  · exact dp_check_59
  · exact dp_check_60
  · exact dp_check_61
  · exact dp_check_62
  · exact dp_check_63
  · exact dp_check_64
  · exact dp_check_65
  · exact dp_check_66
  · exact dp_check_67
  · exact dp_check_68
  · exact dp_check_69
  · exact dp_check_70
  · exact dp_check_71
  · exact dp_check_72
  · exact dp_check_73
  · exact dp_check_74
  · exact dp_check_75

set_option exponentiation.threshold 10000 in
set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem numeric_certificate :
    acceptRate * (zeroHitBound * ((∑ q ∈ Finset.range 76,
        poissonTerm q * ((packedNumerator q : ℚ) / scaledDen)) +
          (∑ q ∈ Finset.range 10, poissonTerm (76+q))) + poissonTerm 86) ≤
      (1 : ℚ) / 2 ^ 129 := by
  have he : (∑ q ∈ Finset.range 76, poissonTerm q * ((packedNumerator q : ℚ) / scaledDen)) =
      ∑ q ∈ Finset.range 76, poissonTerm q * ((dpCounts.getD q 0 : ℚ) / scaledDen) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [dpCounts_correct q (Finset.mem_range.mp hq)]
  rw [he, ← sumRat_eq, ← sumRat_eq]
  decide +kernel

private def treeUpper (q : Nat) : ℚ :=
  if q ≤ 75 then min 1 ((packedNumerator q : ℚ) / scaledDen) else 1

private theorem treeUpper_nonneg (q : Nat) : 0 ≤ treeUpper q := by
  unfold treeUpper
  split
  · exact le_min (by norm_num) (by positivity)
  · norm_num

private theorem treeUpper_le_one (q : Nat) : treeUpper q ≤ 1 := by
  unfold treeUpper
  split
  · exact min_le_left _ _
  · rfl

private theorem treeUpper_small (q : Nat) (hq : q ≤ 75) :
    treeUpper q ≤ (packedNumerator q : ℚ) / scaledDen := by
  rw [treeUpper, if_pos hq]
  exact min_le_right _ _

private theorem avg_tree_dp {ι : Type} [Fintype ι] [DecidableEq ι] (ht : tablesCorrect)
    (u : OwnerIndex) (cand : Fin 7 → Fin 64) (lf : Fin 32) :
    avg (fun owner : ι → OwnerIndex => avg (fun x : RoundTape ι 7 =>
        indic (coversTape (hitSet (· = u) owner) cand lf x))) ≤ treeUpper (Fintype.card ι) := by
  have h1 : (avg fun owner : ι → OwnerIndex => avg fun x : RoundTape ι 7 =>
      indic (coversTape (hitSet (· = u) owner) cand lf x)) ≤ 1 :=
    (avg_mono (fun owner => avg_tape_le_one 7 (hitSet (· = u) owner) cand lf)).trans_eq (avg_const 1)
  unfold treeUpper
  split
  · refine le_min h1 ?_
    calc
      _ ≤ avg (fun owner : ι → OwnerIndex =>
          (upperDP (Fintype.card ι) 7 (hitSet (· = u) owner).card : ℚ) / scaledDen) :=
        avg_mono (fun owner => avg_tape_dp ht 7 (hitSet (· = u) owner) cand lf)
      _ = (smoothNat 15 (upperDP (Fintype.card ι) 7) (Fintype.card ι) 0 : ℚ) /
          (16 ^ (Fintype.card ι) * scaledDen) := by
        rw [avg_hit_count_eq u (by simp) (fun k => (upperDP (Fintype.card ι) 7 k : ℚ) / scaledDen)]
        simp only [Fintype.card_fin, Nat.cast_ofNat]
        simpa only [Nat.cast_ofNat, show (15 : ℚ) + 1 = 16 by norm_num, zero_add] using
          smooth_weighted 15 (Fintype.card ι) 0 (upperDP (Fintype.card ι) 7)
      _ ≤ _ := by
        rw [packedNumerator_correct, ← div_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          div_le_ceilDiv (smoothNat 15 (upperDP (Fintype.card ι) 7) (Fintype.card ι) 0)
          (16 ^ Fintype.card ι) (by positivity)
  · exact h1

private theorem avg_coverage_bound (ht : tablesCorrect) (n : Nat) :
    avg (fun p : (Fin n → HMsgDecoded) × HMsgDecoded => indic (bgsCovered (List.ofFn p.1) p.2)) ≤
      ∑ q ∈ Finset.range (n + 1), binom treeRate n q * treeUpper q := by
  let G (c : CandidateFields) (x : TapeFields (Fin n)) :=
    let T := hitSet (· = c.1) x.1
    indic (coversTape (hitSet (· = c.2.1) (fun i : T => x.2.1 i)) c.2.2.1 c.2.2.2
      ((fun r => (fun i : T => (x.2.2.1 r).1 i, (x.2.2.1 r).2)),
        (fun i : T => x.2.2.2.1 i, x.2.2.2.2)))
  have he (p : (Fin n → HMsgDecoded) × HMsgDecoded) :
      indic (bgsCovered (List.ofFn p.1) p.2) = G (rearrangeHist _ p).1 (rearrangeHist _ p).2 :=
    indic_iff (bgs_as_tape p.1 p.2)
  rw [avg_congr he]
  calc
    _ = avg (fun c : CandidateFields => avg (G c)) :=
      (avg_equiv (rearrangeHist (Fin n)) (fun p => G p.1 p.2)).trans (avg_prod _)
    _ ≤ _ := by
      conv_rhs => rw [← avg_const (α := CandidateFields)
        (∑ q ∈ Finset.range (n + 1), binom treeRate n q * treeUpper q)]
      apply avg_mono
      intro c
      rw [avg_prod]
      calc
        _ ≤ avg (fun trees : Fin n → TreeIndex => treeUpper (hitSet (· = c.1) trees).card) := by
          apply avg_mono
          intro trees
          let T := hitSet (· = c.1) trees
          have h := avg_tree_dp (ι := T) ht c.2.1 c.2.2.1 c.2.2.2
          rw [Fintype.card_coe] at h
          refine le_trans ?_ h
          let F (a : T → OwnerIndex) (x : RoundTape (Fin n) 7) :=
            indic (coversTape (hitSet (· = c.2.1) a) c.2.2.1 c.2.2.2
              ((fun r => (fun i : T => (x.1 r).1 i, (x.1 r).2)), (fun i : T => x.2.1 i, x.2.2)))
          change avg (fun p : (Fin n → OwnerIndex) × RoundTape (Fin n) 7 =>
            F (fun i : T => p.1 i) p.2) ≤ _
          apply le_of_eq
          rw [avg_prod]
          change (avg fun a : Fin n → OwnerIndex => avg (F (fun i : T => a i))) = _
          rw [avg_restrict T (fun (a : T → OwnerIndex) => avg (F a))]
          refine avg_congr fun owner => ?_
          let f (z : (T → (Fin 7 → LeafWord) × LeafWord5) × ((Fin 7 → Fin 6804) × Fin 3404)) :=
            indic (coversTape (hitSet (· = c.2.1) owner) c.2.2.1 c.2.2.2 ((restrictTape T).symm z))
          calc
            _ = avg (fun z : (Fin n → (Fin 7 → LeafWord) × LeafWord5) × ((Fin 7 → Fin 6804) × Fin 3404) =>
                f ((fun i => z.1 i), z.2)) :=
              avg_equiv (restrictTape (Fin n)) _
            _ = avg f := by
              rw [avg_prod (fun z : (Fin n → (Fin 7 → LeafWord) × LeafWord5) × ((Fin 7 → Fin 6804) × Fin 3404) =>
                f ((fun i => z.1 i), z.2))]
              exact (avg_restrict T (fun (a : T → (Fin 7 → LeafWord) × LeafWord5) =>
                avg (fun b => f (a,b)))).trans (avg_prod f).symm
            _ = _ := (avg_equiv (restrictTape T) f).symm
        _ = _ := by
          have h := avg_hit_count_eq (ι := Fin n) c.1 (by simp only [Fintype.card_fin]; decide) treeUpper
          simpa only [Fintype.card_fin, treeRate] using h

private theorem avg_coverage_lifetime (ht : tablesCorrect) (n : Nat) (hn : n ≤ signatures) :
    acceptRate * avg (fun p : (Fin n → HMsgDecoded) × HMsgDecoded =>
        indic (bgsCovered (List.ofFn p.1) p.2)) ≤ 1 / 2 ^ 129 := by
  have hac : 0 ≤ acceptRate := by unfold acceptRate; positivity
  have h0 : 0 ≤ zeroHitBound := by unfold zeroHitBound; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (avg_history_mono hn) hac)
  apply le_trans (mul_le_mul_of_nonneg_left (avg_coverage_bound ht signatures) hac)
  apply le_trans (mul_le_mul_of_nonneg_left (weighted_tree_bound treeUpper treeUpper_nonneg treeUpper_le_one) hac)
  refine le_trans ?_ numeric_certificate
  apply mul_le_mul_of_nonneg_left _ hac
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ h0
  rw [show (86 : Nat) = 76 + 10 by decide, Finset.sum_range_add]
  apply add_le_add
  · refine Finset.sum_le_sum fun q hq => ?_
    exact mul_le_mul_of_nonneg_left (treeUpper_small q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)))
      (by unfold poissonTerm; positivity)
  · refine Finset.sum_le_sum fun q _ => ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (treeUpper_le_one (76 + q))
      (show 0 ≤ poissonTerm (76 + q) by unfold poissonTerm; positivity)

/-- Exact unconditional BGS-CC coverage risk bound:
for any `n ≤ 2^40` independent uniform `HMsgDecoded` signing histories and an independent
uniform 256-bit `H_MSG` output `x`, the probability that `x` is accepted AND covered by `hist`
is at most `2^-128`. -/
theorem prob_hmsgAccept_and_bgsCovered_le (n : Nat) (hn : n ≤ 2 ^ 40) :
    Pr[fun p : (Fin n → HMsgDecoded) × BitVec 256 =>
        hmsgAccept p.2 = true ∧ bgsCovered (List.ofFn p.1) (decodeHMsg p.2) |
      do
        let hist ← $ᵗ (Fin n → HMsgDecoded)
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ ((2 : ENNReal) ^ (129 : Nat))⁻¹ := by
  rw [avg_acceptance]
  have h := avg_coverage_lifetime tables_valid n hn
  calc
    _ ≤ ENNReal.ofReal ((1 / 2 ^ 129 : ℚ) : ℝ) :=
      ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
    _ = _ := by
      push_cast
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      simp

/-- Equivalent list-tape version (`List.ofFn <$> $ᵗ (Fin n → HMsgDecoded)`), convenient for VCVio security games. -/
theorem prob_hmsgAccept_and_bgsCovered_list_le (n : Nat) (hn : n ≤ 2 ^ 40) :
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        hmsgAccept p.2 = true ∧ bgsCovered p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ ((2 : ENNReal) ^ (129 : Nat))⁻¹ := by
  have h := prob_hmsgAccept_and_bgsCovered_le n hn
  have hmap :
      Pr[fun p : List HMsgDecoded × BitVec 256 =>
          hmsgAccept p.2 = true ∧ bgsCovered p.1 (decodeHMsg p.2) |
        (fun p : (Fin n → HMsgDecoded) × BitVec 256 => (List.ofFn p.1, p.2)) <$>
          (do let hist ← $ᵗ (Fin n → HMsgDecoded); let x ← $ᵗ BitVec 256; pure (hist, x))] =
      Pr[fun p : (Fin n → HMsgDecoded) × BitVec 256 =>
          hmsgAccept p.2 = true ∧ bgsCovered (List.ofFn p.1) (decodeHMsg p.2) |
        do let hist ← $ᵗ (Fin n → HMsgDecoded); let x ← $ᵗ BitVec 256; pure (hist, x)] := by
    rw [probEvent_map]; rfl
  have heq :
      (do let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded)); let x ← $ᵗ BitVec 256; pure (hist, x)) =
      ((fun p : (Fin n → HMsgDecoded) × BitVec 256 => (List.ofFn p.1, p.2)) <$>
        (do let hist ← $ᵗ (Fin n → HMsgDecoded); let x ← $ᵗ BitVec 256; pure (hist, x))) := by
    simp [map_eq_bind_pure_comp, bind_assoc, Function.comp]
  rw [heq, hmap]
  exact h

end ShrincsGolfCandidate.V3.BgsOccupancy
