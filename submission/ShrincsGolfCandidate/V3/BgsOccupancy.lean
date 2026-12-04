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

Interface module for V3 (`S = 2,944 B`, `u = 4`, `T = 384 * 2^28`, `r = 8`, `q_s ≤ 2^40`):
- Rounds `0..6` (`L = 6`, 64 leaves): `c6 = [4, 5, 5 | 6, 7, 7, 11]`, `E_A6 = 5 (N_A6 = 20)`,
  `E_B6 = 14 (N_B6 = 382)`, `N6 = 7,640`.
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
      Fin HT_TOTAL_TREES × Fin 16 × (Fin 7 → Fin 64) × Fin 32 × (Fin 7 → Fin 7640) × Fin 3150 where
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
def bgsCoord6CoveredBy (candLf : Fin 64) (candCw : Fin 7640) (j : Fin 7)
    (srcLf : Fin 64) (srcCw : Fin 7640) : Prop :=
  if j.val = 6 then
    srcLf = candLf ∧ unrankCw6 candCw j ≤ unrankCw6 srcCw j
  else
    let shift := 2 ^ (5 - j.val)
    (srcLf.val / shift = candLf.val / shift ∧ unrankCw6 candCw j ≤ unrankCw6 srcCw j) ∨
    (srcLf.val / shift = (candLf.val / shift) ^^^ 1)

instance (candLf : Fin 64) (candCw : Fin 7640) (j : Fin 7) (srcLf : Fin 64) (srcCw : Fin 7640) :
    Decidable (bgsCoord6CoveredBy candLf candCw j srcLf srcCw) := by
  unfold bgsCoord6CoveredBy; infer_instance

/-- Per-coordinate BGS-CC coverage in round `7` (`L = 5`, 32 leaves, `N5 = 3,150`):
- coordinate `j = 5` (leaf guard): covered iff `srcLf = candLf ∧ e*(5) ≤ e(5)`
- coordinate `j = d < 5` (depth-`d` sibling edge): covered iff either
  - same depth-`(d+1)` subtree (`srcLf / 2^(4-d) = candLf / 2^(4-d)`) and `e*(d) ≤ e(d)`, or
  - sibling subtree (`srcLf / 2^(4-d) = (candLf / 2^(4-d)) ^^^ 1`). -/
def bgsCoord5CoveredBy (candLf : Fin 32) (candCw : Fin 3150) (j : Fin 6)
    (srcLf : Fin 32) (srcCw : Fin 3150) : Prop :=
  if j.val = 5 then
    srcLf = candLf ∧ unrankCw5 candCw j ≤ unrankCw5 srcCw j
  else
    let shift := 2 ^ (4 - j.val)
    (srcLf.val / shift = candLf.val / shift ∧ unrankCw5 candCw j ≤ unrankCw5 srcCw j) ∨
    (srcLf.val / shift = (candLf.val / shift) ^^^ 1)

instance (candLf : Fin 32) (candCw : Fin 3150) (j : Fin 6) (srcLf : Fin 32) (srcCw : Fin 3150) :
    Decidable (bgsCoord5CoveredBy candLf candCw j srcLf srcCw) := by
  unfold bgsCoord5CoveredBy; infer_instance

/-- Single-round coverage for rounds `0..6` (`L = 6`). -/
def bgsRound6Covered (hist : List (Fin 64 × Fin 7640)) (lf : Fin 64) (cw : Fin 7640) : Prop :=
  ∀ j : Fin 7, ∃ p ∈ hist, bgsCoord6CoveredBy lf cw j p.1 p.2

instance (hist : List (Fin 64 × Fin 7640)) (lf : Fin 64) (cw : Fin 7640) :
    Decidable (bgsRound6Covered hist lf cw) := by
  unfold bgsRound6Covered; infer_instance

/-- Single-round coverage for round `7` (`L = 5`). -/
def bgsRound5Covered (hist : List (Fin 32 × Fin 3150)) (lf : Fin 32) (cw : Fin 3150) : Prop :=
  ∀ j : Fin 6, ∃ p ∈ hist, bgsCoord5CoveredBy lf cw j p.1 p.2

instance (hist : List (Fin 32 × Fin 3150)) (lf : Fin 32) (cw : Fin 3150) :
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
def HMSG_MULT : Nat := BGS_DELTA * 2 ^ 33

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
    (Equiv.prodCongr (wordParts 52 12 (by decide)) (wordParts 51 13 (by decide)))

private abbrev WordFields := ((Fin (2 ^ 32) × Fin (2 ^ 32)) × (Fin (2 ^ 56) × Fin (2 ^ 8))) ×
  ((Fin (2 ^ 52) × Fin (2 ^ 12)) × (Fin (2 ^ 51) × Fin (2 ^ 13)))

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
  change d.treeIdx.val < 384 * 2 ^ 28 at ht
  have h0 : treeTop d < 384 := by unfold treeTop; omega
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
  change d.treeIdx.val < 384 * 2 ^ 28 at ht
  have h0 : treeTop d < 384 := by unfold treeTop; omega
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
    7640 * (d.cws6 1).val +
    58369600 * (d.cws6 2).val +
    445943744000 * (d.cws6 3).val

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
      w % 7640 = (d.cws6 0).val ∧
      w / 7640 % 7640 = (d.cws6 1).val ∧
      w / 58369600 % 7640 = (d.cws6 2).val ∧
      w / 445943744000 % 7640 = (d.cws6 3).val := by
  have h0 := (d.cws6 0).isLt
  have h1 := (d.cws6 1).isLt
  have h2 := (d.cws6 2).isLt
  have h3 := (d.cws6 3).isLt
  unfold BGS_N6_4 BGS_N6 at hw
  unfold codeWordLow
  omega

private def codeWordHigh (d : HMsgDecoded) : Nat :=
    (d.cws6 4).val +
    7640 * (d.cws6 5).val +
    58369600 * (d.cws6 6).val +
    445943744000 * d.cw7.val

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
      w % 7640 = (d.cws6 4).val ∧
      w / 7640 % 7640 = (d.cws6 5).val ∧
      w / 58369600 % 7640 = (d.cws6 6).val ∧
      w / 445943744000 % 3150 = d.cw7.val := by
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
  let c := (x.extractLsb' 128 64).toNat % 2 ^ 52
  let e := (x.extractLsb' 192 64).toNat % 2 ^ 51
  have ha : a / 2 ^ 32 < 2 ^ 32 := by
    have h := (wordFields x).1.1.2.isLt
    change (wordParts 32 32 (by decide) (x.extractLsb' 0 64)).2.val < _ at h
    rwa [wordParts_hi] at h
  have hb : b % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by decide)
  have hacc : hmsgAccept x = true ↔
      a % 2 ^ 32 < BGS_DELTA ∧ a / 2 ^ 32 % 512 < 384 ∧ c < BGS_N6_4 ∧ e < BGS_N6_3_N5 := by
    simp only [hmsgAccept, Bool.and_eq_true, decide_eq_true_eq, a, c, e]
    tauto
  have htree (h : a / 2 ^ 32 % 512 < 384) :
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

  have htr (h : a / 2 ^ 32 % 512 < 384) :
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
        if i.val < 4 then c / 7640 ^ i.val % 7640 else e / 7640 ^ (i.val - 4) % 7640 := by
      change ((if i.val < 4 then ⟨_, _⟩ else ⟨_, _⟩ : Fin 7640)).val = _
      split <;> rfl
    have hlast : (decodeHMsg x).cw7.val = e / 7640 ^ 3 % 3150 := rfl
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
    (wordParts 52 12 (by decide) (x.extractLsb' 128 64)).1.val = codeWordLow d ∧
    (wordParts 51 13 (by decide) (x.extractLsb' 192 64)).1.val = codeWordHigh d) ↔ _
  rw [wordParts_lo, wordParts_hi, wordParts_lo, wordParts_lo, wordParts_lo]
  change (a % 2 ^ 32 < BGS_DELTA ∧ a / 2 ^ 32 = ownerWord d ∧ b % 2 ^ 56 = leafWord d ∧
    c = codeWordLow d ∧ e = codeWordHigh d) ↔ _
  rw [hacc, hd, ho, hl]
  constructor
  · rintro ⟨hlo,⟨ht,hm,hb',hu⟩,⟨hl',h6,h7⟩,hc',he'⟩
    have htlt : a / 2 ^ 32 % 512 < 384 := by
      rw [ht]
      have ht' := d.treeIdx.isLt
      change d.treeIdx.val < 384 * 2 ^ 28 at ht'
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
      Fin BGS_DELTA × Fin (2 ^ 8) × Fin (2 ^ 12) × Fin (2 ^ 13) :=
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

private abbrev LeafWord := Fin 64 × Fin 7640

private abbrev RoundDraw (ι : Type) := (ι → LeafWord) × Fin 7640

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
  rw [avg_fun_prod (fun f : ι → Fin 64 => fun _ : ι → Fin 7640 => g (hitSet (· = lf) f).card)]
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
  let F (a : s → LeafWord) (b : ↥sᶜ → LeafWord) (c : Fin 7640) :=
    indic (coversRound Finset.univ lf (a,c)) * g ((leafHits lf a).card + (leafHits lf b).card)
  calc
    _ = avg (fun all : ι → LeafWord => avg (fun c => F (fun i => all i) (fun i => all i) c)) := by
      rw [avg_prod]
      apply avg_congr
      intro all
      exact avg_congr (fun c => congrArg₂ (· * ·) (indic_iff (he (all,c)))
        (congrArg g (leafHits_split_card s lf all)))
    _ = avg (fun a : s → LeafWord => avg (fun c : Fin 7640 => avg (fun b => F a b c))) := by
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

private abbrev CodeA := Fin 20
private abbrev CodeB := Fin 382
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

private theorem leaf_class_coverage (cand src : Fin 64) (cc sc : Fin 7640) (j : Fin 7) :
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

private def codePair : Fin 7640 ≃ CodePair := (finProdFinEquiv (m := 20) (n := 382)).symm

private theorem unrank_codeA (w : Fin 7640) (j : Fin 3) :
    unrankCw6 w (j.castLE (by decide)) = unrankA6 (codePair w).1 j := by
  simp only [unrankCw6, Fin.val_castLE, dif_pos j.isLt]
  rfl

private theorem unrank_codeB (w : Fin 7640) (j : Fin 4) :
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
    BlockInput 20 (S ⊕ H) L × BlockInput 382 S H × (L → Fin 8 × CodeB) where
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
  let F (a : BlockInput 20 (S ⊕ H) L) := indic (blockCovered zone unrankA6 a.1 a.2.1 a.2.2)
  let G (b : BlockInput 382 S H) := indic (blockCovered zone unrankB6 b.1 b.2.1 b.2.2)
  calc
    _ = avg (fun p : BlockInput 20 (S ⊕ H) L × BlockInput 382 S H × (L → Fin 8 × CodeB) =>
        F p.1 * G p.2.1) :=
      (avg_congr he).trans (avg_equiv (splitTriple S H L) (fun p => F p.1 * G p.2.1))
    _ = avg F * avg G := by
      rw [avg_prod]
      change (avg fun a => avg fun p : BlockInput 382 S H × (L → Fin 8 × CodeB) =>
        F a * G p.1) = _
      simp_rw [avg_prod (fun p : BlockInput 382 S H × (L → Fin 8 × CodeB) => _ * G p.1),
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
      _ = avg (fun p : Fin 7640 × (ι → LeafWord) => F (codePair p.1) (fun i => E (p.2 i))) := by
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

private abbrev LeafWord5 := Fin 32 × Fin 3150

private abbrev RoundDraw5 (ι : Type) := (ι → LeafWord5) × Fin 3150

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

private abbrev CodeA5 := Fin 35
private abbrev CodeB5 := Fin 90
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

private theorem leaf_class_coverage5 (cand src : Fin 32) (cc sc : Fin 3150) (j : Fin 6) :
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

private def codePair5 : Fin 3150 ≃ CodePair5 := (finProdFinEquiv (m := 35) (n := 90)).symm

private theorem unrank_codeA5 (w : Fin 3150) (j : Fin 3) :
    unrankCw5 w (j.castLE (by decide)) = unrankA5 (codePair5 w).1 j := by
  simp only [unrankCw5, Fin.val_castLE, dif_pos j.isLt]
  rfl

private theorem unrank_codeB5 (w : Fin 3150) (j : Fin 3) :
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
    BlockInput5 35 7 (S ⊕ H) L × BlockInput5 90 3 S H × (L → Fin 4 × CodeB5) where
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
  let F (a : BlockInput5 35 7 (S ⊕ H) L) := indic (blockCovered zone unrankA5 a.1 a.2.1 a.2.2)
  let G (b : BlockInput5 90 3 S H) := indic (blockCovered nearZone5 unrankB5 b.1 b.2.1 b.2.2)
  calc
    _ = avg (fun p : BlockInput5 35 7 (S ⊕ H) L × BlockInput5 90 3 S H × (L → Fin 4 × CodeB5) =>
        F p.1 * G p.2.1) :=
      (avg_congr he).trans (avg_equiv (splitTriple5 S H L) (fun p => F p.1 * G p.2.1))
    _ = avg F * avg G := by
      rw [avg_prod]
      change (avg fun a => avg fun p : BlockInput5 90 3 S H × (L → Fin 4 × CodeB5) =>
        F a * G p.1) = _
      simp_rw [avg_prod (fun p : BlockInput5 90 3 S H × (L → Fin 4 × CodeB5) => _ * G p.1),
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
      _ = avg (fun p : Fin 3150 × (ι → LeafWord5) => F (codePair5 p.1) (fun i => E (p.2 i))) := by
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
  20, 18932, 2290, 4081628, 606652, 74462, 694108502, 105747120, 14803856, 1870294,
  108937788896, 16536775534, 2383308836, 329517460, 42615230,
  16459460957222, 2478022630500, 359465676374, 50970136176, 7041640832, 926756590]

private def guardCounts : Array Nat := #[
  382, 37738543, 8253486, 208556839657, 46104775955, 6772828888, 759035186938303,
  165452015072485, 26643554517577, 3660801324570, 2421821204784209353,
  514046886201939143, 84682468288875115, 12558074586029639, 1704751622965432,
  7278250890667717938223, 1507351031721292274989, 248698266797334997465,
  37772752797983864665, 5443373464740731713, 739747773524613906]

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
        (8 * 382) ^ (m - v - b))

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
    (roundWays m v : ℚ) / (64 ^ m * 7640 ^ (m + 1)) =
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
  rw [show (3056 : ℚ) ^ (m - v - b) = 8 ^ (m - v - b) * 382 ^ (m - v - b) by rw [← mul_pow]; norm_num,
    show (7640 : ℚ) ^ (m + 1) = 20 ^ (m + 1) * 382 ^ (m + 1) by rw [← mul_pow]; norm_num,
    show (63 : ℚ) ^ (m - v) = 7 ^ (m - v) * 9 ^ (m - v) by rw [← mul_pow]; norm_num,
    show (382 : ℚ) ^ (m + 1) = 382 ^ (v + b + 1) * 382 ^ (m - v - b) by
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
      (64 ^ q * 7640 ^ (m + 1))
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
        activeMass (ι := s) lf v = (roundWays m v : ℚ) / (64 ^ m * 7640 ^ (m+1)) := by
      cases v with
      | zero => rw [activeMass_zero, roundWays, if_pos rfl, Nat.cast_zero, zero_div]
      | succ v =>
        rw [activeMass_eq _ _ (by rw [Fintype.card_coe]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hv)),
          Fintype.card_coe, roundWays_eq ht _ _ (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) hm]
    have he : (∑ v ∈ Finset.range (m+1), activeMass (ι := s) lf v *
          (∑ e ∈ Finset.range (q-m+1), binom (1/64) (q-m) e * (f (v+e) / (scaledDen : ℚ)))) =
        ((sumNat (m+1) (fun v => roundWays m v * smoothNat 63 f (q-m) v) : ℚ) /
          (64 ^ q * 7640 ^ (m+1))) / scaledDen := by
      rw [sumNat_eq]
      push_cast
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hmass v hv, smooth_weighted64, div_mul_div_comm, div_div]
      congr 1
      calc
        _ = ((64 : ℚ) ^ m * 64 ^ (q - m)) * 7640 ^ (m+1) * scaledDen := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hmq]
    rw [he]
    apply div_le_div_of_nonneg_right _ hD.le
    have h := div_le_ceilDiv (sumNat (m+1) (fun v => roundWays m v * smoothNat 63 f (q-m) v))
      (64 ^ q * 7640 ^ (m+1)) (by positivity)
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
        exact avg_congr (fun z => avg_const (α := Fin 7640)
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
private def zeroHitBound : ℚ := (2331 / 10 ^ 8) * (1000001 / 1000000)
private def poissonTerm (q : Nat) : ℚ := (32 / 3 : ℚ) ^ q / q.factorial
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

private theorem zero_hits : (1 - treeRate) ^ signatures ≤ 2331 / 10 ^ 8 := by
  have hp : (0 : ℝ) ≤ 1 - (treeRate : ℝ) := by norm_num [treeRate, HT_TOTAL_TREES]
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
  have hc : ((1 - treeRate) ^ signatures) ^ 3 ≤ ((2331 : ℚ) / 10 ^ 8) ^ 3 := by
    rw [← pow_mul, show signatures * 3 = HT_TOTAL_TREES * 32 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num [treeRate, HT_TOTAL_TREES]) hq 32).trans (by decide +kernel)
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
    (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 14)

private theorem mem_box3 (a b c : Nat) (p : Nat × Nat × Nat) :
    p ∈ box3 a b c ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c ∧ p.1 + p.2.1 + p.2.2 = 5 := by
  simp [box3, and_assoc]

private theorem mem_box4 (a b c d : Nat) (p : Nat × Nat × Nat × Nat) :
    p ∈ box4 a b c d ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2.1 < c ∧ p.2.2.2 < d ∧
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 14 := by
  simp [box4, and_assoc]

private def countBox3 (a b c : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => if x + y ≤ 5 ∧ 5 - (x + y) < c then 1 else 0

private def countBox4 (a b c d : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => min c (15 - (x + y)) - (15 - (x + y) - d)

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
    ((Finset.range c ×ˢ Finset.range d).filter (fun p => x + y + p.1 + p.2 = 14)).card =
      min c (15 - (x + y)) - (15 - (x + y) - d) := by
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
    refine ⟨(u,14 - (x + y + u)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega

private theorem box4_card (a b c d : Nat) : (box4 a b c d).card = countBox4 a b c d := by
  unfold box4 countBox4
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact (by rw [← box4_tail c d x y, Finset.card_filter, Finset.sum_product])

private def tupleA (i : Fin 20) : Nat × Nat × Nat := (unrankA6 i 0, unrankA6 i 1, unrankA6 i 2)
private def tupleB (i : Fin 382) : Nat × Nat × Nat × Nat :=
  (unrankB6 i 0, unrankB6 i 1, unrankB6 i 2, unrankB6 i 3)

private theorem tupleA_mem (i : Fin 20) : tupleA i ∈ box3 5 6 6 := by
  rw [mem_box3]
  have h0 := unrankA6_bounds i 0
  have h1 := unrankA6_bounds i 1
  have h2 := unrankA6_bounds i 2
  have hs := unrankA6_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankA6 i 0 + (unrankA6 i 1 + unrankA6 i 2) = 5 at hs
  change unrankA6 i 0 ≤ 4 at h0
  change unrankA6 i 1 ≤ 5 at h1
  change unrankA6 i 2 ≤ 5 at h2
  unfold tupleA
  dsimp only
  omega

private theorem tupleB_mem (i : Fin 382) : tupleB i ∈ box4 7 8 8 12 := by
  rw [mem_box4]
  have h0 := unrankB6_bounds i 0
  have h1 := unrankB6_bounds i 1
  have h2 := unrankB6_bounds i 2
  have h3 := unrankB6_bounds i 3
  have hs := unrankB6_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankB6 i 0 + (unrankB6 i 1 + (unrankB6 i 2 + unrankB6 i 3)) = 14 at hs
  change unrankB6 i 0 ≤ 6 at h0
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

private theorem tupleA_surj (t : Nat × Nat × Nat) (ht : t ∈ box3 5 6 6) : ∃ i, tupleA i = t := by
  have h : Function.Surjective (fun i : Fin 20 => (⟨tupleA i, tupleA_mem i⟩ : ↥(box3 5 6 6))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleA_inj (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box3_card] at hc
    exact (by decide : ¬ 20 < countBox3 5 6 6) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private theorem tupleB_surj (t : Nat × Nat × Nat × Nat) (ht : t ∈ box4 7 8 8 12) : ∃ i, tupleB i = t := by
  have h : Function.Surjective (fun i : Fin 382 => (⟨tupleB i, tupleB_mem i⟩ : ↥(box4 7 8 8 12))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleB_inj (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box4_card] at hc
    exact (by decide : ¬ 382 < countBox4 7 8 8 12) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private def capFor {a j : Nat} (exp : Fin a → Fin j → Nat) (caps : Fin j → Nat)
    (c : Fin a) (s : Finset (Fin j)) (i : Fin j) : Nat :=
  if i ∈ s then exp c i else caps i

private def capsA : Fin 3 → Nat := ![5, 6, 6]
private def capsB : Fin 4 → Nat := ![7, 8, 8, 12]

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

private theorem sameMissA_box (c : Fin 20) (s : Finset (Fin 3)) :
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

private theorem sameMissB_box (c : Fin 382) (s : Finset (Fin 4)) :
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
    (fun p => p.1 + p.2.1 + p.2.2 = 8)

private theorem mem_box3A5 (a b c : Nat) (p : Nat × Nat × Nat) :
    p ∈ box3A5 a b c ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c ∧ p.1 + p.2.1 + p.2.2 = 8 := by
  simp [box3A5, and_assoc]

private def countBox3A5 (a b c : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => if x + y ≤ 8 ∧ 8 - (x + y) < c then 1 else 0

private theorem box3_cardA5 (a b c : Nat) : (box3A5 a b c).card = countBox3A5 a b c := by
  unfold box3A5 countBox3A5
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x + y ≤ 8 ∧ 8 - (x + y) < c
  · rw [if_pos h, Finset.sum_eq_single (8 - (x + y))]
    · rw [if_pos (by omega)]
    · intro z _ hz
      rw [if_neg (by omega)]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr h.2))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [if_neg (by omega)]

private def tupleA5 (i : Fin 35) : Nat × Nat × Nat := (unrankA5 i 0, unrankA5 i 1, unrankA5 i 2)
private theorem tupleA_memA5 (i : Fin 35) : tupleA5 i ∈ box3A5 6 7 8 := by
  rw [mem_box3A5]
  have h0 := unrankA5_bounds i 0
  have h1 := unrankA5_bounds i 1
  have h2 := unrankA5_bounds i 2
  have hs := unrankA5_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankA5 i 0 + (unrankA5 i 1 + unrankA5 i 2) = 8 at hs
  change unrankA5 i 0 ≤ 5 at h0
  change unrankA5 i 1 ≤ 6 at h1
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

private theorem tupleA_surjA5 (t : Nat × Nat × Nat) (ht : t ∈ box3A5 6 7 8) : ∃ i, tupleA5 i = t := by
  have h : Function.Surjective (fun i : Fin 35 => (⟨tupleA5 i, tupleA_memA5 i⟩ : ↥(box3A5 6 7 8))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleA_injA5 (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box3_cardA5] at hc
    exact (by decide : ¬ 35 < countBox3A5 6 7 8) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private def capsA5 : Fin 3 → Nat := ![6, 7, 8]
private theorem sameMissA5_box (c : Fin 35) (s : Finset (Fin 3)) :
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
    (fun p => p.1 + p.2.1 + p.2.2 = 16)

private theorem mem_box3B5 (a b c : Nat) (p : Nat × Nat × Nat) :
    p ∈ box3B5 a b c ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c ∧ p.1 + p.2.1 + p.2.2 = 16 := by
  simp [box3B5, and_assoc]

private def countBox3B5 (a b c : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => if x + y ≤ 16 ∧ 16 - (x + y) < c then 1 else 0

private theorem box3_cardB5 (a b c : Nat) : (box3B5 a b c).card = countBox3B5 a b c := by
  unfold box3B5 countBox3B5
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x + y ≤ 16 ∧ 16 - (x + y) < c
  · rw [if_pos h, Finset.sum_eq_single (16 - (x + y))]
    · rw [if_pos (by omega)]
    · intro z _ hz
      rw [if_neg (by omega)]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr h.2))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [if_neg (by omega)]

private def tupleB5 (i : Fin 90) : Nat × Nat × Nat := (unrankB5 i 0, unrankB5 i 1, unrankB5 i 2)
private theorem tupleA_memB5 (i : Fin 90) : tupleB5 i ∈ box3B5 9 11 14 := by
  rw [mem_box3B5]
  have h0 := unrankB5_bounds i 0
  have h1 := unrankB5_bounds i 1
  have h2 := unrankB5_bounds i 2
  have hs := unrankB5_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankB5 i 0 + (unrankB5 i 1 + unrankB5 i 2) = 16 at hs
  change unrankB5 i 0 ≤ 8 at h0
  change unrankB5 i 1 ≤ 10 at h1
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

private theorem tupleA_surjB5 (t : Nat × Nat × Nat) (ht : t ∈ box3B5 9 11 14) : ∃ i, tupleB5 i = t := by
  have h : Function.Surjective (fun i : Fin 90 => (⟨tupleB5 i, tupleA_memB5 i⟩ : ↥(box3B5 9 11 14))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleA_injB5 (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box3_cardB5] at hc
    exact (by decide : ¬ 90 < countBox3B5 9 11 14) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private def capsB5 : Fin 3 → Nat := ![9, 11, 14]
private theorem sameMissB5_box (c : Fin 90) (s : Finset (Fin 3)) :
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
    (depthOf : Fin z → Nat) (hdepth : ∀ i, depthOf i < 3) (ha : a ≤ 382) (hj : j = 3 ∨ j = 4)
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
    (depthOf : Fin z → Nat) (hdepth : ∀ i, depthOf i < 3) (ha : a ≤ 382) (hj : j = 3 ∨ j = 4)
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

private theorem blockTerm_le {a j z : Nat} (hz : z ≤ 7) (depthOf : Fin z → Nat) (ha : a ≤ 382) (hj : j ≤ 4)
    (exp : Fin a → Fin j → Nat) (c : Fin a) (m v : Nat) (hm : m ≤ 6) (hvm : v ≤ m) :
    blockTerm depthOf exp c m v ≤ 16 * (7 * 382 : Int) ^ 6 := by
  have ha' (s : Finset (Fin j)) : sameMiss exp c s ≤ a := by
    unfold sameMiss
    exact (Finset.card_le_univ _).trans (by simp)
  have hb' (s : Finset (Fin j)) : otherMiss depthOf exp c s ≤ z * a := by
    unfold otherMiss
    exact (Finset.card_le_univ _).trans (by simp [Fintype.card_prod])
  unfold blockTerm
  calc
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin j)).powerset, (7 * 382 : Int) ^ 6 := by
      refine Finset.sum_le_sum fun s _ => ?_
      have hs : (-1 : Int) ^ s.card ≤ 1 := by
        have hb : |(-1 : Int) ^ s.card| = 1 := by rw [abs_pow]; norm_num
        exact (le_abs_self _).trans_eq hb
      calc
        _ ≤ 1 * (sameMiss exp c s : Int) ^ v * (otherMiss depthOf exp c s : Int) ^ (m-v) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)
        _ ≤ _ := by
          simp only [one_mul]
          have hA : (sameMiss exp c s : Int) ≤ 7 * 382 := by exact_mod_cast (ha' s).trans (ha.trans (by decide))
          have hB : (otherMiss depthOf exp c s : Int) ≤ 7 * 382 := by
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
    (depthOf : Fin z → Nat) (hdepth : ∀ i, depthOf i < 3) (ha : a ≤ 382) (hj : j = 3 ∨ j = 4)
    (exp : Fin a → Fin j → Nat) (size : Fin a → Finset (Fin j) → Nat)
    (hsize : ∀ c s, size c s = sameMiss exp c s) (m v : Nat) (hm : m ≤ 6) (hv : 1 ≤ v) (hvm : v ≤ m) :
    (lane (2 ^ 128) (packedTable depthOf size) (tableIndex m v) : Int) = blockCount depthOf exp m v := by
  have hidx := blockPairs_index m v hm hv hvm
  have hsum (k : Nat) (hk : k < 21) :
      sumNat a (fun c => fastTerm depthOf size (Fin.ofNat a c)
          (blockPairs.getD k (1,1)).1 (blockPairs.getD k (1,1)).2) < 2 ^ 128 := by
    have hvalid := blockPairs_valid k hk
    let p := blockPairs.getD k (1,1)
    have hbound (w : Fin a) : fastTerm depthOf size w p.1 p.2 ≤ 16 * (7 * 382) ^ 6 := by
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
  planeSum 15 a b - planeSum (15-c) a b - planeSum (15-d) a b + planeSum (15-c-d) a b

private theorem countBox4IE_eq (a b c d : Nat) :
    countBox4IE a b c d = (countBox4 a b c d : Int) := by
  have he (x y : Nat) :
      ((min c (15-(x+y)) - (15-(x+y)-d) : Nat) : Int) =
        ((15-(x+y) : Nat) : Int) - ((15-c-(x+y) : Nat) : Int) -
          ((15-d-(x+y) : Nat) : Int) + ((15-c-d-(x+y) : Nat) : Int) := by
    rw [Nat.sub_right_comm 15 c (x+y), Nat.sub_right_comm 15 d (x+y),
      Nat.sub_right_comm (15-c) d (x+y), Nat.sub_right_comm 15 c (x+y)]
    generalize 15-(x+y) = t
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

private def sizeA (c : Fin 20) (s : Finset (Fin 3)) : Nat :=
  countBox3 (capFor unrankA6 capsA c s 0) (capFor unrankA6 capsA c s 1) (capFor unrankA6 capsA c s 2)

private def sizeB (c : Fin 382) (s : Finset (Fin 4)) : Nat :=
  (countBox4IE (capFor unrankB6 capsB c s 0) (capFor unrankB6 capsB c s 1)
    (capFor unrankB6 capsB c s 2) (capFor unrankB6 capsB c s 3)).toNat

private theorem sizeB_correct (c : Fin 382) (s : Finset (Fin 4)) : sizeB c s = sameMiss unrankB6 c s := by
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
private def guardProfile (w : Fin 382) : Nat :=
  match unrankB6LoopE3 7 0 w.val with
  | (a,b,c,d) => pack 512 16 fun k => (countBox4IE
      (if k.testBit 0 then a else 7) (if k.testBit 1 then b else 8)
      (if k.testBit 2 then c else 8) (if k.testBit 3 then d else 12)).toNat

private theorem guardProfile_eq (w : Fin 382) :
    guardProfile w = pack 512 16 (fun k => sizeB w (maskSet 4 k)) := by
  unfold guardProfile sizeB capFor unrankB6
  generalize unrankB6LoopE3 7 0 w.val = t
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
  withNat (guardProfile (Fin.ofNat 382 c)) fun p =>
    withNat (pack 4096 16 (profileMiss zone p)) fun d =>
      (guardSigned p d).toNat

private def guardEntry (c : Nat) : Nat :=
  withNat (guardProfile (Fin.ofNat 382 c)) fun p =>
    withNat (pack 4096 16 (profileMiss zone p)) fun d =>
      (guardSigned p d).toNat

private theorem guardPacked_eq (w : Fin 382) :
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
  exact guardPacked_eq (Fin.ofNat 382 c)

-- Packed sums over consecutive chunks of guard codewords.
private def guardChunks : Array Nat := #[
  9377878609352523596453391890898448202126914629410397297154955076108259659677947860699246931188063431902546572560318329426483616488978970932480483032610795972521105577907481958764343391955078529010139491894547338002777996567306107239891727826987703949247635148174699479045832846240991959350899231848016671262365111938282421570214557783750074322668379712592037021088351853726641648422058935511195958218450384613068093144255512873762278579355662733073261377727163712936084585520855257308429535178080764389701625383943449903727016371304340175205665948059947652437945091522211649535432834971679968984623208360554906476577155356182723064761225521307963927002853673621583107313630772962166598763480283655800213757056600135077454230007568875554937367362423229176706127542326990066982517697675280,
  13199927070242461699813245496019767825705763315869710935453254444041682350284149532159054559759905470448436119454011819309503079855391608242748480963374654061220834164903757553405262162682246825374333703706782968850215337907544187176243429891870137698318966238838987576714003284067192084542980719831261536816686734831797203779336360000411912226957971506814877257797095488276298683325955882422479402050607796216299658083084502449884815942690948931781913300951000688109995211502529276374028186984316538136390377236649803778476865290928162525443240287090053429187791077848516246136772274775874698911434284798287049313270017680302869111248564674370076504730033124315037384610140530252050254197972517900866398372294112598015050604775030569133701231988876976193133527810554918840884587367759888,
  14112777094410461020944432058691495407179263053532151426620077789148121668942110989049977444242766921450099895964693934367966521604946581387721044760531160231046535972163310040188957732475585407809519034981925865027364493321392577485569592110046503628062438538031062402255311904283876870703146317088067496922371438239405961163646253986848642547962150474830455864566829922628258393516129158655878506722567623203803387320251710259507740108835472008133990232925232052260947423597666530971082056925151805644872752073052539795837309777552304860223144157890278162324087980967676260141933770479032611457862804423888863592674546141259834649257903873357714049551509844033627529089521499597111766442479639871875659208064501033170843831401467627118408328876789192004711991745556773608505162562797584,
  8673397288490275812027604827246761954859077218949653177878284367547164987955075008621369114521054103240534133813994972300979426901898207964332240702394988996640523229491030541124567204676255638825112785399271586704043860855621674105994852288128268685603421299307772805163107992854941384468864595924705392167237525690426524038402467603604648263115374591719435818822040509884725269766427662506128932912253676945941849879450292583805126838995052689219808852663085034211820883179416901223885513698720639188276953039078882284651949224591502806280707245485098463839144587174477866118447905117449193932955843610384302849576611735611892197398176067299452919866336005432471469255512943625904533465000378927734352282490695146442482944043373110623931551166450284647555814943377124570650630384779280,
  11475297072305351505275572908636597233128178644600840306215419489377012592526547856228341983710107198767513489237053236753031471932919245000536408956049193955082136672552668137319773232504504271697499487845932353341520350184866588701419849847923232014590034821095172603014561015830653876034317298287044052297041806677556357655619999912458098652027406851047875524454893671267113996402064406874375833223263450082852595164224564744735455841762988058932568963837333041205845005822634167146214176946000859256114223738076750635564927754908710098302013641926472960893300430931039468254057569880250218174154177061221606333783575832826929635626903096449372398469170212697292321532913434714776325182785435226368032095732402428420444195446101982807004325026363237734316968529377953242546041983598608,
  15651371164334058599324904282161913023163908687176082141034794072036417336564399047808076069233469489973009062101216931271914511428103853158349376639708927817322380749125098726202986596146919802229798183775116811450776821705611228634993237342409537223292556592160760187370750294518880908018210788867032710478057168310641752404679740756488418664630575952039540976351023475917649001434610275533577649273850788386719832213603094671470398625593614326456421950986322246057348012778586888822930443177202084944790681408993709767943304150477472217603597346318879419628678395580940008286722722628285914774876017701142879905697325955960993873851937013241666000011194376572018487589788564357011884167394604212703178368288632056708993960962815053249740832140454580800960592808818588238296388487610384,
  14284937174854213716740855591382707508767107054071185691402534170826038376962291757515900996138748702470968620343769234228254281829070166444232255104644128425104428263217002872185206829388907155997562564363428049958232434170296805050107835236629105485010592798172943534733304769051640037805474199293346515341522269845310689520351060378142446814441894820148024488309405784642534109995937610017820045245604320936022526186002486197255317272427803539960093102814985247252720410078850256353515664204892031329511620124901680130790623368276589104426921048849155145262491534106916527874587211932142632560802135164213786608636079734195592873744965700781891670678195561091319745258505455908853899783871400511463865617391811055199758721813397916946664320732993567636311417738014166306639583060688912,
  9478390022967726209259665990346319406559488935903064622611135719490827781132564658204418305095273875536441923519257689787495490186473563409758713171382592937297445816287485637932801628918011669568060168384365603405203952440707761913798551061566073227761503666507215590569325151315766828690282487109280075305346435187801303308582841290626806851455842802141187193370460580401064053077299690447154505493677690009229518157771199929824777581729674118829857772948600065153373678729344842779019948121920520149287138813155379781354086366905626550572850700358239994927854673316624300936832142027417860689962847797126746304330167792776045040710744428130747590475755857890414338410784776364791644224939792689814692656674087432897659397591867260681868343102255629672467646043897848052834377974939664,
  14953613646436123582622188849329538222778382236462360131494319376015944973258710953408091762672215887555300774950833356676747965118486871148094135929224752004969769913186100846436120305737386060939353184894967100933339821824259981715944512788718018723504669724557163243892705547746820054001651243593656669675914525462840722069329688279169509754372848677422727828459200569745818981760289848575893788759697409400933945331593007633874054690719880520185614725854648884855898001002660251019407655277498703222397858292393594749820600184273646216264478813553852927776248397089494533358992939459945483252113983594307387346559363739905203002323465157070697025697345136485205189628507768171362146134469677858763695533675350982756849512186214136402400831284415672371700302734873973614907058827558928,
  17253754671228809401716519517394384075563958872326139135858634778359170830471033370278543999183425363402380519432292443982997493930601326952636221721232701372559479469196558355541818902098964962208113150540415662035540761874056286526422847592764031571049168388369819696095588135663741637956898133174712640269375757487286697350693266698092565691694283528447935518987307156908496167002984519082322034112939177068166758344103919648058078675031634608051662406925257505516490048140136282067685616205947002070539976519143249373077265098474000301685938145895564035819202063473019730835731412740227140948247962602105753410480282772943782576794418113049971801225271027568387828891111823325500187192042541674613936805173039293439905184017192049745711956362403835265348596772664037557258815662981136,
  13629388684956813517025023620067036662882272019663464537340314897570910875296733831844719649481877183543567002736429832194012592259689602637288394656420440682752163763933152080774778990559231712734639209850694629433416404454577888007740836474132757726998685474176920219309317091507797640408201617111616334424434894509815405074772249361023989733656891476885887802711462486415008129181265302360196078613847093980985346897557444056145903968057833236403390256238678725010513967392070417264724700632191912780203218117223163297418946009570250386917793230930466530856000106140601683463360988212321870212439828205336736830823357250566235055925023016508332658178955325053841395636135535579384487635778559478945143202807363731322315552692005067185337556980027449186123941973164295949135584407060496,
  12861558430024630637109159482289978758704266014877493918748293143081549472887673558108333261454158071875456919836632017900272662286772811324288147147621696362991175300066748252801075019755479021009413893720117969822035689988911854096463279223360593814115517795040775941567200802438604156886049788156491715259408029710870228907131403619233332650472265846340493814181657499600776724797302115809399611155382441453965970798222764452326646695439425440313201364402594362286483572910708722572234412699962783183066239987477289316989047037999373927954651605322938636645177553096753865189430164155856869736440939448840436692558423900852787576973429672350875956961556960911298867338144777140864235265090694351884717292308557992652375515234471757185976091545294982680398750173384981290643377375674384,
  16812834500247217296715658517469491918500171247782011069182959932597872522798928697485357415740830053239762541242364866176077716556549655324656903718890532244519333951066793433705731522644458209034223365409848646215646506453808853049590644048796401747325228103715557349377674149249444990883695293009535752509707467278701657195768671511011721379233933880812525128492511881387109006965108160943346212841941190371414460852032767892637646470396400105017794824695569076401136250171103700146191961195277007356346284641748578051644619332612066971101845586833344341010308126817788078616889208370222679844008583030930447579433994572289921401336149419276475136577520597726457564910026128196280501359411373768101090090591554351008962637377841052504137939346046495202745878914583812806689374555078672,
  17332358420277519009186960456071204355185569808397839042744025932995194534489828297995620385724991278770949665041129774015354121711898599967607955504943055319238846563578191865715396337918693689644310467321389063077934120927474414044288168850699479616593347602785830965234665521133701726678802945250198267641879306882519853455961457857330543854733731031787436025327697301522469832020772070606535503615189354831732242550953998429828030686692829047634262274288446880571809784798904978847256499959495042621390425842549799312636235265641399064130163929748202511511527926328414742562314807436380458019684612948768997533341176306863444129666252461502930433441777265483325323048575484483746492178739517340352038988672825281037962613341950953280179232778293134407574917496990895919153385597566992,
  12558320232687737856777349099032265974125280717929087672908086581677887077172774812369718568114062981540542157387105573066289867207208573813047861680511930888063495160408504340527569213633645678670230938663570061524806324420511160726789453193167283876703720238661102939080246370817788300730534857892768271103034521283854145478324464452535455378612754256354411267012192356170655091149840670329753125913700346416389957788327170584111381720956442171763160343426475494558342915884932369239866042733110245959776452828928184389504113705623641636171993784142664680973320071678344482024568209788276567817455521390553721941207227819424636836659939846221975865594117466700758672153376594790432399934971478220394073493682599265192434533669699692147799968592034764247830143214772680135693531743256592,
  15938244554772979685693264235930887359595112991011450071942168134123786037653349130422027618343621240268089340786897937992116774278818250510974422775641922255731088467165090910261278288459533557441844397471178971034171910210325322756439227298862445127409646116029844179324213152512862758943107296861001223229327309422921580881673894009942608882672262043096458999285357160416398981412248753395216835103129050722768331032097541464154497760826271023540031790672892058221712458624781450712037549007161805551089616277407671621909494118103321331783653693245942675075575296257902008153973964257723738220903186443165382377221541689772971144661917883053285664156050584134366833438167277020755652542375640517924218176429233935366812369162049236647263449907212622060746237713587650320884861411262480,
  17324126486885001501198114084549893685073141410988927740981985882081462442274381553296898308604630806724387871750004774268176045406673741289796930554979774799994669678645767625577051873504747140004995150765415958028492694748140308362065149672640524035792825741565194671145499804905201383861877132978227073848461851163046373146804141634980707442259550270521965861910466400305247407933952909598591337028480601406738701193383411148923331466538327520635775432113333905444713841296056829310608805732189395068962691088471385603956159412797145421336322163336843622590815565954852890867595277490204179984425760828148284892659690891385847077467301414432023112388051613375645922580958124486513689292009602412678432282472408225082645561326091619841009340219285749939034972205227160869747360125681680,
  15600388031964390779516615619548100178152879838699572534950828954099865532057664504196578717323548277385979706435704562327787273864265709158513061765156285488679136415238893412963043959753770841666466194437079650045720323785881005794984900244377749416400247924086618248256967032328154350912448417642294522361732332029623036799516737122520787970166933956967735386934353657202421238299082827210893024514246906246036451779359949585758518074449532800507365162540833159525805456162309403521837734112092699100497091924539255251811618170195200224158711660600308178935995761118006071671934155919868707744643900534010537078721878320862064136920465259222811149511383384793012006649937481559967727330087573807767467089490701926321865907396538154987010806692839132501376618229485454310666517757296656,
  13454586908510917189351879998196241959257130597315629018083194143854110359986057193490772925519390555491722354955263024200794784649622465174068936023111368056315477017471449418393706720919331499398334998135560602910038859810160108890854026607730601168866372439758545386575754579873671744744345779021103173572741226150340812345631108638594473895266346888527514103733949821487181948156196906404685432617240781932171831157228499844610724075998333538234381470855237878981670795877131984753540129146045142496699030468106793129013970202567833970882956945605493252894708359067497865202360317464409910338567342562479366198894508896563193241524590021412558790465472945660058272035830132566550033548685937811998746151854703168380687761289762898418685423829648145599892212549776120644066730030661648,
  14903393492103569662721860486886083398622901400376159482116174951499740162295298448831902815418628154744652915465189160729234711696479250652111455006880149574886773293864471804116949916226330011641077479107877542617266580742156363877175935444205616780149183411620972239933087555822210069817965022111648029084834000311746927530356375233496916032745456212055766975280001054736504950109923266822937559599518609518017591761035733326324972754128592798130284080223896762273614101947840008713032737251194567095290819411804603207330996871554505115054279469921764481091004615765118343577440083777866452894160231987697993726415804498452387714502381673873439196546905281589234074582791928849223884729511432566259280446381585299299368991266067690080409639658864158282010369788677795659311740677521424,
  14939906423052303990988831041932163075605957732597889443853553929940520743776348930507687207494079082172373305678990808742196652645343210064880970875348232517757827061715222176140665021444203648362646029562255489316076899737455683964019926994784392525314074159192689837945387639848827404844339788053241001285085422080199842478949559303935906587506800101649971086251664362753393964822481842402811547196474859018204713720456123211916303624281321496979878581390855490694277608294921993279105385218683289298147617505616442101970586417275851570640373855382302956988296203828457579599649050801707275285518768100531682328462807171429392608611625839842700453803540120900923540519472379276730518988454336342602614946719602706557480494208358530125139917187157037766438355832606871781377928440315920,
  9066448481916444275955484264524979245607884596957176091555249927715581585206388461587881740954774849740102278539897706420748519730043856376214797188916743091591544669285040323783447888068834691163902746348811314480384210377795179734829819063301648365352580579705286799446967609464560716463875003116178149664617195035768188208365545581587921508552760391011597529363626261279128136232939075199262030194383687849777566291390952085333383459030452232096983419643110560809125754536933330503715616550441439629972024023269639084012437200130767843203857082447687232975348215390614581513292405870254094601054767139955950471176414513484238154364119908802939853891598813431006271911995916996822932812898310555369428578123267753255261574114078799178954649451383797086780079067888271135731488537968656,
  9842703035791721675634747832537002676814128465761081305816995844933618658206482902026845581662410214166278206823235384227823106562966026701639121174852012780564565118505047146846371070242227126801773899307317381341591494104524862598752883420049359644554681241583955375953743876480277778170445592386280812128083594545187652413159291512510983815231270499721922258554922716866165062518700826038950925586901840893208359950159165562536486171645659389036887617587341561257236580188726505200491140652612607349982576282967484397502814306137586771597474421699494883759961727094866166597525632359766908351967922934049284720169593268519044345939476149540754427353799064835092459781238718954635022280174450757653923873012429822652512712623179050490911561909922450238714484315190303970705160930328592,
  7807264320810866287048963635770659932082398014628101183637573271965049317339836915611631885174687322128764305986029806766748203544166851229452375958563174305487383447353037514997585027023695719478792458883038591515757075307051002224952753595896206702497540498114964662560783112479682885100647864357598686394851848048015833702455943322520626865103980026570491081429669036720479335023888228265924496788038845404359017657194409131324986890718699801901289209824060955846781454982331434028666450198244263233763197722247798871743508754793151114882344877238031214023125387848695896157915870477712561167123737807137132668892609580245064764608618916624965995658067504589024597436844647967954912087836317002936684307852343936136157991444623142341117722508382438339702817444277216183033311541592078]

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
    sumNat 16 (fun i => guardEntry (320 + i)) =
      guardChunks.getD 20 0 := by decide +kernel

private theorem guard_chunk_21 :
    sumNat 16 (fun i => guardEntry (336 + i)) =
      guardChunks.getD 21 0 := by decide +kernel

private theorem guard_chunk_22 :
    sumNat 16 (fun i => guardEntry (352 + i)) =
      guardChunks.getD 22 0 := by decide +kernel

private theorem guard_chunk_23 :
    sumNat 14 (fun i => guardEntry (368 + i)) =
      guardChunks.getD 23 0 := by decide +kernel

end

private theorem guard_chunks_correct (k : Nat) (hk : k < 23) :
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
  · exact guard_chunk_20
  · exact guard_chunk_21
  · exact guard_chunk_22

private theorem guard_certificate :
    packedTable zone sizeB = pack (2 ^ 128) 21 (fun k => guardCounts.getD k 0) := by
  change sumNat (23*16+14) (packedTableEntry zone sizeB) = _
  rw [← guardEntry_eq]
  rw [sumNat_add, sumNat_blocks, guard_chunk_23]
  have h : sumNat 23 (fun k => sumNat 16 (fun i => guardEntry (k*16+i))) =
      sumNat 23 (fun k => guardChunks.getD k 0) := by
    rw [sumNat_eq, sumNat_eq]
    exact Finset.sum_congr rfl fun k hk => guard_chunks_correct k (Finset.mem_range.mp hk)
  rw [h]
  decide +kernel

private theorem tables_valid : tablesCorrect := by
  intro m v hv hvm hm
  have hi := (blockPairs_index m v hm hv hvm).1
  constructor
  · rw [← packedTable_correct (by decide) zone depth_bounds (by decide : 20 ≤ 382) (Or.inl rfl) unrankA6 sizeA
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
  35, 90585, 11625, 36079267,
  5477595, 678569, 10953597057, 1694179777,
  238054845, 30157917, 3040637339347, 466867227447,
  67504803043, 9348852891, 1211155145, 809384592141225,
  122939861352217, 17881217456553, 2539411646953, 351304700805,
  46324633605]

private def guardCounts5 : Array Nat := #[
  90, 486467, 179198, 211359509,
  91511439, 27804114, 67792117175, 30264395121,
  10701795167, 3221925422, 20010497434157, 8907833261631,
  3271138031981, 1102458621855, 335626843290, 5695285591522487,
  2520341034604929, 933631069825907, 324605872173753, 107708727534767,
  33216003368678]

private def sizeA5 (c : Fin 35) (s : Finset (Fin 3)) : Nat :=
  countBox3A5 (capFor unrankA5 capsA5 c s 0) (capFor unrankA5 capsA5 c s 1)
    (capFor unrankA5 capsA5 c s 2)

private def sizeB5 (c : Fin 90) (s : Finset (Fin 3)) : Nat :=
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
  · rw [← packedTable_correct (by decide) zone depth_bounds (by decide : 35 ≤ 382)
      (Or.inl rfl) unrankA5 sizeA5 (fun c s => (sameMissA5_box c s).symm) m v hm hv hvm,
      area5_certificate]
    rw [pack_lane _ _ _ (by decide) _ _ hi]
    · rfl
    · intro k hk
      interval_cases k <;> decide
  · rw [← packedTable_correct (by decide) nearZone5 nearZone5_bound (by decide : 90 ≤ 382)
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
        (4 * 90) ^ (m - v - b))

private theorem roundWays5_eq (m v : Nat) (hv : 1 ≤ v) (hvm : v ≤ m) (hm : m ≤ 6) :
    (roundWays5 m v : ℚ) / (32 ^ m * 3150 ^ (m + 1)) =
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
  rw [show (360 : ℚ) ^ (m - v - b) = 4 ^ (m - v - b) * 90 ^ (m - v - b) by rw [← mul_pow]; norm_num,
    show (3150 : ℚ) ^ (m + 1) = 35 ^ (m + 1) * 90 ^ (m + 1) by rw [← mul_pow]; norm_num,
    show (90 : ℚ) ^ (m + 1) = 90 ^ (v + b + 1) * 90 ^ (m - v - b) by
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
  rw [avg_fun_prod (fun f : ι → Fin 32 => fun _ : ι → Fin 3150 => g (hitSet (· = lf) f).card)]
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
      ceilDiv (sumNat (m + 1) (roundWays5 m) * scaledDen) (32 ^ m * 3150 ^ (m + 1))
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
    let F (a : s → LeafWord5) (b : Fin 3150) := indic (coversRound5 Finset.univ lf (a,b))
    rw [avg_prod, avg_prod]
    have h (x : ι → LeafWord5) (y : Fin 3150) :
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
        (sumNat (m + 1) (roundWays5 m) : ℚ) / (32 ^ m * 3150 ^ (m + 1)) := by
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
      (32 ^ m * 3150 ^ (m+1)) (by positivity)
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
          (avg fun _ : Fin 3150 => indic ((leafHits5 lf a).card ≠ 0)) =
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
    RoundTape ι 7 ≃ (ι → (Fin 7 → LeafWord) × LeafWord5) × ((Fin 7 → Fin 7640) × Fin 3150) where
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
  7640, 0, 0, 0,
  0, 0, 0, 217044657628,
  18900482940, 0, 0, 0,
  0, 0, 510060278724292266, 56203280537862126,
  504318384658256, 0, 0, 0,
  0, 596412172842310860531368, 75792547064706824771220, 1424952055778506803224,
  6846774752535323580, 0, 0, 0,
  529439287279615640742333851110, 74957122817080888749843425140, 2080190996939084531542425380, 21108058921888512904825850,
  72648382505545166729360, 0, 0, 406411842259638734561980356255715884,
  62910645372993000926302493709641610, 2264603879574181586582279315935960, 34771361072383619974267924326690, 250377996384055818706579790484,
  685566124051763464591140540]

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
          (64 ^ q * 7640 ^ (m + 1))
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
            (64 ^ q * 7640 ^ (m + 1))
        else
          ceilDiv (lane B (smooth q) 0 - 63 ^ m * lane B r 0) (64 ^ q))) := by
  unfold packedStep
  simp only [withNat_eq]
  let f (m r : Nat) := min scaledDen <|
    if m ≤ 6 then
      ceilDiv (sumNat (m + 1) (fun v => roundWaysFast m v * lane (laneBase q) r v))
        (64 ^ q * 7640 ^ (m + 1))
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
  2, 10, 37, 124,
  373, 1017, 2562, 6040,
  13461, 28584, 58216, 114325,
  217447, 402084, 725149, 1279038,
  2211677, 3756992, 6280843, 10349725,
  16832767, 27052006, 43002206, 67670078,
  105494595, 163026197, 249864510, 379983577,
  573593071, 859736577, 1279898027, 1892980180,
  2782141489, 4064139010, 5902036744, 8522416080,
  12238587240, 17481772759, 24842848124, 35128021889,
  49432870434, 69240478396, 96551160620, 134053464713,
  185349014648, 255247432582, 350152293754, 478565113621,
  651742099648, 884548280404, 1196566230790, 1613532674864,
  2169196687510, 2907719191835, 3886766417536, 5181491774991,
  6889653503547, 9138182341056, 12091597925202, 15962779158787,
  21026727942024, 27638134458930, 36253764263228, 47460953499961,
  62013832065949, 80879311883265, 105295399178302, 136845040974588,
  177549528062396, 229986487856307, 297438757959386, 384081992838479]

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
private theorem dp_check_5 : packedNumerator 5 = 10 := by decide +kernel
private theorem dp_check_6 : packedNumerator 6 = 37 := by decide +kernel
private theorem dp_check_7 : packedNumerator 7 = 124 := by decide +kernel
private theorem dp_check_8 : packedNumerator 8 = 373 := by decide +kernel
private theorem dp_check_9 : packedNumerator 9 = 1017 := by decide +kernel
private theorem dp_check_10 : packedNumerator 10 = 2562 := by decide +kernel
private theorem dp_check_11 : packedNumerator 11 = 6040 := by decide +kernel
private theorem dp_check_12 : packedNumerator 12 = 13461 := by decide +kernel
private theorem dp_check_13 : packedNumerator 13 = 28584 := by decide +kernel
private theorem dp_check_14 : packedNumerator 14 = 58216 := by decide +kernel
private theorem dp_check_15 : packedNumerator 15 = 114325 := by decide +kernel
private theorem dp_check_16 : packedNumerator 16 = 217447 := by decide +kernel
private theorem dp_check_17 : packedNumerator 17 = 402084 := by decide +kernel
private theorem dp_check_18 : packedNumerator 18 = 725149 := by decide +kernel
private theorem dp_check_19 : packedNumerator 19 = 1279038 := by decide +kernel
private theorem dp_check_20 : packedNumerator 20 = 2211677 := by decide +kernel
private theorem dp_check_21 : packedNumerator 21 = 3756992 := by decide +kernel
private theorem dp_check_22 : packedNumerator 22 = 6280843 := by decide +kernel
private theorem dp_check_23 : packedNumerator 23 = 10349725 := by decide +kernel
private theorem dp_check_24 : packedNumerator 24 = 16832767 := by decide +kernel
private theorem dp_check_25 : packedNumerator 25 = 27052006 := by decide +kernel
private theorem dp_check_26 : packedNumerator 26 = 43002206 := by decide +kernel
private theorem dp_check_27 : packedNumerator 27 = 67670078 := by decide +kernel
private theorem dp_check_28 : packedNumerator 28 = 105494595 := by decide +kernel
private theorem dp_check_29 : packedNumerator 29 = 163026197 := by decide +kernel
private theorem dp_check_30 : packedNumerator 30 = 249864510 := by decide +kernel
private theorem dp_check_31 : packedNumerator 31 = 379983577 := by decide +kernel
private theorem dp_check_32 : packedNumerator 32 = 573593071 := by decide +kernel
private theorem dp_check_33 : packedNumerator 33 = 859736577 := by decide +kernel
private theorem dp_check_34 : packedNumerator 34 = 1279898027 := by decide +kernel
private theorem dp_check_35 : packedNumerator 35 = 1892980180 := by decide +kernel
private theorem dp_check_36 : packedNumerator 36 = 2782141489 := by decide +kernel
private theorem dp_check_37 : packedNumerator 37 = 4064139010 := by decide +kernel
private theorem dp_check_38 : packedNumerator 38 = 5902036744 := by decide +kernel
private theorem dp_check_39 : packedNumerator 39 = 8522416080 := by decide +kernel
private theorem dp_check_40 : packedNumerator 40 = 12238587240 := by decide +kernel
private theorem dp_check_41 : packedNumerator 41 = 17481772759 := by decide +kernel
private theorem dp_check_42 : packedNumerator 42 = 24842848124 := by decide +kernel
private theorem dp_check_43 : packedNumerator 43 = 35128021889 := by decide +kernel
private theorem dp_check_44 : packedNumerator 44 = 49432870434 := by decide +kernel
private theorem dp_check_45 : packedNumerator 45 = 69240478396 := by decide +kernel
private theorem dp_check_46 : packedNumerator 46 = 96551160620 := by decide +kernel
private theorem dp_check_47 : packedNumerator 47 = 134053464713 := by decide +kernel
private theorem dp_check_48 : packedNumerator 48 = 185349014648 := by decide +kernel
private theorem dp_check_49 : packedNumerator 49 = 255247432582 := by decide +kernel
private theorem dp_check_50 : packedNumerator 50 = 350152293754 := by decide +kernel
private theorem dp_check_51 : packedNumerator 51 = 478565113621 := by decide +kernel
private theorem dp_check_52 : packedNumerator 52 = 651742099648 := by decide +kernel
private theorem dp_check_53 : packedNumerator 53 = 884548280404 := by decide +kernel
private theorem dp_check_54 : packedNumerator 54 = 1196566230790 := by decide +kernel
private theorem dp_check_55 : packedNumerator 55 = 1613532674864 := by decide +kernel
private theorem dp_check_56 : packedNumerator 56 = 2169196687510 := by decide +kernel
private theorem dp_check_57 : packedNumerator 57 = 2907719191835 := by decide +kernel
private theorem dp_check_58 : packedNumerator 58 = 3886766417536 := by decide +kernel
private theorem dp_check_59 : packedNumerator 59 = 5181491774991 := by decide +kernel
private theorem dp_check_60 : packedNumerator 60 = 6889653503547 := by decide +kernel
private theorem dp_check_61 : packedNumerator 61 = 9138182341056 := by decide +kernel
private theorem dp_check_62 : packedNumerator 62 = 12091597925202 := by decide +kernel
private theorem dp_check_63 : packedNumerator 63 = 15962779158787 := by decide +kernel
private theorem dp_check_64 : packedNumerator 64 = 21026727942024 := by decide +kernel
private theorem dp_check_65 : packedNumerator 65 = 27638134458930 := by decide +kernel
private theorem dp_check_66 : packedNumerator 66 = 36253764263228 := by decide +kernel
private theorem dp_check_67 : packedNumerator 67 = 47460953499961 := by decide +kernel
private theorem dp_check_68 : packedNumerator 68 = 62013832065949 := by decide +kernel
private theorem dp_check_69 : packedNumerator 69 = 80879311883265 := by decide +kernel
private theorem dp_check_70 : packedNumerator 70 = 105295399178302 := by decide +kernel
private theorem dp_check_71 : packedNumerator 71 = 136845040974588 := by decide +kernel
private theorem dp_check_72 : packedNumerator 72 = 177549528062396 := by decide +kernel
private theorem dp_check_73 : packedNumerator 73 = 229986487856307 := by decide +kernel
private theorem dp_check_74 : packedNumerator 74 = 297438757959386 := by decide +kernel
private theorem dp_check_75 : packedNumerator 75 = 384081992838479 := by decide +kernel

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
      (1 : ℚ) / 2 ^ 128 := by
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
          let f (z : (T → (Fin 7 → LeafWord) × LeafWord5) × ((Fin 7 → Fin 7640) × Fin 3150)) :=
            indic (coversTape (hitSet (· = c.2.1) owner) c.2.2.1 c.2.2.2 ((restrictTape T).symm z))
          calc
            _ = avg (fun z : (Fin n → (Fin 7 → LeafWord) × LeafWord5) × ((Fin 7 → Fin 7640) × Fin 3150) =>
                f ((fun i => z.1 i), z.2)) :=
              avg_equiv (restrictTape (Fin n)) _
            _ = avg f := by
              rw [avg_prod (fun z : (Fin n → (Fin 7 → LeafWord) × LeafWord5) × ((Fin 7 → Fin 7640) × Fin 3150) =>
                f ((fun i => z.1 i), z.2))]
              exact (avg_restrict T (fun (a : T → (Fin 7 → LeafWord) × LeafWord5) =>
                avg (fun b => f (a,b)))).trans (avg_prod f).symm
            _ = _ := (avg_equiv (restrictTape T) f).symm
        _ = _ := by
          have h := avg_hit_count_eq (ι := Fin n) c.1 (by simp only [Fintype.card_fin]; decide) treeUpper
          simpa only [Fintype.card_fin, treeRate] using h

private theorem avg_coverage_lifetime (ht : tablesCorrect) (n : Nat) (hn : n ≤ signatures) :
    acceptRate * avg (fun p : (Fin n → HMsgDecoded) × HMsgDecoded =>
        indic (bgsCovered (List.ofFn p.1) p.2)) ≤ 1 / 2 ^ 128 := by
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
        pure (hist, x)] ≤ ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  rw [avg_acceptance]
  have h := avg_coverage_lifetime tables_valid n hn
  calc
    _ ≤ ENNReal.ofReal ((1 / 2 ^ 128 : ℚ) : ℝ) :=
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
        pure (hist, x)] ≤ ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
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
