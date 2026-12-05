import ShrincsGolf
import ShrincsGolfCandidate.R2a.BgsCode
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# R2a BGS-CC coverage predicates (definitions of the V3 occupancy module; the R2a certificate is separate)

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

namespace ShrincsGolfCandidate.R2a.BgsOccupancy

open ShrincsGolf OracleComp OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.R2a.BgsCode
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
  change d.treeIdx.val < 448 * 2 ^ 28 at ht
  have h0 : treeTop d < 448 := by unfold treeTop; omega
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
  change d.treeIdx.val < 448 * 2 ^ 28 at ht
  have h0 : treeTop d < 448 := by unfold treeTop; omega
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
      a % 2 ^ 32 < BGS_DELTA ∧ a / 2 ^ 32 % 512 < 448 ∧ c < BGS_N6_4 ∧ e < BGS_N6_3_N5 := by
    simp only [hmsgAccept, Bool.and_eq_true, decide_eq_true_eq, a, c, e]
    tauto
  have htree (h : a / 2 ^ 32 % 512 < 448) :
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

  have htr (h : a / 2 ^ 32 % 512 < 448) :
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
    have htlt : a / 2 ^ 32 % 512 < 448 := by
      rw [ht]
      have ht' := d.treeIdx.isLt
      change d.treeIdx.val < 448 * 2 ^ 28 at ht'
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

end ShrincsGolfCandidate.R2a.BgsOccupancy
