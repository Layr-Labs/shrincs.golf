import ShrincsGolfCandidate.W3.Sec.BlindReduction
import ShrincsGolfCandidate.W3.Spec.Scheme

/-!
# Concrete Wave 3 (`B2`) Security Model & Selective-Disclosure Exposed Game (`SpecModel`)

Binds `BlindReduction` directly to the frozen Wave 3 specification (`W3/Spec/Scheme.lean`):
1. Exact bijective digest splitters `w3SplitHmsg` (word-aligned `pos || r0 || pv || 9×(h,idx) || r1..r3`)
   and `w3SplitDigestC`, plus `w3IdxAccept`, `cpAccept_eq_pow_and_idx`, and `distinctIdx_of_cpAccept`.
2. Finite circuit types (`W3WotsId`, `W3SecretPair`, `W3PublicSite`), topological parent graph
   (`w3Parents`, `w3ChildRoot`, `siteRank`), and query constructors (`w3QSecret`, `w3QSite`,
   `w3QDigestC`, `w3QHmsg`) with injectivity and domain-tag soundness.
3. Exact selective-disclosure wire plan (`w3SignBodyPlan`: 9 revealed CPORS chain nodes +
   `m ≤ 92` Octopus auth nodes + 5 HT layers) and `w3Config : BlindConfig`.
4. `sk`-independent `exposedGame : Adversary W3_SIZES → OracleComp W3Marked Bool` and
   macro expansion `w3Expand sk` with:
   - `startsWithKeygen_exposedGame`
   - `simulateQ_w3Expand_exposedGame` (`= specGameGivenSk sk adv`)
   - `w3Expand_min_cost` (proving `keygenCore sk` spends `≥ Q_KG = 325,631` hash calls!).
-/

namespace ShrincsGolfCandidate.W3.Sec.SpecModel

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Sec.FtsCoverage
open ShrincsGolfCandidate.W3.Sec.Occupancy
open ShrincsGolfCandidate.W3.Sec.Events
open ShrincsGolfCandidate.W3.Sec.BlindCore
open ShrincsGolfCandidate.W3.Sec.BlindScheme
open ShrincsGolfCandidate.W3.Sec.BlindReduction
set_option linter.constructorNameAsVariable false

/-! ### 1. Exact Wave 3 Digest Bijections (`H_msg`, `R`, `digestC`) -/

/-- Pack 132-bit randomizer `(rlo, rhi)` into a single `BitVec 132`. -/
def combine132 (rlo : Bytes 16) (rhi : BitVec 4) : BitVec 132 :=
  BitVec.cast (by decide) (leCat rlo rhi)

def rloOf132 (r : BitVec 132) : Bytes 16 := r.extractLsb' 0 128
def rhiOf132 (r : BitVec 132) : BitVec 4 := r.extractLsb' 128 4

@[simp] theorem rloOf132_combine132 (rlo : Bytes 16) (rhi : BitVec 4) :
    rloOf132 (combine132 rlo rhi) = rlo := by
  simp only [rloOf132, combine132, BitVec.extractLsb'_cast, extractLsb'_leCat_left]

@[simp] theorem rhiOf132_combine132 (rlo : Bytes 16) (rhi : BitVec 4) :
    rhiOf132 (combine132 rlo rhi) = rhi := by
  simp only [rhiOf132, combine132, BitVec.extractLsb'_cast, extractLsb'_leCat_right]

@[simp] theorem combine132_rlo_rhi (r : BitVec 132) :
    combine132 (rloOf132 r) (rhiOf132 r) = r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [combine132, rloOf132, rhiOf132, BitVec.getLsbD_cast, getLsbD_leCat,
    BitVec.getLsbD_extractLsb']
  by_cases h128 : i < 128
  · simp [h128]
  · have hsub : i - 128 < 4 := by omega
    have hadd : 128 + (i - 128) = i := by omega
    simp [h128, hsub, hadd]

theorem combine132_truncR (y : BitVec 256) :
    combine132 (truncR y).1 (truncR y).2 = y.extractLsb' 0 132 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [combine132, truncR, BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb']
  by_cases h128 : i < 128
  · simp [h128, hi]
  · have hsub : i - 128 < 4 := by omega
    have hadd : 128 + (i - 128) = i := by omega
    simp [h128, hi, hsub, hadd]

theorem rhcOf_rhcRhi_rhcCtr (rhc : Bytes 4) :
    rhcOf (rhcRhi rhc) (rhcCtr rhc).toNat = rhc := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rhcOf, rhcRhi, rhcCtr, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb']
  by_cases h4 : i < 4
  · simp [h4]
  · have hsub : i - 4 < 28 := by omega
    have hadd : 4 + (i - 4) = i := by omega
    simp [h4, hsub, hadd]

/-- Extract the 9 17-bit CPORS leaf indices from `H_msg` digest `y`. -/
def hmsgCporsIdx (y : BitVec 256) : CporsIdx :=
  fun j : Fin 9 => (hmsgField y j).extractLsb' 1 17

/-- Extract the 9 1-bit CPORS chain heights (`h_j = f_j & 1`) from `H_msg` digest `y`. -/
def hmsgCporsH (y : BitVec 256) : CporsH :=
  fun j : Fin 9 => (hmsgField y j).getLsbD 0

/-- Pack `(idx_j, h_j)` back into the 18-bit field `f_j = (idx_j << 1) | h_j`. -/
def packField18 (idx : BitVec 17) (h : Bool) : BitVec 18 :=
  BitVec.cast (by decide) (leCat (BitVec.ofBool h) idx)

theorem packField18_toNat (idx : BitVec 17) (h : Bool) :
    (packField18 idx h).toNat = idx.toNat * 2 + (if h then 1 else 0) := by
  have heq : packField18 idx h = BitVec.ofNat 18 (idx.toNat * 2 + (if h then 1 else 0)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [packField18, BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_ofNat]
    by_cases h0 : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      cases h <;> simp [BitVec.ofBool]
    · have hi_eq : i = (i - 1) + 1 := by omega
      have hdiv : (idx.toNat * 2 + (if h then 1 else 0)) / 2 ^ i = idx.toNat / 2 ^ (i - 1) := by
        conv_lhs => rw [hi_eq, pow_succ', ← Nat.div_div_eq_div_mul]
        have hstep : (idx.toNat * 2 + (if h then 1 else 0)) / 2 = idx.toNat := by
          cases h <;> (simp; try omega)
        rw [hstep]
      simp only [h0, ↓reduceIte, hi, decide_true, Bool.true_and, BitVec.getLsbD, Nat.testBit,
        Nat.shiftRight_eq_div_pow, hdiv]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := idx.isLt
  cases h <;> simp <;> omega

theorem hmsgField_eq_pack (y : BitVec 256) (j : Fin 9) :
    hmsgField y j = packField18 (hmsgCporsIdx y j) (hmsgCporsH y j) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [packField18, hmsgCporsIdx, hmsgCporsH, BitVec.getLsbD_cast, getLsbD_leCat,
    BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0
    cases h : (hmsgField y j).getLsbD 0 <;> simp [BitVec.ofBool]
  · have hsub : i - 1 < 17 := by omega
    have hadd : 1 + (i - 1) = i := by omega
    simp [h0, hsub, hadd]

theorem hmsgField_toNat_eq (y : BitVec 256) (j : Fin 9) :
    (hmsgField y j).toNat =
      (hmsgCporsIdx y j).toNat * 2 + (if hmsgCporsH y j then 1 else 0) := by
  rw [hmsgField_eq_pack, packField18_toNat]

/-- Exact bijective `H_msg` field splitter matching `W3/Spec/Cpors.lean`:
`pos = d[0,43)`, `r0 = d[43,48)`, `pv = d[48,64)`,
words 1..3 = `3 × 18`-bit fields `f_j = (idx_j << 1) | h_j` + `10` unused bits each. -/
def w3SplitHmsg : BitVec 256 ≃ Pos × BitVec 16 × CporsIdx × CporsH × BitVec 35 where
  toFun y :=
    let r0 : BitVec 5 := y.extractLsb' 43 5
    let r1 : BitVec 10 := y.extractLsb' 118 10
    let r2 : BitVec 10 := y.extractLsb' 182 10
    let r3 : BitVec 10 := y.extractLsb' 246 10
    let rest : BitVec 35 := BitVec.cast (by decide) (leCat r0 (leCat r1 (leCat r2 r3)))
    (hmsgPos y, powVal y, hmsgCporsIdx y, hmsgCporsH y, rest)
  invFun := fun (pos, pv, idxs, hs, rest) =>
    let r0 : BitVec 5 := rest.extractLsb' 0 5
    let r1 : BitVec 10 := rest.extractLsb' 5 10
    let r2 : BitVec 10 := rest.extractLsb' 15 10
    let r3 : BitVec 10 := rest.extractLsb' 25 10
    let w0 : BitVec 64 := BitVec.cast (by decide) (leCat pos (leCat r0 pv))
    let w1 : BitVec 64 := BitVec.cast (by decide)
      (leCat (leCatVec (fun t : Fin 3 => packField18 (idxs ⟨t.val, by omega⟩) (hs ⟨t.val, by omega⟩))) r1)
    let w2 : BitVec 64 := BitVec.cast (by decide)
      (leCat (leCatVec (fun t : Fin 3 => packField18 (idxs ⟨t.val + 3, by omega⟩) (hs ⟨t.val + 3, by omega⟩))) r2)
    let w3 : BitVec 64 := BitVec.cast (by decide)
      (leCat (leCatVec (fun t : Fin 3 => packField18 (idxs ⟨t.val + 6, by omega⟩) (hs ⟨t.val + 6, by omega⟩))) r3)
    BitVec.cast (by decide) (leCat (leCat w0 w1) (leCat w2 w3))
  left_inv y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi256
    have hpack : ∀ j : Fin 9, packField18 (hmsgCporsIdx y j) (hmsgCporsH y j) = hmsgField y j :=
      fun j => (hmsgField_eq_pack y j).symm
    simp only [hpack, BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb',
      hmsgPos, powVal, hmsgField, fieldOff]
    by_cases h128 : i < 128
    · by_cases h64 : i < 64
      · by_cases h43 : i < 43
        · simp [h128, h64, h43]
        · by_cases h48 : i - 43 < 5
          · have hadd : 43 + (i - 43) = i := by omega
            simp [h128, h64, h43, h48, hadd]
          · have hlt16 : i - 43 - 5 < 16 := by omega
            have hadd : 48 + (i - 43 - 5) = i := by omega
            simp [h128, h64, h43, h48, hlt16, hadd]
      · by_cases h54 : i - 64 < 3 * 18
        · have ht : (i - 64) / 18 < 3 := by omega
          have hdiv3 : (i - 64) / 18 / 3 = 0 := Nat.div_eq_of_lt ht
          have hmod3 : (i - 64) / 18 % 3 = (i - 64) / 18 := Nat.mod_eq_of_lt ht
          have hmod18 : (i - 64) % 18 < 18 := by omega
          have hadd : 64 * (1 + 0) + 18 * ((i - 64) / 18) + (i - 64) % 18 = i := by omega
          simp only [h128, ↓reduceIte, h64, h54, getLsbD_leCatVec, dite_true,
            BitVec.getLsbD_extractLsb', hdiv3, hmod3, hmod18, decide_true, Bool.true_and, hadd]
        · have hlt10 : i - 64 - 3 * 18 < 10 := by omega
          have hge5 : ¬ (5 + (i - 64 - 3 * 18) < 5) := by omega
          have hadd : 118 + (i - 64 - 54) = i := by omega
          simp [h128, h64, h54, hlt10, hge5, hadd]
    · by_cases h192 : i - 128 < 64
      · by_cases h54 : i - 128 < 3 * 18
        · have ht : (i - 128) / 18 < 3 := by omega
          have hdiv3 : ((i - 128) / 18 + 3) / 3 = 1 := by omega
          have hmod3 : ((i - 128) / 18 + 3) % 3 = (i - 128) / 18 := by omega
          have hmod18 : (i - 128) % 18 < 18 := by omega
          have hadd : 64 * (1 + 1) + 18 * ((i - 128) / 18) + (i - 128) % 18 = i := by omega
          simp only [h128, ↓reduceIte, h192, h54, getLsbD_leCatVec, dite_true,
            BitVec.getLsbD_extractLsb', hdiv3, hmod3, hmod18, decide_true, Bool.true_and, hadd]
        · have hlt10 : i - 128 - 3 * 18 < 10 := by omega
          have hge5 : ¬ (15 + (i - 128 - 3 * 18) < 5) := by omega
          have hge10 : ¬ (15 + (i - 128 - 3 * 18) - 5 < 10) := by omega
          have hlt10' : 15 + (i - 128 - 54) - 5 - 10 < 10 := by omega
          have hadd : 182 + (15 + (i - 128 - 54) - 5 - 10) = i := by omega
          simp [h128, h192, h54, hlt10, hge5, hge10, hlt10', hadd]
      · by_cases h54 : i - 128 - 64 < 3 * 18
        · have ht : (i - 128 - 64) / 18 < 3 := by omega
          have hdiv3 : ((i - 128 - 64) / 18 + 6) / 3 = 2 := by omega
          have hmod3 : ((i - 128 - 64) / 18 + 6) % 3 = (i - 128 - 64) / 18 := by omega
          have hmod18 : (i - 128 - 64) % 18 < 18 := by omega
          have hadd : 64 * (1 + 2) + 18 * ((i - 128 - 64) / 18) + (i - 128 - 64) % 18 = i := by omega
          simp only [h128, ↓reduceIte, h192, h54, getLsbD_leCatVec, dite_true,
            BitVec.getLsbD_extractLsb', hdiv3, hmod3, hmod18, decide_true, Bool.true_and, hadd]
        · have hlt10 : i - 128 - 64 - 3 * 18 < 10 := by omega
          have hge5 : ¬ (25 + (i - 128 - 64 - 3 * 18) < 5) := by omega
          have hge10a : ¬ (25 + (i - 128 - 64 - 3 * 18) - 5 < 10) := by omega
          have hge10b : ¬ (25 + (i - 128 - 64 - 3 * 18) - 5 - 10 < 10) := by omega
          have hlt10' : 25 + (i - 128 - 64 - 54) - 5 - 10 - 10 < 10 := by omega
          have hadd : 246 + (25 + (i - 128 - 64 - 54) - 5 - 10 - 10) = i := by omega
          simp [h128, h192, h54, hlt10, hge5, hge10a, hge10b, hlt10', hadd]
  right_inv := fun (pos, pv, idxs, hs, rest) => by
    have hf : ∀ j : Fin 9,
        hmsgField (BitVec.cast (by decide)
          (leCat (leCat
            (BitVec.cast (by decide) (leCat pos (leCat (rest.extractLsb' 0 5) pv)) : BitVec 64)
            (BitVec.cast (by decide) (leCat (leCatVec (fun t : Fin 3 => packField18 (idxs ⟨t.val, by omega⟩) (hs ⟨t.val, by omega⟩))) (rest.extractLsb' 5 10)) : BitVec 64))
            (leCat
            (BitVec.cast (by decide) (leCat (leCatVec (fun t : Fin 3 => packField18 (idxs ⟨t.val + 3, by omega⟩) (hs ⟨t.val + 3, by omega⟩))) (rest.extractLsb' 15 10)) : BitVec 64)
            (BitVec.cast (by decide) (leCat (leCatVec (fun t : Fin 3 => packField18 (idxs ⟨t.val + 6, by omega⟩) (hs ⟨t.val + 6, by omega⟩))) (rest.extractLsb' 25 10)) : BitVec 64)))) j =
          packField18 (idxs j) (hs j) := by
      intro j
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [hmsgField, fieldOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
        hi, decide_true, Bool.true_and]
      have hj := j.isLt
      by_cases h1 : j.val < 3
      · have hd : j.val / 3 = 0 := Nat.div_eq_of_lt h1
        have hm : j.val % 3 = j.val := Nat.mod_eq_of_lt h1
        have hlt128 : 64 * (1 + 0) + 18 * j.val + i < 128 := by omega
        have hge64 : ¬ (64 * (1 + 0) + 18 * j.val + i < 64) := by omega
        have hlt54 : 64 * (1 + 0) + 18 * j.val + i - 64 < 3 * 18 := by omega
        have hdiv18 : (64 * (1 + 0) + 18 * j.val + i - 64) / 18 = j.val := by omega
        have hmod18 : (64 * (1 + 0) + 18 * j.val + i - 64) % 18 = i := by omega
        simp only [hd, hm, hlt128, ↓reduceIte, hge64, hlt54, getLsbD_leCatVec, hdiv18, hmod18, dite_true]
      · by_cases h2 : j.val < 6
        · have hd : j.val / 3 = 1 := by omega
          have hm : j.val % 3 = j.val - 3 := by omega
          have hge128 : ¬ (64 * (1 + 1) + 18 * (j.val - 3) + i < 128) := by omega
          have hlt64 : 64 * (1 + 1) + 18 * (j.val - 3) + i - 128 < 64 := by omega
          have hlt54 : 64 * (1 + 1) + 18 * (j.val - 3) + i - 128 < 3 * 18 := by omega
          have hdiv18 : (64 * (1 + 1) + 18 * (j.val - 3) + i - 128) / 18 = j.val - 3 := by omega
          have hmod18 : (64 * (1 + 1) + 18 * (j.val - 3) + i - 128) % 18 = i := by omega
          have hadd3 : j.val - 3 + 3 = j.val := by omega
          simp only [hd, hm, hge128, ↓reduceIte, hlt64, hlt54, getLsbD_leCatVec, hdiv18, hmod18, dite_true, hadd3]
        · have hd : j.val / 3 = 2 := by omega
          have hm : j.val % 3 = j.val - 6 := by omega
          have hge128 : ¬ (64 * (1 + 2) + 18 * (j.val - 6) + i < 128) := by omega
          have hge64 : ¬ (64 * (1 + 2) + 18 * (j.val - 6) + i - 128 < 64) := by omega
          have hlt54 : 64 * (1 + 2) + 18 * (j.val - 6) + i - 128 - 64 < 3 * 18 := by omega
          have hdiv18 : (64 * (1 + 2) + 18 * (j.val - 6) + i - 128 - 64) / 18 = j.val - 6 := by omega
          have hmod18 : (64 * (1 + 2) + 18 * (j.val - 6) + i - 128 - 64) % 18 = i := by omega
          have hadd6 : j.val - 6 + 6 = j.val := by omega
          simp only [hd, hm, hge128, ↓reduceIte, hge64, hlt54, getLsbD_leCatVec, hdiv18, hmod18, dite_true, hadd6]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [hmsgPos, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
      have h64 : i < 64 := by omega
      have h128 : i < 128 := by omega
      simp [hi, h64, h128]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [powVal, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
      have h128 : 48 + i < 128 := by omega
      have h64 : 48 + i < 64 := by omega
      have hge43 : ¬ (48 + i < 43) := by omega
      have hge5 : ¬ (48 + i - 43 < 5) := by omega
      have hsub : 48 + i - 43 - 5 = i := by omega
      simp [hi, h128, h64, hge43, hge5, hsub]
    · funext j
      change (hmsgField _ j).extractLsb' 1 17 = idxs j
      rw [hf j]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [packField18, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
      have hge1 : ¬ (1 + i < 1) := by omega
      have hsub : 1 + i - 1 = i := by omega
      simp [hi, hge1, hsub]
    · funext j
      change (hmsgField _ j).getLsbD 0 = hs j
      rw [hf j]
      simp only [packField18, BitVec.getLsbD_cast, getLsbD_leCat]
      cases hs j <;> simp [BitVec.ofBool]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi35
      simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb']
      by_cases h5 : i < 5
      · have h128 : 43 + i < 128 := by omega
        have h64 : 43 + i < 64 := by omega
        have hge43 : ¬ (43 + i < 43) := by omega
        have hsub : 43 + i - 43 = i := by omega
        simp [h5, h128, h64, hge43, hsub]
      · by_cases h15 : i - 5 < 10
        · have h128 : 118 + (i - 5) < 128 := by omega
          have hge64 : ¬ (118 + (i - 5) < 64) := by omega
          have hge54 : ¬ (118 + (i - 5) - 64 < 3 * 18) := by omega
          have hlt10 : 118 + (i - 5) - 64 - 3 * 18 < 10 := by omega
          have hadd : 5 + (118 + (i - 5) - 64 - 3 * 18) = i := by omega
          simp [h5, h15, h128, hge64, hge54, hlt10, hadd]
        · by_cases h25 : i - 5 - 10 < 10
          · have hge128 : ¬ (182 + (i - 5 - 10) < 128) := by omega
            have hlt64 : 182 + (i - 5 - 10) - 128 < 64 := by omega
            have hge54 : ¬ (182 + (i - 5 - 10) - 128 < 3 * 18) := by omega
            have hlt10 : 182 + (i - 5 - 10) - 128 - 3 * 18 < 10 := by omega
            have hadd : 15 + (182 + (i - 5 - 10) - 128 - 3 * 18) = i := by omega
            simp [h5, h15, h25, hge128, hlt64, hge54, hlt10, hadd]
          · have h35 : i - 5 - 10 - 10 < 10 := by omega
            have hge128 : ¬ (246 + (i - 5 - 10 - 10) < 128) := by omega
            have hge64 : ¬ (246 + (i - 5 - 10 - 10) - 128 < 64) := by omega
            have hge54 : ¬ (246 + (i - 5 - 10 - 10) - 128 - 64 < 3 * 18) := by omega
            have hlt10 : 246 + (i - 5 - 10 - 10) - 128 - 64 - 3 * 18 < 10 := by omega
            have hadd : 25 + (246 + (i - 5 - 10 - 10) - 128 - 64 - 3 * 18) = i := by omega
            simp [h5, h15, h25, h35, hge128, hge64, hge54, hlt10, hadd]

/-- Sorted leaf indices computed purely from `idxs : CporsIdx` (independent of `pos, pv, h, rest`). -/
def cpSortedOfIdxs (idxs : CporsIdx) : List Nat :=
  (List.ofFn fun j : Fin 9 => (idxs j).toNat).insertionSort (· ≤ ·)

/-- Sorted 18-bit fields computed purely from `(idxs, hs)` (independent of `pos, pv, rest`). -/
def cpSortedOfFields (idxs : CporsIdx) (hs : CporsH) : List Nat :=
  (List.ofFn fun j : Fin 9 => (idxs j).toNat * 2 + (if hs j then 1 else 0)).insertionSort (· ≤ ·)

theorem cpSorted_eq_ofFields (d : BitVec 256) :
    cpSorted d = cpSortedOfFields (hmsgCporsIdx d) (hmsgCporsH d) := by
  unfold cpSorted cpSortedOfFields
  congr 1; congr 1; funext j
  exact hmsgField_toNat_eq d j

private theorem pairwise_le_map_div2 : ∀ {l : List Nat}, l.Pairwise (· ≤ ·) →
    (l.map (· / 2)).Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | _ :: _, List.Pairwise.cons h1 h2 =>
      List.Pairwise.cons (fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        exact Nat.div_le_div_right (h1 b hb)) (pairwise_le_map_div2 h2)

theorem cpIdxs_eq_sortedOfIdxs (d : BitVec 256) :
    cpIdxs d = cpSortedOfIdxs (hmsgCporsIdx d) := by
  unfold cpIdxs cpSortedOfIdxs CP_C
  have h1 : ((cpSorted d).map (· / 2)).Pairwise (· ≤ ·) :=
    pairwise_le_map_div2 (List.pairwise_insertionSort (· ≤ ·) _)
  have h2 : ((List.ofFn fun j : Fin 9 => (hmsgCporsIdx d j).toNat).insertionSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort (· ≤ ·) _
  have hperm1 : List.Perm ((cpSorted d).map (· / 2))
      ((List.ofFn fun j : Fin 9 => (hmsgField d j).toNat).map (· / 2)) :=
    (List.perm_insertionSort (· ≤ ·) _).map (· / 2)
  have hmap_eq : (List.ofFn fun j : Fin 9 => (hmsgField d j).toNat).map (· / 2) =
      List.ofFn fun j : Fin 9 => (hmsgCporsIdx d j).toNat := by
    rw [List.map_ofFn]
    congr 1; funext j
    simp only [Function.comp_def, hmsgField_toNat_eq]
    cases hmsgCporsH d j <;> (simp; try omega)
  have hperm : List.Perm ((cpSorted d).map (· / 2))
      ((List.ofFn fun j : Fin 9 => (hmsgCporsIdx d j).toNat).insertionSort (· ≤ ·)) :=
    hperm1.trans (hmap_eq ▸ (List.perm_insertionSort (· ≤ ·) _).symm)
  exact hperm.eq_of_pairwise (fun _ _ _ _ hle hge => Nat.le_antisymm hle hge) h1 h2

/-- Pure index-only acceptance predicate (depends ONLY on `CporsIdx`). -/
def w3IdxAccept (idxs : CporsIdx) : Bool :=
  ascStrict (cpSortedOfIdxs idxs) && decide (octSize (cpSortedOfIdxs idxs) ≤ CP_MMAX)

theorem w3IdxAccept_nonempty : ∃ s : CporsIdx, w3IdxAccept s = true := by
  let s : CporsIdx := fun j : Fin 9 => BitVec.ofNat 17 j.val
  refine ⟨s, ?_⟩
  have hsort : cpSortedOfIdxs s = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  have hasc : ascStrict [0, 1, 2, 3, 4, 5, 6, 7, 8] = true := by
    simp [ascStrict]
  have hs0 : octStep [0, 1, 2, 3, 4, 5, 6, 7, 8] = ([0, 1, 2, 3, 4], 1) := by simp [octStep]
  have hs1 : octStep [0, 1, 2, 3, 4] = ([0, 1, 2], 1) := by simp [octStep]
  have hs2 : octStep [0, 1, 2] = ([0, 1], 1) := by simp [octStep]
  have hs3 : octStep [0, 1] = ([0], 0) := by simp [octStep]
  have hs4 : octStep [0] = ([0], 1) := by simp [octStep]
  have hoct : octSize [0, 1, 2, 3, 4, 5, 6, 7, 8] = 16 := by
    change octSizeAux 17 [0, 1, 2, 3, 4, 5, 6, 7, 8] = 16
    simp only [octSizeAux, hs0, hs1, hs2, hs3, hs4]
  simp only [w3IdxAccept, hsort, hasc, hoct, CP_MMAX, Bool.true_and]
  decide

theorem cpAccept_eq_pow_and_idx (d : BitVec 256) :
    cpAccept d = (powOk (w3SplitHmsg d).2.1 && w3IdxAccept (w3SplitHmsg d).2.2.1) := by
  unfold cpAccept powGood powOk w3IdxAccept
  change (decide ((powVal d).toNat < Spec.POW_THRESH) && ascStrict (cpIdxs d) &&
      decide (octSize (cpIdxs d) ≤ CP_MMAX)) =
    (decide ((powVal d).toNat < FtsCoverage.POW_THRESH) &&
      (ascStrict (cpSortedOfIdxs (hmsgCporsIdx d)) &&
        decide (octSize (cpSortedOfIdxs (hmsgCporsIdx d)) ≤ CP_MMAX)))
  rw [cpIdxs_eq_sortedOfIdxs d, Bool.and_assoc]
  rfl

private theorem ascStrict_nodup : ∀ {l : List Nat}, ascStrict l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: rest, h => by
      simp only [ascStrict, Bool.and_eq_true, decide_eq_true_eq] at h
      have hnd := ascStrict_nodup h.2
      rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      have hgt : ∀ z ∈ y :: rest, x < z := by
        have hstep : ∀ {a : Nat} {t : List Nat}, ascStrict (a :: t) = true → ∀ z ∈ t, a < z := by
          intro a t
          induction t generalizing a with
          | nil => intro _ _ hz; simp at hz
          | cons b bs ih =>
              intro ha z hz
              simp only [ascStrict, Bool.and_eq_true, decide_eq_true_eq] at ha
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact ha.1
              · exact Nat.lt_trans ha.1 (ih ha.2 z hz')
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact h.1
        · exact Nat.lt_trans h.1 (hstep h.2 z hz')
      intro hx
      exact Nat.lt_irrefl x (hgt x hx)

theorem distinctIdx_of_ascStrict {idxs : CporsIdx} (h : ascStrict (cpSortedOfIdxs idxs) = true) :
    distinctIdx idxs := by
  have hnd : (List.ofFn fun j : Fin 9 => (idxs j).toNat).Nodup :=
    ((List.perm_insertionSort (· ≤ ·) _).nodup_iff).mp (ascStrict_nodup h)
  intro i j heq
  have hget : (List.ofFn fun k : Fin 9 => (idxs k).toNat)[i.val]'(by simp) =
      (List.ofFn fun k : Fin 9 => (idxs k).toNat)[j.val]'(by simp) := by
    rw [List.getElem_ofFn, List.getElem_ofFn, heq]
  have hval := (List.nodup_iff_injective_getElem.mp hnd) hget
  exact Fin.ext (Fin.mk.inj hval)

theorem distinctIdx_of_cpAccept {d : BitVec 256} (h : cpAccept d = true) :
    distinctIdx (hmsgCporsIdx d) := by
  rw [cpAccept_eq_pow_and_idx] at h
  simp only [Bool.and_eq_true, w3IdxAccept] at h
  exact distinctIdx_of_ascStrict h.2.1

/-- Exact bijective `digestC` field splitter matching `W3/Spec/WotsC.lean` (identical to Wave 2). -/
def w3SplitDigestC : BitVec 256 ≃ BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128 where
  toFun y :=
    let b0 : BitVec 8 := BitVec.cast (by decide) (leCat (wotsB0Lo y) (wotsB0Hi y))
    let d : Fin 20 → BitVec 6 := wotsDigit y
    let hi : BitVec 128 := y.extractLsb' 128 128
    (b0, d, hi)
  invFun := fun (b0, d, hi) =>
    let b0lo : BitVec 4 := b0.extractLsb' 0 4
    let b0hi : BitVec 4 := b0.extractLsb' 4 4
    let w0 : BitVec 64 := leCat (leCatVec (fun j : Fin 10 => d ⟨j.val, by omega⟩)) b0lo
    let w1 : BitVec 64 := leCat (leCatVec (fun j : Fin 10 => d ⟨j.val + 10, by omega⟩)) b0hi
    BitVec.cast (by decide) (leCat (leCat w0 w1) hi)
  left_inv y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi256
    simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb',
      wotsB0Lo, wotsB0Hi, wotsDigit]
    by_cases h128 : i < 128
    · by_cases h64 : i < 64
      · by_cases h60 : i < 10 * 6
        · have hj : i / 6 < 10 := by omega
          have hm : i % 6 < 6 := by omega
          have hadd : 6 * (i / 6) + i % 6 = i := by omega
          simp only [h128, ↓reduceIte, h64, h60, getLsbD_leCatVec, dite_true,
            hj, BitVec.getLsbD_extractLsb', hm, decide_true, Bool.true_and, hadd]
        · have hlt4 : i - 10 * 6 < 4 := by omega
          have hadd : 60 + (i - 10 * 6) = i := by omega
          simp [h128, h64, h60, hlt4, hadd]
      · by_cases h60 : i - 64 < 10 * 6
        · have hj : ¬ ((i - 64) / 6 + 10 < 10) := by omega
          have hm : (i - 64) % 6 < 6 := by omega
          have hsub : (i - 64) / 6 + 10 - 10 = (i - 64) / 6 := by omega
          have hadd : 64 + 6 * ((i - 64) / 6) + (i - 64) % 6 = i := by omega
          simp only [h128, ↓reduceIte, h64, h60, getLsbD_leCatVec, dite_true,
            hj, hsub, BitVec.getLsbD_extractLsb', hm, decide_true, Bool.true_and, hadd]
        · have hlt4 : i - 64 - 10 * 6 < 4 := by omega
          have hge4 : ¬ (4 + (i - 64 - 10 * 6) < 4) := by omega
          have hadd : 124 + (i - 64 - 60) = i := by omega
          simp [h128, h64, h60, hlt4, hge4, hadd]
    · have hlt128 : i - 128 < 128 := by omega
      have hadd : 128 + (i - 128) = i := by omega
      simp [h128, hlt128, hadd]
  right_inv := fun (b0, d, hi) => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi8
      simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb', wotsB0Lo, wotsB0Hi]
      by_cases h4 : i < 4
      · have h60 : ¬ (60 + i < 10 * 6) := by omega
        have h64 : 60 + i < 64 := by omega
        have h128 : 60 + i < 128 := by omega
        have hsub : 60 + i - 10 * 6 = i := by omega
        simp [h4, h60, h64, h128, hsub]
      · have hlt4 : i - 4 < 4 := by omega
        have h128 : 124 + (i - 4) < 128 := by omega
        have hge64 : ¬ (124 + (i - 4) < 64) := by omega
        have hge60 : ¬ (124 + (i - 4) - 64 < 10 * 6) := by omega
        have hlt4' : 124 + (i - 4) - 64 - 10 * 6 < 4 := by omega
        have hadd : 4 + (124 + (i - 4) - 64 - 10 * 6) = i := by omega
        simp [h4, hlt4, h128, hge64, hge60, hlt4', hadd]
    · funext j
      apply BitVec.eq_of_getLsbD_eq; intro i hi6
      simp only [wotsDigit]
      by_cases hj : j.val < 10
      · simp only [hj, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
        have h60 : 6 * j.val + i < 10 * 6 := by omega
        have h64 : 6 * j.val + i < 64 := by omega
        have h128 : 6 * j.val + i < 128 := by omega
        have hd : (6 * j.val + i) / 6 = j.val := by omega
        have hm : (6 * j.val + i) % 6 = i := by omega
        simp only [hi6, decide_true, Bool.true_and, h128, ↓reduceIte, h64, h60, getLsbD_leCatVec, hd, hm, dite_true]
      · simp only [hj, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
        have hlt20 := j.isLt
        have h128 : 64 + 6 * (j.val - 10) + i < 128 := by omega
        have hge64 : ¬ (64 + 6 * (j.val - 10) + i < 64) := by omega
        have h60 : 64 + 6 * (j.val - 10) + i - 64 < 10 * 6 := by omega
        have hd : (64 + 6 * (j.val - 10) + i - 64) / 6 = j.val - 10 := by omega
        have hm : (64 + 6 * (j.val - 10) + i - 64) % 6 = i := by omega
        have hadd : j.val - 10 + 10 = j.val := by omega
        simp only [hi6, decide_true, Bool.true_and, h128, ↓reduceIte, hge64, h60, getLsbD_leCatVec, hd, hm, dite_true, hadd]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi128
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
      have hge128 : ¬ (128 + i < 128) := by omega
      have hsub : 128 + i - 128 = i := by omega
      simp [hi128, hge128, hsub]

theorem w3SplitDigestC_b0_zero (y : BitVec 256) :
    (w3SplitDigestC y).1 = 0#8 ↔ wotsB0Zero y = true := by
  change BitVec.cast (by decide) (leCat (wotsB0Lo y) (wotsB0Hi y)) = (0#8 : BitVec 8) ↔ _
  simp only [wotsB0Zero, Bool.and_eq_true, beq_iff_eq]
  have h0 : (0#8 : BitVec 8) = BitVec.cast (by decide) (leCat (0#4 : BitVec 4) (0#4 : BitVec 4)) := by
    decide
  rw [h0, bitVec_cast_inj, leCat_inj]

theorem w3SplitDigestC_sum_eq (y : BitVec 256) :
    wotsDigitSum y = ∑ j : Fin 20, ((w3SplitDigestC y).2.1 j).toNat := by
  have hfold : ∀ (l : List (Fin 20)) (init : Nat),
      l.foldl (fun acc j => acc + (wotsDigit y j).toNat) init =
        init + (l.map fun j => (wotsDigit y j).toNat).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        omega
  unfold wotsDigitSum
  rw [hfold, Nat.zero_add]
  change ((List.finRange 20).map fun j => ((w3SplitDigestC y).2.1 j).toNat).sum =
    ∑ j : Fin 20, ((w3SplitDigestC y).2.1 j).toNat
  rw [Fin.sum_univ_def]

/-! ### 2. Concrete Finite Circuit Types & Topological Parent Graph -/

abbrev W3TreeIdx (l : Fin 5) := Fin (2 ^ layerTreeBits l)
abbrev W3LeafIdx (l : Fin 5) := Fin (2 ^ layerHeight l)
abbrev W3WotsId := (l : Fin 5) × W3TreeIdx l × W3LeafIdx l

inductive W3SecretPair where
  | wots (wid : W3WotsId) (pairIdx : Fin 10)
  | cpors (pos : BitVec 43) (pairIdx : Fin 65536)
  deriving DecidableEq

inductive W3PublicSite where
  | cpChain (pos : BitVec 43) (leafIdx : Fin 131072) (step : Fin 2)
  | cpNode (pos : BitVec 43) (lvl : Fin 17) (nodeIdx : Fin (2 ^ (16 - lvl.val)))
  | chain (wid : W3WotsId) (chainIdx : Fin 20) (step : Fin 63)
  | wotsPk (wid : W3WotsId)
  | xmssNode (l : Fin 5) (treeIdx : W3TreeIdx l) (lvl : Fin (layerHeight l))
      (nodeIdx : Fin (2 ^ (layerHeight l - 1 - lvl.val)))
  deriving DecidableEq

abbrev W3Source := (W3SecretPair × Bool) ⊕ W3PublicSite

private def w3SecretPairEquiv :
    W3SecretPair ≃ (W3WotsId × Fin 10) ⊕ (BitVec 43 × Fin 65536) where
  toFun
    | .wots wid pr => .inl (wid, pr)
    | .cpors pos pr => .inr (pos, pr)
  invFun
    | .inl (wid, pr) => .wots wid pr
    | .inr (pos, pr) => .cpors pos pr
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance : Fintype W3SecretPair := Fintype.ofEquiv _ w3SecretPairEquiv.symm

private def w3PublicSiteEquiv :
    W3PublicSite ≃
      ((BitVec 43 × Fin 131072 × Fin 2) ⊕
       (BitVec 43 × (lvl : Fin 17) × Fin (2 ^ (16 - lvl.val)))) ⊕
      ((W3WotsId × Fin 20 × Fin 63) ⊕
       (W3WotsId ⊕
        ((l : Fin 5) × W3TreeIdx l × (lvl : Fin (layerHeight l)) ×
          Fin (2 ^ (layerHeight l - 1 - lvl.val))))) where
  toFun
    | .cpChain pos lf st => .inl (.inl (pos, lf, st))
    | .cpNode pos lvl idx => .inl (.inr (pos, ⟨lvl, idx⟩))
    | .chain wid ch st => .inr (.inl (wid, ch, st))
    | .wotsPk wid => .inr (.inr (.inl wid))
    | .xmssNode l tr lvl idx => .inr (.inr (.inr ⟨l, tr, lvl, idx⟩))
  invFun
    | .inl (.inl (pos, lf, st)) => .cpChain pos lf st
    | .inl (.inr (pos, ⟨lvl, idx⟩)) => .cpNode pos lvl idx
    | .inr (.inl (wid, ch, st)) => .chain wid ch st
    | .inr (.inr (.inl wid)) => .wotsPk wid
    | .inr (.inr (.inr ⟨l, tr, lvl, idx⟩)) => .xmssNode l tr lvl idx
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (⟨_, _, _⟩ | ⟨_, ⟨_, _⟩⟩) | (⟨_, _, _⟩ | (_ | ⟨_, _, _, _⟩)) <;> rfl

instance : Fintype W3PublicSite := Fintype.ofEquiv _ w3PublicSiteEquiv.symm

def w3PosOfWots0 (tr : W3TreeIdx ⟨0, by omega⟩) (lf : W3LeafIdx ⟨0, by omega⟩) : BitVec 43 :=
  BitVec.ofNat 43 (tr.val * 2 ^ 9 + lf.val)

def w3ChildTreeIdx (l : Fin 4) (tr : W3TreeIdx l.succ) (lf : W3LeafIdx l.succ) :
    W3TreeIdx l.castSucc :=
  ⟨tr.val * 2 ^ layerHeight l.succ + lf.val, by
    fin_cases l
    · have h1 := tr.isLt; have h2 := lf.isLt
      change tr.val < 2 ^ 25 at h1; change lf.val < 2 ^ 9 at h2
      change tr.val * 2 ^ 9 + lf.val < 2 ^ 34; omega
    · have h1 := tr.isLt; have h2 := lf.isLt
      change tr.val < 2 ^ 16 at h1; change lf.val < 2 ^ 9 at h2
      change tr.val * 2 ^ 9 + lf.val < 2 ^ 25; omega
    · have h1 := tr.isLt; have h2 := lf.isLt
      change tr.val < 2 ^ 8 at h1; change lf.val < 2 ^ 8 at h2
      change tr.val * 2 ^ 8 + lf.val < 2 ^ 16; omega
    · have h1 := tr.isLt; have h2 := lf.isLt
      change tr.val < 2 ^ 0 at h1; change lf.val < 2 ^ 8 at h2
      change tr.val * 2 ^ 8 + lf.val < 2 ^ 8; omega⟩

theorem w3PosOfWots0_pos (pos : BitVec 43) :
    w3PosOfWots0
      ⟨layerTreeIdx pos ⟨0, by omega⟩, layerTreeIdx_lt pos ⟨0, by omega⟩⟩
      ⟨layerLeafIdx pos ⟨0, by omega⟩, layerLeafIdx_lt pos ⟨0, by omega⟩⟩ = pos := by
  apply BitVec.eq_of_toNat_eq
  simp only [w3PosOfWots0, BitVec.toNat_ofNat, layerTreeIdx, layerLeafIdx, layerPos, layerPosShift,
    layerHeight, Nat.pow_zero, Nat.div_one]
  have hdiv : pos.toNat / 2 ^ 9 * 2 ^ 9 + pos.toNat % 2 ^ 9 = pos.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod pos.toNat (2 ^ 9)
  rw [hdiv, Nat.mod_eq_of_lt pos.isLt]

theorem w3ChildTreeIdx_pos (pos : BitVec 43) (l : Fin 4) :
    (w3ChildTreeIdx l
      ⟨layerTreeIdx pos l.succ, layerTreeIdx_lt pos l.succ⟩
      ⟨layerLeafIdx pos l.succ, layerLeafIdx_lt pos l.succ⟩).val =
      layerTreeIdx pos l.castSucc := by
  dsimp only [w3ChildTreeIdx]
  have h1 : layerTreeIdx pos l.succ * 2 ^ layerHeight l.succ + layerLeafIdx pos l.succ =
      layerPos pos l.succ := by
    simp only [layerTreeIdx, layerLeafIdx]
    rw [Nat.mul_comm]; exact Nat.div_add_mod (layerPos pos l.succ) (2 ^ layerHeight l.succ)
  rw [h1]
  fin_cases l <;>
    simp only [layerPos, layerTreeIdx, layerPosShift, layerHeight, Nat.div_div_eq_div_mul] <;>
    rfl

def w3Parents : W3PublicSite → List W3Source
  | .cpChain pos lf st =>
      if h0 : st.val = 0 then
        [.inl (.cpors pos ⟨lf.val / 2, by omega⟩, lf.val % 2 == 1)]
      else
        [.inr (.cpChain pos lf ⟨0, by decide⟩)]
  | .cpNode pos lvl idx =>
      if h0 : lvl.val = 0 then
        have hidx : idx.val < 2 ^ 16 :=
          lt_of_lt_of_eq idx.isLt (by rw [h0, Nat.sub_zero])
        have hL : 2 * idx.val < 131072 := by omega
        have hR : 2 * idx.val + 1 < 131072 := by omega
        [.inr (.cpChain pos ⟨2 * idx.val, hL⟩ ⟨1, by decide⟩),
         .inr (.cpChain pos ⟨2 * idx.val + 1, hR⟩ ⟨1, by decide⟩)]
      else
        let plvl : Fin 17 := ⟨lvl.val - 1, by omega⟩
        have hpow : 2 ^ (16 - plvl.val) = 2 * 2 ^ (16 - lvl.val) := by
          dsimp [plvl]
          rw [show 16 - (lvl.val - 1) = (16 - lvl.val) + 1 by omega, pow_succ, Nat.mul_comm]
        have hL : 2 * idx.val < 2 ^ (16 - plvl.val) := by rw [hpow]; have := idx.isLt; omega
        have hR : 2 * idx.val + 1 < 2 ^ (16 - plvl.val) := by rw [hpow]; have := idx.isLt; omega
        [.inr (.cpNode pos plvl ⟨2 * idx.val, hL⟩),
         .inr (.cpNode pos plvl ⟨2 * idx.val + 1, hR⟩)]
  | .chain wid ch st =>
      if h0 : st.val = 0 then
        [.inl (.wots wid ⟨ch.val / 2, by omega⟩, ch.val % 2 == 1)]
      else
        [.inr (.chain wid ch ⟨st.val - 1, by omega⟩)]
  | .wotsPk wid =>
      (List.finRange 20).map fun ch => .inr (.chain wid ch ⟨62, by decide⟩)
  | .xmssNode l tr lvl idx =>
      if h0 : lvl.val = 0 then
        have hpow : 2 ^ layerHeight l = 2 * 2 ^ (layerHeight l - 1 - lvl.val) := by
          have hpos : 1 ≤ layerHeight l := by fin_cases l <;> decide
          rw [h0, Nat.sub_zero, ← Nat.mul_comm _ 2, ← pow_succ, Nat.sub_add_cancel hpos]
        have hL : 2 * idx.val < 2 ^ layerHeight l := by rw [hpow]; have := idx.isLt; omega
        have hR : 2 * idx.val + 1 < 2 ^ layerHeight l := by rw [hpow]; have := idx.isLt; omega
        [.inr (.wotsPk ⟨l, tr, ⟨2 * idx.val, hL⟩⟩),
         .inr (.wotsPk ⟨l, tr, ⟨2 * idx.val + 1, hR⟩⟩)]
      else
        let plvl : Fin (layerHeight l) := ⟨lvl.val - 1, by omega⟩
        have hpow : 2 ^ (layerHeight l - 1 - plvl.val) = 2 * 2 ^ (layerHeight l - 1 - lvl.val) := by
          have hlt := lvl.isLt
          dsimp [plvl]
          rw [show layerHeight l - 1 - (lvl.val - 1) = (layerHeight l - 1 - lvl.val) + 1 by omega,
            pow_succ, Nat.mul_comm]
        have hL : 2 * idx.val < 2 ^ (layerHeight l - 1 - plvl.val) := by
          rw [hpow]; have := idx.isLt; omega
        have hR : 2 * idx.val + 1 < 2 ^ (layerHeight l - 1 - plvl.val) := by
          rw [hpow]; have := idx.isLt; omega
        [.inr (.xmssNode l tr plvl ⟨2 * idx.val, hL⟩),
         .inr (.xmssNode l tr plvl ⟨2 * idx.val + 1, hR⟩)]

private theorem layerHeight_pred_lt (m : Fin 4) :
    layerHeight m.castSucc - 1 < layerHeight m.castSucc := by
  fin_cases m <;> decide

/-- The honest child root signed by WOTS instance `wid`:
layer `0` signs the CPORS tree root (`cpNode pos 16 0`); layer `l + 1` signs layer `l`'s XMSS root. -/
def w3ChildRoot : W3WotsId → W3Source
  | ⟨⟨0, _⟩, tr, lf⟩ => .inr (.cpNode (w3PosOfWots0 tr lf) ⟨16, by decide⟩ ⟨0, by decide⟩)
  | ⟨⟨k + 1, hk⟩, tr, lf⟩ =>
      let l : Fin 4 := ⟨k, by omega⟩
      let ctr := w3ChildTreeIdx l tr lf
      have h0 : 0 < 2 ^ (layerHeight l.castSucc - 1 - (layerHeight l.castSucc - 1)) := by
        simp
      .inr (.xmssNode l.castSucc ctr ⟨layerHeight l.castSucc - 1, layerHeight_pred_lt l⟩ ⟨0, h0⟩)

def siteRank : W3PublicSite → Nat
  | .cpChain _ _ st => st.val
  | .cpNode _ lvl _ => 2 + lvl.val
  | .chain _ _ st => 20 + st.val
  | .wotsPk _ => 83
  | .xmssNode _ _ lvl _ => 84 + lvl.val

theorem siteRank_lt_of_parent {v u : W3PublicSite} (hu : Sum.inr u ∈ w3Parents v) :
    siteRank u < siteRank v := by
  cases v with
  | cpChain pos lf st =>
      dsimp only [w3Parents] at hu
      split_ifs at hu with h0
      · simp at hu
      · simp only [List.mem_singleton, Sum.inr.injEq] at hu
        subst hu; simp only [siteRank]; omega
  | cpNode pos lvl idx =>
      dsimp only [w3Parents] at hu
      split_ifs at hu with h0
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at hu
        rcases hu with rfl | rfl <;> simp [siteRank] <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at hu
        rcases hu with rfl | rfl <;> simp [siteRank] <;> omega
  | chain wid ch st =>
      dsimp only [w3Parents] at hu
      split_ifs at hu with h0
      · simp at hu
      · simp only [List.mem_singleton, Sum.inr.injEq] at hu
        subst hu; simp only [siteRank]; omega
  | wotsPk wid =>
      dsimp only [w3Parents] at hu
      simp only [List.mem_map, Sum.inr.injEq] at hu
      obtain ⟨_, _, rfl⟩ := hu; simp [siteRank]
  | xmssNode l tr lvl idx =>
      dsimp only [w3Parents] at hu
      split_ifs at hu with h0
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at hu
        rcases hu with rfl | rfl <;> simp [siteRank] <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at hu
        rcases hu with rfl | rfl <;> simp [siteRank] <;> omega

/-! ### 3. Concrete Query Constructors, Injectivity, and Domain Tagging -/

private theorem addr48_inj_lt {a b : Nat} (ha : a < 2 ^ 48) (hb : b < 2 ^ 48)
    (h : addr48 a = addr48 b) : a = b := by
  have h' := congrArg BitVec.toNat h
  simp only [addr48, BitVec.toNat_ofNat] at h'
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

private theorem addr16_inj_lt {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
    (h : addr16 a = addr16 b) : a = b := by
  have h' := congrArg BitVec.toNat h
  simp only [addr16, BitVec.toNat_ofNat] at h'
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

private theorem layerTreeBits_le_48 (l : Fin 5) : 2 ^ layerTreeBits l ≤ 2 ^ 48 := by
  fin_cases l <;> decide

private theorem layerHeight_le_16 (l : Fin 5) : 2 ^ layerHeight l ≤ 2 ^ 16 := by
  fin_cases l <;> decide

def w3QHmsg (ctr : BitVec 28) (m : Message) (r : BitVec 132) : Query :=
  qHmsg (rloOf132 r) (rhcOf (rhiOf132 r) ctr.toNat) m

theorem w3QHmsg_inj {c₁ c₂ : BitVec 28} {m₁ m₂ : Message} {r₁ r₂ : BitVec 132} :
    w3QHmsg c₁ m₁ r₁ = w3QHmsg c₂ m₂ r₂ ↔ c₁ = c₂ ∧ m₁ = m₂ ∧ r₁ = r₂ := by
  constructor
  · intro h
    obtain ⟨hrlo, hrhc, hm⟩ := qHmsg_inj.mp h
    have hrhi : rhiOf132 r₁ = rhiOf132 r₂ := by
      have := congrArg rhcRhi hrhc
      simpa only [rhcRhi_rhcOf] using this
    have hc : c₁ = c₂ := by
      have := congrArg rhcCtr hrhc
      simpa only [rhcCtr_rhcOf, BitVec.ofNat_toNat, BitVec.setWidth_eq] using this
    have hr : r₁ = r₂ := by
      rw [← combine132_rlo_rhi r₁, ← combine132_rlo_rhi r₂, hrlo, hrhi]
    exact ⟨hc, hm, hr⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

def w3QSecret (sk : SecretKey) : W3SecretPair → Query
  | .wots ⟨l, tr, lf⟩ pr =>
      qPrf2Wots (layerByte l) (addr48 tr.val) (addr16 lf.val) (addr16 pr.val) sk
  | .cpors pos pr =>
      qPrf2Cp (pos48 pos) (addr16 pr.val) sk

def w3QSite : W3PublicSite → List (Bytes 16) → Query
  | .cpChain pos lf st, xs =>
      qCpChain (pos48 pos) (addr16 lf.val) (addr16 (lf.val / 2 ^ 16)) (addr16 st.val)
        (xs.getD 0 0#128)
  | .cpNode pos lvl idx, xs =>
      qCpNode (pos48 pos) (addr16 (lvl.val + 1)) (addr16 idx.val)
        (xs.getD 0 0#128) (xs.getD 1 0#128)
  | .chain ⟨l, tr, lf⟩ ch st, xs =>
      qChain (layerByte l) (addr48 tr.val) (addr16 lf.val) (addr16 ch.val) (addr16 st.val)
        (xs.getD 0 0#128)
  | .wotsPk ⟨l, tr, lf⟩, xs =>
      qWotsPk (layerByte l) (addr48 tr.val) (addr16 lf.val) (fun j : Fin 20 => xs.getD j.val 0#128)
  | .xmssNode l tr lvl idx, xs =>
      qXmssNode (layerByte l) (addr48 tr.val) (addr16 (lvl.val + 1)) (addr16 idx.val)
        (xs.getD 0 0#128) (xs.getD 1 0#128)

def w3QDigestC (wid : W3WotsId) (msgRoot : Bytes 16) (ctr : Bytes 3) : Query :=
  qDigestC (layerByte wid.1) (addr48 wid.2.1.val) (addr16 wid.2.2.val) msgRoot ctr

def w3DomainOf (q : Query) : DomainTag :=
  let tag := queryTag q
  if tag == TAG_R || tag == TAG_PRF2_WOTS || tag == TAG_PRF2_CP then .skKeyed
  else if tag == TAG_HMSG then .hmsg
  else if tag == TAG_DIGESTC then .digestC
  else if tag == TAG_CHAIN || tag == TAG_WOTSPK || tag == TAG_XMSS_NODE ||
          tag == TAG_CP_CHAIN || tag == TAG_CP_NODE then .circuit
  else .other

@[simp] theorem w3DomainOf_qR (sk m) : w3DomainOf (qR sk m) = .skKeyed := by
  simp [w3DomainOf, TAG_R]

@[simp] theorem w3DomainOf_w3QHmsg (c m r) : w3DomainOf (w3QHmsg c m r) = .hmsg := by
  simp [w3QHmsg, w3DomainOf, TAG_HMSG, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_CP]

@[simp] theorem w3DomainOf_w3QSecret (sk sp) : w3DomainOf (w3QSecret sk sp) = .skKeyed := by
  cases sp with
  | wots wid pr => rcases wid with ⟨l, tr, lf⟩; simp [w3QSecret, w3DomainOf, TAG_PRF2_WOTS]
  | cpors pos pr => simp [w3QSecret, w3DomainOf, TAG_PRF2_CP]

@[simp] theorem w3DomainOf_w3QDigestC (wid m c) : w3DomainOf (w3QDigestC wid m c) = .digestC := by
  simp [w3QDigestC, w3DomainOf, TAG_DIGESTC, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_CP, TAG_HMSG]

@[simp] theorem w3DomainOf_w3QSite (v xs) : w3DomainOf (w3QSite v xs) = .circuit := by
  cases v with
  | cpChain _ _ _ =>
      simp [w3QSite, w3DomainOf, TAG_CP_CHAIN, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_CP, TAG_HMSG, TAG_DIGESTC]
  | cpNode _ _ _ =>
      simp [w3QSite, w3DomainOf, TAG_CP_NODE, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_CP, TAG_HMSG, TAG_DIGESTC]
  | chain wid _ _ =>
      rcases wid with ⟨l, tr, lf⟩
      simp [w3QSite, w3DomainOf, TAG_CHAIN, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_CP, TAG_HMSG, TAG_DIGESTC]
  | wotsPk wid =>
      rcases wid with ⟨l, tr, lf⟩
      simp [w3QSite, w3DomainOf, TAG_WOTSPK, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_CP, TAG_HMSG, TAG_DIGESTC]
  | xmssNode _ _ _ _ =>
      simp [w3QSite, w3DomainOf, TAG_XMSS_NODE, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_CP, TAG_HMSG, TAG_DIGESTC]

theorem w3QSecret_inj {sk₁ sk₂ : SecretKey} {sp₁ sp₂ : W3SecretPair} :
    w3QSecret sk₁ sp₁ = w3QSecret sk₂ sp₂ ↔ sk₁ = sk₂ ∧ sp₁ = sp₂ := by
  constructor
  · intro h
    cases sp₁ with
    | wots wid₁ pr₁ =>
        rcases wid₁ with ⟨l₁, tr₁, lf₁⟩
        cases sp₂ with
        | wots wid₂ pr₂ =>
            rcases wid₂ with ⟨l₂, tr₂, lf₂⟩
            simp only [w3QSecret, qPrf2Wots_inj] at h
            obtain ⟨hl, htr, hlf, hpr, hsk⟩ := h
            have hl' : l₁ = l₂ := layerByte_inj hl
            subst hl'
            have htr' : tr₁ = tr₂ := Fin.ext (addr48_inj_lt
              (lt_of_lt_of_le tr₁.isLt (layerTreeBits_le_48 l₁))
              (lt_of_lt_of_le tr₂.isLt (layerTreeBits_le_48 l₁)) htr)
            have hlf' : lf₁ = lf₂ := Fin.ext (addr16_inj_lt
              (lt_of_lt_of_le lf₁.isLt (layerHeight_le_16 l₁))
              (lt_of_lt_of_le lf₂.isLt (layerHeight_le_16 l₁)) hlf)
            have hpr' : pr₁ = pr₂ := Fin.ext (addr16_inj_lt (by omega) (by omega) hpr)
            subst htr'; subst hlf'; subst hpr'; subst hsk
            exact ⟨rfl, rfl⟩
        | cpors _ _ =>
            have htag := congrArg queryTag h
            simp [w3QSecret, TAG_PRF2_WOTS, TAG_PRF2_CP] at htag
    | cpors pos₁ pr₁ =>
        cases sp₂ with
        | wots wid₂ _ =>
            rcases wid₂ with ⟨l₂, tr₂, lf₂⟩
            have htag := congrArg queryTag h
            simp [w3QSecret, TAG_PRF2_WOTS, TAG_PRF2_CP] at htag
        | cpors pos₂ pr₂ =>
            simp only [w3QSecret, qPrf2Cp_inj] at h
            obtain ⟨hpos, hpr, hsk⟩ := h
            have hpos' : pos₁ = pos₂ := pos48_inj hpos
            have hpr' : pr₁ = pr₂ := Fin.ext (addr16_inj_lt (by omega) (by omega) hpr)
            subst hpos'; subst hpr'; subst hsk
            exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem w3QDigestC_inj {w₁ w₂ : W3WotsId} {m₁ m₂ : Bytes 16} {c₁ c₂ : Bytes 3} :
    w3QDigestC w₁ m₁ c₁ = w3QDigestC w₂ m₂ c₂ ↔ w₁ = w₂ ∧ m₁ = m₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    rcases w₁ with ⟨l₁, tr₁, lf₁⟩
    rcases w₂ with ⟨l₂, tr₂, lf₂⟩
    simp only [w3QDigestC, qDigestC_inj] at h
    obtain ⟨hl, htr, hlf, hm, hc⟩ := h
    have hl' : l₁ = l₂ := layerByte_inj hl
    subst hl'
    have htr' : tr₁ = tr₂ := Fin.ext (addr48_inj_lt
      (lt_of_lt_of_le tr₁.isLt (layerTreeBits_le_48 l₁))
      (lt_of_lt_of_le tr₂.isLt (layerTreeBits_le_48 l₁)) htr)
    have hlf' : lf₁ = lf₂ := Fin.ext (addr16_inj_lt
      (lt_of_lt_of_le lf₁.isLt (layerHeight_le_16 l₁))
      (lt_of_lt_of_le lf₂.isLt (layerHeight_le_16 l₁)) hlf)
    subst htr'; subst hlf'; subst hm; subst hc
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem w3QSite_site_eq {v₁ v₂ : W3PublicSite} {xs₁ xs₂ : List (Bytes 16)}
    (h : w3QSite v₁ xs₁ = w3QSite v₂ xs₂) : v₁ = v₂ := by
  cases v₁ with
  | cpChain pos₁ lf₁ st₁ =>
      cases v₂ with
      | cpChain pos₂ lf₂ st₂ =>
          simp only [w3QSite, qCpChain_inj] at h
          obtain ⟨hpos, hlo, hhi, hst, _⟩ := h
          have hpos' : pos₁ = pos₂ := pos48_inj hpos
          have hlo' : lf₁.val % 2 ^ 16 = lf₂.val % 2 ^ 16 := by
            have := congrArg BitVec.toNat hlo
            simpa only [addr16, BitVec.toNat_ofNat] using this
          have hhi' : lf₁.val / 2 ^ 16 = lf₂.val / 2 ^ 16 :=
            addr16_inj_lt (by have := lf₁.isLt; omega) (by have := lf₂.isLt; omega) hhi
          have hlf' : lf₁ = lf₂ := Fin.ext (by omega)
          have hst' : st₁ = st₂ := Fin.ext (addr16_inj_lt (by omega) (by omega) hst)
          subst hpos'; subst hlf'; subst hst'; rfl
      | cpNode _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CP_CHAIN, TAG_CP_NODE] at htag
      | chain w₂ _ _ =>
          rcases w₂ with ⟨_, _, _⟩
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CP_CHAIN, TAG_CHAIN] at htag
      | wotsPk w₂ =>
          rcases w₂ with ⟨_, _, _⟩
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CP_CHAIN, TAG_WOTSPK] at htag
      | xmssNode _ _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CP_CHAIN, TAG_XMSS_NODE] at htag
  | cpNode pos₁ lvl₁ idx₁ =>
      cases v₂ with
      | cpNode pos₂ lvl₂ idx₂ =>
          simp only [w3QSite, qCpNode_inj] at h
          obtain ⟨hpos, hlvl, hidx, _, _⟩ := h
          have hpos' : pos₁ = pos₂ := pos48_inj hpos
          have hlvl' : lvl₁ = lvl₂ := Fin.ext (by
            have := addr16_inj_lt (by omega) (by omega) hlvl; omega)
          subst hpos'; subst hlvl'
          have hidx_le : 2 ^ (16 - lvl₁.val) ≤ 2 ^ 16 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hidx' : idx₁ = idx₂ := Fin.ext (addr16_inj_lt
            (lt_of_lt_of_le idx₁.isLt hidx_le) (lt_of_lt_of_le idx₂.isLt hidx_le) hidx)
          subst hidx'; rfl
      | cpChain _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CP_NODE, TAG_CP_CHAIN] at htag
      | chain w₂ _ _ =>
          rcases w₂ with ⟨_, _, _⟩
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CP_NODE, TAG_CHAIN] at htag
      | wotsPk w₂ =>
          rcases w₂ with ⟨_, _, _⟩
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CP_NODE, TAG_WOTSPK] at htag
      | xmssNode _ _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CP_NODE, TAG_XMSS_NODE] at htag
  | chain w₁ ch₁ st₁ =>
      rcases w₁ with ⟨l₁, tr₁, lf₁⟩
      cases v₂ with
      | chain w₂ ch₂ st₂ =>
          rcases w₂ with ⟨l₂, tr₂, lf₂⟩
          simp only [w3QSite, qChain_inj] at h
          obtain ⟨hl, htr, hlf, hch, hst, _⟩ := h
          have hl' : l₁ = l₂ := layerByte_inj hl
          subst hl'
          have htr' : tr₁ = tr₂ := Fin.ext (addr48_inj_lt
            (lt_of_lt_of_le tr₁.isLt (layerTreeBits_le_48 l₁))
            (lt_of_lt_of_le tr₂.isLt (layerTreeBits_le_48 l₁)) htr)
          have hlf' : lf₁ = lf₂ := Fin.ext (addr16_inj_lt
            (lt_of_lt_of_le lf₁.isLt (layerHeight_le_16 l₁))
            (lt_of_lt_of_le lf₂.isLt (layerHeight_le_16 l₁)) hlf)
          have hch' : ch₁ = ch₂ := Fin.ext (addr16_inj_lt (by omega) (by omega) hch)
          have hst' : st₁ = st₂ := Fin.ext (addr16_inj_lt (by omega) (by omega) hst)
          subst htr'; subst hlf'; subst hch'; subst hst'; rfl
      | cpChain _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CHAIN, TAG_CP_CHAIN] at htag
      | cpNode _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CHAIN, TAG_CP_NODE] at htag
      | wotsPk w₂ =>
          rcases w₂ with ⟨_, _, _⟩
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CHAIN, TAG_WOTSPK] at htag
      | xmssNode _ _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_CHAIN, TAG_XMSS_NODE] at htag
  | wotsPk w₁ =>
      rcases w₁ with ⟨l₁, tr₁, lf₁⟩
      cases v₂ with
      | wotsPk w₂ =>
          rcases w₂ with ⟨l₂, tr₂, lf₂⟩
          simp only [w3QSite, qWotsPk_inj] at h
          obtain ⟨hl, htr, hlf, _⟩ := h
          have hl' : l₁ = l₂ := layerByte_inj hl
          subst hl'
          have htr' : tr₁ = tr₂ := Fin.ext (addr48_inj_lt
            (lt_of_lt_of_le tr₁.isLt (layerTreeBits_le_48 l₁))
            (lt_of_lt_of_le tr₂.isLt (layerTreeBits_le_48 l₁)) htr)
          have hlf' : lf₁ = lf₂ := Fin.ext (addr16_inj_lt
            (lt_of_lt_of_le lf₁.isLt (layerHeight_le_16 l₁))
            (lt_of_lt_of_le lf₂.isLt (layerHeight_le_16 l₁)) hlf)
          subst htr'; subst hlf'; rfl
      | cpChain _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_WOTSPK, TAG_CP_CHAIN] at htag
      | cpNode _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_WOTSPK, TAG_CP_NODE] at htag
      | chain w₂ _ _ =>
          rcases w₂ with ⟨_, _, _⟩
          have htag := congrArg queryTag h; simp [w3QSite, TAG_WOTSPK, TAG_CHAIN] at htag
      | xmssNode _ _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_WOTSPK, TAG_XMSS_NODE] at htag
  | xmssNode l₁ tr₁ lvl₁ idx₁ =>
      cases v₂ with
      | xmssNode l₂ tr₂ lvl₂ idx₂ =>
          simp only [w3QSite, qXmssNode_inj] at h
          obtain ⟨hl, htr, hlvl, hidx, _, _⟩ := h
          have hl' : l₁ = l₂ := layerByte_inj hl
          subst hl'
          have htr' : tr₁ = tr₂ := Fin.ext (addr48_inj_lt
            (lt_of_lt_of_le tr₁.isLt (layerTreeBits_le_48 l₁))
            (lt_of_lt_of_le tr₂.isLt (layerTreeBits_le_48 l₁)) htr)
          have hlh16 : layerHeight l₁ < 16 := by fin_cases l₁ <;> decide
          have hlvl' : lvl₁ = lvl₂ := Fin.ext (by
            have := addr16_inj_lt (by have := lvl₁.isLt; omega) (by have := lvl₂.isLt; omega) hlvl
            omega)
          subst htr'; subst hlvl'
          have hidx_le : 2 ^ (layerHeight l₁ - 1 - lvl₁.val) ≤ 2 ^ 16 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hidx' : idx₁ = idx₂ := Fin.ext (addr16_inj_lt
            (lt_of_lt_of_le idx₁.isLt hidx_le) (lt_of_lt_of_le idx₂.isLt hidx_le) hidx)
          subst hidx'; rfl
      | cpChain _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_XMSS_NODE, TAG_CP_CHAIN] at htag
      | cpNode _ _ _ =>
          have htag := congrArg queryTag h; simp [w3QSite, TAG_XMSS_NODE, TAG_CP_NODE] at htag
      | chain w₂ _ _ =>
          rcases w₂ with ⟨_, _, _⟩
          have htag := congrArg queryTag h; simp [w3QSite, TAG_XMSS_NODE, TAG_CHAIN] at htag
      | wotsPk w₂ =>
          rcases w₂ with ⟨_, _, _⟩
          have htag := congrArg queryTag h; simp [w3QSite, TAG_XMSS_NODE, TAG_WOTSPK] at htag

private theorem list_eq_of_getD {α : Type} (d : α) {xs ys : List α}
    (hlen : xs.length = ys.length) (hget : ∀ i < xs.length, xs.getD i d = ys.getD i d) :
    xs = ys := by
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have h := hget i hi₁
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂, Option.getD_some] using h

private theorem parents_len_cpChain (pos lf st) : (w3Parents (.cpChain pos lf st)).length = 1 := by
  dsimp only [w3Parents]; split_ifs <;> rfl

private theorem parents_len_cpNode (pos lvl idx) : (w3Parents (.cpNode pos lvl idx)).length = 2 := by
  dsimp only [w3Parents]; split_ifs <;> rfl

private theorem parents_len_chain (wid ch st) : (w3Parents (.chain wid ch st)).length = 1 := by
  dsimp only [w3Parents]; split_ifs <;> rfl

private theorem parents_len_wotsPk (wid) : (w3Parents (.wotsPk wid)).length = 20 := by
  simp [w3Parents]

private theorem parents_len_xmssNode (l tr lvl idx) :
    (w3Parents (.xmssNode l tr lvl idx)).length = 2 := by
  dsimp only [w3Parents]; split_ifs <;> rfl

theorem w3QSite_inj {v₁ v₂ : W3PublicSite} {xs₁ xs₂ : List (Bytes 16)}
    (hx₁ : xs₁.length = (w3Parents v₁).length) (hx₂ : xs₂.length = (w3Parents v₂).length)
    (h : w3QSite v₁ xs₁ = w3QSite v₂ xs₂) : v₁ = v₂ ∧ xs₁ = xs₂ := by
  have hv := w3QSite_site_eq h
  subst hv
  refine ⟨rfl, list_eq_of_getD 0#128 (hx₁.trans hx₂.symm) ?_⟩
  cases v₁ with
  | cpChain pos lf st =>
      rw [parents_len_cpChain] at hx₁
      simp only [w3QSite, qCpChain_inj] at h
      intro i hi
      have : i = 0 := by omega
      subst this; exact h.2.2.2.2
  | cpNode pos lvl idx =>
      rw [parents_len_cpNode] at hx₁
      simp only [w3QSite, qCpNode_inj] at h
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact h.2.2.2.1
      · exact h.2.2.2.2
  | chain wid ch st =>
      rcases wid with ⟨l, tr, lf⟩
      rw [parents_len_chain] at hx₁
      simp only [w3QSite, qChain_inj] at h
      intro i hi
      have : i = 0 := by omega
      subst this; exact h.2.2.2.2.2
  | wotsPk wid =>
      rcases wid with ⟨l, tr, lf⟩
      rw [parents_len_wotsPk] at hx₁
      simp only [w3QSite, qWotsPk_inj] at h
      intro i hi
      exact congrFun h.2.2.2 ⟨i, by omega⟩
  | xmssNode l tr lvl idx =>
      rw [parents_len_xmssNode] at hx₁
      simp only [w3QSite, qXmssNode_inj] at h
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact h.2.2.2.2.1
      · exact h.2.2.2.2.2

theorem w3QSecret_ne_w3QSite (sk sp v xs) : w3QSecret sk sp ≠ w3QSite v xs := by
  apply query_ne_of_tag_ne
  cases sp with
  | wots w _ =>
      rcases w with ⟨_, _, _⟩
      cases v with
      | cpChain _ _ _ | cpNode _ _ _ | xmssNode _ _ _ _ =>
          simp [w3QSecret, w3QSite, TAG_PRF2_WOTS, TAG_CP_CHAIN, TAG_CP_NODE, TAG_XMSS_NODE]
      | chain w₂ _ _ =>
          rcases w₂ with ⟨_, _, _⟩; simp [w3QSecret, w3QSite, TAG_PRF2_WOTS, TAG_CHAIN]
      | wotsPk w₂ =>
          rcases w₂ with ⟨_, _, _⟩; simp [w3QSecret, w3QSite, TAG_PRF2_WOTS, TAG_WOTSPK]
  | cpors _ _ =>
      cases v with
      | cpChain _ _ _ | cpNode _ _ _ | xmssNode _ _ _ _ =>
          simp [w3QSecret, w3QSite, TAG_PRF2_CP, TAG_CP_CHAIN, TAG_CP_NODE, TAG_XMSS_NODE]
      | chain w₂ _ _ =>
          rcases w₂ with ⟨_, _, _⟩; simp [w3QSecret, w3QSite, TAG_PRF2_CP, TAG_CHAIN]
      | wotsPk w₂ =>
          rcases w₂ with ⟨_, _, _⟩; simp [w3QSecret, w3QSite, TAG_PRF2_CP, TAG_WOTSPK]

theorem w3QSecret_ne_w3QDigestC (sk sp wid m c) : w3QSecret sk sp ≠ w3QDigestC wid m c := by
  apply query_ne_of_tag_ne
  cases sp with
  | wots w _ => rcases w with ⟨_, _, _⟩; simp [w3QSecret, w3QDigestC, TAG_PRF2_WOTS, TAG_DIGESTC]
  | cpors _ _ => simp [w3QSecret, w3QDigestC, TAG_PRF2_CP, TAG_DIGESTC]

theorem w3QSite_ne_w3QDigestC (v xs wid m c) : w3QSite v xs ≠ w3QDigestC wid m c := by
  apply query_ne_of_tag_ne
  cases v with
  | cpChain _ _ _ | cpNode _ _ _ | xmssNode _ _ _ _ =>
      simp [w3QSite, w3QDigestC, TAG_CP_CHAIN, TAG_CP_NODE, TAG_XMSS_NODE, TAG_DIGESTC]
  | chain w _ _ => rcases w with ⟨_, _, _⟩; simp [w3QSite, w3QDigestC, TAG_CHAIN, TAG_DIGESTC]
  | wotsPk w => rcases w with ⟨_, _, _⟩; simp [w3QSite, w3QDigestC, TAG_WOTSPK, TAG_DIGESTC]

/-! ### 4. Selective-Disclosure Wire Plan (CPORS+FP + Hypertree) & `w3Config : BlindConfig` -/

/-- Extract the unique accepting `(wotsCtr, dig)` from a WOTS+C stopping prefix (if it accepted). -/
def wotsAcceptOfPrefix (xs : List (BitVec 256)) : Option (Bytes 3 × BitVec 256) :=
  match xs.getLast? with
  | some dig => if wotsDigestGood dig then some (BitVec.ofNat 24 (xs.length - 1), dig) else none
  | none => none

/-- WOTS instance ID at hypertree layer `l` along position `pos`. -/
def layerWotsId (pos : BitVec 43) (l : Fin 5) : W3WotsId :=
  ⟨l, ⟨layerTreeIdx pos l, layerTreeIdx_lt pos l⟩, ⟨layerLeafIdx pos l, layerLeafIdx_lt pos l⟩⟩

/-- Top XMSS root source (`pk`). -/
def w3PkSource : W3Source :=
  .inr (.xmssNode ⟨4, by omega⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨0, by decide⟩)

/-- CPORS revealed chain value `x_h` for leaf `g < 2^17` and height `h ∈ {0, 1}`:
- `h = 0`: secret seed `x_0 = .inl (.cpors pos (g/2), g%2=1)`
- `h = 1`: chain step-0 output `x_1 = .inr (.cpChain pos g 0)` -/
def cpChainSource (pos : BitVec 43) (g h : Nat) : W3Source :=
  let gf : Fin 131072 := ⟨g % 131072, Nat.mod_lt _ (by decide)⟩
  if h = 0 then
    .inl (.cpors pos ⟨gf.val / 2, by omega⟩, gf.val % 2 == 1)
  else
    .inr (.cpChain pos gf ⟨0, by decide⟩)

/-- CPORS tree node source at height `l` (`0 ≤ l ≤ 17`) and index `n < 2^(17 - l)`:
- `l = 0`: leaf `x_2 = .inr (.cpChain pos n 1)`
- `1 ≤ l ≤ 17`: internal node `.inr (.cpNode pos (l - 1) n)` -/
def cpNodeSource (pos : BitVec 43) (l n : Nat) : W3Source :=
  if l = 0 then
    .inr (.cpChain pos ⟨n % 131072, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩)
  else
    let lvl : Fin 17 := ⟨(l - 1) % 17, Nat.mod_lt _ (by decide)⟩
    let idx : Fin (2 ^ (16 - lvl.val)) := ⟨n % 2 ^ (16 - lvl.val), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    .inr (.cpNode pos lvl idx)

/-- One level of pure Octopus auth-source collection (exact mirror of `octHarvestStep`). -/
def octAuthSourcesStep (pos : BitVec 43) (l : Nat) : List Nat → List Nat × List W3Source
  | [] => ([], [])
  | [x] => ([x / 2], [cpNodeSource pos l (sibIdx x)])
  | x :: y :: rest =>
      if x / 2 = y / 2 then
        ((x / 2) :: (octAuthSourcesStep pos l rest).1, (octAuthSourcesStep pos l rest).2)
      else
        ((x / 2) :: (octAuthSourcesStep pos l (y :: rest)).1,
          cpNodeSource pos l (sibIdx x) :: (octAuthSourcesStep pos l (y :: rest)).2)
termination_by ns => ns.length

/-- Multi-level Octopus auth-source collection (exact mirror of `octHarvestAux`). -/
def octAuthSourcesAux (pos : BitVec 43) : Nat → Nat → List Nat → List W3Source
  | 0, _, _ => []
  | rem + 1, l, nodes =>
      (octAuthSourcesStep pos l nodes).2 ++
        octAuthSourcesAux pos rem (l + 1) (octAuthSourcesStep pos l nodes).1

/-- Full list of Octopus auth sources disclosed for sorted fields `sorted`. -/
def cpOctSources (pos : BitVec 43) (sorted : List Nat) : List W3Source :=
  octAuthSourcesAux pos CP_A 0 (sorted.map (· / CP_C))

/-- Notice `cpNodeSource` NEVER produces a secret seed `x_0` OR a chain-0 output `x_1`! -/
theorem cpNodeSource_ne_cpChainSource (pos₁ pos₂ : BitVec 43) (l n g h : Nat) :
    cpNodeSource pos₁ l n ≠ cpChainSource pos₂ g h := by
  unfold cpNodeSource cpChainSource
  dsimp only
  split_ifs <;> intro heq <;> simp at heq

/-- WOTS+C chain source revealed for digit `j` under digest `dig`. -/
def wotsSigSource (wid : W3WotsId) (dig : BitVec 256) (j : Fin 20) : W3Source :=
  let d := (wotsDigit dig j).toNat
  if h0 : d = 0 then
    .inl (.wots wid ⟨j.val / 2, by omega⟩, j.val % 2 == 1)
  else
    .inr (.chain wid j ⟨d - 1, by have := (wotsDigit dig j).isLt; omega⟩)

/-- XMSS authentication-path sibling source at level `j` for layer `l`, tree `tr`, leaf `lf`. -/
def xmssAuthSource (l : Fin 5) (tr : W3TreeIdx l) (lf : W3LeafIdx l) (j : Fin (layerHeight l)) :
    W3Source :=
  if h0 : j.val = 0 then
    let sib := if lf.val % 2 == 0 then lf.val + 1 else lf.val - 1
    have hlt : sib < 2 ^ layerHeight l := by
      have hlf := lf.isLt
      have heven : 2 ∣ 2 ^ layerHeight l := by fin_cases l <;> decide
      obtain ⟨k, hk⟩ := heven
      dsimp only [sib]
      split_ifs with he
      · have : lf.val % 2 = 0 := beq_iff_eq.mp he; omega
      · omega
    .inr (.wotsPk ⟨l, tr, ⟨sib, hlt⟩⟩)
  else
    let lvl : Fin (layerHeight l) := ⟨j.val - 1, by omega⟩
    let node := lf.val / 2 ^ j.val
    let sib := if node % 2 == 0 then node + 1 else node - 1
    have hlt : sib < 2 ^ (layerHeight l - 1 - lvl.val) := by
      have hlf := lf.isLt
      have hpow : 2 ^ layerHeight l = 2 ^ j.val * 2 ^ (layerHeight l - j.val) := by
        rw [← pow_add]; congr 1; omega
      have hnode : node < 2 ^ (layerHeight l - j.val) := by
        dsimp only [node]; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rw [Nat.mul_comm, ← hpow]; exact hlf
      have hlvl : layerHeight l - 1 - lvl.val = layerHeight l - j.val := by dsimp [lvl]; omega
      have heven : 2 ∣ 2 ^ (layerHeight l - j.val) := by
        have hpos : layerHeight l - j.val ≥ 1 := by omega
        rw [show layerHeight l - j.val = (layerHeight l - j.val - 1) + 1 by omega, pow_succ]
        exact Nat.dvd_mul_left 2 _
      rw [hlvl]
      dsimp only [sib]
      split_ifs with he
      · have hmod : node % 2 = 0 := beq_iff_eq.mp he
        obtain ⟨k, hk⟩ := heven
        omega
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnode
    .inr (.xmssNode l tr lvl ⟨sib, hlt⟩)

/-- Exact selective-disclosure wire plan for one honest signing call:
discloses ONLY the 9 CPORS revealed chains + `m ≤ 92` Octopus auth nodes + 5 HT layers,
or returns `none` (disclosing 0 sources!) if any HT layer fails WOTS+C grinding. -/
def w3SignBodyPlan (wp : W3WotsId → List (BitVec 256)) (pos : Pos) (idxs : CporsIdx) (hs : CporsH)
    (r : BitVec 132) (powCtr : BitVec 28) :
    Option (List W3Source × ((W3Source → BitVec 128) → Bytes SIG_BYTES)) := do
  let (c0, d0) ← wotsAcceptOfPrefix (wp (layerWotsId pos ⟨0, by omega⟩))
  let (c1, d1) ← wotsAcceptOfPrefix (wp (layerWotsId pos ⟨1, by omega⟩))
  let (c2, d2) ← wotsAcceptOfPrefix (wp (layerWotsId pos ⟨2, by omega⟩))
  let (c3, d3) ← wotsAcceptOfPrefix (wp (layerWotsId pos ⟨3, by omega⟩))
  let (c4, d4) ← wotsAcceptOfPrefix (wp (layerWotsId pos ⟨4, by omega⟩))
  let sorted := cpSortedOfFields idxs hs
  let cpChainSrcs : List W3Source :=
    (List.finRange 9).map fun j =>
      let f := sorted.getD j.val 0
      cpChainSource pos (f / CP_C) (f % CP_C)
  let octSrcs : List W3Source := cpOctSources pos sorted
  let layerSources (l : Fin 5) (dig : BitVec 256) : List W3Source :=
    let wid := layerWotsId pos l
    (List.finRange 20).map (fun j => wotsSigSource wid dig j) ++
    (List.finRange (layerHeight l)).map (fun j => xmssAuthSource l wid.2.1 wid.2.2 j)
  let us : List W3Source :=
    cpChainSrcs ++ octSrcs ++
    layerSources ⟨0, by omega⟩ d0 ++ layerSources ⟨1, by omega⟩ d1 ++
    layerSources ⟨2, by omega⟩ d2 ++ layerSources ⟨3, by omega⟩ d3 ++
    layerSources ⟨4, by omega⟩ d4
  let buildSig (val : W3Source → BitVec 128) : Bytes SIG_BYTES :=
    let cp : CpSig :=
      { chain := fun j =>
          let f := sorted.getD j.val 0
          val (cpChainSource pos (f / CP_C) (f % CP_C))
        oct := fun i => (octSrcs.map val).getD i.val 0#128 }
    let mkLayer (l : Fin 5) (ctr : Bytes 3) (dig : BitVec 256) : LayerSig (layerHeight l) :=
      let wid := layerWotsId pos l
      ⟨ctr, fun j => val (wotsSigSource wid dig j),
        fun j => val (xmssAuthSource l wid.2.1 wid.2.2 j)⟩
    let ht : HtSig :=
      ⟨mkLayer ⟨0, by omega⟩ c0 d0, mkLayer ⟨1, by omega⟩ c1 d1,
       mkLayer ⟨2, by omega⟩ c2 d2, mkLayer ⟨3, by omega⟩ c3 d3,
       mkLayer ⟨4, by omega⟩ c4 d4⟩
    encodeSig ⟨rloOf132 r, cp, ht, rhcOf (rhiOf132 r) powCtr.toNat⟩
  some (us, buildSig)

/-! #### Classical Exact Query Parsers (Uniquely Inverted by Injectivity!) -/

noncomputable def w3ParseSkKeyed (q : Query) : Option SecretKey := by
  classical
  exact if h : ∃ sk m, q = qR sk m then some h.choose
  else if h' : ∃ sk sp, q = w3QSecret sk sp then some h'.choose
  else none

noncomputable def w3ParseHmsg (q : Query) : Option (BitVec 28 × Message × BitVec 132) := by
  classical
  exact if h : ∃ x : BitVec 28 × Message × BitVec 132, q = w3QHmsg x.1 x.2.1 x.2.2 then some h.choose
  else none

noncomputable def w3ParseDigestC (q : Query) : Option (W3WotsId × Bytes 16 × Bytes 3) := by
  classical
  exact if h : ∃ x : W3WotsId × Bytes 16 × Bytes 3, q = w3QDigestC x.1 x.2.1 x.2.2 then some h.choose
  else none

noncomputable def w3ParseSite (q : Query) : Option (W3PublicSite × List (Bytes 16)) := by
  classical
  exact if h : ∃ x : W3PublicSite × List (Bytes 16), x.2.length = (w3Parents x.1).length ∧ q = w3QSite x.1 x.2
    then some h.choose
    else none

theorem w3ParseSkKeyed_qR (sk m) : w3ParseSkKeyed (qR sk m) = some sk := by
  classical
  unfold w3ParseSkKeyed
  have h : ∃ sk' m', qR sk m = qR sk' m' := ⟨sk, m, rfl⟩
  rw [dif_pos h]
  congr 1
  exact (qR_inj.mp h.choose_spec.choose_spec).1.symm

theorem w3ParseSkKeyed_w3QSecret (sk sp) : w3ParseSkKeyed (w3QSecret sk sp) = some sk := by
  classical
  unfold w3ParseSkKeyed
  have hnot : ¬ ∃ sk' m', w3QSecret sk sp = qR sk' m' := by
    rintro ⟨sk', m', heq⟩
    have htag := congrArg queryTag heq
    cases sp with
    | wots w _ => rcases w with ⟨_, _, _⟩; simp [w3QSecret, TAG_PRF2_WOTS, TAG_R] at htag
    | cpors _ _ => simp [w3QSecret, TAG_PRF2_CP, TAG_R] at htag
  have h : ∃ sk' sp', w3QSecret sk sp = w3QSecret sk' sp' := ⟨sk, sp, rfl⟩
  rw [dif_neg hnot, dif_pos h]
  congr 1
  exact (w3QSecret_inj.mp h.choose_spec.choose_spec).1.symm

theorem w3ParseHmsg_eq_some {q : Query} {x : BitVec 28 × Message × BitVec 132}
    (h : w3ParseHmsg q = some x) : q = w3QHmsg x.1 x.2.1 x.2.2 := by
  classical
  unfold w3ParseHmsg at h
  split_ifs at h with hex
  simp only [Option.some.injEq] at h
  subst h; exact hex.choose_spec

theorem w3ParseHmsg_w3QHmsg (ctr m r) : w3ParseHmsg (w3QHmsg ctr m r) = some (ctr, m, r) := by
  classical
  unfold w3ParseHmsg
  have h : ∃ x : BitVec 28 × Message × BitVec 132, w3QHmsg ctr m r = w3QHmsg x.1 x.2.1 x.2.2 :=
    ⟨(ctr, m, r), rfl⟩
  rw [dif_pos h]
  congr 1
  obtain ⟨h1, h2, h3⟩ := w3QHmsg_inj.mp h.choose_spec
  exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)

theorem w3ParseDigestC_eq_some {q : Query} {x : W3WotsId × Bytes 16 × Bytes 3}
    (h : w3ParseDigestC q = some x) : q = w3QDigestC x.1 x.2.1 x.2.2 := by
  classical
  unfold w3ParseDigestC at h
  split_ifs at h with hex
  simp only [Option.some.injEq] at h
  subst h; exact hex.choose_spec

theorem w3ParseDigestC_w3QDigestC (wid m c) :
    w3ParseDigestC (w3QDigestC wid m c) = some (wid, m, c) := by
  classical
  unfold w3ParseDigestC
  have h : ∃ x : W3WotsId × Bytes 16 × Bytes 3, w3QDigestC wid m c = w3QDigestC x.1 x.2.1 x.2.2 :=
    ⟨(wid, m, c), rfl⟩
  rw [dif_pos h]
  congr 1
  obtain ⟨h1, h2, h3⟩ := w3QDigestC_inj.mp h.choose_spec
  exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)

theorem w3ParseSite_eq_some {q : Query} {x : W3PublicSite × List (Bytes 16)}
    (h : w3ParseSite q = some x) : x.2.length = (w3Parents x.1).length ∧ q = w3QSite x.1 x.2 := by
  classical
  unfold w3ParseSite at h
  split_ifs at h with hex
  simp only [Option.some.injEq] at h
  subst h; exact hex.choose_spec

theorem w3ParseSite_w3QSite {v : W3PublicSite} {xs : List (Bytes 16)}
    (hlen : xs.length = (w3Parents v).length) :
    w3ParseSite (w3QSite v xs) = some (v, xs) := by
  classical
  unfold w3ParseSite
  have h : ∃ x : W3PublicSite × List (Bytes 16), x.2.length = (w3Parents x.1).length ∧ w3QSite v xs = w3QSite x.1 x.2 :=
    ⟨(v, xs), hlen, rfl⟩
  rw [dif_pos h]
  congr 1
  obtain ⟨h1, h2⟩ := w3QSite_inj hlen h.choose_spec.1 h.choose_spec.2
  exact Prod.ext h1.symm h2.symm

/-- Concrete Wave 3 (`B2`) `BlindConfig` for `BlindReduction`. -/
noncomputable def w3Config : BlindConfig where
  Sig := Bytes SIG_BYTES
  SecretPair := W3SecretPair
  PublicSite := W3PublicSite
  WotsId := W3WotsId
  parents := w3Parents
  childRoot := w3ChildRoot
  pkSource := w3PkSource
  signBodyPlan := w3SignBodyPlan
  idxAccept := w3IdxAccept
  idxAccept_nonempty := w3IdxAccept_nonempty
  splitHmsg := w3SplitHmsg
  splitDigestC := w3SplitDigestC
  qHmsg := w3QHmsg
  domainOf := w3DomainOf
  parseSkKeyed := w3ParseSkKeyed
  parseHmsg := w3ParseHmsg
  parseDigestC := w3ParseDigestC
  parseSite := w3ParseSite
  domainOf_skKeyed := by
    intro q sk h
    classical
    unfold w3ParseSkKeyed at h
    split_ifs at h with h1 h2
    · obtain ⟨m, hm⟩ := h1.choose_spec
      rw [hm]; exact w3DomainOf_qR _ _
    · obtain ⟨sp, hsp⟩ := h2.choose_spec
      rw [hsp]; exact w3DomainOf_w3QSecret _ _
  domainOf_hmsg := by
    intro q x h
    rw [w3ParseHmsg_eq_some h]; exact w3DomainOf_w3QHmsg _ _ _
  domainOf_digestC := by
    intro q x h
    rw [w3ParseDigestC_eq_some h]; exact w3DomainOf_w3QDigestC _ _ _
  domainOf_site := by
    intro q x h
    rw [(w3ParseSite_eq_some h).2]; exact w3DomainOf_w3QSite _ _

/-! ### 5. `sk`-Independent Exposed Game & Macro Expansion `w3Expand sk` -/

abbrev W3Marked := MarkedSpec (Bytes SIG_BYTES)

def markPub {α : Type} (p : OracleComp HashSpec α) : OracleComp W3Marked α :=
  OracleComp.construct pure (fun q _ rec =>
    (liftM (OracleSpec.query (spec := W3Marked) (.pub q)) : OracleComp W3Marked (BitVec 256)) >>= rec) p

def exposedPowGrindLoop (msg : Message) (r : BitVec 132) :
    Nat → Nat → OracleComp W3Marked (Option (BitVec 28 × BitVec 256) × Nat)
  | 0, _ => pure (none, 0)
  | rem + 1, ctr => do
      let ctrBv : BitVec 28 := BitVec.ofNat 28 ctr
      let d ← (liftM (OracleSpec.query (spec := W3Marked) (.honestSignPow msg r ctrBv)) :
        OracleComp W3Marked (BitVec 256))
      if cpAccept d then pure (some (ctrBv, d), 1)
      else do
        let (res, n) ← exposedPowGrindLoop msg r rem (ctr + 1)
        pure (res, n + 1)

def exposedSign (msg : Message) : OracleComp W3Marked (Option (Bytes SIG_BYTES)) := do
  let rRaw ← (liftM (OracleSpec.query (spec := W3Marked) (.honestSignR msg)) :
    OracleComp W3Marked (BitVec 256))
  let r : BitVec 132 := rRaw.extractLsb' 0 132
  let (powOpt, _) ← exposedPowGrindLoop msg r T_CPORS 0
  match powOpt with
  | none => pure none
  | some (powCtr, hmsgDig) =>
      liftM (OracleSpec.query (spec := W3Marked)
        (.honestSignBody (hmsgPos hmsgDig) (hmsgCporsIdx hmsgDig) (hmsgCporsH hmsgDig) r powCtr))

def exposedSignImpl : QueryImpl (SigningSpec W3_SIZES) (OracleComp W3Marked) :=
  fun request => exposedSign request

def exposedSigningOracle :
    QueryImpl (SigningSpec W3_SIZES) (WriterT (SigningLog W3_SIZES) (OracleComp W3Marked)) :=
  QueryImpl.withLogging exposedSignImpl

def exposedWorldLift : QueryImpl World (WriterT (SigningLog W3_SIZES) (OracleComp W3Marked))
  | .inl n => liftM (liftM (OracleSpec.query (spec := W3Marked) (.coin n)) : OracleComp W3Marked _)
  | .inr q => liftM (liftM (OracleSpec.query (spec := W3Marked) (.pub q)) : OracleComp W3Marked _)

def exposedGame (adversary : Adversary W3_SIZES) : OracleComp W3Marked Bool := do
  let pk ← (liftM (OracleSpec.query (spec := W3Marked) .honestKeygen) : OracleComp W3Marked PublicKey)
  let (final, log) ← (simulateQ (exposedWorldLift + exposedSigningOracle) (adversary pk)).run
  let some forgery := final | return false
  let verify ← markPub (verifyTrace forgery.message pk forgery.signature)
  return decide log.WithinLifetime &&
    (verify.output.isSome && decide (¬ log.Contains forgery.message forgery.signature))

/-- `exposedGame` starts immediately with `.honestKeygen` (spending `Q_KG = 325,631` hash calls!). -/
theorem startsWithKeygen_exposedGame (adversary : Adversary W3_SIZES) :
    StartsWithKeygen (exposedGame adversary) :=
  trivial

/-- Exact spec computation expanded by `.honestSignBody`. -/
def signBodyCore (sk : SecretKey) (pos : Pos) (idxs : CporsIdx) (hs : CporsH) (r : BitVec 132)
    (powCtr : BitVec 28) : OracleComp HashSpec (Option (Bytes SIG_BYTES)) := do
  let sorted := cpSortedOfFields idxs hs
  let (cpRoot, cpSig) ← cpSign pos sorted sk
  let (htOpt, _) ← htSign sk pos cpRoot
  match htOpt with
  | none => pure none
  | some htSig =>
      pure (some (encodeSig ⟨rloOf132 r, cpSig, htSig, rhcOf (rhiOf132 r) powCtr.toNat⟩))

/-- Macro expansion from `W3Marked` back into `OracleComp World` for a given `sk`. -/
def w3Expand (sk : SecretKey) : QueryImpl W3Marked (OracleComp World)
  | .coin n => liftM (OracleSpec.query (spec := World) (.inl n))
  | .honestKeygen => liftM (keygenCore sk)
  | .honestSignR m => liftM (HashSpec.query (qR sk m))
  | .honestSignPow m r ctr => liftM (HashSpec.query (w3QHmsg ctr m r))
  | .honestSignBody pos idxs hs r powCtr => liftM (signBodyCore sk pos idxs hs r powCtr)
  | .pub q => liftM (OracleSpec.query (spec := World) (.inr q))

def specGameGivenSk (sk : SecretKey) (adversary : Adversary W3_SIZES) : OracleComp World Bool := do
  let keygen ← liftM (keygenTrace sk)
  let some pk := keygen.output | return false
  let (final, log) ← specInteract sk adversary pk
  let some forgery := final | return false
  let forged ← liftM (specCheckForgery pk log forgery)
  return decide log.WithinLifetime && forged

theorem specGame_eq_bind_givenSk (adversary : Adversary W3_SIZES) :
    specGame adversary =
      (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>=
        fun sk => specGameGivenSk sk adversary := rfl

private theorem simulateQ_w3Expand_query (sk : SecretKey) (q : W3Marked.Domain) :
    simulateQ (w3Expand sk) (liftM (OracleSpec.query (spec := W3Marked) q)) = w3Expand sk q := by
  rw [simulateQ_query]; exact id_map _

private theorem simulateQ_w3Expand_markPub {α : Type} (sk : SecretKey) (p : OracleComp HashSpec α) :
    simulateQ (w3Expand sk) (markPub p) = liftM p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [markPub]
  | query_bind q k ih =>
      simp only [markPub, OracleComp.construct_query_bind, simulateQ_bind, liftM_bind]
      rw [simulateQ_w3Expand_query]
      refine bind_congr fun y => ih y

private theorem simulateQ_w3Expand_powLoop (sk : SecretKey) (msg : Message) (r : BitVec 132) :
    ∀ (rem ctr : Nat), ctr + rem ≤ 2 ^ 28 →
      simulateQ (w3Expand sk) (exposedPowGrindLoop msg r rem ctr) =
        liftM ((fun p : Option (Nat × BitVec 256) × Nat =>
            (p.1.map fun cd => (BitVec.ofNat 28 cd.1, cd.2), p.2)) <$>
          hmsgGrindLoop msg (rloOf132 r) (rhiOf132 r) rem ctr)
  | 0, _, _ => by simp [exposedPowGrindLoop, hmsgGrindLoop]
  | rem + 1, ctr, hbd => by
      have hctr : ctr < 2 ^ 28 := by omega
      have hq : w3QHmsg (BitVec.ofNat 28 ctr) msg r =
          qHmsg (rloOf132 r) (rhcOf (rhiOf132 r) ctr) msg := by
        simp only [w3QHmsg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr]
      simp only [exposedPowGrindLoop, hmsgGrindLoop, hashHmsg, simulateQ_bind, liftM_bind, map_bind]
      rw [simulateQ_w3Expand_query]
      change (liftM (HashSpec.query (w3QHmsg (BitVec.ofNat 28 ctr) msg r)) : OracleComp World _) >>= _ = _
      rw [hq]
      refine bind_congr fun d => ?_
      split_ifs with hg
      · simp
      · simp only [simulateQ_bind, liftM_bind, map_bind]
        rw [simulateQ_w3Expand_powLoop sk msg r rem (ctr + 1) (by omega), liftM_map, bind_map_left]
        refine bind_congr fun res => ?_
        simp

private theorem simulateQ_w3Expand_sign (sk : SecretKey) (msg : Message) :
    simulateQ (w3Expand sk) (exposedSign msg) = liftM (TraceResult.output <$> signTrace sk msg) := by
  unfold exposedSign signTrace hashR hmsgGrind
  simp only [simulateQ_bind, liftM_bind, map_bind, bind_map_left]
  rw [simulateQ_w3Expand_query]
  dsimp only [w3Expand]
  refine bind_congr fun rRaw => ?_
  have hrlo : rloOf132 (rRaw.extractLsb' 0 132) = (truncR rRaw).1 := by
    rw [← combine132_truncR rRaw, rloOf132_combine132]
  have hrhi : rhiOf132 (rRaw.extractLsb' 0 132) = (truncR rRaw).2 := by
    rw [← combine132_truncR rRaw, rhiOf132_combine132]
  rw [simulateQ_w3Expand_powLoop sk msg (rRaw.extractLsb' 0 132) T_CPORS 0 (by unfold T_CPORS; omega)]
  rw [hrlo, hrhi, liftM_map, bind_map_left]
  refine bind_congr fun res => ?_
  cases hopt : res.1 with
  | none => simp
  | some cd =>
      rcases cd with ⟨ctr, d⟩
      simp only [Option.map_some]
      rw [simulateQ_w3Expand_query]
      dsimp only [w3Expand, signBodyCore]
      rw [← cpSorted_eq_ofFields d, hrlo, hrhi]
      have hrhc : rhcOf (truncR rRaw).2 (BitVec.ofNat 28 ctr).toNat = rhcOf (truncR rRaw).2 ctr := by
        simp only [rhcOf, BitVec.toNat_ofNat]
        congr 1; congr 1
        apply BitVec.eq_of_toNat_eq
        simp
      rw [hrhc]
      simp only [map_bind, liftM_bind]
      refine bind_congr fun cp => ?_
      refine bind_congr fun ht => ?_
      rcases ht with ⟨_ | htSig, _⟩ <;> simp

private theorem simulateQ_w3Expand_interact (sk : SecretKey) (adversary : Adversary W3_SIZES)
    (pk : PublicKey) :
    simulateQ (w3Expand sk) ((simulateQ (exposedWorldLift + exposedSigningOracle) (adversary pk)).run) =
      specInteract sk adversary pk := by
  unfold specInteract
  generalize adversary pk = comp
  induction comp using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
      have hL : (simulateQ (exposedWorldLift + exposedSigningOracle) (liftM (OracleSpec.query q) >>= k)).run =
          ((exposedWorldLift + exposedSigningOracle) q).run >>= fun p =>
            Prod.map id (p.2 ++ ·) <$>
              (simulateQ (exposedWorldLift + exposedSigningOracle) (k p.1)).run := by
        rw [simulateQ_query_bind, WriterT.run_bind]; rfl
      have hR : (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog W3_SIZES) (OracleComp World)) +
            specSigningOracle sk) (liftM (OracleSpec.query q) >>= k)).run =
          ((QueryImpl.ofLift World (WriterT (SigningLog W3_SIZES) (OracleComp World)) +
            specSigningOracle sk) q).run >>= fun p =>
            Prod.map id (p.2 ++ ·) <$>
              (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog W3_SIZES) (OracleComp World)) +
                specSigningOracle sk) (k p.1)).run := by
        rw [simulateQ_query_bind, WriterT.run_bind]; rfl
      rw [hL, hR, simulateQ_bind]
      have hstep :
          simulateQ (w3Expand sk) (((exposedWorldLift + exposedSigningOracle) q).run) =
          ((QueryImpl.ofLift World (WriterT (SigningLog W3_SIZES) (OracleComp World)) +
            specSigningOracle sk) q).run := by
        cases q with
        | inl w =>
            cases w with
            | inl n =>
                simp only [QueryImpl.add_apply_inl, exposedWorldLift, QueryImpl.ofLift_apply,
                  WriterT.run_liftM, simulateQ_map]
                rw [simulateQ_w3Expand_query]; rfl
            | inr raw =>
                simp only [QueryImpl.add_apply_inl, exposedWorldLift, QueryImpl.ofLift_apply,
                  WriterT.run_liftM, simulateQ_map]
                rw [simulateQ_w3Expand_query]; rfl
        | inr msg =>
            let specImpl : QueryImpl (SigningSpec W3_SIZES) (OracleComp World) :=
              fun request => do let run ← liftM (signTrace sk request); return run.output
            change simulateQ (w3Expand sk) (QueryImpl.withLogging exposedSignImpl msg).run =
              (QueryImpl.withLogging specImpl msg).run
            rw [QueryImpl.withLogging_apply, QueryImpl.withLogging_apply]
            simp only [WriterT.run_bind, WriterT.run_liftM, WriterT.run_tell,
              simulateQ_bind, bind_map_left, pure_bind]
            have hsign : simulateQ (w3Expand sk) (exposedSignImpl msg) = specImpl msg :=
              (simulateQ_w3Expand_sign sk msg).trans (by
                rw [map_eq_bind_pure_comp, liftM_bind]; rfl)
            rw [hsign]
            refine bind_congr fun x => by simp [WriterT.run_pure]
      rw [hstep]
      refine bind_congr fun p => ?_
      simp only [simulateQ_map, ih p.1]

/-- Expanding `exposedGame adversary` under `w3Expand sk` equals `specGameGivenSk sk adversary`! -/
theorem simulateQ_w3Expand_exposedGame (sk : SecretKey) (adversary : Adversary W3_SIZES) :
    simulateQ (w3Expand sk) (exposedGame adversary) = specGameGivenSk sk adversary := by
  unfold exposedGame specGameGivenSk keygenTrace specCheckForgery
  simp only [simulateQ_bind, liftM_bind, bind_assoc]
  rw [simulateQ_w3Expand_query]
  dsimp only [w3Expand]
  refine bind_congr fun pk => ?_
  rw [simulateQ_w3Expand_interact]
  refine bind_congr fun ⟨final, log⟩ => ?_
  cases final with
  | none => simp
  | some forgery =>
      simp only [simulateQ_bind]
      rw [simulateQ_w3Expand_markPub]
      refine bind_congr fun ver => ?_
      simp

/-! #### Exact Hash-Call Lower Bounds (`w3Expand_min_cost`, proving `keygenCore ≥ Q_KG = 325,631`) -/

private def CountedAtLeast {α : Type} (n : Nat) (p : OracleComp HashSpec α) : Prop :=
  ∀ (c : QueryCache HashSpec) (z : (α × Multiplicative Nat) × QueryCache HashSpec),
    z ∈ support ((simulateQ countedOracle (liftM p : OracleComp World α)).run.run c) →
      n ≤ Multiplicative.toAdd z.1.2

private theorem countedAtLeast_pure {α : Type} (a : α) :
    CountedAtLeast 0 (pure a : OracleComp HashSpec α) := by
  intro _ _ _; exact Nat.zero_le _

private theorem countedAtLeast_query (q : Query) :
    CountedAtLeast 1 (HashSpec.query q) := by
  intro c z hz
  have hz' : z ∈ support ((countedOracle (.inr q)).run.run c) := by
    change z ∈ support ((simulateQ countedOracle
      (liftM (OracleSpec.query (spec := World) (.inr q)))).run.run c) at hz
    rw [simulateQ_query] at hz
    change z ∈ support ((WriterT.run (id <$> countedOracle (.inr q))).run c) at hz
    rwa [id_map] at hz
  simp only [countedOracle, QueryImpl.withAddCost_apply, hashCost,
    WriterT.run_bind, AddWriterT.run_addTell, WriterT.run_liftM, StateT.run_map,
    pure_bind, support_map, Set.mem_image] at hz'
  obtain ⟨w, _, rfl⟩ := hz'
  change 1 ≤ 1 + Multiplicative.toAdd w.1.2
  omega

private theorem countedAtLeast_bind {α β : Type} {n₁ n₂ : Nat}
    {p : OracleComp HashSpec α} {k : α → OracleComp HashSpec β}
    (hp : CountedAtLeast n₁ p) (hk : ∀ a, CountedAtLeast n₂ (k a)) :
    CountedAtLeast (n₁ + n₂) (p >>= k) := by
  intro c z hz
  rw [liftM_bind, simulateQ_bind, WriterT.run_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨step, hstep, hrest⟩ := hz
  have h1 := hp c step hstep
  rw [StateT.run_map, support_map, Set.mem_image] at hrest
  obtain ⟨r, hr, rfl⟩ := hrest
  have h2 := hk step.1.1 step.2 r hr
  change n₁ + n₂ ≤ Multiplicative.toAdd step.1.2 + Multiplicative.toAdd r.1.2
  omega

private theorem countedAtLeast_map {α β : Type} {n : Nat} (f : α → β)
    {p : OracleComp HashSpec α} (hp : CountedAtLeast n p) :
    CountedAtLeast n (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  change CountedAtLeast n (p >>= fun a => pure (f a))
  simpa only [Nat.add_zero] using countedAtLeast_bind hp (fun a => countedAtLeast_pure (f a))

private theorem countedAtLeast_wotsChainHarvest (l : Fin 5) (tr lf ch hstep : Nat) :
    ∀ (start steps : Nat) (x acc : Bytes 16),
      CountedAtLeast steps (wotsChainHarvest l tr lf ch hstep start steps x acc)
  | _, 0, _, _ => by
      dsimp only [wotsChainHarvest]
      exact countedAtLeast_pure _
  | start, steps + 1, x, acc => by
      dsimp only [wotsChainHarvest]
      unfold hashChain
      rw [show steps + 1 = 1 + steps by omega]
      exact countedAtLeast_bind (countedAtLeast_map trunc128 (countedAtLeast_query _))
        (fun next => countedAtLeast_wotsChainHarvest l tr lf ch hstep (start + 1) steps next _)

private theorem countedAtLeast_wotsLeafPairs (l : Fin 5) (tr lf : Nat) (sk : SecretKey)
    (hd : Option (Fin 20 → BitVec 6)) :
    ∀ (rem pairIdx : Nat) (pks sig : Fin 20 → Bytes 16),
      CountedAtLeast (rem * 127) (wotsLeafPairs l tr lf sk hd rem pairIdx pks sig)
  | 0, _, _, _ => by
      dsimp only [wotsLeafPairs]
      simpa using countedAtLeast_pure _
  | rem + 1, pairIdx, pks, sig => by
      dsimp only [wotsLeafPairs]
      unfold hashPrf2Wots
      rw [show (rem + 1) * 127 = 1 + (63 + (63 + rem * 127)) by omega]
      refine countedAtLeast_bind (countedAtLeast_map splitPrf2 (countedAtLeast_query _)) fun s => ?_
      refine countedAtLeast_bind (countedAtLeast_wotsChainHarvest l tr lf _ _ 0 WOTS_MAX_STEP s.1 0#128) fun r0 => ?_
      refine countedAtLeast_bind (countedAtLeast_wotsChainHarvest l tr lf _ _ 0 WOTS_MAX_STEP s.2 0#128) fun r1 => ?_
      exact countedAtLeast_wotsLeafPairs l tr lf sk hd rem (pairIdx + 1) _ _

private theorem countedAtLeast_wotsLeafGen (l : Fin 5) (tr lf : Nat) (sk : SecretKey)
    (hd : Option (Fin 20 → BitVec 6)) :
    CountedAtLeast 1271 (wotsLeafGen l tr lf sk hd) := by
  dsimp only [wotsLeafGen]
  unfold WOTS_PAIRS hashWotsPk
  rw [show (1271 : Nat) = 10 * 127 + (1 + 0) by decide]
  refine countedAtLeast_bind (countedAtLeast_wotsLeafPairs l tr lf sk hd 10 0 _ _) fun ps => ?_
  refine countedAtLeast_bind (countedAtLeast_map trunc128 (countedAtLeast_query _)) fun _ => ?_
  exact countedAtLeast_pure _

private theorem countedAtLeast_xmssTreeRoot (l : Fin 5) (tr : Nat) (sk : SecretKey) :
    ∀ (h start : Nat),
      CountedAtLeast (2 ^ h * 1271 + (2 ^ h - 1)) (xmssTreeRoot l tr sk h start)
  | 0, start => by
      dsimp only [xmssTreeRoot]
      simpa using countedAtLeast_map Prod.fst (countedAtLeast_wotsLeafGen l tr start sk none)
  | h + 1, start => by
      dsimp only [xmssTreeRoot]
      unfold hashXmssNode
      have heq : 2 ^ (h + 1) * 1271 + (2 ^ (h + 1) - 1) =
          (2 ^ h * 1271 + (2 ^ h - 1)) + ((2 ^ h * 1271 + (2 ^ h - 1)) + 1) := by
        have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
        rw [pow_succ]; omega
      rw [heq]
      refine countedAtLeast_bind (countedAtLeast_xmssTreeRoot l tr sk h start) fun _ => ?_
      refine countedAtLeast_bind (countedAtLeast_xmssTreeRoot l tr sk h (start + 2 ^ h)) fun _ => ?_
      exact countedAtLeast_map trunc128 (countedAtLeast_query _)

/-- Every macro step `w3Expand sk q` spends at least `markedCost q` hash calls under `countedOracle`
(in particular, `.honestKeygen` spends `≥ Q_KG = 325,631` hash calls!). -/
theorem w3Expand_min_cost (sk : SecretKey) (q : MarkedDomain (Bytes SIG_BYTES))
    (c : QueryCache HashSpec) :
    ∀ z ∈ support ((simulateQ countedOracle (w3Expand sk q)).run.run c),
      markedCost q ≤ Multiplicative.toAdd z.1.2 := by
  cases q with
  | coin _ | honestSignBody _ _ _ _ _ =>
      intro z _; exact Nat.zero_le _
  | honestSignR m =>
      exact countedAtLeast_query (qR sk m) c
  | honestSignPow m r ctr =>
      exact countedAtLeast_query (w3QHmsg ctr m r) c
  | pub raw =>
      exact countedAtLeast_query raw c
  | honestKeygen =>
      exact countedAtLeast_xmssTreeRoot (4 : Fin 5) 0 sk 8 0 c

end ShrincsGolfCandidate.W3.Sec.SpecModel

#print axioms ShrincsGolfCandidate.W3.Sec.SpecModel.w3SplitHmsg
#print axioms ShrincsGolfCandidate.W3.Sec.SpecModel.w3SplitDigestC
#print axioms ShrincsGolfCandidate.W3.Sec.SpecModel.cpAccept_eq_pow_and_idx
#print axioms ShrincsGolfCandidate.W3.Sec.SpecModel.distinctIdx_of_cpAccept
#print axioms ShrincsGolfCandidate.W3.Sec.SpecModel.w3Config
#print axioms ShrincsGolfCandidate.W3.Sec.SpecModel.startsWithKeygen_exposedGame
#print axioms ShrincsGolfCandidate.W3.Sec.SpecModel.simulateQ_w3Expand_exposedGame
#print axioms ShrincsGolfCandidate.W3.Sec.SpecModel.w3Expand_min_cost
