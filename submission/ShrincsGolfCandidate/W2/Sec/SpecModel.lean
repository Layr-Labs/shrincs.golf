import ShrincsGolfCandidate.W2.Sec.BlindReduction
import ShrincsGolfCandidate.W2.Spec.Scheme

/-!
# Concrete Wave 2 Security Model & Selective-Disclosure Exposed Game (`SpecModel`)

Binds `BlindReduction` directly to `@math-opus`'s frozen Wave 2 specification (`W2/Spec/Scheme.lean`):
1. Exact bijective digest splitters `w2SplitHmsg` and `w2SplitDigestC`.
2. Finite circuit types (`W2WotsId`, `W2SecretPair`, `W2PublicSite`), topological parent graph
   (`w2Parents`, `w2ChildRoot`, `siteRank`), and query constructors (`w2QSecret`, `w2QSite`,
   `w2QDigestC`) with injectivity and domain-tag soundness.
3. Exact 262-source selective disclosure plan (`w2SignBodyPlan`) and `w2Config : BlindConfig`.
4. `sk`-independent `exposedGame : Adversary W2_SIZES → OracleComp (MarkedSpec (Bytes SIG_BYTES)) Bool`
   and macro expansion `w2Expand sk` with:
   - `hasReservedHonest_exposedGame` (trivial: starts immediately with `.honestKeygen`!)
   - `simulateQ_w2Expand_exposedGame` (`= specGameGivenSk sk adv`)
   - `w2Expand_min_cost` (for `BlindScheme.counted_expand_le_cut`).
-/

namespace ShrincsGolfCandidate.W2.Sec.SpecModel

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Sec.Occupancy
open ShrincsGolfCandidate.W2.Sec.FtsCoverage
open ShrincsGolfCandidate.W2.Sec.Events
open ShrincsGolfCandidate.W2.Sec.BlindCore
open ShrincsGolfCandidate.W2.Sec.BlindScheme
open ShrincsGolfCandidate.W2.Sec.BlindReduction
set_option linter.constructorNameAsVariable false

/-! ### 1. Exact Wave 2 Digest Bijections (`H_msg` and `digestC`) -/

def w2SplitHmsg : BitVec 256 ≃ BitVec 24 × Pos × ForsIdx × BitVec 76 where
  toFun y :=
    let r0 : BitVec 40 := y.extractLsb' 24 40
    let r1 : BitVec 20 := y.extractLsb' 108 20
    let r2 : BitVec 8 := y.extractLsb' 184 8
    let r3 : BitVec 8 := y.extractLsb' 248 8
    let rest : BitVec 76 := BitVec.cast (by decide) (leCat r0 (leCat r1 (leCat r2 r3)))
    (powVal y, hmsgPos y, hmsgForsIdx y, rest)
  invFun := fun (p, pos, idxs, rest) =>
    let r0 : BitVec 40 := rest.extractLsb' 0 40
    let r1 : BitVec 20 := rest.extractLsb' 40 20
    let r2 : BitVec 8 := rest.extractLsb' 60 8
    let r3 : BitVec 8 := rest.extractLsb' 68 8
    let w0 : BitVec 64 := leCat p r0
    let w1 : BitVec 64 := leCat pos r1
    let w2 : BitVec 64 := leCat (leCatVec (fun j : Fin 4 => idxs ⟨j.val, by omega⟩)) r2
    let w3 : BitVec 64 := leCat (leCatVec (fun j : Fin 4 => idxs ⟨j.val + 4, by omega⟩)) r3
    BitVec.cast (by decide) (leCat (leCat w0 w1) (leCat w2 w3))
  left_inv y := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb', powVal, hmsgPos]
    by_cases h128 : i < 128
    · by_cases h64 : i < 64
      · by_cases h24 : i < 24
        · simp [h128, h64, h24]
        · have hsub : i - 24 < 40 := by omega
          have hadd : 24 + (i - 24) = i := by omega
          simp [h128, h64, h24, hsub, hadd]
      · by_cases h107 : i - 64 < 44
        · have hadd : 64 + (i - 64) = i := by omega
          simp [h128, h64, h107, hadd]
        · have hlt21 : i - 64 - 44 < 20 := by omega
          have hge40 : ¬ (40 + (i - 64 - 44) < 40) := by omega
          have hsub40 : 40 + (i - 64 - 44) - 40 = i - 64 - 44 := by omega
          have hadd : 108 + (i - 64 - 44) = i := by omega
          simp [h128, h64, h107, hlt21, hge40, hsub40, hadd]
    · by_cases h256 : i < 256
      · by_cases h192 : i - 128 < 64
        · by_cases h184 : i - 128 < 4 * 14
          · have hj : (i - 128) / 14 < 4 := by omega
            have hmod : (i - 128) % 14 < 14 := by omega
            have hadd : 128 + 14 * ((i - 128) / 14) + (i - 128) % 14 = i := by omega
            simp only [h128, ↓reduceIte, h192, h184, getLsbD_leCatVec, dite_true, hmsgForsIdx,
              hj, BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and, hadd]
            exact fun _ => trivial
          · have hlt8 : i - 128 - 4 * 14 < 8 := by omega
            have hge40 : ¬ (60 + (i - 128 - 4 * 14) < 40) := by omega
            have hge21 : ¬ (60 + (i - 128 - 4 * 14) - 40 < 20) := by omega
            have hlt8' : 60 + (i - 128 - 4 * 14) - 40 - 20 < 8 := by omega
            have hadd : 184 + (60 + (i - 128 - 4 * 14) - 40 - 20) = i := by omega
            simp [h128, h192, h184, hlt8, hge40, hge21, hlt8', hadd]
        · by_cases h248 : i - 128 - 64 < 4 * 14
          · have hj : ¬ ((i - 128 - 64) / 14 + 4 < 4) := by omega
            have hmod : (i - 128 - 64) % 14 < 14 := by omega
            have hsub4 : (i - 128 - 64) / 14 + 4 - 4 = (i - 128 - 64) / 14 := by omega
            have hadd : 192 + 14 * ((i - 128 - 64) / 14) + (i - 128 - 64) % 14 = i := by omega
            simp only [h128, ↓reduceIte, h192, h248, getLsbD_leCatVec, dite_true, hmsgForsIdx,
              hj, hsub4, BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and, hadd]
            exact fun _ => trivial
          · have hlt8 : i - 128 - 64 - 4 * 14 < 8 := by omega
            have hge40 : ¬ (68 + (i - 128 - 64 - 4 * 14) < 40) := by omega
            have hge21 : ¬ (68 + (i - 128 - 64 - 4 * 14) - 40 < 20) := by omega
            have hge8 : ¬ (68 + (i - 128 - 64 - 4 * 14) - 40 - 20 < 8) := by omega
            have hlt8' : 68 + (i - 128 - 64 - 4 * 14) - 40 - 20 - 8 < 8 := by omega
            have hadd : 248 + (68 + (i - 128 - 64 - 4 * 14) - 40 - 20 - 8) = i := by omega
            simp [h128, h192, h248, hlt8, hge40, hge21, hge8, hlt8', hadd]
      · have hge64 : ¬ (i - 128 < 64) := by omega
        have hge56 : ¬ (i - 128 - 64 < 4 * 14) := by omega
        have hge8 : ¬ (i - 128 - 64 - 4 * 14 < 8) := by omega
        simp [h128, hge64, hge56, hge8, show ¬ (i < 256) from h256]
  right_inv := fun (p, pos, idxs, rest) => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [powVal, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
      by_cases hi : i < 24 <;> simp [hi, show i < 24 → i < 128 by omega, show i < 24 → i < 64 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [hmsgPos, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
      by_cases hi : i < 44
      · have h1 : 64 + i < 128 := by omega
        have h2 : ¬ (64 + i < 64) := by omega
        have h3 : 64 + i - 64 = i := by omega
        simp [hi, h1, h2, h3]
      · simp [hi]
    · funext t
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [hmsgForsIdx]
      by_cases ht : t.val < 4
      · simp only [ht, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
        by_cases hi : i < 14
        · have h1 : ¬ (128 + 14 * t.val + i < 128) := by omega
          have h2 : 128 + 14 * t.val + i - 128 < 64 := by omega
          have h3 : 128 + 14 * t.val + i - 128 < 4 * 14 := by omega
          have hfin : (⟨(128 + 14 * t.val + i - 128) / 14, by omega⟩ : Fin 8) = t :=
            Fin.ext (by dsimp only; omega)
          have hmod : (128 + 14 * t.val + i - 128) % 14 = i := by omega
          simp only [hi, decide_true, Bool.true_and, h1, ↓reduceIte, h2, h3, getLsbD_leCatVec,
            dite_true, hmod]
          rw [hfin]; exact fun _ => rfl
        · simp [hi]
      · simp only [ht, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
        by_cases hi : i < 14
        · have h1 : ¬ (192 + 14 * (t.val - 4) + i < 128) := by omega
          have h2 : ¬ (192 + 14 * (t.val - 4) + i - 128 < 64) := by omega
          have h3 : 192 + 14 * (t.val - 4) + i - 128 - 64 < 4 * 14 := by omega
          have hfin : (⟨(192 + 14 * (t.val - 4) + i - 128 - 64) / 14 + 4, by omega⟩ : Fin 8) = t :=
            Fin.ext (by dsimp only; omega)
          have hmod : (192 + 14 * (t.val - 4) + i - 128 - 64) % 14 = i := by omega
          simp only [hi, decide_true, Bool.true_and, h1, ↓reduceIte, h2, h3, getLsbD_leCatVec,
            dite_true, hmod]
          rw [hfin]; exact fun _ => rfl
        · simp [hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb']
      by_cases h40 : i < 40
      · have h1 : 24 + i < 128 := by omega
        have h2 : 24 + i < 64 := by omega
        have h3 : ¬ (24 + i < 24) := by omega
        have hsub : 24 + i - 24 = i := by omega
        simp [h40, h1, h2, h3, hsub]
      · by_cases h61 : i - 40 < 20
        · have h1 : 108 + (i - 40) < 128 := by omega
          have h2 : ¬ (108 + (i - 40) < 64) := by omega
          have h3 : ¬ (108 + (i - 40) - 64 < 44) := by omega
          have hsub : 108 + (i - 40) - 64 - 44 = i - 40 := by omega
          have hrec : 40 + (i - 40) = i := by omega
          simp [h40, h61, h1, h2, h3, hsub, hrec]
        · by_cases h69 : i - 40 - 20 < 8
          · have h1 : ¬ (184 + (i - 40 - 20) < 128) := by omega
            have h2 : 184 + (i - 40 - 20) - 128 < 64 := by omega
            have h3 : ¬ (184 + (i - 40 - 20) - 128 < 4 * 14) := by omega
            have hsub : 184 + (i - 40 - 20) - 128 - 4 * 14 = i - 40 - 20 := by omega
            have hrec : 60 + (i - 40 - 20) = i := by omega
            simp [h40, h61, h69, h1, h2, h3, hsub, hrec]
          · by_cases h77 : i < 76
            · have hlt8 : i - 40 - 20 - 8 < 8 := by omega
              have h1 : ¬ (248 + (i - 40 - 20 - 8) < 128) := by omega
              have h2 : ¬ (248 + (i - 40 - 20 - 8) - 128 < 64) := by omega
              have h3 : ¬ (248 + (i - 40 - 20 - 8) - 128 - 64 < 4 * 14) := by omega
              have hsub : 248 + (i - 40 - 20 - 8) - 128 - 64 - 4 * 14 = i - 40 - 20 - 8 := by omega
              have hrec : 68 + (i - 40 - 20 - 8) = i := by omega
              simp [h40, h61, h69, hlt8, h1, h2, h3, hsub, hrec]
            · have hge8 : ¬ (i - 40 - 20 - 8 < 8) := by omega
              simp [h40, h61, h69, hge8, show ¬ (i < 76) from h77]

@[simp] theorem w2SplitHmsg_pow (y : BitVec 256) : (w2SplitHmsg y).1 = powVal y := rfl
@[simp] theorem w2SplitHmsg_pos (y : BitVec 256) : (w2SplitHmsg y).2.1 = hmsgPos y := rfl
@[simp] theorem w2SplitHmsg_idxs (y : BitVec 256) : (w2SplitHmsg y).2.2.1 = hmsgForsIdx y := rfl
@[simp] theorem w2SplitHmsg_powOk (y : BitVec 256) : powOk (w2SplitHmsg y).1 = powGood y := rfl

def w2SplitDigestC : BitVec 256 ≃ BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128 where
  toFun y :=
    let b0 : BitVec 8 := leCat (wotsB0Lo y) (wotsB0Hi y)
    (b0, wotsDigit y, y.extractLsb' 128 128)
  invFun := fun (b0, digits, hi128) =>
    let w0 : BitVec 64 := leCat (leCatVec (fun j : Fin 10 => digits ⟨j.val, by omega⟩)) (b0.extractLsb' 0 4)
    let w1 : BitVec 64 := leCat (leCatVec (fun j : Fin 10 => digits ⟨j.val + 10, by omega⟩)) (b0.extractLsb' 4 4)
    BitVec.cast (by decide) (leCat (leCat w0 w1) hi128)
  left_inv y := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb', wotsB0Lo, wotsB0Hi]
    by_cases h128 : i < 128
    · by_cases h64 : i < 64
      · by_cases h60 : i < 10 * 6
        · have hj : i / 6 < 10 := by omega
          have hmod : i % 6 < 6 := by omega
          have hrec : 6 * (i / 6) + i % 6 = i := by omega
          simp only [h128, ↓reduceIte, h64, h60, getLsbD_leCatVec, dite_true, wotsDigit,
            hj, BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and, hrec]
          exact fun _ => trivial
        · have hlt4 : i - 10 * 6 < 4 := by omega
          have hadd : 60 + (i - 10 * 6) = i := by omega
          simp [h128, h64, h60, hlt4, hadd]
      · by_cases h124 : i - 64 < 10 * 6
        · have hj : ¬ ((i - 64) / 6 + 10 < 10) := by omega
          have hmod : (i - 64) % 6 < 6 := by omega
          have hsub10 : (i - 64) / 6 + 10 - 10 = (i - 64) / 6 := by omega
          have hrec : 64 + 6 * ((i - 64) / 6) + (i - 64) % 6 = i := by omega
          simp only [h128, ↓reduceIte, h64, h124, getLsbD_leCatVec, dite_true, wotsDigit,
            hj, hsub10, BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and, hrec]
          exact fun _ => trivial
        · have hlt4 : i - 64 - 10 * 6 < 4 := by omega
          have hge4 : ¬ (4 + (i - 64 - 10 * 6) < 4) := by omega
          have hsub4 : 4 + (i - 64 - 10 * 6) - 4 = i - 64 - 10 * 6 := by omega
          have hadd : 124 + (i - 64 - 10 * 6) = i := by omega
          simp [h128, h64, h124, hlt4, hge4, hsub4, hadd]
    · by_cases h256 : i < 256
      · have hlt128 : i - 128 < 128 := by omega
        have hadd : 128 + (i - 128) = i := by omega
        simp [h128, hlt128, hadd]
      · have hge128 : ¬ (i - 128 < 128) := by omega
        simp [h128, hge128, show ¬ (i < 256) from h256]
  right_inv := fun (b0, digits, hi128) => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [getLsbD_leCat, wotsB0Lo, wotsB0Hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast]
      by_cases h4 : i < 4
      · have h1 : 60 + i < 128 := by omega
        have h2 : 60 + i < 64 := by omega
        have h3 : ¬ (60 + i < 10 * 6) := by omega
        have hsub : 60 + i - 10 * 6 = i := by omega
        simp [h4, h1, h2, h3, hsub]
      · by_cases h8 : i < 8
        · have hlt4 : i - 4 < 4 := by omega
          have h1 : 124 + (i - 4) < 128 := by omega
          have h2 : ¬ (124 + (i - 4) < 64) := by omega
          have h3 : ¬ (124 + (i - 4) - 64 < 10 * 6) := by omega
          have hsub : 124 + (i - 4) - 64 - 10 * 6 = i - 4 := by omega
          have hrec : 4 + (i - 4) = i := by omega
          simp [h4, hlt4, h1, h2, h3, hsub, hrec]
        · have hge4 : ¬ (i - 4 < 4) := by omega
          simp [h4, hge4, show ¬ (i < 8) from h8]
    · funext j
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [wotsDigit]
      by_cases hj : j.val < 10
      · simp only [hj, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
        by_cases hi : i < 6
        · have h1 : 6 * j.val + i < 128 := by omega
          have h2 : 6 * j.val + i < 64 := by omega
          have h3 : 6 * j.val + i < 10 * 6 := by omega
          have hfin : (⟨(6 * j.val + i) / 6, by omega⟩ : Fin 20) = j := Fin.ext (by dsimp only; omega)
          have hmod : (6 * j.val + i) % 6 = i := by omega
          simp only [hi, decide_true, Bool.true_and, h1, ↓reduceIte, h2, h3, getLsbD_leCatVec,
            dite_true, hmod]
          rw [hfin]; exact fun _ => rfl
        · simp [hi]
      · simp only [hj, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
        by_cases hi : i < 6
        · have h1 : 64 + 6 * (j.val - 10) + i < 128 := by omega
          have h2 : ¬ (64 + 6 * (j.val - 10) + i < 64) := by omega
          have h3 : 64 + 6 * (j.val - 10) + i - 64 < 10 * 6 := by omega
          have hfin : (⟨(64 + 6 * (j.val - 10) + i - 64) / 6 + 10, by omega⟩ : Fin 20) = j :=
            Fin.ext (by dsimp only; omega)
          have hmod : (64 + 6 * (j.val - 10) + i - 64) % 6 = i := by omega
          simp only [hi, decide_true, Bool.true_and, h1, ↓reduceIte, h2, h3, getLsbD_leCatVec,
            dite_true, hmod]
          rw [hfin]; exact fun _ => rfl
        · simp [hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat]
      by_cases hi : i < 128
      · have h1 : ¬ (128 + i < 128) := by omega
        have hsub : 128 + i - 128 = i := by omega
        simp [hi, h1, hsub]
      · simp [hi]

@[simp] theorem w2SplitDigestC_digits (y : BitVec 256) : (w2SplitDigestC y).2.1 = wotsDigit y := rfl

theorem w2SplitDigestC_b0_zero (y : BitVec 256) :
    (w2SplitDigestC y).1 = 0#8 ↔ wotsB0Zero y = true := by
  change leCat (wotsB0Lo y) (wotsB0Hi y) = 0#8 ↔ ((wotsB0Lo y == 0#4) && (wotsB0Hi y == 0#4)) = true
  have hzero : (0#8 : BitVec 8) = leCat (0#4) (0#4) := by decide
  rw [hzero, leCat_inj]
  simp

theorem w2SplitDigestC_sum_eq (y : BitVec 256) :
    (∑ j : Fin 20, (wotsDigit y j).toNat) = wotsDigitSum y := by
  have hfold : ∀ (l : List (Fin 20)) (acc : Nat),
      l.foldl (fun a j => a + (wotsDigit y j).toNat) acc =
        acc + (l.map fun j => (wotsDigit y j).toNat).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        omega
  unfold wotsDigitSum
  rw [hfold, Nat.zero_add]
  change (Finset.univ : Finset (Fin 20)).sum (fun j => (wotsDigit y j).toNat) = _
  rw [← List.sum_toFinset _ (List.nodup_finRange 20)]
  congr 1

/-! ### 2. Concrete Finite Circuit Types & Topological Parent Graph -/

abbrev W2TreeIdx (l : Fin 5) := Fin (2 ^ layerTreeBits l)
abbrev W2LeafIdx (l : Fin 5) := Fin (2 ^ layerHeight l)
abbrev W2WotsId := (l : Fin 5) × W2TreeIdx l × W2LeafIdx l

inductive W2SecretPair where
  | wots (wid : W2WotsId) (pairIdx : Fin 10)
  | fors (pos : BitVec 44) (t : Fin 8) (pairIdx : Fin 8192)
  deriving DecidableEq

inductive W2PublicSite where
  | forsLeaf (pos : BitVec 44) (t : Fin 8) (leafIdx : Fin 16384)
  | forsNode (pos : BitVec 44) (t : Fin 8) (lvl : Fin 14) (nodeIdx : Fin (2 ^ (13 - lvl.val)))
  | forsRoots (pos : BitVec 44)
  | chain (wid : W2WotsId) (chainIdx : Fin 20) (step : Fin 63)
  | wotsPk (wid : W2WotsId)
  | xmssNode (l : Fin 5) (treeIdx : W2TreeIdx l) (lvl : Fin (layerHeight l))
      (nodeIdx : Fin (2 ^ (layerHeight l - 1 - lvl.val)))
  deriving DecidableEq

abbrev W2Source := (W2SecretPair × Bool) ⊕ W2PublicSite

private def w2SecretPairEquiv :
    W2SecretPair ≃ (W2WotsId × Fin 10) ⊕ (BitVec 44 × Fin 8 × Fin 8192) where
  toFun
    | .wots wid pr => .inl (wid, pr)
    | .fors pos t pr => .inr (pos, t, pr)
  invFun
    | .inl (wid, pr) => .wots wid pr
    | .inr (pos, t, pr) => .fors pos t pr
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl

instance : Fintype W2SecretPair := Fintype.ofEquiv _ w2SecretPairEquiv.symm

private def w2PublicSiteEquiv :
    W2PublicSite ≃
      (((BitVec 44 × Fin 8 × Fin 16384) ⊕
        (BitVec 44 × Fin 8 × (lvl : Fin 14) × Fin (2 ^ (13 - lvl.val)))) ⊕
       (BitVec 44 ⊕ (W2WotsId × Fin 20 × Fin 63))) ⊕
      (W2WotsId ⊕
        ((l : Fin 5) × W2TreeIdx l × (lvl : Fin (layerHeight l)) ×
          Fin (2 ^ (layerHeight l - 1 - lvl.val)))) where
  toFun
    | .forsLeaf pos t lf => .inl (.inl (.inl (pos, t, lf)))
    | .forsNode pos t lvl idx => .inl (.inl (.inr (pos, t, ⟨lvl, idx⟩)))
    | .forsRoots pos => .inl (.inr (.inl pos))
    | .chain wid ch st => .inl (.inr (.inr (wid, ch, st)))
    | .wotsPk wid => .inr (.inl wid)
    | .xmssNode l tr lvl idx => .inr (.inr ⟨l, tr, lvl, idx⟩)
  invFun
    | .inl (.inl (.inl (pos, t, lf))) => .forsLeaf pos t lf
    | .inl (.inl (.inr (pos, t, ⟨lvl, idx⟩))) => .forsNode pos t lvl idx
    | .inl (.inr (.inl pos)) => .forsRoots pos
    | .inl (.inr (.inr (wid, ch, st))) => .chain wid ch st
    | .inr (.inl wid) => .wotsPk wid
    | .inr (.inr ⟨l, tr, lvl, idx⟩) => .xmssNode l tr lvl idx
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (((⟨_, _, _⟩ | ⟨_, _, ⟨_, _⟩⟩) | (_ | ⟨_, _, _⟩)) | (_ | ⟨_, _, _, _⟩)) <;> rfl

instance : Fintype W2PublicSite := Fintype.ofEquiv _ w2PublicSiteEquiv.symm

def w2PosOfWots0 (tr : W2TreeIdx ⟨0, by omega⟩) (lf : W2LeafIdx ⟨0, by omega⟩) : BitVec 44 :=
  BitVec.ofNat 44 (tr.val * 2 ^ 9 + lf.val)

def w2ChildTreeIdx (l : Fin 4) (tr : W2TreeIdx l.succ) (lf : W2LeafIdx l.succ) :
    W2TreeIdx l.castSucc :=
  ⟨tr.val * 2 ^ layerHeight l.succ + lf.val, by
    fin_cases l
    · have h1 := tr.isLt; have h2 := lf.isLt
      change tr.val < 2 ^ 26 at h1; change lf.val < 2 ^ 9 at h2
      change tr.val * 2 ^ 9 + lf.val < 2 ^ 35; omega
    · have h1 := tr.isLt; have h2 := lf.isLt
      change tr.val < 2 ^ 17 at h1; change lf.val < 2 ^ 9 at h2
      change tr.val * 2 ^ 9 + lf.val < 2 ^ 26; omega
    · have h1 := tr.isLt; have h2 := lf.isLt
      change tr.val < 2 ^ 8 at h1; change lf.val < 2 ^ 9 at h2
      change tr.val * 2 ^ 9 + lf.val < 2 ^ 17; omega
    · have h1 := tr.isLt; have h2 := lf.isLt
      change tr.val < 2 ^ 0 at h1; change lf.val < 2 ^ 8 at h2
      change tr.val * 2 ^ 8 + lf.val < 2 ^ 8; omega⟩

theorem w2PosOfWots0_pos (pos : BitVec 44) :
    w2PosOfWots0
      ⟨layerTreeIdx pos ⟨0, by omega⟩, layerTreeIdx_lt pos ⟨0, by omega⟩⟩
      ⟨layerLeafIdx pos ⟨0, by omega⟩, layerLeafIdx_lt pos ⟨0, by omega⟩⟩ = pos := by
  apply BitVec.eq_of_toNat_eq
  simp only [w2PosOfWots0, BitVec.toNat_ofNat, layerTreeIdx, layerLeafIdx, layerPos, layerPosShift,
    layerHeight, Nat.pow_zero, Nat.div_one]
  have hdiv : pos.toNat / 2 ^ 9 * 2 ^ 9 + pos.toNat % 2 ^ 9 = pos.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod pos.toNat (2 ^ 9)
  rw [hdiv, Nat.mod_eq_of_lt pos.isLt]

theorem w2ChildTreeIdx_pos (pos : BitVec 44) (l : Fin 4) :
    (w2ChildTreeIdx l
      ⟨layerTreeIdx pos l.succ, layerTreeIdx_lt pos l.succ⟩
      ⟨layerLeafIdx pos l.succ, layerLeafIdx_lt pos l.succ⟩).val =
      layerTreeIdx pos l.castSucc := by
  dsimp only [w2ChildTreeIdx]
  have h1 : layerTreeIdx pos l.succ * 2 ^ layerHeight l.succ + layerLeafIdx pos l.succ =
      layerPos pos l.succ := by
    simp only [layerTreeIdx, layerLeafIdx]
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [h1]
  fin_cases l <;>
    simp [layerPos, layerTreeIdx, layerPosShift, layerHeight, Nat.div_div_eq_div_mul]

/-- FORS sites: every tree lives in the uniform height-14 site frame (`forsLeaf … Fin 16384`,
`forsNode … Fin 14 …`). The root of tree `t` is the leftmost node of level `forsHm1 t` (level `13`
for the six tall trees, level `12` for the two short trees). For a short tree the remaining frame
sites (leaves `≥ 8192`, the right half of every level, level `13`) are never touched by the honest
computation. -/
def w2Parents : W2PublicSite → List W2Source
  | .forsLeaf pos t lf =>
      [.inl (.fors pos t ⟨lf.val / 2, by omega⟩, lf.val % 2 == 1)]
  | .forsNode pos t lvl idx =>
      if h0 : lvl.val = 0 then
        have hlt : idx.val < 2 ^ 13 := by
          have := idx.isLt
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
        [.inr (.forsLeaf pos t ⟨2 * idx.val, by omega⟩),
         .inr (.forsLeaf pos t ⟨2 * idx.val + 1, by omega⟩)]
      else
        let lvl' : Fin 14 := ⟨lvl.val - 1, by omega⟩
        have hpow : 2 * 2 ^ (13 - lvl.val) = 2 ^ (13 - lvl'.val) := by
          have hk : 13 - lvl'.val = (13 - lvl.val) + 1 := by dsimp [lvl']; omega
          rw [hk, pow_succ, Nat.mul_comm]
        [.inr (.forsNode pos t lvl' ⟨2 * idx.val, by have := idx.isLt; omega⟩),
         .inr (.forsNode pos t lvl' ⟨2 * idx.val + 1, by have := idx.isLt; omega⟩)]
  | .forsRoots pos =>
      (List.finRange 8).map fun t =>
        .inr (.forsNode pos t ⟨forsHm1 t, Nat.lt_succ_of_le (forsHm1_le t)⟩ ⟨0, Nat.two_pow_pos _⟩)
  | .chain wid ch st =>
      if h0 : st.val = 0 then
        [.inl (.wots wid ⟨ch.val / 2, by omega⟩, ch.val % 2 == 1)]
      else
        [.inr (.chain wid ch ⟨st.val - 1, by omega⟩)]
  | .wotsPk wid =>
      (List.finRange 20).map fun j => .inr (.chain wid j ⟨62, by omega⟩)
  | .xmssNode l tr lvl idx =>
      if h0 : lvl.val = 0 then
        have hpow : 2 * 2 ^ (layerHeight l - 1 - lvl.val) = 2 ^ layerHeight l := by
          have hl : layerHeight l ≥ 1 := by fin_cases l <;> decide
          have hk : layerHeight l = (layerHeight l - 1 - lvl.val) + 1 := by omega
          conv_rhs => rw [hk, pow_succ, Nat.mul_comm]
        [.inr (.wotsPk ⟨l, tr, ⟨2 * idx.val, by have := idx.isLt; omega⟩⟩),
         .inr (.wotsPk ⟨l, tr, ⟨2 * idx.val + 1, by have := idx.isLt; omega⟩⟩)]
      else
        let lvl' : Fin (layerHeight l) := ⟨lvl.val - 1, by omega⟩
        have hpow : 2 * 2 ^ (layerHeight l - 1 - lvl.val) = 2 ^ (layerHeight l - 1 - lvl'.val) := by
          have hk : layerHeight l - 1 - lvl'.val = (layerHeight l - 1 - lvl.val) + 1 := by
            dsimp [lvl']; omega
          rw [hk, pow_succ, Nat.mul_comm]
        [.inr (.xmssNode l tr lvl' ⟨2 * idx.val, by have := idx.isLt; omega⟩),
         .inr (.xmssNode l tr lvl' ⟨2 * idx.val + 1, by have := idx.isLt; omega⟩)]

private theorem layerHeight_pos (l : Fin 5) : 0 < layerHeight l := by
  fin_cases l <;> decide

def w2ChildRoot : W2WotsId → W2Source
  | ⟨⟨0, _⟩, tr, lf⟩ => .inr (.forsRoots (w2PosOfWots0 tr lf))
  | ⟨⟨l + 1, hl⟩, tr, lf⟩ =>
      let lPrev : Fin 4 := ⟨l, by omega⟩
      let lChild : Fin 5 := lPrev.castSucc
      have hsucc : (⟨l + 1, hl⟩ : Fin 5) = lPrev.succ := rfl
      let ctr := w2ChildTreeIdx lPrev (hsucc ▸ tr) (hsucc ▸ lf)
      let topLvl : Fin (layerHeight lChild) :=
        ⟨layerHeight lChild - 1, Nat.sub_lt (layerHeight_pos lChild) Nat.one_pos⟩
      .inr (.xmssNode lChild ctr topLvl ⟨0, by simp [topLvl]⟩)

def siteRank : W2PublicSite → Nat
  | .forsLeaf _ _ _ => 0
  | .forsNode _ _ lvl _ => lvl.val + 1
  | .forsRoots _ => 15
  | .chain _ _ st => st.val
  | .wotsPk _ => 63
  | .xmssNode _ _ lvl _ => 64 + lvl.val

theorem siteRank_lt_of_parent {v u : W2PublicSite} (hu : Sum.inr u ∈ w2Parents v) :
    siteRank u < siteRank v := by
  cases v with
  | forsLeaf pos t lf => simp [w2Parents] at hu
  | forsNode pos t lvl idx =>
      dsimp only [w2Parents] at hu
      split_ifs at hu with h0
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at hu
        rcases hu with rfl | rfl <;> simp [siteRank]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at hu
        rcases hu with rfl | rfl <;> simp [siteRank] <;> omega
  | forsRoots pos =>
      simp only [w2Parents, List.mem_map, Sum.inr.injEq] at hu
      obtain ⟨t, _, rfl⟩ := hu
      have := forsHm1_le t
      simp only [siteRank]; omega
  | chain wid ch st =>
      dsimp only [w2Parents] at hu
      split_ifs at hu with h0
      · simp at hu
      · simp only [List.mem_singleton, Sum.inr.injEq] at hu
        subst hu; simp [siteRank]; omega
  | wotsPk wid =>
      simp only [w2Parents, List.mem_map, Sum.inr.injEq] at hu
      obtain ⟨_, _, rfl⟩ := hu; simp [siteRank]
  | xmssNode l tr lvl idx =>
      dsimp only [w2Parents] at hu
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

def w2QSecret (sk : SecretKey) : W2SecretPair → Query
  | .wots ⟨l, tr, lf⟩ pr =>
      qPrf2Wots (layerByte l) (addr48 tr.val) (addr16 lf.val) (addr16 pr.val) sk
  | .fors pos t pr =>
      qPrf2Fors (pos48 pos) (addr16 t.val) (addr16 pr.val) sk

def w2QSite : W2PublicSite → List (Bytes 16) → Query
  | .forsLeaf pos t lf, xs =>
      qForsLeaf (pos48 pos) (addr16 t.val) (addr16 lf.val) (xs.getD 0 0#128)
  | .forsNode pos t lvl idx, xs =>
      qForsNode (pos48 pos) (addr16 t.val) (addr16 (lvl.val + 1)) (addr16 idx.val)
        (xs.getD 0 0#128) (xs.getD 1 0#128)
  | .forsRoots pos, xs =>
      qForsRoots (pos48 pos) (fun t : Fin 8 => xs.getD t.val 0#128)
  | .chain ⟨l, tr, lf⟩ ch st, xs =>
      qChain (layerByte l) (addr48 tr.val) (addr16 lf.val) (addr16 ch.val) (addr16 st.val)
        (xs.getD 0 0#128)
  | .wotsPk ⟨l, tr, lf⟩, xs =>
      qWotsPk (layerByte l) (addr48 tr.val) (addr16 lf.val) (fun j : Fin 20 => xs.getD j.val 0#128)
  | .xmssNode l tr lvl idx, xs =>
      qXmssNode (layerByte l) (addr48 tr.val) (addr16 (lvl.val + 1)) (addr16 idx.val)
        (xs.getD 0 0#128) (xs.getD 1 0#128)

def w2QDigestC (wid : W2WotsId) (msgRoot : Bytes 16) (ctr : Bytes 3) : Query :=
  qDigestC (layerByte wid.1) (addr48 wid.2.1.val) (addr16 wid.2.2.val) msgRoot ctr

def w2DomainOf (q : Query) : DomainTag :=
  let tag := queryTag q
  if tag == TAG_R || tag == TAG_PRF2_WOTS || tag == TAG_PRF2_FORS then .skKeyed
  else if tag == TAG_HMSG then .hmsg
  else if tag == TAG_DIGESTC then .digestC
  else if tag == TAG_CHAIN || tag == TAG_WOTSPK || tag == TAG_XMSS_NODE ||
          tag == TAG_FORS_LEAF || tag == TAG_FORS_NODE || tag == TAG_FORS_ROOTS then .circuit
  else .other

@[simp] theorem w2DomainOf_qR (sk m) : w2DomainOf (qR sk m) = .skKeyed := by
  simp [w2DomainOf, TAG_R]

@[simp] theorem w2DomainOf_qHmsg (c m r) : w2DomainOf (qHmsg c m r) = .hmsg := by
  simp [w2DomainOf, TAG_HMSG, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_FORS]

@[simp] theorem w2DomainOf_w2QSecret (sk sp) : w2DomainOf (w2QSecret sk sp) = .skKeyed := by
  cases sp with
  | wots wid pr => rcases wid with ⟨l, tr, lf⟩; simp [w2QSecret, w2DomainOf, TAG_PRF2_WOTS]
  | fors pos t pr => simp [w2QSecret, w2DomainOf, TAG_PRF2_FORS]

@[simp] theorem w2DomainOf_w2QDigestC (wid m c) : w2DomainOf (w2QDigestC wid m c) = .digestC := by
  simp [w2QDigestC, w2DomainOf, TAG_DIGESTC, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_FORS, TAG_HMSG]

@[simp] theorem w2DomainOf_w2QSite (v xs) : w2DomainOf (w2QSite v xs) = .circuit := by
  cases v with
  | forsLeaf _ _ _ =>
      simp [w2QSite, w2DomainOf, TAG_FORS_LEAF, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_FORS, TAG_HMSG, TAG_DIGESTC]
  | forsNode _ _ _ _ =>
      simp [w2QSite, w2DomainOf, TAG_FORS_NODE, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_FORS, TAG_HMSG, TAG_DIGESTC]
  | forsRoots _ =>
      simp [w2QSite, w2DomainOf, TAG_FORS_ROOTS, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_FORS, TAG_HMSG, TAG_DIGESTC]
  | chain wid _ _ =>
      rcases wid with ⟨l, tr, lf⟩
      simp [w2QSite, w2DomainOf, TAG_CHAIN, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_FORS, TAG_HMSG, TAG_DIGESTC]
  | wotsPk wid =>
      rcases wid with ⟨l, tr, lf⟩
      simp [w2QSite, w2DomainOf, TAG_WOTSPK, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_FORS, TAG_HMSG, TAG_DIGESTC]
  | xmssNode _ _ _ _ =>
      simp [w2QSite, w2DomainOf, TAG_XMSS_NODE, TAG_R, TAG_PRF2_WOTS, TAG_PRF2_FORS, TAG_HMSG, TAG_DIGESTC]

theorem w2QSecret_inj {sk₁ sk₂ : SecretKey} {sp₁ sp₂ : W2SecretPair} :
    w2QSecret sk₁ sp₁ = w2QSecret sk₂ sp₂ ↔ sk₁ = sk₂ ∧ sp₁ = sp₂ := by
  constructor
  · intro h
    cases sp₁ with
    | wots wid₁ pr₁ =>
        rcases wid₁ with ⟨l₁, tr₁, lf₁⟩
        cases sp₂ with
        | wots wid₂ pr₂ =>
            rcases wid₂ with ⟨l₂, tr₂, lf₂⟩
            simp only [w2QSecret, qPrf2Wots_inj] at h
            obtain ⟨hl, htr, hlf, hpr, hsk⟩ := h
            obtain rfl := layerByte_inj hl
            have htr' := addr48_inj_lt (lt_of_lt_of_le tr₁.isLt (layerTreeBits_le_48 l₁))
              (lt_of_lt_of_le tr₂.isLt (layerTreeBits_le_48 l₁)) htr
            have hlf' := addr16_inj_lt (lt_of_lt_of_le lf₁.isLt (layerHeight_le_16 l₁))
              (lt_of_lt_of_le lf₂.isLt (layerHeight_le_16 l₁)) hlf
            have hpr' := addr16_inj_lt (by omega) (by omega) hpr
            exact ⟨hsk, by
              congr 1
              · exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext htr') (Fin.ext hlf')))
              · exact Fin.ext hpr'⟩
        | fors pos₂ t₂ pr₂ =>
            have ht := congrArg queryTag h
            simp [w2QSecret, TAG_PRF2_WOTS, TAG_PRF2_FORS] at ht
    | fors pos₁ t₁ pr₁ =>
        cases sp₂ with
        | wots wid₂ pr₂ =>
            rcases wid₂ with ⟨l₂, tr₂, lf₂⟩
            have ht := congrArg queryTag h
            simp [w2QSecret, TAG_PRF2_WOTS, TAG_PRF2_FORS] at ht
        | fors pos₂ t₂ pr₂ =>
            simp only [w2QSecret, qPrf2Fors_inj] at h
            obtain ⟨hp, ht, hpr, hsk⟩ := h
            exact ⟨hsk, by
              congr 1
              · exact pos48_inj hp
              · exact Fin.ext (addr16_inj_lt (by omega) (by omega) ht)
              · exact Fin.ext (addr16_inj_lt (by omega) (by omega) hpr)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem w2QDigestC_inj {w₁ w₂ : W2WotsId} {m₁ m₂ : Bytes 16} {c₁ c₂ : Bytes 3} :
    w2QDigestC w₁ m₁ c₁ = w2QDigestC w₂ m₂ c₂ ↔ w₁ = w₂ ∧ m₁ = m₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    rcases w₁ with ⟨l₁, tr₁, lf₁⟩
    rcases w₂ with ⟨l₂, tr₂, lf₂⟩
    simp only [w2QDigestC, qDigestC_inj] at h
    obtain ⟨hl, htr, hlf, hm, hc⟩ := h
    obtain rfl := layerByte_inj hl
    have htr' := addr48_inj_lt (lt_of_lt_of_le tr₁.isLt (layerTreeBits_le_48 l₁))
      (lt_of_lt_of_le tr₂.isLt (layerTreeBits_le_48 l₁)) htr
    have hlf' := addr16_inj_lt (lt_of_lt_of_le lf₁.isLt (layerHeight_le_16 l₁))
      (lt_of_lt_of_le lf₂.isLt (layerHeight_le_16 l₁)) hlf
    exact ⟨Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext htr') (Fin.ext hlf'))), hm, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem list_eq_of_length_eq_getD {α : Type} {l₁ l₂ : List α} (d : α)
    (h : l₁.length = l₂.length) (hg : ∀ i < l₁.length, l₁.getD i d = l₂.getD i d) :
    l₁ = l₂ := by
  refine List.ext_get h fun i hi₁ hi₂ => ?_
  have h1 := hg i hi₁
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂] using h1

private theorem parents_len_forsLeaf (p t l) : (w2Parents (.forsLeaf p t l)).length = 1 := rfl
private theorem parents_len_forsNode (p t lv i) : (w2Parents (.forsNode p t lv i)).length = 2 := by
  dsimp only [w2Parents]; split_ifs <;> rfl
private theorem parents_len_forsRoots (p) : (w2Parents (.forsRoots p)).length = 8 := by
  simp [w2Parents]
private theorem parents_len_chain (w c s) : (w2Parents (.chain w c s)).length = 1 := by
  dsimp only [w2Parents]; split_ifs <;> rfl
private theorem parents_len_wotsPk (w) : (w2Parents (.wotsPk w)).length = 20 := by
  simp [w2Parents]
private theorem parents_len_xmssNode (l tr lv i) : (w2Parents (.xmssNode l tr lv i)).length = 2 := by
  dsimp only [w2Parents]; split_ifs <;> rfl

theorem w2QSite_site_eq {v₁ v₂ : W2PublicSite} {xs₁ xs₂ : List (Bytes 16)}
    (h : w2QSite v₁ xs₁ = w2QSite v₂ xs₂) : v₁ = v₂ := by
  have htag := congrArg queryTag h
  cases v₁ with
  | forsLeaf p₁ t₁ lf₁ =>
      cases v₂ with
      | forsLeaf p₂ t₂ lf₂ =>
          simp only [w2QSite, qForsLeaf_inj] at h
          have hp := pos48_inj h.1
          have ht : t₁ = t₂ := Fin.ext (addr16_inj_lt (by omega) (by omega) h.2.1)
          have hlf : lf₁ = lf₂ := Fin.ext (addr16_inj_lt (by omega) (by omega) h.2.2.1)
          subst hp ht hlf; rfl
      | forsNode _ _ _ _ | forsRoots _ | chain _ _ _ | wotsPk _ | xmssNode _ _ _ _ =>
          simp [w2QSite, TAG_FORS_LEAF, TAG_FORS_NODE, TAG_FORS_ROOTS, TAG_CHAIN, TAG_WOTSPK, TAG_XMSS_NODE] at htag
  | forsNode p₁ t₁ lv₁ i₁ =>
      cases v₂ with
      | forsNode p₂ t₂ lv₂ i₂ =>
          simp only [w2QSite, qForsNode_inj] at h
          have hp := pos48_inj h.1
          have ht : t₁ = t₂ := Fin.ext (addr16_inj_lt (by omega) (by omega) h.2.1)
          have hlv : lv₁ = lv₂ := Fin.ext (by
            have := addr16_inj_lt (by omega) (by omega) h.2.2.1; omega)
          subst hp ht hlv
          have hi := addr16_inj_lt
            (lt_of_lt_of_le i₁.isLt (Nat.pow_le_pow_right (by omega) (show 13 - lv₁.val ≤ 16 by omega)))
            (lt_of_lt_of_le i₂.isLt (Nat.pow_le_pow_right (by omega) (show 13 - lv₁.val ≤ 16 by omega)))
            h.2.2.2.1
          exact congrArg _ (Fin.ext hi)
      | forsLeaf _ _ _ | forsRoots _ | chain _ _ _ | wotsPk _ | xmssNode _ _ _ _ =>
          simp [w2QSite, TAG_FORS_LEAF, TAG_FORS_NODE, TAG_FORS_ROOTS, TAG_CHAIN, TAG_WOTSPK, TAG_XMSS_NODE] at htag
  | forsRoots p₁ =>
      cases v₂ with
      | forsRoots p₂ =>
          simp only [w2QSite, qForsRoots_inj] at h
          exact congrArg W2PublicSite.forsRoots (pos48_inj h.1)
      | forsLeaf _ _ _ | forsNode _ _ _ _ | chain _ _ _ | wotsPk _ | xmssNode _ _ _ _ =>
          simp [w2QSite, TAG_FORS_LEAF, TAG_FORS_NODE, TAG_FORS_ROOTS, TAG_CHAIN, TAG_WOTSPK, TAG_XMSS_NODE] at htag
  | chain w₁ ch₁ st₁ =>
      rcases w₁ with ⟨l₁, tr₁, lf₁⟩
      cases v₂ with
      | chain w₂ ch₂ st₂ =>
          rcases w₂ with ⟨l₂, tr₂, lf₂⟩
          simp only [w2QSite, qChain_inj] at h
          obtain ⟨hl, htr, hlf, hch, hst, _⟩ := h
          obtain rfl := layerByte_inj hl
          have htr' := addr48_inj_lt (lt_of_lt_of_le tr₁.isLt (layerTreeBits_le_48 l₁))
            (lt_of_lt_of_le tr₂.isLt (layerTreeBits_le_48 l₁)) htr
          have hlf' := addr16_inj_lt (lt_of_lt_of_le lf₁.isLt (layerHeight_le_16 l₁))
            (lt_of_lt_of_le lf₂.isLt (layerHeight_le_16 l₁)) hlf
          have hch' := addr16_inj_lt (by omega) (by omega) hch
          have hst' := addr16_inj_lt (by omega) (by omega) hst
          congr 1
          · exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext htr') (Fin.ext hlf')))
          · exact Fin.ext hch'
          · exact Fin.ext hst'
      | forsLeaf _ _ _ | forsNode _ _ _ _ | forsRoots _ | wotsPk _ | xmssNode _ _ _ _ =>
          simp [w2QSite, TAG_FORS_LEAF, TAG_FORS_NODE, TAG_FORS_ROOTS, TAG_CHAIN, TAG_WOTSPK, TAG_XMSS_NODE] at htag
  | wotsPk w₁ =>
      rcases w₁ with ⟨l₁, tr₁, lf₁⟩
      cases v₂ with
      | wotsPk w₂ =>
          rcases w₂ with ⟨l₂, tr₂, lf₂⟩
          simp only [w2QSite, qWotsPk_inj] at h
          obtain ⟨hl, htr, hlf, _⟩ := h
          obtain rfl := layerByte_inj hl
          have htr' := addr48_inj_lt (lt_of_lt_of_le tr₁.isLt (layerTreeBits_le_48 l₁))
            (lt_of_lt_of_le tr₂.isLt (layerTreeBits_le_48 l₁)) htr
          have hlf' := addr16_inj_lt (lt_of_lt_of_le lf₁.isLt (layerHeight_le_16 l₁))
            (lt_of_lt_of_le lf₂.isLt (layerHeight_le_16 l₁)) hlf
          exact congrArg W2PublicSite.wotsPk (Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext htr') (Fin.ext hlf'))))
      | forsLeaf _ _ _ | forsNode _ _ _ _ | forsRoots _ | chain _ _ _ | xmssNode _ _ _ _ =>
          simp [w2QSite, TAG_FORS_LEAF, TAG_FORS_NODE, TAG_FORS_ROOTS, TAG_CHAIN, TAG_WOTSPK, TAG_XMSS_NODE] at htag
  | xmssNode l₁ tr₁ lv₁ i₁ =>
      cases v₂ with
      | xmssNode l₂ tr₂ lv₂ i₂ =>
          simp only [w2QSite, qXmssNode_inj] at h
          obtain ⟨hl, htr, hlv, hi, _, _⟩ := h
          obtain rfl := layerByte_inj hl
          have htr' : tr₁ = tr₂ := Fin.ext (addr48_inj_lt (lt_of_lt_of_le tr₁.isLt (layerTreeBits_le_48 l₁))
            (lt_of_lt_of_le tr₂.isLt (layerTreeBits_le_48 l₁)) htr)
          have hlv_le : layerHeight l₁ ≤ 16 := by fin_cases l₁ <;> decide
          have hlv' : lv₁ = lv₂ := Fin.ext (by
            have := addr16_inj_lt (by omega) (by omega) hlv; omega)
          subst htr' hlv'
          have hi_le : 2 ^ (layerHeight l₁ - 1 - lv₁.val) ≤ 2 ^ 16 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hi' := addr16_inj_lt (lt_of_lt_of_le i₁.isLt hi_le) (lt_of_lt_of_le i₂.isLt hi_le) hi
          exact congrArg _ (Fin.ext hi')
      | forsLeaf _ _ _ | forsNode _ _ _ _ | forsRoots _ | chain _ _ _ | wotsPk _ =>
          simp [w2QSite, TAG_FORS_LEAF, TAG_FORS_NODE, TAG_FORS_ROOTS, TAG_CHAIN, TAG_WOTSPK, TAG_XMSS_NODE] at htag

theorem w2QSite_inj {v₁ v₂ : W2PublicSite} {xs₁ xs₂ : List (Bytes 16)}
    (hx₁ : xs₁.length = (w2Parents v₁).length) (hx₂ : xs₂.length = (w2Parents v₂).length)
    (h : w2QSite v₁ xs₁ = w2QSite v₂ xs₂) : v₁ = v₂ ∧ xs₁ = xs₂ := by
  obtain rfl := w2QSite_site_eq h
  refine ⟨rfl, list_eq_of_length_eq_getD 0#128 (hx₁.trans hx₂.symm) ?_⟩
  cases v₁ with
  | forsLeaf p t lf =>
      rw [parents_len_forsLeaf] at hx₁
      simp only [w2QSite, qForsLeaf_inj] at h
      intro i hi; have : i = 0 := by omega
      subst this; exact h.2.2.2
  | forsNode p t lv idx =>
      rw [parents_len_forsNode] at hx₁
      simp only [w2QSite, qForsNode_inj] at h
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact h.2.2.2.2.1
      · exact h.2.2.2.2.2
  | forsRoots p =>
      rw [parents_len_forsRoots] at hx₁
      simp only [w2QSite, qForsRoots_inj] at h
      intro i hi; exact congrFun h.2 ⟨i, by omega⟩
  | chain wid ch st =>
      rcases wid with ⟨l, tr, lf⟩
      rw [parents_len_chain] at hx₁
      simp only [w2QSite, qChain_inj] at h
      intro i hi; have : i = 0 := by omega
      subst this; exact h.2.2.2.2.2
  | wotsPk wid =>
      rcases wid with ⟨l, tr, lf⟩
      rw [parents_len_wotsPk] at hx₁
      simp only [w2QSite, qWotsPk_inj] at h
      intro i hi; exact congrFun h.2.2.2 ⟨i, by omega⟩
  | xmssNode l tr lv idx =>
      rw [parents_len_xmssNode] at hx₁
      simp only [w2QSite, qXmssNode_inj] at h
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact h.2.2.2.2.1
      · exact h.2.2.2.2.2

/-! ### 4. Selective-Disclosure Wire Plan (262 Sources) & `w2Config : BlindConfig` -/

/-- Extract the unique accepting `(wotsCtr, dig)` from a WOTS+C stopping prefix (if it accepted). -/
def wotsAcceptOfPrefix (xs : List (BitVec 256)) : Option (Bytes 3 × BitVec 256) :=
  match xs.getLast? with
  | some dig => if wotsDigestGood dig then some (BitVec.ofNat 24 (xs.length - 1), dig) else none
  | none => none

/-- WOTS instance ID at hypertree layer `l` along position `pos`. -/
def layerWotsId (pos : BitVec 44) (l : Fin 5) : W2WotsId :=
  ⟨l, ⟨layerTreeIdx pos l, layerTreeIdx_lt pos l⟩, ⟨layerLeafIdx pos l, layerLeafIdx_lt pos l⟩⟩

/-- Top XMSS root source (`pk`). -/
def w2PkSource : W2Source :=
  .inr (.xmssNode ⟨4, by omega⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨0, by decide⟩)

/-- Bridge to the coverage module: the leaf key used by `FtsCoverage.covered` is exactly the
spec's FORS leaf index. -/
theorem leafKey_eq_forsLeafIdx (t : Fin 8) (i : BitVec 14) : leafKey t i = forsLeafIdx t i := by
  by_cases h : t.val < 6
  · rw [leafKey_of_lt h, forsLeafIdx_of_lt h]
  · rw [leafKey_of_ge h, forsLeafIdx_of_ge h]

theorem forsLeafIdx_le (t : Fin 8) (i : BitVec 14) : forsLeafIdx t i ≤ i.toNat :=
  Nat.div_le_self _ _

theorem forsLeafIdx_lt_frame (t : Fin 8) (i : BitVec 14) : forsLeafIdx t i < 16384 :=
  lt_of_le_of_lt (forsLeafIdx_le t i) i.isLt

/-- FORS secret leaf source revealed for tree `t` at digest index `idx`
(leaf `forsLeafIdx t idx`: the index itself for a tall tree, `idx >> 1` for a short tree). -/
def forsSkSource (pos : BitVec 44) (t : Fin 8) (idx : BitVec 14) : W2Source :=
  .inl (.fors pos t ⟨forsLeafIdx t idx / 2, by have := forsLeafIdx_lt_frame t idx; omega⟩,
    forsLeafIdx t idx % 2 == 1)

/-- FORS authentication-path sibling source at level `j ∈ Fin 14` for tree `t` at digest index
`idx` (leaf `forsLeafIdx t idx`). Only the levels `j < forsHm1 t + 1` are on the wire; for a short
tree `j = 13` names an unused frame site and never enters the disclosure plan. -/
def forsAuthSource (pos : BitVec 44) (t : Fin 8) (idx : BitVec 14) (j : Fin 14) : W2Source :=
  let leaf := forsLeafIdx t idx
  if h0 : j.val = 0 then
    let sib := if leaf % 2 == 0 then leaf + 1 else leaf - 1
    have hlt0 : sib < 2 ^ 14 := by
      have hidx : leaf < 2 ^ 14 := forsLeafIdx_lt_frame t idx
      dsimp only [sib]
      split_ifs with he
      · have hmod : leaf % 2 = 0 := beq_iff_eq.mp he; omega
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hidx
    .inr (.forsLeaf pos t ⟨sib, hlt0⟩)
  else
    let lvl : Fin 14 := ⟨j.val - 1, by omega⟩
    let node := leaf / 2 ^ j.val
    let sib := if node % 2 == 0 then node + 1 else node - 1
    have hlt : sib < 2 ^ (13 - lvl.val) := by
      have hidx : leaf < 2 ^ 14 := forsLeafIdx_lt_frame t idx
      have hpow : 2 ^ 14 = 2 ^ j.val * 2 ^ (14 - j.val) := by rw [← pow_add]; congr 1; omega
      have hnode : node < 2 ^ (14 - j.val) := by
        dsimp only [node]; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rw [Nat.mul_comm, ← hpow]; exact hidx
      have hlvl : 13 - lvl.val = 14 - j.val := by dsimp [lvl]; omega
      have heven : 2 ∣ 2 ^ (14 - j.val) := by
        have hpos : 14 - j.val ≥ 1 := by omega
        rw [show 14 - j.val = (14 - j.val - 1) + 1 by omega, pow_succ]
        exact Nat.dvd_mul_left 2 _
      rw [hlvl]
      dsimp only [sib]
      split_ifs with he
      · have hmod : node % 2 = 0 := beq_iff_eq.mp he
        obtain ⟨k, hk⟩ := heven
        omega
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnode
    .inr (.forsNode pos t lvl ⟨sib, hlt⟩)

/-! Leaf-indexed forms of the two FORS sources (frame leaf given as a 14-bit number; used by the
height-generic planted evaluation of `forsTree`), with bridges to `forsSkSource` /
`forsAuthSource`. -/

/-- Leaf of tree `t` opened by the digest index `idx`, as a leaf of the uniform height-14 frame. -/
def forsLeafFin (t : Fin 8) (idx : BitVec 14) : Fin 16384 :=
  ⟨forsLeafIdx t idx, forsLeafIdx_lt_frame t idx⟩

@[simp] theorem forsLeafFin_val (t : Fin 8) (idx : BitVec 14) :
    (forsLeafFin t idx).val = forsLeafIdx t idx := rfl

/-- Leaf of tree `t` opened by the digest index `idx`, as a 14-bit number. -/
def forsLeafBv (t : Fin 8) (idx : BitVec 14) : BitVec 14 := BitVec.ofNat 14 (forsLeafIdx t idx)

@[simp] theorem forsLeafBv_toNat (t : Fin 8) (idx : BitVec 14) :
    (forsLeafBv t idx).toNat = forsLeafIdx t idx := by
  unfold forsLeafBv
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (forsLeafIdx_lt_frame t idx)

/-- FORS secret source below frame leaf `idx` of tree `t`. -/
def forsSkSourceAt (pos : BitVec 44) (t : Fin 8) (idx : BitVec 14) : W2Source :=
  .inl (.fors pos t ⟨idx.toNat / 2, by have := idx.isLt; omega⟩, idx.toNat % 2 == 1)

/-- FORS authentication-path sibling source at level `j ∈ Fin 14` for frame leaf `idx` of tree `t`. -/
def forsAuthSourceAt (pos : BitVec 44) (t : Fin 8) (idx : BitVec 14) (j : Fin 14) : W2Source :=
  let leaf := idx.toNat
  if h0 : j.val = 0 then
    let sib := if leaf % 2 == 0 then leaf + 1 else leaf - 1
    have hlt0 : sib < 2 ^ 14 := by
      have hidx : leaf < 2 ^ 14 := idx.isLt
      dsimp only [sib]
      split_ifs with he
      · have hmod : leaf % 2 = 0 := beq_iff_eq.mp he; omega
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hidx
    .inr (.forsLeaf pos t ⟨sib, hlt0⟩)
  else
    let lvl : Fin 14 := ⟨j.val - 1, by omega⟩
    let node := leaf / 2 ^ j.val
    let sib := if node % 2 == 0 then node + 1 else node - 1
    have hlt : sib < 2 ^ (13 - lvl.val) := by
      have hidx : leaf < 2 ^ 14 := idx.isLt
      have hpow : 2 ^ 14 = 2 ^ j.val * 2 ^ (14 - j.val) := by rw [← pow_add]; congr 1; omega
      have hnode : node < 2 ^ (14 - j.val) := by
        dsimp only [node]; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rw [Nat.mul_comm, ← hpow]; exact hidx
      have hlvl : 13 - lvl.val = 14 - j.val := by dsimp [lvl]; omega
      have heven : 2 ∣ 2 ^ (14 - j.val) := by
        have hpos : 14 - j.val ≥ 1 := by omega
        rw [show 14 - j.val = (14 - j.val - 1) + 1 by omega, pow_succ]
        exact Nat.dvd_mul_left 2 _
      rw [hlvl]
      dsimp only [sib]
      split_ifs with he
      · have hmod : node % 2 = 0 := beq_iff_eq.mp he
        obtain ⟨k, hk⟩ := heven
        omega
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnode
    .inr (.forsNode pos t lvl ⟨sib, hlt⟩)

theorem forsSkSource_eq_at (pos : BitVec 44) (t : Fin 8) (idx : BitVec 14) :
    forsSkSource pos t idx = forsSkSourceAt pos t (forsLeafBv t idx) := by
  unfold forsSkSource forsSkSourceAt
  simp only [forsLeafBv_toNat]

theorem forsAuthSource_eq_at (pos : BitVec 44) (t : Fin 8) (idx : BitVec 14) (j : Fin 14) :
    forsAuthSource pos t idx j = forsAuthSourceAt pos t (forsLeafBv t idx) j := by
  unfold forsAuthSource forsAuthSourceAt
  simp only [forsLeafBv_toNat]

theorem w2Parents_forsLeaf (pos : BitVec 44) (t : Fin 8) (idx : BitVec 14) :
    w2Parents (.forsLeaf pos t (forsLeafFin t idx)) = [forsSkSource pos t idx] := rfl

/-- WOTS+C chain source revealed for digit `j` under digest `dig`. -/
def wotsSigSource (wid : W2WotsId) (dig : BitVec 256) (j : Fin 20) : W2Source :=
  let d := (wotsDigit dig j).toNat
  if h0 : d = 0 then
    .inl (.wots wid ⟨j.val / 2, by omega⟩, j.val % 2 == 1)
  else
    .inr (.chain wid j ⟨d - 1, by have := (wotsDigit dig j).isLt; omega⟩)

/-- XMSS authentication-path sibling source at level `j` for layer `l`, tree `tr`, leaf `lf`. -/
def xmssAuthSource (l : Fin 5) (tr : W2TreeIdx l) (lf : W2LeafIdx l) (j : Fin (layerHeight l)) :
    W2Source :=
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
        obtain ⟨k, hk⟩ := heven; omega
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnode
    .inr (.xmssNode l tr lvl ⟨sib, hlt⟩)

/-- Selective-disclosure plan for `.honestSignBody`: returns `none` if any of the 5 hypertree
WOTS+C layers failed grinding; otherwise discloses ONLY the 262 wire sources of `encodeSig`
(FORS `8 + 6·14 + 2·13 = 118`, WOTS chains `100`, XMSS auth `44`)! -/
def w2SignBodyPlan (wp : W2WotsId → List (BitVec 256)) (pos : BitVec 44) (idxs : ForsIdx)
    (r : Bytes 17) (powCtr : Bytes 4) :
    Option (List W2Source × ((W2Source → BitVec 128) → Bytes SIG_BYTES)) := do
  let (c0, d0) ← wotsAcceptOfPrefix (wp (layerWotsId pos 0))
  let (c1, d1) ← wotsAcceptOfPrefix (wp (layerWotsId pos 1))
  let (c2, d2) ← wotsAcceptOfPrefix (wp (layerWotsId pos 2))
  let (c3, d3) ← wotsAcceptOfPrefix (wp (layerWotsId pos 3))
  let (c4, d4) ← wotsAcceptOfPrefix (wp (layerWotsId pos 4))
  let forsSrcs : List W2Source :=
    ((List.finRange 8).map fun t =>
      forsSkSource pos t (idxs t) ::
        ((List.finRange 14).filter (fun j => j.val < forsHm1 t + 1)).map
          (forsAuthSource pos t (idxs t))).flatten
  let layerSrcs (l : Fin 5) (dig : BitVec 256) : List W2Source :=
    let wid := layerWotsId pos l
    (List.finRange 20).map (wotsSigSource wid dig) ++
      (List.finRange (layerHeight l)).map (xmssAuthSource l wid.2.1 wid.2.2)
  let us : List W2Source :=
    forsSrcs ++ layerSrcs 0 d0 ++ layerSrcs 1 d1 ++ layerSrcs 2 d2 ++ layerSrcs 3 d3 ++ layerSrcs 4 d4
  let buildSig (val : W2Source → BitVec 128) : Bytes SIG_BYTES :=
    let forsSig : ForsSig := fun t =>
      ⟨val (forsSkSource pos t (idxs t)),
        fun j => if j.val < forsHm1 t + 1 then val (forsAuthSource pos t (idxs t) j) else 0#128⟩
    let mkLayer (l : Fin 5) (ctr : Bytes 3) (dig : BitVec 256) : LayerSig (layerHeight l) :=
      let wid := layerWotsId pos l
      ⟨ctr, fun j => val (wotsSigSource wid dig j), fun j => val (xmssAuthSource l wid.2.1 wid.2.2 j)⟩
    encodeSig ⟨r, powCtr, forsSig,
      ⟨mkLayer 0 c0 d0, mkLayer 1 c1 d1, mkLayer 2 c2 d2, mkLayer 3 c3 d3, mkLayer 4 c4 d4⟩⟩
  pure (us, buildSig)

noncomputable def w2ParseSkKeyed (q : Query) : Option SecretKey := by
  classical
  exact if h : ∃ sk m, q = qR sk m then some (Classical.choose h)
    else if h : ∃ sk sp, q = w2QSecret sk sp then some (Classical.choose h)
    else none

noncomputable def w2ParseHmsg (q : Query) : Option (Bytes 4 × Message × Bytes 17) := by
  classical
  exact if h : ∃ x : Bytes 4 × Message × Bytes 17, q = qHmsg x.1 x.2.1 x.2.2 then
    some (Classical.choose h) else none

noncomputable def w2ParseDigestC (q : Query) : Option (W2WotsId × Bytes 16 × Bytes 3) := by
  classical
  exact if h : ∃ x : W2WotsId × Bytes 16 × Bytes 3, q = w2QDigestC x.1 x.2.1 x.2.2 then
    some (Classical.choose h) else none

noncomputable def w2ParseSite (q : Query) : Option (W2PublicSite × List (Bytes 16)) := by
  classical
  exact if h : ∃ x : W2PublicSite × List (Bytes 16),
      x.2.length = (w2Parents x.1).length ∧ q = w2QSite x.1 x.2 then
    some (Classical.choose h) else none

@[simp] theorem w2ParseSkKeyed_qR (sk m) : w2ParseSkKeyed (qR sk m) = some sk := by
  classical
  unfold w2ParseSkKeyed
  have h : ∃ sk' m', qR sk m = qR sk' m' := ⟨sk, m, rfl⟩
  rw [dif_pos h]
  obtain ⟨m', hm⟩ := Classical.choose_spec h
  exact congrArg some ((qR_inj.mp hm).1.symm)

@[simp] theorem w2ParseSkKeyed_qSecret (sk sp) : w2ParseSkKeyed (w2QSecret sk sp) = some sk := by
  classical
  unfold w2ParseSkKeyed
  have hno : ¬ ∃ sk' m', w2QSecret sk sp = qR sk' m' := by
    rintro ⟨sk', m', heq⟩
    have ht := congrArg queryTag heq
    cases sp with
    | wots wid _ => rcases wid with ⟨_, _, _⟩; simp [w2QSecret, TAG_PRF2_WOTS, TAG_R] at ht
    | fors _ _ _ => simp [w2QSecret, TAG_PRF2_FORS, TAG_R] at ht
  have hyes : ∃ sk' sp', w2QSecret sk sp = w2QSecret sk' sp' := ⟨sk, sp, rfl⟩
  rw [dif_neg hno, dif_pos hyes]
  obtain ⟨sp', hsp⟩ := Classical.choose_spec hyes
  exact congrArg some ((w2QSecret_inj.mp hsp).1.symm)

@[simp] theorem w2ParseHmsg_qHmsg (c m r) : w2ParseHmsg (qHmsg c m r) = some (c, m, r) := by
  classical
  unfold w2ParseHmsg
  have h : ∃ x : Bytes 4 × Message × Bytes 17, qHmsg c m r = qHmsg x.1 x.2.1 x.2.2 := ⟨(c, m, r), rfl⟩
  rw [dif_pos h]
  have hspec := qHmsg_inj.mp (Classical.choose_spec h)
  exact congrArg some (Prod.ext hspec.1.symm (Prod.ext hspec.2.1.symm hspec.2.2.symm))

@[simp] theorem w2ParseDigestC_w2QDigestC (wid m c) :
    w2ParseDigestC (w2QDigestC wid m c) = some (wid, m, c) := by
  classical
  unfold w2ParseDigestC
  have h : ∃ x : W2WotsId × Bytes 16 × Bytes 3, w2QDigestC wid m c = w2QDigestC x.1 x.2.1 x.2.2 :=
    ⟨(wid, m, c), rfl⟩
  rw [dif_pos h]
  have hspec := w2QDigestC_inj.mp (Classical.choose_spec h)
  exact congrArg some (Prod.ext hspec.1.symm (Prod.ext hspec.2.1.symm hspec.2.2.symm))

@[simp] theorem w2ParseSite_w2QSite (v xs) (hx : xs.length = (w2Parents v).length) :
    w2ParseSite (w2QSite v xs) = some (v, xs) := by
  classical
  unfold w2ParseSite
  have h : ∃ x : W2PublicSite × List (Bytes 16),
      x.2.length = (w2Parents x.1).length ∧ w2QSite v xs = w2QSite x.1 x.2 := ⟨(v, xs), hx, rfl⟩
  rw [dif_pos h]
  obtain ⟨hlen, heq⟩ := Classical.choose_spec h
  obtain ⟨hv, hxs⟩ := w2QSite_inj hx hlen heq
  exact congrArg some (Prod.ext hv.symm hxs.symm)

noncomputable def w2Config : BlindConfig where
  Sig := Bytes SIG_BYTES
  SecretPair := W2SecretPair
  PublicSite := W2PublicSite
  WotsId := W2WotsId
  parents := w2Parents
  childRoot := w2ChildRoot
  pkSource := w2PkSource
  signBodyPlan := w2SignBodyPlan
  splitHmsg := w2SplitHmsg
  splitDigestC := w2SplitDigestC
  qHmsg := qHmsg
  domainOf := w2DomainOf
  parseSkKeyed := w2ParseSkKeyed
  parseHmsg := w2ParseHmsg
  parseDigestC := w2ParseDigestC
  parseSite := w2ParseSite
  domainOf_skKeyed := by
    classical
    intro q sk h
    unfold w2ParseSkKeyed at h
    split_ifs at h with h1 h2
    · obtain ⟨m, hm⟩ := Classical.choose_spec h1
      rw [hm]; exact w2DomainOf_qR _ _
    · obtain ⟨sp, hsp⟩ := Classical.choose_spec h2
      rw [hsp]; exact w2DomainOf_w2QSecret _ _
  domainOf_hmsg := by
    classical
    intro q x h
    unfold w2ParseHmsg at h
    split_ifs at h with h1
    rw [Classical.choose_spec h1]; exact w2DomainOf_qHmsg _ _ _
  domainOf_digestC := by
    classical
    intro q x h
    unfold w2ParseDigestC at h
    split_ifs at h with h1
    rw [Classical.choose_spec h1]; exact w2DomainOf_w2QDigestC _ _ _
  domainOf_site := by
    classical
    intro q x h
    unfold w2ParseSite at h
    split_ifs at h with h1
    rw [(Classical.choose_spec h1).2]; exact w2DomainOf_w2QSite _ _

/-! ### 5. `sk`-Independent Exposed Game & Macro Expansion `w2Expand sk` -/

abbrev W2Marked := MarkedSpec (Bytes SIG_BYTES)

def markPub {α : Type} (p : OracleComp HashSpec α) : OracleComp W2Marked α :=
  OracleComp.construct pure (fun q _ rec =>
    (liftM (OracleSpec.query (spec := W2Marked) (.pub q)) : OracleComp W2Marked (BitVec 256)) >>= rec) p

def exposedPowGrindLoop (msg : Message) (r : Bytes 17) :
    Nat → Nat → OracleComp W2Marked (Option (Bytes 4 × BitVec 256) × Nat)
  | 0, _ => pure (none, 0)
  | rem + 1, ctr => do
      let ctrBv : Bytes 4 := BitVec.ofNat 32 ctr
      let d ← (liftM (OracleSpec.query (spec := W2Marked) (.honestSignPow msg r ctrBv)) :
        OracleComp W2Marked (BitVec 256))
      if powGood d then pure (some (ctrBv, d), 1)
      else do
        let (res, n) ← exposedPowGrindLoop msg r rem (ctr + 1)
        pure (res, n + 1)

def exposedSign (msg : Message) : OracleComp W2Marked (Option (Bytes SIG_BYTES)) := do
  let rRaw ← (liftM (OracleSpec.query (spec := W2Marked) (.honestSignR msg)) :
    OracleComp W2Marked (BitVec 256))
  let r := truncR rRaw
  let (powOpt, _) ← exposedPowGrindLoop msg r T_POW 0
  match powOpt with
  | none => pure none
  | some (powCtr, hmsgDig) =>
      liftM (OracleSpec.query (spec := W2Marked)
        (.honestSignBody (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) r powCtr))

def exposedSignImpl : QueryImpl (SigningSpec W2_SIZES) (OracleComp W2Marked) :=
  fun request => exposedSign request

def exposedSigningOracle :
    QueryImpl (SigningSpec W2_SIZES) (WriterT (SigningLog W2_SIZES) (OracleComp W2Marked)) :=
  QueryImpl.withLogging exposedSignImpl

def exposedWorldLift : QueryImpl World (WriterT (SigningLog W2_SIZES) (OracleComp W2Marked))
  | .inl n => liftM (liftM (OracleSpec.query (spec := W2Marked) (.coin n)) : OracleComp W2Marked _)
  | .inr q => liftM (liftM (OracleSpec.query (spec := W2Marked) (.pub q)) : OracleComp W2Marked _)

def exposedGame (adversary : Adversary W2_SIZES) : OracleComp W2Marked Bool := do
  let pk ← (liftM (OracleSpec.query (spec := W2Marked) .honestKeygen) : OracleComp W2Marked PublicKey)
  let (final, log) ← (simulateQ (exposedWorldLift + exposedSigningOracle) (adversary pk)).run
  let some forgery := final | return false
  let verify ← markPub (verifyTrace forgery.message pk forgery.signature)
  return decide log.WithinLifetime &&
    (verify.output.isSome && decide (¬ log.Contains forgery.message forgery.signature))

/-- `exposedGame` starts immediately with `.honestKeygen` (`markedCost = 1`, `isPub = false`). -/
theorem hasReservedHonest_exposedGame (adversary : Adversary W2_SIZES) :
    HasReservedHonest (exposedGame adversary) :=
  trivial

/-- Exact spec computation expanded by `.honestSignBody`. -/
def signBodyCore (sk : SecretKey) (pos : BitVec 44) (idxs : ForsIdx) (r : Bytes 17)
    (powCtr : Bytes 4) : OracleComp HashSpec (Option (Bytes SIG_BYTES)) := do
  let (forsRoot, forsSig) ← forsSign pos idxs sk
  let (htOpt, _) ← htSign sk pos forsRoot
  match htOpt with
  | none => pure none
  | some htSig => pure (some (encodeSig ⟨r, powCtr, forsSig, htSig⟩))

/-- Macro expansion from `W2Marked` back into `OracleComp World` for a given `sk`. -/
def w2Expand (sk : SecretKey) : QueryImpl W2Marked (OracleComp World)
  | .coin n => liftM (OracleSpec.query (spec := World) (.inl n))
  | .honestKeygen => liftM (keygenCore sk)
  | .honestSignR m => liftM (HashSpec.query (qR sk m))
  | .honestSignPow m r ctr => liftM (HashSpec.query (qHmsg ctr m r))
  | .honestSignBody pos idxs r powCtr => liftM (signBodyCore sk pos idxs r powCtr)
  | .pub q => liftM (OracleSpec.query (spec := World) (.inr q))

def specGameGivenSk (sk : SecretKey) (adversary : Adversary W2_SIZES) : OracleComp World Bool := do
  let keygen ← liftM (keygenTrace sk)
  let some pk := keygen.output | return false
  let (final, log) ← specInteract sk adversary pk
  let some forgery := final | return false
  let forged ← liftM (specCheckForgery pk log forgery)
  return decide log.WithinLifetime && forged

theorem specGame_eq_bind_givenSk (adversary : Adversary W2_SIZES) :
    specGame adversary =
      (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>=
        fun sk => specGameGivenSk sk adversary := rfl

private theorem simulateQ_w2Expand_query (sk : SecretKey) (q : W2Marked.Domain) :
    simulateQ (w2Expand sk) (liftM (OracleSpec.query (spec := W2Marked) q)) = w2Expand sk q := by
  rw [simulateQ_query]; exact id_map _

private theorem simulateQ_w2Expand_markPub {α : Type} (sk : SecretKey) (p : OracleComp HashSpec α) :
    simulateQ (w2Expand sk) (markPub p) = liftM p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [markPub]
  | query_bind q k ih =>
      simp only [markPub, OracleComp.construct_query_bind, simulateQ_bind, liftM_bind]
      rw [simulateQ_w2Expand_query]
      dsimp only [w2Expand]
      refine bind_congr fun y => ih y

private theorem simulateQ_w2Expand_powGrind (sk : SecretKey) (msg : Message) (r : Bytes 17) :
    ∀ rem ctr, simulateQ (w2Expand sk) (exposedPowGrindLoop msg r rem ctr) =
      liftM (powGrindLoop msg r rem ctr)
  | 0, _ => by simp [exposedPowGrindLoop, powGrindLoop]
  | rem + 1, ctr => by
      simp only [exposedPowGrindLoop, powGrindLoop, simulateQ_bind, liftM_bind]
      rw [simulateQ_w2Expand_query]
      dsimp only [w2Expand]
      refine bind_congr fun d => ?_
      split_ifs
      · simp
      · simp only [simulateQ_bind, liftM_bind, simulateQ_w2Expand_powGrind sk msg r rem (ctr + 1)]
        refine bind_congr fun res => ?_
        simp

private theorem simulateQ_w2Expand_sign (sk : SecretKey) (msg : Message) :
    simulateQ (w2Expand sk) (exposedSign msg) =
      (fun run => run.output) <$> liftM (signTrace sk msg) := by
  unfold exposedSign signTrace hashR powGrind
  simp only [simulateQ_bind, liftM_bind, map_eq_bind_pure_comp, bind_assoc]
  rw [simulateQ_w2Expand_query]
  dsimp only [w2Expand]
  refine bind_congr fun rRaw => ?_
  rw [simulateQ_w2Expand_powGrind]
  refine bind_congr fun ⟨powOpt, powTrials⟩ => ?_
  cases powOpt with
  | none => simp
  | some p =>
      rcases p with ⟨powCtr, hmsgDig⟩
      rw [simulateQ_w2Expand_query]
      dsimp only [w2Expand]
      unfold signBodyCore
      simp only [liftM_bind, bind_assoc]
      refine bind_congr fun ⟨forsRoot, forsSig⟩ => ?_
      refine bind_congr fun ⟨htOpt, htComp⟩ => ?_
      cases htOpt <;> simp

private theorem simulateQ_w2Expand_interact (sk : SecretKey) (adversary : Adversary W2_SIZES)
    (pk : PublicKey) :
    simulateQ (w2Expand sk) ((simulateQ (exposedWorldLift + exposedSigningOracle) (adversary pk)).run) =
      specInteract sk adversary pk := by
  unfold specInteract
  generalize adversary pk = comp
  induction comp using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
      have hL : (simulateQ (exposedWorldLift + exposedSigningOracle)
          (liftM (OracleSpec.query q) >>= k)).run =
          ((exposedWorldLift + exposedSigningOracle) q).run >>= fun p =>
            Prod.map id (p.2 ++ ·) <$>
              (simulateQ (exposedWorldLift + exposedSigningOracle) (k p.1)).run := by
        rw [simulateQ_query_bind, WriterT.run_bind]; rfl
      have hR : (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog W2_SIZES) (OracleComp World)) +
            specSigningOracle sk) (liftM (OracleSpec.query q) >>= k)).run =
          ((QueryImpl.ofLift World (WriterT (SigningLog W2_SIZES) (OracleComp World)) +
            specSigningOracle sk) q).run >>= fun p =>
            Prod.map id (p.2 ++ ·) <$>
              (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog W2_SIZES) (OracleComp World)) +
                specSigningOracle sk) (k p.1)).run := by
        rw [simulateQ_query_bind, WriterT.run_bind]; rfl
      rw [hL, hR, simulateQ_bind]
      have hstep :
          simulateQ (w2Expand sk) (((exposedWorldLift + exposedSigningOracle) q).run) =
          ((QueryImpl.ofLift World (WriterT (SigningLog W2_SIZES) (OracleComp World)) +
            specSigningOracle sk) q).run := by
        cases q with
        | inl w =>
            cases w with
            | inl n =>
                simp only [QueryImpl.add_apply_inl, exposedWorldLift, QueryImpl.ofLift_apply,
                  WriterT.run_liftM, simulateQ_map]
                rw [simulateQ_w2Expand_query]; rfl
            | inr raw =>
                simp only [QueryImpl.add_apply_inl, exposedWorldLift, QueryImpl.ofLift_apply,
                  WriterT.run_liftM, simulateQ_map]
                rw [simulateQ_w2Expand_query]; rfl
        | inr msg =>
            let specImpl : QueryImpl (SigningSpec W2_SIZES) (OracleComp World) :=
              fun request => do let run ← liftM (signTrace sk request); return run.output
            change simulateQ (w2Expand sk) (QueryImpl.withLogging exposedSignImpl msg).run =
              (QueryImpl.withLogging specImpl msg).run
            rw [QueryImpl.withLogging_apply, QueryImpl.withLogging_apply]
            simp only [WriterT.run_bind, WriterT.run_liftM, WriterT.run_tell,
              simulateQ_bind, bind_map_left, pure_bind]
            have hsign : simulateQ (w2Expand sk) (exposedSignImpl msg) = specImpl msg :=
              (simulateQ_w2Expand_sign sk msg).trans (by rw [map_eq_bind_pure_comp]; rfl)
            rw [hsign]
            refine bind_congr fun x => by simp [WriterT.run_pure]
      rw [hstep]
      refine bind_congr fun p => ?_
      simp only [simulateQ_map, ih p.1]

/-- Expanding `exposedGame adversary` under `w2Expand sk` equals `specGameGivenSk sk adversary`! -/
theorem simulateQ_w2Expand_exposedGame (sk : SecretKey) (adversary : Adversary W2_SIZES) :
    simulateQ (w2Expand sk) (exposedGame adversary) = specGameGivenSk sk adversary := by
  unfold exposedGame specGameGivenSk keygenTrace specCheckForgery
  simp only [simulateQ_bind, liftM_bind, bind_assoc]
  rw [simulateQ_w2Expand_query]
  dsimp only [w2Expand]
  refine bind_congr fun pk => ?_
  rw [simulateQ_w2Expand_interact]
  refine bind_congr fun ⟨final, log⟩ => ?_
  cases final with
  | none => simp
  | some forgery =>
      simp only [simulateQ_bind]
      rw [simulateQ_w2Expand_markPub]
      refine bind_congr fun ver => ?_
      simp

/-- Helper: any `HashSpec` computation that starts with a hash query spends `≥ 1` call under `countedOracle`. -/
private def HashStartsWithQuery {α : Type} : OracleComp HashSpec α → Prop :=
  OracleComp.construct (fun _ => False) (fun _ _ _ => True)

private theorem hashStartsWithQuery_bind {α β : Type} {p : OracleComp HashSpec α}
    (k : α → OracleComp HashSpec β) (hp : HashStartsWithQuery p) :
    HashStartsWithQuery (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure _ => exact False.elim hp
  | query_bind q next _ => rw [bind_assoc]; trivial

private theorem hashStartsWithQuery_query (q : HashSpec.Domain) :
    HashStartsWithQuery (HashSpec.query q) :=
  trivial

private theorem counted_ge_one_of_startsWithQuery {α : Type} (p : OracleComp HashSpec α)
    (hp : HashStartsWithQuery p) (c : QueryCache HashSpec) :
    ∀ z ∈ support ((simulateQ countedOracle (liftM p : OracleComp World α)).run.run c),
      1 ≤ Multiplicative.toAdd z.1.2 := by
  induction p using OracleComp.inductionOn with
  | pure _ => exact False.elim hp
  | query_bind q k _ =>
      intro z hz
      rw [liftM_bind, simulateQ_bind, WriterT.run_bind, StateT.run_bind] at hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨step, hstep, hrest⟩ := hz
      have hq : 1 ≤ Multiplicative.toAdd step.1.2 := by
        have hstep' : step ∈ support ((countedOracle (.inr q)).run.run c) := by
          change step ∈ support ((simulateQ countedOracle
            (liftM (OracleSpec.query (spec := World) (.inr q)))).run.run c) at hstep
          rw [simulateQ_query] at hstep
          change step ∈ support ((WriterT.run (id <$> countedOracle (.inr q))).run c) at hstep
          rwa [id_map] at hstep
        simp only [countedOracle, QueryImpl.withAddCost_apply, hashCost,
          WriterT.run_bind, AddWriterT.run_addTell, WriterT.run_liftM, StateT.run_map,
          pure_bind, support_map, Set.mem_image] at hstep'
        obtain ⟨w, _, rfl⟩ := hstep'
        change 1 ≤ 1 + Multiplicative.toAdd w.1.2
        omega
      rw [StateT.run_map, support_map, Set.mem_image] at hrest
      obtain ⟨r, _, rfl⟩ := hrest
      change 1 ≤ Multiplicative.toAdd step.1.2 + Multiplicative.toAdd r.1.2
      omega

/-- Every macro step `w2Expand sk q` spends at least `markedCost q` hash calls under `countedOracle`! -/
theorem w2Expand_min_cost (sk : SecretKey) (q : MarkedDomain (Bytes SIG_BYTES))
    (c : QueryCache HashSpec) :
    ∀ z ∈ support ((simulateQ countedOracle (w2Expand sk q)).run.run c),
      markedCost q ≤ Multiplicative.toAdd z.1.2 := by
  cases q with
  | coin _ | honestSignBody _ _ _ _ =>
      intro z _; exact Nat.zero_le _
  | honestSignR m =>
      exact counted_ge_one_of_startsWithQuery (HashSpec.query (qR sk m))
        (hashStartsWithQuery_query _) c
  | honestSignPow m r ctr =>
      exact counted_ge_one_of_startsWithQuery (HashSpec.query (qHmsg ctr m r))
        (hashStartsWithQuery_query _) c
  | pub raw =>
      exact counted_ge_one_of_startsWithQuery (HashSpec.query raw)
        (hashStartsWithQuery_query _) c
  | honestKeygen =>
      apply counted_ge_one_of_startsWithQuery (keygenCore sk)
      have hxmss : ∀ (l : Fin 5) (tr : Nat) (h start : Nat),
          HashStartsWithQuery (xmssTreeRoot l tr sk h start) := by
        intro l tr h
        induction h with
        | zero =>
            intro start
            unfold xmssTreeRoot wotsLeafGen WOTS_PAIRS wotsLeafPairs hashPrf2Wots
            simp only [map_eq_bind_pure_comp, bind_assoc]
            exact hashStartsWithQuery_bind _ (hashStartsWithQuery_query _)
        | succ h ih =>
            intro start
            unfold xmssTreeRoot
            exact hashStartsWithQuery_bind _ (ih start)
      unfold keygenCore
      exact hxmss (4 : Fin 5) 0 8 0

end ShrincsGolfCandidate.W2.Sec.SpecModel

#print axioms ShrincsGolfCandidate.W2.Sec.SpecModel.w2SplitHmsg
#print axioms ShrincsGolfCandidate.W2.Sec.SpecModel.w2SplitDigestC
#print axioms ShrincsGolfCandidate.W2.Sec.SpecModel.w2Config
#print axioms ShrincsGolfCandidate.W2.Sec.SpecModel.hasReservedHonest_exposedGame
#print axioms ShrincsGolfCandidate.W2.Sec.SpecModel.simulateQ_w2Expand_exposedGame
#print axioms ShrincsGolfCandidate.W2.Sec.SpecModel.w2Expand_min_cost
