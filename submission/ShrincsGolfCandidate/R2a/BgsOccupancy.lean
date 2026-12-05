import ShrincsGolfCandidate.R2a.BgsOccupancyBase
import ShrincsGolfCandidate.R2a.BgsOccupancyTables
import ShrincsGolfCandidate.R2a.BgsOccupancyDP
import ShrincsGolfCandidate.R2a.R2aRates
import ShrincsGolfCandidate.R2a.SecCoverage

/-!
# R2a BGS-CC coverage certificate (`R2a.SecCoverage.CoverageBound`)

Composes `R2a.BgsOccupancyBase`, `R2a.BgsOccupancyTables`, `R2a.BgsOccupancyDP`, and
`R2a.Occupancy.coverage_bound` to prove `R2a.SecCoverage.CoverageBound` (`≤ R2aRates.rLo`).
-/

namespace ShrincsGolfCandidate.R2a.BgsOccupancy

open ShrincsGolf OracleComp OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.R2a.BgsCode
open ShrincsGolfCandidate.R2a.Occupancy (binom scaledDen)
open scoped ENNReal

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
      ∑ q ∈ Finset.range (n + 1), binom Occupancy.treeRate n q * treeUpper q := by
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
        (∑ q ∈ Finset.range (n + 1), binom Occupancy.treeRate n q * treeUpper q)]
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
          have htr : (1 : ℚ) / (HT_TOTAL_TREES : ℚ) = Occupancy.treeRate := by
            unfold Occupancy.treeRate
            rw [show HT_TOTAL_TREES = Occupancy.trees by decide]
          simpa only [Fintype.card_fin, htr] using h

private theorem avg_coverage_lifetime (ht : tablesCorrect) (n : Nat) (hn : n ≤ Occupancy.signatures) :
    Occupancy.acceptRate * avg (fun p : (Fin n → HMsgDecoded) × HMsgDecoded =>
        indic (bgsCovered (List.ofFn p.1) p.2)) ≤ Occupancy.rLo := by
  have hac : 0 ≤ Occupancy.acceptRate := by unfold Occupancy.acceptRate; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (avg_history_mono hn) hac)
  apply le_trans (mul_le_mul_of_nonneg_left (avg_coverage_bound ht Occupancy.signatures) hac)
  exact Occupancy.coverage_bound treeUpper treeUpper_nonneg treeUpper_le_one fun q hq =>
    (treeUpper_small q (Nat.lt_succ_iff.mp hq)).trans_eq (by rw [dpCounts_correct q hq])

private theorem ofReal_occupancy_rLo_eq :
    ENNReal.ofReal ((Occupancy.rLo : ℚ) : ℝ) = R2aRates.rLo := by
  have hq : Occupancy.rLo = (((2 ^ 62 - (R2aRates.q5 + 1)) * 2 ^ 67 : Nat) : ℚ) / 2 ^ 256 := by
    norm_num [Occupancy.rLo, R2aRates.q5]
  have hr : ((Occupancy.rLo : ℚ) : ℝ) =
      ((((2 ^ 62 - (R2aRates.q5 + 1)) * 2 ^ 67 : Nat) : ℝ) / (2 : ℝ) ^ 256) := by
    rw [hq]
    push_cast
    rfl
  rw [hr, ENNReal.ofReal_div_of_pos (by positivity)]
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity)]
  simp only [ENNReal.ofReal_ofNat, R2aRates.rLo, R2aRates.unitRisk, div_eq_mul_inv]

/-- Exact unconditional R2a BGS-CC coverage risk bound:
for any `n ≤ 2^40` independent uniform `HMsgDecoded` signing histories and an independent
uniform 256-bit `H_MSG` output `x`, the probability that `x` is accepted AND covered by `hist`
is at most `R2aRates.rLo`. -/
theorem prob_hmsgAccept_and_bgsCovered_le (n : Nat) (hn : n ≤ 2 ^ 40) :
    Pr[fun p : (Fin n → HMsgDecoded) × BitVec 256 =>
        hmsgAccept p.2 = true ∧ bgsCovered (List.ofFn p.1) (decodeHMsg p.2) |
      do
        let hist ← $ᵗ (Fin n → HMsgDecoded)
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ R2aRates.rLo := by
  rw [avg_acceptance]
  have h := avg_coverage_lifetime tables_valid n hn
  calc
    _ ≤ ENNReal.ofReal ((Occupancy.rLo : ℚ) : ℝ) :=
      ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
    _ = R2aRates.rLo := ofReal_occupancy_rLo_eq

/-- Equivalent list-tape version (`List.ofFn <$> $ᵗ (Fin n → HMsgDecoded)`), matching
`R2a.SecCoverage.CoverageBound`. -/
theorem prob_hmsgAccept_and_bgsCovered_list_le (n : Nat) (hn : n ≤ 2 ^ 40) :
    Pr[fun p : List HMsgDecoded × BitVec 256 =>
        hmsgAccept p.2 = true ∧ bgsCovered p.1 (decodeHMsg p.2) |
      do
        let hist ← List.ofFn <$> ($ᵗ (Fin n → HMsgDecoded))
        let x ← $ᵗ BitVec 256
        pure (hist, x)] ≤ R2aRates.rLo := by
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

/-- Certificate discharging `R2a.SecCoverage.CoverageBound`. -/
theorem coverageBound : SecCoverage.CoverageBound :=
  prob_hmsgAccept_and_bgsCovered_list_le

end ShrincsGolfCandidate.R2a.BgsOccupancy
