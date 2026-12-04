import ShrincsGolf.Oracle
import VCVio.EvalDist.Expectation
import VCVio.EvalDist.IndepProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Wave 2 Adaptive Occupancy Concentration (`H = 2^44`, `r = 2^40`, FORS `6 × 14 + 2 × 13`)

Proves exact-bin factorial moments for `2^40` uniform positions in `BitVec 44`,
concentration of `∑ p, (visits h p)^8` around `T₈(1/16) * 2^44` with threshold
`C_star = 14734710725215 ≤ 511 * 2^35 = (2^-127 - 2^-136) * 2^178 / 128`, expected surplus `≤ 2^-254`,
and the generic adaptive-query accounting theorem `adaptive_transcript_bound`
bridging history-dependent adversaries (with `< Q` paid probes, `1 ≤ Q ≤ 2^127`)
to total expected charge `≤ Q / 2^127`.
-/

namespace ShrincsGolfCandidate.W2.Sec.Occupancy

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

/-- FORS instance position: 44 bits (`H = 2^44` instances). -/
abbrev Pos := BitVec 44

/-- Signing tape of `n` i.i.d. uniform positions. -/
abbrev Tape := List Pos

def sampleTape : Nat → ProbComp Tape
  | 0 => pure []
  | n + 1 => do
      let p ← ($ᵗ Pos : ProbComp Pos)
      let rest ← sampleTape n
      pure (p :: rest)

abbrev vecTape (n : Nat) : ProbComp (Fin n → Pos) :=
  Fin.mOfFn n fun _ => ($ᵗ Pos : ProbComp Pos)

theorem sampleTape_eq_map_vec (n : Nat) : sampleTape n = List.ofFn <$> vecTape n := by
  induction n with
  | zero => simp [sampleTape, vecTape, Fin.mOfFn]
  | succ n ih =>
      simp only [sampleTape, ih, vecTape, Fin.mOfFn, map_bind, map_pure, bind_map_left,
        List.ofFn_cons]

theorem sampleTape_length {n : Nat} {h : Tape} (hh : h ∈ support (sampleTape n)) :
    h.length = n := by
  induction n generalizing h with
  | zero => simpa [sampleTape] using hh
  | succ n ih =>
      rw [sampleTape, mem_support_bind_iff] at hh
      obtain ⟨p, _, hh⟩ := hh
      rw [mem_support_bind_iff] at hh
      obtain ⟨rest, hr, hh⟩ := hh
      simp only [mem_support_pure_iff] at hh
      subst h
      simp [ih hr]

/-- Number of occurrences of position `p` in tape `h`. -/
def visits (h : Tape) (p : Pos) : Nat := h.count p

def vecVisits {n : Nat} (v : Fin n → Pos) (p : Pos) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i = p

theorem visits_ofFn {n : Nat} (v : Fin n → Pos) (p : Pos) :
    visits (List.ofFn v) p = (vecVisits v p).card := by
  induction n with
  | zero => simp [visits, vecVisits]
  | succ n ih =>
      rw [List.ofFn_succ]
      simp only [visits, List.count_cons, vecVisits, Finset.card_eq_sum_ones, Finset.sum_filter,
        Fin.sum_univ_succ]
      have ht := ih (fun i => v i.succ)
      simp only [visits, vecVisits, Finset.card_eq_sum_ones, Finset.sum_filter] at ht
      by_cases h : v 0 = p
      · simp [h, ht, Nat.add_comm]
      · simp [h, ht]

/-- Positions visited *exactly* `m` times on tape `h`. -/
def exactBins (m : Nat) (h : Tape) : Finset Pos :=
  Finset.univ.filter fun p => visits h p = m

/-! ### Exact-bin simultaneous probability and factorial moments -/

private theorem card_pos : Fintype.card Pos = 2 ^ 44 := by
  simp [Pos]

private theorem prob_eq_pos (p : Pos) :
    Pr[fun x : Pos => x = p | ($ᵗ Pos : ProbComp Pos)] = ((2 : ENNReal) ^ 44)⁻¹ := by
  rw [probEvent_eq_eq_probOutput, probOutput_uniformSample, card_pos]
  norm_num

private theorem prob_notMem_pos (s : Finset Pos) :
    Pr[fun x : Pos => x ∉ s | ($ᵗ Pos : ProbComp Pos)] =
      ((2 ^ 44 - s.card : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹ := by
  rw [probEvent_eq_tsum_ite, tsum_fintype]
  have hterm : ∀ x : Pos,
      (if x ∉ s then Pr[= x | ($ᵗ Pos : ProbComp Pos)] else 0) =
      if x ∉ s then ((2 : ENNReal) ^ 44)⁻¹ else 0 := by
    intro x
    split
    · rw [probOutput_uniformSample, card_pos]; norm_num
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : Pos => x ∉ s)).card = 2 ^ 44 - s.card := by
    have h1 : Finset.univ.filter (fun x : Pos => x ∉ s) = Finset.univ \ s := by
      ext x; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_pos]
  rw [hcard]

private theorem forced_exact {n : Nat} (ix : Finset (Fin n)) (atIx : Fin n → Pos)
    (s : Finset Pos) :
    Pr[fun v : Fin n → Pos => ∀ i : Fin n, if i ∈ ix then v i = atIx i else v i ∉ s | vecTape n] =
      (((2 : ENNReal) ^ 44)⁻¹) ^ ix.card *
        (((2 ^ 44 - s.card : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹) ^ (n - ix.card) := by
  rw [probEvent_forall_coord_mOfFn n (fun _ => ($ᵗ Pos : ProbComp Pos))
    (fun i x => if i ∈ ix then x = atIx i else x ∉ s)]
  have hsplit : ∀ i : Fin n,
      Pr[fun x : Pos => if i ∈ ix then x = atIx i else x ∉ s | ($ᵗ Pos : ProbComp Pos)] =
      if i ∈ ix then ((2 : ENNReal) ^ 44)⁻¹
      else ((2 ^ 44 - s.card : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹ := by
    intro i
    by_cases hi : i ∈ ix
    · simp only [hi, if_true, prob_eq_pos]
    · simp only [hi, if_false, prob_notMem_pos]
  simp_rw [hsplit]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (· ∈ ix)).card = ix.card := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : (Finset.univ.filter (· ∉ ix)).card = n - ix.card := by
    have heq : Finset.univ.filter (· ∉ ix) = Finset.univ \ ix := by ext i; simp
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2]

private def exactAssigned {n : Nat} {s : Finset Pos} (w : s → Finset (Fin n))
    (v : Fin n → Pos) : Prop :=
  (∀ p : s, ∀ i ∈ w p, v i = p.val) ∧ (∀ i : Fin n, (∀ p : s, i ∉ w p) → v i ∉ s)

private theorem exact_witness {n m : Nat} {s : Finset Pos} (w : s → Finset (Fin n))
    (sizes : ∀ p, (w p).card = m) :
    Pr[exactAssigned w | vecTape n] ≤
      (((2 : ENNReal) ^ 44)⁻¹) ^ (s.card * m) *
        (((2 ^ 44 - s.card : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹) ^ (n - s.card * m) := by
  classical
  let ids : Finset (Fin n) := Finset.univ.biUnion w
  by_cases disj : ((Finset.univ : Finset s) : Set s).PairwiseDisjoint w
  · have hc : ids.card = s.card * m := by
      rw [show ids = Finset.univ.biUnion w from rfl, Finset.card_biUnion disj]
      simp [sizes]
    let chosen (i : Fin n) : Pos :=
      if hi : i ∈ ids then ((Finset.mem_biUnion.mp hi).choose : s).val else 0
    refine (probEvent_mono'' (q := fun v => ∀ i : Fin n, if i ∈ ids then v i = chosen i else v i ∉ s) ?_).trans_eq ?_
    · intro v hv i
      by_cases hi : i ∈ ids
      · simp only [hi, if_true, chosen, dif_pos hi]
        exact hv.1 _ i (Finset.mem_biUnion.mp hi).choose_spec.2
      · simp only [hi, if_false]
        apply hv.2 i
        intro p hp
        exact hi (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hp⟩)
    · rw [forced_exact, hc]
  · have noMatch (v : Fin n → Pos) : ¬ exactAssigned w v := by
      intro hm
      apply disj
      intro p _ q _ hne
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact hne (Subtype.ext ((hm.1 p i hi).symm.trans (hm.1 q i hj)))
    rw [probEvent_eq_zero (fun v _ => noMatch v)]
    exact zero_le

theorem simultaneous_exact {n m : Nat} (s : Finset Pos) :
    Pr[fun v : Fin n → Pos => ∀ p : s, (vecVisits v p.val).card = m | vecTape n] ≤
      (n.choose m : ENNReal) ^ s.card *
        (((2 : ENNReal) ^ 44)⁻¹) ^ (s.card * m) *
        (((2 ^ 44 - s.card : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹) ^ (n - s.card * m) := by
  classical
  let witnesses := Fintype.piFinset fun _ : s => (Finset.univ : Finset (Fin n)).powersetCard m
  refine (probEvent_mono'' (q := fun v => ∃ w ∈ witnesses, exactAssigned w v) ?_).trans ?_
  · intro v hv
    refine ⟨fun p => vecVisits v p.val,
      Fintype.mem_piFinset.mpr fun p =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv p⟩, ?_, ?_⟩
    · intro p i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi hmem
      exact hi ⟨v i, hmem⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  · refine (probEvent_exists_finset_le_sum witnesses _ exactAssigned).trans ?_
    refine (Finset.sum_le_sum (g := fun _ =>
      (((2 : ENNReal) ^ 44)⁻¹) ^ (s.card * m) *
        (((2 ^ 44 - s.card : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹) ^ (n - s.card * m)) ?_).trans_eq ?_
    · intro w hw
      exact exact_witness w fun p => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hw p)).2
    · simp [witnesses, Fintype.card_piFinset, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]

private theorem count_choose_sets {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (k : Nat) :
    (((Finset.univ.filter P).card.choose k : Nat) : ENNReal) =
      ∑ s ∈ (Finset.univ : Finset α).powersetCard k, if (∀ p : s, P p.val) then 1 else 0 := by
  classical
  have filt : ((Finset.univ : Finset α).powersetCard k).filter (fun (s : Finset α) => ∀ p : s, P p.val) =
      (Finset.univ.filter P).powersetCard k := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hk, hp⟩
      exact ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp ⟨x, hx⟩⟩, hk⟩
    · rintro ⟨hs, hk⟩
      exact ⟨hk, fun x => (Finset.mem_filter.mp (hs x.property)).2⟩
  rw [Finset.sum_boole, filt, Finset.card_powersetCard]

theorem exact_bin_factorial_moment (n m k : Nat) :
    expectedValue (sampleTape n) (fun h => ((exactBins m h).card.choose k : ENNReal)) ≤
      ((2 ^ 44 : Nat).choose k : ENNReal) * (n.choose m : ENNReal) ^ k *
        (((2 : ENNReal) ^ 44)⁻¹) ^ (k * m) *
        (((2 ^ 44 - k : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹) ^ (n - k * m) := by
  let sets := (Finset.univ : Finset Pos).powersetCard k
  have hcount (h : Tape) : ((exactBins m h).card.choose k : ENNReal) =
      ∑ s ∈ sets, if (∀ p : s, visits h p.val = m) then 1 else 0 :=
    count_choose_sets (fun p : Pos => visits h p = m) k
  simp_rw [hcount]
  rw [expectedValue_finsetSum]
  simp_rw [expectedValue_ite_one]
  refine (Finset.sum_le_sum (s := sets) (g := fun _ =>
      (n.choose m : ENNReal) ^ k *
        (((2 : ENNReal) ^ 44)⁻¹) ^ (k * m) *
        (((2 ^ 44 - k : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹) ^ (n - k * m)) ?_).trans_eq ?_
  · intro s hs
    rw [sampleTape_eq_map_vec, probEvent_map]
    simp only [Function.comp_def, visits_ofFn]
    have hk : s.card = k := (Finset.mem_powersetCard.mp hs).2
    simpa [hk] using simultaneous_exact (n := n) (m := m) s
  · simp [sets, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]

/-! ### Real-valued bounds on factorial moments and positive excess -/

abbrev asE (r : ℝ) : ENNReal := ENNReal.ofReal r
abbrev H : ℝ := (2 : ℝ) ^ 44
abbrev N_LIFE : Nat := 2 ^ 40

/-- Raw upper mean `H * (1/16)^m / m!`. -/
noncomputable def muRaw (m : Nat) : ℝ := H * ((1 / 16 : ℝ) ^ m) / (m.factorial : ℝ)

/-- Tightened upper mean `H * (1/16)^m / m! * (1879 / 2000)` valid when `k * m ≤ 150000`. -/
noncomputable def muTight (m : Nat) : ℝ := muRaw m * (1879 / 2000 : ℝ)

theorem one_sub_pow_le_exp_real (p : ℝ) (hp1 : p ≤ 1) (T : Nat) :
    (1 - p) ^ T ≤ Real.exp (-(p * T)) := by
  have hp0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p); linarith
  calc (1 - p) ^ T ≤ Real.exp (-p) ^ T := pow_le_pow_left₀ hp0 h1 T
    _ = Real.exp (-(p * T)) := by rw [← Real.exp_nat_mul]; ring_nf

private theorem exp_neg_tight (km : Nat) (hkm : km ≤ 150000) :
    Real.exp (-(((N_LIFE - km : Nat) : ℝ) / H)) ≤ 1879 / 2000 := by
  have hkm_le : km ≤ N_LIFE := by unfold N_LIFE; omega
  have hx0 : (62499 / 1000000 : ℝ) ≤ ((N_LIFE - km : Nat) : ℝ) / H := by
    rw [Nat.cast_sub hkm_le]
    have hkm' : (km : ℝ) ≤ 150000 := by exact_mod_cast hkm
    unfold N_LIFE H
    norm_num
    linarith
  have hsum : (2000 / 1879 : ℝ) ≤ Real.exp (62499 / 1000000 : ℝ) := by
    have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 62499 / 1000000) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4
    norm_num at h4 ⊢
    linarith
  have hpos : (0 : ℝ) < 2000 / 1879 := by norm_num
  calc Real.exp (-(((N_LIFE - km : Nat) : ℝ) / H))
      ≤ Real.exp (-(62499 / 1000000 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (62499 / 1000000 : ℝ))⁻¹ := Real.exp_neg _
    _ ≤ (2000 / 1879 : ℝ)⁻¹ := inv_anti₀ hpos hsum
    _ = 1879 / 2000 := by norm_num

private theorem raw_moment_real (m k : Nat) :
    (((2 ^ 44 : Nat).choose k : ℝ)) * ((N_LIFE.choose m : ℝ)) ^ k * (H⁻¹) ^ (k * m) ≤
      (muRaw m) ^ k / (k.factorial : ℝ) := by
  have h1 : (((2 ^ 44 : Nat).choose k : ℝ)) ≤ H ^ k / (k.factorial : ℝ) := by
    have he : ((2 ^ 44 : Nat) : ℝ) = H := by unfold H; norm_num
    exact he ▸ (Nat.choose_le_pow_div (α := ℝ) k (2 ^ 44))
  have h2 : ((N_LIFE.choose m : ℝ)) ≤ ((N_LIFE : ℝ) ^ m) / (m.factorial : ℝ) :=
    Nat.choose_le_pow_div (α := ℝ) m N_LIFE
  calc _ ≤ (H ^ k / (k.factorial : ℝ)) * (((N_LIFE : ℝ) ^ m) / (m.factorial : ℝ)) ^ k *
            (H⁻¹) ^ (k * m) := by gcongr
    _ = (H * ((N_LIFE : ℝ) / H) ^ m / (m.factorial : ℝ)) ^ k / (k.factorial : ℝ) := by
          rw [Nat.mul_comm k m, pow_mul]
          simp only [div_eq_mul_inv, mul_pow]
          ring
    _ = (muRaw m) ^ k / (k.factorial : ℝ) := by
          rw [show (N_LIFE : ℝ) / H = 1 / 16 by unfold N_LIFE H; norm_num]
          rfl

private theorem factor_le_one (k : Nat) (e : Nat) :
    (((2 ^ 44 - k : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹) ^ e ≤ 1 := by
  have h1 : (((2 ^ 44 - k : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹) ≤ 1 := by
    have hle : ((2 ^ 44 - k : Nat) : ENNReal) ≤ (2 : ENNReal) ^ 44 := by
      exact_mod_cast Nat.sub_le (2 ^ 44) k
    calc _ ≤ (2 : ENNReal) ^ 44 * ((2 : ENNReal) ^ 44)⁻¹ := mul_le_mul' hle le_rfl
      _ = 1 := ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  calc _ ≤ (1 : ENNReal) ^ e := pow_le_pow_left' h1 e
    _ = 1 := one_pow e

theorem moment_raw (m k : Nat) :
    expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card.choose k : ENNReal)) ≤
      asE ((muRaw m) ^ k / (k.factorial : ℝ)) := by
  refine (exact_bin_factorial_moment N_LIFE m k).trans ?_
  have hdrop :
      ((2 ^ 44 : Nat).choose k : ENNReal) * (N_LIFE.choose m : ENNReal) ^ k *
        (((2 : ENNReal) ^ 44)⁻¹) ^ (k * m) *
        (((2 ^ 44 - k : Nat) : ENNReal) * ((2 : ENNReal) ^ 44)⁻¹) ^ (N_LIFE - k * m) ≤
      ((2 ^ 44 : Nat).choose k : ENNReal) * (N_LIFE.choose m : ENNReal) ^ k *
        (((2 : ENNReal) ^ 44)⁻¹) ^ (k * m) := by
    simpa using mul_le_mul' le_rfl (factor_le_one k (N_LIFE - k * m))
  refine hdrop.trans ?_
  have conv := ENNReal.ofReal_le_ofReal (raw_moment_real m k)
  simp only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 ^ 44 : Nat).choose k : ℝ) * (N_LIFE.choose m : ℝ) ^ k),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 ^ 44 : Nat).choose k : ℝ)),
    ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (N_LIFE.choose m : ℝ)),
    ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ H⁻¹),
    ENNReal.ofReal_inv_of_pos (by unfold H; positivity : 0 < H),
    ENNReal.ofReal_natCast] at conv
  simpa only [H, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using conv

theorem moment_tight (m k : Nat) (hkm : k * m ≤ 150000) (hk : k ≤ 2 ^ 44) :
    expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card.choose k : ENNReal)) ≤
      asE ((muTight m) ^ k / (k.factorial : ℝ)) := by
  refine (exact_bin_factorial_moment N_LIFE m k).trans ?_
  have hreal :
      (((2 ^ 44 : Nat).choose k : ℝ)) * ((N_LIFE.choose m : ℝ)) ^ k * (H⁻¹) ^ (k * m) *
        ((((2 ^ 44 - k : Nat) : ℝ) * H⁻¹) ^ (N_LIFE - k * m)) ≤
      (muTight m) ^ k / (k.factorial : ℝ) := by
    have hfac : (((2 ^ 44 - k : Nat) : ℝ) * H⁻¹) ^ (N_LIFE - k * m) ≤ (1879 / 2000 : ℝ) ^ k := by
      have heq : (((2 ^ 44 - k : Nat) : ℝ) * H⁻¹) = 1 - (k : ℝ) / H := by
        rw [Nat.cast_sub hk]
        have hH : ((2 ^ 44 : Nat) : ℝ) = H := by unfold H; norm_num
        rw [hH]
        have hne : H ≠ 0 := by unfold H; positivity
        field_simp
      rw [heq]
      have h1 : (1 - (k : ℝ) / H) ^ (N_LIFE - k * m) ≤
          Real.exp (-((k : ℝ) / H * ((N_LIFE - k * m : Nat) : ℝ))) :=
        one_sub_pow_le_exp_real ((k : ℝ) / H) (by
          rw [div_le_one (by unfold H; positivity)]
          have hle : (k : ℝ) ≤ ((2 ^ 44 : Nat) : ℝ) := Nat.cast_le.mpr hk
          rw [Nat.cast_pow, Nat.cast_ofNat] at hle
          exact hle) (N_LIFE - k * m)
      have h2 : Real.exp (-((k : ℝ) / H * ((N_LIFE - k * m : Nat) : ℝ))) =
          (Real.exp (-(((N_LIFE - k * m : Nat) : ℝ) / H))) ^ k := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [h2] at h1
      exact h1.trans (pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_tight (k * m) hkm) k)
    calc _ ≤ ((muRaw m) ^ k / (k.factorial : ℝ)) * (1879 / 2000 : ℝ) ^ k := by
              exact mul_le_mul (raw_moment_real m k) hfac (by positivity) (by unfold muRaw H; positivity)
      _ = (muTight m) ^ k / (k.factorial : ℝ) := by
            unfold muTight; rw [mul_pow]; ring
  have conv := ENNReal.ofReal_le_ofReal hreal
  have hnn1 : (0 : ℝ) ≤ ((2 ^ 44 : Nat).choose k : ℝ) * (N_LIFE.choose m : ℝ) ^ k * (H⁻¹) ^ (k * m) := by
    unfold H; positivity
  have hnn2 : (0 : ℝ) ≤ ((2 ^ 44 : Nat).choose k : ℝ) * (N_LIFE.choose m : ℝ) ^ k := by positivity
  have hnn3 : (0 : ℝ) ≤ ((2 ^ 44 - k : Nat) : ℝ) * H⁻¹ := by unfold H; positivity
  simp only [ENNReal.ofReal_mul hnn1, ENNReal.ofReal_mul hnn2,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 ^ 44 : Nat).choose k : ℝ)),
    ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (N_LIFE.choose m : ℝ)),
    ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ H⁻¹),
    ENNReal.ofReal_pow hnn3,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 ^ 44 - k : Nat) : ℝ)),
    ENNReal.ofReal_inv_of_pos (by unfold H; positivity : 0 < H),
    ENNReal.ofReal_natCast] at conv
  simpa only [H, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using conv

/-- Pascal positive-part inequality: `(b - t) * C(t, k) ≤ C(b, k + 1)`. -/
theorem excess_mul (b t k : Nat) : (b - t) * t.choose k ≤ b.choose (k + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
      by_cases ht : t ≤ b
      · rw [Nat.succ_sub ht, Nat.succ_mul, Nat.choose_succ_succ]
        exact (Nat.add_le_add ih (Nat.choose_le_choose k ht)).trans_eq (Nat.add_comm _ _)
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_mul]; exact Nat.zero_le _

theorem excess_of_moment (m t k : Nat) (M : ℝ) (hk : k ≤ t)
    (hm : expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card.choose (k + 1) : ENNReal)) ≤
      asE (M ^ (k + 1) / ((k + 1).factorial : ℝ))) :
    expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card - t : Nat)) ≤
      asE (M ^ (k + 1) / ((k + 1).factorial : ℝ) / (t.choose k : ℝ)) := by
  have ht : 0 < t.choose k := Nat.choose_pos hk
  have hp : (t.choose k : ENNReal) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ht
  have hfin : (t.choose k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hx : expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card - t : Nat)) *
      (t.choose k : ENNReal) ≤ asE (M ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    rw [← expectedValue_mul_const]
    exact (expectedValue_mono _ fun h => by
      exact_mod_cast excess_mul (exactBins m h).card t k).trans hm
  calc _ = (expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card - t : Nat)) *
              (t.choose k : ENNReal)) * (t.choose k : ENNReal)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hp hfin, mul_one]
    _ ≤ asE (M ^ (k + 1) / ((k + 1).factorial : ℝ)) * (t.choose k : ENNReal)⁻¹ :=
          mul_le_mul' hx le_rfl
    _ = _ := by
          rw [asE, asE, ENNReal.ofReal_div_of_pos (by exact_mod_cast ht : (0 : ℝ) < t.choose k),
            ENNReal.ofReal_natCast]
          rfl

/-- Symbolic exponential excess bound (avoids computing huge powers in `norm_num`). -/
theorem excess_exp_bound (m t k : Nat) (hk : k ≤ t) (hkm : (k + 1) * m ≤ 150000)
    (hkH : k + 1 ≤ 2 ^ 44)
    (_hden_pos : muTight m ≤ ((t + 1 - k : Nat) : ℝ))
    (hkd : (105 : ℝ) ≤ (k : ℝ) * ((((t + 1 - k : Nat) : ℝ) - muTight m) / ((t + 1 - k : Nat) : ℝ)))
    (hpref : ((m : ℝ) ^ 8) * (muTight m / (k + 1 : ℝ)) ≤ H * (2 : ℝ) ^ 18) :
    ((m ^ 8 : Nat) : ENNReal) *
      expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card - t : Nat)) ≤
      asE (H / (2 : ℝ) ^ 132) := by
  have hM0 : 0 ≤ muTight m := by unfold muTight muRaw H; positivity
  have hex := excess_of_moment m t k (muTight m) hk (moment_tight m (k + 1) hkm hkH)
  refine (mul_le_mul' le_rfl hex).trans ?_
  rw [← ENNReal.ofReal_natCast (m ^ 8), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  set D : ℝ := ((t + 1 - k : Nat) : ℝ)
  have hDpos : 0 < D := by
    change (0 : ℝ) < ((t + 1 - k : Nat) : ℝ)
    exact_mod_cast (show 0 < t + 1 - k by omega)
  have hden : (k + 1 : ℝ) * D ^ k ≤ ((k + 1).factorial : ℝ) * (t.choose k : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change ((t + 1 - k : Nat) : ℝ) ^ k ≤ (k.factorial : ℝ) * (t.choose k : ℝ)
    exact_mod_cast (t.pow_sub_le_descFactorial k).trans_eq (Nat.descFactorial_eq_factorial_mul_choose _ _)
  have hstep1 : (muTight m) ^ (k + 1) / ((k + 1).factorial : ℝ) / (t.choose k : ℝ) ≤
      (muTight m / (k + 1 : ℝ)) * (muTight m / D) ^ k := by
    rw [div_div]
    have h1 := div_le_div_of_nonneg_left (pow_nonneg hM0 (k + 1)) (mul_pos (by positivity) (pow_pos hDpos k)) hden
    refine h1.trans_eq ?_
    rw [pow_succ, div_pow]
    field_simp
  have hdelta : muTight m / D = 1 - (D - muTight m) / D := by
    field_simp; ring
  have hdelta_le1 : (D - muTight m) / D ≤ 1 := by
    rw [div_le_one hDpos]; linarith
  have hpow : (muTight m / D) ^ k ≤ (2 : ℝ)⁻¹ ^ (150 : Nat) := by
    rw [hdelta]
    have h1 := one_sub_pow_le_exp_real ((D - muTight m) / D) hdelta_le1 k
    have hl := Real.log_two_lt_d9
    have h150 : 150 * Real.log 2 ≤ (D - muTight m) / D * (k : ℝ) := by nlinarith
    have h2 : Real.exp (-((D - muTight m) / D * (k : ℝ))) ≤ Real.exp (-(150 * Real.log 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(150 * Real.log 2)) = (2 : ℝ)⁻¹ ^ (150 : Nat) := by
      rw [Real.exp_neg, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.exp_log (by positivity),
        inv_pow]
      norm_num
    exact h1.trans (h2.trans h3.le)
  have hcast : ((m ^ 8 : Nat) : ℝ) = (m : ℝ) ^ 8 := by push_cast; rfl
  rw [hcast]
  calc (m : ℝ) ^ 8 * ((muTight m) ^ (k + 1) / ((k + 1).factorial : ℝ) / (t.choose k : ℝ))
      ≤ (m : ℝ) ^ 8 * ((muTight m / (k + 1 : ℝ)) * (muTight m / D) ^ k) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = ((m : ℝ) ^ 8 * (muTight m / (k + 1 : ℝ))) * (muTight m / D) ^ k := by ring
    _ ≤ (H * (2 : ℝ) ^ 18) * (2 : ℝ)⁻¹ ^ (150 : Nat) := by
          exact mul_le_mul hpref hpow (pow_nonneg (div_nonneg hM0 hDpos.le) k) (by unfold H; positivity)
    _ = H / (2 : ℝ) ^ 132 := by
          rw [inv_pow]
          have : (2 : ℝ) ^ (150 : Nat) = (2 : ℝ) ^ (18 : Nat) * (2 : ℝ) ^ (132 : Nat) := by norm_num
          rw [this]
          field_simp

theorem excess_medium_bound (m t : Nat)
    (hnum : ((m : ℝ) ^ 8) * ((muRaw m) ^ (t + 1) / ((t + 1).factorial : ℝ)) ≤ H / (2 : ℝ) ^ 132) :
    ((m ^ 8 : Nat) : ENNReal) *
      expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card - t : Nat)) ≤
      asE (H / (2 : ℝ) ^ 132) := by
  have hex := excess_of_moment m t t (muRaw m) le_rfl (moment_raw m (t + 1))
  simp only [Nat.choose_self, Nat.cast_one, div_one] at hex
  refine (mul_le_mul' le_rfl hex).trans ?_
  rw [← ENNReal.ofReal_natCast (m ^ 8), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa using hnum

/-! ### Concrete caps for `m = 1..26` and geometric tail for `m ≥ 27` -/

def cap : Nat → Nat
  | 1 => 1033714929464
  | 2 => 32326306523
  | 3 => 673985587
  | 4 => 10575134
  | 5 => 139169
  | 6 => 2255
  | 7 => 190
  | 8 => 150
  | 9 => 9
  | 10 => 5
  | 11 => 4
  | 12 => 3
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => 1
  | _ => 0

def C_star : Nat := 14734710725215

theorem C_star_mul_128 : C_star * 128 ≤ 511 * 2 ^ 42 := by norm_num [C_star]

theorem caps_total : ∑ m ∈ Finset.Icc 1 26, m ^ 8 * cap m ≤ C_star := by
  decide +kernel

theorem finite_level_rate (m : Nat) (hlo : 1 ≤ m) (hhi : m ≤ 26) :
    ((m ^ 8 : Nat) : ENNReal) *
      expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card - cap m : Nat)) ≤
      asE (H / (2 : ℝ) ^ 132) := by
  interval_cases m
  · exact excess_exp_bound 1 (cap 1) 149999 (by norm_num [cap]) (by norm_num) (by norm_num)
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
  · exact excess_exp_bound 2 (cap 2) 74999 (by norm_num [cap]) (by norm_num) (by norm_num)
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
  · exact excess_exp_bound 3 (cap 3) 49999 (by norm_num [cap]) (by norm_num) (by norm_num)
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
  · exact excess_exp_bound 4 (cap 4) 37499 (by norm_num [cap]) (by norm_num) (by norm_num)
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
  · exact excess_exp_bound 5 (cap 5) 5000 (by norm_num [cap]) (by norm_num) (by norm_num)
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
  · exact excess_exp_bound 6 (cap 6) 400 (by norm_num [cap]) (by norm_num) (by norm_num)
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
  · exact excess_exp_bound 7 (cap 7) 150 (by norm_num [cap]) (by norm_num) (by norm_num)
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
  · exact excess_exp_bound 8 (cap 8) 150 (by norm_num [cap]) (by norm_num) (by norm_num)
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
      (by norm_num [cap, muTight, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 9 (cap 9) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 10 (cap 10) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 11 (cap 11) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 12 (cap 12) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 13 (cap 13) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 14 (cap 14) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 15 (cap 15) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 16 (cap 16) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 17 (cap 17) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 18 (cap 18) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 19 (cap 19) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 20 (cap 20) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 21 (cap 21) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 22 (cap 22) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 23 (cap 23) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 24 (cap 24) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 25 (cap 25) (by norm_num [cap, muRaw, H, Nat.factorial])
  · exact excess_medium_bound 26 (cap 26) (by norm_num [cap, muRaw, H, Nat.factorial])

noncomputable def tailTerm (m : Nat) : ℝ := (m : ℝ) ^ 8 * muRaw m

private theorem tail_step (m : Nat) (hm : 27 ≤ m) : tailTerm (m + 1) ≤ tailTerm m / 2 := by
  have h1 : ((m + 1 : Nat) : ℝ) ^ 8 ≤ 2 * (m : ℝ) ^ 8 := by
    have hfrac : (m : ℝ) + 1 ≤ (28 / 27 : ℝ) * (m : ℝ) := by
      have hr : (27 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hp := pow_le_pow_left₀ (by positivity) hfrac 8
    rw [mul_pow] at hp
    rw [Nat.cast_add_one]
    exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num : (28 / 27 : ℝ) ^ 8 ≤ 2) (by positivity))
  have h2 : muRaw (m + 1) ≤ muRaw m / 8 := by
    rw [muRaw, muRaw, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
    have hf : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hc : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hcast : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc _ = (H * (1 / 16 : ℝ) ^ m / (m.factorial : ℝ) / 16) / ((m : ℝ) + 1) := by field_simp
      _ ≤ H * (1 / 16 : ℝ) ^ m / (m.factorial : ℝ) / 16 := div_le_self (by unfold H; positivity) hc
      _ ≤ _ := by
          have : (0 : ℝ) ≤ H * (1 / 16 : ℝ) ^ m / (m.factorial : ℝ) := by unfold H; positivity
          linarith
  have hm0 : 0 ≤ muRaw m := by unfold muRaw H; positivity
  have hn0 : 0 ≤ muRaw (m + 1) := by unfold muRaw H; positivity
  have hmul := mul_le_mul h1 h2 hn0 (by positivity)
  unfold tailTerm
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) ^ 8 by positivity) hm0]

private theorem tail_by_index (r : Nat) : tailTerm (27 + r) ≤ tailTerm 27 * (1 / 2 : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ, ← mul_assoc]
      exact (tail_step (27 + r) (by omega)).trans (by linarith)

private theorem tail27_le : tailTerm 27 ≤ H / (2 : ℝ) ^ 135 := by
  norm_num [tailTerm, muRaw, H, Nat.factorial]

private theorem sum_half_pow_le (K : Nat) : ∑ r ∈ Finset.range K, (1 / 2 : ℝ) ^ r ≤ 2 := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      have hgeo : ∑ r ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ r = 2 - (1 / 2 : ℝ) ^ K := by
        clear ih
        induction K with
        | zero => norm_num
        | succ k hk =>
            rw [Finset.sum_range_succ, hk, pow_succ]
            ring
      rw [hgeo]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      linarith

theorem tail_level_rate (r : Nat) :
    (((27 + r) ^ 8 : Nat) : ENNReal) *
      expectedValue (sampleTape N_LIFE) (fun h => ((exactBins (27 + r) h).card : ENNReal)) ≤
      asE (H / (2 : ℝ) ^ 135 * (1 / 2 : ℝ) ^ r) := by
  have h := moment_raw (27 + r) 1
  simp only [Nat.choose_one_right, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [← ENNReal.ofReal_natCast ((27 + r) ^ 8), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hcast : (((27 + r) ^ 8 : Nat) : ℝ) = ((27 + r : Nat) : ℝ) ^ 8 := by push_cast; rfl
  rw [hcast]
  calc ((27 + r : Nat) : ℝ) ^ 8 * muRaw (27 + r)
      = tailTerm (27 + r) := rfl
    _ ≤ tailTerm 27 * (1 / 2 : ℝ) ^ r := tail_by_index r
    _ ≤ H / (2 : ℝ) ^ 135 * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_right tail27_le (by positivity)

/-! ### Decomposition of `∑ p, (visits h p)^8`, expected surplus, and adaptive transcript bound -/

/-- Total 8th-moment occupancy sum `∑ p : Pos, (visits h p)^8`. -/
def sumPow8 (h : Tape) : Nat := ∑ p : Pos, (visits h p) ^ 8

/-- Clipped excess above `C_star`. -/
def clipped (h : Tape) : Nat := sumPow8 h - C_star

/-- Wave 2 empirical `H_msg` FORS+PoW coverage density on tape `h`. -/
noncomputable def density (h : Tape) : ENNReal :=
  (sumPow8 h : ENNReal) * (128 : ENNReal) / (2 : ENNReal) ^ 178

/-- Excess coverage density above `2^-127 - 2^-136`. -/
noncomputable def surplus (h : Tape) : ENNReal :=
  (clipped h : ENNReal) * (128 : ENNReal) / (2 : ENNReal) ^ 178

theorem density_add_advance_le (h : Tape) :
    density h + ((2 : ENNReal) ^ 136)⁻¹ ≤ ((2 : ENNReal) ^ 127)⁻¹ + surplus h := by
  have hle : sumPow8 h ≤ C_star + clipped h := le_add_tsub
  have hcast : (sumPow8 h : ENNReal) ≤ (C_star : ENNReal) + (clipped h : ENNReal) := by
    exact_mod_cast hle
  have h1 : density h ≤ (C_star : ENNReal) * 128 / 2 ^ 178 + surplus h := by
    unfold density surplus
    rw [← ENNReal.add_div, ← add_mul]
    exact mul_le_mul' (mul_le_mul' hcast le_rfl) le_rfl
  have hconst : (C_star : ENNReal) * 128 / 2 ^ 178 + ((2 : ENNReal) ^ 136)⁻¹ ≤
      ((2 : ENNReal) ^ 127)⁻¹ := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [C_star, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
  calc density h + ((2 : ENNReal) ^ 136)⁻¹
      ≤ ((C_star : ENNReal) * 128 / 2 ^ 178 + surplus h) + ((2 : ENNReal) ^ 136)⁻¹ :=
          add_le_add h1 le_rfl
    _ = ((C_star : ENNReal) * 128 / 2 ^ 178 + ((2 : ENNReal) ^ 136)⁻¹) + surplus h := by ac_rfl
    _ ≤ ((2 : ENNReal) ^ 127)⁻¹ + surplus h := add_le_add hconst le_rfl

private theorem sumPow8_decompose {n : Nat} (h : Tape) (hl : h.length ≤ n) :
    sumPow8 h = ∑ m ∈ Finset.Icc 1 n, m ^ 8 * (exactBins m h).card := by
  unfold sumPow8
  have hmaps : ∀ p ∈ (Finset.univ : Finset Pos), visits h p ∈ Finset.range (n + 1) := by
    intro p _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((List.count_le_length).trans hl))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hinner : ∀ m ∈ Finset.range (n + 1),
      ∑ p ∈ Finset.univ.filter (fun p => visits h p = m), (visits h p) ^ 8 =
        m ^ 8 * (exactBins m h).card := by
    intro m _
    have hcongr : ∑ p ∈ Finset.univ.filter (fun p => visits h p = m), (visits h p) ^ 8 =
        ∑ _p ∈ exactBins m h, m ^ 8 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [Finset.sum_congr rfl hinner]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

theorem clipped_le_split (h : Tape) (hl : h.length ≤ N_LIFE) :
    clipped h ≤
      (∑ m ∈ Finset.Icc 1 26, m ^ 8 * ((exactBins m h).card - cap m)) +
        ∑ r ∈ Finset.range (N_LIFE - 26), (27 + r) ^ 8 * (exactBins (27 + r) h).card := by
  rw [clipped, sumPow8_decompose h hl]
  have hpart : Finset.Icc 1 N_LIFE = Finset.Icc 1 26 ∪ Finset.Icc 27 N_LIFE := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; unfold N_LIFE; omega
  have hdisj : Disjoint (Finset.Icc 1 26) (Finset.Icc 27 N_LIFE) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have htail_eq : ∑ m ∈ Finset.Icc 27 N_LIFE, m ^ 8 * (exactBins m h).card =
      ∑ r ∈ Finset.range (N_LIFE - 26), (27 + r) ^ 8 * (exactBins (27 + r) h).card := by
    refine Finset.sum_bij (fun m _ => m - 27) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
    · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_Icc] at hm1 hm2; omega
    · intro r hr; simp only [Finset.mem_range] at hr
      refine ⟨27 + r, ?_, by omega⟩
      simp only [Finset.mem_Icc]; unfold N_LIFE at hr ⊢; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; rw [show 27 + (m - 27) = m by omega]
  rw [htail_eq, tsub_le_iff_left]
  have hhead : ∑ m ∈ Finset.Icc 1 26, m ^ 8 * (exactBins m h).card ≤
      (∑ m ∈ Finset.Icc 1 26, m ^ 8 * cap m) +
        ∑ m ∈ Finset.Icc 1 26, m ^ 8 * ((exactBins m h).card - cap m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ le_add_tsub
  have hcaps := caps_total
  omega

theorem expected_clipped_le :
    expectedValue (sampleTape N_LIFE) (fun h => (clipped h : ENNReal)) ≤
      asE (27 * (H / (2 : ℝ) ^ 132)) := by
  have h1 : expectedValue (sampleTape N_LIFE) (fun h => (clipped h : ENNReal)) ≤
      expectedValue (sampleTape N_LIFE) (fun h =>
        ((∑ m ∈ Finset.Icc 1 26, m ^ 8 * ((exactBins m h).card - cap m)) +
          ∑ r ∈ Finset.range (N_LIFE - 26), (27 + r) ^ 8 * (exactBins (27 + r) h).card : Nat)) := by
    refine expectedValue_mono_of_support fun h hh => ?_
    exact_mod_cast clipped_le_split h (sampleTape_length hh).le
  refine h1.trans ?_
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, expectedValue_add, expectedValue_finsetSum]
  have hpull1 : ∀ m ∈ Finset.Icc 1 26,
      expectedValue (sampleTape N_LIFE) (fun h => ((m ^ 8 : Nat) : ENNReal) * (((exactBins m h).card - cap m : Nat) : ENNReal)) =
        ((m ^ 8 : Nat) : ENNReal) * expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card - cap m : Nat)) := by
    intro m _
    have hcomm : (fun h => ((m ^ 8 : Nat) : ENNReal) * (((exactBins m h).card - cap m : Nat) : ENNReal)) =
        (fun h => (((exactBins m h).card - cap m : Nat) : ENNReal) * ((m ^ 8 : Nat) : ENNReal)) := by
      funext h; exact mul_comm _ _
    rw [hcomm, expectedValue_mul_const, mul_comm]
  have hpull2 : ∀ r ∈ Finset.range (N_LIFE - 26),
      expectedValue (sampleTape N_LIFE) (fun h => (((27 + r) ^ 8 : Nat) : ENNReal) * ((exactBins (27 + r) h).card : ENNReal)) =
        (((27 + r) ^ 8 : Nat) : ENNReal) * expectedValue (sampleTape N_LIFE) (fun h => ((exactBins (27 + r) h).card : ENNReal)) := by
    intro r _
    have hcomm : (fun h => (((27 + r) ^ 8 : Nat) : ENNReal) * ((exactBins (27 + r) h).card : ENNReal)) =
        (fun h => ((exactBins (27 + r) h).card : ENNReal) * (((27 + r) ^ 8 : Nat) : ENNReal)) := by
      funext h; exact mul_comm _ _
    rw [hcomm, expectedValue_mul_const, mul_comm]
  rw [Finset.sum_congr rfl hpull1, Finset.sum_congr rfl hpull2]
  have hhead : ∑ m ∈ Finset.Icc 1 26, ((m ^ 8 : Nat) : ENNReal) *
        expectedValue (sampleTape N_LIFE) (fun h => ((exactBins m h).card - cap m : Nat)) ≤
      asE (26 * (H / (2 : ℝ) ^ 132)) := by
    refine (Finset.sum_le_sum fun m hm => finite_level_rate m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2).trans_eq ?_
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [show (26 + 1 - 1 : Nat) = 26 by norm_num, ← ENNReal.ofReal_natCast 26,
      ← ENNReal.ofReal_mul (by norm_num)]
    rfl
  have htail : ∑ r ∈ Finset.range (N_LIFE - 26), (((27 + r) ^ 8 : Nat) : ENNReal) *
        expectedValue (sampleTape N_LIFE) (fun h => ((exactBins (27 + r) h).card : ENNReal)) ≤
      asE (H / (2 : ℝ) ^ 132) := by
    refine (Finset.sum_le_sum fun r _ => tail_level_rate r).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by unfold H; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.mul_sum]
    have hsum := sum_half_pow_le (N_LIFE - 26)
    have hnn : (0 : ℝ) ≤ H / (2 : ℝ) ^ 135 := by unfold H; positivity
    calc H / (2 : ℝ) ^ 135 * ∑ r ∈ Finset.range (N_LIFE - 26), (1 / 2 : ℝ) ^ r
        ≤ H / (2 : ℝ) ^ 135 * 2 := mul_le_mul_of_nonneg_left hsum hnn
      _ ≤ H / (2 : ℝ) ^ 132 := by unfold H; norm_num
  refine (add_le_add hhead htail).trans ?_
  rw [← ENNReal.ofReal_add (by unfold H; positivity) (by unfold H; positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- **Main concentration bound**: expected adaptive surplus on a `2^40`-entry Wave 2 tape
is at most `2^-254`. -/
theorem expected_surplus_le :
    expectedValue (sampleTape N_LIFE) surplus ≤ ((2 : ENNReal) ^ 254)⁻¹ := by
  have hrew : surplus = fun h => (clipped h : ENNReal) * ((128 : ENNReal) / (2 : ENNReal) ^ 178) := by
    funext h; unfold surplus; rw [mul_div_assoc]
  rw [hrew, expectedValue_mul_const]
  refine (mul_le_mul' expected_clipped_le le_rfl).trans ?_
  have hcast : ((128 : ENNReal) / (2 : ENNReal) ^ 178) = asE ((128 : ℝ) / (2 : ℝ) ^ 178) := by
    rw [asE, ENNReal.ofReal_div_of_pos (by positivity)]
    norm_num
  rw [hcast, ← ENNReal.ofReal_mul (by unfold H; positivity)]
  have hrhs : ((2 : ENNReal) ^ 254)⁻¹ = asE ((2 : ℝ) ^ 254)⁻¹ := by
    rw [asE, ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num
  rw [hrhs]
  apply ENNReal.ofReal_le_ofReal
  unfold H; norm_num

/-! ### Generic adaptive-query accounting lemma -/

/-- **Generic Adaptive-Query Accounting Theorem.**
For any abstract query type `α`, any per-query rate function `rate : Tape → α → ENNReal`
bounded pointwise by `2^-127 + surplus h`, and any history-dependent adversary producing
at most `Q - 1` paid probes (excluding at least one honest query, e.g. from keygen),
the expected total charge over the `2^40`-entry signing tape is at most `Q / 2^127`
for every `1 ≤ Q ≤ 2^127`. -/
theorem adaptive_transcript_bound {α : Type} (Q : Nat) (hQ : 1 ≤ Q) (hmax : Q ≤ 2 ^ 127)
    (rate : Tape → α → ENNReal)
    (hper : ∀ h q, rate h q ≤ ((2 : ENNReal) ^ 127)⁻¹ + surplus h)
    (queries : Tape → ProbComp (List α))
    (hlen : ∀ h qs, qs ∈ support (queries h) → qs.length < Q) :
    expectedValue (sampleTape N_LIFE) (fun h =>
      expectedValue (queries h) (fun qs => (qs.map (rate h)).sum)) ≤
      (Q : ENNReal) / (2 : ENNReal) ^ 127 := by
  have htrace (h : Tape) (qs : List α) :
      (qs.map (rate h)).sum ≤ (qs.length : ENNReal) * (((2 : ENNReal) ^ 127)⁻¹ + surplus h) := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul]
        exact (add_le_add (hper h q) ih).trans_eq (add_comm _ _)
  have hinner (h : Tape) :
      expectedValue (queries h) (fun qs => (qs.map (rate h)).sum) ≤
        ((Q - 1 : Nat) : ENNReal) * ((2 : ENNReal) ^ 127)⁻¹ + surplus h * (Q : ENNReal) := by
    apply expectedValue_le_of_support
    intro qs hqs
    have hlt := hlen h qs hqs
    refine (htrace h qs).trans ?_
    rw [mul_add, mul_comm (qs.length : ENNReal) (surplus h)]
    apply add_le_add
    · exact mul_le_mul' (by exact_mod_cast (show qs.length ≤ Q - 1 by omega)) le_rfl
    · exact mul_le_mul' le_rfl (by exact_mod_cast (show qs.length ≤ Q by omega))
  refine (expectedValue_mono _ hinner).trans ?_
  rw [expectedValue_add, expectedValue_const probFailure_eq_zero, expectedValue_mul_const]
  have hpay : ((2 : ENNReal) ^ 254)⁻¹ * (Q : ENNReal) ≤ ((2 : ENNReal) ^ 127)⁻¹ := by
    have hQc : (Q : ENNReal) ≤ (2 : ENNReal) ^ 127 := by exact_mod_cast hmax
    refine (mul_le_mul' le_rfl hQc).trans ?_
    rw [show (254 : Nat) = 127 + 127 by rfl, pow_add,
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) (by finiteness), mul_one]
  have htot : ((Q - 1 : Nat) : ENNReal) + 1 = (Q : ENNReal) := by
    exact_mod_cast (show Q - 1 + 1 = Q by omega)
  refine (add_le_add le_rfl ((mul_le_mul' expected_surplus_le le_rfl).trans hpay)).trans_eq ?_
  rw [div_eq_mul_inv]
  conv_rhs => rw [← htot, add_mul, one_mul]

theorem large_budget {Q : Nat} (hm : 2 ^ 127 ≤ Q) :
    (1 : ENNReal) ≤ (Q : ENNReal) / (2 : ENNReal) ^ 127 := by
  have hle : (2 : ENNReal) ^ 127 ≤ (Q : ENNReal) := by exact_mod_cast hm
  calc (1 : ENNReal) = (2 : ENNReal) ^ 127 / (2 : ENNReal) ^ 127 :=
        (ENNReal.div_self (by positivity) (by finiteness)).symm
    _ ≤ (Q : ENNReal) / (2 : ENNReal) ^ 127 := mul_le_mul' hle le_rfl

end ShrincsGolfCandidate.W2.Sec.Occupancy

#print axioms ShrincsGolfCandidate.W2.Sec.Occupancy.expected_surplus_le
#print axioms ShrincsGolfCandidate.W2.Sec.Occupancy.adaptive_transcript_bound
