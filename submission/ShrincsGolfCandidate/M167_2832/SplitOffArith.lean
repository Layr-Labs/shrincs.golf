import ShrincsGolfCandidate.M167_2832.MergeStep

/-!
# Heavy-path split: the pair DP without its own same-path part (`SplitOffArith.lean`)

`dl q d` is a lower bound (floors, scale `2 ^ 256`) of the part of the pair DP value `vs` that comes from two targets on
the same path. One round of the DP, run on `vs - dl`, stays below the old result minus the next `dl`.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitOff

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.OccDP (cdiv sum_binom16Q_eq_one)
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPBridge
open ShrincsGolfCandidate.M167_2832.MergeStep (stepJ stateJ stateJ_leUnit stateJ_min)

/-- Binomial layer, rounded down. -/
def esLow (v : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, z, m => v z m
  | r + 1, z, m => (esLow v r (z + 1) m + 15 * esLow v r z m) / 16

/-- Same-path part after one more round. -/
def dlStep (q : Nat) (is0 : Bool) (v : Nat → Nat → Nat) (z m : Nat) : Nat :=
  if min m 7 ≤ z ∧ z ≤ q then
    (∑ j ∈ Finset.range (z + 1), k2Entry is0 z (min m 7) j * esLow v (q - z) j (min j 7)) / (16 * PUNIT)
  else 0

/-- Same-path part of `stateJ J q d`, for every `J`. -/
def dl (q : Nat) : Nat → Nat → Nat → Nat
  | 0 => fun _ m => tvL2_256 m
  | d + 1 => dlStep q (d == 10) (dl q d)

/-- Same-path part at the root. -/
def dlRoot (q : Nat) (v : Nat → Nat → Nat) : Nat :=
  (∑ z ∈ Finset.range (q + 1), b16Exact q z * v z (min z 7)) / (16 * PUNIT)

theorem cdiv_add_div_le {X Y A d : Nat} (hd : 0 < d) (h : X + Y ≤ A) : cdiv X d + Y / d ≤ cdiv A d := by
  unfold cdiv
  refine (Nat.div_add_div_le_add_div).trans (Nat.div_le_div_right ?_)
  omega

theorem esStep_add_esLow_le {a b c : Nat → Nat → Nat} (h : ∀ z m, a z m + b z m ≤ c z m) :
    ∀ r z m, esStep a r z m + esLow b r z m ≤ esStep c r z m
  | 0, z, m => h z m
  | r + 1, z, m => by
    have h1 := esStep_add_esLow_le h r (z + 1) m
    have h2 := esStep_add_esLow_le h r z m
    exact cdiv_add_div_le (by decide) (by omega)

theorem sum_b16 {z : Nat} (hz : z ≤ Q_PAIR) : ∑ j ∈ Finset.range (z + 1), b16Exact z j = PUNIT := by
  have h : ((∑ j ∈ Finset.range (z + 1), b16Exact z j : Nat) : ℚ) / (PUNIT : ℚ) = 1 := by
    rw [Nat.cast_sum, Finset.sum_div, ← sum_binom16Q_eq_one z]
    exact Finset.sum_congr rfl fun j _ => b16Exact_eq hz j
  exact_mod_cast (div_eq_one_iff_eq pUnit_pos_q.ne').mp h

theorem sum_m16 {z : Nat} (hz : z ≤ Q_PAIR) :
    ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1), m16Exact z a b = PUNIT := by
  have h : ((∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1), m16Exact z a b : Nat) : ℚ) / (PUNIT : ℚ) = 1 := by
    rw [Nat.cast_sum, Finset.sum_div, ← sum_multinom16Q_eq_one z]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => m16Exact_eq hz a b
  exact_mod_cast (div_eq_one_iff_eq pUnit_pos_q.ne').mp h

/-- The cap does not bind. -/
theorem cap_free {S D : Nat} (hS : S ≤ PUNIT * PUNIT) (hD : D ≤ PUNIT * PUNIT) :
    min PUNIT (cdiv (S + 15 * D) (16 * PUNIT)) = cdiv (S + 15 * D) (16 * PUNIT) := by
  refine Nat.min_eq_right (cdiv_le_of_le_mul (Nat.mul_pos (by decide) pUnit_pos_nat) ?_)
  calc S + 15 * D ≤ PUNIT * PUNIT + 15 * (PUNIT * PUNIT) := Nat.add_le_add hS (Nat.mul_le_mul_left _ hD)
    _ = PUNIT * (16 * PUNIT) := by ring

theorem row1 {z : Nat} (hz : z ≤ Q_PAIR) {k w : Nat → Nat} (hk : ∀ j, k j ≤ b16Exact z j) (hw : ∀ j, w j ≤ PUNIT) :
    ∑ j ∈ Finset.range (z + 1), k j * w j ≤ PUNIT * PUNIT := by
  refine (Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hk j) (hw j)).trans_eq ?_
  rw [← Finset.sum_mul, sum_b16 hz]

theorem row2 {z : Nat} (hz : z ≤ Q_PAIR) {k w : Nat → Nat → Nat} (hk : ∀ a b, k a b ≤ m16Exact z a b)
    (hw : ∀ a b, w a b ≤ PUNIT) :
    ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1), k a b * w a b ≤ PUNIT * PUNIT := by
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Nat.mul_le_mul (hk a b) (hw a b)).trans_eq ?_
  simp_rw [← Finset.sum_mul]; rw [sum_m16 hz]

theorem capped_add_le {S' X S D : Nat} (h : S' + X ≤ S) (hS : S ≤ PUNIT * PUNIT) (hD : D ≤ PUNIT * PUNIT) :
    min PUNIT (cdiv (S' + 15 * D) (16 * PUNIT)) + X / (16 * PUNIT) ≤ min PUNIT (cdiv (S + 15 * D) (16 * PUNIT)) := by
  rw [cap_free hS hD]
  refine (Nat.add_le_add_right (Nat.min_le_right _ _) _).trans
    (cdiv_add_div_le (Nat.mul_pos (by decide) pUnit_pos_nat) ?_)
  omega

/-- `st` with another `vs`. -/
def setVs (st : PairState) (a : Nat → Nat → Nat) : PairState := ⟨a, st.v1, st.v2⟩

/-- **One round.** -/
theorem stepVs_add_le {q : Nat} (hq : q ≤ Q_PAIR) (is0 : Bool) {st : PairState} (hst : st.leUnit)
    {a b : Nat → Nat → Nat} (h : ∀ z m, a z m + b z m ≤ st.vs z m) (z m : Nat) :
    stepVsDef q is0 (setVs st a) z m + dlStep q is0 b z m ≤ stepVsDef q is0 st z m ∨ q < z := by
  by_cases hzq : q < z
  · exact Or.inr hzq
  left
  have hz : z ≤ Q_PAIR := by omega
  have hS : ∑ j ∈ Finset.range (z + 1), k2Entry is0 z (min m 7) j * esStep st.vs (q - z) j (min j 7) ≤ PUNIT * PUNIT :=
    row1 hz (fun j => k2Entry_le_b16 is0 z _ j) fun j => esStep_le_unit hst.1 _ _ _
  have hD : ∑ c ∈ Finset.range (z + 1), ∑ d ∈ Finset.range (z - c + 1),
      kSplitEntry is0 z (min m 7) c d * e2Step st.v2 (q - z) c (min c 7) d (min d 7) ≤ PUNIT * PUNIT :=
    row2 hz (fun c d => kSplitEntry_le_m16 is0 z _ c d) fun c d => e2Step_le_unit hst.2.2 _ _ _ _ _
  have hX : ∑ j ∈ Finset.range (z + 1), k2Entry is0 z (min m 7) j * esStep a (q - z) j (min j 7) +
      ∑ j ∈ Finset.range (z + 1), k2Entry is0 z (min m 7) j * esLow b (q - z) j (min j 7) ≤
      ∑ j ∈ Finset.range (z + 1), k2Entry is0 z (min m 7) j * esStep st.vs (q - z) j (min j 7) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (esStep_add_esLow_le h _ _ _)
  have key := capped_add_le hX hS hD
  unfold stepVsDef setVs
  dsimp only
  unfold dlStep
  split_ifs
  · exact key
  · rw [Nat.add_zero]; exact le_of_add_le_left key

/-- **Root.** -/
theorem root_add_le {q : Nat} (hq : q ≤ Q_PAIR) {st : PairState} (hst : st.leUnit)
    {a b : Nat → Nat → Nat} (h : ∀ z m, z ≤ q → a z m + b z m ≤ st.vs z m) :
    rootProjPairDef q (setVs st a) + dlRoot q b ≤ rootProjPairDef q st := by
  have hS : ∑ z ∈ Finset.range (q + 1), b16Exact q z * st.vs z (min z 7) ≤ PUNIT * PUNIT :=
    row1 hq (fun j => le_rfl) fun j => hst.1 _ _
  have hD : ∑ c ∈ Finset.range (q + 1), ∑ d ∈ Finset.range (q - c + 1),
      m16Exact q c d * st.v2 c (min c 7) d (min d 7) ≤ PUNIT * PUNIT :=
    row2 hq (fun c d => le_rfl) fun c d => hst.2.2 _ _ _ _
  have hX : ∑ z ∈ Finset.range (q + 1), b16Exact q z * a z (min z 7) +
      ∑ z ∈ Finset.range (q + 1), b16Exact q z * b z (min z 7) ≤
      ∑ z ∈ Finset.range (q + 1), b16Exact q z * st.vs z (min z 7) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (h _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have key := capped_add_le hX hS hD
  unfold rootProjPairDef setVs dlRoot
  dsimp only
  exact key

/-- The pair DP value `vs` when two targets on the same path count as 0. -/
def offVs (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) : Nat → Nat → Nat → Nat
  | 0 => fun _ _ => 0
  | d + 1 => stepVsDef q (d == 10) (setVs (stateJ J q d) (offVs J q d))

theorem stepVs_mono (q : Nat) (is0 : Bool) {st : PairState} {a b : Nat → Nat → Nat}
    (h : ∀ z m, a z m + b z m ≤ st.vs z m) (z m : Nat) :
    stepVsDef q is0 (setVs st a) z m ≤ stepVsDef q is0 st z m := by
  unfold stepVsDef setVs
  dsimp only
  refine min_le_min_left _ (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _) _))
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (le_of_add_le_left (esStep_add_esLow_le h _ _ _))

theorem offVs_add_le (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {q : Nat} (hq : q ≤ Q_PAIR) :
    ∀ d z m, offVs J q d z m + dl q d z m ≤ (stateJ J q d).vs z m
  | 0, z, m => by
    show 0 + tvL2_256 m ≤ tvL2_256 (min m MCAP)
    rw [tvL2_256_min_mcap, Nat.zero_add]
  | d + 1, z, m => by
    have ih := offVs_add_le J hq d
    show stepVsDef q (d == 10) (setVs (stateJ J q d) (offVs J q d)) z m + dlStep q (d == 10) (dl q d) z m ≤
      stepVsDef q (d == 10) (stateJ J q d) z m
    rcases stepVs_add_le hq (d == 10) (stateJ_leUnit J q d) ih z m with h | h
    · exact h
    · unfold dlStep
      rw [if_neg (by omega), Nat.add_zero]
      exact stepVs_mono q _ ih z m

theorem offVs_min (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : Nat) : ∀ d z m, offVs J q d z (min m MCAP) = offVs J q d z m
  | 0, _, _ => rfl
  | d + 1, z, m => by simp [offVs, stepVsDef]

/-- State for two targets on different paths. -/
def offSt (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q d : Nat) : PairState := setVs (stateJ J q d) (offVs J q d)

theorem offSt_min (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q d : Nat) : pairStateMinMcapInv (offSt J q d) :=
  ⟨offVs_min J q d, (stateJ_min J q d).2.1, (stateJ_min J q d).2.2⟩

/-- **Value of the changed DP.** -/
theorem offRoot_le (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {q : Nat} (hq : q ≤ Q_PAIR) :
    rootProjPairDef q (offSt J q 11) + dlRoot q (dl q 11) ≤ rootProjPairDef q (stateJ J q 11) :=
  root_add_le hq (stateJ_leUnit J q 11) fun z m _ => offVs_add_le J hq 11 z m

end ShrincsGolfCandidate.M167_2832.SplitOff
