import ShrincsGolfCandidate.R2a.BgsOccupancyBase

/-!
# R2a BGS-CC 8-round DP certificate (`packedNumerator 0..75 = R2a.Occupancy.dpCounts`)
-/

namespace ShrincsGolfCandidate.R2a.BgsOccupancy

open ShrincsGolfCandidate.R2a.Occupancy (scaledDen)
open BigOperators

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

def packedNumerator (q : Nat) : Nat :=
  withNat (packedDP q 7) fun x => ceilDiv (lane (laneBase q)
    (packedSmooth (laneBase q) 15 x q) 0) (16 ^ q)

def upperDP (q : Nat) : Nat → Nat → Nat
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

theorem packedNumerator_correct (q : Nat) :
    packedNumerator q = ceilDiv (smoothNat 15 (upperDP q 7) q 0) (16 ^ q) := by
  rw [packedNumerator, withNat_eq, packedDP_correct,
    lane_smooth q 15 (by decide) _ (upperDP_le q 7) q 0 (by omega)]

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

theorem dpCounts_correct (q : Nat) (hq : q < 76) :
    packedNumerator q = Occupancy.dpCounts.getD q 0 := by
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


end ShrincsGolfCandidate.R2a.BgsOccupancy
