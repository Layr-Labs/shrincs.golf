import ShrincsGolfCandidate.M167_2832.SplitPath
import ShrincsGolfCandidate.M167_2832.SplitOffArith

/-!
# Heavy-path split: two targets on different paths (`SplitOffPath.lean`)

`offP k` is the mean product of the coverage of two paths, without the pairs that share both the node and the path.
Two targets at the same node either take the same leaf and share the next node, or different leaves and never count as
the same path again. So `offP` satisfies the pair DP of `MergeStep` with `vs` replaced by `offVs`.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitOff

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.SplitStep
open ShrincsGolfCandidate.M167_2832.SplitPath
open ShrincsGolfCandidate.M167_2832.MergeStep (MergeHyp stateJ stateJ_leUnit stateJ_min passSuf_bound)

section
attribute [local instance] Classical.propDecidable

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Covered fraction of the last `k` middle rounds and round 11 on a path. -/
noncomputable def xs (k : Nat) (p : I → Owner) (t : Owner) (l : PathK k) (h : I → SufTape k) : ℚ :=
  pre k p t l h * last k p t l h

/-- Mean product over two paths with weight `c`. -/
noncomputable def cross (k : Nat) (c : PathK k → PathK k → ℚ) (p : I → Owner) (t1 t2 : Owner) : ℚ :=
  umean (I → SufTape k) fun h => umean (PathK k) fun a => umean (PathK k) fun b =>
    c a b * (xs k p t1 a h * xs k p t2 b h)

noncomputable def offP (k : Nat) (p : I → Owner) (t1 t2 : Owner) : ℚ :=
  cross k (fun a b => if t1 = t2 ∧ a = b then 0 else 1) p t1 t2

theorem xs_succ (k : Nat) (p : I → Owner) (t : Owner) (l : PathK (k + 1)) (h : I → SufTape (k + 1)) :
    xs (k + 1) p t l h = frc false rkWordM p t l.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
      xs k (fun i => (p i).shift (h i).1.1) (t.shift l.1) l.2 (fun i => (h i).2) := by
  simp only [xs, pre, last, mul_assoc]

theorem frcL_nonneg (p : I → Owner) (t : Owner) (h : I → Fin 4 × BgsRankL) : 0 ≤ frcL p t h :=
  umean_nonneg fun _ => by split_ifs <;> norm_num

theorem xs_nonneg : ∀ (k : Nat) (p : I → Owner) (t : Owner) (l : PathK k) (h : I → SufTape k), 0 ≤ xs k p t l h
  | 0, p, t, l, h => by simp only [xs, pre, last, one_mul]; exact frcL_nonneg p t h
  | k + 1, p, t, l, h => by
    rw [xs_succ]
    exact mul_nonneg (frc_nonneg ..) (xs_nonneg k _ _ _ _)

/-- Mean over the target tape in terms of the path. -/
theorem xs_mean : ∀ (k : Nat) (p : I → Owner) (t : Owner) (h : I → SufTape k),
    umean (PathK k) (fun l => xs k p t l h) = umean (SufTape k) fun x => if passSuf k p t x h then (1 : ℚ) else 0
  | 0, p, t, h => by
    have : Nonempty (PathK 0) := ⟨()⟩
    simp only [xs, pre, last, one_mul]
    rw [umean_const]; rfl
  | k + 1, p, t, h => by
    simp_rw [xs_succ]
    refine (umean_prod (A := Nibble) (B := PathK k) _).trans ?_
    refine Eq.trans ?_ (umean_prod (A := Nibble × BgsRankM) (B := SufTape k) _).symm
    rw [umean_prod]
    refine umean_congr fun l => ?_
    dsimp only
    rw [umean_mul_left, xs_mean k, frc, ← umean_mul_right]
    refine umean_congr fun w => ?_
    rw [← umean_mul_left]
    refine umean_congr fun x => ?_
    have hi : passSuf (k + 1) p t ((l, w), x) h ↔
        covGL (sh := shapeM) shapeM_m p t l (fun i => (h i).1.1) (rkWordM w) (fun i => rkWordM (h i).1.2) ∧
          passSuf k (fun i => (p i).shift (h i).1.1) (t.shift l) x (fun i => (h i).2) := Iff.rfl
    by_cases h1 : covGL (sh := shapeM) shapeM_m p t l (fun i => (h i).1.1) (rkWordM w) (fun i => rkWordM (h i).1.2)
    · refine (congrArg (· * _) (if_pos h1)).trans ((one_mul _).trans (if_congr ?_ rfl rfl))
      exact ⟨fun h2 => hi.mpr ⟨h1, h2⟩, fun h2 => (hi.mp h2).2⟩
    · exact (congrArg (· * _) (if_neg h1)).trans ((zero_mul _).trans (if_neg fun h2 => h1 (hi.mp h2).1).symm)

theorem cross_one (k : Nat) (p : I → Owner) (t1 t2 : Owner) : cross k (fun _ _ => 1) p t1 t2 = pairSufF k p t1 t2 := by
  unfold cross pairSufF
  simp_rw [one_mul, umean_mul_left, umean_mul_right, xs_mean, ← umean_mul_right, ← umean_mul_left]
  rw [umean_comm]
  refine umean_congr fun x1 => ?_
  rw [umean_comm]
  refine umean_congr fun x2 => umean_congr fun h => ?_
  by_cases h1 : passSuf k p t1 x1 h <;> by_cases h2 : passSuf k p t2 x2 h <;> simp [h1, h2]

theorem cross_mono {k : Nat} {c d : PathK k → PathK k → ℚ} (h : ∀ a b, c a b ≤ d a b) (p : I → Owner) (t1 t2 : Owner) :
    cross k c p t1 t2 ≤ cross k d p t1 t2 :=
  umean_mono fun _ => umean_mono fun _ => umean_mono fun _ =>
    mul_le_mul_of_nonneg_right (h _ _) (mul_nonneg (xs_nonneg _ _ _ _ _) (xs_nonneg _ _ _ _ _))

theorem cross_nonneg {k : Nat} {c : PathK k → PathK k → ℚ} (h : ∀ a b, 0 ≤ c a b) (p : I → Owner) (t1 t2 : Owner) :
    0 ≤ cross k c p t1 t2 :=
  umean_nonneg fun _ => umean_nonneg fun _ => umean_nonneg fun _ =>
    mul_nonneg (h _ _) (mul_nonneg (xs_nonneg _ _ _ _ _) (xs_nonneg _ _ _ _ _))

theorem offP_le (k : Nat) (p : I → Owner) (t1 t2 : Owner) : offP k p t1 t2 ≤ pairSufF k p t1 t2 := by
  rw [← cross_one]; exact cross_mono (fun a b => by split_ifs <;> norm_num) p t1 t2

theorem offP_nonneg (k : Nat) (p : I → Owner) (t1 t2 : Owner) : 0 ≤ offP k p t1 t2 :=
  cross_nonneg (fun a b => by split_ifs <;> norm_num) p t1 t2

/-- **One round of two paths**, for any weight of the pairs of paths. -/
theorem round_cross (is0 : Bool) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (k : Nat)
    (C : Nibble → Nibble → PathK k → PathK k → ℚ) (p : I → Owner) (t1 t2 : Owner) :
    umean (I → (Nibble × Rk) × SufTape k) (fun h => umean (Nibble × PathK k) fun a => umean (Nibble × PathK k) fun b =>
      C a.1 b.1 a.2 b.2 *
        ((frc is0 word p t1 a.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
            xs k (fun i => (p i).shift (h i).1.1) (t1.shift a.1) a.2 (fun i => (h i).2)) *
          (frc is0 word p t2 b.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
            xs k (fun i => (p i).shift (h i).1.1) (t2.shift b.1) b.2 (fun i => (h i).2)))) =
    umean Nibble fun l1 => umean Nibble fun l2 => umean (I → Nibble) fun r =>
      umean Rk fun w1 => umean Rk fun w2 => umean (I → Rk) fun wi =>
        (if covGL (hmOf is0) p t1 l1 r (word w1) (fun i => word (wi i)) ∧
            covGL (hmOf is0) p t2 l2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
          cross k (C l1 l2) (fun i => (p i).shift (r i)) (t1.shift l1) (t2.shift l2) := by
  refine (umean_tape (I := I) (A := Nibble) (B := Rk) (C := SufTape k) fun r wi h =>
    umean (Nibble × PathK k) fun a => umean (Nibble × PathK k) fun b => C a.1 b.1 a.2 b.2 *
        ((frc is0 word p t1 a.1 r wi * xs k (fun i => (p i).shift (r i)) (t1.shift a.1) a.2 h) *
          (frc is0 word p t2 b.1 r wi * xs k (fun i => (p i).shift (r i)) (t2.shift b.1) b.2 h))).trans ?_
  have hf : ∀ (l1 l2 : Nibble) (r : I → Nibble) (wi : I → Rk) (X : ℚ),
      frc is0 word p t1 l1 r wi * frc is0 word p t2 l2 r wi * X = umean Rk fun w1 => umean Rk fun w2 =>
        (if covGL (hmOf is0) p t1 l1 r (word w1) (fun i => word (wi i)) ∧
            covGL (hmOf is0) p t2 l2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) * X := by
    intro l1 l2 r wi X
    unfold frc
    rw [← umean_mul_right, ← umean_mul_right]
    refine umean_congr fun w1 => ?_
    rw [← umean_mul_left, ← umean_mul_right]
    refine umean_congr fun w2 => ?_
    by_cases h1 : covGL (hmOf is0) p t1 l1 r (word w1) (fun i => word (wi i)) <;>
      by_cases h2 : covGL (hmOf is0) p t2 l2 r (word w2) (fun i => word (wi i)) <;> simp [h1, h2]
  have hL : ∀ (r : I → Nibble) (wi : I → Rk), (umean (I → SufTape k) fun h =>
      umean (Nibble × PathK k) fun a => umean (Nibble × PathK k) fun b => C a.1 b.1 a.2 b.2 *
        ((frc is0 word p t1 a.1 r wi * xs k (fun i => (p i).shift (r i)) (t1.shift a.1) a.2 h) *
          (frc is0 word p t2 b.1 r wi * xs k (fun i => (p i).shift (r i)) (t2.shift b.1) b.2 h))) =
      umean Nibble fun l1 => umean Nibble fun l2 => frc is0 word p t1 l1 r wi * frc is0 word p t2 l2 r wi *
        cross k (C l1 l2) (fun i => (p i).shift (r i)) (t1.shift l1) (t2.shift l2) := by
    intro r wi
    simp_rw [umean_prod (A := Nibble) (B := PathK k)]
    rw [umean_comm]
    refine umean_congr fun l1 => ?_
    have e1 : ∀ h : I → SufTape k, (umean (PathK k) fun a => umean Nibble fun l2 => umean (PathK k) fun b =>
        C l1 l2 a b * ((frc is0 word p t1 l1 r wi * xs k (fun i => (p i).shift (r i)) (t1.shift l1) a h) *
          (frc is0 word p t2 l2 r wi * xs k (fun i => (p i).shift (r i)) (t2.shift l2) b h))) =
        umean Nibble fun l2 => umean (PathK k) fun a => umean (PathK k) fun b =>
        C l1 l2 a b * ((frc is0 word p t1 l1 r wi * xs k (fun i => (p i).shift (r i)) (t1.shift l1) a h) *
          (frc is0 word p t2 l2 r wi * xs k (fun i => (p i).shift (r i)) (t2.shift l2) b h)) := fun h => umean_comm _
    rw [umean_congr e1, umean_comm]
    refine umean_congr fun l2 => ?_
    unfold cross
    rw [← umean_mul_left]; refine umean_congr fun h => ?_
    rw [← umean_mul_left]; refine umean_congr fun a => ?_
    rw [← umean_mul_left]; refine umean_congr fun b => ?_
    ring
  simp_rw [hL, hf]
  -- order of the means
  have e2 : ∀ r : I → Nibble, (umean (I → Rk) fun wi => umean Nibble fun l1 => umean Nibble fun l2 =>
      umean Rk fun w1 => umean Rk fun w2 =>
        (if covGL (hmOf is0) p t1 l1 r (word w1) (fun i => word (wi i)) ∧
            covGL (hmOf is0) p t2 l2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
          cross k (C l1 l2) (fun i => (p i).shift (r i)) (t1.shift l1) (t2.shift l2)) =
      umean Nibble fun l1 => umean Nibble fun l2 => umean Rk fun w1 => umean Rk fun w2 => umean (I → Rk) fun wi =>
        (if covGL (hmOf is0) p t1 l1 r (word w1) (fun i => word (wi i)) ∧
            covGL (hmOf is0) p t2 l2 r (word w2) (fun i => word (wi i)) then (1 : ℚ) else 0) *
          cross k (C l1 l2) (fun i => (p i).shift (r i)) (t1.shift l1) (t2.shift l2) := by
    intro r
    rw [umean_comm]; refine umean_congr fun l1 => ?_
    rw [umean_comm]; refine umean_congr fun l2 => ?_
    rw [umean_comm]; refine umean_congr fun w1 => ?_
    rw [umean_comm]
  rw [umean_congr e2, umean_comm]
  refine umean_congr fun l1 => ?_
  rw [umean_comm]

theorem w_congr {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : P ↔ Q) (x : ℚ) :
    (if P then (0 : ℚ) else 1) * x = (if Q then (0 : ℚ) else 1) * x := by
  rw [if_congr h rfl rfl]

theorem ind_nonneg (P : Prop) [Decidable P] : (0 : ℚ) ≤ if P then 1 else 0 := by split_ifs <;> norm_num

theorem shift_inj (t : Owner) (l1 l2 : Nibble) : t.shift l1 = t.shift l2 ↔ l1 = l2 :=
  ⟨fun h => congrArg Owner.recent h, fun h => h ▸ rfl⟩

/-- One round of two targets at the same node. -/
theorem round_same (is0 : Bool) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM)) (k : Nat)
    (p : I → Owner) (t : Owner) :
    umean (I → (Nibble × Rk) × SufTape k) (fun h => umean (Nibble × PathK k) fun a => umean (Nibble × PathK k) fun b =>
      (if a = b then (0 : ℚ) else 1) *
        ((frc is0 word p t a.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
            xs k (fun i => (p i).shift (h i).1.1) (t.shift a.1) a.2 (fun i => (h i).2)) *
          (frc is0 word p t b.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
            xs k (fun i => (p i).shift (h i).1.1) (t.shift b.1) b.2 (fun i => (h i).2)))) =
    roundStepF is0 word (offP k) p t t := by
  refine Eq.trans ?_ (round_cross is0 word k (fun l1 l2 a b => if t.shift l1 = t.shift l2 ∧ a = b then 0 else 1) p t t)
  refine umean_congr fun h => umean_congr fun a => umean_congr fun b => ?_
  refine w_congr ?_ _
  rw [shift_inj]
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

/-- Two targets at the same node. -/
theorem offP_succ (k : Nat) (p : I → Owner) (t : Owner) :
    offP (k + 1) p t t = roundStepF false rkWordM (offP k) p t t := by
  refine Eq.trans ?_ (round_same false rkWordM k p t)
  unfold offP cross
  refine umean_congr fun h => umean_congr fun a => umean_congr fun b => ?_
  rw [xs_succ, xs_succ]
  exact w_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ _

theorem offP_zero (p : I → Owner) (t : Owner) : offP 0 p t t = 0 := by
  simp [offP, cross, umean]

/-- Off-diagonal bounds from a function that is at least as large. -/
theorem bound_of_le {J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {q d : Nat} {F G : (I → Owner) → Owner → Owner → ℚ} (hG : PairStateBound (stateJ J q d) G)
    (h0 : ∀ p t1 t2, 0 ≤ F p t1 t2) (h1 : ∀ p t1 t2, F p t1 t2 ≤ G p t1 t2)
    (hd : ∀ p t, F p t t ≤ (offVs J q d (sameRecent p t).card (sameOwner p t).card : ℚ) / (PUNIT : ℚ)) :
    PairStateBound (offSt J q d) F :=
  ⟨fun p t1 t2 => ⟨h0 p t1 t2, (h1 p t1 t2).trans (hG.1 p t1 t2).2⟩, hd,
    fun p t1 t2 h h' => (h1 p t1 t2).trans (hG.2.2.1 p t1 t2 h h'),
    fun p t1 t2 h => (h1 p t1 t2).trans (hG.2.2.2 p t1 t2 h)⟩

/-- **Rounds 11 to 1.** -/
theorem offP_bound {J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Q : ℕ} (hJ : MergeHyp Q rkWordM J) (hQ : Fintype.card I ≤ Q)
    (hq : Fintype.card I ≤ Q_PAIR) :
    ∀ k ≤ 10, PairStateBound (offSt J (Fintype.card I) k) (offP (I := I) k)
  | 0, hk => bound_of_le (passSuf_bound hJ hQ hq 0 hk)
      (offP_nonneg 0) (offP_le 0) fun p t => by rw [offP_zero]; positivity
  | k + 1, hk => by
    have : Nonempty BgsRankM := ⟨⟨0, by decide⟩⟩
    refine bound_of_le (passSuf_bound hJ hQ hq (k + 1) hk)
      (offP_nonneg _) (offP_le _) fun p t => ?_
    have hk10 : (k == 10) = false := by simp; omega
    rw [offP_succ, offVs, hk10]
    exact stepVs_round_bound false rkWordM (pairLocalM_of_hypR pairLocalCertHypR) (offSt J _ k) (offSt_min J _ k) hq
      (offP_bound hJ hQ hq k (by omega)) p t

/-- Round 0: the same node counts pairs of different paths, different nodes count all pairs. -/
noncomputable def offR (p : I → Owner) (t1 t2 : Owner) : ℚ :=
  if t1 = t2 then roundStepF true rkWord0 (offP 10) p t1 t2 else roundStepF true rkWord0 (pairSufF 10) p t1 t2

theorem roundStepF_mono (is0 : Bool) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    {F G : (I → Owner) → Owner → Owner → ℚ} (h : ∀ p t1 t2, F p t1 t2 ≤ G p t1 t2) (p : I → Owner) (t1 t2 : Owner) :
    roundStepF is0 word F p t1 t2 ≤ roundStepF is0 word G p t1 t2 :=
  umean_mono fun _ => umean_mono fun _ => umean_mono fun _ => umean_mono fun _ => umean_mono fun _ => umean_mono fun _ =>
    mul_le_mul_of_nonneg_left (h _ _ _) (ind_nonneg _)

theorem offR_bound {J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Q : ℕ} (hJ : MergeHyp Q rkWordM J) (hQ : Fintype.card I ≤ Q)
    (hq : Fintype.card I ≤ Q_PAIR) : PairStateBound (offSt J (Fintype.card I) 11) (offR (I := I)) := by
  have : Nonempty BgsRank0 := ⟨⟨0, by decide⟩⟩
  have hl := pairLocal0_of_hypR pairLocalCertHypR
  have h10 := passSuf_bound hJ hQ hq 10 le_rfl
  have hG : PairStateBound (stateJ J (Fintype.card I) 11) (roundStepF true rkWord0 (pairSufF (I := I) 10)) :=
    stepPairDef_bound true rkWord0 hl (stateJ J (Fintype.card I) 10)
      (stateJ_leUnit J _ 10) (stateJ_min J _ 10) hq h10 (pairSufF_symm 10)
  have hb := offP_bound hJ hQ hq 10 le_rfl
  refine bound_of_le hG (fun p t1 t2 => ?_) (fun p t1 t2 => ?_) fun p t => ?_
  · unfold offR; split_ifs
    · exact (roundStepF_bounds true rkWord0 hb.1 p t1 t2).1
    · exact (roundStepF_bounds true rkWord0 h10.1 p t1 t2).1
  · unfold offR; split_ifs
    · exact roundStepF_mono true rkWord0 (offP_le 10) p t1 t2
    · exact le_rfl
  · rw [offR, if_pos rfl]
    exact stepVs_round_bound true rkWord0 hl (offSt J _ 10) (offSt_min J _ 10) hq hb p t

/-- Pairs of paths from given start nibbles. -/
theorem root_pair (p : I → Owner) (u1 u2 : Nibble) :
    umean (I → (Nibble × BgsRank0) × SufTape 10) (fun h => umean (Nibble × PathK 10) fun a => umean (Nibble × PathK 10) fun b =>
      (if u1 = u2 ∧ a = b then (0 : ℚ) else 1) *
        ((frc true rkWord0 p (Owner.initial u1) a.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
            xs 10 (fun i => (p i).shift (h i).1.1) ((Owner.initial u1).shift a.1) a.2 (fun i => (h i).2)) *
          (frc true rkWord0 p (Owner.initial u2) b.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
            xs 10 (fun i => (p i).shift (h i).1.1) ((Owner.initial u2).shift b.1) b.2 (fun i => (h i).2)))) =
    offR p (Owner.initial u1) (Owner.initial u2) := by
  by_cases hu : u1 = u2
  · subst hu
    rw [offR, if_pos rfl]
    refine Eq.trans ?_ (round_same true rkWord0 10 p _)
    refine umean_congr fun h => umean_congr fun a => umean_congr fun b => ?_
    exact w_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ _
  · have hi : Owner.initial u1 ≠ Owner.initial u2 := fun h => hu (congrArg Owner.recent h)
    have hc : pairSufF (I := I) 10 = cross 10 fun _ _ => 1 := by
      funext p t1 t2; exact (cross_one 10 p t1 t2).symm
    rw [offR, if_neg hi, hc]
    refine Eq.trans ?_ (round_cross true rkWord0 10 (fun _ _ _ _ => 1) p _ _)
    refine umean_congr fun h => umean_congr fun a => umean_congr fun b => ?_
    rw [if_neg fun h => hu h.1]

/-- **Root**: start nibbles. -/
theorem offF_eq : offF I = umean Nibble fun u1 => umean Nibble fun u2 => umean (I → Nibble) fun ui =>
    offR (fun i => Owner.initial (ui i)) (Owner.initial u1) (Owner.initial u2) := by
  simp_rw [← root_pair]
  unfold offF
  rw [← umean_equiv (funProdEquiv I Nibble ((Nibble × BgsRank0) × SufTape 10)).symm, umean_prod]
  simp_rw [umean_prod (A := Nibble) (B := Nibble × PathK 10)]
  have e : ∀ f : (I → Nibble) → (I → (Nibble × BgsRank0) × SufTape 10) → Nibble → Nibble × PathK 10 → Nibble →
      Nibble × PathK 10 → ℚ,
      (umean (I → Nibble) fun ui => umean (I → (Nibble × BgsRank0) × SufTape 10) fun h => umean Nibble fun u1 =>
        umean (Nibble × PathK 10) fun a => umean Nibble fun u2 => umean (Nibble × PathK 10) fun b => f ui h u1 a u2 b) =
      umean Nibble fun u1 => umean Nibble fun u2 => umean (I → Nibble) fun ui =>
        umean (I → (Nibble × BgsRank0) × SufTape 10) fun h => umean (Nibble × PathK 10) fun a =>
          umean (Nibble × PathK 10) fun b => f ui h u1 a u2 b := by
    intro f
    have e1 : ∀ ui, (umean (I → (Nibble × BgsRank0) × SufTape 10) fun h => umean Nibble fun u1 =>
        umean (Nibble × PathK 10) fun a => umean Nibble fun u2 => umean (Nibble × PathK 10) fun b => f ui h u1 a u2 b) =
        umean Nibble fun u1 => umean Nibble fun u2 => umean (I → (Nibble × BgsRank0) × SufTape 10) fun h =>
          umean (Nibble × PathK 10) fun a => umean (Nibble × PathK 10) fun b => f ui h u1 a u2 b := by
      intro ui
      rw [umean_comm]; refine umean_congr fun u1 => ?_
      rw [umean_congr fun h => umean_comm _, umean_comm]
    rw [umean_congr e1, umean_comm]
    refine umean_congr fun u1 => ?_
    rw [umean_comm]
  refine Eq.trans ?_ (e _)
  refine umean_congr fun ui => umean_congr fun h => umean_congr fun u1 => umean_congr fun a => umean_congr fun u2 =>
    umean_congr fun b => ?_
  have hx : ∀ u (a : Nibble × PathK 10), XF (u, a) ((funProdEquiv I Nibble ((Nibble × BgsRank0) × SufTape 10)).symm (ui, h)) =
      frc true rkWord0 (fun i => Owner.initial (ui i)) (Owner.initial u) a.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
        xs 10 (fun i => (Owner.initial (ui i)).shift (h i).1.1) ((Owner.initial u).shift a.1) a.2 (fun i => (h i).2) :=
    fun u a => mul_assoc _ _ _
  rw [← hx, ← hx]
  by_cases hab : u1 = u2 ∧ a = b
  · rw [if_pos hab, zero_mul]; exact if_pos (Prod.ext hab.1 hab.2)
  · rw [if_neg hab, one_mul]
    exact if_neg fun h => hab ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **Off-diagonal second moment** from the pair DP value and its same-path part. -/
theorem offF_le {J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Q : ℕ} (hJ : MergeHyp Q rkWordM J) {q : Nat} (hQ : q ≤ Q) (hq : q ≤ Q_PAIR) :
    offF (Fin q) ≤ ((rootProjPairDef q (stateJ J q 11) - dlRoot q (dl q 11) : Nat) : ℚ) / 2 ^ 256 := by
  have hc : Fintype.card (Fin q) ≤ Q_PAIR := by rwa [Fintype.card_fin]
  have h := rootProjPair_round_bound (I := Fin q) (offSt J _ 11) (offSt_min J _ 11) hc offR
    (offR_bound hJ (by rwa [Fintype.card_fin]) hc)
  rw [← offF_eq, Fintype.card_fin, show (PUNIT : ℚ) = 2 ^ 256 by norm_num [PUNIT, PairDPLocalData.PBITS]] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.le_sub_of_add_le (offRoot_le J hq)

end
end ShrincsGolfCandidate.M167_2832.SplitOff
