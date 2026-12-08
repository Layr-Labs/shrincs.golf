import ShrincsGolfCandidate.M167_2832.SplitDefs

/-! # Heavy-path split: the two moments of one load (`SplitSem.lean`) -/

namespace ShrincsGolfCandidate.M167_2832.SplitSem

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.SplitDefs

section
attribute [local instance] Classical.propDecidable

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Indicator as a rational number. -/
noncomputable def ind (P : Prop) : ℚ := if P then 1 else 0

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

/-- Given the signatures, the targets on path `l` are covered with chance `pre * last`. -/
theorem suf_mean : ∀ (k : Nat) (p : I → Owner) (t : Owner) (h : I → SufTape k) (g : PathK k → ℚ),
    umean (SufTape k) (fun x => ind (passSuf k p t x h) * g (sufPath k x)) =
      umean (PathK k) fun l => pre k p t l h * last k p t l h * g l
  | 0, p, t, h, g => by
    have : Nonempty (PathK 0) := ⟨()⟩
    have h1 : ∀ l : PathK 0, pre 0 p t l h * last 0 p t l h * g l = frcL p t h * g () := fun l => by
      simp [pre, last]
    rw [umean_congr h1, umean_const]
    have e : umean (SufTape 0) (fun x => ind (passSuf 0 p t x h)) = frcL p t h := umean_fintype_congr _ _ _
    rw [← e, ← umean_mul_right]
  | k + 1, p, t, h, g => by
    have h1 : ∀ x : (Nibble × BgsRankM) × SufTape k, ind (passSuf (k + 1) p t x h) * g (sufPath (k + 1) x) =
        ind (covGL (sh := shapeM) shapeM_m p t x.1.1 (fun i => (h i).1.1) (rkWordM x.1.2) (fun i => rkWordM (h i).1.2)) *
          (ind (passSuf k (fun i => (p i).shift (h i).1.1) (t.shift x.1.1) x.2 (fun i => (h i).2)) *
            g (x.1.1, sufPath k x.2)) := fun x => by
      rw [← mul_assoc, ← ind_and]; rfl
    refine (umean_congr h1).trans ?_
    refine (umean_prod (A := Nibble × BgsRankM) (B := SufTape k) _).trans ?_
    simp_rw [umean_mul_left]
    have h2 : ∀ a : Nibble × BgsRankM, umean (SufTape k) (fun b =>
        ind (passSuf k (fun i => (p i).shift (h i).1.1) (t.shift a.1) b fun i => (h i).2) * g (a.1, sufPath k b)) =
        umean (PathK k) fun l => pre k (fun i => (p i).shift (h i).1.1) (t.shift a.1) l (fun i => (h i).2) *
          last k (fun i => (p i).shift (h i).1.1) (t.shift a.1) l (fun i => (h i).2) * g (a.1, l) :=
      fun a => suf_mean k _ _ _ fun l => g (a.1, l)
    simp_rw [h2]
    rw [umean_prod]
    refine Eq.trans ?_ (umean_prod (A := Nibble) (B := PathK k) _).symm
    refine umean_congr fun l => ?_
    dsimp only
    rw [umean_mul_right, ← umean_mul_left]
    refine umean_congr fun l2 => ?_
    simp only [pre, last, ← mul_assoc]
    rfl

/-- Coverage of a target in all twelve rounds. -/
def passF (x : FullTape) (h : I → FullTape) : Prop :=
  covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x.1)
      x.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
    passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
      ((Owner.initial x.1).shift x.2.1.1) x.2.2 (fun i => (h i).2.2)

theorem full_mean (h : I → FullTape) (g : FPath → ℚ) :
    umean FullTape (fun x => ind (passF x h) * g (fullPath x)) = umean FPath fun l => XF l h * g l := by
  rw [umean_prod]
  refine Eq.trans ?_ (umean_prod (A := Nibble) (B := Nibble × PathK 10) _).symm
  refine umean_congr fun u => ?_
  rw [umean_prod, umean_prod]
  refine Eq.trans ?_ (umean_prod (A := Nibble) (B := PathK 10) _).symm
  refine umean_congr fun l => ?_
  have h1 : ∀ (w : BgsRank0) (b : SufTape 10), ind (passF (u, (l, w), b) h) * g (fullPath (u, (l, w), b)) =
      ind (covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial u) l (fun i => (h i).2.1.1)
        (rkWord0 w) (fun i => rkWord0 (h i).2.1.2)) *
      (ind (passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1) ((Owner.initial u).shift l) b
        (fun i => (h i).2.2)) * g (u, l, sufPath 10 b)) := fun w b => by
    rw [← mul_assoc, ← ind_and]; rfl
  simp_rw [h1, umean_mul_left]
  rw [suf_mean 10 _ _ _ fun l2 => g (u, l, l2), umean_mul_right, ← umean_mul_left]
  refine umean_congr fun l2 => ?_
  simp only [XF, preF, lastF, ← mul_assoc]
  rfl

theorem card_pathK : ∀ k, Fintype.card (PathK k) = 16 ^ k
  | 0 => rfl
  | k + 1 => by
    refine (Fintype.card_prod Nibble (PathK k)).trans ?_
    rw [card_pathK k, Fintype.card_fin, pow_succ']

theorem card_prod3 (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (i : Fintype (A × B × C)) :
    @Fintype.card (A × B × C) i = Fintype.card A * (Fintype.card B * Fintype.card C) := by
  rw [Subsingleton.elim i (instFintypeProd A (B × C)), Fintype.card_prod, Fintype.card_prod]

theorem card_fpath : (Fintype.card FPath : ℚ) = 2 ^ 48 := by
  have h := @card_prod3 Nibble Nibble (PathK 10) _ _ (instFintypePathK 10) inferInstance
  rw [card_pathK 10, Fintype.card_fin] at h
  have h2 : (16 * (16 * 16 ^ 10) : ℕ) = 2 ^ 48 := by norm_num
  rw [h2] at h
  rw [h]; push_cast; rfl

theorem frc_nn (is0 : Bool) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    (p : I → Owner) (t : Owner) (l : Nibble) (r : I → Nibble) (wi : I → Rk) : 0 ≤ frc is0 word p t l r wi :=
  umean_nonneg fun _ => ind_nonneg _

theorem pre_nn : ∀ (k : Nat) (p : I → Owner) (t : Owner) (l : PathK k) (h : I → SufTape k), 0 ≤ pre k p t l h
  | 0, _, _, _, _ => zero_le_one
  | k + 1, _, _, _, _ => mul_nonneg (frc_nn _ _ _ _ _ _ _) (pre_nn k _ _ _ _)

theorem last_nn : ∀ (k : Nat) (p : I → Owner) (t : Owner) (l : PathK k) (h : I → SufTape k), 0 ≤ last k p t l h
  | 0, _, _, _, _ => umean_nonneg fun _ => ind_nonneg _
  | k + 1, _, _, _, _ => last_nn k _ _ _ _

theorem XF_nn (l : FPath) (h : I → FullTape) : 0 ≤ XF l h :=
  mul_nonneg (mul_nonneg (frc_nn _ _ _ _ _ _ _) (pre_nn 10 _ _ _ _)) (last_nn 10 _ _ _ _)

/-- Square of a mean over paths: pairs of different paths, and the diagonal. -/
theorem sq_split {f a : FPath → ℚ} (hf : ∀ l, 0 ≤ f l) (hfa : ∀ l, f l ≤ a l) :
    (umean FPath f) ^ 2 ≤ umean FPath (fun l1 => umean FPath fun l2 => if l1 = l2 then 0 else a l1 * a l2) +
      umean FPath (fun l => f l ^ 2) / 2 ^ 48 := by
  have h1 : (umean FPath f) ^ 2 = umean FPath fun l1 => umean FPath fun l2 => f l1 * f l2 := by
    rw [sq, ← umean_mul_right]; exact umean_congr fun l => (umean_mul_left _ _).symm
  have h2 : ∀ l1 : FPath, f l1 ^ 2 / 2 ^ 48 = umean FPath fun l2 => if l1 = l2 then f l1 * f l2 else 0 := fun l1 => by
    unfold umean
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), card_fpath, sq]
  rw [h1, div_eq_mul_inv, ← umean_mul_right]
  simp_rw [← div_eq_mul_inv, h2]
  rw [← umean_add]
  refine umean_mono fun l1 => ?_
  rw [← umean_add]
  refine umean_mono fun l2 => ?_
  by_cases h : l1 = l2
  · rw [if_pos h, if_pos h, zero_add]
  · rw [if_neg h, if_neg h, add_zero]; exact mul_le_mul (hfa l1) (hfa l2) (hf l2) ((hf l1).trans (hfa l1))

/-- Direct coverage, read on tapes. -/
theorem forge_passF {q : Nat} (H : Fin q → BgsChoice) (t : BgsChoice) (hf : ForgeDirectFrom H t 0) :
    passF (bgsFullEquiv t) fun i => bgsFullEquiv (H i) := by
  obtain ⟨hgl, h11⟩ := hf
  have hr0 := coveredGLDirect_implies_covGL0 H t (hgl ⟨0, by decide⟩ (Nat.zero_le _))
  have hrm (k : Fin 10) := coveredGLDirect_implies_covGLM H t k (hgl ⟨k.val + 1, by omega⟩ (Nat.zero_le _))
  exact ⟨hr0, hrm 0, hrm 1, hrm 2, hrm 3, hrm 4, hrm 5, hrm 6, hrm 7, hrm 8, hrm 9, h11⟩

/-- Coverage restricted to a set of paths. -/
theorem cover_le {q : Nat} (H : Fin q → BgsChoice) (S : FPath → Prop) :
    umean BgsChoice (fun t => if ForgeDirectFrom H t 0 ∧ S (fullPath (bgsFullEquiv t)) then (1 : ℚ) else 0) ≤
      umean FPath fun l => XF l (fun i => bgsFullEquiv (H i)) * ind (S l) := by
  rw [← full_mean, ← umean_equiv bgsFullEquiv]
  refine umean_mono fun t => ?_
  by_cases h : ForgeDirectFrom H t 0 ∧ S (fullPath (bgsFullEquiv t))
  · rw [if_pos h, ind, if_pos (forge_passF H t h.1), ind, if_pos h.2, one_mul]
  · rw [if_neg h]; exact mul_nonneg (ind_nonneg _) (ind_nonneg _)

/-- **Light second moment and heavy mean of one load.** -/
theorem split_moments (q : Nat) : ∃ d : ℚ, 0 ≤ d ∧
    umean (Fin q → BgsChoice) (fun H =>
      (umean BgsChoice fun t => if ForgeDirectFrom H t 0 ∧ isLight H t then (1 : ℚ) else 0) ^ 2) ≤
        offF (Fin q) + d ∧
    (KAP : ℚ) * 2 ^ 48 * d + umean (Fin q → BgsChoice) (fun H =>
      umean BgsChoice fun t => if ForgeDirectFrom H t 0 ∧ ¬ isLight H t then (1 : ℚ) else 0) ≤
        meanCost (Fin q) := by
  let eH : (Fin q → BgsChoice) ≃ (Fin q → FullTape) := Equiv.arrowCongr (Equiv.refl (Fin q)) bgsFullEquiv
  refine ⟨umean (Fin q → FullTape) (fun h => umean FPath (fun l => (XF l h * ind (LiteF l h)) ^ 2) / 2 ^ 48),
    umean_nonneg fun h => div_nonneg (umean_nonneg fun l => sq_nonneg _) (by positivity), ?_, ?_⟩
  · unfold offF
    rw [← umean_add, ← umean_equiv eH]
    refine umean_mono fun H => ?_
    refine le_trans (pow_le_pow_left₀ (umean_nonneg fun _ => by split_ifs <;> norm_num)
      (cover_le H fun l => LiteF l fun i => bgsFullEquiv (H i)) 2) ?_
    refine sq_split (fun l => mul_nonneg (XF_nn _ _) (ind_nonneg _)) fun l => ?_
    refine mul_le_of_le_one_right (XF_nn _ _) ?_
    unfold ind; split_ifs <;> norm_num
  · have h2 : umean (Fin q → BgsChoice) (fun H =>
        umean BgsChoice fun t => if ForgeDirectFrom H t 0 ∧ ¬ isLight H t then (1 : ℚ) else 0) ≤
        umean (Fin q → FullTape) fun h => umean FPath fun l => XF l h * ind (¬ LiteF l h) := by
      rw [← umean_equiv eH]
      refine umean_mono fun H => le_trans (le_of_eq (umean_congr fun t => ?_))
        (cover_le H fun l => ¬ LiteF l fun i => bgsFullEquiv (H i))
      by_cases h : ForgeDirectFrom H t 0 ∧ ¬ isLight H t
      · rw [if_pos h]; exact (if_pos h).symm
      · rw [if_neg h]; exact (if_neg h).symm
    refine (add_le_add_right h2 _).trans (le_of_eq ?_)
    unfold meanCost
    rw [← umean_mul_left, ← umean_add]
    refine umean_congr fun h => ?_
    rw [show (KAP : ℚ) * 2 ^ 48 * (umean FPath (fun l => (XF l h * ind (LiteF l h)) ^ 2) / 2 ^ 48) =
      (KAP : ℚ) * umean FPath (fun l => (XF l h * ind (LiteF l h)) ^ 2) by ring, ← umean_mul_left, ← umean_add]
    refine umean_congr fun l => ?_
    unfold costF ind
    by_cases hL : LiteF l h
    · simp only [hL, if_true, not_true, if_false]; ring
    · simp only [hL, if_false, not_false_iff, if_true]; ring

end
end ShrincsGolfCandidate.M167_2832.SplitSem
