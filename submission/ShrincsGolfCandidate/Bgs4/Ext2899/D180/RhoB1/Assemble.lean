import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Leaves

/-!
# RHO-B1 · level splits of the evaluators (assembling slice certificates)

`dfs1_level` / `pdfs_level`: one DFS level equals the sum of the children named by `sstep` / `pstep`,
pruned children included (a dead state evaluates to `(0, 0)`, `dfs1_zero` / `pdfs_zero`).
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

/-! ### Zero states -/

theorem qaN_zero' (Y : Nat) : qaN Y 0 = 0 := by simp [qaN]

theorem nadd (a b : Nat) : Nat.add a b = a + b := rfl
theorem nmul (a b : Nat) : Nat.mul a b = a * b := rfl
theorem nmod (a b : Nat) : Nat.mod a b = a % b := rfl
theorem nland0 (b : Nat) : Nat.land 0 b = 0 := Nat.zero_and b

theorem lsum1_am_zero (Y em : Nat) : ∀ (hs : List Nat) (acc : Nat), lsum1 Y em 0 hs 0 acc = acc
  | [], acc => rfl
  | h :: hs, acc => by
    simp only [lsum1, nland0, nmod, Nat.zero_mod, nadd, Nat.add_zero, qaN_zero', nmul, Nat.mul_zero]
    rw [lsum1_am_zero Y em hs]; split_ifs <;> simp

theorem lsum1_em_zero (Y am : Nat) : ∀ (hs : List Nat) (ca acc : Nat), lsum1 Y 0 am hs ca acc = acc
  | [], _, acc => rfl
  | h :: hs, ca, acc => by
    simp only [lsum1, nland0, nmod, Nat.zero_mod, if_pos rfl]
    exact lsum1_em_zero Y am hs _ acc

theorem lsum2_am_zero (Y e1 e2 : Nat) : ∀ (hs : List Nat) (c1 c2 acc : Nat), lsum2 Y e1 e2 0 hs c1 c2 0 acc = acc
  | [], _, _, acc => rfl
  | h :: hs, c1, c2, acc => by
    simp only [lsum2, nland0, nmod, Nat.zero_mod, nadd, Nat.add_zero, qaN_zero', nmul, Nat.mul_zero]
    rw [lsum2_am_zero Y e1 e2 hs]; split_ifs <;> simp

theorem lsum2_e1_zero (Y e2 am : Nat) : ∀ (hs : List Nat) (c2 ca acc : Nat), lsum2 Y 0 e2 am hs 0 c2 ca acc = acc
  | [], _, _, acc => rfl
  | h :: hs, c2, ca, acc => by
    simp only [lsum2, nland0, nmod, Nat.zero_mod, nmul, Nat.zero_mul, nadd, Nat.zero_add, Nat.add_zero,
      if_pos rfl]
    exact lsum2_e1_zero Y e2 am hs _ _ acc

theorem lsum2_e2_zero (Y e1 am : Nat) : ∀ (hs : List Nat) (c1 ca acc : Nat), lsum2 Y e1 0 am hs c1 0 ca acc = acc
  | [], _, _, acc => rfl
  | h :: hs, c1, ca, acc => by
    simp only [lsum2, nland0, nmod, Nat.zero_mod, nmul, Nat.mul_zero, nadd, Nat.zero_add, Nat.add_zero,
      if_pos rfl]
    exact lsum2_e2_zero Y e1 am hs _ _ acc

theorem leafShape1_zero (Y g am em : Nat) (s : Bool) (h : am = 0 ∨ em = 0) :
    sgnPair s (Nat.mul (Nat.mul (pop em) (qaN Y (pop am))) g) (Nat.mul (lsum1 Y em am h6 0 0) g) = (0, 0) := by
  unfold sgnPair
  rcases h with rfl | rfl
  · simp only [pop, Nat.zero_mod, qaN_zero', nmul, Nat.mul_zero, Nat.zero_mul, lsum1_am_zero]; split_ifs <;> rfl
  · simp only [pop, Nat.zero_mod, nmul, Nat.zero_mul, lsum1_em_zero]; split_ifs <;> rfl

theorem leafShape2_zero (Y g am e1 e2 : Nat) (s : Bool) (h : am = 0 ∨ e1 = 0 ∨ e2 = 0) :
    sgnPair s (Nat.mul (Nat.mul (Nat.mul (pop e1) (pop e2)) (qaN Y (pop am))) g)
      (Nat.mul (lsum2 Y e1 e2 am h6 0 0 0 0) g) = (0, 0) := by
  unfold sgnPair
  rcases h with rfl | rfl | rfl
  · simp only [pop, Nat.zero_mod, qaN_zero', nmul, Nat.mul_zero, Nat.zero_mul, lsum2_am_zero]; split_ifs <;> rfl
  · simp only [pop, Nat.zero_mod, nmul, Nat.zero_mul, lsum2_e1_zero]; split_ifs <;> rfl
  · simp only [pop, Nat.zero_mod, nmul, Nat.mul_zero, Nat.zero_mul, lsum2_e2_zero]; split_ifs <;> rfl

theorem leafF3_zero (st : SSt) (h : st.am = 0 ∨ st.em = 0) : leafF3 st = (0, 0) :=
  leafShape1_zero (XB ^ 10) (gF3 st.D st.fs) st.am st.em st.s h

theorem leafH_zero (st : SSt) (h : st.am = 0 ∨ st.em = 0) : leafH st = (0, 0) :=
  leafShape1_zero (XH ^ 10) (pwsN XH st.D) st.am st.em st.s h

theorem leafF2_zero (st : PSt) (h : st.am = 0 ∨ st.e1 = 0 ∨ st.e2 = 0) : leafF2 st = (0, 0) :=
  leafShape2_zero (XB ^ 10) (pwN XB st.D) st.am st.e1 st.e2 st.s h

theorem dfs1_zero (leaf : SSt → Nat × Nat) (hl : ∀ st : SSt, (st.am = 0 ∨ st.em = 0) → leaf st = (0, 0)) :
    ∀ (rs : List (List (Nat × Nat × Nat))) (k : Nat) (st : SSt), (st.am = 0 ∨ st.em = 0) → dfs1 leaf rs k st = (0, 0)
  | [], k, st, h => by simp only [dfs1]; exact hl st h
  | row :: rs, k, st, h => by
    simp only [dfs1]
    rw [dfs1_zero leaf hl rs (k + 1) _ (by simp only [s0]; exact h)]
    induction row with
    | nil => rfl
    | cons t row ih =>
      simp only [List.foldl_cons]
      have hc : (sC t st).dead = true := by
        simp only [SSt.dead, sC, Bool.or_eq_true, beq_iff_eq]
        rcases h with h | h
        · left; rw [h, Nat.zero_and]
        · right; rw [h, Nat.zero_and]
      rw [if_pos hc]; exact ih

theorem pdfs_zero (leaf : PSt → Nat × Nat)
    (hl : ∀ st : PSt, (st.am = 0 ∨ st.e1 = 0 ∨ st.e2 = 0) → leaf st = (0, 0)) :
    ∀ (rs : List (List (Nat × Nat × Nat))) (k : Nat) (st : PSt), (st.am = 0 ∨ st.e1 = 0 ∨ st.e2 = 0) →
      pdfs leaf rs k st = (0, 0)
  | [], k, st, h => by simp only [pdfs]; exact hl st h
  | row :: rs, k, st, h => by
    simp only [pdfs]
    rw [pdfs_zero leaf hl rs (k + 1) _ (by simp only [p0]; exact h)]
    induction row with
    | nil => rfl
    | cons t row ih =>
      simp only [List.foldl_cons]
      have hA : (pA t st).dead = true := by
        simp only [PSt.dead, pA, Bool.or_eq_true, beq_iff_eq]
        rcases h with h | h | h
        · left; left; rw [h, Nat.zero_and]
        · left; right; rw [h, Nat.zero_and]
        · right; rw [h, Nat.zero_and]
      have hB : (pB t st).dead = true := by
        simp only [PSt.dead, pB, Bool.or_eq_true, beq_iff_eq]
        rcases h with h | h | h
        · left; left; rw [h, Nat.zero_and]
        · left; right; rw [h, Nat.zero_and]
        · right; rw [h, Nat.zero_and]
      rw [if_pos hA, if_pos hB]; exact ih

/-! ### Level splits -/

theorem range_succ_eq (n : Nat) : List.range (n + 1) = 0 :: List.range' 1 n := by
  rw [List.range_eq_range', List.range'_succ]

theorem dfs1_level (leaf : SSt → Nat × Nat) (hl : ∀ st : SSt, (st.am = 0 ∨ st.em = 0) → leaf st = (0, 0))
    (k n : Nat) (st : SSt) :
    dfs1 leaf (rows k (n + 1)) k st =
      ((List.range (bgsCap k + 1)).map fun ch => dfs1 leaf (rows (k + 1) n) (k + 1) (sstep k ch st)).sum := by
  rw [rows_succ]
  simp only [dfs1]
  rw [foldl_cond, range_succ_eq, List.map_cons, List.sum_cons]
  have h0 : sstep k 0 st = s0 k st := by simp [sstep]
  rw [h0]
  congr 1
  simp only [rowOf, List.map_map]
  congr 1; apply List.map_congr_left; intro c hc
  simp only [List.mem_range'] at hc
  have hs : sstep k c st = sC (pqP pqLit k c, pqQ pqLit k c, leB k c) st := by
    simp [sstep, show c ≠ 0 from by omega]
  simp only [Function.comp, hs]
  split_ifs with hd
  · symm; apply dfs1_zero leaf hl
    simp only [SSt.dead, Bool.or_eq_true, beq_iff_eq] at hd; exact hd
  · rfl

theorem range_2m (f : Nat → Nat × Nat) : ∀ m,
    ((List.range (2 * m + 1)).map f).sum = f 0 + ((List.range' 1 m).map fun c => f (2 * c - 1) + f (2 * c)).sum
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 from by ring, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.sum_append, List.sum_append, range_2m f m,
      List.range'_concat, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show 2 * (1 + 1 * m) - 1 = 2 * m + 1 from by omega, show 2 * (1 + 1 * m) = 2 * m + 1 + 1 from by omega]
    abel

theorem pdfs_level (leaf : PSt → Nat × Nat)
    (hl : ∀ st : PSt, (st.am = 0 ∨ st.e1 = 0 ∨ st.e2 = 0) → leaf st = (0, 0)) (k n : Nat) (st : PSt) :
    pdfs leaf (rows k (n + 1)) k st =
      ((List.range (2 * bgsCap k + 1)).map fun ch => pdfs leaf (rows (k + 1) n) (k + 1) (pstep k ch st)).sum := by
  rw [rows_succ, range_2m]
  simp only [pdfs]
  rw [foldl_cond2]
  have h0 : pstep k 0 st = p0 k st := by simp [pstep]
  rw [h0]
  congr 1
  simp only [rowOf, List.map_map]
  congr 1; apply List.map_congr_left; intro c hc
  simp only [List.mem_range'] at hc
  have hA : pstep k (2 * c - 1) st = pA (pqP pqLit k c, pqQ pqLit k c, leB k c) st := by
    simp only [pstep, show 2 * c - 1 ≠ 0 from by omega, if_false, show (2 * c - 1) % 2 = 1 from by omega, if_true,
      show (2 * c - 1 + 1) / 2 = c from by omega]
  have hB : pstep k (2 * c) st = pB (pqP pqLit k c, pqQ pqLit k c, leB k c) st := by
    have h1 : 2 * c ≠ 0 := by omega
    have h2 : ¬ (2 * c % 2 = 1) := by omega
    have h3 : 2 * c / 2 = c := by omega
    simp only [pstep, h1, if_false, h2, h3]
  simp only [Function.comp, hA, hB]
  congr 1
  · split_ifs with hd
    · symm; apply pdfs_zero leaf hl
      simp only [PSt.dead, Bool.or_eq_true, beq_iff_eq, or_assoc] at hd; exact hd
    · rfl
  · split_ifs with hd
    · symm; apply pdfs_zero leaf hl
      simp only [PSt.dead, Bool.or_eq_true, beq_iff_eq, or_assoc] at hd; exact hd
    · rfl

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
