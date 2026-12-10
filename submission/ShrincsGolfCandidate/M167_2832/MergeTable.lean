import ShrincsGolfCandidate.M167_2832.MergeRun
import ShrincsGolfCandidate.M167_2832.MergeCertJ

/-!
# Exact merge table for the middle rounds (`MergeTable.lean`)

`JM` is the table for the pair recursion of `MergeStep.lean`, for at most 20 signatures.
-/

namespace ShrincsGolfCandidate.M167_2832.MergeRun

open SplitLocal MergeLocal

/-- Rows of the literal table. -/
noncomputable def JRM : List (List (List ℕ)) := [JR0, JR1, JR2, JR3, JR4, JR5, JR6, JR7, JR8, JR9, JR10, JR11, JR12, JR13, JR14, JR15, JR16, JR17, JR18, JR19, JR20, JR21, JR22, JR23, JR24, JR25, JR26, JR27]

/-- Number of the cell `(v, o)`. -/
def ix (v o : ℕ) : ℕ := (v + o) * (v + o + 1) / 2 + v

/-- **Exact merge table**, units `2 ^ -256`. -/
noncomputable def JM (v1 o1 v2 o2 u : ℕ) : ℕ :=
  (if ix v1 o1 ≤ ix v2 o2 then get 0 (get [] (get [] JRM (ix v1 o1)) (ix v2 o2 - ix v1 o1)) u
    else get 0 (get [] (get [] JRM (ix v2 o2)) (ix v1 o1 - ix v2 o2)) u) * 2 ^ 160

theorem eokM : ∀ i < 28, EOK (get [] (get [] ETM i) 0) (get [] (get [] ETM i) 1) (get (0, 0) cells i).1 (get (0, 0) cells i).2 := by
  intro i hi
  interval_cases i
  · exact chkE_ok (chkU_ok ptsM u0) e0
  · exact chkE_ok (chkU_ok ptsM u1) e1
  · exact chkE_ok (chkU_ok ptsM u2) e2
  · exact chkE_ok (chkU_ok ptsM u3) e3
  · exact chkE_ok (chkU_ok ptsM u4) e4
  · exact chkE_ok (chkU_ok ptsM u5) e5
  · exact chkE_ok (chkU_ok ptsM u6) e6
  · exact chkE_ok (chkU_ok ptsM u7) e7
  · exact chkE_ok (chkU_ok ptsM u8) e8
  · exact chkE_ok (chkU_ok ptsM u9) e9
  · exact chkE_ok (chkU_ok ptsM u10) e10
  · exact chkE_ok (chkU_ok ptsM u11) e11
  · exact chkE_ok (chkU_ok ptsM u12) e12
  · exact chkE_ok (chkU_ok ptsM u13) e13
  · exact chkE_ok (chkU_ok ptsM u14) e14
  · exact chkE_ok (chkU_ok ptsM u15) e15
  · exact chkE_ok (chkU_ok ptsM u16) e16
  · exact chkE_ok (chkU_ok ptsM u17) e17
  · exact chkE_ok (chkU_ok ptsM u18) e18
  · exact chkE_ok (chkU_ok ptsM u19) e19
  · exact chkE_ok (chkU_ok ptsM u20) e20
  · exact chkE_ok (chkU_ok ptsM u21) e21
  · exact chkE_ok (chkU_ok ptsM u22) e22
  · exact chkE_ok (chkU_ok ptsM u23) e23
  · exact chkE_ok (chkU_ok ptsM u24) e24
  · exact chkE_ok (chkU_ok ptsM u25) e25
  · exact chkE_ok (chkU_ok ptsM u26) e26
  · exact chkE_ok (chkU_ok ptsM u27) e27

theorem rowM : ∀ i < 28, ∃ l, (∀ j, i ≤ j → j < 28 → j ∈ l) ∧ (∀ j ∈ l, j < 28) ∧ chk 20 cells ETM i (get [] JRM i) l = true := by
  intro i hi
  interval_cases i
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j0⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j1⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j2⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j3⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j4⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j5⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j6⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j7⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j8⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j9⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j10⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j11⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j12⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j13⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j14⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j15⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j16⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j17⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j18⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j19⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j20⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j21⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j22⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j23⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j24⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j25⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j26⟩
  · exact ⟨_, fun j h1 h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by decide, j27⟩

theorem cellM : ∀ i < 28, ix (get (0, 0) cells i).1 (get (0, 0) cells i).2 = i := by decide
theorem ixM {v o : ℕ} (h : v + o < 7) : ix v o < 28 ∧ get (0, 0) cells (ix v o) = (v, o) := by
  have hv : v < 7 := by omega
  have ho : o < 7 := by omega
  interval_cases v <;> interval_cases o <;> first | omega | exact ⟨by decide, rfl⟩

theorem merge15_symm (v1 o1 v2 o2 u : ℕ) : merge15 wM nuM v1 o1 v2 o2 u = merge15 wM nuM v2 o2 v1 o1 u := by
  unfold merge15
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm (Eh wM nuM x v1 o1)]

/-- **The table bounds the exact means**: the hypothesis of `MergeStep.passSuf_bound`. -/
theorem mergeHypM : MergeStep.MergeHyp 20 OccDPBridge.rkWordM JM := by
  refine ⟨cM, hcapM, nuM, hnuM, fun v1 o1 v2 o2 u h1 h2 hu => ?_⟩
  have key : ∀ {v1 o1 v2 o2 : ℕ}, v1 + o1 < 7 → v2 + o2 < 7 → v1 + o1 + (v2 + o2) + u ≤ 20 → ix v1 o1 ≤ ix v2 o2 →
      merge15 wM nuM v1 o1 v2 o2 u ≤ (get 0 (get [] (get [] JRM (ix v1 o1)) (ix v2 o2 - ix v1 o1)) u : ℕ) / 2 ^ 96 := by
    intro v1 o1 v2 o2 h1 h2 hu hle
    obtain ⟨a1, b1⟩ := ixM h1
    obtain ⟨a2, b2⟩ := ixM h2
    obtain ⟨l, hl, hl', hc⟩ := rowM _ a1
    refine chk_sound (fun j hj => eokM j ?_) hc (hl _ hle a2) b1 b2 hu
    rcases List.mem_cons.mp hj with rfl | hj
    · exact a1
    · exact hl' j hj
  have hP : (PairDPLocalData.PUNIT : ℚ) = 2 ^ 96 * 2 ^ 160 := by norm_num [PairDPLocalData.PUNIT, PairDPLocalData.PBITS]
  have hf : ∀ n : ℕ, ((n * 2 ^ 160 : ℕ) : ℚ) / PairDPLocalData.PUNIT = (n : ℚ) / 2 ^ 96 := fun n => by
    rw [hP, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact mul_div_mul_right _ _ (by positivity)
  unfold JM
  rw [hf]
  split_ifs with h
  · exact key h1 h2 hu h
  · refine (le_of_eq (merge15_symm ..)).trans (key h2 h1 (by omega) (by omega))

end ShrincsGolfCandidate.M167_2832.MergeRun
