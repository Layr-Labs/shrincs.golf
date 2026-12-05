import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCertD0
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCertD1
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCertD2
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCertD3
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JCertD4
import ShrincsGolfCandidate.Fable.T1.BgsRhoTables
/-! Kernel-checked local joint-coverage bounds. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

attribute [local irreducible] XB XH

/-- The five depth literals. -/
def jLAt (d : Nat) : Nat × Nat :=
  match d with
  | 0 => jL0 | 1 => jL1 | 2 => jL2 | 3 => jL3 | _ => jL4

theorem jTop_litAt (d : Nat) (hd : d ≤ 4) : jTop d = jLAt d := by
  interval_cases d
  exacts [jTop_lit0, jTop_lit1, jTop_lit2, jTop_lit3, jTop_lit4]

/-- Fable T1 `J` literal (`2^96` scale) for `(n, v1, v2)`, depth `d` (`0` if absent: the check then fails). -/
def jLit (n v1 v2 d : Nat) : Nat :=
  ((ShrincsGolfCandidate.Fable.T1.BgsRhoTables.jUbD180.find? fun e => e.1 == n && e.2.1 == v1 && e.2.2.1 == v2).map
    fun e => e.2.2.2.getD d 0).getD 0

/-- `CJ d (20 i + w)` read off the depth-`d` literal (`= w!⁻¹ (9!)² · ieJSum`). -/
def jNum (d i w : Nat) : Int := balAt XH 120 (zv (jLAt d)) (20 * i + w)

/-- In-range `(n, pair i)`. -/
def jIn (n i : Nat) : Bool := decide (jv1 i + jv2 i ≤ n)

/-- `w! · CJ · 2^96 ≤ (9!)² · literal · N'^(n+2) · 62^w`, `w = n - v1 - v2`. -/
def jOk (n i d : Nat) : Bool :=
  decide ((Nat.factorial (n - jv1 i - jv2 i) : Int) * jNum d i (n - jv1 i - jv2 i) * 2 ^ 96 ≤
    (Nat.factorial 9 : Int) ^ 2 * (jLit n (jv1 i) (jv2 i) d : Int) * (BGS_NK : Int) ^ (n + 2) * 30 ^ (n - jv1 i - jv2 i))

set_option maxRecDepth 100000 in
theorem jCheck : (List.range 11).all (fun n => (List.range 6).all (fun i =>
    (List.range 5).all (fun d => !(jIn n i) || jOk n i d))) = true := by
  decide +kernel

theorem jpair_ex (v1 v2 : Nat) (h1 : 1 ≤ v1) (h2 : 1 ≤ v2) (h12 : v1 + v2 ≤ 4) :
    ∃ i, i < 6 ∧ jv1 i = v1 ∧ jv2 i = v2 := by
  have hv1 : v1 ≤ 3 := by omega
  have hv2 : v2 ≤ 3 := by omega
  interval_cases v1 <;> interval_cases v2 <;> first
    | (exfalso; omega) | exact ⟨0, by omega, rfl, rfl⟩ | exact ⟨1, by omega, rfl, rfl⟩ | exact ⟨2, by omega, rfl, rfl⟩
    | exact ⟨3, by omega, rfl, rfl⟩ | exact ⟨4, by omega, rfl, rfl⟩ | exact ⟨5, by omega, rfl, rfl⟩

/-- `w! · jNum = (9!)² · ieJSum`, `w = n - v1 - v2` (the exact `J` numerator read off the literal). -/
theorem ieJSum_key (n i : Nat) (d : Fin 5) (hi : i < 6) (hn : jv1 i + jv2 i ≤ n) (hn10 : n ≤ 10) :
    (Nat.factorial (n - jv1 i - jv2 i) : Int) * jNum d.val i (n - jv1 i - jv2 i) =
      (Nat.factorial 9 : Int) ^ 2 * ieJSum n (jv1 i) (jv2 i) d := by
  obtain ⟨h1a, h1b, h2a, h2b⟩ := jv_pos i hi
  have hw : n - jv1 i - jv2 i ≤ 9 := by omega
  have hkey := CJ_eq_ieJSum d i hi (n - jv1 i - jv2 i) hw
  have en : jv1 i + jv2 i + (n - jv1 i - jv2 i) = n := by omega
  rw [en, CJ_eq_bal d.val (20 * i + (n - jv1 i - jv2 i)) (by omega) (by omega), jTop_litAt d.val (by omega)] at hkey
  exact hkey

set_option maxRecDepth 100000 in
theorem jPos : (List.range 11).all (fun n => (List.range 6).all (fun i =>
    (List.range 5).all (fun d => !(jIn n i) || decide (0 ≤ jNum d i (n - jv1 i - jv2 i))))) = true := by
  decide +kernel

theorem ieJSum_nonneg (n v1 v2 : Nat) (d : Fin 5) (h1 : 1 ≤ v1) (h2 : 1 ≤ v2) (h12 : v1 + v2 ≤ 4) (hn : v1 + v2 ≤ n)
    (hn10 : n ≤ 10) : 0 ≤ ieJSum n v1 v2 d := by
  obtain ⟨i, hi, rfl, rfl⟩ := jpair_ex v1 v2 h1 h2 h12
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp jPos n
    (List.mem_range.mpr (by omega))) i (List.mem_range.mpr hi)) d.val (List.mem_range.mpr d.isLt)
  have hin : jIn n i = true := by simp only [jIn, decide_eq_true_eq]; exact hn
  simp only [hin, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  have hk := ieJSum_key n i d hi hn hn10
  have hf : (0 : Int) < (Nat.factorial 9 : Int) ^ 2 := by positivity
  have hw : (0 : Int) ≤ (Nat.factorial (n - jv1 i - jv2 i) : Int) := by positivity
  have := mul_nonneg hw hc
  rw [hk] at this
  by_contra hneg
  have := mul_neg_of_pos_of_neg hf (not_le.mp hneg)
  linarith

/-- **Certified `J` table**:
`J[n][v1][v2][d] = ieJSum / (N'^(n+2) · 62^(n-v1-v2)) ≤ jUbD180 / 2^96` for `v1, v2 ≥ 1`, `v1 + v2 ≤ 4`. -/
theorem ieJSum_le (n v1 v2 : Nat) (d : Fin 5) (h1 : 1 ≤ v1) (h2 : 1 ≤ v2) (h12 : v1 + v2 ≤ 4) (hn : v1 + v2 ≤ n)
    (hn10 : n ≤ 10) :
    (ieJSum n v1 v2 d : ℚ) / ((BGS_NK : ℚ) ^ (n + 2) * 30 ^ (n - v1 - v2)) ≤ (jLit n v1 v2 d.val : ℚ) / 2 ^ 96 := by
  obtain ⟨i, hi, rfl, rfl⟩ := jpair_ex v1 v2 h1 h2 h12
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp jCheck n
    (List.mem_range.mpr (by omega))) i (List.mem_range.mpr hi)) d.val (List.mem_range.mpr d.isLt)
  have hin : jIn n i = true := by simp only [jIn, decide_eq_true_eq]; exact hn
  simp only [hin, Bool.not_true, Bool.false_or, jOk, decide_eq_true_eq] at hc
  have hw : n - jv1 i - jv2 i ≤ 9 := by omega
  have hkey := CJ_eq_ieJSum d i hi (n - jv1 i - jv2 i) hw
  have en : jv1 i + jv2 i + (n - jv1 i - jv2 i) = n := by omega
  rw [en, CJ_eq_bal d.val (20 * i + (n - jv1 i - jv2 i)) (by omega) (by omega), jTop_litAt d.val (by omega)] at hkey
  have hkey' : (Nat.factorial (n - jv1 i - jv2 i) : Int) * jNum d.val i (n - jv1 i - jv2 i) =
      (Nat.factorial 9 : Int) ^ 2 * ieJSum n (jv1 i) (jv2 i) d := hkey
  have hI : ieJSum n (jv1 i) (jv2 i) d * 2 ^ 96 ≤
      (jLit n (jv1 i) (jv2 i) d.val : Int) * (BGS_NK : Int) ^ (n + 2) * 30 ^ (n - jv1 i - jv2 i) := by
    have hpos : (0 : Int) < (Nat.factorial 9 : Int) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    calc (Nat.factorial 9 : Int) ^ 2 * (ieJSum n (jv1 i) (jv2 i) d * 2 ^ 96)
        = ((Nat.factorial 9 : Int) ^ 2 * ieJSum n (jv1 i) (jv2 i) d) * 2 ^ 96 := by ring
      _ = (Nat.factorial (n - jv1 i - jv2 i) : Int) * jNum d.val i (n - jv1 i - jv2 i) * 2 ^ 96 := by rw [hkey']
      _ ≤ (Nat.factorial 9 : Int) ^ 2 * (jLit n (jv1 i) (jv2 i) d.val : Int) * (BGS_NK : Int) ^ (n + 2) *
            30 ^ (n - jv1 i - jv2 i) := hc
      _ = _ := by ring
  have hden1 : (0 : ℚ) < (BGS_NK : ℚ) ^ (n + 2) * 30 ^ (n - jv1 i - jv2 i) := by unfold BGS_NK; positivity
  rw [div_le_div_iff₀ hden1 (by positivity)]
  have hq : ((ieJSum n (jv1 i) (jv2 i) d * 2 ^ 96 : Int) : ℚ) ≤
      (((jLit n (jv1 i) (jv2 i) d.val : Int) * (BGS_NK : Int) ^ (n + 2) * 30 ^ (n - jv1 i - jv2 i) : Int) : ℚ) := by
    exact_mod_cast hI
  push_cast at hq ⊢; linarith

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
