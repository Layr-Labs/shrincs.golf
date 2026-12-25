-- Modified 2026-12-18 by Kasimir. Account for the new path moduli, storage and list bounds.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.NumMoment
import ShrincsGolfCandidate.Match.SkelSearch
import ShrincsGolfCandidate.S54F.Checks
set_option debug.skipKernelTC true

/- The three-tier fold uses the accepted word counts NS. Each root list
   allows 100 offers beyond CR for short lists and twins. -/
namespace Match2769

/-- `Sheet.caps` and `htMaxCtr_lt` -/
theorem caps : ∀ l < 4, 2 * B l * 6931471808 * (2^144)^2 ≤ (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 ∧ CR l < 2^24 := by decide +kernel

/-- The extra offers fit the common dead-path charge. -/
theorem offer_room : ∀ l < 4, (CR l + 100) * (KH * NS l) ≤ 24 * 2^144 ∧
    2^144 ≤ KH * NS l * 57000 ∧ CR l + 100 ≤ 1400000 ∧
    48 * 1400000 * (KH * (NX l - NS l)) ≤ 2^144 := by decide +kernel

namespace Offers

/-- Multiply two upper numerators, rounding strictly upwards. -/
def up (x y : Nat) := x*y / 2^64 + 1
def power : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, a => a
  | f+1, n, x, a => power f (n/2) (up x x) (if n%2 = 1 then up a x else a)

private lemma up_le {x y : ℚ} {u v : Nat} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ u / (2^64 : ℚ)) (hv : y ≤ v / (2^64 : ℚ)) :
    x*y ≤ up u v / (2^64 : ℚ) := by
  refine (mul_le_mul hu hv hy (by positivity)).trans ?_
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (u : ℚ) * v ≤ up u v * (2^64 : ℚ) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mp
      (Nat.lt_succ_self (u*v / 2^64)) |>.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem power_le (f n u v : Nat) (hn : n < 2^f) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ u / (2^64 : ℚ)) (hv : y ≤ v / (2^64 : ℚ)) :
    y * x^n ≤ power f n u v / (2^64 : ℚ) := by
  induction f generalizing n u v x y with
  | zero =>
    have : n = 0 := by simpa using hn
    simpa [power, this] using hv
  | succ f ih =>
    rw [pow_succ] at hn
    have hn' : n/2 < 2^f := by omega
    rw [power]
    split
    · have e : y * x^n = (y*x)*(x*x)^(n/2) := by
        rw [mul_pow, mul_assoc y, ← pow_add, ← pow_succ']
        congr 2
        omega
      rw [e]
      exact ih _ _ _ hn' (mul_nonneg hx hx) (mul_nonneg hy hx) (up_le hx hx hu hu) (up_le hy hx hv hu)
    · have e : x^n = (x*x)^(n/2) := by
        rw [mul_pow, ← pow_add]
        congr 1
        omega
      rw [e]
      exact ih _ _ _ hn' (mul_nonneg hx hx) hy (up_le hx hx hu hu) hv

def missNum (l : Nat) := 2^64 - (KH * NS l * 2^64) / 2^144
def miss (l : Nat) : ℚ := power 21 (CR l + 100) (missNum l) (2^64) / (2^64 : ℚ)

theorem miss_le {l : Nat} (hl : l < 4) : (1 - hitRate l)^(CR l + 100) ≤ miss l := by
  have hn := (offer_room l hl).2.2.1
  have h : ∀ i < 4, 1 - hitRate i ≤ missNum i / (2^64 : ℚ) := by decide +kernel
  simpa only [one_mul, miss] using power_le 21 (CR l + 100) (missNum l) (2^64) (by omega)
    (sub_nonneg.mpr (geom_ok l hl).2.1) (by decide : (0 : ℚ) ≤ 1) (h l hl) (by decide +kernel)

/-- List parameters in search order. The three F routes receive layer zero. -/
def layer (i : Nat) := if i < 3 then i+1 else 0
def tips (i : Nat) := if i < 4 then N i else 128 * 2^(i-4)
def matched (i : Nat) := [255,247,255,102,15,31,63].getD i 0
def exponent (i : Nat) := [46,44,46,143,43,43,43].getD i 0
def hard (i : Nat) := [95426,99874,96968,111744,64882,76050,103506].getD i 0
def penalty : ℚ := 1 / (1 - 135 * 2^21 / 2^64)
def listErr (i : Nat) : ℚ := matched i / 2^exponent i +
    (tips i - 1 - matched i : Nat) / (2^(if i = 3 then 200 else 106) : ℚ)
def issue (i : Nat) : ℚ := listErr i + 1 / 2^85
def skip (l : Nat) : ℚ := (q l / (10^7 : ℚ))^14
def freshFail (i : Nat) : ℚ :=
  penalty * (issue i + miss (layer i) + skip (layer i))

theorem top_room : penalty * listErr 3 ≤ 1 / 2^136 ∧ hard 3 ≤ 2^21 := by decide +kernel
theorem retry_room : ∀ i < 7, i ≠ 3 →
    hard i + (CR (layer i) + 100) ≤ 2^21 ∧ freshFail i ≤ 1 / 2^B (layer i) := by
  intro i hi
  interval_cases i <;> decide +kernel

theorem fail_le {i : Nat} (hi : i < 7) (h : i ≠ 3) :
    penalty * (issue i + (1 - hitRate (layer i))^(CR (layer i) + 100) + skip (layer i))
      ≤ 1 / 2^B (layer i) := by
  refine le_trans ?_ (retry_room i hi h).2
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right (miss_le (by unfold layer; split <;> omega)) _) _)
    (by decide +kernel : 0 ≤ penalty)

open ShrincsGolfCandidate.S2769

/-- Connect all four receiving layers to the constants used by the program. -/
theorem parameters : ∀ l < 4, KH = K_HIT_144 ∧ NX l = N_HTX l ∧ NS l = N_SKIP l ∧
    CT l = htCarryT l ∧ B l = htB l ∧ cut l = htCut l ∧ V l = htV l ∧
    nCoef l = htCoefs l ∧ nCalls l = htCalls l ∧
    CR l + 100 = mTop (if l = 0 then 4 else l-1) := by decide +kernel

theorem digest_parameters : T_MSG = HMSG_T ∧ Q2 * K_MSG = HMSG_MULT ∧
    M_FTS = 46563389 ∧ PF = P_F ∧ keygen = KEYGEN_LEAVES + 3 := by decide +kernel

def search (i : Nat) : Tr :=
  if i < 4 then shape i (htDeep i) (htHeight i) 0 0 else shape 4 (2^i) i 0 0

def guardWeight : Nat → Nat | 0 => 9 | 1 => 7 | 2 => 5 | _ => 1

def tally : Tr → Nat × Nat
  | .tip _ => (1,0)
  | .join c _ l r => ( (tally l).1 + (tally r).1,
      (tally l).2 + (tally r).2 + if c = 1 then 0 else 1 )

def valid : Tr → Bool
  | .tip n => decide (0 < n)
  | .join c n l r => decide (0 < c ∧ c ∣ MERKLE_RADIX ∧ 0 < n ∧
      l.cap = r.cap ∧ l.cap ≤ LMAX ∧ n ≤ l.cap*r.cap) && valid l && valid r

/-- Budgeted tree visits include both phases at the top and the guard hashes at F. -/
def visits (i : Nat) : Nat :=
  if i = 3 then (search i).hard else if i < 3 then
    (search i).lazyHard (fun _ => 1) (htHeight i)
  else (search i).lazyHard guardWeight (i+3)

set_option maxRecDepth 8192 in
theorem shapes : ∀ i < 7, valid (search i) = true ∧ tally (search i) = (tips i, matched i) ∧
    (search i).cap = (if i = 3 then 1 else CR (layer i) + 100) ∧
    exponent i = mJoinExp (min i 4) ∧ visits i = hard i := by
  intro i hi
  interval_cases i <;> decide +kernel

open ShrincsGolfCandidate.S54F

theorem rule_counts (l : Fin 4) :
    (package91 l).totalWords.card = NX l ∧ (package91 l).goodWords.card = NS l := by
  fin_cases l
  · exact ⟨Row.row0.1, Row.row0.2.1⟩
  · exact ⟨Row.row1.1, Row.row1.2.1⟩
  · exact ⟨Row.row2.1, Row.row2.2.1⟩
  · exact ⟨Row.row3.1, Row.row3.2.1⟩

theorem retry (l : Fin 4) : 2^150 * (NX l - NS l)^14 < NX l^14 := by
  rw [← (rule_counts l).1, ← (rule_counts l).2]
  exact Row.package91_bound l

end Offers
end Match2769

namespace Next60
open Match2769

/-- `Sheet.caps` and `htMaxCtr_lt` -/
theorem caps : ∀ l < 4, 2 * B l * 6931471808 * (2^144)^2 ≤ (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 ∧ CR l < 2^24 := Match2769.caps

end Next60
