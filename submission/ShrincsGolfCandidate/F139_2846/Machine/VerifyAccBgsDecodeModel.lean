import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.OccOwner
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry (rank)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

abbrev Shape := Fin 4

def shape (r : Nat) : Shape :=
  if r = 0 then 0 else if r = 5 then 2 else if r = 11 then 3 else 1

def weight (sh : Shape) : Nat := (![14, 11, 14, 16] : Fin 4 → Nat) sh
def width (sh : Shape) : Nat := if sh = 2 then 5 else 4

def ways (sh : Shape) : Nat → Nat → Nat :=
  (![suffixWays0, suffixWaysGL, suffixWaysG, suffixWaysL] : Fin 4 → Nat → Nat → Nat) sh

def cap (sh : Shape) : Nat → Nat :=
  (![capList0, capListGL, capListG, capListL] : Fin 4 → Nat → Nat) sh

def digits (sh : Shape) (k sum value n : Nat) : List Nat :=
  unrankWith (ways sh) (cap sh) k sum value n

def mass (counts : Nat → Nat) (sum : Nat) : Nat → Nat → Nat
  | 0, digit => counts (sum - digit)
  | fuel + 1, digit => counts (sum - digit) + mass counts sum fuel (digit + 1)

theorem scan_valid (counts : Nat → Nat) (sum fuel digit value : Nat)
    (h : value < mass counts sum fuel digit) :
    let picked := RankedWords.scan counts sum fuel digit value
    digit ≤ picked.1 ∧ picked.1 ≤ digit + fuel ∧ picked.2 < counts (sum - picked.1) := by
  induction fuel generalizing digit value with
  | zero => simpa [RankedWords.scan, mass] using h
  | succ fuel ih =>
    by_cases hc : value < counts (sum - digit)
    · simp [RankedWords.scan, hc]
    · have h' : value - counts (sum - digit) < mass counts sum fuel (digit + 1) := by
        simp only [mass] at h
        omega
      have hh := ih (digit + 1) (value - counts (sum - digit)) h'
      simp only [RankedWords.scan, if_neg hc]
      dsimp only at hh
      omega

private theorem mass_cert : ∀ sh : Shape, ∀ k : Fin 5, ∀ sum : Fin 17,
    k.val < width sh → sum.val ≤ weight sh →
    ways sh k.val sum.val = mass (ways sh (k.val + 1)) sum.val (min (cap sh k.val) sum.val) 0 := by
  decide +kernel

theorem rank_mass (sh : Shape) (k sum : Nat) (hk : k < width sh) (hs : sum ≤ weight sh) :
    ways sh k sum = mass (ways sh (k + 1)) sum (min (cap sh k) sum) 0 := by
  have hw : width sh ≤ 5 := by fin_cases sh <;> decide
  have hs' : weight sh ≤ 16 := by fin_cases sh <;> decide
  exact mass_cert sh ⟨k, by omega⟩ ⟨sum, by omega⟩ hk hs

theorem pick_valid (sh : Shape) (k sum value : Nat) (hk : k < width sh)
    (hs : sum ≤ weight sh) (hv : value < ways sh k sum) :
    let picked := RankedWords.pick (ways sh (k + 1)) (cap sh k) sum value
    picked.1 ≤ sum ∧ picked.1 ≤ cap sh k ∧ picked.2 < ways sh (k + 1) (sum - picked.1) := by
  rw [rank_mass sh k sum hk hs] at hv
  have hh := scan_valid (ways sh (k + 1)) sum (min (cap sh k) sum) 0 value hv
  dsimp only at hh
  exact ⟨by unfold RankedWords.pick; omega, by unfold RankedWords.pick; omega, hh.2.2⟩

theorem rank_decode (w0 w1 w2 w3 : Word) (r : Fin 12) :
    let d := decodeHMsgWords w0 w1 w2 w3
    rank w2.toNat w3.toNat r.val =
      if r.val = 0 then d.rk0.val
      else if r.val = 5 then d.rkG5.val
      else if r.val = 11 then d.rkL.val
      else (d.rkGL ⟨glRankIdx r.val % 9, Nat.mod_lt _ (by decide)⟩).val := by
  fin_cases r <;>
    simp (config := {decide := true}) [rank, decodeHMsgWords, unpackW2, unpackW3, glRankIdx,
      BGS_N0, BGS_NGL, BGS_NL, BGS_NG, BGS_M2, BGS_M3] <;> omega

theorem rank_in_range (w2 w3 : Nat) (r : Fin 12) :
    rank w2 w3 r.val < ways (shape r.val) 0 (weight (shape r.val)) := by
  fin_cases r <;>
    simp (config := {decide := true}) [rank, shape, ways, weight, suffixWays0,
      suffixWaysGL, suffixWaysG, suffixWaysL] <;>
    apply Nat.mod_lt <;> decide

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel
