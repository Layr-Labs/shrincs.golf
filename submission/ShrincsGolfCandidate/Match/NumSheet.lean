import ShrincsGolf
import ShrincsGolfCandidate.Match.NumParam
import ShrincsGolfCandidate.S2795.Sheet
import ShrincsGolfCandidate.Match.SkelParams
set_option debug.skipKernelTC true
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option linter.all false
namespace Match2769
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Sheet (slot)
def LD : Nat := ShrincsGolfCandidate.S2795.LIFETIME + ShrincsGolfCandidate.S2769.EARLY_CAPM
def wordPoly (w : Nat) := (2^(160*w) - 1) / (2^160 - 1)
theorem counts : ∀ l < 4, cut l ≤ L l ∧
    (wordPoly (w l - 1)^cut l * wordPoly (w l)^(L l - cut l)) / 2^(160*V l) % 2^160 = NX l := by
  intro l hl
  interval_cases l <;> decide +kernel
def KH : Nat := 2^24 / A
def Z1 : Nat := 5 * deep 1 + 6 * (N 1 - deep 1)
def Z3 : Nat := 5 * deep 3 + 6 * (N 3 - deep 3)
def Z : Nat := 2^18 * Z1 * Z3
def npos : Nat → Nat
  | 0 => 2^18 * (deep 1 * deep 3)
  | 1 => 2^18 * (deep 1 * (N 3 - deep 3) + (N 1 - deep 1) * deep 3)
  | _ => 2^18 * ((N 1 - deep 1) * (N 3 - deep 3))
def base : Nat := O1 * O3 * 255
def Q1 : Nat := 2^W1 / base
def Q2 : Nat := 2^W2 / 255^6
def Q3 : Nat := 2^W3 / 255^6
def acc : ℚ := (2^RAW * base * 255^12 * (Q2 * K_MSG) : Nat) / 2^256
theorem digest : Z1 = 2^T1*O1 ∧ Z3 = 2^T3*O3 ∧ RAW = 18+T1+T3+70 ∧ RAW + W1 + W2 + W3 = 256 ∧ K_MSG = Q1 * Q3 / T_MSG ∧
  0 < Q1 ∧ 0 < Q2 ∧ 0 < Q3 ∧ 0 < K_MSG ∧ W1 < 64 ∧ W2 < 64 ∧ W3 ≤ 64 ∧ Q1 * base < 2^W1 ∧ Q2 * 255^6 < 2^W2 ∧ Q3 * 255^6 < 2^W3 ∧
  npos 0 * slot 0 + npos 1 * slot 1 + npos 2 * slot 2 = Z := by decide +kernel
def out (i : Nat) : Nat := (mb.getD i []).sum
def rawBits : Nat := 91 + 121*133 + (120*8 - out 0) + (120*9 - out 1) + (120*8 - out 2) + (120*7 - (out 3 - (mb.getD 3 []).getD 0 0)) + (120*4 - out 4) +
  TLO + (CLO 0 + CLO 1 + CLO 2 + CLO 3)
def oddAt (i d : Nat) : Nat :=
  (moduli.getD i []).getD d 1 / 2^((mb.getD i []).getD d 0)
def oddProd (i : Nat) := ((List.range 10).map (oddAt i)).prod
def pathHigh : Nat := A^36 / (oddProd 0 * oddProd 1 * oddProd 2 * oddProd 3 * oddProd 4)
def small : Nat := H1 * A^132 * pathHigh * (R 0 * R 1 * R 2 * R 3 * R 4) * (THI * CHI 0 * CHI 1 * CHI 2 * CHI 3)
def verifyCalls : Nat := 1 + 528 + 4 + (9+10+9+9) + (V 0+V 1+V 2+V 3) + 4 + 3
def tree (l : Nat) : Nat := N l * (L l * (w l - 1) - cut l) + nCalls l
def keygen : Nat := tree 3 + 3
def c : ℚ := (2^59 + A : Nat) / (A * 2^179 : Nat)
def PF : Nat := A * 2^121 - PSUB
def groups : Nat := 2^28 + 2^18 + 2^9 + 1
def nLeaf : Nat → Nat | 0 => N 3 * N 2 * N 1 * N 0 | 1 => N 3 * N 2 * N 1 | 2 => N 3 * N 2 | _ => N 3
def pL (l : Nat) : ℚ := 1/2^B l + (q l / 10^7)^14
theorem tail0 : 3*nLeaf 0*10000 ≤ 9978*fs 0*2^B 0 ∧ 9978^320*2 ≤ 10000^320 ∧ 164 ≤ fs 0/320 ∧ fw 0 = fs 0 := by decide +kernel
theorem tail1 : nLeaf 1^fs 1*2^28 ≤ Nat.factorial (fs 1) * 2^(B 1*fs 1) ∧ nLeaf 1^fw 1*2^164 ≤ Nat.factorial (fw 1) * 2^(B 1*fw 1) := by decide +kernel
theorem tail2 : nLeaf 2^fs 2*2^33 ≤ Nat.factorial (fs 2) * 2^(B 2*fs 2) ∧ nLeaf 2^fw 2*2^164 ≤ Nat.factorial (fw 2) * 2^(B 2*fw 2) := by decide +kernel
theorem tail3 : fs 3 = 1 ∧ fw 3 = 6 ∧ (N 3 : ℚ) * pL 3 ≤ 27/32/2^25 ∧ (Nat.choose (N 3) 6 : ℚ) * pL 3^6 ≤ 1/2^161 := by decide +kernel
theorem skip_small : ∀ l < 3, (fw l : ℚ) * (2^B l * (q l / 10^7)^14) ≤ 1/2 ∧ fs l ≤ fw l := by decide +kernel
def bw : Nat → Nat | 0 => 36 | 1 => 512*36 | 2 => 512*Z1*6 | _ => 2^18*Z1*6
def Zm : Nat := Z - (bw 0*(fs 0-1) + bw 1*(fs 1-1) + bw 2*(fs 2-1) + bw 3*(fs 3-1))
def Zw : Nat := Z - (bw 0*(fw 0-1) + bw 1*(fw 1-1) + bw 2*(fw 2-1) + bw 3*(fw 3-1))
theorem fresh : ∀ l < 4, (NS l^14 + (NX l - NS l)^14 * 2^B l) * Z ≤ wt l * (2^B l * NS l^14) ∧ (Z : ℚ) * pL l ≤ wt l := by decide +kernel
def Nc : Nat → Nat → Nat | 0, _ => 1 | n+1, j => (25*36 + wt 0 + wt 2 + wt 3 + 512*36*j) * Nc n j + wt 1 * Nc n (j+1)
theorem rejcap : Nc 15 0 * 2^390 ≤ (Z - 3*Z/16)^15 ∧ Z - 3*Z/16 ≤ Zw := by decide +kernel
end Match2769
