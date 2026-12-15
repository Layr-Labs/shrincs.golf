-- Modified 2026-12-15 (second and third follow-up entries): salt-retry limit set to 50,331,648, then to 37,748,736.
import ShrincsGolfCandidate.Match.NumMoment
import ShrincsGolfCandidate.Match.SignerCaps
import ShrincsGolfCandidate.Match.BudHard

/-! # The 2,755 signing sheet
The search costs X and XK are inputs here. The rational inequalities are
independent of how the stopped search and cache laws are discharged.
-/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Next60
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Sheet (ZR slot)
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.Match (Shp errF)

export Match2769 (SZ N deep ht L w B CR NX NS KH Z1 Z3 Z npos acc pL tree keygen Sr SrN Sr_ok)
def mT (l : Nat) : Nat := CR (l+1) + 100
def mF : Nat := CR 0 + 100
def ER : Nat → Nat | 0 => 41 | 1 => 45 | _ => 44
def X : Nat → Nat
  | 0 => 33489 | 1 => 35114 | 2 => 33808 | 3 => 13287
  | 4 => 22250 | 5 => 25530 | _ => 34256
def XK : Nat := 13319
def HB : Nat → Nat | 0 => 80174 | 1 => 83576 | 2 => 81972 | _ => 72908
def FB : Nat → Nat | 0 => 48652 | 1 => 55276 | _ => 72908

theorem dead_room : ∀ l < 3, mT l * (KH * NS (l+1)) ≤ 24 * 2^144 := by decide +kernel
/-- **Room for short lists**: 100 more offers take off at least 1/600 of `2^-B`, and the lists fail with at most `2^-10` of it. -/
theorem room : ∀ l < 3, B (l+1) + 10 ≤ ER l ∧ 2^144 ≤ KH * NS (l+1) * 57000 ∧ (56999^100 : Nat) * 600 ≤ 599 * 57000^100 := by decide +kernel
/-- `dead_room` and `room` for the few-time tops and layer 0 (`Unsent0Law`: `dead0`, `fail0`, `count0`). -/
theorem room0 : mF * (KH * NS 0) ≤ 24 * 2^144 ∧ B 0 + 12 ≤ 46 ∧ 2^144 ≤ KH * NS 0 * 57000 ∧ KH * NS 0 * 44900 ≤ 2^144 := by decide +kernel

theorem keygen_ok : keygen + XK + 806 = BUDGET_KEYGEN := by decide +kernel
theorem fuel_exp : 2^483 * 10^340 ≤ 27^340 := by decide +kernel
theorem sg_sum : 171504031 + 26 * 1969765127 + 37748736 * 260 < CYCLE_LIMIT := by decide +kernel

/-- Use the very shapes passed to the signer, including the guard levels. -/
def tr (i : Nat) : Shp :=
  if i < 4 then Signer.shp (Scheme.htShape i) else Signer.shp (Scheme.ftsShape i)
def hardAt : Shp → Nat | .tip r => r | .join _ n l r => 2 * n + hardAt l + hardAt r
/-- `Tr.hard`: both phases. -/
def hard2 : Shp → Nat | .tip _ => 0 | .join _ _ l r => hardAt l + hardAt r
def sqs : Shp → Nat | .tip _ => 0 | .join _ _ l r => sqs l + sqs r + (2 * l.cap)^2

theorem hard_values :
    (∀ i < 3, (Scheme.htShape i).lazyHard (fun _ => 1) (ShrincsGolfCandidate.S2769.htHeight i) = HB i) ∧
    (Scheme.htShape 3).hard = 106700 ∧
    ∀ s < 3, (Scheme.ftsShape (4+s)).lazyHard Scheme.ftsWeight (6+s) = FB s := by
  obtain ⟨a,b,c,d,e,f,g⟩ := ShrincsGolfCandidate.S2769.Bud.hard_vals
  refine ⟨?_, d, ?_⟩
  · intro i hi
    interval_cases i
    · exact a
    · exact b
    · exact c
  · intro s hs
    interval_cases s
    · exact e
    · exact f
    · exact g

theorem times : (∀ l < 3, mT l + HB l ≤ 2^21) ∧ ∀ s < 3, mF + FB s ≤ 2^21 := by decide +kernel

theorem err0 : errF (1 / 2 ^ 126) (tr 0) ≤ 1 / 2 ^ 41 := Signer.err_ht0
theorem err1 : errF (1 / 2 ^ 126) (tr 1) ≤ 1 / 2 ^ 45 := Signer.err_ht1
theorem err2 : errF (1 / 2 ^ 126) (tr 2) ≤ 1 / 2 ^ 44 := Signer.err_ht2
theorem err3 : errF (1 / 2 ^ 126) (tr 3) ≤ 1 / 2 ^ 136 := Signer.err_ht3
theorem err4 : errF (1 / 2 ^ 126) (tr 4) ≤ 1 / 2 ^ 48 := Signer.err_fts4
theorem err5 : errF (1 / 2 ^ 126) (tr 5) ≤ 1 / 2 ^ 47 := Signer.err_fts5
theorem err6 : errF (1 / 2 ^ 126) (tr 6) ≤ 1 / 2 ^ 46 := Signer.err_fts6
/-- **Failure of the searches that stop the signer**: only the top tree (`TreesOk`), with the `2^-146` of `BudFTab.table_le`. -/
theorem fail_sum : errF (1/2^126) (tr 3) ≤ 1/2^136 ∧ (1/2^136 + 1/2^146 : ℝ) ≤ 1/2^128 := ⟨err3, by norm_num⟩
/-- Trees 0 to 2: failure of the lists (`room`). -/
theorem list_fail : ∀ l < 3, errF (1/2^126) (tr l) ≤ 1/2^ER l := by
  intro l hl
  interval_cases l
  · exact err0
  · exact err1
  · exact err2
/-- Few-time tops (`room0`, `Unsent0Num.err0`). -/
theorem top_fail : ∀ i < 3, errF (1/2^126) (tr (4+i)) ≤ 1/2^46 := by
  intro i hi
  interval_cases i
  · exact err4.trans (by norm_num)
  · exact err5.trans (by norm_num)
  · exact err6


/-! ### Powers at the signing rate -/
def tr9 (c : List Nat) (n : Nat) : Nat := ((List.range c.length).map fun j => c.getD j 0 * 2^(j+1)).sum + 2*n - 2

/-- Removed merges at the first two levels and 961 seed calls.
The accepted control is read once more in the outer row. -/
def FS (u : Nat) : Nat :=
  u * (tr9 [5,6,8,8] 16 - 40) + min (16*u) 512 * (tr9 [6,7,7,4] 16 - 6) +
    12*512*tr9 [8,8,6] 8 + 512*146 - 16326 - 961
def opC : Nat := L 3 * 7
def sibC (l : Nat) : Nat := L l * (w l - 1) + 13
def rows : List Nat :=
  [tree 3 + X 3, FS 16 + 1 + X 4, FS 32 + 1 + X 5, FS 64 + 1 + X 6,
   tree 0 + X 0, tree 1 + X 1, tree 2 + X 2, opC,
   FS 16 + 1 + FB 0 + mF + 1, FS 32 + 1 + FB 1 + mF + 1, FS 64 + 1 + FB 2 + mF + 1,
   tree 0 + HB 0 + mT 0 + 1, tree 1 + HB 1 + mT 1 + 1, tree 2 + HB 2 + mT 2 + 1]
def ws : List (Nat × Nat × Nat × Nat) :=
  [(394422, 1, 11225, 1607835298368),
   (806116, 3, 7275, 1360399859085),
   (859956, 3, 11044, 1595570400878),
   (875594, 3, 12139, 1671224748209),
   (603900, 2, 9505, 1494993446461),
   (952797, 4, 1159, 1050255066934),
   (604219, 2, 9527, 1496385543837),
   (154, 0, 11, 1000465478113),
   (2017470, 8, 10148, 1536219923710),
   (2074654, 8, 14151, 1819709929323),
   (2099198, 8, 15869, 1956895741086),
   (1829966, 7, 13407, 1763324922108),
   (2186211, 9, 5576, 1266047936977),
   (1945887, 8, 5138, 1242803864648)]
theorem ws_ok : ws.all (fun x => decide (16 * x.1 * 2^14 ≤ (2^14 * x.2.1 + x.2.2.1) * BUDGET_SIGN ∧ 2^x.2.2.1 * (10^12)^(2^14) ≤ x.2.2.2^(2^14))) = true := by decide +kernel
theorem ws_n : ws.map (·.1) = rows ∧ ws.length = 14 := by decide +kernel
def z (i : Nat) : ℚ := let x := ws.getD i (0,0,0,0); (x.2.2.2 : ℚ) / 10^12 * 2^x.2.1

def ab : List Nat := [135787799943627, 395074]
def U : List Nat :=
  [19974385427, 20056338065, 20138965960, 20222277490, 20306281175, 20390985677, 20476399803, 20562532508, 20649392897, 20736990232, 20825333931, 20914433575, 21004298907, 21094939840, 21186366459, 21278589023, 21371617973, 21465463932, 21560137708, 21655650305, 21752012920, 21849236951, 21947334001, 22046315880, 22146194522, 22245530069, 1000000]
def zT (l : Nat) : ℚ := z (4+l)
def k (i : Nat) : ℚ := ab.getD i 0 / 10^10
def Uq (j : Nat) : ℚ := (U.getD j 0 : ℚ) / 10^6

/-- Position masses by owner class, including the shortened leaves. -/
theorem masses : ∀ s < 3, npos s * slot s * 468 = [325,138,5].getD s 0 * Z := by decide +kernel
def avg (i : Nat) : ℚ := (325*z i + 138*z (i+1) + 5*z (i+2))/468
def stage (l : Nat) : ℚ := zT l * Sr (l+1)
def failC (l : Nat) : ℚ := z (11+l) * pL (l+1)

/-- Successful stages precede the single failed stage in top-down order.
Few-time failures are averaged using their own hard caps. -/
theorem affine :
    stage 2 * stage 1 * stage 0 * avg 1 * Sr 0 * zT 3 ≤ k 0 ∧
    failC 2 + stage 2 * (failC 1 + stage 1 * (failC 0 + stage 0 * avg 8 * pL 0)) ≤ k 1 :=
  by decide +kernel

/-- A banned prefix consumes a digest trial. A stale lower position
also consumes one of the remaining attempts. -/
theorem level : Uq 26 = 1 ∧ ∀ j < 26,
    ZR * ((1-acc) * Uq j + acc * ((j*(6/Z3) : ℚ) * Uq j + k 0 +
      (k 1 + (j*512*36/Z : ℚ)) * Uq (j+1))) ≤ Uq j := by decide +kernel
theorem r5_moment_value : z 0 * ZR * Uq 0 =
    1003613033102354950591308933562323 / 15625000000000000000000000000 := by decide +kernel
theorem moment_lt : z 0 * ZR * Uq 0 < 2^16 := by decide +kernel
theorem signs : (∀ l < 4, 1 ≤ Sr l ∧ 1 ≤ zT l) ∧ (∀ j ≤ 26, 1 ≤ Uq j) ∧
    (∀ i < 2, 0 ≤ k i) ∧ (∀ i < 14, 1 ≤ z i) ∧ 0 ≤ ZR := by decide +kernel
end Next60
