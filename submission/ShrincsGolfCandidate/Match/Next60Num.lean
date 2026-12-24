-- 2026-12-19, Kasimir. Use complete selector groups under the revised signing limit.
-- Modified 2026-12-18 by Kasimir. Use the paired gate and first-layer tree charge.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.NumMoment
import ShrincsGolfCandidate.Match.SignerCaps
import ShrincsGolfCandidate.Match.BudHard
set_option debug.skipKernelTC true

/-! # The 2,753 signing sheet
The eight stopped-list numerators are inputs here. The rational inequalities are
independent of how the stopped search and cache laws are discharged.
-/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Next60
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Sheet (slot)
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.Match (Shp errF)

export Match2769 (SZ N deep ht L w B CR NX NS KH Z1 Z3 Z npos acc pL tree keygen Sr SrN Sr_ok)
def mT (l : Nat) : Nat := CR (l+1) + 100
def mF : Nat := CR 0 + 100

open Match2769 (signRate keyRate geom)
open Match2769.Offers (listErr layer issue freshFail penalty skip)
open ShrincsGolfCandidate.S2769.BiasedJoin (bound)

def ER : Nat → Nat | 0 => 37 | 1 => 36 | _ => 37
def X (i : Nat) := [42963, 47003, 43863, 14319, 31893, 38883, 55173].getD i 0
def XK : Nat := 14351
def HB (l : Nat) := Match2769.Offers.hard l
def FB (s : Nat) := HB (4+s)

theorem dead_room : ∀ l < 3, mT l * (KH * NS (l+1)) ≤ 24 * 2^144 := by decide +kernel
theorem room : ∀ l < 3, freshFail l ≤ 1 / 2^B (l+1) :=
  fun l hl => by simpa [layer, hl] using (Match2769.Offers.retry_room l (by omega) (by omega)).2
theorem room0 : ∀ s < 3, freshFail (4+s) ≤ 1 / 2^B 0 :=
  fun s hs => by simpa [layer, show ¬4+s < 3 by omega] using (Match2769.Offers.retry_room (4+s) (by omega) (by omega)).2

theorem keygen_ok : keygen + XK + 55 = BUDGET_KEYGEN := by decide +kernel
theorem fuel_exp : 2^483 * 10^340 ≤ 27^340 := by decide +kernel

/-- Use the very shapes passed to the signer, including the guard levels. -/
def tr (i : Nat) : Shp :=
  if i < 4 then Signer.shp (Scheme.htShape i) else Signer.shp (Scheme.ftsShape i)
def hardAt : Shp → Nat | .tip r => r | .join _ n l r => 2 * n + hardAt l + hardAt r
/-- `Tr.hard`: both phases. -/
def hard2 : Shp → Nat | .tip _ => 0 | .join _ _ l r => hardAt l + hardAt r
def sqs : Shp → Nat | .tip _ => 0 | .join _ _ l r => sqs l + sqs r + (2 * l.cap)^2

theorem hard_values :
    (∀ i < 3, (Scheme.htShape i).lazyHard (fun _ => 1) (ShrincsGolfCandidate.S2769.htHeight i) = HB i) ∧
    (Scheme.htShape 3).hard = 111744 ∧
    ∀ s < 3, (Scheme.ftsShape (4+s)).lazyHard Scheme.ftsWeight (7+s) = FB s := by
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


theorem err_list (i : Nat) (hi : i < 7) : errF (1 / 2 ^ 126) (tr i) ≤ (listErr i : ℝ) := by
  have h := Signer.list_error i hi
  interval_cases i <;> exact h

theorem fail_sum : bound * errF (1/2^126) (tr 3) ≤ 1/2^136 ∧
    (1/2^136 + 1/2^146 : ℝ) ≤ 1/2^128 := ⟨Signer.err_ht3, by norm_num⟩
theorem list_fail : ∀ l < 3, bound * errF (1/2^126) (tr l) ≤ 1/2^ER l := by
  intro l hl
  interval_cases l
  exacts [Signer.err_ht0, Signer.err_ht1, Signer.err_ht2]
theorem top_fail : ∀ i < 3, bound * errF (1/2^126) (tr (4+i)) ≤ 1/2^37 := by
  intro i hi
  interval_cases i
  exacts [Signer.err_fts4.trans (by norm_num), Signer.err_fts5.trans (by norm_num), Signer.err_fts6]

/-- Fixed round costs, excluding the reread of the successful offer. -/
def FS (u : Nat) := if u = 16 then 781497 else if u = 32 then 816707 else 821315
def opC : Nat := 0
def sibC (l : Nat) := L l * (w l - 1) - Match2769.cut l + Match2769.nCalls l

/-- Outward binary powering with exactly the significant bits of n. -/
def powUp (x : Nat) : Nat → Nat → Nat
  | 0, _ => 2^64
  | f+1, n =>
    let r := powUp x f (n/2)
    let y := Match2769.Offers.up r r
    if n%2 = 1 then Match2769.Offers.up y x else y
def pw (x n : Nat) : ℚ := powUp x (n.log2+1) n / (2^64 : ℚ)
def zpow (n : Nat) := pw 18446798701602677395 n
def kpow (n : Nat) := pw 18447261662779191468 n

/-- Root bounds before the residue correction, reserve for rare outcomes,
and final direct factors, all scaled by 2^64. Index 7 prices keygen. -/
def rootN (i : Nat) := [20946453533620180142, 21198316063518515445, 21001810539649967312, 19243700799126430083, 20270382649128134776, 20694430931004049900, 21717445756260777078, 27564778938841928609].getD i 0
def reserveN (i : Nat) := [5009877957, 6992525364, 4225977864, 1, 1081840380, 2310983838, 5094331743, 1].getD i 0
def directN (i : Nat) := [25178756343728349203, 24632069015028921304, 25100562284396867910, 19243700799421777076, 23553826764326794244, 24046563382493288398, 25235288550825727135, 27564778939264985205].getD i 0

def direct (i : Nat) : ℚ := directN i / (2^64 : ℚ)
def costCap (i : Nat) := HB i + CR (layer i) + 100 + 1
theorem reserve_ok : ∀ i < 7, i ≠ 3 →
    penalty * issue i * zpow (costCap i) ≤ reserveN i / (2^64 : ℚ) := by
  intro i hi
  interval_cases i <;> decide +kernel
theorem direct_ok : ∀ i < 7, i ≠ 3 →
    penalty * (rootN i / (2^64 : ℚ)) * geom (layer i) +
      reserveN i / (2^64 : ℚ) ≤ direct i ∧
    1 ≤ direct i ∧ direct i ≤ zpow (X i - (if i < 3 then 1 else 0)) * Sr (layer i) := by
  intro i hi
  interval_cases i <;> decide +kernel
theorem top_ok : ∀ i ∈ [3,7], penalty * (rootN i / (2^64 : ℚ)) + 1/2^64 ≤ direct i ∧
    direct i ≤ (if i = 3 then zpow (X 3) else kpow XK) := by decide +kernel
theorem key_room : kpow (keygen + 50) * direct 7 ≤ 2^16 := by decide +kernel

/-- HT rows include a single accepted reread. The three F rows include it
in FS+1 and charge another block on the failure path as in the cap. -/
def newTree (l : Nat) := if l = 0 then 512 * 1101 + 154 else Match2769.tree l
def newAcc : ℚ := ((2^201 * 1342575 * 271184 : Nat) : ℚ) / 2^256

def rows : List Nat :=
  [newTree 3, FS 16 + 1, FS 32 + 1, FS 64 + 1,
   newTree 0 + 1, newTree 1 + 1, newTree 2 + 1, opC,
   FS 16 + 1 + costCap 4, FS 32 + 1 + costCap 5, FS 64 + 1 + costCap 6,
   newTree 0 + costCap 0, newTree 1 + costCap 1, newTree 2 + costCap 2]
def z (i : Nat) : ℚ := if i = 7 then 1 else zpow (rows.getD i 0)
def zT (l : Nat) : ℚ := z (4+l)
def stage (l : Nat) := zT l * direct l
def failRate (i : Nat) := freshFail i + skip (layer i)
def failC (l : Nat) := z (11+l) * failRate l
def fStage (s : Nat) := z (1+s) * direct (4+s)
def fFail (s : Nat) := z (8+s) * failRate (4+s)
def avg (g : Nat → ℚ) := (325*g 0 + 138*g 1 + 5*g 2)/468
def success (g : ℚ) := stage 2 * stage 1 * stage 0 * g * zT 3
def failure (f : ℚ) := failC 2 + stage 2 * (failC 1 + stage 1 * (failC 0 + stage 0 * f))
def k (i : Nat) : ℚ := if i = 0 then 14376850584069635109613/10^18 else 19432015044006/10^18

/-- Lower bounds on the charged affine expression for every owner count.
Six more places keep the deduction at level 10 inside the rounded potential. -/
def floorA : ℚ := 13804671266367422951984068412/10^24
def floorB : ℚ := 18498184105446188115/10^24
def floorAt (x : ℚ) := floorA + floorB*x
def U : List Nat := [2033698370326197287, 2036275125258005994, 2038872290183137060, 2041490108561404647, 2044128827740215372, 2046788699032476189, 2049469977796383352, 2052172923517145657, 2054897799890696905, 2057644874909454287, 2060414420950181286, 2063206714864015572, 2066022038068724410, 2068860676643252127, 2071722921424626364, 2074609068107292039, 2077519417344944302, 2080454274854934101, 2083413951525322538, 2086398763524662723, 2089409032414590559, 2092445085265308661, 2095507254774050508, 2098595879386565589, 2101711301696550371, 2104793686456703901, 100000000000000]

def Uq (j : Nat) : ℚ := (U.getD j 0 : ℚ) / 10^14
theorem masses : ∀ s < 3, npos s * slot s * 468 = [325,138,5].getD s 0 * Z := by decide +kernel
theorem affine : success (avg fStage) ≤ k 0 ∧ failure (avg fFail) ≤ k 1 := by
  constructor <;> decide +kernel
theorem floors : ∀ s < 3, floorA ≤ success (fStage s) ∧ floorB ≤ failure (fFail s) := by
  intro s hs
  interval_cases s <;> constructor <;> decide +kernel

def banned (j : Nat) : ℚ := j * (6/Z3 : ℚ)
def stale (j : Nat) : ℚ := banned j * 6 / (Z1 * 512 : ℚ)
def atLevel (j : Nat) : ℚ :=
  let v := Uq (j+1)
  let lo := floorAt v
  signRate * ((1-newAcc)*Uq j + newAcc*(k 0 + k 1*v +
    banned j*(Uq j-lo) + stale j*max 0 (v-lo)))
theorem level : Uq 26 = 1 ∧ ∀ j < 26,
    floorAt (Uq (j+1)) ≤ Uq j ∧ atLevel j ≤ Uq j := by
  refine ⟨by decide +kernel, ?_⟩
  intro j hj
  interval_cases j <;> decide +kernel
theorem moment_lt : z 0 * direct 3 * signRate * Uq 0 < 2^16 := by decide +kernel
theorem signs : (∀ l < 4, 1 ≤ Sr l ∧ 1 ≤ zT l) ∧ (∀ j ≤ 26, 1 ≤ Uq j) ∧
    (∀ i < 2, 0 ≤ k i) ∧ (∀ i < 14, 1 ≤ z i) ∧ 0 ≤ signRate := by
  refine ⟨?_, ?_, by decide +kernel, ?_, by decide +kernel⟩
  all_goals intro i hi; interval_cases i <;> decide +kernel
end Next60
