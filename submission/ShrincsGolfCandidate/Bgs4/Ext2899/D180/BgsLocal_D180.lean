import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert1
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert2
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert3
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert4
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert6
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert7
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert8

/-!
# Exact local owner-tree coverage table for Wave C-PCW (`Bgs4_S1_H37_b0_2950`)

Exact inclusion–exclusion numerators `ieLocalSum m v` over the **PCW-kept** code (`BGS_NK = 5352`
of the `27567` codewords of `c = [3,4,5,6,7,7,8]`, `E = 16`) for all `1 ≤ v ≤ min(m, 3)`, `m ≤ 10`
(`m_cut = 10`), and the one-sided `2^160` fixed-point table `fUb160`.

Chain: `ieLocalSum = gSum` (grouping) `= specSum` (spread-bitset semantics) `= Σ` 20 DFS slices
(`BgsLocalCert1..8`, `decide +kernel`).
No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open scoped BigOperators

/-- Exact numerators, indexed like `PAIRS`. -/
def exactNum : List Int := [5352, 39568785732, 5512184664, 41016925320015916, 4231661431743258, 107823431008122, 25300413124476089344146, 2090230673122632269682, 56686892865669624462, 12671155417694554321842234520, 888106369486460979476105436, 23889203462112483521986042, 5707478705829155984410785491668242, 352206487009840639798320274676646, 9258945324003052212232499860428, 2412941520468750653152466986429274677696, 134444878953180179895812121303974681388, 3447414683389356785273431256087518870, 978100362493992290887604903025216944847205626, 50098072935009953418938132355516565206973422, 1254752018195271913454291629337382926667852, 384787308724121370258530979370475055866539541718040, 18360075758685308801887008168529338740537868976596, 450114822908490002497475360037390496834695343102, 148028769841955694983207529409506165580464370258996473282, 6647107346380705178850794774176512882910756743845895366, 159850383683261088410102246799238761793541751031575348]

theorem ieLocalSum_eq_exactNum (i : Nat) (hi : i < 27) :
    ieLocalSum (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 = exactNum.getD i 0 := by
  rw [ieLocalSum_eq_gSum _ _ (PAIRS_valid i hi).1, gSum_eq_specSum tbLit_valid, specSum_top_split]
  have hS : ∀ c0 c1, specSum (mkPQ tbLit) 5 2 (stepA (mkPQ tbLit) 1 c1 (stepA (mkPQ tbLit) 0 c0 tbLit.ones))
      (stepE (mkPQ tbLit) 1 c1 (stepE (mkPQ tbLit) 0 c0 tbLit.ones))
      (stepD 1 c1 (stepA (mkPQ tbLit) 0 c0 tbLit.ones) (stepD 0 c0 tbLit.ones 0)) (stepS c1 (stepS c0 1))
      (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 =
      (dfsL pqLit 4 2 (stepA pqLit 1 c1 (stepA pqLit 0 c0 tbLit.ones)) (stepE pqLit 1 c1 (stepE pqLit 0 c0 tbLit.ones))
        (stepD 1 c1 (stepA pqLit 0 c0 tbLit.ones) (stepD 0 c0 tbLit.ones 0)) (stepS c1 (stepS c0 1))).getD i 0 := by
    intro c0 c1; exact (dfsL_getD pqLit 4 2 rfl _ _ _ _ i hi).symm
  simp only [hS]
  rw [show bgsCap 0 + 1 = 4 from rfl, show bgsCap 1 + 1 = 5 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [slice_0_0, slice_0_1, slice_0_2, slice_0_3, slice_0_4, slice_1_0, slice_1_1, slice_1_2, slice_1_3, slice_1_4, slice_2_0, slice_2_1, slice_2_2, slice_2_3, slice_2_4, slice_3_0, slice_3_1, slice_3_2, slice_3_3, slice_3_4]
  interval_cases i <;> rfl

def SCALE_160 : Nat := 2 ^ 160

/-- One-sided `2^160` fixed-point upper bounds `f[m][v] ≤ fUb160 m v / 2^160`
    (`1 ≤ v ≤ min(m, 3)`, `m ≤ 10`; clamped to `2^160` elsewhere). -/
def fUb160 : Nat → Nat → Nat
  | 1, 1 => 273075791728494566181555462017242716677117441
  | 2, 1 => 5987743190835210553814251221689093215050553631
  | 2, 2 => 52550245639542214619672760298207947018440775277
  | 3, 1 => 18408435929158827550457542071946520097352864276
  | 3, 2 => 119647946966757358032123276401246247037742421955
  | 3, 3 => 192064913244323098876285388697413537562290220263
  | 4, 1 => 33676329240904898471806637800372248158766221404
  | 4, 2 => 175279812525011519386275296611736235188793076939
  | 4, 3 => 299475215419362337487454454035267840930410570298
  | 5, 1 => 50021498481481178545887167780212965450441296290
  | 5, 2 => 220874721107859570731643530331176808909834600235
  | 5, 3 => 374302948395414256222747030199966823921413507041
  | 6, 1 => 66823331769988906632355647575784934608136779017
  | 6, 2 => 259789578761757057474595178311057100977984897669
  | 6, 3 => 430255513273162055470396894549090453661828175579
  | 7, 1 => 83786484357628113050348238352538064434825377961
  | 7, 2 => 294111485945455790956415738222965228106578138817
  | 7, 3 => 475118342737026373081957462986719717672154741776
  | 8, 1 => 100728864230118395352936562625492426336663972889
  | 8, 2 => 325036465952856120887119582742990866854540643283
  | 8, 3 => 512872625195386876515890912038795208067324325586
  | 9, 1 => 117526175163238169611064860784229303081665174851
  | 9, 2 => 353287996080649525368197277585182724598222187262
  | 9, 3 => 545655173243369608998113352674896346805408668774
  | 10, 1 => 134092145260088329584637226606101734295454521722
  | 10, 2 => 379341581656866630912441090649761601100581162102
  | 10, 3 => 574714283303484036749017037940477148370814012317
  | _, _ => SCALE_160

private theorem exactNum_le_fUb160 (i : Nat) (hi : i < 27) :
    exactNum.getD i 0 * (SCALE_160 : Int) ≤
      (fUb160 (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 : Int) *
        ((BGS_NK : Int) ^ ((PAIRS.getD i (0, 0)).1 + 1) * 63 ^ ((PAIRS.getD i (0, 0)).1 - (PAIRS.getD i (0, 0)).2)) := by
  interval_cases i <;> decide +kernel

private theorem pairs_index (m v : Nat) (hm : 1 ≤ m) (hm8 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    ∃ i, i < 27 ∧ PAIRS.getD i (0, 0) = (m, v) := by
  refine ⟨if m = 1 then 0 else if m = 2 then v else 3 * (m - 3) + 2 + v, ?_, ?_⟩ <;>
    interval_cases m <;> interval_cases v <;> first | omega | decide

theorem ieLocalSum_div_le_fUb160 (m v : Nat)
    (hm : 1 ≤ m) (hm8 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    (ieLocalSum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 1) * (63 : ℚ) ^ (m - v)) ≤
      (fUb160 m v : ℚ) / (SCALE_160 : ℚ) := by
  obtain ⟨i, hi, hpi⟩ := pairs_index m v hm hm8 hv hv3 hvm
  have he := ieLocalSum_eq_exactNum i hi
  have hb := exactNum_le_fUb160 i hi
  rw [hpi] at he hb
  simp only at he hb
  rw [he]
  have hden1 : (0 : ℚ) < (BGS_NK : ℚ) ^ (m + 1) * (63 : ℚ) ^ (m - v) := by unfold BGS_NK; positivity
  have hden2 : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160; positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hq : ((exactNum.getD i 0 * (SCALE_160 : Int) : Int) : ℚ) ≤
      (((fUb160 m v : Int) * ((BGS_NK : Int) ^ (m + 1) * 63 ^ (m - v)) : Int) : ℚ) := by exact_mod_cast hb
  push_cast at hq ⊢
  linarith

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal.ieLocalSum_div_le_fUb160
