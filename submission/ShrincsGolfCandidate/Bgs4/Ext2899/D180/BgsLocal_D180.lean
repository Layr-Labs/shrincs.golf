import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert1
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert2
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert3
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert4
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert6
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert7
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert8

/-!
# Exact local owner-tree coverage table (`9L5`, `c = [5,6,7,6,5,8]`, `E = 14`, `K = 2300`)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open scoped BigOperators

def exactNum : List Int := [2300, 4976472047, 656335128, 1013345195935269, 111527240093027, 4721316056594, 123111293424536002577, 11611177288865023889, 536170018825608485, 12300703086644708701718481, 1033999457516048613354497, 47847546282493353231651, 1115623888992519943671987968537, 85821025990280816136511912709, 3910684621463678280507041471, 95595375442658218324398807070284369, 6853899276632003345744840666584697, 306584403488450794311675019275759, 7892632515480570429151942521698759375177, 534376366897277187485207837289969546629, 23480300641317147742795658003752567415, 634846015772903919646479923279916766160296161, 40986388176435047009869945315665720047685257, 1771938881208759263491965366393817025626911, 50088856214441631608648270492286798382953946198937, 3106489659473682388195832390950369048388754087029, 132368848927079855474012798958766341174136566551]

theorem ieLocalSum_eq_exactNum (i : Nat) (hi : i < 27) :
    ieLocalSum (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 = exactNum.getD i 0 := by
  rw [ieLocalSum_eq_gSum _ _ (PAIRS_valid i hi).1, gSum_eq_specSum tbLit_valid, specSum_top_split]
  have hS : ∀ c0 c1, specSum (mkPQ tbLit) 4 2 (stepA (mkPQ tbLit) 1 c1 (stepA (mkPQ tbLit) 0 c0 tbLit.ones))
      (stepE (mkPQ tbLit) 1 c1 (stepE (mkPQ tbLit) 0 c0 tbLit.ones))
      (stepD 1 c1 (stepA (mkPQ tbLit) 0 c0 tbLit.ones) (stepD 0 c0 tbLit.ones 0)) (stepS c1 (stepS c0 1))
      (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 =
      (dfsL pqLit 3 2 (stepA pqLit 1 c1 (stepA pqLit 0 c0 tbLit.ones)) (stepE pqLit 1 c1 (stepE pqLit 0 c0 tbLit.ones))
        (stepD 1 c1 (stepA pqLit 0 c0 tbLit.ones) (stepD 0 c0 tbLit.ones 0)) (stepS c1 (stepS c0 1))).getD i 0 := by
    intro c0 c1; exact (dfsL_getD pqLit 3 2 rfl _ _ _ _ i hi).symm
  simp only [hS]
  rw [show bgsCap 0 + 1 = 6 from rfl, show bgsCap 1 + 1 = 7 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [slice_0_0, slice_0_1, slice_0_2, slice_0_3, slice_0_4, slice_0_5, slice_0_6, slice_1_0, slice_1_1, slice_1_2, slice_1_3, slice_1_4, slice_1_5, slice_1_6, slice_2_0, slice_2_1, slice_2_2, slice_2_3, slice_2_4, slice_2_5, slice_2_6, slice_3_0, slice_3_1, slice_3_2, slice_3_3, slice_3_4, slice_3_5, slice_3_6, slice_4_0, slice_4_1, slice_4_2, slice_4_3, slice_4_4, slice_4_5, slice_4_6, slice_5_0, slice_5_1, slice_5_2, slice_5_3, slice_5_4, slice_5_5, slice_5_6]
  interval_cases i <;> rfl

def SCALE_160 : Nat := 2 ^ 160

def fUb160 : Nat → Nat → Nat
  | 1, 1 => 635435494491696920958123840311427399850405454
  | 2, 1 => 19283047600521691571096236044113118056134122330
  | 2, 2 => 78839061741578675530105121620161108193482617043
  | 3, 1 => 55070876338790298569240613854188230889970669021
  | 3, 2 => 187891538873809427025075221856331708609865632932
  | 3, 3 => 246576132413363763896886739701475119942223978062
  | 4, 1 => 93836745893574505401865768673386143120315445705
  | 4, 2 => 274355072850392224766521274376105471104565889542
  | 4, 3 => 392736222036768315652030486779195843844257405007
  | 5, 1 => 131496880582820103032623770954052327790850157648
  | 5, 2 => 342663242021890148365112861143451685509656361395
  | 5, 3 => 491550988345282766125665557684256076160417596583
  | 6, 1 => 167268356686463896909978615781377456305982159873
  | 6, 2 => 398888376247150878733389721004550081370123707106
  | 6, 3 => 563471774437389640142959145082036184546859446962
  | 7, 1 => 201021883701677911085070483060800568229882860662
  | 7, 2 => 446792492254125814047655441339784043621907218705
  | 7, 3 => 619555048879123856645555280426129701663531662303
  | 8, 1 => 232776325089805883637787614651181815932030081075
  | 8, 2 => 488568949127374585421977515164063776245617801621
  | 8, 3 => 665493727127305160211195917479178195452582655385
  | 9, 1 => 262600648183490632101206912033273412153501841185
  | 9, 2 => 525567786308902949218199718750158688115046801493
  | 9, 3 => 704367843517785486675879359492393410702440664475
  | 10, 1 => 290588872697671918838670472462103727971265054395
  | 10, 2 => 558688165171717892580177345196426623616410856707
  | 10, 3 => 737984168828765237113136220991795975094798591959
  | _, _ => SCALE_160

private theorem exactNum_le_fUb160 (i : Nat) (hi : i < 27) :
    exactNum.getD i 0 * (SCALE_160 : Int) ≤
      (fUb160 (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 : Int) *
        ((BGS_NK : Int) ^ ((PAIRS.getD i (0, 0)).1 + 1) * 31 ^ ((PAIRS.getD i (0, 0)).1 - (PAIRS.getD i (0, 0)).2)) := by
  interval_cases i <;> decide +kernel

private theorem pairs_index (m v : Nat) (hm : 1 ≤ m) (hm10 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    ∃ i, i < 27 ∧ PAIRS.getD i (0, 0) = (m, v) := by
  refine ⟨if m = 1 then 0 else if m = 2 then v else 3 * (m - 3) + 2 + v, ?_, ?_⟩ <;>
    interval_cases m <;> interval_cases v <;> first | omega | decide

theorem ieLocalSum_div_le_fUb160 (m v : Nat)
    (hm : 1 ≤ m) (hm10 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    (ieLocalSum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v)) ≤
      (fUb160 m v : ℚ) / (SCALE_160 : ℚ) := by
  obtain ⟨i, hi, hpi⟩ := pairs_index m v hm hm10 hv hv3 hvm
  have he := ieLocalSum_eq_exactNum i hi
  have hb := exactNum_le_fUb160 i hi
  rw [hpi] at he hb
  simp only at he hb
  rw [he]
  have hden1 : (0 : ℚ) < (BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v) := by unfold BGS_NK; positivity
  have hden2 : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160; positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hq : ((exactNum.getD i 0 * (SCALE_160 : Int) : Int) : ℚ) ≤
      (((fUb160 m v : Int) * ((BGS_NK : Int) ^ (m + 1) * 31 ^ (m - v)) : Int) : ℚ) := by exact_mod_cast hb
  push_cast at hq ⊢
  linarith

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal
