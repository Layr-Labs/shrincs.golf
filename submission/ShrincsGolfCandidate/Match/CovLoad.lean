import ShrincsGolfCandidate.Match.CodeWCovLoad
import ShrincsGolfCandidate.Match.NumSec
import ShrincsGolfCandidate.S2795.Closing

/-! # Load weights at 2,760 (`CovLoad.lean`)

The names of `CodeWCovLoad.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. The tables of 2,762 (`S2795.Sheet`, `S2795.Security.tableFacts`) and its firewall `S2795.Fire.gB` are no longer used. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Sheet
export ShrincsGolfCandidate.KeyW.Sheet (Z1 Z3 Z npos acc c q B Zm Zw Y ex1 ex2 ex_ok pe wy sh far last muLo muHi off D kap path shift Bs price half
  own slot LD s3 sm at2 Mt Mf Pu Hc Lc fr fire cdv expsum sheet_acc)

open ShrincsGolf in
/-- Sheet and scheme agree. Layer 0 has no counter search: its offers are those of the few-time tops (`mTop 4`, `mF`). -/
theorem sheet_params : Z = Z_POS ∧ LD = LIFETIME + EARLY_CAP ∧ Match2769.K_MSG = HMSG_K ∧ Match2769.Q2 = HMSG_Q2 ∧ Match2769.T_MSG = HMSG_T ∧ Match2769.KH = K_HIT_144 ∧
    ∀ l < 4, Match2769.N l = htN l ∧ Match2769.deep l = htDeep l ∧ Match2769.L l = htL l ∧ Match2769.w l = htW l ∧ Match2769.V l = htV l ∧ B l = htB l ∧
      Match2769.NX l = N_HTX l ∧ Match2769.NS l = N_SKIP l ∧ Match2769.CT l = htCarryT l ∧ htMaxCtr l = 1 ∧ (if l = 0 then Match2769.CR l + 100 = mTop 4 else Match2769.CR l + 100 = mTop (l - 1)) ∧
      Match2769.fs l = failStrong l ∧ Match2769.fw l = failWeak l := by decide +kernel
end ShrincsGolfCandidate.S2769.Sheet

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (ofQ Salt TableFacts ofQ_nat ofQ_mono ofQ_pow ofQ_mul ofQ_add twoTier_avg ofQ_pow_inv thE)
end ShrincsGolfCandidate.S2769.Security

namespace ShrincsGolfCandidate.S2769.Cen
export ShrincsGolfCandidate.KeyW.Cen (peak expsum_le binom_le cdv_le lst_ofFn lst sum_layer qtop qmul qone mC_ofQ qzero qsum qnat mL_ofQ qmono qadd
  acc_le mB_nonneg s3_eq mB get_ofFn avg_mono class_split mean_le gam pay hiB sm_eq gam_one qpow covR_nonneg covR_far covR covR_nil covR_le cross_le
  sum_le_one ndL cross_nonneg covT cross covR_zero sqD ndL_nil ndL_nonneg qle covT_sq fr_nums ld covDir_fr sqD_nonneg covT_nonneg mC mL mC_mono mC_add
  mC_mul mC_mul' mC_const mL_mono at1 at1_cons Law ev_const ev_mul ev_sum oth oth2 oth_eq oth2_comm max_le_centred_real ev_max_le_shift
  ev_max_le_centred_ofReal opened_mono coveredD_mono not_coveredD_empty coveredD_congr covDir_nonneg covDir_le_one covDir_mono covDir_empty Wds
  pathEquiv covDir_eq card_path pathCov_nonneg sq_mean split_path choice_lt tri two owner_succ owner_tri owner_two F5 five five_inj fiveEquiv share
  opn opn_card mem_opn ful mem_ful ful_card use use_card levels owner_lt covered_use covDir_le wy mt dg m2X ex_le pe_le Y_facts slot_facts slk slk_one
  peak_all load_gen load_le load_enn)
end ShrincsGolfCandidate.S2769.Cen

namespace ShrincsGolfCandidate.S2769.Cen
-- Steps of `Law`, as in the 2,790 proof.
export ShrincsGolfCandidate.S2795.Cen (Law.step Law.oth_le Law.add_oth Law.eq_load Law.ge_load Law.le_loads Law.step2 Law.two Law.second)
end ShrincsGolfCandidate.S2769.Cen
