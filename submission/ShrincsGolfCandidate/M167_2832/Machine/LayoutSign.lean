import ShrincsGolfCandidate.M167_2832.Machine.LayoutVerify

namespace ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Images ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! ### SG labels and function `CodeAt` slices -/
abbrev SG_PC_sg_start : BitVec 64 := 0x1000#64
abbrev SG_PC_sg_prep_hbuf : BitVec 64 := 0x1104#64
abbrev SG_PC_sg_trial_loop : BitVec 64 := 0x1134#64
abbrev SG_PC_sg_chk_tgt0 : BitVec 64 := 0x1180#64
abbrev SG_PC_sg_chk_memo : BitVec 64 := 0x1184#64
abbrev SG_PC_sg_rem0 : BitVec 64 := 0x120c#64
abbrev SG_PC_sg_rem_st : BitVec 64 := 0x1214#64
abbrev SG_PC_sg_chk_fl2 : BitVec 64 := 0x1268#64
abbrev SG_PC_sg_rej_inc : BitVec 64 := 0x129c#64
abbrev SG_PC_sg_trial_next : BitVec 64 := 0x12b4#64
abbrev SG_PC_sg_fail : BitVec 64 := 0x12bc#64
abbrev SG_PC_sg_success : BitVec 64 := 0x12c8#64
abbrev SG_PC_hout_node_c1 : BitVec 64 := 0x12d8#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x1308#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x133c#64
abbrev SG_PC_run_chain : BitVec 64 := 0x138c#64
abbrev SG_PC_rc_init_w0 : BitVec 64 := 0x13d4#64
abbrev SG_PC_rc_loop : BitVec 64 := 0x13e4#64
abbrev SG_PC_rc_done : BitVec 64 := 0x143c#64
abbrev SG_PC_ht_leaf : BitVec 64 := 0x1440#64
abbrev SG_PC_htl_zbuf : BitVec 64 := 0x1494#64
abbrev SG_PC_htl_chain_loop : BitVec 64 := 0x14c4#64
abbrev SG_PC_pis_starts : BitVec 64 := 0x162c#64
abbrev SG_PC_ht_pad_leaf : BitVec 64 := 0x1740#64
abbrev SG_PC_htpl_zbuf : BitVec 64 := 0x17bc#64
abbrev SG_PC_build_l3_heap : BitVec 64 := 0x1828#64
abbrev SG_PC_bl3_leaf_loop : BitVec 64 := 0x185c#64
abbrev SG_PC_bl3_pad : BitVec 64 := 0x1880#64
abbrev SG_PC_bl3_store_leaf : BitVec 64 := 0x1890#64
abbrev SG_PC_bl3_lvl_loop : BitVec 64 := 0x18b8#64
abbrev SG_PC_bl3_idx_loop : BitVec 64 := 0x18bc#64
abbrev SG_PC_bl3_done : BitVec 64 := 0x1970#64
abbrev SG_PC_divmod_144_nhtx : BitVec 64 := 0x1994#64
abbrev SG_PC_dm144_sub : BitVec 64 := 0x19d4#64
abbrev SG_PC_dm144_done : BitVec 64 := 0x19e8#64
abbrev SG_PC_divmod_128_64 : BitVec 64 := 0x19f8#64
abbrev SG_PC_dm128_loop : BitVec 64 := 0x1a08#64
abbrev SG_PC_dm128_skip : BitVec 64 := 0x1a28#64
abbrev SG_PC_unrank_cw : BitVec 64 := 0x1a40#64
abbrev SG_PC_ucw_i_loop : BitVec 64 := 0x1a68#64
abbrev SG_PC_ucw_lim_ok : BitVec 64 := 0x1a78#64
abbrev SG_PC_ucw_d_loop : BitVec 64 := 0x1a88#64
abbrev SG_PC_ucw_pick : BitVec 64 := 0x1aa4#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x1ac0#64
abbrev SG_PC_chm_fail : BitVec 64 := 0x1b58#64
abbrev SG_PC_decode_hmsg_fields : BitVec 64 := 0x1b60#64
abbrev SG_PC_dhf_lf_loop : BitVec 64 := 0x1c38#64
abbrev SG_PC_dhf_ow_loop : BitVec 64 := 0x1c88#64
abbrev SG_PC_dhf_rk2_loop : BitVec 64 := 0x1cdc#64
abbrev SG_PC_dhf_rk3_loop : BitVec 64 := 0x1cfc#64
abbrev SG_PC_build_dp0_only : BitVec 64 := 0x1d14#64
abbrev SG_PC_dp0_k_loop : BitVec 64 := 0x1d2c#64
abbrev SG_PC_dp0_maxs_ok : BitVec 64 := 0x1d40#64
abbrev SG_PC_dp0_s_loop : BitVec 64 := 0x1d60#64
abbrev SG_PC_build_cum_a : BitVec 64 := 0x1df0#64
abbrev SG_PC_bcuma_loop : BitVec 64 := 0x1e2c#64
abbrev SG_PC_unrank_wots_mitm : BitVec 64 := 0x1ea8#64
abbrev SG_PC_uwm_bsearch : BitVec 64 := 0x1f20#64
abbrev SG_PC_uwm_bs_lo : BitVec 64 := 0x1f50#64
abbrev SG_PC_uwm_bs_hi : BitVec 64 := 0x1f58#64
abbrev SG_PC_uwm_bs_done : BitVec 64 := 0x1f60#64
abbrev SG_PC_uwm_shape_b : BitVec 64 := 0x1fcc#64
abbrev SG_PC_uwm_sb_loop : BitVec 64 := 0x1ff0#64
abbrev SG_PC_uwm_sb_sub0 : BitVec 64 := 0x201c#64
abbrev SG_PC_uwm_sb_sub1 : BitVec 64 := 0x204c#64
abbrev SG_PC_uwm_sb_hit0 : BitVec 64 := 0x2074#64
abbrev SG_PC_uwm_sb_hit1 : BitVec 64 := 0x2088#64
abbrev SG_PC_uwm_have_split : BitVec 64 := 0x2098#64
abbrev SG_PC_uwm_L_i : BitVec 64 := 0x20b8#64
abbrev SG_PC_uwm_L_d : BitVec 64 := 0x20e8#64
abbrev SG_PC_uwm_L_pick_b : BitVec 64 := 0x2100#64
abbrev SG_PC_uwm_L_not_b : BitVec 64 := 0x2108#64
abbrev SG_PC_uwm_L_c1 : BitVec 64 := 0x2114#64
abbrev SG_PC_uwm_L_cmp : BitVec 64 := 0x2120#64
abbrev SG_PC_uwm_L_d_next : BitVec 64 := 0x2128#64
abbrev SG_PC_uwm_L_picked : BitVec 64 := 0x2138#64
abbrev SG_PC_uwm_R_i : BitVec 64 := 0x2160#64
abbrev SG_PC_uwm_R_d : BitVec 64 := 0x2190#64
abbrev SG_PC_uwm_R_pick_b : BitVec 64 := 0x21a8#64
abbrev SG_PC_uwm_R_not_b : BitVec 64 := 0x21b0#64
abbrev SG_PC_uwm_R_cmp : BitVec 64 := 0x21c8#64
abbrev SG_PC_uwm_R_d_next : BitVec 64 := 0x21d0#64
abbrev SG_PC_uwm_R_picked : BitVec 64 := 0x21e0#64
abbrev SG_PC_uwm_s1i_scan : BitVec 64 := 0x2208#64
abbrev SG_PC_uwm_s1i_loop : BitVec 64 := 0x2210#64
abbrev SG_PC_uwm_s1i_found : BitVec 64 := 0x222c#64
abbrev SG_PC_uwm_s1i_store : BitVec 64 := 0x2230#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x2270#64
abbrev SG_PC_slb_loop : BitVec 64 := 0x2274#64
abbrev SG_PC_muladd_limbs32 : BitVec 64 := 0x2288#64
abbrev SG_PC_mal_loop : BitVec 64 := 0x229c#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x22c4#64
abbrev SG_PC_bbo_chk11 : BitVec 64 := 0x2338#64
abbrev SG_PC_bbo_sh_ok : BitVec 64 := 0x2348#64
abbrev SG_PC_bbo_r11_p : BitVec 64 := 0x2358#64
abbrev SG_PC_bbo_r11_j : BitVec 64 := 0x23c0#64
abbrev SG_PC_bbo_r11_s1 : BitVec 64 := 0x23e0#64
abbrev SG_PC_bbo_r11_s_ok : BitVec 64 := 0x23e8#64
abbrev SG_PC_bbo_r11_full : BitVec 64 := 0x2458#64
abbrev SG_PC_bbo_r11_st : BitVec 64 := 0x2470#64
abbrev SG_PC_bbo_gl_leaves : BitVec 64 := 0x24ac#64
abbrev SG_PC_bbo_gl_loop : BitVec 64 := 0x24bc#64
abbrev SG_PC_bbo_climb_init : BitVec 64 := 0x252c#64
abbrev SG_PC_bbo_k_loop : BitVec 64 := 0x2530#64
abbrev SG_PC_bbo_sib_ok : BitVec 64 := 0x2564#64
abbrev SG_PC_bbo_j_loop : BitVec 64 := 0x2568#64
abbrev SG_PC_bbo_j_full : BitVec 64 := 0x2618#64
abbrev SG_PC_bbo_j_st : BitVec 64 := 0x262c#64
abbrev SG_PC_bbo_p_loop : BitVec 64 := 0x2658#64
abbrev SG_PC_bbo_p_c1 : BitVec 64 := 0x26b4#64
abbrev SG_PC_bbo_p_st : BitVec 64 := 0x26bc#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x2748#64
abbrev SG_PC_bs_r11_loop : BitVec 64 := 0x27b8#64
abbrev SG_PC_bs_r11_act_ok : BitVec 64 := 0x27d0#64
abbrev SG_PC_bs_mid_round : BitVec 64 := 0x27e8#64
abbrev SG_PC_bs_mid_ow : BitVec 64 := 0x2838#64
abbrev SG_PC_bs_mid_act_ok : BitVec 64 := 0x2850#64
abbrev SG_PC_bs_r0_loop : BitVec 64 := 0x28b8#64
abbrev SG_PC_bs_r0_act_ok : BitVec 64 := 0x28d0#64
abbrev SG_PC_bs_mk_lvl : BitVec 64 := 0x2900#64
abbrev SG_PC_bs_mk_p : BitVec 64 := 0x2938#64
abbrev SG_PC_ht_subtree : BitVec 64 := 0x2a10#64
abbrev SG_PC_hts_not_pre : BitVec 64 := 0x2a30#64
abbrev SG_PC_hts_leaf_call : BitVec 64 := 0x2a48#64
abbrev SG_PC_hts_pad : BitVec 64 := 0x2a64#64
abbrev SG_PC_hts_base_ret : BitVec 64 := 0x2a74#64
abbrev SG_PC_hts_rec : BitVec 64 := 0x2a80#64
abbrev SG_PC_hts_auth_l : BitVec 64 := 0x2b1c#64
abbrev SG_PC_hts_no_auth : BitVec 64 := 0x2b28#64
abbrev SG_PC_ht_leaf_skip : BitVec 64 := 0x2b70#64
abbrev SG_PC_hls_loop : BitVec 64 := 0x2ba8#64
abbrev SG_PC_unrank_chk : BitVec 64 := 0x2ca4#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x2d04#64
abbrev SG_PC_hs_layer_loop : BitVec 64 := 0x2d58#64
abbrev SG_PC_hs_auth0_leaf : BitVec 64 := 0x2dcc#64
abbrev SG_PC_hs_auth0_ready : BitVec 64 := 0x2de8#64
abbrev SG_PC_hs_grind_loop : BitVec 64 := 0x2e94#64
abbrev SG_PC_hs_grind_next : BitVec 64 := 0x2ee8#64
abbrev SG_PC_hs_grind_hit : BitVec 64 := 0x2ef8#64
abbrev SG_PC_hs_top_auth_l : BitVec 64 := 0x2f80#64
abbrev SG_PC_hs_copy_auth : BitVec 64 := 0x2f98#64
abbrev SG_PC_hs_ca_loop : BitVec 64 := 0x2fb4#64
abbrev SG_PC_hs_do_l3 : BitVec 64 := 0x2fe0#64
abbrev SG_PC_hs_l3_auth_loop : BitVec 64 := 0x3000#64
abbrev SG_PC_hs_split_chains : BitVec 64 := 0x3034#64
abbrev SG_PC_hs_sc_loop : BitVec 64 := 0x3088#64
abbrev SG_PC_hs_sc_skip : BitVec 64 := 0x30b0#64
abbrev SG_PC_hs_ret : BitVec 64 := 0x30c8#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x3104#64
abbrev SG_PC_ps_r0c_loop : BitVec 64 := 0x31bc#64
abbrev SG_PC_ps_b120_ge64 : BitVec 64 := 0x3200#64
abbrev SG_PC_ps_b120_ge128 : BitVec 64 := 0x3218#64
abbrev SG_PC_ps_b120_done : BitVec 64 := 0x3224#64
abbrev SG_PC_ps_r0m_loop : BitVec 64 := 0x3258#64
abbrev SG_PC_ps_r1_loop : BitVec 64 := 0x32b0#64
abbrev SG_PC_ps_zlimbs : BitVec 64 := 0x3354#64
abbrev SG_PC_ps_167_loop : BitVec 64 := 0x338c#64
abbrev SG_PC_ps_head_loop : BitVec 64 := 0x3430#64
abbrev SG_PC_cw_wsearch : BitVec 64 := 0x34b8#64
abbrev SG_PC_ps_store_limbs : BitVec 64 := 0x3460#64

def CODE_sg_start : List (BitVec 32) := [
  0x00000513#32, 0x5b4020ef#32, 0x00050437#32, 0x010004b7#32, 0x90048493#32, 0x0304b903#32, 0x000019b7#32, 0x38098993#32,
  0x04043503#32, 0x04843583#32, 0x00090613#32, 0x1cd000ef#32, 0x00c9b023#32, 0x00a9b823#32, 0x00b9bc23#32, 0x06043503#32,
  0x06843583#32, 0x00090613#32, 0x1b1000ef#32, 0x00c9b423#32, 0x02a9b023#32, 0x02b9b423#32, 0x00010537#32, 0x00b00593#32,
  0x02b00613#32, 0x18e00693#32, 0x4ad000ef#32, 0x00028537#32, 0x00b00593#32, 0x04200613#32, 0x20400693#32, 0x499000ef#32,
  0x571000ef#32, 0x00001537#32, 0x00200293#32, 0x00553023#32, 0x00003303#32, 0x00803383#32, 0x00653423#32, 0x00753823#32,
  0x03003303#32, 0x00653c23#32, 0x03803303#32, 0x02653023#32, 0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32,
  0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00063403#32, 0x00863483#32,
  0x02049493#32, 0x0204d493#32, 0x00000913#32, 0x040009b7#32, 0x00000a13#32, 0x00001ab7#32, 0x380a8a93#32, 0x000abb03#32,
  0x008abb83#32, 0x00001537#32, 0x00300293#32, 0x00553023#32, 0x03003303#32, 0x00653c23#32, 0x03803303#32, 0x02653023#32,
  0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32, 0x02053c23#32, 0x01240333#32, 0x008333b3#32, 0x007483b3#32,
  0x02039393#32, 0x0203d393#32, 0x00001537#32, 0x00653423#32, 0x00753823#32, 0x00000293#32, 0x04000593#32, 0x00001637#32,
  0x04060613#32, 0x00000073#32, 0x159000ef#32, 0x14050463#32, 0x00865293#32, 0x00029663#32, 0x13759e63#32, 0x0080006f#32,
  0x13659a63#32, 0x00665313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32, 0x00ce5e33#32, 0x001e7e13#32,
  0x100e1a63#32, 0x00961e93#32, 0x00deeeb3#32, 0x006ed313#32, 0x00331313#32, 0x000613b7#32, 0x00638333#32, 0x00033e03#32,
  0x01de5e33#32, 0x001e7e13#32, 0x0e0e1663#32, 0x00060c13#32, 0x00068c93#32, 0x01240333#32, 0x008333b3#32, 0x007483b3#32,
  0x02039393#32, 0x0203d393#32, 0x000012b7#32, 0x06028293#32, 0x0062b023#32, 0x0072b423#32, 0x008c5293#32, 0x00029863#32,
  0x020ab303#32, 0x028ab383#32, 0x00c0006f#32, 0x010ab303#32, 0x018ab383#32, 0x000012b7#32, 0x09028293#32, 0x0062b023#32,
  0x0072b423#32, 0x00058513#32, 0x139000ef#32, 0x51c010ef#32, 0x2d5010ef#32, 0x08054a63#32, 0x00300293#32, 0x02551663#32,
  0x006c5313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32, 0x00100e93#32, 0x018e9eb3#32, 0x01de6e33#32,
  0x01c33023#32, 0x0380006f#32, 0x00200293#32, 0x02551863#32, 0x009c1e93#32, 0x019eeeb3#32, 0x006ed313#32, 0x00331313#32,
  0x000613b7#32, 0x00638333#32, 0x00033e03#32, 0x00100f13#32, 0x01df1f33#32, 0x01ee6e33#32, 0x01c33023#32, 0x001a0a13#32,
  0x01900293#32, 0x0142ec63#32, 0x00190913#32, 0xe5396ce3#32, 0x00c0006f#32, 0x00190913#32, 0xe7396ee3#32, 0x00100293#32,
  0x00100513#32, 0x00000073#32, 0x63d010ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32
]
theorem codeAt_SG_sg_start : CodeAt signImage 0x1000#64 CODE_sg_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 182 = CODE_sg_start := by decide +kernel
  exact h ▸ List.take_prefix 182 (signImage.code.drop 0)
theorem codeAt_SG_hout_node_c1 : CodeAt signImage 0x12d8#64 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 182).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (signImage.code.drop 182)
theorem codeAt_SG_hout_nodem : CodeAt signImage 0x1308#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 194).take 13 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 194)
theorem codeAt_SG_hash_merge_m : CodeAt signImage 0x133c#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 207).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (signImage.code.drop 207)
theorem codeAt_SG_run_chain : CodeAt signImage 0x138c#64 CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 227).take 45 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 45 (signImage.code.drop 227)
theorem codeAt_SG_ht_leaf : CodeAt signImage 0x1440#64 CODE_ht_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 272).take 123 = CODE_ht_leaf := by decide +kernel
  exact h ▸ List.take_prefix 123 (signImage.code.drop 272)
theorem codeAt_SG_pis_starts : CodeAt signImage 0x162c#64 CODE_pis_starts := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 395).take 69 = CODE_pis_starts := by decide +kernel
  exact h ▸ List.take_prefix 69 (signImage.code.drop 395)
theorem codeAt_SG_ht_pad_leaf : CodeAt signImage 0x1740#64 CODE_ht_pad_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 464).take 58 = CODE_ht_pad_leaf := by decide +kernel
  exact h ▸ List.take_prefix 58 (signImage.code.drop 464)
theorem codeAt_SG_build_l3_heap : CodeAt signImage 0x1828#64 CODE_build_l3_heap := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 522).take 91 = CODE_build_l3_heap := by decide +kernel
  exact h ▸ List.take_prefix 91 (signImage.code.drop 522)
theorem codeAt_SG_divmod_144_nhtx : CodeAt signImage 0x1994#64 CODE_divmod_144_nhtx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 613).take 25 = CODE_divmod_144_nhtx := by decide +kernel
  exact h ▸ List.take_prefix 25 (signImage.code.drop 613)
theorem codeAt_SG_divmod_128_64 : CodeAt signImage 0x19f8#64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 638).take 18 = CODE_divmod_128_64 := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 638)
theorem codeAt_SG_unrank_cw : CodeAt signImage 0x1a40#64 CODE_unrank_cw := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 656).take 32 = CODE_unrank_cw := by decide +kernel
  exact h ▸ List.take_prefix 32 (signImage.code.drop 656)
theorem codeAt_SG_check_hmsg : CodeAt signImage 0x1ac0#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 688).take 40 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 40 (signImage.code.drop 688)
theorem codeAt_SG_decode_hmsg_fields : CodeAt signImage 0x1b60#64 CODE_decode_hmsg_fields := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 728).take 109 = CODE_decode_hmsg_fields := by decide +kernel
  exact h ▸ List.take_prefix 109 (signImage.code.drop 728)
theorem codeAt_SG_build_dp0_only : CodeAt signImage 0x1d14#64 CODE_build_dp0_only := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 837).take 55 = CODE_build_dp0_only := by decide +kernel
  exact h ▸ List.take_prefix 55 (signImage.code.drop 837)
def CODE_SG_build_cum_a : List (BitVec 32) := [
  0x0d90106f#32, 0x00053023#32, 0x00053423#32, 0x00000593#32, 0x00000613#32, 0x000266b7#32, 0x20068693#32, 0x00024737#32,
  0x0b870713#32, 0x000277b7#32, 0xe9078793#32, 0x00025837#32, 0xd4880813#32, 0x19300893#32, 0x00b00f93#32, 0x0006b283#32,
  0x0007b303#32, 0x00083383#32, 0x03f383b3#32, 0x00730e33#32, 0x03c28eb3#32, 0x03c2bf33#32, 0x01d585b3#32, 0x01d5beb3#32,
  0x01e60633#32, 0x01d60633#32, 0x00b53823#32, 0x00c53c23#32, 0x00073283#32, 0x03f282b3#32, 0x02628eb3#32, 0x0262bf33#32,
  0x01d585b3#32, 0x01d5beb3#32, 0x01e60633#32, 0x01d60633#32, 0x02b53023#32, 0x02c53423#32, 0x02050513#32, 0x00868693#32,
  0x00870713#32, 0xff878793#32, 0xff880813#32, 0xfff88893#32, 0xf80896e3#32, 0x00008067#32
]
theorem codeAt_SG_build_cum_a : CodeAt signImage 0x1df0#64 CODE_SG_build_cum_a := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 892).take 46 = CODE_SG_build_cum_a := by decide +kernel
  exact h ▸ List.take_prefix 46 (signImage.code.drop 892)
def CODE_SG_unrank_wots_mitm : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00fff2b7#32, 0x70028293#32,
  0x00751313#32, 0x006282b3#32, 0x0182b403#32, 0x0202b483#32, 0x0282b903#32, 0x0602b983#32, 0x0682ba03#32, 0x41440ab3#32,
  0xffe48b13#32, 0x00200313#32, 0x0a650e63#32, 0x0d50106f#32, 0x32600313#32, 0x000403b7#32, 0x40530e33#32, 0x00100e93#32,
  0x03de0c63#32, 0x00628e33#32, 0x001e5e13#32, 0x004e1e93#32, 0x01d38eb3#32, 0x000ebf03#32, 0x008ebf83#32, 0x01f66a63#32,
  0x01f61463#32, 0x01e5e663#32, 0x000e0293#32, 0xfcdff06f#32, 0x000e0313#32, 0xfc5ff06f#32, 0x0012db93#32, 0x0012fc13#32,
  0x00429e93#32, 0x01d38eb3#32, 0x000ebf03#32, 0x008ebf83#32, 0x01e5be33#32, 0x41e58533#32, 0x41f605b3#32, 0x41c585b3#32,
  0x417902b3#32, 0x00026337#32, 0x20030313#32, 0x00329393#32, 0x00730333#32, 0x00033603#32, 0x0e0c1c63#32, 0x416282b3#32,
  0x00329293#32, 0x00024337#32, 0x20030313#32, 0x00530333#32, 0x00033383#32, 0x00b00e13#32, 0x03c383b3#32, 0x00760633#32,
  0x0d00006f#32, 0x00000b93#32, 0x0003a2b7#32, 0x20028293#32, 0x00038337#32, 0x00030313#32, 0x0003f3b7#32, 0x22038393#32,
  0x0003de37#32, 0x020e0e13#32, 0x0002b683#32, 0x0003b703#32, 0x000e3783#32, 0x00b00813#32, 0x030787b3#32, 0x00f707b3#32,
  0x02f68833#32, 0x02f6b8b3#32, 0x07166263#32, 0x01161463#32, 0x0505ee63#32, 0x0105beb3#32, 0x410585b3#32, 0x41160633#32,
  0x41d60633#32, 0x00033683#32, 0x00900813#32, 0x030686b3#32, 0x02e68833#32, 0x02e6b8b3#32, 0x05166463#32, 0x01161463#32,
  0x0505e063#32, 0x0105beb3#32, 0x410585b3#32, 0x41160633#32, 0x41d60633#32, 0x001b8b93#32, 0x00828293#32, 0x00830313#32,
  0xff838393#32, 0xff8e0e13#32, 0xf81ff06f#32, 0x00000c13#32, 0x00058513#32, 0x00060593#32, 0x00078613#32, 0x0140006f#32,
  0x00100c13#32, 0x00058513#32, 0x00060593#32, 0x00070613#32, 0x961ff0ef#32, 0x00050c93#32, 0x00060d13#32, 0x000b8513#32,
  0x000c0593#32, 0x00000613#32, 0x00001db7#32, 0x260d8d93#32, 0x0710106f#32, 0xfff68693#32, 0x00d69293#32, 0x005982b3#32,
  0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x000023b7#32, 0x40728333#32, 0x003b1393#32, 0x40730333#32, 0x00000713#32,
  0x03671063#32, 0x02058e63#32, 0x0002be03#32, 0x01cce663#32, 0x41cc8cb3#32, 0x02c0006f#32, 0x00000593#32, 0x0340006f#32,
  0x00059663#32, 0x0002be03#32, 0x0100006f#32, 0x00068a63#32, 0x00033e03#32, 0x02de0e33#32, 0x01ccec63#32, 0x41cc8cb3#32,
  0x00170713#32, 0xff828293#32, 0xff830313#32, 0xfb5ff06f#32, 0x00361e93#32, 0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32,
  0x00160613#32, 0xf74666e3#32, 0x41790533#32, 0x0e10106f#32, 0x418285b3#32, 0x00000613#32, 0x40ca86b3#32, 0xfff68693#32,
  0x00d69293#32, 0x005982b3#32, 0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x000023b7#32, 0x40728333#32, 0x003b1393#32,
  0x40730333#32, 0x00000713#32, 0x03671063#32, 0x02058e63#32, 0x0002be03#32, 0x01cd6663#32, 0x41cd0d33#32, 0x02c0006f#32,
  0x00000593#32, 0x0340006f#32, 0x0002be03#32, 0x00058a63#32, 0x00068863#32, 0x00033e83#32, 0x02de8eb3#32, 0x01de0e33#32,
  0x01cd6c63#32, 0x41cd0d33#32, 0x00170713#32, 0xff828293#32, 0xff830313#32, 0xfb5ff06f#32, 0x00ca0eb3#32, 0x003e9e93#32,
  0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32, 0x00160613#32, 0xf75664e3#32, 0x01600293#32, 0x00540463#32, 0x0a0db423#32,
  0x1690106f#32, 0x00000313#32, 0x00329393#32, 0x007d83b3#32, 0x0003be03#32, 0x016e0863#32, 0x00128293#32, 0xfe82e6e3#32,
  0x0080006f#32, 0x00028313#32, 0x0a6db823#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32,
  0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32,
  0x07010113#32, 0x00008067#32
]
theorem codeAt_SG_unrank_wots_mitm : CodeAt signImage 0x1ea8#64 CODE_SG_unrank_wots_mitm := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 938).take 242 = CODE_SG_unrank_wots_mitm := by decide +kernel
  exact h ▸ List.take_prefix 242 (signImage.code.drop 938)
def CODE_store_le_bytes : List (BitVec 32) := [
  0x00c502b3#32, 0x00b50023#32, 0x0085d593#32, 0x00150513#32, 0xfe556ae3#32, 0x00008067#32
]
theorem codeAt_SG_store_le_bytes : CodeAt signImage 0x2270#64 CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1180).take 6 = CODE_store_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 6 (signImage.code.drop 1180)
def CODE_muladd_limbs32 : List (BitVec 32) := [
  0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x96030313#32, 0x00058393#32, 0x0002be03#32, 0x02ae0e33#32, 0x007e0e33#32,
  0x020e1e93#32, 0x020ede93#32, 0x01d2b023#32, 0x020e5393#32, 0x00828293#32, 0xfe62e0e3#32, 0x00008067#32
]
theorem codeAt_SG_muladd_limbs32 : CodeAt signImage 0x2288#64 CODE_muladd_limbs32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1186).take 15 = CODE_muladd_limbs32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 1186)
def CODE_bgs_build_owner : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00050413#32, 0x00058493#32,
  0x00060913#32, 0x00068993#32, 0x06e13423#32, 0x000012b7#32, 0x0e028293#32, 0x0002b303#32, 0x03049393#32, 0x00736a33#32,
  0x00100293#32, 0x00400a93#32, 0x00041663#32, 0x00000293#32, 0x0140006f#32, 0x00b00313#32, 0x00641663#32, 0x00200293#32,
  0x00200a93#32, 0x06513823#32, 0x00b00313#32, 0x14641e63#32, 0x00000b13#32, 0x000012b7#32, 0x0000b337#32, 0x10130313#32,
  0x010b1393#32, 0x00736333#32, 0x0062b023#32, 0x0142b423#32, 0x01003383#32, 0x01803e03#32, 0x0072b823#32, 0x01c2bc23#32,
  0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x04060613#32, 0x00000073#32, 0x01063283#32, 0x01863303#32, 0x06513c23#32, 0x08613023#32, 0x00000b93#32, 0x001b1c13#32,
  0x017c0c33#32, 0x000b9c63#32, 0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x00c0006f#32, 0x07813503#32,
  0x08013583#32, 0x00000613#32, 0x2000bcb7#32, 0x300c8c93#32, 0x010c1293#32, 0x005cecb3#32, 0x053c1e63#32, 0x000012b7#32,
  0x24028293#32, 0x0102bd03#32, 0x01300313#32, 0x41a30db3#32, 0x000c8693#32, 0x000a0713#32, 0x00000793#32, 0x000d8813#32,
  0x00100893#32, 0xf65fe0ef#32, 0x000022b7#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x000c8693#32, 0x000a0713#32,
  0x000d8793#32, 0x000d0813#32, 0x00100893#32, 0xf3dfe0ef#32, 0x01c0006f#32, 0x000c8693#32, 0x000a0713#32, 0x00000793#32,
  0x01300813#32, 0x00100893#32, 0xf21fe0ef#32, 0x0005c2b7#32, 0x20028293#32, 0x005c1313#32, 0x006282b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x001b8b93#32, 0x00200293#32, 0xf25be6e3#32, 0x001b0b13#32, 0x00200293#32, 0xea5b6ce3#32,
  0x00400b13#32, 0x0840006f#32, 0x00f4fb93#32, 0x004b9b93#32, 0x00000c13#32, 0x01000c93#32, 0x018b82b3#32, 0x00629293#32,
  0x005902b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x40000513#32,
  0x00c41293#32, 0x00556533#32, 0x010c1293#32, 0x00556533#32, 0x000a0593#32, 0xe45fe0ef#32, 0x08700693#32, 0xdd9fe0ef#32,
  0x0005c2b7#32, 0x20028293#32, 0x005c1313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001c0c13#32,
  0xf99c6ce3#32, 0x01000b13#32, 0x00000b93#32, 0x417a8c33#32, 0xfffc0c13#32, 0x07013283#32, 0x00329293#32, 0x01000337#32,
  0x94030313#32, 0x005302b3#32, 0x018282b3#32, 0x0002cc83#32, 0xfff00d13#32, 0x0009c663#32, 0x0179dd33#32, 0x001d4d13#32,
  0x00000d93#32, 0x0005c2b7#32, 0x20028293#32, 0x005d9313#32, 0x006282b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0x30000693#32, 0x00c41293#32, 0x0056e6b3#32, 0x010d9293#32, 0x0056e6b3#32, 0x01cc1293#32, 0x0056e6b3#32, 0x07ad9c63#32,
  0x06d13c23#32, 0x000012b7#32, 0x24028293#32, 0x003c1313#32, 0x006282b3#32, 0x0002b383#32, 0x08713023#32, 0x407c8833#32,
  0x09013423#32, 0x000a0713#32, 0x00000793#32, 0x00000893#32, 0xdb9fe0ef#32, 0x00241293#32, 0x00828293#32, 0x018282b3#32,
  0x00529293#32, 0x00002337#32, 0x005302b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x07813683#32, 0x000a0713#32,
  0x08813783#32, 0x08013803#32, 0x00000893#32, 0xd7dfe0ef#32, 0x0180006f#32, 0x000a0713#32, 0x00000793#32, 0x000c8813#32,
  0x00000893#32, 0xd65fe0ef#32, 0x0005c2b7#32, 0x40028293#32, 0x005d9313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x001d8d93#32, 0xf16deee3#32, 0x001b5b13#32, 0x7310006f#32, 0x0005c2b7#32, 0x40028293#32, 0x006d9313#32,
  0x006282b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x50000513#32,
  0x00c41293#32, 0x00556533#32, 0x010d9293#32, 0x00556533#32, 0x01cc1293#32, 0x00556533#32, 0x000a0593#32, 0xc9dfe0ef#32,
  0x018462b3#32, 0x00029663#32, 0x781000ef#32, 0x00c0006f#32, 0x08700693#32, 0xc21fe0ef#32, 0x0005c2b7#32, 0x20028293#32,
  0x005d9313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001d8d93#32, 0xf76deee3#32, 0x001b8b93#32,
  0xe55be6e3#32, 0x0005c2b7#32, 0x20028293#32, 0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x06813e83#32, 0x006eb023#32,
  0x007eb423#32, 0x01ceb823#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x09010113#32,
  0x00008067#32
]
theorem codeAt_SG_bgs_build_owner : CodeAt signImage 0x22c4#64 CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1201).take 289 = CODE_bgs_build_owner := by decide +kernel
  exact h ▸ List.take_prefix 289 (signImage.code.drop 1201)
def CODE_bgs_sign : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x000a0437#32, 0x000a44b7#32, 0x00200513#32, 0x000012b7#32, 0x1e028293#32,
  0x0582b583#32, 0x00001637#32, 0x24060613#32, 0x525000ef#32, 0x000012b7#32, 0x18028293#32, 0x0582b903#32, 0x000012b7#32,
  0x12028293#32, 0x0582b983#32, 0x00000a13#32, 0x10000a93#32, 0x00b00513#32, 0x000a0593#32, 0x00000613#32, 0xfff00693#32,
  0x012a1463#32, 0x00098693#32, 0x006a1713#32, 0x00e40733#32, 0xaedff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x00a00b13#32,
  0x00100513#32, 0x000012b7#32, 0x1e028293#32, 0x003b1313#32, 0x006282b3#32, 0x0002b583#32, 0x00001637#32, 0x24060613#32,
  0x4b1000ef#32, 0x003b1313#32, 0x000012b7#32, 0x18028293#32, 0x006282b3#32, 0x0002b903#32, 0x000012b7#32, 0x12028293#32,
  0x006282b3#32, 0x0002b983#32, 0x00000a13#32, 0x10000a93#32, 0x000b0513#32, 0x000a0593#32, 0x00040613#32, 0xfff00693#32,
  0x012a1463#32, 0x00098693#32, 0x006a1713#32, 0x00e48733#32, 0xa6dff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x00040293#32,
  0x00048413#32, 0x00028493#32, 0xfffb0b13#32, 0xf60b1ae3#32, 0x00000513#32, 0x000012b7#32, 0x1e028293#32, 0x0002b583#32,
  0x00001637#32, 0x24060613#32, 0x429000ef#32, 0x000012b7#32, 0x11028293#32, 0x0002b903#32, 0x000012b7#32, 0x12028293#32,
  0x0002b983#32, 0x00000a13#32, 0x01000a93#32, 0x0005cbb7#32, 0x00000513#32, 0x000a0593#32, 0x00040613#32, 0xfff00693#32,
  0x012a1463#32, 0x00098693#32, 0x005a1713#32, 0x00eb8733#32, 0x9edff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x000012b7#32,
  0x0e028293#32, 0x0002bc03#32, 0x00000a13#32, 0x01000a93#32, 0x00003b37#32, 0x0a0b0b13#32, 0x014952b3#32, 0x0012c293#32,
  0x00529293#32, 0x005b82b3#32, 0x005a1313#32, 0x006b0333#32, 0x0002b383#32, 0x0082be03#32, 0x0102be83#32, 0x00733023#32,
  0x01c33423#32, 0x01d33823#32, 0x001ada93#32, 0x00000993#32, 0x00699293#32, 0x005b82b3#32, 0x0002b603#32, 0x0082b683#32,
  0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x60000513#32, 0x01099293#32, 0x00556533#32, 0x01ca1293#32,
  0x00556533#32, 0x000c0593#32, 0x9cdfe0ef#32, 0x4b9000ef#32, 0x00599293#32, 0x005b82b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x00198993#32, 0xfb59e4e3#32, 0x001a0a13#32, 0x00300293#32, 0xf65a62e3#32, 0x00395293#32, 0x0012c293#32,
  0x00529293#32, 0x005b82b3#32, 0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x066b3023#32, 0x067b3423#32, 0x07cb3823#32,
  0x000bb503#32, 0x008bb583#32, 0x010bb603#32, 0x020bb683#32, 0x028bb703#32, 0x030bb783#32, 0x00013083#32, 0x00813403#32,
  0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32,
  0x05010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_sign : CodeAt signImage 0x2748#64 CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1490).take 178 = CODE_bgs_sign := by decide +kernel
  exact h ▸ List.take_prefix 178 (signImage.code.drop 1490)
def CODE_ht_subtree : List (BitVec 32) := [
  0x06051863#32, 0x01759e63#32, 0x000012b7#32, 0x36028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x00008067#32,
  0xff010113#32, 0x00113023#32, 0x0385f663#32, 0x00000693#32, 0x01659463#32, 0x00100693#32, 0x00058613#32, 0x000a0513#32,
  0x000a8593#32, 0x000c8713#32, 0x000d0793#32, 0x9e5fe0ef#32, 0x0140006f#32, 0x00058613#32, 0x000a0513#32, 0x000a8593#32,
  0xcd1fe0ef#32, 0x00013083#32, 0x01010113#32, 0x00008067#32, 0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32,
  0x01213c23#32, 0x00050413#32, 0x00058493#32, 0xfff40513#32, 0x00100293#32, 0x00a29933#32, 0x00048593#32, 0xf65ff0ef#32,
  0x02a13023#32, 0x02b13423#32, 0x02c13823#32, 0xfff40513#32, 0x012485b3#32, 0xf4dff0ef#32, 0x00050793#32, 0x00058813#32,
  0x00060893#32, 0x02013603#32, 0x02813683#32, 0x03013703#32, 0x049b6463#32, 0x00191293#32, 0x005482b3#32, 0x025b7e63#32,
  0xfff40313#32, 0x00531313#32, 0x0005c3b7#32, 0x60038393#32, 0x00638333#32, 0x012482b3#32, 0x005b7a63#32, 0x00f33023#32,
  0x01033423#32, 0x01133823#32, 0x0100006f#32, 0x00c33023#32, 0x00d33423#32, 0x00e33823#32, 0x20000513#32, 0x00ca1293#32,
  0x00556533#32, 0x0084d2b3#32, 0x01029293#32, 0x00556533#32, 0xfff40293#32, 0x01c29293#32, 0x00556533#32, 0x000a8593#32,
  0xfecfe0ef#32, 0x369000ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_ht_subtree : CodeAt signImage 0x2a10#64 CODE_ht_subtree := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1668).take 88 = CODE_ht_subtree := by decide +kernel
  exact h ▸ List.take_prefix 88 (signImage.code.drop 1668)
def CODE_ht_leaf_skip : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x03513823#32, 0x00050413#32, 0x00300513#32, 0x00000593#32, 0x00040613#32,
  0x01600693#32, 0x0005d737#32, 0x80070713#32, 0x00500793#32, 0xa8dfe0ef#32, 0x00000a93#32, 0x0005d2b7#32, 0x80028293#32,
  0x005a9313#32, 0x006282b3#32, 0x0002b503#32, 0x0082b583#32, 0x00000613#32, 0x000036b7#32, 0x01041293#32, 0x0056e6b3#32,
  0x01ca9293#32, 0x0056e6b3#32, 0x00000713#32, 0x00000793#32, 0x000012b7#32, 0x26028293#32, 0x003a9313#32, 0x006282b3#32,
  0x0002b383#32, 0x02a00e13#32, 0x407e0833#32, 0x00100893#32, 0xf8cfe0ef#32, 0x0005d2b7#32, 0x80028293#32, 0x005a9313#32,
  0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001a8a93#32, 0x01600293#32, 0xf85ae0e3#32, 0x00013083#32,
  0x00813403#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32
]
theorem codeAt_SG_ht_leaf_skip : CodeAt signImage 0x2b70#64 CODE_ht_leaf_skip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1756).take 77 = CODE_ht_leaf_skip := by decide +kernel
  exact h ▸ List.take_prefix 77 (signImage.code.drop 1756)
def CODE_unrank_chk : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x9fcff0ef#32, 0x00013083#32, 0x01010113#32, 0x000012b7#32, 0x26028293#32, 0x00000313#32,
  0x00000393#32, 0x0002be03#32, 0x01ae6463#32, 0x00138393#32, 0x00828293#32, 0x00130313#32, 0xff9366e3#32, 0x00300e13#32,
  0x007e7e63#32, 0x0a813e83#32, 0x000e8863#32, 0xfffe8e93#32, 0x0bd13423#32, 0xfd408067#32, 0xfdc08067#32, 0x00008067#32
]
theorem codeAt_SG_unrank_chk : CodeAt signImage 0x2ca4#64 CODE_unrank_chk := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1833).take 24 = CODE_unrank_chk := by decide +kernel
  exact h ▸ List.take_prefix 24 (signImage.code.drop 1833)
def CODE_ht_sign : List (BitVec 32) := [
  0xf4010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x06a13423#32, 0x06b13823#32,
  0x06c13c23#32, 0x08d13023#32, 0x08e13423#32, 0x08f13823#32, 0x00000a13#32, 0x00fff2b7#32, 0x70028293#32, 0x007a1313#32,
  0x00628db3#32, 0x000012b7#32, 0x0e028293#32, 0x0002b303#32, 0x000db383#32, 0x010dbe03#32, 0x01c383b3#32, 0x00735ab3#32,
  0x003a1393#32, 0x007282b3#32, 0x0082bb03#32, 0x001b4b93#32, 0x008dbc03#32, 0x018dbc83#32, 0x020dbd03#32, 0xfffd0d13#32,
  0x00300293#32, 0x025a1263#32, 0x200b8293#32, 0x00529293#32, 0x00050337#32, 0x005302b3#32, 0x0002b503#32, 0x0082b583#32,
  0x0102b603#32, 0x0200006f#32, 0x000a0513#32, 0x000a8593#32, 0x000b8613#32, 0x00000693#32, 0x000c8713#32, 0x000d0793#32,
  0xe5cfe0ef#32, 0x000012b7#32, 0x36028293#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x030db603#32, 0xbf9fe0ef#32,
  0x000012b7#32, 0x0a028293#32, 0x004a1313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00060413#32, 0x06813303#32,
  0x07013383#32, 0x07813e03#32, 0x08013e83#32, 0x08813f03#32, 0x09013f83#32, 0x00001537#32, 0x01553423#32, 0x00653823#32,
  0x00753c23#32, 0x03d53023#32, 0x03e53423#32, 0x02053823#32, 0x02053c23#32, 0x00400493#32, 0x008a1293#32, 0x0054e4b3#32,
  0x00cb1293#32, 0x0054e4b3#32, 0x030e1293#32, 0x0054e4b3#32, 0x031f9293#32, 0x0054e4b3#32, 0x00000913#32, 0x038db983#32,
  0x040db283#32, 0x08513c23#32, 0x00d00293#32, 0x0a513423#32, 0x01891313#32, 0x0064e333#32, 0x00001537#32, 0x00653023#32,
  0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00063503#32, 0x00863583#32, 0x01063603#32,
  0x048db683#32, 0x050db703#32, 0x058db783#32, 0xac5fe0ef#32, 0x09813283#32, 0x00557863#32, 0x030db303#32, 0x026573b3#32,
  0x00838a63#32, 0x00190913#32, 0xfb3964e3#32, 0x000a0513#32, 0x1d40006f#32, 0x000012b7#32, 0x07028293#32, 0x003a1313#32,
  0x006282b3#32, 0x0122b023#32, 0x000a0513#32, 0xd95ff0ef#32, 0x00300293#32, 0x0c5a0463#32, 0x000db403#32, 0xfff40493#32,
  0x00100293#32, 0x00929933#32, 0x00048513#32, 0x00000593#32, 0xaddff0ef#32, 0x06a13423#32, 0x06b13823#32, 0x06c13c23#32,
  0x00048513#32, 0x00090593#32, 0xac5ff0ef#32, 0x08a13023#32, 0x08b13423#32, 0x08c13823#32, 0x00549293#32, 0x0005c337#32,
  0x60030313#32, 0x005302b3#32, 0x012b7a63#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x01c0006f#32, 0x06813383#32,
  0x07013e03#32, 0x07813e83#32, 0x0072b023#32, 0x01c2b423#32, 0x01d2b823#32, 0x078db283#32, 0x00529293#32, 0x00002337#32,
  0x005302b3#32, 0x0005c337#32, 0x62030313#32, 0x00100393#32, 0x00033e03#32, 0x00833e83#32, 0x01033f03#32, 0x01c2b023#32,
  0x01d2b423#32, 0x01e2b823#32, 0x02028293#32, 0x02030313#32, 0x00138393#32, 0xfc83eee3#32, 0x0580006f#32, 0x000b0513#32,
  0xb8dff0ef#32, 0x200b0293#32, 0x0012d293#32, 0x00003337#32, 0x46030313#32, 0x000503b7#32, 0x00700e13#32, 0x0012ce93#32,
  0x005e9e93#32, 0x01d38eb3#32, 0x000eb503#32, 0x008eb583#32, 0x010eb603#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32,
  0x0012d293#32, 0x02030313#32, 0xfffe0e13#32, 0xfc0e18e3#32, 0x3b10006f#32, 0x26028293#32, 0x0b02b303#32, 0x00531393#32,
  0x0005de37#32, 0x800e0e13#32, 0x007e03b3#32, 0x001a0e93#32, 0x005e9e93#32, 0x00002f37#32, 0x01df0eb3#32, 0x0003b503#32,
  0x0083b583#32, 0x0103b603#32, 0x00aeb023#32, 0x00beb423#32, 0x00ceb823#32, 0x070dbe83#32, 0x005e9e93#32, 0x01df0eb3#32,
  0x00000393#32, 0x02638463#32, 0x00539f93#32, 0x01fe0fb3#32, 0x000fb503#32, 0x008fb583#32, 0x010fb603#32, 0x00aeb023#32,
  0x00beb423#32, 0x00ceb823#32, 0x020e8e93#32, 0x00138393#32, 0xfd93eae3#32, 0x001a0a13#32, 0x00400293#32, 0xc85a6ce3#32,
  0xfff00513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x0c010113#32, 0x00008067#32
]
theorem codeAt_SG_ht_sign : CodeAt signImage 0x2d04#64 CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1857).take 256 = CODE_ht_sign := by decide +kernel
  exact h ▸ List.take_prefix 256 (signImage.code.drop 1857)
def CODE_pack_sig : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x000029b7#32, 0xa0098993#32, 0x000012b7#32, 0x07028293#32, 0x0002b303#32, 0x0069b023#32,
  0x0082b303#32, 0x0069b423#32, 0x0102b303#32, 0x0069b823#32, 0x0182b303#32, 0x0069bc23#32, 0x000012b7#32, 0x09028293#32,
  0x0082b303#32, 0x02835313#32, 0x0269b023#32, 0x0182b303#32, 0x02835313#32, 0x0269b423#32, 0x0282b303#32, 0x02835313#32,
  0x0269b823#32, 0x0382b303#32, 0x02835313#32, 0x0269bc23#32, 0x0482b303#32, 0x02835313#32, 0x0469b023#32, 0x05000413#32,
  0x00000493#32, 0x08500913#32, 0x00002a37#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00040513#32, 0x000a3583#32,
  0x00800613#32, 0x8a8ff0ef#32, 0x00840513#32, 0x008a3583#32, 0x00700613#32, 0x898ff0ef#32, 0x008a3283#32, 0x010a3303#32,
  0x0382d393#32, 0x0013f393#32, 0x04000e13#32, 0x01c4f863#32, 0x009393b3#32, 0x007b6b33#32, 0x0280006f#32, 0x08000e13#32,
  0x01c4fa63#32, 0xfc048e13#32, 0x01c393b3#32, 0x007bebb3#32, 0x0100006f#32, 0xf8048e13#32, 0x01c393b3#32, 0x007aeab3#32,
  0x0392d393#32, 0x00731e13#32, 0x01c3e3b3#32, 0x00b48e13#32, 0x003e1e13#32, 0x01c98e33#32, 0x007e3023#32, 0x00f40413#32,
  0x020a0a13#32, 0x00148493#32, 0xf724e8e3#32, 0x00000493#32, 0x02500913#32, 0x00040513#32, 0x000a3583#32, 0x00800613#32,
  0x80cff0ef#32, 0x00840513#32, 0x008a3583#32, 0x00700613#32, 0xffdfe0ef#32, 0x008a3283#32, 0x0382d293#32, 0x09048313#32,
  0x00331313#32, 0x00698333#32, 0x00533023#32, 0x00f40413#32, 0x020a0a13#32, 0x00148493#32, 0xfb24eee3#32, 0x00000493#32,
  0x00500913#32, 0x00001a37#32, 0x090a0a13#32, 0x00040513#32, 0x000a3583#32, 0x00800613#32, 0xfb5fe0ef#32, 0x00840513#32,
  0x008a3583#32, 0x00500613#32, 0xfa5fe0ef#32, 0x00d40413#32, 0x010a0a13#32, 0x00148493#32, 0xfd24eae3#32, 0x00001a37#32,
  0x060a0a13#32, 0x00040513#32, 0x000a3583#32, 0x00800613#32, 0xf7dfe0ef#32, 0x00840513#32, 0x008a3583#32, 0x00300613#32,
  0xf6dfe0ef#32, 0x008a3283#32, 0x0182d293#32, 0x1ff2f293#32, 0x0459b823#32, 0x00000013#32, 0x0559b423#32, 0x00b40513#32,
  0x000b0593#32, 0x00800613#32, 0xf45fe0ef#32, 0x01340513#32, 0x000b8593#32, 0x00800613#32, 0xf35fe0ef#32, 0x01b40413#32,
  0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x96030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x1450006f#32,
  0x00349293#32, 0x005982b3#32, 0x4802b583#32, 0x04300513#32, 0xf15fe0ef#32, 0xfff48493#32, 0xfe04d4e3#32, 0x01f00493#32,
  0x1337b937#32, 0x51090913#32, 0x00249293#32, 0x01028293#32, 0x00329293#32, 0x005982b3#32, 0x08600313#32, 0x0182b583#32,
  0x026585b3#32, 0x0102b383#32, 0x007585b3#32, 0x026585b3#32, 0x0082b383#32, 0x007585b3#32, 0x026585b3#32, 0x0002b383#32,
  0x007585b3#32, 0x00090513#32, 0xebdfe0ef#32, 0xfff48493#32, 0xfa04dce3#32, 0x08d00293#32, 0x0789b583#32, 0x025585b3#32,
  0x0709b303#32, 0x006585b3#32, 0x00005537#32, 0xda950513#32, 0xe95fe0ef#32, 0x08d00293#32, 0x0689b583#32, 0x025585b3#32,
  0x0609b303#32, 0x006585b3#32, 0x025585b3#32, 0x0589b303#32, 0x006585b3#32, 0x002ac537#32, 0x61550513#32, 0xe69fe0ef#32,
  0x00a00493#32, 0x01000937#32, 0xac090913#32, 0x00349293#32, 0x00590333#32, 0x00033503#32, 0x00598333#32, 0x00033583#32,
  0xe45fe0ef#32, 0xfff48493#32, 0xfe04d2e3#32, 0x000024b7#32, 0x80048493#32, 0x00002937#32, 0x94090913#32, 0x00040513#32,
  0x0004b583#32, 0x00400613#32, 0xe05fe0ef#32, 0x00440413#32, 0x00848493#32, 0xff24e4e3#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x05010113#32, 0x00008067#32
]
theorem codeAt_SG_pack_sig : CodeAt signImage 0x3104#64 CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2113).take 237 = CODE_pack_sig := by decide +kernel
  exact h ▸ List.take_prefix 237 (signImage.code.drop 2113)

def CODE_cw_wsearch_SG : List (BitVec 32) := [
  0x01000337#32, 0xb1830313#32, 0x13700e13#32, 0x00050e63#32, 0x27030313#32, 0x0a700e13#32, 0x00100293#32, 0x00550663#32,
  0x15030313#32, 0x08f00e13#32, 0x00000393#32, 0x00100f93#32, 0x407e0eb3#32, 0x03fe8663#32, 0x01c38eb3#32, 0x001ede93#32,
  0x001e9f13#32, 0x01e30f33#32, 0x000f5f03#32, 0x01e5e663#32, 0x000e8393#32, 0xfddff06f#32, 0x000e8e13#32, 0xfd5ff06f#32,
  0x00038593#32, 0xd24fe06f#32
]
theorem codeAt_SG_cw_wsearch : CodeAt signImage 0x34b8#64 CODE_cw_wsearch_SG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2350).take 26 = CODE_cw_wsearch_SG := by decide +kernel
  exact h ▸ List.take_prefix 26 (signImage.code.drop 2350)
abbrev SG_PC_rep_leaf : BitVec 64 := 0x3520#64
/-- Leaf nodes in sign: `[0]` from `ht_leaf` (layer in `s0`), `[1]` from `ht_pad_leaf` (layer in `a3`). Layer 3 goes to `hout_nodem`, the
others to `rep_nodem`. -/
def CODE_rep_leaf : List (BitVec 32) := [
  0x00040693#32, 0xffd68293#32, 0x00029463#32, 0xdddfd06f#32
]
theorem codeAt_SG_rep_leaf : CodeAt signImage 0x3520#64 CODE_rep_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2376).take 4 = CODE_rep_leaf := by decide +kernel
  exact h ▸ List.take_prefix 4 (signImage.code.drop 2376)
abbrev SG_PC_rep_nodem : BitVec 64 := 0x3530#64
theorem codeAt_SG_rep_body : CodeAt signImage 0x3530#64 CODE_rep_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2380).take 20 = CODE_rep_nodem := by decide +kernel
  exact h ▸ List.take_prefix 20 (signImage.code.drop 2380)
/-- `j hout_nodem + 4` -/
theorem codeAt_SG_rep_jmp : CodeAt signImage 0x3580#64 [0xd8dfd06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2400).take 1 = [0xd8dfd06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2400)
abbrev SG_PC_bbo_top2 : BitVec 64 := 0x3584#64
/-- Depth 0 of few-time rounds `1..11`: keep both chain ends in place of hashing them. -/
def CODE_bbo_top2 : List (BitVec 32) := [
  0x00000d93#32, 0x8c0c1863#32, 0x8c040663#32, 0x0005c2b7#32, 0x40028293#32, 0x0202b303#32, 0x0282b383#32, 0x0302be03#32,
  0x06813e83#32, 0x026eb023#32, 0x027eb423#32, 0x03ceb823#32, 0x93cff06f#32
]
theorem codeAt_SG_bbo_top2 : CodeAt signImage 0x3584#64 CODE_bbo_top2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2401).take 13 = CODE_bbo_top2 := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 2401)

/-! ### S=2802 Extension Slices (SG) -/
abbrev SG_PC_rep_nodem2 : BitVec 64 := 0x362c#64
theorem codeAt_SG_rep2_body : CodeAt signImage 0x362c#64 CODE_rep_nodem2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2443).take 35 = CODE_rep_nodem2 := by decide +kernel
  exact h ▸ List.take_prefix 35 (signImage.code.drop 2443)
theorem codeAt_SG_rep2_jmp : CodeAt signImage 0x36b8#64 [0xc55fd06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2478).take 1 = [0xc55fd06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2478)
abbrev SG_PC_hts_rep_sel : BitVec 64 := 0x36bc#64
def CODE_SG_hts_rep_sel : List (BitVec 32) := [
  0x00500293#32, 0xf65476e3#32, 0xe6dff06f#32
]
theorem codeAt_SG_hts_rep_sel : CodeAt signImage 0x36bc#64 CODE_SG_hts_rep_sel := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2479).take 3 = CODE_SG_hts_rep_sel := by decide +kernel
  exact h ▸ List.take_prefix 3 (signImage.code.drop 2479)
abbrev SG_PC_build_cum_a_c2 : BitVec 64 := 0x36c8#64
def CODE_SG_build_cum_a_c2 : List (BitVec 32) := [
  0xfe010113#32, 0x00813023#32, 0x00913423#32, 0x01213823#32, 0x01313c23#32, 0x00040537#32, 0x00053023#32, 0x00053423#32,
  0x00000593#32, 0x00000613#32, 0x000266b7#32, 0x20068693#32, 0x00024737#32, 0x0b870713#32, 0x00022437#32, 0xf7040413#32,
  0x000277b7#32, 0xe7078793#32, 0x00025837#32, 0xd2880813#32, 0x000234b7#32, 0xbe048493#32, 0x00b00913#32, 0x03700993#32,
  0x18f00893#32, 0x0007b303#32, 0x00083383#32, 0x032383b3#32, 0x00730e33#32, 0x0004be83#32, 0x033e8eb3#32, 0x01de0eb3#32,
  0x0006b283#32, 0x03d28f33#32, 0x03d2bfb3#32, 0x01e585b3#32, 0x01e5bf33#32, 0x01f60633#32, 0x01e60633#32, 0x00073283#32,
  0x032282b3#32, 0x03c28f33#32, 0x03c2bfb3#32, 0x01e585b3#32, 0x01e5bf33#32, 0x01f60633#32, 0x01e60633#32, 0x00043283#32,
  0x033282b3#32, 0x02628f33#32, 0x0262bfb3#32, 0x01e585b3#32, 0x01e5bf33#32, 0x01f60633#32, 0x01e60633#32, 0x00b53823#32,
  0x00c53c23#32, 0x01050513#32, 0x00868693#32, 0x00870713#32, 0x00840413#32, 0xff878793#32, 0xff880813#32, 0xff848493#32,
  0xfff88893#32, 0xf60890e3#32, 0x00013403#32, 0x00813483#32, 0x01013903#32, 0x01813983#32, 0x02010113#32, 0x00008067#32
]
theorem codeAt_SG_build_cum_a_c2 : CodeAt signImage 0x36c8#64 CODE_SG_build_cum_a_c2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2482).take 72 = CODE_SG_build_cum_a_c2 := by decide +kernel
  exact h ▸ List.take_prefix 72 (signImage.code.drop 2482)
abbrev SG_PC_uwm_shape_a_c2 : BitVec 64 := 0x37e8#64
def CODE_SG_uwm_shape_a_c2 : List (BitVec 32) := [
  0x00000293#32, 0x18f00313#32, 0x000403b7#32, 0x40530e33#32, 0x00100e93#32, 0x03de0c63#32, 0x00628e33#32, 0x001e5e13#32,
  0x004e1e93#32, 0x01d38eb3#32, 0x000ebf03#32, 0x008ebf83#32, 0x01f66a63#32, 0x01f61463#32, 0x01e5e663#32, 0x000e0293#32,
  0xfcdff06f#32, 0x000e0313#32, 0xfc5ff06f#32, 0x00028b93#32, 0x00429e93#32, 0x01d38eb3#32, 0x000ebf03#32, 0x008ebf83#32,
  0x01e5be33#32, 0x41e58533#32, 0x41f605b3#32, 0x41c585b3#32, 0x417902b3#32, 0x00329393#32, 0x003b9793#32, 0x00026337#32,
  0x20030313#32, 0x00730e33#32, 0x000e3683#32, 0x00f30e33#32, 0x000e3803#32, 0x00024337#32, 0x0b830313#32, 0x00730e33#32,
  0x000e3e83#32, 0x00b00f93#32, 0x03fe8eb3#32, 0x01d68733#32, 0x00f30e33#32, 0x000e3883#32, 0x03f888b3#32, 0x00022337#32,
  0xf7030313#32, 0x00730e33#32, 0x000e3e83#32, 0x03700f93#32, 0x03fe8eb3#32, 0x01d70633#32, 0x02c80eb3#32, 0x02c83f33#32,
  0x05e5e663#32, 0x01e59463#32, 0x05d56263#32, 0x01d53e33#32, 0x41d50533#32, 0x41e585b3#32, 0x41c585b3#32, 0x02e88eb3#32,
  0x02e8bf33#32, 0x03e5e863#32, 0x01e59463#32, 0x03d56463#32, 0x01d53e33#32, 0x41d50533#32, 0x41e585b3#32, 0x41c585b3#32,
  0x00200c13#32, 0x00068613#32, 0xf88fe06f#32, 0x00000c13#32, 0xf80fe06f#32, 0x00100c13#32, 0x00070613#32, 0xf74fe06f#32
]
theorem codeAt_SG_uwm_shape_a_c2 : CodeAt signImage 0x37e8#64 CODE_SG_uwm_shape_a_c2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2554).take 80 = CODE_SG_uwm_shape_a_c2 := by decide +kernel
  exact h ▸ List.take_prefix 80 (signImage.code.drop 2554)
abbrev SG_PC_uwm_L_c2 : BitVec 64 := 0x3928#64
def CODE_SG_uwm_L_c2 : List (BitVec 32) := [
  0x40ca06b3#32, 0xfff68693#32, 0x00d69293#32, 0x005982b3#32, 0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x00000713#32,
  0x02059063#32, 0x01670863#32, 0x0002be03#32, 0x0dcce263#32, 0x41cc8cb3#32, 0x00170713#32, 0xff828293#32, 0xfe9ff06f#32,
  0x00002f37#32, 0x003b1f93#32, 0x01ff0f33#32, 0x41e28333#32, 0x00100f93#32, 0x05f59263#32, 0x00068793#32, 0x00069263#32,
  0x03670463#32, 0x00068a63#32, 0x00033e03#32, 0x02fe0e33#32, 0x09cce063#32, 0x41cc8cb3#32, 0x00170713#32, 0xff828293#32,
  0xff830313#32, 0xfddff06f#32, 0x0002be03#32, 0x07cce063#32, 0x41cc8cb3#32, 0xfe5ff06f#32, 0x41e303b3#32, 0xfff68793#32,
  0x02d787b3#32, 0x0017d793#32, 0x00200f93#32, 0x03670463#32, 0x01f6ea63#32, 0x0003be03#32, 0x02fe0e33#32, 0x03ccea63#32,
  0x41cc8cb3#32, 0x00170713#32, 0xff830313#32, 0xff838393#32, 0xfddff06f#32, 0xfe0688e3#32, 0x00033e03#32, 0x02de0e33#32,
  0x01cce663#32, 0x41cc8cb3#32, 0xfddff06f#32, 0xfff58593#32, 0x00361e93#32, 0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32,
  0x00160613#32, 0xef466ee3#32, 0xf20fe06f#32
]
theorem codeAt_SG_uwm_L_c2 : CodeAt signImage 0x3928#64 CODE_SG_uwm_L_c2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2634).take 67 = CODE_SG_uwm_L_c2 := by decide +kernel
  exact h ▸ List.take_prefix 67 (signImage.code.drop 2634)
abbrev SG_PC_uwm_R_c2 : BitVec 64 := 0x3a34#64
def CODE_SG_uwm_R_c2 : List (BitVec 32) := [
  0x00100293#32, 0x01600313#32, 0x00641463#32, 0x00200293#32, 0x418285b3#32, 0x00000613#32, 0x40ca86b3#32, 0xfff68693#32,
  0x00d69293#32, 0x005982b3#32, 0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x00000713#32, 0x02059063#32, 0x01670863#32,
  0x0002be03#32, 0x0dcd6c63#32, 0x41cd0d33#32, 0x00170713#32, 0xff828293#32, 0xfe9ff06f#32, 0x00002f37#32, 0x003b1f93#32,
  0x01ff0f33#32, 0x41e28333#32, 0x00100f93#32, 0x05f59063#32, 0x0002be03#32, 0x03670663#32, 0x00068863#32, 0x00033e83#32,
  0x02de8eb3#32, 0x01de0e33#32, 0x09cd6a63#32, 0x41cd0d33#32, 0x00170713#32, 0xff828293#32, 0xff830313#32, 0xfd5ff06f#32,
  0x07cd6c63#32, 0x41cd0d33#32, 0xfe9ff06f#32, 0x41e303b3#32, 0xfff68793#32, 0x02d787b3#32, 0x0017d793#32, 0x00200f93#32,
  0x0002be03#32, 0x04068263#32, 0x00033e83#32, 0x02de8eb3#32, 0x01de0e33#32, 0x03670c63#32, 0x01f6ea63#32, 0x0133e863#32,
  0x0003be83#32, 0x02fe8eb3#32, 0x01de0e33#32, 0x03cd6863#32, 0x41cd0d33#32, 0x00170713#32, 0xff828293#32, 0xff830313#32,
  0xff838393#32, 0xfbdff06f#32, 0xff6712e3#32, 0x01cd6663#32, 0x41cd0d33#32, 0xfe1ff06f#32, 0xfff58593#32, 0x00ca0eb3#32,
  0x003e9e93#32, 0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32, 0x00160613#32, 0xef5662e3#32, 0xe90fe06f#32
]
theorem codeAt_SG_uwm_R_c2 : CodeAt signImage 0x3a34#64 CODE_SG_uwm_R_c2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2701).take 79 = CODE_SG_uwm_R_c2 := by decide +kernel
  exact h ▸ List.take_prefix 79 (signImage.code.drop 2701)
abbrev SG_PC_uwm_s1i_c2 : BitVec 64 := 0x3b70#64
def CODE_SG_uwm_s1i_c2 : List (BitVec 32) := [
  0x00000293#32, 0x00000313#32, 0x00000e93#32, 0x00100f13#32, 0x00329393#32, 0x007d83b3#32, 0x0003be03#32, 0x036e1263#32,
  0x000e9863#32, 0x00028313#32, 0x00100e93#32, 0x0140006f#32, 0x00100f93#32, 0x01fe9663#32, 0x00028f13#32, 0x00200e93#32,
  0x00128293#32, 0xfc82e6e3#32, 0x01400f93#32, 0x01f41663#32, 0x01400f13#32, 0x0140006f#32, 0x00100f93#32, 0x01fe9663#32,
  0x01f31463#32, 0x00000f13#32, 0x0a6db823#32, 0x0bedbc23#32, 0xe54fe06f#32
]
theorem codeAt_SG_uwm_s1i_c2 : CodeAt signImage 0x3b70#64 CODE_SG_uwm_s1i_c2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2780).take 29 = CODE_SG_uwm_s1i_c2 := by decide +kernel
  exact h ▸ List.take_prefix 29 (signImage.code.drop 2780)
abbrev SG_PC_hs_split_chains2 : BitVec 64 := 0x3be4#64
def CODE_SG_hs_split_chains2 : List (BitVec 32) := [
  0x000012b7#32, 0x26028293#32, 0x0b02b303#32, 0x0b82b783#32, 0x0005de37#32, 0x800e0e13#32, 0x00002f37#32, 0x001a1e93#32,
  0x003a3f93#32, 0x01fe8eb3#32, 0x005e9e93#32, 0x01df0eb3#32, 0x00531393#32, 0x007e03b3#32, 0x0003b503#32, 0x0083b583#32,
  0x0103b603#32, 0x00aeb023#32, 0x00beb423#32, 0x00ceb823#32, 0x00200f93#32, 0x03fa0263#32, 0x00579393#32, 0x007e03b3#32,
  0x0003b503#32, 0x0083b583#32, 0x0103b603#32, 0x02aeb023#32, 0x02beb423#32, 0x02ceb823#32, 0x070dbe83#32, 0x005e9e93#32,
  0x01df0eb3#32, 0x00000393#32, 0x02638663#32, 0x02f38463#32, 0x00539f93#32, 0x01fe0fb3#32, 0x000fb503#32, 0x008fb583#32,
  0x010fb603#32, 0x00aeb023#32, 0x00beb423#32, 0x00ceb823#32, 0x020e8e93#32, 0x00138393#32, 0xfd93e8e3#32, 0xc18ff06f#32
]
theorem codeAt_SG_hs_split_chains2 : CodeAt signImage 0x3be4#64 CODE_SG_hs_split_chains2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2809).take 48 = CODE_SG_hs_split_chains2 := by decide +kernel
  exact h ▸ List.take_prefix 48 (signImage.code.drop 2809)
abbrev SG_PC_ps_horner_body : BitVec 64 := 0x3ca4#64
def CODE_SG_ps_horner_body : List (BitVec 32) := [
  0x04400693#32, 0x00300713#32, 0x5a098293#32, 0x0004d537#32, 0xc4050513#32, 0x184000ef#32, 0x04400693#32, 0x00400713#32,
  0x58898293#32, 0x01464537#32, 0x10050513#32, 0x16c000ef#32, 0x02d00693#32, 0x00400713#32, 0x56898293#32, 0x003e9537#32,
  0x21150513#32, 0x154000ef#32, 0x04400693#32, 0x00400713#32, 0x54898293#32, 0x01464537#32, 0x10050513#32, 0x13c000ef#32,
  0x02d00693#32, 0x00500713#32, 0x52898293#32, 0x0affb537#32, 0xcfd50513#32, 0x124000ef#32, 0x04400693#32, 0x00400713#32,
  0x50098293#32, 0x01464537#32, 0x10050513#32, 0x10c000ef#32, 0x02d00693#32, 0x00500713#32, 0x4e098293#32, 0x0affb537#32,
  0xcfd50513#32, 0x0f4000ef#32, 0x04400693#32, 0x00400713#32, 0x4b898293#32, 0x01464537#32, 0x10050513#32, 0x0dc000ef#32,
  0x02d00693#32, 0x00400713#32, 0x49898293#32, 0x003e9537#32, 0x21150513#32, 0x0c4000ef#32, 0x08700513#32, 0x4789b583#32,
  0xd04fe0ef#32, 0x01e00493#32, 0x13cc3937#32, 0x76190913#32, 0x00249293#32, 0x01328293#32, 0x00329293#32, 0x005982b3#32,
  0x08700313#32, 0x0182b583#32, 0x026585b3#32, 0x0102b383#32, 0x007585b3#32, 0x026585b3#32, 0x0082b383#32, 0x007585b3#32,
  0x026585b3#32, 0x0002b383#32, 0x007585b3#32, 0x00090513#32, 0xcb4fe0ef#32, 0xfff48493#32, 0xfa04dce3#32, 0x00100493#32,
  0x18eca937#32, 0x3c190913#32, 0x00249293#32, 0x00b28293#32, 0x00329293#32, 0x005982b3#32, 0x08f00313#32, 0x0182b583#32,
  0x026585b3#32, 0x0102b383#32, 0x007585b3#32, 0x026585b3#32, 0x0082b383#32, 0x007585b3#32, 0x026585b3#32, 0x0002b383#32,
  0x007585b3#32, 0x00090513#32, 0xc5cfe0ef#32, 0xfff48493#32, 0xfa04dce3#32, 0xdecff06f#32, 0x00000593#32, 0x02d585b3#32,
  0x0002b383#32, 0x007585b3#32, 0xff828293#32, 0xfff70713#32, 0xfe0716e3#32, 0xc30fe06f#32
]
theorem codeAt_SG_ps_horner_body : CodeAt signImage 0x3ca4#64 CODE_SG_ps_horner_body := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2857).take 110 = CODE_SG_ps_horner_body := by decide +kernel
  exact h ▸ List.take_prefix 110 (signImage.code.drop 2857)

end ShrincsGolfCandidate.M167_2832.Machine.AutoLayout

