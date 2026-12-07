import ShrincsGolfCandidate.M167_2832.Machine.LayoutVerify

namespace ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Images ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! ### SG labels and function `CodeAt` slices -/
abbrev SG_PC_sg_start : BitVec 64 := 0x1000#64
abbrev SG_PC_sg_prep_hbuf : BitVec 64 := 0x10f4#64
abbrev SG_PC_sg_trial_loop : BitVec 64 := 0x1124#64
abbrev SG_PC_sg_chk_tgt0 : BitVec 64 := 0x116c#64
abbrev SG_PC_sg_chk_memo : BitVec 64 := 0x1170#64
abbrev SG_PC_sg_rem0 : BitVec 64 := 0x11f4#64
abbrev SG_PC_sg_rem_st : BitVec 64 := 0x11fc#64
abbrev SG_PC_sg_chk_fl2 : BitVec 64 := 0x124c#64
abbrev SG_PC_sg_rej_inc : BitVec 64 := 0x1280#64
abbrev SG_PC_sg_trial_next : BitVec 64 := 0x1298#64
abbrev SG_PC_sg_fail : BitVec 64 := 0x12a0#64
abbrev SG_PC_sg_success : BitVec 64 := 0x12ac#64
abbrev SG_PC_hout_node_c1 : BitVec 64 := 0x12bc#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x12ec#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x1320#64
abbrev SG_PC_run_chain : BitVec 64 := 0x1368#64
abbrev SG_PC_rc_init_w0 : BitVec 64 := 0x13ac#64
abbrev SG_PC_rc_loop : BitVec 64 := 0x13bc#64
abbrev SG_PC_rc_done : BitVec 64 := 0x1414#64
abbrev SG_PC_ht_leaf : BitVec 64 := 0x1418#64
abbrev SG_PC_htl_zbuf : BitVec 64 := 0x1484#64
abbrev SG_PC_htl_pair_loop : BitVec 64 := 0x1490#64
abbrev SG_PC_htl_c0_nosave : BitVec 64 := 0x1568#64
abbrev SG_PC_htl_c0_store : BitVec 64 := 0x157c#64
abbrev SG_PC_htl_c1_nosave : BitVec 64 := 0x15b8#64
abbrev SG_PC_htl_c1_store : BitVec 64 := 0x15b8#64
abbrev SG_PC_htl_pair_next : BitVec 64 := 0x15b8#64
abbrev SG_PC_ht_pad_leaf : BitVec 64 := 0x1630#64
abbrev SG_PC_htpl_zbuf : BitVec 64 := 0x169c#64
abbrev SG_PC_build_l3_heap : BitVec 64 := 0x1700#64
abbrev SG_PC_bl3_leaf_loop : BitVec 64 := 0x1734#64
abbrev SG_PC_bl3_pad : BitVec 64 := 0x1758#64
abbrev SG_PC_bl3_store_leaf : BitVec 64 := 0x1768#64
abbrev SG_PC_bl3_lvl_loop : BitVec 64 := 0x1790#64
abbrev SG_PC_bl3_idx_loop : BitVec 64 := 0x1794#64
abbrev SG_PC_bl3_done : BitVec 64 := 0x1838#64
abbrev SG_PC_divmod_144_nhtx : BitVec 64 := 0x185c#64
abbrev SG_PC_dm144_sub : BitVec 64 := 0x189c#64
abbrev SG_PC_dm144_done : BitVec 64 := 0x18b0#64
abbrev SG_PC_divmod_128_64 : BitVec 64 := 0x18c0#64
abbrev SG_PC_dm128_loop : BitVec 64 := 0x18d0#64
abbrev SG_PC_dm128_skip : BitVec 64 := 0x18f0#64
abbrev SG_PC_unrank_cw : BitVec 64 := 0x1908#64
abbrev SG_PC_ucw_i_loop : BitVec 64 := 0x1930#64
abbrev SG_PC_ucw_lim_ok : BitVec 64 := 0x1940#64
abbrev SG_PC_ucw_d_loop : BitVec 64 := 0x1950#64
abbrev SG_PC_ucw_pick : BitVec 64 := 0x196c#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x1988#64
abbrev SG_PC_chm_fail : BitVec 64 := 0x1a18#64
abbrev SG_PC_decode_hmsg_fields : BitVec 64 := 0x1a20#64
abbrev SG_PC_dhf_lf_loop : BitVec 64 := 0x1ae4#64
abbrev SG_PC_dhf_ow_loop : BitVec 64 := 0x1b28#64
abbrev SG_PC_dhf_rk2_loop : BitVec 64 := 0x1b78#64
abbrev SG_PC_dhf_rk3_loop : BitVec 64 := 0x1b98#64
abbrev SG_PC_build_dp0_only : BitVec 64 := 0x1bb0#64
abbrev SG_PC_dp0_k_loop : BitVec 64 := 0x1bc8#64
abbrev SG_PC_dp0_maxs_ok : BitVec 64 := 0x1bdc#64
abbrev SG_PC_dp0_s_loop : BitVec 64 := 0x1bfc#64
abbrev SG_PC_build_cum_a : BitVec 64 := 0x1c38#64
abbrev SG_PC_bcuma_loop : BitVec 64 := 0x1c74#64
abbrev SG_PC_unrank_wots_mitm : BitVec 64 := 0x1cf0#64
abbrev SG_PC_uwm_bsearch : BitVec 64 := 0x1d68#64
abbrev SG_PC_uwm_bs_lo : BitVec 64 := 0x1d98#64
abbrev SG_PC_uwm_bs_hi : BitVec 64 := 0x1da0#64
abbrev SG_PC_uwm_bs_done : BitVec 64 := 0x1da8#64
abbrev SG_PC_uwm_shape_b : BitVec 64 := 0x1e0c#64
abbrev SG_PC_uwm_sb_loop : BitVec 64 := 0x1e30#64
abbrev SG_PC_uwm_sb_sub0 : BitVec 64 := 0x1e5c#64
abbrev SG_PC_uwm_sb_sub1 : BitVec 64 := 0x1e8c#64
abbrev SG_PC_uwm_sb_hit0 : BitVec 64 := 0x1eb4#64
abbrev SG_PC_uwm_sb_hit1 : BitVec 64 := 0x1ec8#64
abbrev SG_PC_uwm_have_split : BitVec 64 := 0x1ed8#64
abbrev SG_PC_uwm_L_i : BitVec 64 := 0x1ef8#64
abbrev SG_PC_uwm_L_d : BitVec 64 := 0x1f28#64
abbrev SG_PC_uwm_L_pick_b : BitVec 64 := 0x1f40#64
abbrev SG_PC_uwm_L_not_b : BitVec 64 := 0x1f48#64
abbrev SG_PC_uwm_L_c1 : BitVec 64 := 0x1f54#64
abbrev SG_PC_uwm_L_cmp : BitVec 64 := 0x1f60#64
abbrev SG_PC_uwm_L_d_next : BitVec 64 := 0x1f68#64
abbrev SG_PC_uwm_L_picked : BitVec 64 := 0x1f78#64
abbrev SG_PC_uwm_R_i : BitVec 64 := 0x1fa0#64
abbrev SG_PC_uwm_R_d : BitVec 64 := 0x1fd0#64
abbrev SG_PC_uwm_R_pick_b : BitVec 64 := 0x1fe8#64
abbrev SG_PC_uwm_R_not_b : BitVec 64 := 0x1ff0#64
abbrev SG_PC_uwm_R_cmp : BitVec 64 := 0x2008#64
abbrev SG_PC_uwm_R_d_next : BitVec 64 := 0x2010#64
abbrev SG_PC_uwm_R_picked : BitVec 64 := 0x2020#64
abbrev SG_PC_uwm_s1i_scan : BitVec 64 := 0x2048#64
abbrev SG_PC_uwm_s1i_loop : BitVec 64 := 0x2050#64
abbrev SG_PC_uwm_s1i_found : BitVec 64 := 0x206c#64
abbrev SG_PC_uwm_s1i_store : BitVec 64 := 0x2070#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x20b0#64
abbrev SG_PC_slb_loop : BitVec 64 := 0x20b4#64
abbrev SG_PC_muladd_limbs32 : BitVec 64 := 0x20c8#64
abbrev SG_PC_mal_loop : BitVec 64 := 0x20d8#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x2100#64
abbrev SG_PC_bbo_chk11 : BitVec 64 := 0x2170#64
abbrev SG_PC_bbo_sh_ok : BitVec 64 := 0x2180#64
abbrev SG_PC_bbo_r11_p : BitVec 64 := 0x2190#64
abbrev SG_PC_bbo_r11_j : BitVec 64 := 0x21f4#64
abbrev SG_PC_bbo_r11_s1 : BitVec 64 := 0x2210#64
abbrev SG_PC_bbo_r11_s_ok : BitVec 64 := 0x2218#64
abbrev SG_PC_bbo_r11_full : BitVec 64 := 0x2284#64
abbrev SG_PC_bbo_r11_st : BitVec 64 := 0x229c#64
abbrev SG_PC_bbo_gl_leaves : BitVec 64 := 0x22d4#64
abbrev SG_PC_bbo_gl_loop : BitVec 64 := 0x22e4#64
abbrev SG_PC_bbo_climb_init : BitVec 64 := 0x234c#64
abbrev SG_PC_bbo_k_loop : BitVec 64 := 0x2350#64
abbrev SG_PC_bbo_sib_ok : BitVec 64 := 0x2380#64
abbrev SG_PC_bbo_j_loop : BitVec 64 := 0x2384#64
abbrev SG_PC_bbo_j_full : BitVec 64 := 0x2424#64
abbrev SG_PC_bbo_j_st : BitVec 64 := 0x2438#64
abbrev SG_PC_bbo_p_loop : BitVec 64 := 0x2460#64
abbrev SG_PC_bbo_p_c1 : BitVec 64 := 0x24b4#64
abbrev SG_PC_bbo_p_st : BitVec 64 := 0x24bc#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x2540#64
abbrev SG_PC_bs_r11_loop : BitVec 64 := 0x259c#64
abbrev SG_PC_bs_r11_act_ok : BitVec 64 := 0x25b4#64
abbrev SG_PC_bs_mid_round : BitVec 64 := 0x25cc#64
abbrev SG_PC_bs_mid_ow : BitVec 64 := 0x2608#64
abbrev SG_PC_bs_mid_act_ok : BitVec 64 := 0x2620#64
abbrev SG_PC_bs_r0_loop : BitVec 64 := 0x2674#64
abbrev SG_PC_bs_r0_act_ok : BitVec 64 := 0x268c#64
abbrev SG_PC_bs_mk_lvl : BitVec 64 := 0x26b8#64
abbrev SG_PC_bs_mk_p : BitVec 64 := 0x26f0#64
abbrev SG_PC_ht_subtree : BitVec 64 := 0x27c4#64
abbrev SG_PC_hts_not_pre : BitVec 64 := 0x27e0#64
abbrev SG_PC_hts_leaf_call : BitVec 64 := 0x27f8#64
abbrev SG_PC_hts_pad : BitVec 64 := 0x2814#64
abbrev SG_PC_hts_base_ret : BitVec 64 := 0x2824#64
abbrev SG_PC_hts_rec : BitVec 64 := 0x2830#64
abbrev SG_PC_hts_auth_l : BitVec 64 := 0x28cc#64
abbrev SG_PC_hts_no_auth : BitVec 64 := 0x28d8#64
abbrev SG_PC_ht_leaf_skip : BitVec 64 := 0x291c#64
abbrev SG_PC_hls_pair : BitVec 64 := 0x2948#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x2a3c#64
abbrev SG_PC_hs_layer_loop : BitVec 64 := 0x2a90#64
abbrev SG_PC_hs_auth0_leaf : BitVec 64 := 0x2b00#64
abbrev SG_PC_hs_auth0_ready : BitVec 64 := 0x2b1c#64
abbrev SG_PC_hs_grind_loop : BitVec 64 := 0x2bbc#64
abbrev SG_PC_hs_grind_next : BitVec 64 := 0x2c0c#64
abbrev SG_PC_hs_grind_hit : BitVec 64 := 0x2c1c#64
abbrev SG_PC_hs_top_auth_l : BitVec 64 := 0x2c9c#64
abbrev SG_PC_hs_copy_auth : BitVec 64 := 0x2cb4#64
abbrev SG_PC_hs_ca_loop : BitVec 64 := 0x2cd0#64
abbrev SG_PC_hs_do_l3 : BitVec 64 := 0x2cfc#64
abbrev SG_PC_hs_l3_auth_loop : BitVec 64 := 0x2d1c#64
abbrev SG_PC_hs_split_chains : BitVec 64 := 0x2d50#64
abbrev SG_PC_hs_sc_loop : BitVec 64 := 0x2da0#64
abbrev SG_PC_hs_sc_skip : BitVec 64 := 0x2dc8#64
abbrev SG_PC_hs_ret : BitVec 64 := 0x2de0#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x2e1c#64
abbrev SG_PC_ps_r0c_loop : BitVec 64 := 0x2ed0#64
abbrev SG_PC_ps_b120_ge64 : BitVec 64 := 0x2f14#64
abbrev SG_PC_ps_b120_ge128 : BitVec 64 := 0x2f2c#64
abbrev SG_PC_ps_b120_done : BitVec 64 := 0x2f38#64
abbrev SG_PC_ps_r0m_loop : BitVec 64 := 0x2f6c#64
abbrev SG_PC_ps_r1_loop : BitVec 64 := 0x2fc4#64
abbrev SG_PC_ps_zlimbs : BitVec 64 := 0x305c#64
abbrev SG_PC_ps_167_loop : BitVec 64 := 0x3094#64
abbrev SG_PC_ps_head_loop : BitVec 64 := 0x3138#64
abbrev SG_PC_cw_wsearch : BitVec 64 := 0x31ac#64
abbrev SG_PC_ps_store_limbs : BitVec 64 := 0x3168#64

def CODE_sg_start : List (BitVec 32) := [
  0x00000513#32, 0x208020ef#32, 0x00050437#32, 0x010004b7#32, 0x9504b903#32, 0x000019b7#32, 0x38098993#32, 0x04043503#32,
  0x04843583#32, 0x00090613#32, 0x099000ef#32, 0x00c9b023#32, 0x00a9b823#32, 0x00b9bc23#32, 0x06043503#32, 0x06843583#32,
  0x00090613#32, 0x07d000ef#32, 0x00c9b423#32, 0x02a9b023#32, 0x02b9b423#32, 0x00010537#32, 0x00b00593#32, 0x02b00613#32, 0x1a300693#32, 0x34d000ef#32, 0x00028537#32, 0x03500613#32, 0x1d600693#32, 0x33d000ef#32, 0x3c1000ef#32, 0x00001537#32,
  0x00200293#32, 0x00553023#32, 0x00003303#32, 0x00803383#32, 0x00653423#32, 0x00753823#32, 0x03003303#32, 0x00653c23#32,
  0x03803303#32, 0x02653023#32, 0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32, 0x02053c23#32, 0x00000293#32,
  0x04000593#32, 0x04050613#32, 0x00000073#32, 0x00063403#32, 0x00863483#32, 0x02049493#32, 0x0204d493#32, 0x00000913#32,
  0x040009b7#32, 0x00000a13#32, 0x38050a93#32, 0x000abb03#32, 0x008abb83#32, 0x00001537#32, 0x00300293#32, 0x00553023#32,
  0x03003303#32, 0x00653c23#32, 0x03803303#32, 0x02653023#32, 0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32,
  0x02053c23#32, 0x01240333#32, 0x008333b3#32, 0x007483b3#32, 0x02039393#32, 0x0203d393#32, 0x00001537#32, 0x00653423#32,
  0x00753823#32, 0x00000293#32, 0x04000593#32, 0x04050613#32, 0x00000073#32, 0x035000ef#32, 0x14050063#32, 0x00865293#32,
  0x00029663#32, 0x13759a63#32, 0x0080006f#32, 0x13659663#32, 0x00665313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32,
  0x00033e03#32, 0x00ce5e33#32, 0x001e7e13#32, 0x100e1663#32, 0x00961e93#32, 0x00deeeb3#32, 0x006ed313#32, 0x00331313#32,
  0x000613b7#32, 0x00638333#32, 0x00033e03#32, 0x01de5e33#32, 0x001e7e13#32, 0x0e0e1263#32, 0x00060c13#32, 0x00068c93#32,
  0x01240333#32, 0x008333b3#32, 0x007483b3#32, 0x02039393#32, 0x0203d393#32, 0x000012b7#32, 0x0662b023#32, 0x0672b423#32,
  0x008c5293#32, 0x00029863#32, 0x020ab303#32, 0x028ab383#32, 0x00c0006f#32, 0x010ab303#32, 0x018ab383#32, 0x000012b7#32,
  0x0862b823#32, 0x0872bc23#32, 0x00058513#32, 0x015000ef#32, 0x330010ef#32, 0x029010ef#32, 0x08054a63#32, 0x00300293#32,
  0x02551663#32, 0x006c5313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32, 0x00100e93#32, 0x018e9eb3#32,
  0x01de6e33#32, 0x01c33023#32, 0x0380006f#32, 0x00200293#32, 0x02551863#32, 0x009c1e93#32, 0x019eeeb3#32, 0x006ed313#32,
  0x00331313#32, 0x000613b7#32, 0x00638333#32, 0x00033e03#32, 0x00100f13#32, 0x01df1f33#32, 0x01ee6e33#32, 0x01c33023#32,
  0x001a0a13#32, 0x01300293#32, 0x0142ec63#32, 0x00190913#32, 0xe73962e3#32, 0x00c0006f#32, 0x00190913#32, 0xe93964e3#32,
  0x00100293#32, 0x00100513#32, 0x00000073#32, 0x371010ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32
]
theorem codeAt_SG_sg_start : CodeAt signImage 0x1000#64 CODE_sg_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 175 = CODE_sg_start := by decide +kernel
  exact h ▸ List.take_prefix 175 (signImage.code.drop 0)
theorem codeAt_SG_hout_node_c1 : CodeAt signImage 0x12bc#64 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 175).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (signImage.code.drop 175)
theorem codeAt_SG_hout_nodem : CodeAt signImage 0x12ec#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 187).take 13 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 187)
theorem codeAt_SG_hash_merge_m : CodeAt signImage 0x1320#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 200).take 18 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 200)
theorem codeAt_SG_run_chain : CodeAt signImage 0x1368#64 CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 218).take 44 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 44 (signImage.code.drop 218)
theorem codeAt_SG_ht_leaf : CodeAt signImage 0x1418#64 CODE_ht_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 262).take 134 = CODE_ht_leaf := by decide +kernel
  exact h ▸ List.take_prefix 134 (signImage.code.drop 262)
theorem codeAt_SG_ht_pad_leaf : CodeAt signImage 0x1630#64 CODE_ht_pad_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 396).take 52 = CODE_ht_pad_leaf := by decide +kernel
  exact h ▸ List.take_prefix 52 (signImage.code.drop 396)
theorem codeAt_SG_build_l3_heap : CodeAt signImage 0x1700#64 CODE_build_l3_heap := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 448).take 87 = CODE_build_l3_heap := by decide +kernel
  exact h ▸ List.take_prefix 87 (signImage.code.drop 448)
theorem codeAt_SG_divmod_144_nhtx : CodeAt signImage 0x185c#64 CODE_divmod_144_nhtx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 535).take 25 = CODE_divmod_144_nhtx := by decide +kernel
  exact h ▸ List.take_prefix 25 (signImage.code.drop 535)
theorem codeAt_SG_divmod_128_64 : CodeAt signImage 0x18c0#64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 560).take 18 = CODE_divmod_128_64 := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 560)
theorem codeAt_SG_unrank_cw : CodeAt signImage 0x1908#64 CODE_unrank_cw := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 578).take 32 = CODE_unrank_cw := by decide +kernel
  exact h ▸ List.take_prefix 32 (signImage.code.drop 578)
theorem codeAt_SG_check_hmsg : CodeAt signImage 0x1988#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 610).take 38 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 38 (signImage.code.drop 610)
theorem codeAt_SG_decode_hmsg_fields : CodeAt signImage 0x1a20#64 CODE_decode_hmsg_fields := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 648).take 100 = CODE_decode_hmsg_fields := by decide +kernel
  exact h ▸ List.take_prefix 100 (signImage.code.drop 648)
def CODE_build_dp0_only_sg : List (BitVec 32) := [
  0x00100293#32, 0x20553023#32, 0xfff60713#32, 0x00361793#32, 0x00100813#32, 0x20050893#32, 0x00002f37#32, 0x01e88eb3#32,
  0x02e802b3#32, 0x00d2e463#32, 0x00068293#32, 0x00428293#32, 0xffc2f293#32, 0x00329293#32, 0x00588fb3#32, 0x00088e13#32,
  0x40f88f33#32, 0x000e8513#32, 0x00000393#32, 0x000e3283#32, 0x000f3303#32, 0x005383b3#32, 0x010f3283#32, 0x406383b3#32,
  0x405382b3#32, 0x00553023#32, 0x008e0e13#32, 0x00850513#32, 0x008f0f13#32, 0xfdfe6ce3#32, 0x000e8893#32, 0x00180813#32,
  0xf905fce3#32, 0x00008067#32
]
theorem codeAt_SG_build_dp0_only : CodeAt signImage 0x1bb0#64 CODE_build_dp0_only_sg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 748).take 34 = CODE_build_dp0_only_sg := by decide +kernel
  exact h ▸ List.take_prefix 34 (signImage.code.drop 748)
theorem codeAt_SG_build_cum_a : CodeAt signImage 0x1c38#64 CODE_build_cum_a := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 782).take 46 = CODE_build_cum_a := by decide +kernel
  exact h ▸ List.take_prefix 46 (signImage.code.drop 782)
def CODE_unrank_wots_mitm_sg : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00fff2b7#32, 0x72028293#32,
  0x00751313#32, 0x006282b3#32, 0x0182b403#32, 0x0202b483#32, 0x0282b903#32, 0x0602b983#32, 0x0682ba03#32, 0x41440ab3#32,
  0xffe48b13#32, 0x00200313#32, 0x0a650a63#32, 0x00000293#32, 0x34800313#32, 0x000403b7#32, 0x40530e33#32, 0x00100e93#32,
  0x03de0c63#32, 0x00628e33#32, 0x001e5e13#32, 0x004e1e93#32, 0x01d38eb3#32, 0x000ebf03#32, 0x008ebf83#32, 0x01f66a63#32,
  0x01f61463#32, 0x01e5e663#32, 0x000e0293#32, 0xfcdff06f#32, 0x000e0313#32, 0xfc5ff06f#32, 0x0012db93#32, 0x0012fc13#32,
  0x00429e93#32, 0x01d38eb3#32, 0x000ebf03#32, 0x008ebf83#32, 0x01e5be33#32, 0x41e58533#32, 0x41f605b3#32, 0x41c585b3#32,
  0x417902b3#32, 0x00026337#32, 0x00329393#32, 0x00730333#32, 0x20033603#32, 0x0e0c1a63#32, 0x416282b3#32, 0x00329293#32,
  0x00024337#32, 0x00530333#32, 0x20033383#32, 0x00b00e13#32, 0x03c383b3#32, 0x00760633#32, 0x0d00006f#32, 0x00000b93#32,
  0x0003c2b7#32, 0x20028293#32, 0x0003a337#32, 0x06830313#32, 0x0003f3b7#32, 0x0b038393#32, 0x0003de37#32, 0xf18e0e13#32,
  0x0002b683#32, 0x0003b703#32, 0x000e3783#32, 0x00b00813#32, 0x030787b3#32, 0x00f707b3#32, 0x02f68833#32, 0x02f6b8b3#32,
  0x07166263#32, 0x01161463#32, 0x0505ee63#32, 0x0105beb3#32, 0x410585b3#32, 0x41160633#32, 0x41d60633#32, 0x00033683#32,
  0x00a00813#32, 0x030686b3#32, 0x02e68833#32, 0x02e6b8b3#32, 0x05166463#32, 0x01161463#32, 0x0505e063#32, 0x0105beb3#32,
  0x410585b3#32, 0x41160633#32, 0x41d60633#32, 0x001b8b93#32, 0x00828293#32, 0x00830313#32, 0xff838393#32, 0xff8e0e13#32,
  0xf81ff06f#32, 0x00000c13#32, 0x00058513#32, 0x00060593#32, 0x00078613#32, 0x0140006f#32, 0x00100c13#32, 0x00058513#32,
  0x00060593#32, 0x00070613#32, 0x9e9ff0ef#32, 0x00050c93#32, 0x00060d13#32, 0x000b8513#32, 0x000c0593#32, 0x00000613#32,
  0x00001db7#32, 0x260d8d93#32, 0x40ca06b3#32, 0xfff68693#32, 0x00d69293#32, 0x005982b3#32, 0x20028293#32, 0x00351313#32,
  0x006282b3#32, 0x000023b7#32, 0x40728333#32, 0x003b1393#32, 0x40730333#32, 0x00000713#32, 0x03671063#32, 0x02058e63#32,
  0x0002be03#32, 0x01cce663#32, 0x41cc8cb3#32, 0x02c0006f#32, 0x00000593#32, 0x0340006f#32, 0x00059663#32, 0x0002be03#32,
  0x0100006f#32, 0x00068a63#32, 0x00033e03#32, 0x02de0e33#32, 0x01ccec63#32, 0x41cc8cb3#32, 0x00170713#32, 0xff828293#32,
  0xff830313#32, 0xfb5ff06f#32, 0x00361e93#32, 0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32, 0x00160613#32, 0xf74666e3#32,
  0x41790533#32, 0x00100293#32, 0x418285b3#32, 0x00000613#32, 0x40ca86b3#32, 0xfff68693#32, 0x00d69293#32, 0x005982b3#32,
  0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x000023b7#32, 0x40728333#32, 0x003b1393#32, 0x40730333#32, 0x00000713#32,
  0x03671063#32, 0x02058e63#32, 0x0002be03#32, 0x01cd6663#32, 0x41cd0d33#32, 0x02c0006f#32, 0x00000593#32, 0x0340006f#32,
  0x0002be03#32, 0x00058a63#32, 0x00068863#32, 0x00033e83#32, 0x02de8eb3#32, 0x01de0e33#32, 0x01cd6c63#32, 0x41cd0d33#32,
  0x00170713#32, 0xff828293#32, 0xff830313#32, 0xfb5ff06f#32, 0x00ca0eb3#32, 0x003e9e93#32, 0x01dd8eb3#32, 0x00eeb023#32,
  0x40e50533#32, 0x00160613#32, 0xf75664e3#32, 0x01600293#32, 0x00540463#32, 0x0a0db423#32, 0x00000293#32, 0x00000313#32,
  0x00329393#32, 0x007d83b3#32, 0x0003be03#32, 0x016e0863#32, 0x00128293#32, 0xfe82e6e3#32, 0x0080006f#32, 0x00028313#32,
  0x0a6db823#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x07010113#32, 0x00008067#32
]
theorem codeAt_SG_unrank_wots_mitm : CodeAt signImage 0x1cf0#64 CODE_unrank_wots_mitm_sg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 828).take 240 = CODE_unrank_wots_mitm_sg := by decide +kernel
  exact h ▸ List.take_prefix 240 (signImage.code.drop 828)
def CODE_store_le_bytes : List (BitVec 32) := [
  0x00c502b3#32, 0x00b50023#32, 0x0085d593#32, 0x00150513#32, 0xfe556ae3#32, 0x00008067#32
]
theorem codeAt_SG_store_le_bytes : CodeAt signImage 0x20b0#64 CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1068).take 6 = CODE_store_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 6 (signImage.code.drop 1068)
def CODE_muladd_limbs32 : List (BitVec 32) := [
  0x000022b7#32, 0x80028293#32, 0x16028313#32, 0x00058393#32, 0x0002be03#32, 0x02ae0e33#32, 0x007e0e33#32, 0x020e1e93#32,
  0x020ede93#32, 0x01d2b023#32, 0x020e5393#32, 0x00828293#32, 0xfe62e0e3#32, 0x00008067#32
]
theorem codeAt_SG_muladd_limbs32 : CodeAt signImage 0x20c8#64 CODE_muladd_limbs32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1074).take 14 = CODE_muladd_limbs32 := by decide +kernel
  exact h ▸ List.take_prefix 14 (signImage.code.drop 1074)
def CODE_bgs_build_owner : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00050413#32, 0x00058493#32,
  0x00060913#32, 0x00068993#32, 0x06e13423#32, 0x000012b7#32, 0x0e02b303#32, 0x03049393#32, 0x00736a33#32, 0x00100293#32,
  0x00400a93#32, 0x00041663#32, 0x00000293#32, 0x0140006f#32, 0x00b00313#32, 0x00641663#32, 0x00200293#32, 0x00200a93#32,
  0x06513823#32, 0x00b00313#32, 0x14641663#32, 0x00000b13#32, 0x000012b7#32, 0x0000b337#32, 0x10130313#32, 0x010b1393#32,
  0x00736333#32, 0x0062b023#32, 0x0142b423#32, 0x01003383#32, 0x01803e03#32, 0x0072b823#32, 0x01c2bc23#32, 0x0202b023#32,
  0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x04050613#32, 0x00000073#32,
  0x01063283#32, 0x01863303#32, 0x06513c23#32, 0x08613023#32, 0x00000b93#32, 0x001b1c13#32, 0x017c0c33#32, 0x000b9a63#32,
  0x000012b7#32, 0x0402b503#32, 0x0482b583#32, 0x00c0006f#32, 0x07813503#32, 0x08013583#32, 0x00000613#32, 0x2000bcb7#32,
  0x300c8c93#32, 0x010c1293#32, 0x005cecb3#32, 0x053c1c63#32, 0x000012b7#32, 0x2502bd03#32, 0x01400313#32, 0x41a30db3#32,
  0x000c8693#32, 0x000a0713#32, 0x00000793#32, 0x000d8813#32, 0x00100893#32, 0x914ff0ef#32, 0x000022b7#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x000c8693#32, 0x000a0713#32, 0x000d8793#32, 0x000d0813#32, 0x00100893#32, 0x8ecff0ef#32,
  0x01c0006f#32, 0x000c8693#32, 0x000a0713#32, 0x00000793#32,
  0x01400813#32, 0x00100893#32, 0x8d0ff0ef#32, 0x0005c2b7#32,
  0x005c1313#32, 0x006282b3#32, 0x20a2b023#32, 0x20b2b423#32, 0x20c2b823#32, 0x001b8b93#32, 0x00200293#32, 0xf25bece3#32,
  0x001b0b13#32, 0x00200293#32, 0xec5b64e3#32, 0x00400b13#32, 0x07c0006f#32, 0x00f4fb93#32, 0x004b9b93#32, 0x00000c13#32,
  0x01000c93#32, 0x018b82b3#32, 0x00529293#32, 0x005902b3#32, 0x0002b783#32, 0x0082b803#32, 0x0102b883#32, 0x00c41513#32,
  0x40056513#32, 0x010c1293#32, 0x00556533#32, 0x000a0593#32, 0x00000613#32, 0x00000693#32, 0x00000713#32, 0x804ff0ef#32, 0x08400693#32, 0xf99fe0ef#32, 0x0005c2b7#32, 0x005c1313#32, 0x006282b3#32, 0x20a2b023#32, 0x20b2b423#32, 0x20c2b823#32,
  0x001c0c13#32, 0xfb9c60e3#32, 0x01000b13#32, 0x00000b93#32, 0x417a8c33#32, 0xfffc0c13#32, 0x07013283#32, 0x00329293#32,
  0x01000337#32, 0x005302b3#32, 0x018282b3#32, 0x9602cc83#32, 0xfff00d13#32, 0x0009c663#32, 0x0179dd33#32, 0x001d4d13#32,
  0x00000d93#32, 0x0005c2b7#32, 0x005d9313#32, 0x006282b3#32, 0x2002b503#32, 0x2082b583#32, 0x2102b603#32, 0x00c41693#32,
  0x3006e693#32, 0x010d9293#32, 0x0056e6b3#32, 0x01cc1293#32, 0x0056e6b3#32, 0x07ad9863#32, 0x06d13c23#32, 0x000012b7#32,
  0x003c1313#32, 0x006282b3#32, 0x2402b383#32, 0x08713023#32, 0x407c8833#32, 0x09013423#32, 0x000a0713#32, 0x00000793#32,
  0x00000893#32, 0xf85fe0ef#32, 0x00241293#32, 0x018282b3#32, 0x00529293#32, 0x00002337#32, 0x005302b3#32, 0x0aa2b023#32,
  0x0ab2b423#32, 0x0ac2b823#32, 0x07813683#32, 0x000a0713#32, 0x08813783#32, 0x08013803#32, 0x00000893#32, 0xf4dfe0ef#32,
  0x0180006f#32, 0x000a0713#32, 0x00000793#32, 0x000c8813#32, 0x00000893#32, 0xf35fe0ef#32, 0x0005c2b7#32, 0x005d9313#32,
  0x006282b3#32, 0x40a2b023#32, 0x40b2b423#32, 0x40c2b823#32, 0x001d8d93#32, 0xf36de8e3#32, 0x001b5b13#32, 0x00000d93#32,
  0x0005c2b7#32, 0x006d9313#32, 0x006282b3#32, 0x4002b603#32, 0x4082b683#32, 0x4102b703#32, 0x4202b783#32, 0x4282b803#32,
  0x4302b883#32, 0x00c41513#32, 0x50056513#32, 0x010d9293#32, 0x00556533#32, 0x01cc1293#32, 0x00556533#32, 0x000a0593#32,
  0xe81fe0ef#32, 0x018462b3#32, 0x00029663#32, 0xe41fe0ef#32, 0x00c0006f#32, 0x08400693#32, 0xe05fe0ef#32, 0x0005c2b7#32,
  0x005d9313#32, 0x006282b3#32, 0x20a2b023#32, 0x20b2b423#32, 0x20c2b823#32, 0x001d8d93#32, 0xf96de4e3#32, 0x001b8b93#32,
  0xe75be8e3#32, 0x0005c2b7#32, 0x2002b303#32, 0x2082b383#32, 0x2102be03#32, 0x06813e83#32, 0x006eb023#32, 0x007eb423#32,
  0x01ceb823#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x09010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_build_owner : CodeAt signImage 0x2100#64 CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1088).take 272 = CODE_bgs_build_owner := by decide +kernel
  exact h ▸ List.take_prefix 272 (signImage.code.drop 1088)
def CODE_bgs_sign : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x00058437#32, 0x0005a4b7#32, 0x00200513#32, 0x000012b7#32, 0x2382b583#32,
  0x24028613#32, 0xb84ff0ef#32, 0x000012b7#32, 0x1d82b903#32, 0x1782b983#32, 0x00000a13#32, 0x10000a93#32, 0x00b00513#32,
  0x000a0593#32, 0x00000613#32, 0xfff00693#32, 0x012a1463#32, 0x00098693#32, 0x005a1713#32, 0x00e40733#32, 0xb45ff0ef#32,
  0x001a0a13#32, 0xfd5a6ce3#32, 0x00a00b13#32, 0x00100513#32, 0x000012b7#32, 0x003b1313#32, 0x006282b3#32, 0x1e02b583#32,
  0x00001637#32, 0x24060613#32, 0x3c5000ef#32, 0x003b1313#32, 0x000012b7#32, 0x006282b3#32, 0x1802b903#32, 0x1202b983#32,
  0x00000a13#32, 0x10000a93#32, 0x000b0513#32, 0x000a0593#32, 0x00040613#32, 0xfff00693#32, 0x012a1463#32, 0x00098693#32,
  0x005a1713#32, 0x00e48733#32, 0xad9ff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x00040293#32, 0x00048413#32, 0x00028493#32,
  0xfffb0b13#32, 0xf80b14e3#32, 0x00000513#32, 0x000012b7#32, 0x1e02b583#32, 0x24028613#32, 0x355000ef#32, 0x000012b7#32,
  0x1102b903#32, 0x1202b983#32, 0x00000a13#32, 0x01000a93#32, 0x0005cbb7#32, 0x00000513#32, 0x000a0593#32, 0x00040613#32,
  0xfff00693#32, 0x012a1463#32, 0x00098693#32, 0x005a1713#32, 0x00eb8733#32, 0xa6dff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32,
  0x000012b7#32, 0x0e02bc03#32, 0x00000a13#32, 0x01000a93#32, 0x00003b37#32, 0x0c0b0b13#32, 0x014952b3#32, 0x0012c293#32,
  0x00529293#32, 0x005b82b3#32, 0x005a1313#32, 0x006b0333#32, 0x0002b383#32, 0x0082be03#32, 0x0102be83#32, 0x00733023#32,
  0x01c33423#32, 0x01d33823#32, 0x001ada93#32, 0x00000993#32, 0x00699293#32, 0x005b82b3#32, 0x0002b603#32, 0x0082b683#32,
  0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x01099513#32, 0x60056513#32, 0x01ca1293#32, 0x00556533#32,
  0x000c0593#32, 0xbfdfe0ef#32, 0xbc5fe0ef#32, 0x00599293#32, 0x005b82b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32,
  0x00198993#32, 0xfb59e6e3#32, 0x001a0a13#32, 0x00300293#32, 0xf65a64e3#32, 0x00395293#32, 0x0012c293#32, 0x00529293#32,
  0x005b82b3#32, 0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x066b3023#32, 0x067b3423#32, 0x07cb3823#32, 0x000bb503#32,
  0x008bb583#32, 0x010bb603#32, 0x020bb683#32, 0x028bb703#32, 0x030bb783#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05010113#32,
  0x00008067#32
]
theorem codeAt_SG_bgs_sign : CodeAt signImage 0x2540#64 CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1360).take 161 = CODE_bgs_sign := by decide +kernel
  exact h ▸ List.take_prefix 161 (signImage.code.drop 1360)
def CODE_ht_subtree : List (BitVec 32) := [
  0x06051663#32, 0x01759c63#32, 0x000012b7#32, 0x3602b503#32, 0x3682b583#32, 0x3702b603#32, 0x00008067#32, 0xff010113#32,
  0x00113023#32, 0x0385f663#32, 0x00000693#32, 0x01659463#32, 0x00100693#32, 0x00058613#32, 0x000a0513#32, 0x000a8593#32,
  0x000c8713#32, 0x000d0793#32, 0xc0dfe0ef#32, 0x0140006f#32, 0x00058613#32, 0x000a0513#32, 0x000a8593#32, 0xe11fe0ef#32,
  0x00013083#32, 0x01010113#32, 0x00008067#32, 0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32,
  0x00050413#32, 0x00058493#32, 0xfff40513#32, 0x00100293#32, 0x00a29933#32, 0x00048593#32, 0xf69ff0ef#32, 0x02a13023#32,
  0x02b13423#32, 0x02c13823#32, 0xfff40513#32, 0x012485b3#32, 0xf51ff0ef#32, 0x00050793#32, 0x00058813#32, 0x00060893#32,
  0x02013603#32, 0x02813683#32, 0x03013703#32, 0x049b6463#32, 0x00191293#32, 0x005482b3#32, 0x025b7e63#32, 0xfff40313#32,
  0x00531313#32, 0x0005c3b7#32, 0x60038393#32, 0x00638333#32, 0x012482b3#32, 0x005b7a63#32, 0x00f33023#32, 0x01033423#32,
  0x01133823#32, 0x0100006f#32, 0x00c33023#32, 0x00d33423#32, 0x00e33823#32, 0x00ca1513#32, 0x20056513#32, 0x0084d2b3#32,
  0x01029293#32, 0x00556533#32, 0xfff40293#32, 0x01c29293#32, 0x00556533#32, 0x000a8593#32, 0xa25fe0ef#32, 0x9edfe0ef#32,
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_ht_subtree : CodeAt signImage 0x27c4#64 CODE_ht_subtree := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1521).take 86 = CODE_ht_subtree := by decide +kernel
  exact h ▸ List.take_prefix 86 (signImage.code.drop 1521)
def CODE_ht_leaf_skip : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x01051413#32, 0x000032b7#32, 0x00546433#32, 0x00000493#32, 0x00b00913#32, 0x000012b7#32, 0x00146313#32, 0x01c49393#32,
  0x00736333#32, 0x0062b023#32, 0x0002b423#32, 0x01003383#32, 0x01803e03#32, 0x0072b823#32, 0x01c2bc23#32, 0x0202b023#32,
  0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x04050613#32, 0x00000073#32,
  0x01063983#32, 0x01863a03#32, 0x00149a93#32, 0x00063503#32, 0x00863583#32, 0x00000613#32, 0x01ca9293#32, 0x005466b3#32,
  0x00000713#32, 0x00000793#32, 0x000012b7#32, 0x003a9313#32, 0x006282b3#32, 0x2602b383#32, 0x02a00e13#32, 0x407e0833#32,
  0x00100893#32, 0x989fe0ef#32, 0x0005d2b7#32, 0x005a9313#32, 0x006282b3#32, 0x80a2b023#32, 0x80b2b423#32, 0x80c2b823#32,
  0x001a8a93#32, 0x001af293#32, 0x00098513#32, 0x000a0593#32, 0xfa0292e3#32, 0x00148493#32, 0xf324eee3#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_ht_leaf_skip : CodeAt signImage 0x291c#64 CODE_ht_leaf_skip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1607).take 72 = CODE_ht_leaf_skip := by decide +kernel
  exact h ▸ List.take_prefix 72 (signImage.code.drop 1607)
def CODE_ht_sign : List (BitVec 32) := [
  0xf4010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x06a13423#32, 0x06b13823#32,
  0x06c13c23#32, 0x08d13023#32, 0x08e13423#32, 0x08f13823#32, 0x00000a13#32, 0x00fff2b7#32, 0x72028293#32, 0x007a1313#32,
  0x00628db3#32, 0x000012b7#32, 0x0e02b303#32, 0x000db383#32, 0x010dbe03#32, 0x01c383b3#32, 0x00735ab3#32, 0x003a1393#32,
  0x007282b3#32, 0x0e82bb03#32, 0x001b4b93#32, 0x008dbc03#32, 0x018dbc83#32, 0x020dbd03#32, 0xfffd0d13#32, 0x00300293#32,
  0x025a1263#32, 0x200b8293#32, 0x00529293#32, 0x00050337#32, 0x005302b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0x0200006f#32, 0x000a0513#32, 0x000a8593#32, 0x000b8613#32, 0x00000693#32, 0x000c8713#32, 0x000d0793#32, 0x901fe0ef#32,
  0x000012b7#32, 0x36a2b023#32, 0x36b2b423#32, 0x36c2b823#32, 0x030db603#32, 0xd91fe0ef#32, 0x000012b7#32, 0x004a1313#32,
  0x006282b3#32, 0x0aa2b023#32, 0x0ab2b423#32, 0x00060413#32, 0x06813303#32, 0x07013383#32, 0x07813e03#32, 0x08013e83#32,
  0x08813f03#32, 0x09013f83#32, 0x00001537#32, 0x01553423#32, 0x00653823#32, 0x00753c23#32, 0x03d53023#32, 0x03e53423#32,
  0x02053823#32, 0x02053c23#32, 0x008a1493#32, 0x0044e493#32, 0x00cb1293#32, 0x0054e4b3#32, 0x030e1293#32, 0x0054e4b3#32,
  0x031f9293#32, 0x0054e4b3#32, 0x00000913#32, 0x038db983#32, 0x040db283#32, 0x08513c23#32, 0x030db283#32, 0x0a513023#32,
  0x01891313#32, 0x0064e333#32, 0x00001537#32, 0x00653023#32, 0x00000293#32, 0x04000593#32, 0x04050613#32, 0x00000073#32,
  0x00063503#32, 0x00863583#32, 0x01063603#32, 0x048db683#32, 0x050db703#32, 0x058db783#32, 0xc69fe0ef#32, 0x09813283#32,
  0x00557863#32, 0x0a013303#32, 0x026573b3#32, 0x00838a63#32, 0x00190913#32, 0xfb3966e3#32, 0x000a0513#32, 0x1c80006f#32,
  0x000012b7#32, 0x003a1313#32, 0x006282b3#32, 0x0722b823#32, 0x000a0513#32, 0x8c0ff0ef#32, 0x00300293#32, 0x0c5a0263#32,
  0x000db403#32, 0xfff40493#32, 0x00100293#32, 0x00929933#32, 0x00048513#32, 0x00000593#32, 0xb71ff0ef#32, 0x06a13423#32,
  0x06b13823#32, 0x06c13c23#32, 0x00048513#32, 0x00090593#32, 0xb59ff0ef#32, 0x08a13023#32, 0x08b13423#32, 0x08c13823#32,
  0x00549293#32, 0x0005c337#32, 0x005302b3#32, 0x012b7a63#32, 0x60a2b023#32, 0x60b2b423#32, 0x60c2b823#32, 0x01c0006f#32,
  0x06813383#32, 0x07013e03#32, 0x07813e83#32, 0x6072b023#32, 0x61c2b423#32, 0x61d2b823#32, 0x078db283#32, 0x00529293#32,
  0x00002337#32, 0x005302b3#32, 0x0005c337#32, 0x62030313#32, 0x00100393#32, 0x00033e03#32, 0x00833e83#32, 0x01033f03#32,
  0x01c2b023#32, 0x01d2b423#32, 0x01e2b823#32, 0x02028293#32, 0x02030313#32, 0x00138393#32, 0xfc83eee3#32, 0x0580006f#32,
  0x000b0513#32, 0xc1dff0ef#32, 0x200b0293#32, 0x0012d293#32, 0x00003337#32, 0x48030313#32, 0x000503b7#32, 0x00700e13#32,
  0x0012ce93#32, 0x005e9e93#32, 0x01d38eb3#32, 0x000eb503#32, 0x008eb583#32, 0x010eb603#32, 0x00a33023#32, 0x00b33423#32,
  0x00c33823#32, 0x0012d293#32, 0x02030313#32, 0xfffe0e13#32, 0xfc0e18e3#32, 0x000012b7#32, 0x3102b303#32, 0x00531393#32,
  0x0005de37#32, 0x800e0e13#32, 0x007e03b3#32, 0x001a0e93#32, 0x005e9e93#32, 0x00002f37#32, 0x01df0eb3#32, 0x0003b503#32,
  0x0083b583#32, 0x0103b603#32, 0x00aeb023#32, 0x00beb423#32, 0x00ceb823#32, 0x070dbe83#32, 0x005e9e93#32, 0x01df0eb3#32,
  0x00000393#32, 0x02638463#32, 0x00539f93#32, 0x01fe0fb3#32, 0x000fb503#32, 0x008fb583#32, 0x010fb603#32, 0x00aeb023#32,
  0x00beb423#32, 0x00ceb823#32, 0x020e8e93#32, 0x00138393#32, 0xfd93eae3#32, 0x001a0a13#32, 0x00400293#32, 0xca5a6ce3#32,
  0xfff00513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x0c010113#32, 0x00008067#32
]
theorem codeAt_SG_ht_sign : CodeAt signImage 0x2a3c#64 CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1679).take 248 = CODE_ht_sign := by decide +kernel
  exact h ▸ List.take_prefix 248 (signImage.code.drop 1679)
def CODE_pack_sig : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x000029b7#32, 0xa0098993#32, 0x000012b7#32, 0x0702b303#32, 0x0069b023#32, 0x0782b303#32,
  0x0069b423#32, 0x0802b303#32, 0x0069b823#32, 0x0882b303#32, 0x0069bc23#32, 0x0982b303#32, 0x02835313#32, 0x0269b023#32,
  0x0a82b303#32, 0x02835313#32, 0x0269b423#32, 0x0b82b303#32, 0x02835313#32, 0x0269b823#32, 0x0c82b303#32, 0x02835313#32,
  0x0269bc23#32, 0x0d82b303#32, 0x02835313#32, 0x0469b023#32, 0x05000413#32, 0x00000493#32, 0x08600913#32, 0x00002a37#32,
  0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00040513#32, 0x000a3583#32, 0x00800613#32, 0x9dcff0ef#32, 0x00840513#32,
  0x008a3583#32, 0x00700613#32, 0x9ccff0ef#32, 0x008a3283#32, 0x010a3303#32, 0x0382d393#32, 0x0013f393#32, 0x04000e13#32,
  0x01c4f863#32, 0x009393b3#32, 0x007b6b33#32, 0x0280006f#32, 0x08000e13#32, 0x01c4fa63#32, 0xfc048e13#32, 0x01c393b3#32,
  0x007bebb3#32, 0x0100006f#32, 0xf8048e13#32, 0x01c393b3#32, 0x007aeab3#32, 0x0392d393#32, 0x00731e13#32, 0x01c3e3b3#32,
  0x00a48e13#32, 0x003e1e13#32, 0x01c98e33#32, 0x007e3023#32, 0x00f40413#32, 0x020a0a13#32, 0x00148493#32, 0xf724e8e3#32,
  0x00000493#32, 0x02500913#32, 0x00040513#32, 0x000a3583#32, 0x00800613#32, 0x940ff0ef#32, 0x00840513#32, 0x008a3583#32,
  0x00700613#32, 0x930ff0ef#32, 0x008a3283#32, 0x0382d293#32, 0x09048313#32, 0x00331313#32, 0x00698333#32, 0x00533023#32,
  0x00f40413#32, 0x020a0a13#32, 0x00148493#32, 0xfb24eee3#32, 0x00000493#32, 0x00500913#32, 0x00001a37#32, 0x090a0a13#32,
  0x00040513#32, 0x000a3583#32, 0x00800613#32, 0x8e8ff0ef#32, 0x00840513#32, 0x008a3583#32, 0x00500613#32, 0x8d8ff0ef#32,
  0x00d40413#32, 0x010a0a13#32, 0x00148493#32, 0xfd24eae3#32, 0x00040513#32, 0xf80a3583#32, 0x00800613#32, 0x8b8ff0ef#32,
  0x00840513#32, 0xf88a3583#32, 0x00400613#32, 0x8a8ff0ef#32, 0xf88a3283#32, 0x0202d293#32, 0x0012f293#32, 0x00629293#32,
  0x005aeab3#32, 0x0559b423#32, 0x00c40513#32, 0x000b0593#32, 0x00800613#32, 0x880ff0ef#32, 0x01440513#32, 0x000b8593#32,
  0x874ff0ef#32, 0x01c40413#32, 0x000022b7#32, 0x80028293#32, 0x16028313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x08400293#32, 0x5a09b303#32, 0x02530333#32, 0x5989b383#32, 0x007305b3#32, 0x00004537#32, 0x41050513#32, 0x850ff0ef#32,
  0x02800493#32,
  0x12188937#32, 0x10090913#32, 0x00249293#32, 0x00f28293#32, 0x00329293#32, 0x005982b3#32, 0x08400313#32,
  0x0182b583#32, 0x026585b3#32, 0x0102b383#32, 0x007585b3#32, 0x026585b3#32, 0x0082b383#32, 0x007585b3#32, 0x026585b3#32,
  0x0002b383#32, 0x007585b3#32, 0x00090513#32, 0x800ff0ef#32, 0xfff48493#32, 0xfa04dce3#32, 0x08900293#32, 0x0709b583#32,
  0x025585b3#32, 0x0689b303#32, 0x006585b3#32, 0x00005537#32, 0x95150513#32, 0xfd9fe0ef#32, 0x08900293#32, 0x0609b583#32,
  0x025585b3#32, 0x0589b303#32, 0x006585b3#32, 0x025585b3#32, 0x0509b303#32, 0x006585b3#32, 0x00274537#32, 0xc5950513#32,
  0xfadfe0ef#32, 0x00900493#32, 0x01000937#32, 0xae090913#32, 0x00349293#32, 0x00590333#32, 0x00033503#32, 0x00598333#32,
  0x00033583#32, 0xf89fe0ef#32, 0xfff48493#32, 0xfe04d2e3#32, 0x000024b7#32, 0x80048493#32, 0x14848913#32, 0x00040513#32,
  0x0004b583#32, 0x00400613#32, 0xf4dfe0ef#32, 0x00440413#32, 0x00848493#32, 0xff24e4e3#32, 0x00040513#32, 0x0004b583#32,
  0x00200613#32, 0xf31fe0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0xe14ff06f#32
]
theorem codeAt_SG_pack_sig : CodeAt signImage 0x2e1c#64 CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1927).take 228 = CODE_pack_sig := by decide +kernel
  exact h ▸ List.take_prefix 228 (signImage.code.drop 1927)

/-- Shared two-word epilogue tail `addi sp, sp, 80 ; ret` at the end of `bgs_sign`; `pack_sig` tail-jumps here. -/
abbrev SG_PC_ps_tail : BitVec 64 := 0x27bc#64
def CODE_ps_tail : List (BitVec 32) := [0x05010113#32, 0x00008067#32]
theorem codeAt_SG_ps_tail : CodeAt signImage 0x27bc#64 CODE_ps_tail := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1519).take 2 = CODE_ps_tail := by decide +kernel
  exact h ▸ List.take_prefix 2 (signImage.code.drop 1519)

def CODE_cw_wsearch_SG : List (BitVec 32) := [
  0x00200293#32, 0x04557c63#32, 0x01000337#32, 0xb3030313#32, 0x19200e13#32, 0x00050663#32, 0x32630313#32, 0x0d400e13#32,
  0x00000393#32, 0x00100f93#32, 0x407e0eb3#32, 0x03fe8663#32, 0x01c38eb3#32, 0x001ede93#32, 0x001e9f13#32, 0x01e30f33#32,
  0x000f5f03#32, 0x01e5e663#32, 0x000e8393#32, 0xfddff06f#32, 0x000e8e13#32, 0xfd5ff06f#32, 0x00038593#32, 0xf00fe06f#32
]
theorem codeAt_SG_cw_wsearch : CodeAt signImage 0x31ac#64 CODE_cw_wsearch_SG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2155).take 24 = CODE_cw_wsearch_SG := by decide +kernel
  exact h ▸ List.take_prefix 24 (signImage.code.drop 2155)

end ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
