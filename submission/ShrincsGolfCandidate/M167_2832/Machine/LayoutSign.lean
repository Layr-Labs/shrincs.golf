import ShrincsGolfCandidate.M167_2832.Machine.LayoutVerify

namespace ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Images ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! ### SG labels and function `CodeAt` slices -/
abbrev SG_PC_sg_start : BitVec 64 := 0x1000#64
abbrev SG_PC_sg_prep_hbuf : BitVec 64 := 0x1100#64
abbrev SG_PC_sg_trial_loop : BitVec 64 := 0x1130#64
abbrev SG_PC_sg_chk_tgt0 : BitVec 64 := 0x117c#64
abbrev SG_PC_sg_chk_memo : BitVec 64 := 0x1180#64
abbrev SG_PC_sg_rem0 : BitVec 64 := 0x1208#64
abbrev SG_PC_sg_rem_st : BitVec 64 := 0x1210#64
abbrev SG_PC_sg_chk_fl2 : BitVec 64 := 0x1264#64
abbrev SG_PC_sg_rej_inc : BitVec 64 := 0x1298#64
abbrev SG_PC_sg_trial_next : BitVec 64 := 0x12b0#64
abbrev SG_PC_sg_fail : BitVec 64 := 0x12b8#64
abbrev SG_PC_sg_success : BitVec 64 := 0x12c4#64
abbrev SG_PC_hout_node_c1 : BitVec 64 := 0x12d4#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x1304#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x1338#64
abbrev SG_PC_run_chain : BitVec 64 := 0x1388#64
abbrev SG_PC_rc_init_w0 : BitVec 64 := 0x13cc#64
abbrev SG_PC_rc_loop : BitVec 64 := 0x13dc#64
abbrev SG_PC_rc_done : BitVec 64 := 0x1434#64
abbrev SG_PC_ht_leaf : BitVec 64 := 0x1438#64
abbrev SG_PC_htl_zbuf : BitVec 64 := 0x148c#64
abbrev SG_PC_htl_chain_loop : BitVec 64 := 0x14bc#64
abbrev SG_PC_pis_starts : BitVec 64 := 0x1574#64
abbrev SG_PC_ht_pad_leaf : BitVec 64 := 0x1688#64
abbrev SG_PC_htpl_zbuf : BitVec 64 := 0x16fc#64
abbrev SG_PC_build_l3_heap : BitVec 64 := 0x1768#64
abbrev SG_PC_bl3_leaf_loop : BitVec 64 := 0x179c#64
abbrev SG_PC_bl3_pad : BitVec 64 := 0x17c0#64
abbrev SG_PC_bl3_store_leaf : BitVec 64 := 0x17d0#64
abbrev SG_PC_bl3_lvl_loop : BitVec 64 := 0x17f8#64
abbrev SG_PC_bl3_idx_loop : BitVec 64 := 0x17fc#64
abbrev SG_PC_bl3_done : BitVec 64 := 0x184c#64
abbrev SG_PC_divmod_144_nhtx : BitVec 64 := 0x184c#64
abbrev SG_PC_dm144_sub : BitVec 64 := 0x188c#64
abbrev SG_PC_dm144_done : BitVec 64 := 0x18a0#64
abbrev SG_PC_divmod_128_64 : BitVec 64 := 0x18b0#64
abbrev SG_PC_dm128_loop : BitVec 64 := 0x18c0#64
abbrev SG_PC_dm128_skip : BitVec 64 := 0x18e0#64
abbrev SG_PC_unrank_cw : BitVec 64 := 0x18f8#64
abbrev SG_PC_ucw_i_loop : BitVec 64 := 0x1920#64
abbrev SG_PC_ucw_lim_ok : BitVec 64 := 0x1930#64
abbrev SG_PC_ucw_d_loop : BitVec 64 := 0x1940#64
abbrev SG_PC_ucw_pick : BitVec 64 := 0x195c#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x1978#64
abbrev SG_PC_chm_fail : BitVec 64 := 0x1a00#64
abbrev SG_PC_decode_hmsg_fields : BitVec 64 := 0x1a08#64
abbrev SG_PC_dhf_lf_loop : BitVec 64 := 0x1ad4#64
abbrev SG_PC_dhf_ow_loop : BitVec 64 := 0x1b18#64
abbrev SG_PC_dhf_rk2_loop : BitVec 64 := 0x1b68#64
abbrev SG_PC_dhf_rk3_loop : BitVec 64 := 0x1b88#64
abbrev SG_PC_build_dp0_only : BitVec 64 := 0x1ba0#64
abbrev SG_PC_dp0_k_loop : BitVec 64 := 0x1bb8#64
abbrev SG_PC_dp0_maxs_ok : BitVec 64 := 0x1bcc#64
abbrev SG_PC_dp0_s_loop : BitVec 64 := 0x1bec#64
abbrev SG_PC_build_cum_a : BitVec 64 := 0x1c7c#64
abbrev SG_PC_bcuma_loop : BitVec 64 := 0x1cb8#64
abbrev SG_PC_unrank_wots_mitm : BitVec 64 := 0x1d34#64
abbrev SG_PC_uwm_bsearch : BitVec 64 := 0x1d7c#64
abbrev SG_PC_uwm_bs_lo : BitVec 64 := 0x1dac#64
abbrev SG_PC_uwm_bs_hi : BitVec 64 := 0x1db4#64
abbrev SG_PC_uwm_bs_done : BitVec 64 := 0x1dbc#64
abbrev SG_PC_uwm_shape_b : BitVec 64 := 0x1e28#64
abbrev SG_PC_uwm_sb_loop : BitVec 64 := 0x1e4c#64
abbrev SG_PC_uwm_sb_sub0 : BitVec 64 := 0x1e78#64
abbrev SG_PC_uwm_sb_sub1 : BitVec 64 := 0x1ea8#64
abbrev SG_PC_uwm_sb_hit0 : BitVec 64 := 0x1ed0#64
abbrev SG_PC_uwm_sb_hit1 : BitVec 64 := 0x1ee4#64
abbrev SG_PC_uwm_have_split : BitVec 64 := 0x1ef4#64
abbrev SG_PC_uwm_L_i : BitVec 64 := 0x1f14#64
abbrev SG_PC_uwm_L_d : BitVec 64 := 0x1f44#64
abbrev SG_PC_uwm_L_pick_b : BitVec 64 := 0x1f5c#64
abbrev SG_PC_uwm_L_not_b : BitVec 64 := 0x1f64#64
abbrev SG_PC_uwm_L_c1 : BitVec 64 := 0x1f70#64
abbrev SG_PC_uwm_L_cmp : BitVec 64 := 0x1f7c#64
abbrev SG_PC_uwm_L_d_next : BitVec 64 := 0x1f84#64
abbrev SG_PC_uwm_L_picked : BitVec 64 := 0x1f94#64
abbrev SG_PC_uwm_R_i : BitVec 64 := 0x1fbc#64
abbrev SG_PC_uwm_R_d : BitVec 64 := 0x1fec#64
abbrev SG_PC_uwm_R_pick_b : BitVec 64 := 0x2004#64
abbrev SG_PC_uwm_R_not_b : BitVec 64 := 0x200c#64
abbrev SG_PC_uwm_R_cmp : BitVec 64 := 0x2024#64
abbrev SG_PC_uwm_R_d_next : BitVec 64 := 0x202c#64
abbrev SG_PC_uwm_R_picked : BitVec 64 := 0x203c#64
abbrev SG_PC_uwm_s1i_scan : BitVec 64 := 0x2064#64
abbrev SG_PC_uwm_s1i_loop : BitVec 64 := 0x206c#64
abbrev SG_PC_uwm_s1i_found : BitVec 64 := 0x2088#64
abbrev SG_PC_uwm_s1i_store : BitVec 64 := 0x208c#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x2098#64
abbrev SG_PC_slb_loop : BitVec 64 := 0x209c#64
abbrev SG_PC_mal_loop : BitVec 64 := 0x20b0#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x20b0#64
abbrev SG_PC_bbo_chk11 : BitVec 64 := 0x20f4#64
abbrev SG_PC_bbo_sh_ok : BitVec 64 := 0x2104#64
abbrev SG_PC_bbo_r11_p : BitVec 64 := 0x2114#64
abbrev SG_PC_bbo_r11_j : BitVec 64 := 0x2178#64
abbrev SG_PC_bbo_r11_s1 : BitVec 64 := 0x2198#64
abbrev SG_PC_bbo_r11_s_ok : BitVec 64 := 0x21a0#64
abbrev SG_PC_bbo_r11_full : BitVec 64 := 0x2210#64
abbrev SG_PC_bbo_r11_st : BitVec 64 := 0x2228#64
abbrev SG_PC_bbo_gl_leaves : BitVec 64 := 0x2264#64
abbrev SG_PC_bbo_gl_loop : BitVec 64 := 0x2274#64
abbrev SG_PC_bbo_climb_init : BitVec 64 := 0x22e4#64
abbrev SG_PC_bbo_k_loop : BitVec 64 := 0x22e8#64
abbrev SG_PC_bbo_sib_ok : BitVec 64 := 0x231c#64
abbrev SG_PC_bbo_j_loop : BitVec 64 := 0x2320#64
abbrev SG_PC_bbo_j_full : BitVec 64 := 0x23d0#64
abbrev SG_PC_bbo_j_st : BitVec 64 := 0x23e4#64
abbrev SG_PC_bbo_p_loop : BitVec 64 := 0x2410#64
abbrev SG_PC_bbo_p_c1 : BitVec 64 := 0x246c#64
abbrev SG_PC_bbo_p_st : BitVec 64 := 0x2474#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x24cc#64
abbrev SG_PC_bs_r11_loop : BitVec 64 := 0x2514#64
abbrev SG_PC_bs_r11_act_ok : BitVec 64 := 0x252c#64
abbrev SG_PC_bs_mid_round : BitVec 64 := 0x2544#64
abbrev SG_PC_bs_mid_ow : BitVec 64 := 0x2594#64
abbrev SG_PC_bs_mid_act_ok : BitVec 64 := 0x25ac#64
abbrev SG_PC_bs_r0_loop : BitVec 64 := 0x2610#64
abbrev SG_PC_bs_r0_act_ok : BitVec 64 := 0x2628#64
abbrev SG_PC_bs_mk_lvl : BitVec 64 := 0x2658#64
abbrev SG_PC_bs_mk_p : BitVec 64 := 0x2690#64
abbrev SG_PC_ht_subtree : BitVec 64 := 0x2740#64
abbrev SG_PC_hts_not_pre : BitVec 64 := 0x2760#64
abbrev SG_PC_hts_leaf_call : BitVec 64 := 0x2778#64
abbrev SG_PC_hts_pad : BitVec 64 := 0x2794#64
abbrev SG_PC_hts_base_ret : BitVec 64 := 0x27a4#64
abbrev SG_PC_hts_rec : BitVec 64 := 0x27b0#64
abbrev SG_PC_hts_auth_l : BitVec 64 := 0x283c#64
abbrev SG_PC_hts_no_auth : BitVec 64 := 0x2848#64
abbrev SG_PC_ht_leaf_skip : BitVec 64 := 0x2880#64
abbrev SG_PC_hls_loop : BitVec 64 := 0x2924#64
abbrev SG_PC_unrank_chk : BitVec 64 := 0x2924#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x2984#64
abbrev SG_PC_hs_layer_loop : BitVec 64 := 0x29a8#64
abbrev SG_PC_hs_auth0_leaf : BitVec 64 := 0x2a1c#64
abbrev SG_PC_hs_auth0_ready : BitVec 64 := 0x2a38#64
abbrev SG_PC_hs_grind_loop : BitVec 64 := 0x2ae0#64
abbrev SG_PC_hs_grind_next : BitVec 64 := 0x2b34#64
abbrev SG_PC_hs_grind_hit : BitVec 64 := 0x2b44#64
abbrev SG_PC_hs_top_auth_l : BitVec 64 := 0x2bcc#64
abbrev SG_PC_hs_copy_auth : BitVec 64 := 0x2be4#64
abbrev SG_PC_hs_ca_loop : BitVec 64 := 0x2c00#64
abbrev SG_PC_hs_do_l3 : BitVec 64 := 0x2c2c#64
abbrev SG_PC_hs_l3_auth_loop : BitVec 64 := 0x2c4c#64
abbrev SG_PC_hs_split_chains : BitVec 64 := 0x2c80#64
abbrev SG_PC_hs_sc_loop : BitVec 64 := 0x2c84#64
abbrev SG_PC_hs_sc_skip : BitVec 64 := 0x2c84#64
abbrev SG_PC_hs_ret : BitVec 64 := 0x2c84#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x2c84#64
abbrev SG_PC_ps_r0c_loop : BitVec 64 := 0x2d1c#64
abbrev SG_PC_ps_b120_ge64 : BitVec 64 := 0x2d60#64
abbrev SG_PC_ps_b120_ge128 : BitVec 64 := 0x2d78#64
abbrev SG_PC_ps_b120_done : BitVec 64 := 0x2d84#64
abbrev SG_PC_ps_r0m_loop : BitVec 64 := 0x2db8#64
abbrev SG_PC_ps_r1_loop : BitVec 64 := 0x2e0c#64
abbrev SG_PC_ps_zlimbs : BitVec 64 := 0x2e0c#64
abbrev SG_PC_ps_167_loop : BitVec 64 := 0x2e0c#64
abbrev SG_PC_ps_head_loop : BitVec 64 := 0x2e0c#64
abbrev SG_PC_cw_wsearch : BitVec 64 := 0x2e0c#64
abbrev SG_PC_ps_store_limbs : BitVec 64 := 0x2e0c#64

def CODE_sg_start : List (BitVec 32) := [
  0x70d010ef#32, 0x00050437#32, 0x010004b7#32, 0x90048493#32, 0x0304b903#32, 0x000019b7#32, 0x38098993#32, 0x04043503#32,
  0x04843583#32, 0x00090613#32, 0x089000ef#32, 0x00c9b023#32, 0x00a9b823#32, 0x00b9bc23#32, 0x06043503#32, 0x06843583#32,
  0x00090613#32, 0x06d000ef#32, 0x00c9b423#32, 0x02a9b023#32, 0x02b9b423#32, 0x00010537#32, 0x00b00593#32, 0x02b00613#32,
  0x19200693#32, 0x33d000ef#32, 0x00028537#32, 0x00b00593#32, 0x04100613#32, 0x20b00693#32, 0x329000ef#32, 0x401000ef#32,
  0x00001537#32, 0x00200293#32, 0x00553023#32, 0x00003303#32, 0x00803383#32, 0x00653423#32, 0x00753823#32, 0x03003303#32,
  0x00653c23#32, 0x03803303#32, 0x02653023#32, 0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32, 0x02053c23#32,
  0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00063403#32, 0x00863483#32, 0x02149493#32,
  0x0214d493#32, 0x00000913#32, 0x040009b7#32, 0x00000a13#32, 0x00001ab7#32, 0x380a8a93#32, 0x000abb03#32, 0x008abb83#32,
  0x00001537#32, 0x00300293#32, 0x00553023#32, 0x03003303#32, 0x00653c23#32, 0x03803303#32, 0x02653023#32, 0x04003303#32,
  0x02653423#32, 0x04803303#32, 0x02653823#32, 0x02053c23#32, 0x01240333#32, 0x008333b3#32, 0x007483b3#32, 0x02139393#32,
  0x0213d393#32, 0x00001537#32, 0x00653423#32, 0x00753823#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32,
  0x00000073#32, 0x015000ef#32, 0x14050463#32, 0x00865293#32, 0x00029663#32, 0x13759e63#32, 0x0080006f#32, 0x13659a63#32,
  0x00665313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32, 0x00ce5e33#32, 0x001e7e13#32, 0x100e1a63#32,
  0x00961e93#32, 0x00deeeb3#32, 0x006ed313#32, 0x00331313#32, 0x000613b7#32, 0x00638333#32, 0x00033e03#32, 0x01de5e33#32,
  0x001e7e13#32, 0x0e0e1663#32, 0x00060c13#32, 0x00068c93#32, 0x01240333#32, 0x008333b3#32, 0x007483b3#32, 0x02139393#32,
  0x0213d393#32, 0x000012b7#32, 0x06028293#32, 0x0062b023#32, 0x0072b423#32, 0x008c5293#32, 0x00029863#32, 0x020ab303#32,
  0x028ab383#32, 0x00c0006f#32, 0x010ab303#32, 0x018ab383#32, 0x000012b7#32, 0x09028293#32, 0x0062b023#32, 0x0072b423#32,
  0x00058513#32, 0x7e4000ef#32, 0x2a4010ef#32, 0x758010ef#32, 0x08054a63#32, 0x00300293#32, 0x02551663#32, 0x006c5313#32,
  0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32, 0x00100e93#32, 0x018e9eb3#32, 0x01de6e33#32, 0x01c33023#32,
  0x0380006f#32, 0x00200293#32, 0x02551863#32, 0x009c1e93#32, 0x019eeeb3#32, 0x006ed313#32, 0x00331313#32, 0x000613b7#32,
  0x00638333#32, 0x00033e03#32, 0x00100f13#32, 0x01df1f33#32, 0x01ee6e33#32, 0x01c33023#32, 0x001a0a13#32, 0x01900293#32,
  0x0142ec63#32, 0x00190913#32, 0xe5396ce3#32, 0x00c0006f#32, 0x00190913#32, 0xe7396ee3#32, 0x00100293#32, 0x00100513#32,
  0x00000073#32, 0x1c1010ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32]
theorem codeAt_SG_sg_start : CodeAt signImage 0x1000#64 CODE_sg_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 181 = CODE_sg_start := by decide +kernel
  exact h ▸ List.take_prefix 181 (signImage.code.drop 0)
theorem codeAt_SG_hout_node_c1 : CodeAt signImage 0x12d4#64 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 181).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (signImage.code.drop 181)
theorem codeAt_SG_hout_nodem : CodeAt signImage 0x1304#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 193).take 13 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 193)
theorem codeAt_SG_hash_merge_m : CodeAt signImage 0x1338#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 206).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (signImage.code.drop 206)
theorem codeAt_SG_run_chain : CodeAt signImage 0x1388#64 CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 226).take 44 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 44 (signImage.code.drop 226)
theorem codeAt_SG_ht_leaf : CodeAt signImage 0x1438#64 CODE_ht_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 270).take 79 = CODE_ht_leaf := by decide +kernel
  exact h ▸ List.take_prefix 79 (signImage.code.drop 270)
theorem codeAt_SG_pis_starts : CodeAt signImage 0x1574#64 CODE_pis_starts := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 349).take 69 = CODE_pis_starts := by decide +kernel
  exact h ▸ List.take_prefix 69 (signImage.code.drop 349)
theorem codeAt_SG_ht_pad_leaf : CodeAt signImage 0x1688#64 CODE_ht_pad_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 418).take 56 = CODE_ht_pad_leaf := by decide +kernel
  exact h ▸ List.take_prefix 56 (signImage.code.drop 418)
theorem codeAt_SG_build_l3_heap : CodeAt signImage 0x1768#64 CODE_build_l3_heap := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 474).take 57 = CODE_build_l3_heap := by decide +kernel
  exact h ▸ List.take_prefix 57 (signImage.code.drop 474)
theorem codeAt_SG_divmod_144_nhtx : CodeAt signImage 0x184c#64 CODE_divmod_144_nhtx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 531).take 25 = CODE_divmod_144_nhtx := by decide +kernel
  exact h ▸ List.take_prefix 25 (signImage.code.drop 531)
theorem codeAt_SG_divmod_128_64 : CodeAt signImage 0x18b0#64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 556).take 18 = CODE_divmod_128_64 := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 556)
theorem codeAt_SG_unrank_cw : CodeAt signImage 0x18f8#64 CODE_unrank_cw := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 574).take 32 = CODE_unrank_cw := by decide +kernel
  exact h ▸ List.take_prefix 32 (signImage.code.drop 574)
/-- Sign-image copy of `CODE_check_hmsg`: it also returns the layer-3 and layer-2 leaf indices. -/
def CODE_check_hmsg_SG : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x01000337#32, 0x90030313#32, 0x0082b703#32, 0x00675713#32, 0x00033383#32, 0x06777663#32,
  0x0102b783#32, 0x01033e83#32, 0x03d75f33#32, 0x01833f83#32, 0x03f7d8b3#32, 0x02033383#32, 0x027f0f33#32, 0x011f0f33#32,
  0x02833e03#32, 0x05cf7263#32, 0x03033f83#32, 0x03ff75b3#32, 0x03d773b3#32, 0x03833e03#32, 0x03c3f3b3#32, 0x38400e93#32,
  0x03d3d3b3#32, 0x0002bf03#32, 0x013f5f93#32, 0x001fff93#32, 0x00139393#32, 0x01f3e633#32, 0x00af5693#32, 0x1ff6f693#32,
  0x00100513#32, 0x00008067#32, 0x00000513#32, 0x00008067#32]
theorem codeAt_SG_check_hmsg : CodeAt signImage 0x1978#64 CODE_check_hmsg_SG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 606).take 36 = CODE_check_hmsg_SG := by decide +kernel
  exact h ▸ List.take_prefix 36 (signImage.code.drop 606)
theorem codeAt_SG_decode_hmsg_fields : CodeAt signImage 0x1a08#64 CODE_decode_hmsg_fields := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 642).take 102 = CODE_decode_hmsg_fields := by decide +kernel
  exact h ▸ List.take_prefix 102 (signImage.code.drop 642)
theorem codeAt_SG_build_dp0_only : CodeAt signImage 0x1ba0#64 CODE_build_dp0_only := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 744).take 55 = CODE_build_dp0_only := by decide +kernel
  exact h ▸ List.take_prefix 55 (signImage.code.drop 744)
theorem codeAt_SG_build_cum_a : CodeAt signImage 0x1c7c#64 CODE_build_cum_a := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 799).take 46 = CODE_build_cum_a := by decide +kernel
  exact h ▸ List.take_prefix 46 (signImage.code.drop 799)
/-- Sign-image copy of `CODE_unrank_wots_mitm` (prologue/epilogue use the shared millicode `SgMilli`). -/
def CODE_unrank_wots_mitm_SG : List (BitVec 32) := [
  0xf9010113#32, 0x248012ef#32, 0x00fff2b7#32, 0x70028293#32, 0x00751313#32, 0x006282b3#32, 0x0182b403#32, 0x0202b483#32,
  0x0282b903#32, 0x0602b983#32, 0x0682ba03#32, 0x41440ab3#32, 0xffe48b13#32, 0x00200313#32, 0x0a650e63#32, 0x00000293#32,
  0x32600313#32, 0x000403b7#32, 0x40530e33#32, 0x00100e93#32, 0x03de0c63#32, 0x00628e33#32, 0x001e5e13#32, 0x004e1e93#32,
  0x01d38eb3#32, 0x000ebf03#32, 0x008ebf83#32, 0x01f66a63#32, 0x01f61463#32, 0x01e5e663#32, 0x000e0293#32, 0xfcdff06f#32,
  0x000e0313#32, 0xfc5ff06f#32, 0x0012db93#32, 0x0012fc13#32, 0x00429e93#32, 0x01d38eb3#32, 0x000ebf03#32, 0x008ebf83#32,
  0x01e5be33#32, 0x41e58533#32, 0x41f605b3#32, 0x41c585b3#32, 0x417902b3#32, 0x00026337#32, 0x20030313#32, 0x00329393#32,
  0x00730333#32, 0x00033603#32, 0x0e0c1c63#32, 0x416282b3#32, 0x00329293#32, 0x00024337#32, 0x20030313#32, 0x00530333#32,
  0x00033383#32, 0x00b00e13#32, 0x03c383b3#32, 0x00760633#32, 0x0d00006f#32, 0x00000b93#32, 0x0003a2b7#32, 0x20028293#32,
  0x00038337#32, 0x00830313#32, 0x0003f3b7#32, 0x25838393#32, 0x0003de37#32, 0x060e0e13#32, 0x0002b683#32, 0x0003b703#32,
  0x000e3783#32, 0x00b00813#32, 0x030787b3#32, 0x00f707b3#32, 0x02f68833#32, 0x02f6b8b3#32, 0x07166263#32, 0x01161463#32,
  0x0505ee63#32, 0x0105beb3#32, 0x410585b3#32, 0x41160633#32, 0x41d60633#32, 0x00033683#32, 0x00900813#32, 0x030686b3#32,
  0x02e68833#32, 0x02e6b8b3#32, 0x05166463#32, 0x01161463#32, 0x0505e063#32, 0x0105beb3#32, 0x410585b3#32, 0x41160633#32,
  0x41d60633#32, 0x001b8b93#32, 0x00828293#32, 0x00830313#32, 0xff838393#32, 0xff8e0e13#32, 0xf81ff06f#32, 0x00000c13#32,
  0x00058513#32, 0x00060593#32, 0x00078613#32, 0x0140006f#32, 0x00100c13#32, 0x00058513#32, 0x00060593#32, 0x00070613#32,
  0x9bdff0ef#32, 0x00050c93#32, 0x00060d13#32, 0x000b8513#32, 0x000c0593#32, 0x00000613#32, 0x00001db7#32, 0x260d8d93#32,
  0x40ca06b3#32, 0xfff68693#32, 0x00d69293#32, 0x005982b3#32, 0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x000023b7#32,
  0x40728333#32, 0x003b1393#32, 0x40730333#32, 0x00000713#32, 0x03671063#32, 0x02058e63#32, 0x0002be03#32, 0x01cce663#32,
  0x41cc8cb3#32, 0x02c0006f#32, 0x00000593#32, 0x0340006f#32, 0x00059663#32, 0x0002be03#32, 0x0100006f#32, 0x00068a63#32,
  0x00033e03#32, 0x02de0e33#32, 0x01ccec63#32, 0x41cc8cb3#32, 0x00170713#32, 0xff828293#32, 0xff830313#32, 0xfb5ff06f#32,
  0x00361e93#32, 0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32, 0x00160613#32, 0xf74666e3#32, 0x41790533#32, 0x00100293#32,
  0x418285b3#32, 0x00000613#32, 0x40ca86b3#32, 0xfff68693#32, 0x00d69293#32, 0x005982b3#32, 0x20028293#32, 0x00351313#32,
  0x006282b3#32, 0x000023b7#32, 0x40728333#32, 0x003b1393#32, 0x40730333#32, 0x00000713#32, 0x03671063#32, 0x02058e63#32,
  0x0002be03#32, 0x01cd6663#32, 0x41cd0d33#32, 0x02c0006f#32, 0x00000593#32, 0x0340006f#32, 0x0002be03#32, 0x00058a63#32,
  0x00068863#32, 0x00033e83#32, 0x02de8eb3#32, 0x01de0e33#32, 0x01cd6c63#32, 0x41cd0d33#32, 0x00170713#32, 0xff828293#32,
  0xff830313#32, 0xfb5ff06f#32, 0x00ca0eb3#32, 0x003e9e93#32, 0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32, 0x00160613#32,
  0xf75664e3#32, 0x01600293#32, 0x00540463#32, 0x0a0db423#32, 0x00000293#32, 0x00000313#32, 0x00329393#32, 0x007d83b3#32,
  0x0003be03#32, 0x016e0863#32, 0x00128293#32, 0xfe82e6e3#32, 0x0080006f#32, 0x00028313#32, 0x0a6db823#32, 0x07000293#32,
  0x7250006f#32]
theorem codeAt_SG_unrank_wots_mitm : CodeAt signImage 0x1d34#64 CODE_unrank_wots_mitm_SG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 845).take 217 = CODE_unrank_wots_mitm_SG := by decide +kernel
  exact h ▸ List.take_prefix 217 (signImage.code.drop 845)
def CODE_store_le_bytes : List (BitVec 32) := [
  0x00c502b3#32, 0x00b50023#32, 0x0085d593#32, 0x00150513#32, 0xfe556ae3#32, 0x00008067#32
]
theorem codeAt_SG_store_le_bytes : CodeAt signImage 0x2098#64 CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1062).take 6 = CODE_store_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 6 (signImage.code.drop 1062)
def CODE_bgs_build_owner : List (BitVec 32) := [
  0xf7010113#32, 0x6cd002ef#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x06e13423#32, 0x000012b7#32,
  0x0e028293#32, 0x0002b303#32, 0x03049393#32, 0x00736a33#32, 0x00100293#32, 0x00400a93#32, 0x00041663#32, 0x00000293#32,
  0x0140006f#32, 0x00b00313#32, 0x00641663#32, 0x00200293#32, 0x00200a93#32, 0x06513823#32, 0x00b00313#32, 0x14641c63#32,
  0x00000b13#32, 0x000012b7#32, 0x0000b337#32, 0x10130313#32, 0x010b1393#32, 0x00736333#32, 0x0062b023#32, 0x0142b423#32,
  0x01003383#32, 0x01803e03#32, 0x0072b823#32, 0x01c2bc23#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x04050613#32, 0x00000073#32, 0x01063283#32, 0x01863303#32, 0x06513c23#32,
  0x08613023#32, 0x00000b93#32, 0x001b1c13#32, 0x017c0c33#32, 0x000b9c63#32, 0x000012b7#32, 0x04028293#32, 0x0002b503#32,
  0x0082b583#32, 0x00c0006f#32, 0x07813503#32, 0x08013583#32, 0x00000613#32, 0x2000bcb7#32, 0x300c8c93#32, 0x010c1293#32,
  0x005cecb3#32, 0x053c1e63#32, 0x000012b7#32, 0x24028293#32, 0x0102bd03#32, 0x01300313#32, 0x41a30db3#32, 0x000c8693#32,
  0x000a0713#32, 0x00000793#32, 0x000d8813#32, 0x00100893#32, 0x9a8ff0ef#32, 0x000022b7#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x000c8693#32, 0x000a0713#32, 0x000d8793#32, 0x000d0813#32, 0x00100893#32, 0x980ff0ef#32, 0x01c0006f#32,
  0x000c8693#32, 0x000a0713#32, 0x00000793#32, 0x01300813#32, 0x00100893#32, 0x964ff0ef#32, 0x0005c2b7#32, 0x20028293#32,
  0x005c1313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001b8b93#32, 0x00200293#32, 0xf25be6e3#32,
  0x001b0b13#32, 0x00200293#32, 0xea5b6ee3#32, 0x00400b13#32, 0x0840006f#32, 0x00f4fb93#32, 0x004b9b93#32, 0x00000c13#32,
  0x01000c93#32, 0x018b82b3#32, 0x00629293#32, 0x005902b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32,
  0x0282b803#32, 0x0302b883#32, 0x40000513#32, 0x00c41293#32, 0x00556533#32, 0x010c1293#32, 0x00556533#32, 0x000a0593#32,
  0x888ff0ef#32, 0x08600693#32, 0x81cff0ef#32, 0x0005c2b7#32, 0x20028293#32, 0x005c1313#32, 0x006282b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x001c0c13#32, 0xf99c6ce3#32, 0x01000b13#32, 0x00000b93#32, 0x417a8c33#32, 0xfffc0c13#32,
  0x07013283#32, 0x00329293#32, 0x01000337#32, 0x94030313#32, 0x005302b3#32, 0x018282b3#32, 0x0002cc83#32, 0xfff00d13#32,
  0x0009c663#32, 0x0179dd33#32, 0x001d4d13#32, 0x00000d93#32, 0x0005c2b7#32, 0x20028293#32, 0x005d9313#32, 0x006282b3#32,
  0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x30000693#32, 0x00c41293#32, 0x0056e6b3#32, 0x010d9293#32, 0x0056e6b3#32,
  0x01cc1293#32, 0x0056e6b3#32, 0x07ad9c63#32, 0x06d13c23#32, 0x000012b7#32, 0x24028293#32, 0x003c1313#32, 0x006282b3#32,
  0x0002b383#32, 0x08713023#32, 0x407c8833#32, 0x09013423#32, 0x000a0713#32, 0x00000793#32, 0x00000893#32, 0xffdfe0ef#32,
  0x00241293#32, 0x00528293#32, 0x018282b3#32, 0x00529293#32, 0x00002337#32, 0x005302b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x07813683#32, 0x000a0713#32, 0x08813783#32, 0x08013803#32, 0x00000893#32, 0xfc1fe0ef#32, 0x0180006f#32,
  0x000a0713#32, 0x00000793#32, 0x000c8813#32, 0x00000893#32, 0xfa9fe0ef#32, 0x0005c2b7#32, 0x40028293#32, 0x005d9313#32,
  0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001d8d93#32, 0xf16deee3#32, 0x001b5b13#32, 0x2cd0006f#32,
  0x0005c2b7#32, 0x40028293#32, 0x006d9313#32, 0x006282b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32,
  0x0282b803#32, 0x0302b883#32, 0x50000513#32, 0x00c41293#32, 0x00556533#32, 0x010d9293#32, 0x00556533#32, 0x01cc1293#32,
  0x00556533#32, 0x000a0593#32, 0xee1fe0ef#32, 0x018462b3#32, 0x00029663#32, 0x221000ef#32, 0x00c0006f#32, 0x08600693#32,
  0xe65fe0ef#32, 0x0005c2b7#32, 0x20028293#32, 0x005d9313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32,
  0x001d8d93#32, 0xf76deee3#32, 0x001b8b93#32, 0xe55be6e3#32, 0x0005c2b7#32, 0x20028293#32, 0x0002b303#32, 0x0082b383#32,
  0x0102be03#32, 0x06813e83#32, 0x006eb023#32, 0x007eb423#32, 0x01ceb823#32, 0x09000293#32, 0x2f10006f#32]
theorem codeAt_SG_bgs_build_owner : CodeAt signImage 0x20b0#64 CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1068).take 263 = CODE_bgs_build_owner := by decide +kernel
  exact h ▸ List.take_prefix 263 (signImage.code.drop 1068)
def CODE_bgs_sign : List (BitVec 32) := [
  0xfb010113#32, 0x2bd002ef#32, 0x000a0437#32, 0x000a44b7#32, 0x00200513#32, 0x000012b7#32, 0x1e028293#32, 0x0582b583#32,
  0x06028613#32, 0x11d000ef#32, 0x000012b7#32, 0x18028293#32, 0x0582b903#32, 0x000012b7#32, 0x12028293#32, 0x0582b983#32,
  0x00000a13#32, 0x10000a93#32, 0x00b00513#32, 0x000a0593#32, 0x00000613#32, 0xfff00693#32, 0x012a1463#32, 0x00098693#32,
  0x006a1713#32, 0x00e40733#32, 0xb7dff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x00a00b13#32, 0x00100513#32, 0x000012b7#32,
  0x1e028293#32, 0x003b1313#32, 0x006282b3#32, 0x0002b583#32, 0x00001637#32, 0x24060613#32, 0x0a9000ef#32, 0x003b1313#32,
  0x000012b7#32, 0x18028293#32, 0x006282b3#32, 0x0002b903#32, 0x000012b7#32, 0x12028293#32, 0x006282b3#32, 0x0002b983#32,
  0x00000a13#32, 0x10000a93#32, 0x000b0513#32, 0x000a0593#32, 0x00040613#32, 0xfff00693#32, 0x012a1463#32, 0x00098693#32,
  0x006a1713#32, 0x00e48733#32, 0xafdff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x00040293#32, 0x00048413#32, 0x00028493#32,
  0xfffb0b13#32, 0xf60b1ae3#32, 0x00000513#32, 0x000012b7#32, 0x1e028293#32, 0x0002b583#32, 0x06028613#32, 0x025000ef#32,
  0x000012b7#32, 0x11028293#32, 0x0002b903#32, 0x000012b7#32, 0x12028293#32, 0x0002b983#32, 0x00000a13#32, 0x01000a93#32,
  0x0005cbb7#32, 0x00000513#32, 0x000a0593#32, 0x00040613#32, 0xfff00693#32, 0x012a1463#32, 0x00098693#32, 0x005a1713#32,
  0x00eb8733#32, 0xa81ff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x000012b7#32, 0x0e028293#32, 0x0002bc03#32, 0x00000a13#32,
  0x01000a93#32, 0x00003b37#32, 0x0a0b0b13#32, 0x014952b3#32, 0x0012c293#32, 0x00529293#32, 0x005b82b3#32, 0x005a1313#32,
  0x006b0333#32, 0x0002b383#32, 0x0082be03#32, 0x0102be83#32, 0x00733023#32, 0x01c33423#32, 0x01d33823#32, 0x001ada93#32,
  0x00000993#32, 0x00699293#32, 0x005b82b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32,
  0x0302b883#32, 0x60000513#32, 0x01099293#32, 0x00556533#32, 0x01ca1293#32, 0x00556533#32, 0x000c0593#32, 0xc71fe0ef#32,
  0x7b8000ef#32, 0x00599293#32, 0x005b82b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x00198993#32, 0xfb59e4e3#32,
  0x001a0a13#32, 0x00300293#32, 0xf65a62e3#32, 0x00395293#32, 0x0012c293#32, 0x00529293#32, 0x005b82b3#32, 0x0002b303#32,
  0x0082b383#32, 0x0102be03#32, 0x066b3023#32, 0x067b3423#32, 0x07cb3823#32, 0x000bb503#32, 0x008bb583#32, 0x010bb603#32,
  0x020bb683#32, 0x028bb703#32, 0x030bb783#32, 0x05000293#32, 0x0890006f#32]
theorem codeAt_SG_bgs_sign : CodeAt signImage 0x24cc#64 CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1331).take 157 = CODE_bgs_sign := by decide +kernel
  exact h ▸ List.take_prefix 157 (signImage.code.drop 1331)
def CODE_ht_subtree : List (BitVec 32) := [
  0x06051863#32, 0x01759e63#32, 0x000012b7#32, 0x36028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x00008067#32,
  0xff010113#32, 0x00113023#32, 0x0385f663#32, 0x00000693#32, 0x01659463#32, 0x00100693#32, 0x00058613#32, 0x000a0513#32,
  0x000a8593#32, 0x000c8713#32, 0x000d0793#32, 0xcadfe0ef#32, 0x0140006f#32, 0x00058613#32, 0x000a0513#32, 0x000a8593#32,
  0xee9fe0ef#32, 0x00013083#32, 0x01010113#32, 0x00008067#32, 0xfc010113#32, 0x7f0002ef#32, 0x00050413#32, 0x00058493#32,
  0xfff40513#32, 0x00100293#32, 0x00a29933#32, 0xf75ff0ef#32, 0x02a13023#32, 0x02b13423#32, 0x02c13823#32, 0xfff40513#32,
  0x012485b3#32, 0xf5dff0ef#32, 0x00050793#32, 0x00058813#32, 0x00060893#32, 0x02013603#32, 0x02813683#32, 0x03013703#32,
  0x049b6463#32, 0x00191293#32, 0x005482b3#32, 0x025b7e63#32, 0xfff40313#32, 0x00531313#32, 0x0005c3b7#32, 0x60038393#32,
  0x00638333#32, 0x012482b3#32, 0x005b7a63#32, 0x00f33023#32, 0x01033423#32, 0x01133823#32, 0x0100006f#32, 0x00c33023#32,
  0x00d33423#32, 0x00e33823#32, 0x20000513#32, 0x00ca1293#32, 0x00556533#32, 0x0084d2b3#32, 0x01029293#32, 0x00556533#32,
  0xfff40293#32, 0x01c29293#32, 0x00556533#32, 0x000a8593#32, 0xac9fe0ef#32, 0x610000ef#32, 0x04000293#32, 0x7600006f#32]
theorem codeAt_SG_ht_subtree : CodeAt signImage 0x2740#64 CODE_ht_subtree := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1488).take 80 = CODE_ht_subtree := by decide +kernel
  exact h ▸ List.take_prefix 80 (signImage.code.drop 1488)
def CODE_ht_leaf_skip : List (BitVec 32) := [
  0xfc010113#32, 0x714002ef#32, 0x00050413#32, 0x00300513#32, 0x00000593#32, 0x00040613#32, 0x01600693#32, 0x0005d737#32,
  0x80070713#32, 0x00500793#32, 0xccdfe0ef#32, 0x00000a93#32, 0x0005d4b7#32, 0x80048493#32, 0x00001937#32, 0x26090913#32,
  0x0004b503#32, 0x0084b583#32, 0x00000613#32, 0x000036b7#32, 0x01041293#32, 0x0056e6b3#32, 0x01ca9293#32, 0x0056e6b3#32,
  0x00000713#32, 0x00000793#32, 0x00093383#32, 0x02a00e13#32, 0x407e0833#32, 0x00100893#32, 0xa91fe0ef#32, 0x00a4b023#32,
  0x00b4b423#32, 0x00c4b823#32, 0x001a8a93#32, 0x02048493#32, 0x00890913#32, 0x01600293#32, 0xfa5ae4e3#32, 0x04000293#32,
  0x6b00006f#32]
theorem codeAt_SG_ht_leaf_skip : CodeAt signImage 0x2880#64 CODE_ht_leaf_skip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1568).take 41 = CODE_ht_leaf_skip := by decide +kernel
  exact h ▸ List.take_prefix 41 (signImage.code.drop 1568)
def CODE_unrank_chk : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0xc08ff0ef#32, 0x00013083#32, 0x01010113#32, 0x000012b7#32, 0x26028293#32, 0x00000313#32,
  0x00000393#32, 0x0002be03#32, 0x01ae6463#32, 0x00138393#32, 0x00828293#32, 0x00130313#32, 0xff9366e3#32, 0x00300e13#32,
  0x007e7e63#32, 0x0a813e83#32, 0x000e8863#32, 0xfffe8e93#32, 0x0bd13423#32, 0xfd408067#32, 0xfdc08067#32, 0x00008067#32]
theorem codeAt_SG_unrank_chk : CodeAt signImage 0x2924#64 CODE_unrank_chk := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1609).take 24 = CODE_unrank_chk := by decide +kernel
  exact h ▸ List.take_prefix 24 (signImage.code.drop 1609)
def CODE_ht_sign : List (BitVec 32) := [
  0xf4010113#32, 0x5f8002ef#32, 0x06a13423#32, 0x06b13823#32, 0x06c13c23#32, 0x08d13023#32, 0x08e13423#32, 0x08f13823#32,
  0x00000a13#32, 0x00fffdb7#32, 0x680d8d93#32, 0x080d8d93#32, 0x000012b7#32, 0x0e02b303#32, 0x000db383#32, 0x010dbe03#32,
  0x01c383b3#32, 0x00735ab3#32, 0x003a1393#32, 0x007282b3#32, 0x0e82bb03#32, 0x001b4b93#32, 0x008dbc03#32, 0x018dbc83#32,
  0x020dbd03#32, 0xfffd0d13#32, 0x00300293#32, 0x025a1263#32, 0x200b8293#32, 0x00529293#32, 0x00050337#32, 0x005302b3#32,
  0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0200006f#32, 0x000a0513#32, 0x000a8593#32, 0x000b8613#32, 0x00000693#32,
  0x000c8713#32, 0x000d0793#32, 0xa0dfe0ef#32, 0x000012b7#32, 0x36028293#32, 0x23c00fef#32, 0x030db603#32, 0xe71fe0ef#32,
  0x000012b7#32, 0x004a1313#32, 0x006282b3#32, 0x0aa2b023#32, 0x0ab2b423#32, 0x00060413#32, 0x000012b7#32, 0x0152b423#32,
  0x01028293#32, 0x06810313#32, 0x1fc00fef#32, 0x03061e13#32, 0x01028293#32, 0x08010313#32, 0x1ec00fef#32, 0x03161e93#32,
  0x0002b823#32, 0x0002bc23#32, 0x004b1293#32, 0x014282b3#32, 0x00829293#32, 0x0042e493#32, 0x01c4e4b3#32, 0x01d4e4b3#32,
  0x00000913#32, 0x038db983#32, 0x00d00293#32, 0x0a513423#32, 0x01891313#32, 0x0064e333#32, 0x00001537#32, 0x00653023#32,
  0x00000293#32, 0x04000593#32, 0x04050613#32, 0x00000073#32, 0x00063503#32, 0x00863583#32, 0x01063603#32, 0x048db683#32,
  0x050db703#32, 0x058db783#32, 0xd61fe0ef#32, 0x040db283#32, 0x00557863#32, 0x030db303#32, 0x026573b3#32, 0x00838a63#32,
  0x00190913#32, 0xfb3966e3#32, 0x000a0513#32, 0x0e00006f#32, 0x000012b7#32, 0x07028293#32, 0x003a1313#32, 0x006282b3#32,
  0x0122b023#32, 0x000a0513#32, 0xdf9ff0ef#32, 0x00300293#32, 0x0c5a0263#32, 0x000db403#32, 0xfff40493#32, 0x00100293#32,
  0x00929933#32, 0x00048513#32, 0x00000593#32, 0xbf1ff0ef#32, 0x06810293#32, 0x11c00fef#32, 0x00048513#32, 0x00090593#32,
  0xbddff0ef#32, 0x08010293#32, 0x10800fef#32, 0x0005c9b7#32, 0x60098993#32, 0x00549293#32, 0x013282b3#32, 0x08010313#32,
  0x012b6463#32, 0x06810313#32, 0x0dc00fef#32, 0x078db283#32, 0x00098313#32, 0x00000693#32, 0x00040713#32, 0x09c00f6f#32,
  0x00001337#32, 0x31033483#32, 0x0005d437#32, 0x80040413#32, 0x00549313#32, 0x00830333#32, 0x001a0293#32, 0x00100713#32,
  0x00070693#32, 0x07400f6f#32, 0x070db283#32, 0x00040313#32, 0x00048693#32, 0x000c8713#32, 0x06000f6f#32, 0x001a0a13#32,
  0x00400293#32, 0xdc5a64e3#32, 0xfff00513#32, 0x0c000293#32, 0x3c40006f#32, 0x000b0513#32, 0xc85ff0ef#32, 0x200b0413#32,
  0x00145413#32, 0x000032b7#32, 0x46028293#32, 0x000504b7#32, 0x00700913#32, 0x00144313#32, 0x00531313#32, 0x00930333#32,
  0x04400fef#32, 0x00145413#32, 0x02028293#32, 0xfff90913#32, 0xfe0912e3#32, 0xf6dff06f#32, 0x00529293#32, 0x000023b7#32,
  0x007282b3#32, 0x00000793#32, 0x00d78663#32, 0x01800fef#32, 0x02028293#32, 0x02030313#32, 0x00178793#32, 0xfee7e6e3#32,
  0x000f0067#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x000f8067#32]
theorem codeAt_SG_ht_sign : CodeAt signImage 0x2984#64 CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1633).take 192 = CODE_ht_sign := by decide +kernel
  exact h ▸ List.take_prefix 192 (signImage.code.drop 1633)
def CODE_pack_sig : List (BitVec 32) := [
  0xfb010113#32, 0x308002ef#32, 0x05000513#32, 0x00002a37#32, 0xa00a0993#32, 0x05898913#32, 0x00000493#32, 0x00700413#32,
  0x08500a93#32, 0x0aa00b13#32, 0x00001bb7#32, 0xa92b8b93#32, 0x13800fef#32, 0x0386d293#32, 0x0354fc63#32, 0x0012f313#32,
  0x0074f393#32, 0x00731333#32, 0x00039463#32, 0x00000f13#32, 0x006f6f33#32, 0x0034d393#32, 0x017383b3#32, 0x01e38023#32,
  0x0012d293#32, 0x010a3303#32, 0x00731313#32, 0x0062e2b3#32, 0x00593023#32, 0x020a0a13#32, 0x00890913#32, 0x00148493#32,
  0xfb64e8e3#32, 0x05e9b423#32, 0x00001a37#32, 0x090a0a13#32, 0x02098913#32, 0x04898493#32, 0x00500413#32, 0x0cc00fef#32,
  0x0286d293#32, 0x00593023#32, 0x010a0a13#32, 0x00890913#32, 0xfe9966e3#32, 0xf80a0a13#32, 0x00300413#32, 0x0ac00fef#32,
  0x0186d293#32, 0x1ff2f293#32, 0x0459b823#32, 0x010a3283#32, 0x0059b023#32, 0x018a3283#32, 0x0059b423#32, 0x020a3283#32,
  0x0059b823#32, 0x028a3283#32, 0x0059bc23#32, 0x5a098493#32, 0x01000937#32, 0xac090913#32, 0x0b1b8a93#32, 0x00000693#32,
  0x0004b383#32, 0x010b8293#32, 0x0002ce03#32, 0x02de0e33#32, 0x007e0e33#32, 0x01c28023#32, 0x008e5393#32, 0x00128293#32,
  0xff52e4e3#32, 0xff848493#32, 0x0334ec63#32, 0x413482b3#32, 0x04300693#32, 0x48000313#32, 0xfc62f4e3#32, 0x00169693#32,
  0x08000313#32, 0xfa62fee3#32, 0x00768693#32, 0x05800313#32, 0xfa62f8e3#32, 0x012282b3#32, 0x0002b683#32, 0xfa5ff06f#32,
  0x05000293#32, 0x1e00006f#32, 0x000a3583#32, 0x00800613#32, 0xaa4ff0ef#32, 0x008a3683#32, 0x00068593#32, 0x00040613#32,
  0xa94ff0ef#32, 0x000f8067#32]
theorem codeAt_SG_pack_sig : CodeAt signImage 0x2c84#64 CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1825).take 98 = CODE_pack_sig := by decide +kernel
  exact h ▸ List.take_prefix 98 (signImage.code.drop 1825)

def CODE_cw_wsearch_SG : List (BitVec 32) := [
  0x01000337#32, 0xb1830313#32, 0x13700e13#32, 0x00050e63#32, 0x27030313#32, 0x0a700e13#32, 0x00100293#32, 0x00550663#32,
  0x15030313#32, 0x08f00e13#32, 0x00000393#32, 0x00100f93#32, 0x407e0eb3#32, 0x03fe8663#32, 0x01c38eb3#32, 0x001ede93#32,
  0x001e9f13#32, 0x01e30f33#32, 0x000f5f03#32, 0x01e5e663#32, 0x000e8393#32, 0xfddff06f#32, 0x000e8e13#32, 0xfd5ff06f#32,
  0x00038593#32, 0xa89fe06f#32]
theorem codeAt_SG_cw_wsearch : CodeAt signImage 0x2e0c#64 CODE_cw_wsearch_SG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1923).take 26 = CODE_cw_wsearch_SG := by decide +kernel
  exact h ▸ List.take_prefix 26 (signImage.code.drop 1923)
abbrev SG_PC_rep_leaf : BitVec 64 := 0x2e74#64
/-- Leaf nodes in sign: `[0]` from `ht_leaf` (layer in `s0`), `[1]` from `ht_pad_leaf` (layer in `a3`). Layer 3 goes to `hout_nodem`, the
others to `rep_nodem`. -/
def CODE_rep_leaf : List (BitVec 32) := [0x00040693#32, 0xffd68293#32, 0x00029463#32, 0xc84fe06f#32]
theorem codeAt_SG_rep_leaf : CodeAt signImage 0x2e74#64 CODE_rep_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1949).take 4 = CODE_rep_leaf := by decide +kernel
  exact h ▸ List.take_prefix 4 (signImage.code.drop 1949)
abbrev SG_PC_rep_nodem : BitVec 64 := 0x2e84#64
theorem codeAt_SG_rep_body : CodeAt signImage 0x2e84#64 CODE_rep_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1953).take 20 = CODE_rep_nodem := by decide +kernel
  exact h ▸ List.take_prefix 20 (signImage.code.drop 1953)
/-- `j hout_nodem + 4` -/
theorem codeAt_SG_rep_jmp : CodeAt signImage 0x2ed4#64 [0xc34fe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1973).take 1 = [0xc34fe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 1973)
abbrev SG_PC_bbo_top2 : BitVec 64 := 0x2ed8#64
/-- Depth 0 of few-time rounds `1..11`: keep both chain ends in place of hashing them. -/
def CODE_bbo_top2 : List (BitVec 32) := [
  0x00000d93#32, 0xd20c1a63#32, 0xd2040863#32, 0x0005c2b7#32, 0x40028293#32, 0x0202b303#32, 0x0282b383#32, 0x0302be03#32,
  0x06813e83#32, 0x026eb023#32, 0x027eb423#32, 0x03ceb823#32, 0xda0ff06f#32]
theorem codeAt_SG_bbo_top2 : CodeAt signImage 0x2ed8#64 CODE_bbo_top2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1974).take 13 = CODE_bbo_top2 := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 1974)

end ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
