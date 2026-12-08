import ShrincsGolfCandidate.M167_2832.Machine.LayoutVerify

namespace ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Images ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! ### SG labels and function `CodeAt` slices -/
def CODE_check_hmsg_SG : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x01000337#32, 0x90030313#32, 0x0082b703#32, 0x00675713#32, 0x00033383#32, 0x06777663#32,
  0x0102b783#32, 0x01033e83#32, 0x03d75f33#32, 0x01833f83#32, 0x03f7d8b3#32, 0x02033383#32, 0x027f0f33#32, 0x011f0f33#32,
  0x02833e03#32, 0x05cf7263#32, 0x03033f83#32, 0x03ff75b3#32, 0x03d773b3#32, 0x03833e03#32, 0x03c3f3b3#32, 0x38400e93#32,
  0x03d3d3b3#32, 0x0002bf03#32, 0x013f5f93#32, 0x001fff93#32, 0x00139393#32, 0x01f3e633#32, 0x00af5693#32, 0x1ff6f693#32,
  0x00100513#32, 0x00008067#32, 0x00000513#32, 0x00008067#32]

abbrev SG_PC_sg_start : BitVec 64 := 0x1000#64
abbrev SG_PC_sg_prep_hbuf : BitVec 64 := 0x10d8#64
abbrev SG_PC_sg_trial_loop : BitVec 64 := 0x10e8#64
abbrev SG_PC_sg_chk_tgt0 : BitVec 64 := 0x1128#64
abbrev SG_PC_sg_chk_memo : BitVec 64 := 0x112c#64
abbrev SG_PC_sg_rem0 : BitVec 64 := 0x11b4#64
abbrev SG_PC_sg_rem_st : BitVec 64 := 0x11bc#64
abbrev SG_PC_sg_chk_fl2 : BitVec 64 := 0x1210#64
abbrev SG_PC_sg_rej_inc : BitVec 64 := 0x1244#64
abbrev SG_PC_sg_trial_next : BitVec 64 := 0x125c#64
abbrev SG_PC_sg_fail : BitVec 64 := 0x1264#64
abbrev SG_PC_sg_success : BitVec 64 := 0x1270#64
abbrev SG_PC_hout_node_c1 : BitVec 64 := 0x1280#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x12b0#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x12e4#64
abbrev SG_PC_run_chain : BitVec 64 := 0x1330#64
abbrev SG_PC_rc_init_w0 : BitVec 64 := 0x1374#64
abbrev SG_PC_rc_loop : BitVec 64 := 0x1384#64
abbrev SG_PC_rc_done : BitVec 64 := 0x13dc#64
abbrev SG_PC_ht_leaf : BitVec 64 := 0x13e0#64
abbrev SG_PC_htl_zbuf : BitVec 64 := 0x1428#64
abbrev SG_PC_htl_chain_loop : BitVec 64 := 0x1454#64
abbrev SG_PC_pis_starts : BitVec 64 := 0x150c#64
abbrev SG_PC_ht_pad_leaf : BitVec 64 := 0x1620#64
abbrev SG_PC_htpl_zbuf : BitVec 64 := 0x1680#64
abbrev SG_PC_build_l3_heap : BitVec 64 := 0x16ec#64
abbrev SG_PC_bl3_leaf_loop : BitVec 64 := 0x1720#64
abbrev SG_PC_bl3_pad : BitVec 64 := 0x1744#64
abbrev SG_PC_bl3_store_leaf : BitVec 64 := 0x1754#64
abbrev SG_PC_bl3_lvl_loop : BitVec 64 := 0x1768#64
abbrev SG_PC_bl3_idx_loop : BitVec 64 := 0x176c#64
abbrev SG_PC_bl3_done : BitVec 64 := 0x17bc#64
abbrev SG_PC_divmod_144_nhtx : BitVec 64 := 0x17bc#64
abbrev SG_PC_dm144_sub : BitVec 64 := 0x17fc#64
abbrev SG_PC_dm144_done : BitVec 64 := 0x1810#64
abbrev SG_PC_divmod_128_64 : BitVec 64 := 0x1820#64
abbrev SG_PC_dm128_loop : BitVec 64 := 0x1830#64
abbrev SG_PC_dm128_skip : BitVec 64 := 0x1850#64
abbrev SG_PC_unrank_cw : BitVec 64 := 0x1868#64
abbrev SG_PC_ucw_i_loop : BitVec 64 := 0x1890#64
abbrev SG_PC_ucw_lim_ok : BitVec 64 := 0x18a0#64
abbrev SG_PC_ucw_d_loop : BitVec 64 := 0x18b0#64
abbrev SG_PC_ucw_pick : BitVec 64 := 0x18cc#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x18e8#64
abbrev SG_PC_chm_fail : BitVec 64 := 0x1970#64
abbrev SG_PC_decode_hmsg_fields : BitVec 64 := 0x1978#64
abbrev SG_PC_dhf_lf_loop : BitVec 64 := 0x1a40#64
abbrev SG_PC_dhf_ow_loop : BitVec 64 := 0x1a84#64
abbrev SG_PC_dhf_rk2_loop : BitVec 64 := 0x1ad4#64
abbrev SG_PC_dhf_rk3_loop : BitVec 64 := 0x1af4#64
abbrev SG_PC_build_dp0_only : BitVec 64 := 0x1b0c#64
abbrev SG_PC_dp0_k_loop : BitVec 64 := 0x1b24#64
abbrev SG_PC_dp0_maxs_ok : BitVec 64 := 0x1b38#64
abbrev SG_PC_dp0_s_loop : BitVec 64 := 0x1b58#64
abbrev SG_PC_build_cum_a : BitVec 64 := 0x1be8#64
abbrev SG_PC_bcuma_loop : BitVec 64 := 0x1c24#64
abbrev SG_PC_unrank_wots_mitm : BitVec 64 := 0x1ca0#64
abbrev SG_PC_uwm_bsearch : BitVec 64 := 0x1ce8#64
abbrev SG_PC_uwm_bs_lo : BitVec 64 := 0x1d18#64
abbrev SG_PC_uwm_bs_hi : BitVec 64 := 0x1d20#64
abbrev SG_PC_uwm_bs_done : BitVec 64 := 0x1d28#64
abbrev SG_PC_uwm_shape_b : BitVec 64 := 0x1d94#64
abbrev SG_PC_uwm_sb_loop : BitVec 64 := 0x1db8#64
abbrev SG_PC_uwm_sb_sub0 : BitVec 64 := 0x1de4#64
abbrev SG_PC_uwm_sb_sub1 : BitVec 64 := 0x1e14#64
abbrev SG_PC_uwm_sb_hit0 : BitVec 64 := 0x1e3c#64
abbrev SG_PC_uwm_sb_hit1 : BitVec 64 := 0x1e50#64
abbrev SG_PC_uwm_have_split : BitVec 64 := 0x1e60#64
abbrev SG_PC_uwm_L_i : BitVec 64 := 0x1e80#64
abbrev SG_PC_uwm_L_d : BitVec 64 := 0x1eb0#64
abbrev SG_PC_uwm_L_pick_b : BitVec 64 := 0x1ec8#64
abbrev SG_PC_uwm_L_not_b : BitVec 64 := 0x1ed0#64
abbrev SG_PC_uwm_L_c1 : BitVec 64 := 0x1edc#64
abbrev SG_PC_uwm_L_cmp : BitVec 64 := 0x1ee8#64
abbrev SG_PC_uwm_L_d_next : BitVec 64 := 0x1ef0#64
abbrev SG_PC_uwm_L_picked : BitVec 64 := 0x1f00#64
abbrev SG_PC_uwm_R_i : BitVec 64 := 0x1f1c#64
abbrev SG_PC_uwm_R_d : BitVec 64 := 0x1f4c#64
abbrev SG_PC_uwm_R_pick_b : BitVec 64 := 0x1f64#64
abbrev SG_PC_uwm_R_not_b : BitVec 64 := 0x1f6c#64
abbrev SG_PC_uwm_R_cmp : BitVec 64 := 0x1f84#64
abbrev SG_PC_uwm_R_d_next : BitVec 64 := 0x1f8c#64
abbrev SG_PC_uwm_R_picked : BitVec 64 := 0x1f9c#64
abbrev SG_PC_uwm_s1i_scan : BitVec 64 := 0x1fb8#64
abbrev SG_PC_uwm_s1i_loop : BitVec 64 := 0x1fc0#64
abbrev SG_PC_uwm_s1i_found : BitVec 64 := 0x1fdc#64
abbrev SG_PC_uwm_s1i_store : BitVec 64 := 0x1fe0#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x1fec#64
abbrev SG_PC_slb_loop : BitVec 64 := 0x1ff0#64
abbrev SG_PC_mal_loop : BitVec 64 := 0x2004#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x2004#64
abbrev SG_PC_bbo_chk11 : BitVec 64 := 0x203c#64
abbrev SG_PC_bbo_sh_ok : BitVec 64 := 0x204c#64
abbrev SG_PC_bbo_r11_p : BitVec 64 := 0x205c#64
abbrev SG_PC_bbo_r11_j : BitVec 64 := 0x20ac#64
abbrev SG_PC_bbo_r11_s1 : BitVec 64 := 0x20cc#64
abbrev SG_PC_bbo_r11_s_ok : BitVec 64 := 0x20d4#64
abbrev SG_PC_bbo_r11_full : BitVec 64 := 0x2144#64
abbrev SG_PC_bbo_r11_st : BitVec 64 := 0x215c#64
abbrev SG_PC_bbo_gl_leaves : BitVec 64 := 0x2198#64
abbrev SG_PC_bbo_gl_loop : BitVec 64 := 0x21a8#64
abbrev SG_PC_bbo_climb_init : BitVec 64 := 0x2204#64
abbrev SG_PC_bbo_k_loop : BitVec 64 := 0x2208#64
abbrev SG_PC_bbo_sib_ok : BitVec 64 := 0x223c#64
abbrev SG_PC_bbo_j_loop : BitVec 64 := 0x2240#64
abbrev SG_PC_bbo_j_full : BitVec 64 := 0x22f0#64
abbrev SG_PC_bbo_j_st : BitVec 64 := 0x2304#64
abbrev SG_PC_bbo_p_loop : BitVec 64 := 0x2330#64
abbrev SG_PC_bbo_p_c1 : BitVec 64 := 0x2378#64
abbrev SG_PC_bbo_p_st : BitVec 64 := 0x2380#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x23d8#64
abbrev SG_PC_bs_r11_loop : BitVec 64 := 0x241c#64
abbrev SG_PC_bs_r11_act_ok : BitVec 64 := 0x2434#64
abbrev SG_PC_bs_mid_round : BitVec 64 := 0x244c#64
abbrev SG_PC_bs_mid_ow : BitVec 64 := 0x249c#64
abbrev SG_PC_bs_mid_act_ok : BitVec 64 := 0x24b4#64
abbrev SG_PC_bs_r0_loop : BitVec 64 := 0x2514#64
abbrev SG_PC_bs_r0_act_ok : BitVec 64 := 0x252c#64
abbrev SG_PC_bs_mk_lvl : BitVec 64 := 0x255c#64
abbrev SG_PC_bs_mk_p : BitVec 64 := 0x2594#64
abbrev SG_PC_ht_subtree : BitVec 64 := 0x2630#64
abbrev SG_PC_hts_not_pre : BitVec 64 := 0x2650#64
abbrev SG_PC_hts_leaf_call : BitVec 64 := 0x2668#64
abbrev SG_PC_hts_pad : BitVec 64 := 0x2684#64
abbrev SG_PC_hts_base_ret : BitVec 64 := 0x2694#64
abbrev SG_PC_hts_rec : BitVec 64 := 0x269c#64
abbrev SG_PC_hts_auth_l : BitVec 64 := 0x2728#64
abbrev SG_PC_hts_no_auth : BitVec 64 := 0x2734#64
abbrev SG_PC_ht_leaf_skip : BitVec 64 := 0x276c#64
abbrev SG_PC_hls_loop : BitVec 64 := 0x2810#64
abbrev SG_PC_unrank_chk : BitVec 64 := 0x2810#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x2870#64
abbrev SG_PC_hs_layer_loop : BitVec 64 := 0x2894#64
abbrev SG_PC_hs_auth0_leaf : BitVec 64 := 0x2908#64
abbrev SG_PC_hs_auth0_ready : BitVec 64 := 0x2924#64
abbrev SG_PC_hs_grind_loop : BitVec 64 := 0x29c4#64
abbrev SG_PC_hs_grind_next : BitVec 64 := 0x2a18#64
abbrev SG_PC_hs_grind_hit : BitVec 64 := 0x2a28#64
abbrev SG_PC_hs_top_auth_l : BitVec 64 := 0x2ab0#64
abbrev SG_PC_hs_copy_auth : BitVec 64 := 0x2ac8#64
abbrev SG_PC_hs_ca_loop : BitVec 64 := 0x2ae4#64
abbrev SG_PC_hs_do_l3 : BitVec 64 := 0x2b10#64
abbrev SG_PC_hs_l3_auth_loop : BitVec 64 := 0x2b30#64
abbrev SG_PC_hs_split_chains : BitVec 64 := 0x2b64#64
abbrev SG_PC_hs_sc_loop : BitVec 64 := 0x2b68#64
abbrev SG_PC_hs_sc_skip : BitVec 64 := 0x2b68#64
abbrev SG_PC_hs_ret : BitVec 64 := 0x2b68#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x2b68#64
abbrev SG_PC_ps_r0c_loop : BitVec 64 := 0x2c00#64
abbrev SG_PC_ps_b120_ge64 : BitVec 64 := 0x2c44#64
abbrev SG_PC_ps_b120_ge128 : BitVec 64 := 0x2c5c#64
abbrev SG_PC_ps_b120_done : BitVec 64 := 0x2c68#64
abbrev SG_PC_ps_r0m_loop : BitVec 64 := 0x2c9c#64
abbrev SG_PC_ps_r1_loop : BitVec 64 := 0x2cf0#64
abbrev SG_PC_ps_zlimbs : BitVec 64 := 0x2cf0#64
abbrev SG_PC_ps_167_loop : BitVec 64 := 0x2cf0#64
abbrev SG_PC_ps_head_loop : BitVec 64 := 0x2cf0#64
abbrev SG_PC_cw_wsearch : BitVec 64 := 0x2cf0#64
abbrev SG_PC_ps_store_limbs : BitVec 64 := 0x2cf0#64

def CODE_sg_start : List (BitVec 32) := [
  0x00000513#32, 0x5ed010ef#32, 0x00050437#32, 0x010004b7#32, 0x90048493#32, 0x0304b903#32, 0x000019b7#32, 0x38098993#32,
  0x04043503#32, 0x04843583#32, 0x00090613#32, 0x7f4000ef#32, 0x00c9b023#32, 0x00a9b823#32, 0x00b9bc23#32, 0x06043503#32,
  0x06843583#32, 0x00090613#32, 0x7d8000ef#32, 0x00c9b423#32, 0x02a9b023#32, 0x02b9b423#32, 0x00010537#32, 0x00b00593#32,
  0x02b00613#32, 0x19200693#32, 0x2a5000ef#32, 0x00028537#32, 0x00b00593#32, 0x04100613#32, 0x20b00693#32, 0x291000ef#32,
  0x369000ef#32, 0x00001537#32, 0x00200293#32, 0x00553023#32, 0x00003303#32, 0x00803383#32, 0x00653423#32, 0x00753823#32,
  0x655012ef#32, 0x00000293#32, 0x6750136f#32, 0x00063403#32, 0x00863483#32, 0x02149493#32, 0x0214d493#32, 0x00000913#32,
  0x040009b7#32, 0x00000a13#32, 0x00001ab7#32, 0x380a8a93#32, 0x000abb03#32, 0x008abb83#32, 0x00001537#32, 0x00300293#32,
  0x00553023#32, 0x611012ef#32, 0x01240333#32, 0x008333b3#32, 0x007483b3#32, 0x02139393#32, 0x0213d393#32, 0x00001537#32,
  0x00653423#32, 0x00753823#32, 0x00000293#32, 0x6110136f#32, 0x7d8000ef#32, 0x14050463#32, 0x00865293#32, 0x00029663#32,
  0x13759e63#32, 0x0080006f#32, 0x13659a63#32, 0x00665313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32,
  0x00ce5e33#32, 0x001e7e13#32, 0x100e1a63#32, 0x00961e93#32, 0x00deeeb3#32, 0x006ed313#32, 0x00331313#32, 0x000613b7#32,
  0x00638333#32, 0x00033e03#32, 0x01de5e33#32, 0x001e7e13#32, 0x0e0e1663#32, 0x00060c13#32, 0x00068c93#32, 0x01240333#32,
  0x008333b3#32, 0x007483b3#32, 0x02139393#32, 0x0213d393#32, 0x000012b7#32, 0x06028293#32, 0x0062b023#32, 0x0072b423#32,
  0x008c5293#32, 0x00029863#32, 0x020ab303#32, 0x028ab383#32, 0x00c0006f#32, 0x010ab303#32, 0x018ab383#32, 0x000012b7#32,
  0x09028293#32, 0x0062b023#32, 0x0072b423#32, 0x00058513#32, 0x7a8000ef#32, 0x204010ef#32, 0x698010ef#32, 0x08054a63#32,
  0x00300293#32, 0x02551663#32, 0x006c5313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32, 0x00100e93#32,
  0x018e9eb3#32, 0x01de6e33#32, 0x01c33023#32, 0x0380006f#32, 0x00200293#32, 0x02551863#32, 0x009c1e93#32, 0x019eeeb3#32,
  0x006ed313#32, 0x00331313#32, 0x000613b7#32, 0x00638333#32, 0x00033e03#32, 0x00100f13#32, 0x01df1f33#32, 0x01ee6e33#32,
  0x01c33023#32, 0x001a0a13#32, 0x01900293#32, 0x0142ec63#32, 0x00190913#32, 0xe93962e3#32, 0x00c0006f#32, 0x00190913#32,
  0xe93964e3#32, 0x00100293#32, 0x00100513#32, 0x00000073#32, 0x0f9010ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32]
theorem codeAt_SG_sg_start : CodeAt signImage 0x1000#64 CODE_sg_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 160 = CODE_sg_start := by decide +kernel
  exact h ▸ List.take_prefix 160 (signImage.code.drop 0)
theorem codeAt_SG_hout_node_c1 : CodeAt signImage 0x1280#64 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 160).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (signImage.code.drop 160)
theorem codeAt_SG_hout_nodem : CodeAt signImage 0x12b0#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 172).take 13 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 172)
theorem codeAt_SG_hash_merge_m : CodeAt signImage 0x12e4#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 185).take 19 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 19 (signImage.code.drop 185)
theorem codeAt_SG_run_chain : CodeAt signImage 0x1330#64 CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 204).take 44 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 44 (signImage.code.drop 204)
theorem codeAt_SG_ht_leaf : CodeAt signImage 0x13e0#64 CODE_ht_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 248).take 75 = CODE_ht_leaf := by decide +kernel
  exact h ▸ List.take_prefix 75 (signImage.code.drop 248)
theorem codeAt_SG_pis_starts : CodeAt signImage 0x150c#64 CODE_pis_starts := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 323).take 69 = CODE_pis_starts := by decide +kernel
  exact h ▸ List.take_prefix 69 (signImage.code.drop 323)
theorem codeAt_SG_ht_pad_leaf : CodeAt signImage 0x1620#64 CODE_ht_pad_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 392).take 51 = CODE_ht_pad_leaf := by decide +kernel
  exact h ▸ List.take_prefix 51 (signImage.code.drop 392)
theorem codeAt_SG_build_l3_heap : CodeAt signImage 0x16ec#64 CODE_build_l3_heap := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 443).take 52 = CODE_build_l3_heap := by decide +kernel
  exact h ▸ List.take_prefix 52 (signImage.code.drop 443)
theorem codeAt_SG_divmod_144_nhtx : CodeAt signImage 0x17bc#64 CODE_divmod_144_nhtx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 495).take 25 = CODE_divmod_144_nhtx := by decide +kernel
  exact h ▸ List.take_prefix 25 (signImage.code.drop 495)
theorem codeAt_SG_divmod_128_64 : CodeAt signImage 0x1820#64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 520).take 18 = CODE_divmod_128_64 := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 520)
theorem codeAt_SG_unrank_cw : CodeAt signImage 0x1868#64 CODE_unrank_cw := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 538).take 32 = CODE_unrank_cw := by decide +kernel
  exact h ▸ List.take_prefix 32 (signImage.code.drop 538)
theorem codeAt_SG_check_hmsg : CodeAt signImage 0x18e8#64 CODE_check_hmsg_SG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 570).take 36 = CODE_check_hmsg_SG := by decide +kernel
  exact h ▸ List.take_prefix 36 (signImage.code.drop 570)
theorem codeAt_SG_decode_hmsg_fields : CodeAt signImage 0x1978#64 CODE_decode_hmsg_fields := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 606).take 101 = CODE_decode_hmsg_fields := by decide +kernel
  exact h ▸ List.take_prefix 101 (signImage.code.drop 606)
theorem codeAt_SG_build_dp0_only : CodeAt signImage 0x1b0c#64 CODE_build_dp0_only := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 707).take 55 = CODE_build_dp0_only := by decide +kernel
  exact h ▸ List.take_prefix 55 (signImage.code.drop 707)
theorem codeAt_SG_build_cum_a : CodeAt signImage 0x1be8#64 CODE_build_cum_a := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 762).take 46 = CODE_build_cum_a := by decide +kernel
  exact h ▸ List.take_prefix 46 (signImage.code.drop 762)
/-- Sign-image copy of `CODE_unrank_wots_mitm` (prologue/epilogue use the shared millicode `SgMilli`). -/
def CODE_unrank_wots_mitm_SG : List (BitVec 32) := [
  0xf9010113#32, 0x1c0012ef#32, 0x00fff2b7#32, 0x70028293#32, 0x00751313#32, 0x006282b3#32, 0x0182b403#32, 0x0202b483#32,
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
  0x9c1ff0ef#32, 0x00050c93#32, 0x00060d13#32, 0x000b8513#32, 0x000c0593#32, 0x00000613#32, 0x00001db7#32, 0x260d8d93#32,
  0x40ca06b3#32, 0xfff68693#32, 0x00d69293#32, 0x005982b3#32, 0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x000023b7#32,
  0x40728333#32, 0x003b1393#32, 0x40730333#32, 0x00000713#32, 0x03671063#32, 0x02058e63#32, 0x0002be03#32, 0x01cce663#32,
  0x41cc8cb3#32, 0x02c0006f#32, 0x00000593#32, 0x0340006f#32, 0x00059663#32, 0x0002be03#32, 0x0100006f#32, 0x00068a63#32,
  0x00033e03#32, 0x02de0e33#32, 0x01ccec63#32, 0x41cc8cb3#32, 0x00170713#32, 0xff828293#32, 0xff830313#32, 0xfb5ff06f#32,
  0x00361e93#32, 0x0540136f#32, 0xf7466ce3#32, 0x41790533#32, 0x00100293#32, 0x418285b3#32, 0x00000613#32, 0x40ca86b3#32,
  0xfff68693#32, 0x00d69293#32, 0x005982b3#32, 0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x000023b7#32, 0x40728333#32,
  0x003b1393#32, 0x40730333#32, 0x00000713#32, 0x03671063#32, 0x02058e63#32, 0x0002be03#32, 0x01cd6663#32, 0x41cd0d33#32,
  0x02c0006f#32, 0x00000593#32, 0x0340006f#32, 0x0002be03#32, 0x00058a63#32, 0x00068863#32, 0x00033e83#32, 0x02de8eb3#32,
  0x01de0e33#32, 0x01cd6c63#32, 0x41cd0d33#32, 0x00170713#32, 0xff828293#32, 0xff830313#32, 0xfb5ff06f#32, 0x00ca0eb3#32,
  0x003e9e93#32, 0x7b50036f#32, 0xf7566ae3#32, 0x01600293#32, 0x00540463#32, 0x0a0db423#32, 0x00000293#32, 0x00000313#32,
  0x00329393#32, 0x007d83b3#32, 0x0003be03#32, 0x016e0863#32, 0x00128293#32, 0xfe82e6e3#32, 0x0080006f#32, 0x00028313#32,
  0x0a6db823#32, 0x07000293#32, 0x6b50006f#32]
theorem codeAt_SG_unrank_wots_mitm : CodeAt signImage 0x1ca0#64 CODE_unrank_wots_mitm_SG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 808).take 211 = CODE_unrank_wots_mitm_SG := by decide +kernel
  exact h ▸ List.take_prefix 211 (signImage.code.drop 808)
def CODE_store_le_bytes : List (BitVec 32) := [
  0x00c502b3#32, 0x00b50023#32, 0x0085d593#32, 0x00150513#32, 0xfe556ae3#32, 0x00008067#32
]
theorem codeAt_SG_store_le_bytes : CodeAt signImage 0x1fec#64 CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1019).take 6 = CODE_store_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 6 (signImage.code.drop 1019)
def CODE_bgs_build_owner : List (BitVec 32) := [
  0xf7010113#32, 0x65d002ef#32, 0x7250036f#32, 0x06e13423#32, 0x000012b7#32, 0x0e028293#32, 0x0002b303#32, 0x03049393#32,
  0x00736a33#32, 0x00100293#32, 0x00400a93#32, 0x00041663#32, 0x00000293#32, 0x0140006f#32, 0x00b00313#32, 0x00641663#32,
  0x00200293#32, 0x00200a93#32, 0x06513823#32, 0x00b00313#32, 0x14641263#32, 0x00000b13#32, 0x000012b7#32, 0x0000b337#32,
  0x10130313#32, 0x010b1393#32, 0x00736333#32, 0x0062b023#32, 0x0142b423#32, 0x01003383#32, 0x01803e03#32, 0x0072b823#32,
  0x01c2bc23#32, 0x6bd0036f#32, 0x00000293#32, 0x00001537#32, 0x6890036f#32, 0x01063283#32, 0x01863303#32, 0x06513c23#32,
  0x08613023#32, 0x00000b93#32, 0x001b1c13#32, 0x017c0c33#32, 0x000b9c63#32, 0x000012b7#32, 0x04028293#32, 0x0002b503#32,
  0x0082b583#32, 0x00c0006f#32, 0x07813503#32, 0x08013583#32, 0x00000613#32, 0x2000bcb7#32, 0x300c8c93#32, 0x010c1293#32,
  0x005cecb3#32, 0x053c1e63#32, 0x000012b7#32, 0x24028293#32, 0x0102bd03#32, 0x01300313#32, 0x41a30db3#32, 0x000c8693#32,
  0x000a0713#32, 0x00000793#32, 0x000d8813#32, 0x00100893#32, 0xa1cff0ef#32, 0x000022b7#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x000c8693#32, 0x000a0713#32, 0x000d8793#32, 0x000d0813#32, 0x00100893#32, 0x9f4ff0ef#32, 0x01c0006f#32,
  0x000c8693#32, 0x000a0713#32, 0x00000793#32, 0x01300813#32, 0x00100893#32, 0x9d8ff0ef#32, 0x0005c2b7#32, 0x20028293#32,
  0x005c1313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001b8b93#32, 0x00200293#32, 0xf25be6e3#32,
  0x001b0b13#32, 0x00200293#32, 0xec5b68e3#32, 0x00400b13#32, 0x0700006f#32, 0x00f4fb93#32, 0x004b9b93#32, 0x00000c13#32,
  0x01000c93#32, 0x018b82b3#32, 0x00629293#32, 0x005902b3#32, 0x5250036f#32, 0x40000513#32, 0x00c41293#32, 0x00556533#32,
  0x010c1293#32, 0x00556533#32, 0x000a0593#32, 0x914ff0ef#32, 0x08600693#32, 0x8a8ff0ef#32, 0x0005c2b7#32, 0x20028293#32,
  0x005c1313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001c0c13#32, 0xfb9c66e3#32, 0x01000b13#32,
  0x00000b93#32, 0x417a8c33#32, 0xfffc0c13#32, 0x07013283#32, 0x00329293#32, 0x01000337#32, 0x94030313#32, 0x005302b3#32,
  0x018282b3#32, 0x0002cc83#32, 0xfff00d13#32, 0x0009c663#32, 0x0179dd33#32, 0x001d4d13#32, 0x00000d93#32, 0x0005c2b7#32,
  0x20028293#32, 0x005d9313#32, 0x006282b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x30000693#32, 0x00c41293#32,
  0x0056e6b3#32, 0x010d9293#32, 0x0056e6b3#32, 0x01cc1293#32, 0x0056e6b3#32, 0x07ad9c63#32, 0x06d13c23#32, 0x000012b7#32,
  0x24028293#32, 0x003c1313#32, 0x006282b3#32, 0x0002b383#32, 0x08713023#32, 0x407c8833#32, 0x09013423#32, 0x000a0713#32,
  0x00000793#32, 0x00000893#32, 0x884ff0ef#32, 0x00241293#32, 0x00528293#32, 0x018282b3#32, 0x00529293#32, 0x00002337#32,
  0x005302b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x07813683#32, 0x000a0713#32, 0x08813783#32, 0x08013803#32,
  0x00000893#32, 0x848ff0ef#32, 0x0180006f#32, 0x000a0713#32, 0x00000793#32, 0x000c8813#32, 0x00000893#32, 0x830ff0ef#32,
  0x0005c2b7#32, 0x40028293#32, 0x005d9313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001d8d93#32,
  0xf16deee3#32, 0x001b5b13#32, 0x2910006f#32, 0x0005c2b7#32, 0x40028293#32, 0x006d9313#32, 0x006282b3#32, 0x3990036f#32,
  0x50000513#32, 0x00c41293#32, 0x00556533#32, 0x010d9293#32, 0x00556533#32, 0x01cc1293#32, 0x00556533#32, 0x000a0593#32,
  0xf81fe0ef#32, 0x018462b3#32, 0x00029663#32, 0x1f9000ef#32, 0x00c0006f#32, 0x08600693#32, 0xf05fe0ef#32, 0x0005c2b7#32,
  0x20028293#32, 0x005d9313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001d8d93#32, 0xf96de8e3#32,
  0x001b8b93#32, 0xe75be0e3#32, 0x0005c2b7#32, 0x20028293#32, 0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x06813e83#32,
  0x006eb023#32, 0x007eb423#32, 0x01ceb823#32, 0x09000293#32, 0x2c90006f#32]
theorem codeAt_SG_bgs_build_owner : CodeAt signImage 0x2004#64 CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1025).take 245 = CODE_bgs_build_owner := by decide +kernel
  exact h ▸ List.take_prefix 245 (signImage.code.drop 1025)
def CODE_bgs_sign : List (BitVec 32) := [
  0xfb010113#32, 0x295002ef#32, 0x000a0437#32, 0x000a44b7#32, 0x00200513#32, 0x000012b7#32, 0x1e028293#32, 0x0582b583#32,
  0x06028613#32, 0x0f5000ef#32, 0x000012b7#32, 0x18028293#32, 0x0582b903#32, 0xfa028293#32, 0x0582b983#32, 0x00000a13#32,
  0x10000a93#32, 0x00b00513#32, 0x000a0593#32, 0x00000613#32, 0xfff00693#32, 0x012a1463#32, 0x00098693#32, 0x006a1713#32,
  0x00e40733#32, 0xbc9ff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x00a00b13#32, 0x00100513#32, 0x000012b7#32, 0x1e028293#32,
  0x003b1313#32, 0x006282b3#32, 0x0002b583#32, 0x00001637#32, 0x24060613#32, 0x085000ef#32, 0x003b1313#32, 0x000012b7#32,
  0x18028293#32, 0x006282b3#32, 0x0002b903#32, 0x000012b7#32, 0x12028293#32, 0x006282b3#32, 0x0002b983#32, 0x00000a13#32,
  0x10000a93#32, 0x000b0513#32, 0x000a0593#32, 0x00040613#32, 0xfff00693#32, 0x012a1463#32, 0x00098693#32, 0x006a1713#32,
  0x00e48733#32, 0xb49ff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x00040293#32, 0x00048413#32, 0x00028493#32, 0xfffb0b13#32,
  0xf60b1ae3#32, 0x00000513#32, 0x000012b7#32, 0x1e028293#32, 0x0002b583#32, 0x06028613#32, 0x001000ef#32, 0x000012b7#32,
  0x11028293#32, 0x0002b903#32, 0x01028293#32, 0x0002b983#32, 0x00000a13#32, 0x01000a93#32, 0x0005cbb7#32, 0x00000513#32,
  0x000a0593#32, 0x00040613#32, 0xfff00693#32, 0x012a1463#32, 0x00098693#32, 0x005a1713#32, 0x00eb8733#32, 0xad1ff0ef#32,
  0x001a0a13#32, 0xfd5a6ce3#32, 0x000012b7#32, 0x0e028293#32, 0x0002bc03#32, 0x00000a13#32, 0x01000a93#32, 0x00003b37#32,
  0x0a0b0b13#32, 0x014952b3#32, 0x0012c293#32, 0x00529293#32, 0x005b82b3#32, 0x005a1313#32, 0x006b0333#32, 0x0002b383#32,
  0x0082be03#32, 0x0102be83#32, 0x00733023#32, 0x01c33423#32, 0x01d33823#32, 0x001ada93#32, 0x00000993#32, 0x00699293#32,
  0x005b82b3#32, 0x13d0036f#32, 0x60000513#32, 0x01099293#32, 0x00556533#32, 0x01ca1293#32, 0x00556533#32, 0x000c0593#32,
  0xd2dfe0ef#32, 0x7ac000ef#32, 0x00599293#32, 0x005b82b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x00198993#32,
  0xfb59eee3#32, 0x001a0a13#32, 0x00300293#32, 0xf65a6ce3#32, 0x00395293#32, 0x0012c293#32, 0x00529293#32, 0x005b82b3#32,
  0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x066b3023#32, 0x067b3423#32, 0x07cb3823#32, 0x000bb503#32, 0x008bb583#32,
  0x010bb603#32, 0x020bb683#32, 0x028bb703#32, 0x030bb783#32, 0x05000293#32, 0x07d0006f#32]
theorem codeAt_SG_bgs_sign : CodeAt signImage 0x23d8#64 CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1270).take 150 = CODE_bgs_sign := by decide +kernel
  exact h ▸ List.take_prefix 150 (signImage.code.drop 1270)
def CODE_ht_subtree : List (BitVec 32) := [
  0x06051663#32, 0x01759e63#32, 0x000012b7#32, 0x36028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x00008067#32,
  0xff010113#32, 0x00113023#32, 0x0385f663#32, 0x00000693#32, 0x01659463#32, 0x00100693#32, 0x00058613#32, 0x000a0513#32,
  0x000a8593#32, 0x000c8713#32, 0x000d0793#32, 0xd65fe0ef#32, 0x0140006f#32, 0x00058613#32, 0x000a0513#32, 0x000a8593#32,
  0xf91fe0ef#32, 0x01000293#32, 0x0350006f#32, 0xfc010113#32, 0x7e8002ef#32, 0x00050413#32, 0x00058493#32, 0xfff40513#32,
  0x00100293#32, 0x00a29933#32, 0xf79ff0ef#32, 0x02a13023#32, 0x02b13423#32, 0x02c13823#32, 0xfff40513#32, 0x012485b3#32,
  0xf61ff0ef#32, 0x00050793#32, 0x00058813#32, 0x00060893#32, 0x02013603#32, 0x02813683#32, 0x03013703#32, 0x049b6463#32,
  0x00191293#32, 0x005482b3#32, 0x025b7e63#32, 0xfff40313#32, 0x00531313#32, 0x0005c3b7#32, 0x60038393#32, 0x00638333#32,
  0x012482b3#32, 0x005b7a63#32, 0x00f33023#32, 0x01033423#32, 0x01133823#32, 0x0100006f#32, 0x00c33023#32, 0x00d33423#32,
  0x00e33823#32, 0x20000513#32, 0x00ca1293#32, 0x00556533#32, 0x0084d2b3#32, 0x01029293#32, 0x00556533#32, 0xfff40293#32,
  0x01c29293#32, 0x00556533#32, 0x000a8593#32, 0xb89fe0ef#32, 0x608000ef#32, 0x04000293#32, 0x7580006f#32]
theorem codeAt_SG_ht_subtree : CodeAt signImage 0x2630#64 CODE_ht_subtree := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1420).take 79 = CODE_ht_subtree := by decide +kernel
  exact h ▸ List.take_prefix 79 (signImage.code.drop 1420)
def CODE_ht_leaf_skip : List (BitVec 32) := [
  0xfc010113#32, 0x70c002ef#32, 0x00050413#32, 0x00300513#32, 0x00000593#32, 0x00040613#32, 0x01600693#32, 0x0005d737#32,
  0x80070713#32, 0x00500793#32, 0xd79fe0ef#32, 0x00000a93#32, 0x0005d4b7#32, 0x80048493#32, 0x00001937#32, 0x26090913#32,
  0x0004b503#32, 0x0084b583#32, 0x00000613#32, 0x000036b7#32, 0x01041293#32, 0x0056e6b3#32, 0x01ca9293#32, 0x0056e6b3#32,
  0x00000713#32, 0x00000793#32, 0x00093383#32, 0x02a00e13#32, 0x407e0833#32, 0x00100893#32, 0xb4dfe0ef#32, 0x00a4b023#32,
  0x00b4b423#32, 0x00c4b823#32, 0x001a8a93#32, 0x02048493#32, 0x00890913#32, 0x01600293#32, 0xfa5ae4e3#32, 0x04000293#32,
  0x6a80006f#32]
theorem codeAt_SG_ht_leaf_skip : CodeAt signImage 0x276c#64 CODE_ht_leaf_skip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1499).take 41 = CODE_ht_leaf_skip := by decide +kernel
  exact h ▸ List.take_prefix 41 (signImage.code.drop 1499)
def CODE_unrank_chk : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0xc88ff0ef#32, 0x00013083#32, 0x01010113#32, 0x000012b7#32, 0x26028293#32, 0x00000313#32,
  0x00000393#32, 0x0002be03#32, 0x01ae6463#32, 0x00138393#32, 0x00828293#32, 0x00130313#32, 0xff9366e3#32, 0x00300e13#32,
  0x007e7e63#32, 0x0a813e83#32, 0x000e8863#32, 0xfffe8e93#32, 0x0bd13423#32, 0xfd408067#32, 0xfdc08067#32, 0x00008067#32]
theorem codeAt_SG_unrank_chk : CodeAt signImage 0x2810#64 CODE_unrank_chk := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1540).take 24 = CODE_unrank_chk := by decide +kernel
  exact h ▸ List.take_prefix 24 (signImage.code.drop 1540)
def CODE_ht_sign : List (BitVec 32) := [
  0xf4010113#32, 0x5f0002ef#32, 0x06a13423#32, 0x06b13823#32, 0x06c13c23#32, 0x08d13023#32, 0x08e13423#32, 0x08f13823#32,
  0x00000a13#32, 0x00fffdb7#32, 0x680d8d93#32, 0x080d8d93#32, 0x000012b7#32, 0x0e02b303#32, 0x000db383#32, 0x010dbe03#32,
  0x01c383b3#32, 0x00735ab3#32, 0x003a1393#32, 0x007282b3#32, 0x0e82bb03#32, 0x001b4b93#32, 0x008dbc03#32, 0x018dbc83#32,
  0x020dbd03#32, 0xfffd0d13#32, 0x00300293#32, 0x025a1263#32, 0x200b8293#32, 0x00529293#32, 0x00050337#32, 0x005302b3#32,
  0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0200006f#32, 0x000a0513#32, 0x000a8593#32, 0x000b8613#32, 0x00000693#32,
  0x000c8713#32, 0x000d0793#32, 0xac9fe0ef#32, 0x000012b7#32, 0x36028293#32, 0x23400fef#32, 0x030db603#32, 0xef5fe0ef#32,
  0x000012b7#32, 0x004a1313#32, 0x006282b3#32, 0x0aa2b023#32, 0x0ab2b423#32, 0x00060413#32, 0x000012b7#32, 0x0152b423#32,
  0x01028293#32, 0x06810313#32, 0x1f400fef#32, 0x03061e13#32, 0x01028293#32, 0x08010313#32, 0x1e400fef#32, 0x03161e93#32,
  0x0002b823#32, 0x0002bc23#32, 0x004b1293#32, 0x014282b3#32, 0x00829293#32, 0x0042e493#32, 0x01c4e4b3#32, 0x01d4e4b3#32,
  0x00000913#32, 0x038db983#32, 0x00d00293#32, 0x0a513423#32, 0x01891313#32, 0x0064e333#32, 0x00001537#32, 0x00653023#32,
  0x00000293#32, 0x5680036f#32, 0x00063503#32, 0x00863583#32, 0x01063603#32, 0x048db683#32, 0x050db703#32, 0x058db783#32,
  0xdedfe0ef#32, 0x040db283#32, 0x00557863#32, 0x030db303#32, 0x026573b3#32, 0x00838a63#32, 0x00190913#32, 0xfb396ae3#32,
  0x000a0513#32, 0x0e00006f#32, 0x000012b7#32, 0x07028293#32, 0x003a1313#32, 0x006282b3#32, 0x0122b023#32, 0x000a0513#32,
  0xe01ff0ef#32, 0x00300293#32, 0x0c5a0263#32, 0x000db403#32, 0xfff40493#32, 0x00100293#32, 0x00929933#32, 0x00048513#32,
  0x00000593#32, 0xbfdff0ef#32, 0x06810293#32, 0x11c00fef#32, 0x00048513#32, 0x00090593#32, 0xbe9ff0ef#32, 0x08010293#32,
  0x10800fef#32, 0x0005c9b7#32, 0x60098993#32, 0x00549293#32, 0x013282b3#32, 0x08010313#32, 0x012b6463#32, 0x06810313#32,
  0x0dc00fef#32, 0x078db283#32, 0x00098313#32, 0x00000693#32, 0x00040713#32, 0x09c00f6f#32, 0x00001337#32, 0x31033483#32,
  0x0005d437#32, 0x80040413#32, 0x00549313#32, 0x00830333#32, 0x001a0293#32, 0x00100713#32, 0x00070693#32, 0x07400f6f#32,
  0x070db283#32, 0x00040313#32, 0x00048693#32, 0x000c8713#32, 0x06000f6f#32, 0x001a0a13#32, 0x00400293#32, 0xdc5a68e3#32,
  0xfff00513#32, 0x0c000293#32, 0x3c40006f#32, 0x000b0513#32, 0xc8dff0ef#32, 0x200b0413#32, 0x00145413#32, 0x000032b7#32,
  0x46028293#32, 0x000504b7#32, 0x00700913#32, 0x00144313#32, 0x00531313#32, 0x00930333#32, 0x04400fef#32, 0x00145413#32,
  0x02028293#32, 0xfff90913#32, 0xfe0912e3#32, 0xf6dff06f#32, 0x00529293#32, 0x000023b7#32, 0x007282b3#32, 0x00000793#32,
  0x00d78663#32, 0x01800fef#32, 0x02028293#32, 0x02030313#32, 0x00178793#32, 0xfee7e6e3#32, 0x000f0067#32, 0x00033503#32,
  0x00833583#32, 0x01033603#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x000f8067#32]
theorem codeAt_SG_ht_sign : CodeAt signImage 0x2870#64 CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1564).take 190 = CODE_ht_sign := by decide +kernel
  exact h ▸ List.take_prefix 190 (signImage.code.drop 1564)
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
  0x05000293#32, 0x1e00006f#32, 0x000a3583#32, 0x00800613#32, 0xb14ff0ef#32, 0x008a3683#32, 0x00068593#32, 0x00040613#32,
  0xb04ff0ef#32, 0x000f8067#32]
theorem codeAt_SG_pack_sig : CodeAt signImage 0x2b68#64 CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1754).take 98 = CODE_pack_sig := by decide +kernel
  exact h ▸ List.take_prefix 98 (signImage.code.drop 1754)

def CODE_cw_wsearch_SG : List (BitVec 32) := [
  0x01000337#32, 0xb1830313#32, 0x13700e13#32, 0x00050e63#32, 0x27030313#32, 0x0a700e13#32, 0x00100293#32, 0x00550663#32,
  0x15030313#32, 0x08f00e13#32, 0x00000393#32, 0x00100f93#32, 0x407e0eb3#32, 0x03fe8663#32, 0x01c38eb3#32, 0x001ede93#32,
  0x001e9f13#32, 0x01e30f33#32, 0x000f5f03#32, 0x01e5e663#32, 0x000e8393#32, 0xfddff06f#32, 0x000e8e13#32, 0xfd5ff06f#32,
  0x00038593#32, 0xb15fe06f#32]
theorem codeAt_SG_cw_wsearch : CodeAt signImage 0x2cf0#64 CODE_cw_wsearch_SG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1852).take 26 = CODE_cw_wsearch_SG := by decide +kernel
  exact h ▸ List.take_prefix 26 (signImage.code.drop 1852)
abbrev SG_PC_rep_leaf : BitVec 64 := 0x2d58#64
/-- Leaf nodes in sign: `[0]` from `ht_leaf` (layer in `s0`), `[1]` from `ht_pad_leaf` (layer in `a3`). Layer 3 goes to `hout_nodem`, the
others to `rep_nodem`. -/
def CODE_rep_leaf : List (BitVec 32) := [
  0x00040693#32, 0xffd68293#32, 0x00029463#32, 0xd4cfe06f#32]
theorem codeAt_SG_rep_leaf : CodeAt signImage 0x2d58#64 CODE_rep_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1878).take 4 = CODE_rep_leaf := by decide +kernel
  exact h ▸ List.take_prefix 4 (signImage.code.drop 1878)
abbrev SG_PC_rep_nodem : BitVec 64 := 0x2d68#64
theorem codeAt_SG_rep_body : CodeAt signImage 0x2d68#64 CODE_rep_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1882).take 20 = CODE_rep_nodem := by decide +kernel
  exact h ▸ List.take_prefix 20 (signImage.code.drop 1882)
/-- `j hout_nodem + 4` -/
theorem codeAt_SG_rep_jmp : CodeAt signImage 0x2db8#64 [0xcfcfe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1902).take 1 = [0xcfcfe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 1902)
abbrev SG_PC_bbo_top2 : BitVec 64 := 0x2dbc#64
/-- Depth 0 of few-time rounds `1..11`: keep both chain ends in place of hashing them. -/
def CODE_bbo_top2 : List (BitVec 32) := [
  0x00000d93#32, 0xd60c1863#32, 0xd6040663#32, 0x0005c2b7#32, 0x40028293#32, 0x0202b303#32, 0x0282b383#32, 0x0302be03#32,
  0x06813e83#32, 0x026eb023#32, 0x027eb423#32, 0x03ceb823#32, 0xdc8ff06f#32]
theorem codeAt_SG_bbo_top2 : CodeAt signImage 0x2dbc#64 CODE_bbo_top2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1903).take 13 = CODE_bbo_top2 := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 1903)


abbrev SG_PC_mirror0_x6k6 : BitVec 64 := 0x2ed8#64
def CODE_mirror0_x6k6 : List (BitVec 32) := [
  0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00030067#32]
theorem codeAt_SG_mirror0_x6k6 : CodeAt signImage SG_PC_mirror0_x6k6 CODE_mirror0_x6k6 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1974).take 7 = CODE_mirror0_x6k6 := by decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 1974)

abbrev SG_PC_mirror1_x5k9 : BitVec 64 := 0x2ef4#64
def CODE_mirror1_x5k9 : List (BitVec 32) := [
  0x03003303#32, 0x00653c23#32, 0x03803303#32, 0x02653023#32, 0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32,
  0x02053c23#32, 0x00028067#32]
theorem codeAt_SG_mirror1_x5k9 : CodeAt signImage SG_PC_mirror1_x5k9 CODE_mirror1_x5k9 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1981).take 10 = CODE_mirror1_x5k9 := by decide +kernel
  exact h ▸ List.take_prefix 10 (signImage.code.drop 1981)

abbrev SG_PC_mirror2_x6k4 : BitVec 64 := 0x2f1c#64
def CODE_mirror2_x6k4 : List (BitVec 32) := [
  0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00030067#32]
theorem codeAt_SG_mirror2_x6k4 : CodeAt signImage SG_PC_mirror2_x6k4 CODE_mirror2_x6k4 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1991).take 5 = CODE_mirror2_x6k4 := by decide +kernel
  exact h ▸ List.take_prefix 5 (signImage.code.drop 1991)

abbrev SG_PC_mirror3_x6k4 : BitVec 64 := 0x2f30#64
def CODE_mirror3_x6k4 : List (BitVec 32) := [
  0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00030067#32]
theorem codeAt_SG_mirror3_x6k4 : CodeAt signImage SG_PC_mirror3_x6k4 CODE_mirror3_x6k4 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1996).take 5 = CODE_mirror3_x6k4 := by decide +kernel
  exact h ▸ List.take_prefix 5 (signImage.code.drop 1996)

abbrev SG_PC_mirror4_x6k4 : BitVec 64 := 0x2f44#64
def CODE_mirror4_x6k4 : List (BitVec 32) := [
  0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00030067#32]
theorem codeAt_SG_mirror4_x6k4 : CodeAt signImage SG_PC_mirror4_x6k4 CODE_mirror4_x6k4 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2001).take 5 = CODE_mirror4_x6k4 := by decide +kernel
  exact h ▸ List.take_prefix 5 (signImage.code.drop 2001)

abbrev SG_PC_mirror5_x6k4 : BitVec 64 := 0x2f58#64
def CODE_mirror5_x6k4 : List (BitVec 32) := [
  0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32, 0x00160613#32, 0x00030067#32]
theorem codeAt_SG_mirror5_x6k4 : CodeAt signImage SG_PC_mirror5_x6k4 CODE_mirror5_x6k4 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2006).take 5 = CODE_mirror5_x6k4 := by decide +kernel
  exact h ▸ List.take_prefix 5 (signImage.code.drop 2006)

end ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
