import ShrincsGolfCandidate.M167_2832.Machine.LayoutKeygen

namespace ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Images ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! ### VF labels and function `CodeAt` slices -/
abbrev VF_PC_vf_start : BitVec 64 := 0x1000#64
abbrev VF_PC_vf_fail : BitVec 64 := 0x1164#64
abbrev VF_PC_hout_node_c1 : BitVec 64 := 0x1170#64
abbrev VF_PC_hout_nodem : BitVec 64 := 0x11a0#64
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x11d4#64
abbrev VF_PC_run_chain : BitVec 64 := 0x1224#64
abbrev VF_PC_rc_init_w0 : BitVec 64 := 0x126c#64
abbrev VF_PC_rc_loop : BitVec 64 := 0x127c#64
abbrev VF_PC_rc_done : BitVec 64 := 0x12d4#64
abbrev VF_PC_divmod_144_nhtx : BitVec 64 := 0x12d8#64
abbrev VF_PC_dm144_sub : BitVec 64 := 0x1318#64
abbrev VF_PC_dm144_done : BitVec 64 := 0x132c#64
abbrev VF_PC_divmod_128_64 : BitVec 64 := 0x133c#64
abbrev VF_PC_dm128_loop : BitVec 64 := 0x134c#64
abbrev VF_PC_dm128_skip : BitVec 64 := 0x136c#64
abbrev VF_PC_unrank_cw : BitVec 64 := 0x1384#64
abbrev VF_PC_ucw_i_loop : BitVec 64 := 0x13ac#64
abbrev VF_PC_ucw_lim_ok : BitVec 64 := 0x13bc#64
abbrev VF_PC_ucw_d_loop : BitVec 64 := 0x13cc#64
abbrev VF_PC_ucw_pick : BitVec 64 := 0x13e8#64
abbrev VF_PC_check_hmsg : BitVec 64 := 0x1404#64
abbrev VF_PC_chm_fail : BitVec 64 := 0x149c#64
abbrev VF_PC_decode_hmsg_fields : BitVec 64 := 0x14a4#64
abbrev VF_PC_dhf_lf_loop : BitVec 64 := 0x157c#64
abbrev VF_PC_dhf_ow_loop : BitVec 64 := 0x15cc#64
abbrev VF_PC_dhf_rk2_loop : BitVec 64 := 0x1620#64
abbrev VF_PC_dhf_rk3_loop : BitVec 64 := 0x1640#64
abbrev VF_PC_build_dp0_only : BitVec 64 := 0x1658#64
abbrev VF_PC_dp0_k_loop : BitVec 64 := 0x1670#64
abbrev VF_PC_dp0_maxs_ok : BitVec 64 := 0x1684#64
abbrev VF_PC_dp0_s_loop : BitVec 64 := 0x16a4#64
abbrev VF_PC_build_cum_a : BitVec 64 := 0x1734#64
abbrev VF_PC_bcuma_loop : BitVec 64 := 0x1738#64
abbrev VF_PC_unrank_wots_mitm : BitVec 64 := 0x1738#64
abbrev VF_PC_uwm_bsearch : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_bs_lo : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_bs_hi : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_bs_done : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_shape_b : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_sb_loop : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_sb_sub0 : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_sb_sub1 : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_sb_hit0 : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_sb_hit1 : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_have_split : BitVec 64 := 0x17a4#64
abbrev VF_PC_uwm_L_i : BitVec 64 := 0x17c4#64
abbrev VF_PC_uwm_L_d : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_L_pick_b : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_L_not_b : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_L_c1 : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_L_cmp : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_L_d_next : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_L_picked : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_R_i : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_R_d : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_R_pick_b : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_R_not_b : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_R_cmp : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_R_d_next : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_R_picked : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_s1i_scan : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_s1i_loop : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_s1i_found : BitVec 64 := 0x17d4#64
abbrev VF_PC_uwm_s1i_store : BitVec 64 := 0x17d4#64
abbrev VF_PC_load_le_bytes : BitVec 64 := 0x1810#64
abbrev VF_PC_llb_loop : BitVec 64 := 0x181c#64
abbrev VF_PC_load_le_15 : BitVec 64 := 0x183c#64
abbrev VF_PC_divmod_limbs32 : BitVec 64 := 0x18e8#64
abbrev VF_PC_dml_loop : BitVec 64 := 0x1900#64
abbrev VF_PC_unpack_sig : BitVec 64 := 0x1928#64
abbrev VF_PC_us_load_limbs : BitVec 64 := 0x1968#64
abbrev VF_PC_us_head_loop : BitVec 64 := 0x19ac#64
abbrev VF_PC_us_167_loop : BitVec 64 := 0x1a3c#64
abbrev VF_PC_us_167_nl_ok : BitVec 64 := 0x1a70#64
abbrev VF_PC_us_r0c_loop : BitVec 64 := 0x1b88#64
abbrev VF_PC_us_b120_ge64 : BitVec 64 := 0x1ba8#64
abbrev VF_PC_us_b120_ge128 : BitVec 64 := 0x1bbc#64
abbrev VF_PC_us_b120_done : BitVec 64 := 0x1bc4#64
abbrev VF_PC_us_r0m_loop : BitVec 64 := 0x1c0c#64
abbrev VF_PC_us_r1_loop : BitVec 64 := 0x1c5c#64
abbrev VF_PC_us_fail : BitVec 64 := 0x1cac#64
abbrev VF_PC_us_ret : BitVec 64 := 0x1cb0#64
abbrev VF_PC_bgs_verify : BitVec 64 := 0x1cdc#64
abbrev VF_PC_bv_round_loop : BitVec 64 := 0x1d30#64
abbrev VF_PC_bv_chk11 : BitVec 64 := 0x1d44#64
abbrev VF_PC_bv_unrank : BitVec 64 := 0x1d54#64
abbrev VF_PC_bv_leaf_gl : BitVec 64 := 0x1dfc#64
abbrev VF_PC_bv_climb_init : BitVec 64 := 0x1e44#64
abbrev VF_PC_bv_climb_loop : BitVec 64 := 0x1e48#64
abbrev VF_PC_bv_idx_odd : BitVec 64 := 0x1f40#64
abbrev VF_PC_bv_do_merge : BitVec 64 := 0x1f58#64
abbrev VF_PC_bv_node_c1 : BitVec 64 := 0x1f90#64
abbrev VF_PC_bv_node_done : BitVec 64 := 0x1f98#64
abbrev VF_PC_bv_mk_loop : BitVec 64 := 0x1fd0#64
abbrev VF_PC_bv_mk_odd : BitVec 64 := 0x1ffc#64
abbrev VF_PC_bv_mk_merge : BitVec 64 := 0x2014#64
abbrev VF_PC_bv_top_odd : BitVec 64 := 0x207c#64
abbrev VF_PC_bv_ret : BitVec 64 := 0x2094#64
abbrev VF_PC_ht_verify : BitVec 64 := 0x20d0#64
abbrev VF_PC_hv_layer_loop : BitVec 64 := 0x2124#64
abbrev VF_PC_hv_zbuf : BitVec 64 := 0x2280#64
abbrev VF_PC_hv_chain_loop : BitVec 64 := 0x22b0#64
abbrev VF_PC_hv_ch_reg : BitVec 64 := 0x22bc#64
abbrev VF_PC_hv_ch_load : BitVec 64 := 0x22c4#64
abbrev VF_PC_hv_climb_n_ok : BitVec 64 := 0x239c#64
abbrev VF_PC_hv_mk_loop : BitVec 64 := 0x23a8#64
abbrev VF_PC_hv_sib_auth0 : BitVec 64 := 0x23c8#64
abbrev VF_PC_hv_sib_narr : BitVec 64 := 0x23d4#64
abbrev VF_PC_hv_sib_ready : BitVec 64 := 0x23e4#64
abbrev VF_PC_hv_mk_odd : BitVec 64 := 0x2408#64
abbrev VF_PC_hv_mk_hash : BitVec 64 := 0x2420#64
abbrev VF_PC_hv_top_odd : BitVec 64 := 0x24a4#64
abbrev VF_PC_hv_next_layer : BitVec 64 := 0x24bc#64
abbrev VF_PC_hv_ok : BitVec 64 := 0x24c4#64
abbrev VF_PC_hv_fail : BitVec 64 := 0x24cc#64
abbrev VF_PC_cw_wsearch : BitVec 64 := 0x250c#64
abbrev VF_PC_hv_ret : BitVec 64 := 0x24d0#64
abbrev VF_PC_rep_sel : BitVec 64 := 0x2574#64
abbrev VF_PC_rep_nodem : BitVec 64 := 0x2584#64
abbrev VF_PC_bv_top2 : BitVec 64 := 0x25d8#64
abbrev VF_PC_wots_mitm_split_c2 : BitVec 64 := 0x2674#64
abbrev VF_PC_wots_unrank_left_c2 : BitVec 64 := 0x283c#64
abbrev VF_PC_wots_unrank_right_c2 : BitVec 64 := 0x2908#64
abbrev VF_PC_wots_s1_idxs : BitVec 64 := 0x29d8#64
abbrev VF_PC_ht_vf_slot_c2 : BitVec 64 := 0x2a40#64
abbrev VF_PC_hout_e0 : BitVec 64 := 0x2a78#64
abbrev VF_PC_e1_fin : BitVec 64 := 0x2a84#64
abbrev VF_PC_rep_nodem_e2 : BitVec 64 := 0x2a90#64
abbrev VF_PC_authtop_recon : BitVec 64 := 0x2b20#64
abbrev VF_PC_us_merkle_small : BitVec 64 := 0x2b5c#64
abbrev VF_PC_load_le_14 : BitVec 64 := 0x2bfc#64
abbrev VF_PC_hv_l3_pk_check : BitVec 64 := 0x2c38#64

def CODE_vf_start : List (BitVec 32) := [
  0x521010ef#32, 0x16050063#32, 0x00001537#32, 0x00300293#32, 0x00553023#32, 0x00001337#32, 0x06030313#32, 0x00033383#32,
  0x00833e03#32, 0x00753423#32, 0x01c53823#32, 0x03003383#32, 0x00753c23#32, 0x03803383#32, 0x02753023#32, 0x04003383#32,
  0x02753423#32, 0x04803383#32, 0x02753823#32, 0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32,
  0x00000073#32, 0x3a0000ef#32, 0x0e050e63#32, 0x00058413#32, 0x00058513#32, 0x430000ef#32, 0x000012b7#32, 0x09028293#32,
  0x0002b303#32, 0x0082b383#32, 0x01000e37#32, 0x900e0e13#32, 0x030e3e03#32, 0x03c30eb3#32, 0x03c33f33#32, 0x03c38fb3#32,
  0x01ff0f33#32, 0x008e8eb3#32, 0x008ebfb3#32, 0x01ff0f33#32, 0x2710106f#32, 0x04300313#32, 0x0a6ff663#32, 0x000012b7#32,
  0x34028293#32, 0x01d2b023#32, 0x01e2b423#32, 0x0002b823#32, 0x40d000ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32,
  0x00068a13#32, 0x00070a93#32, 0x00078b13#32, 0x00010537#32, 0x00b00593#32, 0x02b00613#32, 0x18d00693#32, 0x55c000ef#32,
  0x00028537#32, 0x00a00593#32, 0x04100613#32, 0x20800693#32, 0x548000ef#32, 0x620000ef#32, 0x00048513#32, 0x00090593#32,
  0x00098613#32, 0x000a0693#32, 0x000a8713#32, 0x000b0793#32, 0x7a1000ef#32, 0x02050863#32, 0x0200006f#32, 0x04028293#32,
  0x0002b303#32, 0x02003383#32, 0x00731e63#32, 0x0082b303#32, 0x02803383#32, 0x00731863#32, 0x00100293#32, 0x00000513#32,
  0x00000073#32, 0x00100293#32, 0x00100513#32, 0x00000073#32
]
theorem codeAt_VF_vf_start : CodeAt verifyImage 0x1000#64 CODE_vf_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 0).take 92 = CODE_vf_start := by decide +kernel
  exact h ▸ List.take_prefix 92 (verifyImage.code.drop 0)

theorem codeAt_VF_hout_node_c1 : CodeAt verifyImage 0x1170#64 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 92).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (verifyImage.code.drop 92)

def CODE_hout_nodem_VF : List (BitVec 32) := [
  0x0d90106f#32, 0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b303#32, 0x02737333#32, 0x01059593#32,
  0x0105d593#32, 0x03031313#32, 0x0065e5b3#32, 0x00000613#32, 0x00008067#32
]
theorem codeAt_VF_hout_nodem : CodeAt verifyImage 0x11a0#64 CODE_hout_nodem_VF := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 104).take 13 = CODE_hout_nodem_VF := by decide +kernel
  exact h ▸ List.take_prefix 13 (verifyImage.code.drop 104)

theorem codeAt_VF_hout_nodem_body : CodeAt verifyImage 0x11a4#64 CODE_hout_nodem_body := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 105).take 12 = CODE_hout_nodem_body := by decide +kernel
  exact h ▸ List.take_prefix 12 (verifyImage.code.drop 105)

theorem codeAt_VF_hash_merge_m : CodeAt verifyImage 0x11d4#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 117).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (verifyImage.code.drop 117)

theorem codeAt_VF_run_chain : CodeAt verifyImage 0x1224#64 CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 137).take 45 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 45 (verifyImage.code.drop 137)

def CODE_divmod_144_nhtx : List (BitVec 32) := [
  0x03061293#32, 0x01f2d293#32, 0x02f5d313#32, 0x0062e2b3#32, 0x02f2b3b3#32, 0x02d38e33#32, 0x02d3beb3#32, 0x02e38f33#32,
  0x01ee8eb3#32, 0x41c50f33#32, 0x01c53fb3#32, 0x41d58eb3#32, 0x41fe8eb3#32, 0x02eee063#32, 0x00ee9463#32, 0x00df6c63#32,
  0x00df3fb3#32, 0x40df0f33#32, 0x40ee8eb3#32, 0x41fe8eb3#32, 0x00138393#32, 0x00038513#32, 0x000f0593#32, 0x000e8613#32,
  0x00008067#32
]
theorem codeAt_VF_divmod_144_nhtx : CodeAt verifyImage 0x12d8#64 CODE_divmod_144_nhtx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 182).take 25 = CODE_divmod_144_nhtx := by decide +kernel
  exact h ▸ List.take_prefix 25 (verifyImage.code.drop 182)

def CODE_divmod_128_64 : List (BitVec 32) := [
  0x02c5d6b3#32, 0x02c5f2b3#32, 0x00000313#32, 0x04000393#32, 0x00129293#32, 0x03f55e13#32, 0x01c2e2b3#32, 0x00151513#32,
  0x00131313#32, 0x00c2e663#32, 0x40c282b3#32, 0x00136313#32, 0xfff38393#32, 0xfc039ee3#32, 0x00030513#32, 0x00068593#32,
  0x00028613#32, 0x00008067#32
]
theorem codeAt_VF_divmod_128_64 : CodeAt verifyImage 0x133c#64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 207).take 18 = CODE_divmod_128_64 := by decide +kernel
  exact h ▸ List.take_prefix 18 (verifyImage.code.drop 207)

def CODE_unrank_cw : List (BitVec 32) := [
  0x010002b7#32, 0x94028293#32, 0x00351313#32, 0x006282b3#32, 0x0042c683#32, 0x0052c703#32, 0x0062c783#32, 0x01000837#32,
  0x96080813#32, 0x00000893#32, 0x01128333#32, 0x00034383#32, 0x00e3e463#32, 0x00070393#32, 0x01178e33#32, 0x005e1e13#32,
  0x01c80e33#32, 0x00000e93#32, 0x41d70f33#32, 0x01ee0f33#32, 0x000f4f83#32, 0x01f5e863#32, 0x41f585b3#32, 0x001e8e93#32,
  0xffd3f4e3#32, 0x00389f13#32, 0x01e60f33#32, 0x01df3023#32, 0x41d70733#32, 0x00188893#32, 0xfad8e8e3#32, 0x00008067#32
]
theorem codeAt_VF_unrank_cw : CodeAt verifyImage 0x1384#64 CODE_unrank_cw := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 225).take 32 = CODE_unrank_cw := by decide +kernel
  exact h ▸ List.take_prefix 32 (verifyImage.code.drop 225)

def CODE_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x01000337#32, 0x90030313#32, 0x0082b703#32, 0x00675713#32, 0x00033383#32, 0x06777e63#32,
  0x0102b783#32, 0x00833e03#32, 0x00000013#32, 0x0182b803#32, 0x00000013#32, 0x01033e83#32, 0x03d75f33#32, 0x01833f83#32,
  0x03f7d8b3#32, 0x02033383#32, 0x027f0f33#32, 0x011f0f33#32, 0x02833e03#32, 0x05cf7263#32, 0x03033f83#32, 0x03ff75b3#32,
  0x03d773b3#32, 0x03833e03#32, 0x03c3f3b3#32, 0x38400e93#32, 0x03d3d3b3#32, 0x0002bf03#32, 0x013f5f93#32, 0x001fff93#32,
  0x00139393#32, 0x01f3e633#32, 0x00af5693#32, 0x1ff6f693#32, 0x00100513#32, 0x00008067#32, 0x00000513#32, 0x00008067#32
]
theorem codeAt_VF_check_hmsg : CodeAt verifyImage 0x1404#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 257).take 40 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 40 (verifyImage.code.drop 257)

def CODE_decode_hmsg_fields : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x01000337#32, 0x90030313#32, 0x000013b7#32, 0x0e038393#32, 0x02a3b423#32, 0x0002b583#32,
  0x0082b603#32, 0x00665693#32, 0x01033e03#32, 0x03c6f6b3#32, 0x03833e83#32, 0x03d6f733#32, 0x03d6d6b3#32, 0x01e00f13#32,
  0x03e777b3#32, 0x03e75733#32, 0x03e77833#32, 0x03e758b3#32, 0x01f5fe13#32, 0x00579793#32, 0x01c7e7b3#32, 0x0055de13#32,
  0x01fe7e13#32, 0x00581813#32, 0x01c86833#32, 0x00a5de93#32, 0x1ffefe93#32, 0x0135de13#32, 0x001e7e13#32, 0x00189893#32,
  0x01c8e8b3#32, 0x00f3b423#32, 0x0103b823#32, 0x01d3bc23#32, 0x0313b023#32, 0x00a81e13#32, 0x01c7e7b3#32, 0x014e9e13#32,
  0x01c7e7b3#32, 0x01d89e13#32, 0x01c7e7b3#32, 0x00f3b023#32, 0x0145de13#32, 0x00fe7e13#32, 0x00001eb7#32, 0x110e8e93#32,
  0x01ceb023#32, 0x0185df13#32, 0x00001fb7#32, 0x120f8f93#32, 0x00001737#32, 0x16870713#32, 0x00ff7793#32, 0x00ffb023#32,
  0x004f5f13#32, 0x008f8f93#32, 0xfeefe8e3#32, 0x03c5d793#32, 0x00ffb023#32, 0x00065793#32, 0x00f7f793#32, 0x00ffb423#32,
  0x00465793#32, 0x0037f793#32, 0x00ffb823#32, 0x00001f37#32, 0x180f0f13#32, 0x01cf3023#32, 0x00001fb7#32, 0x120f8f93#32,
  0x00001737#32, 0x17870713#32, 0x00fe7e13#32, 0x004e1e13#32, 0x000fb783#32, 0x00fe6e33#32, 0x008f0f13#32, 0x01cf3023#32,
  0x008f8f93#32, 0xfeefe2e3#32, 0x00001f37#32, 0x1e0f0f13#32, 0x20000f93#32, 0x03f6f733#32, 0x03f6d7b3#32, 0x00ef3023#32,
  0x04ff3c23#32, 0x01833f83#32, 0x0102b683#32, 0x03f6f6b3#32, 0x00000013#32, 0x008f0793#32, 0x030f0813#32, 0x7ff6f893#32,
  0x00b6d693#32, 0x0117b023#32, 0x00878793#32, 0xff07e8e3#32, 0x0182b683#32, 0x03f6f6b3#32, 0x058f0813#32, 0x7ff6f893#32,
  0x00b6d693#32, 0x0117b023#32, 0x00878793#32, 0xff07e8e3#32, 0x00008067#32
]
theorem codeAt_VF_decode_hmsg_fields : CodeAt verifyImage 0x14a4#64 CODE_decode_hmsg_fields := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 297).take 109 = CODE_decode_hmsg_fields := by decide +kernel
  exact h ▸ List.take_prefix 109 (verifyImage.code.drop 297)

def CODE_build_dp0_only : List (BitVec 32) := [
  0x00100293#32, 0x40553023#32, 0xfff60713#32, 0x00361793#32, 0x00100813#32, 0x40050893#32, 0x00002f37#32, 0x01e88eb3#32,
  0x02e802b3#32, 0x00d2e463#32, 0x00068293#32, 0x00428293#32, 0xffc2f293#32, 0x00329293#32, 0x00588fb3#32, 0x00088e13#32,
  0x40f88f33#32, 0x000e8513#32, 0x00000393#32, 0x000e3283#32, 0x000f3303#32, 0x005383b3#32, 0x010f3283#32, 0x406383b3#32,
  0x405382b3#32, 0x00553023#32, 0x008e3283#32, 0x008f3303#32, 0x005383b3#32, 0x018f3283#32, 0x406383b3#32, 0x405382b3#32,
  0x00553423#32, 0x010e3283#32, 0x010f3303#32, 0x005383b3#32, 0x020f3283#32, 0x406383b3#32, 0x405382b3#32, 0x00553823#32,
  0x018e3283#32, 0x018f3303#32, 0x005383b3#32, 0x028f3283#32, 0x406383b3#32, 0x405382b3#32, 0x00553c23#32, 0x020e0e13#32,
  0x02050513#32, 0x020f0f13#32, 0xf9fe62e3#32, 0x000e8893#32, 0x00180813#32, 0xf505f2e3#32, 0x00008067#32
]
theorem codeAt_VF_build_dp0_only : CodeAt verifyImage 0x1658#64 CODE_build_dp0_only := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 406).take 55 = CODE_build_dp0_only := by decide +kernel
  exact h ▸ List.take_prefix 55 (verifyImage.code.drop 406)

def CODE_build_cum_a : List (BitVec 32) := [
  0x00008067#32
]
theorem codeAt_VF_build_cum_a : CodeAt verifyImage 0x1734#64 CODE_build_cum_a := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 461).take 1 = CODE_build_cum_a := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 461)

def CODE_unrank_wots_mitm : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00fff2b7#32, 0x70028293#32,
  0x00751313#32, 0x006282b3#32, 0x0182b403#32, 0x0202b483#32, 0x0282b903#32, 0x0602b983#32, 0x0682ba03#32, 0x41440ab3#32,
  0xffe48b13#32, 0x6d9000ef#32, 0x0040006f#32, 0xb99ff0ef#32, 0x00050c93#32, 0x00060d13#32, 0x00001db7#32, 0x260d8d93#32,
  0x084010ef#32, 0x14c010ef#32, 0x01600293#32, 0x00540463#32, 0x0a0db423#32, 0x20c010ef#32, 0x0040006f#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32,
  0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x07010113#32, 0x00008067#32
]
theorem codeAt_VF_unrank_wots_mitm : CodeAt verifyImage 0x1738#64 CODE_unrank_wots_mitm := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 462).take 54 = CODE_unrank_wots_mitm := by decide +kernel
  exact h ▸ List.take_prefix 54 (verifyImage.code.drop 462)

def CODE_load_le_bytes : List (BitVec 32) := [
  0x00000293#32, 0x00000313#32, 0x00b503b3#32, 0x00054e03#32, 0x006e1e33#32, 0x01c2e2b3#32, 0x00830313#32, 0x00150513#32,
  0xfe7566e3#32, 0x00028513#32, 0x00008067#32
]
theorem codeAt_VF_load_le_bytes : CodeAt verifyImage 0x1810#64 CODE_load_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 516).take 11 = CODE_load_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 11 (verifyImage.code.drop 516)

def CODE_load_le_15 : List (BitVec 32) := [
  0x00054283#32, 0x00154303#32, 0x00831313#32, 0x0062e2b3#32, 0x00254303#32, 0x01031313#32, 0x0062e2b3#32, 0x00354303#32,
  0x01831313#32, 0x0062e2b3#32, 0x00454303#32, 0x02031313#32, 0x0062e2b3#32, 0x00554303#32, 0x02831313#32, 0x0062e2b3#32,
  0x00654303#32, 0x03031313#32, 0x0062e2b3#32, 0x00754303#32, 0x03831313#32, 0x0062e2b3#32, 0x00854583#32, 0x00954303#32,
  0x00831313#32, 0x0065e5b3#32, 0x00a54303#32, 0x01031313#32, 0x0065e5b3#32, 0x00b54303#32, 0x01831313#32, 0x0065e5b3#32,
  0x00c54303#32, 0x02031313#32, 0x0065e5b3#32, 0x00d54303#32, 0x02831313#32, 0x0065e5b3#32, 0x00e54303#32, 0x03031313#32,
  0x0065e5b3#32, 0x00028513#32, 0x00008067#32
]
theorem codeAt_VF_load_le_15 : CodeAt verifyImage 0x183c#64 CODE_load_le_15 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 527).take 43 = CODE_load_le_15 := by decide +kernel
  exact h ▸ List.take_prefix 43 (verifyImage.code.drop 527)

def CODE_divmod_limbs32 : List (BitVec 32) := [
  0x00002337#32, 0x80030313#32, 0xfff58293#32, 0x00329293#32, 0x005302b3#32, 0x00000393#32, 0x0002be03#32, 0x02039393#32,
  0x01c3e3b3#32, 0x02a3deb3#32, 0x02a3f3b3#32, 0x01d2b023#32, 0xff828293#32, 0xfe62f2e3#32, 0x00038513#32, 0x00008067#32
]
theorem codeAt_VF_divmod_limbs32 : CodeAt verifyImage 0x18e8#64 CODE_divmod_limbs32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 570).take 16 = CODE_divmod_limbs32 := by decide +kernel
  exact h ▸ List.take_prefix 16 (verifyImage.code.drop 570)

def CODE_unpack_sig : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x00001437#32, 0xa7e40413#32, 0x000024b7#32, 0x80048493#32, 0x00002937#32, 0x98890913#32,
  0x00040513#32, 0x00400593#32, 0xea1ff0ef#32, 0x00a4b023#32, 0x00440413#32, 0x00848493#32, 0xff24e4e3#32, 0x0100006f#32,
  0x00100593#32, 0xe85ff0ef#32, 0x00a4b023#32, 0x00000413#32, 0x00a00493#32, 0x01000937#32, 0xac090913#32, 0x000029b7#32,
  0xa0098993#32, 0x00341293#32, 0x00590333#32, 0x00033503#32, 0x03100593#32, 0xf2dff0ef#32, 0x00341293#32, 0x00598333#32,
  0x00a33023#32, 0x00140413#32, 0xfc946ee3#32, 0x00000413#32, 0x00300493#32, 0x05098913#32, 0x002caa37#32, 0xeafa0a13#32,
  0x000a0513#32, 0x02e00593#32, 0xef9ff0ef#32, 0x08f00293#32, 0x02557333#32, 0x02555533#32, 0x00693023#32, 0x02557333#32,
  0x02555533#32, 0x00693423#32, 0x00a93823#32, 0x01890913#32, 0x00140413#32, 0xfc9466e3#32, 0x0080006f#32, 0x06a9bc23#32,
  0x00000413#32, 0x01f00493#32, 0x09898913#32, 0x13cc3a37#32, 0x761a0a13#32, 0x02c00593#32, 0x00a00293#32, 0x02546663#32,
  0x02300593#32, 0x01400293#32, 0x02546063#32, 0x01a00593#32, 0x01e00293#32, 0x00546a63#32, 0x01100593#32, 0x02800293#32,
  0x00546463#32, 0x00200593#32, 0x000a0513#32, 0xe75ff0ef#32, 0x08700293#32, 0x02557333#32, 0x02555533#32, 0x00693023#32,
  0x02557333#32, 0x02555533#32, 0x00693423#32, 0x02557333#32, 0x02555533#32, 0x00693823#32, 0x00a93c23#32, 0x02090913#32,
  0x00140413#32, 0xf89468e3#32, 0x0ac0106f#32, 0x04300513#32, 0x00800593#32, 0xe2dff0ef#32, 0x00a93023#32, 0x00890913#32,
  0xfe9966e3#32, 0x000022b7#32, 0x80028293#32, 0x0002b303#32, 0x0082b383#32, 0x00730333#32, 0x1c031663#32, 0x000012b7#32,
  0x07028293#32, 0x0009b303#32, 0x0062b023#32, 0x0089b303#32, 0x0062b423#32, 0x0109b303#32, 0x0062b823#32, 0x0189b303#32,
  0x0062bc23#32, 0x0489ba83#32, 0x00001437#32, 0xa6240413#32, 0x00040513#32, 0x00800593#32, 0xcf1ff0ef#32, 0x000012b7#32,
  0x06028293#32, 0x00a2b023#32, 0x00840513#32, 0x00400593#32, 0xcd9ff0ef#32, 0x0100006f#32, 0x1ff37313#32, 0x01831313#32,
  0x00656533#32, 0x000012b7#32, 0x06028293#32, 0x00a2b423#32, 0x00c40513#32, 0x00800593#32, 0xcb1ff0ef#32, 0x00050b13#32,
  0x01440513#32, 0x00800593#32, 0xca1ff0ef#32, 0x00050b93#32, 0x05000413#32, 0x00000493#32, 0x08500913#32, 0x00002a37#32,
  0x00040513#32, 0xcb1ff0ef#32, 0x00aa3023#32, 0x00058513#32, 0x04000293#32, 0x0054f663#32, 0x009b5333#32, 0x0200006f#32,
  0x08000293#32, 0x0054f863#32, 0xfc048393#32, 0x007bd333#32, 0x00c0006f#32, 0xf8048393#32, 0x007ad333#32, 0x00137313#32,
  0x03831313#32, 0x00656533#32, 0x00a48393#32, 0x00339393#32, 0x007983b3#32, 0x0003be03#32, 0x039e1e93#32, 0x01d56533#32,
  0x00aa3423#32, 0x007e5e93#32, 0x01da3823#32, 0x00f40413#32, 0x020a0a13#32, 0x00148493#32, 0xf924e4e3#32, 0x00000493#32,
  0x02500913#32, 0x00040513#32, 0x7ed000ef#32, 0x00aa3023#32, 0x00058513#32, 0x08f48393#32, 0x00339393#32, 0x007983b3#32,
  0x0003be03#32, 0x030e1e13#32, 0x01c56533#32, 0x00aa3423#32, 0x000a3823#32, 0x00e40413#32, 0x020a0a13#32, 0x00148493#32,
  0xfd24e2e3#32, 0x00000493#32, 0x00500913#32, 0x00001a37#32, 0x090a0a13#32, 0x00040513#32, 0x00800593#32, 0xbadff0ef#32,
  0x00aa3023#32, 0x00840513#32, 0x00500593#32, 0xb9dff0ef#32, 0x00448393#32, 0x00339393#32, 0x007983b3#32, 0x0003be03#32,
  0x028e1e13#32, 0x01c56533#32, 0x00aa3423#32, 0x00d40413#32, 0x010a0a13#32, 0x00148493#32, 0xfb24eee3#32, 0x00100513#32,
  0x0080006f#32, 0x00000513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x05010113#32, 0x00008067#32
]
theorem codeAt_VF_unpack_sig : CodeAt verifyImage 0x1928#64 CODE_unpack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 586).take 237 = CODE_unpack_sig := by decide +kernel
  exact h ▸ List.take_prefix 237 (verifyImage.code.drop 586)

def CODE_bgs_verify : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x000012b7#32, 0x0e028293#32,
  0x0002b403#32, 0x00b00493#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00100513#32, 0x00400a93#32, 0x00049663#32,
  0x00000513#32, 0x0140006f#32, 0x00b00293#32, 0x00549663#32, 0x00200513#32, 0x00200a93#32, 0x06a13423#32, 0x000012b7#32,
  0x1e028293#32, 0x00349313#32, 0x006282b3#32, 0x0002b583#32, 0x00001637#32, 0x24060613#32, 0x798000ef#32, 0x00349293#32,
  0x00001337#32, 0x18030313#32, 0x00530333#32, 0x00033b03#32, 0x00001337#32, 0x12030313#32, 0x00530333#32, 0x00033b83#32,
  0x030b1393#32, 0x00746c33#32, 0x00b00293#32, 0x04549a63#32, 0x000022b7#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0x2000b6b7#32, 0x30068693#32, 0x010b9293#32, 0x0056e6b3#32, 0x000c0713#32, 0x000012b7#32, 0x24028293#32, 0x0102b803#32,
  0x01300313#32, 0x410307b3#32, 0x00100893#32, 0xc3cff0ef#32, 0x00050913#32, 0x00058993#32, 0x00060a13#32, 0x04c0006f#32,
  0x40000513#32, 0x00c49293#32, 0x00556533#32, 0x010b9293#32, 0x00556533#32, 0x000c0593#32, 0x00090613#32, 0x00098693#32,
  0x000a0713#32, 0x000c8793#32, 0x000d0813#32, 0x000d8893#32, 0xba8ff0ef#32, 0x08700693#32, 0xb3cff0ef#32, 0x00050913#32,
  0x00058993#32, 0x00060a13#32, 0x00000c93#32, 0x419a8d33#32, 0xfffd0d13#32, 0x06813283#32, 0x00329293#32, 0x01000337#32,
  0x94030313#32, 0x005302b3#32, 0x01a282b3#32, 0x0002cd83#32, 0x00090513#32, 0x00098593#32, 0x000a0613#32, 0x30000693#32,
  0x00c49293#32, 0x0056e6b3#32, 0x010b9293#32, 0x0056e6b3#32, 0x01cd1293#32, 0x0056e6b3#32, 0x000c0713#32, 0x00000793#32,
  0x000d8813#32, 0x00000893#32, 0xb80ff0ef#32, 0x06a13823#32, 0x06b13c23#32, 0x08c13023#32, 0x00249293#32, 0x00928293#32,
  0x01a282b3#32, 0x00529293#32, 0x00002337#32, 0x005302b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x001bc393#32,
  0x30000693#32, 0x00c49293#32, 0x0056e6b3#32, 0x01039293#32, 0x0056e6b3#32, 0x01cd1293#32, 0x0056e6b3#32, 0x000c0713#32,
  0x000012b7#32, 0x24028293#32, 0x003d1313#32, 0x006282b3#32, 0x0002b803#32, 0x410d87b3#32, 0x00000893#32, 0xb0cff0ef#32,
  0x001bf293#32, 0x02029063#32, 0x00050793#32, 0x00058813#32, 0x00060893#32, 0x07013603#32, 0x07813683#32, 0x08013703#32,
  0x01c0006f#32, 0x00060713#32, 0x00058693#32, 0x00050613#32, 0x07013783#32, 0x07813803#32, 0x08013883#32, 0x6800006f#32,
  0x50000513#32, 0x00c49293#32, 0x00556533#32, 0x010b9293#32, 0x00556533#32, 0x01cd1293#32, 0x00556533#32, 0x000c0593#32,
  0xa58ff0ef#32, 0x01a4e2b3#32, 0x00029663#32, 0x5fc000ef#32, 0x00c0006f#32, 0x08700693#32, 0x9dcff0ef#32, 0x00050913#32,
  0x00058993#32, 0x00060a13#32, 0x001c8c93#32, 0xeb5ce0e3#32, 0xfff48493#32, 0xd804d0e3#32, 0x000012b7#32, 0x11028293#32,
  0x0002bb83#32, 0x00000c93#32, 0x00300a93#32, 0x00003b37#32, 0x0a0b0b13#32, 0x005c9293#32, 0x005b02b3#32, 0x001bf313#32,
  0x02031063#32, 0x00090613#32, 0x00098693#32, 0x000a0713#32, 0x0002b783#32, 0x0082b803#32, 0x0102b883#32, 0x01c0006f#32,
  0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x00090793#32, 0x00098813#32, 0x000a0893#32, 0x001bdb93#32, 0x60000513#32,
  0x010b9293#32, 0x00556533#32, 0x01cc9293#32, 0x00556533#32, 0x00040593#32, 0x9a4ff0ef#32, 0x25d000ef#32, 0x00050913#32,
  0x00058993#32, 0x00060a13#32, 0x001c8c93#32, 0xf95ce4e3#32, 0x060b3283#32, 0x068b3303#32, 0x070b3383#32, 0x001bfe13#32,
  0x020e1063#32, 0x00090513#32, 0x00098593#32, 0x000a0613#32, 0x00028693#32, 0x00030713#32, 0x00038793#32, 0x01c0006f#32,
  0x00028513#32, 0x00030593#32, 0x00038613#32, 0x00090693#32, 0x00098713#32, 0x000a0793#32, 0x00013083#32, 0x00813403#32,
  0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32,
  0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x09010113#32, 0x00008067#32
]
theorem codeAt_VF_bgs_verify : CodeAt verifyImage 0x1cdc#64 CODE_bgs_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 823).take 253 = CODE_bgs_verify := by decide +kernel
  exact h ▸ List.take_prefix 253 (verifyImage.code.drop 823)

def CODE_ht_verify : List (BitVec 32) := [
  0xf6010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x06a13423#32, 0x06b13823#32,
  0x06c13c23#32, 0x08d13023#32, 0x08e13423#32, 0x08f13823#32, 0x00000413#32, 0x00fff2b7#32, 0x70028293#32, 0x00741313#32,
  0x006284b3#32, 0x000012b7#32, 0x0e028293#32, 0x0002b303#32, 0x0004b383#32, 0x0104be03#32, 0x01c383b3#32, 0x00735933#32,
  0x00341393#32, 0x007282b3#32, 0x0082b983#32, 0x000012b7#32, 0x07028293#32, 0x007282b3#32, 0x0002b303#32, 0x07813383#32,
  0x09013e03#32, 0x00400e93#32, 0x00841f13#32, 0x01eeeeb3#32, 0x00c99f13#32, 0x01eeeeb3#32, 0x01831f13#32, 0x01eeeeb3#32,
  0x03039f13#32, 0x01eeeeb3#32, 0x031e1f13#32, 0x01eeeeb3#32, 0x00001537#32, 0x01d53023#32, 0x01253423#32, 0x06813303#32,
  0x07013383#32, 0x08013e03#32, 0x08813e83#32, 0x00653823#32, 0x00753c23#32, 0x03c53023#32, 0x03d53423#32, 0x02053823#32,
  0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00063503#32, 0x00863583#32,
  0x01063603#32, 0x0484b683#32, 0x0504b703#32, 0x0584b783#32, 0x8d8ff0ef#32, 0x0404b283#32, 0x2c557263#32, 0x0304b303#32,
  0x026573b3#32, 0x000012b7#32, 0x00441e13#32, 0x01c28e33#32, 0x0a8e3e83#32, 0x0a0e3e03#32, 0x026e0f33#32, 0x026e3fb3#32,
  0x026e8e33#32, 0x01cf8fb3#32, 0x007f0f33#32, 0x007f3e33#32, 0x01cf8fb3#32, 0x030fde13#32, 0x00004eb7#32, 0x380e8e93#32,
  0x00000013#32, 0x00000013#32, 0x27de7a63#32, 0x37e2b023#32, 0x37f2b423#32, 0x3602b823#32, 0x00040513#32, 0xcccff0ef#32,
  0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x0184ba03#32,
  0x0204ba83#32, 0xfffa8a93#32, 0x000012b7#32, 0x26028293#32, 0x0b02bb03#32, 0x0704bb83#32, 0x00000c13#32, 0x00000c93#32,
  0x790000ef#32, 0x0100006f#32, 0x00c0006f#32, 0x000b8293#32, 0x001b8b93#32, 0x00529293#32, 0x00002337#32, 0x005302b3#32,
  0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x00c41693#32, 0x01099293#32, 0x0056e6b3#32, 0x01cc9293#32, 0x0056e6b3#32,
  0x00090713#32, 0x000012b7#32, 0x26028293#32, 0x003c9313#32, 0x006282b3#32, 0x0002b803#32, 0x410a87b3#32, 0x00100893#32,
  0xf15fe0ef#32, 0x004c9293#32, 0x00001337#32, 0x61030313#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x019612b3#32,
  0x005c6c33#32, 0x001c8c93#32, 0xf74cece3#32, 0x00001537#32, 0x60050513#32, 0x10000313#32, 0x00c41393#32, 0x00736333#32,
  0x01099393#32, 0x00736333#32, 0x028c1393#32, 0x00736333#32, 0x00653023#32, 0x01253423#32, 0x00000293#32, 0x18000593#32,
  0x00001637#32, 0x04060613#32, 0x00000073#32, 0x208000ef#32, 0x00050a13#32, 0x00058a93#32, 0x00060b13#32, 0x0004bb83#32,
  0x00300293#32, 0x00000013#32, 0xfffb8b93#32, 0x0784bc03#32, 0x00098c93#32, 0x00000d13#32, 0x020d0063#32, 0x00300293#32,
  0x02541263#32, 0x00800293#32, 0x005d1e63#32, 0x000012b7#32, 0x34028293#32, 0x0200006f#32, 0x000012b7#32, 0x36028293#32,
  0x0140006f#32, 0x005c1293#32, 0x00002337#32, 0x005302b3#32, 0x001c0c13#32, 0x001cf313#32, 0x02031063#32, 0x000a0613#32,
  0x000a8693#32, 0x000b0713#32, 0x0002b783#32, 0x0082b803#32, 0x0102b883#32, 0x01c0006f#32, 0x0002b603#32, 0x0082b683#32,
  0x0102b703#32, 0x000a0793#32, 0x000a8813#32, 0x000b0893#32, 0x001cdc93#32, 0x20000513#32, 0x00c41293#32, 0x00556533#32,
  0x010c9293#32, 0x00556533#32, 0x01cd1293#32, 0x00556533#32, 0x00090593#32, 0xd91fe0ef#32, 0x12c000ef#32, 0x00050a13#32,
  0x00058a93#32, 0x00060b13#32, 0x001d0d13#32, 0xf57d66e3#32, 0x00300293#32, 0x7c540a63#32, 0x005c1293#32, 0x00002337#32,
  0x005302b3#32, 0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x001cfe93#32, 0x020e9063#32, 0x07413423#32, 0x07513823#32,
  0x07613c23#32, 0x08613023#32, 0x08713423#32, 0x09c13823#32, 0x01c0006f#32, 0x06613423#32, 0x06713823#32, 0x07c13c23#32,
  0x09413023#32, 0x09513423#32, 0x09613823#32, 0x00140413#32, 0xc65ff06f#32, 0x00100513#32, 0x0080006f#32, 0x00000513#32,
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32,
  0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x0a010113#32, 0x00008067#32
]
theorem codeAt_VF_ht_verify : CodeAt verifyImage 0x20d0#64 CODE_ht_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1076).take 271 = CODE_ht_verify := by decide +kernel
  exact h ▸ List.take_prefix 271 (verifyImage.code.drop 1076)

def CODE_cw_wsearch_VF : List (BitVec 32) := [
  0x01000337#32, 0xb1830313#32, 0x13700e13#32, 0x00050e63#32, 0x27030313#32, 0x0a700e13#32, 0x00100293#32, 0x00550663#32,
  0x15030313#32, 0x08f00e13#32, 0x00000393#32, 0x00100f93#32, 0x407e0eb3#32, 0x03fe8663#32, 0x01c38eb3#32, 0x001ede93#32,
  0x001e9f13#32, 0x01e30f33#32, 0x000f5f03#32, 0x01e5e663#32, 0x000e8393#32, 0xfddff06f#32, 0x000e8e13#32, 0xfd5ff06f#32,
  0x00038593#32, 0xe15fe06f#32
]
theorem codeAt_VF_cw_wsearch : CodeAt verifyImage 0x250c#64 CODE_cw_wsearch_VF := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1347).take 26 = CODE_cw_wsearch_VF := by decide +kernel
  exact h ▸ List.take_prefix 26 (verifyImage.code.drop 1347)

def CODE_rep_sel : List (BitVec 32) := [
  0x00147293#32, 0x00528293#32, 0x005d6463#32, 0x5100006f#32
]
theorem codeAt_VF_rep_sel : CodeAt verifyImage 0x2574#64 CODE_rep_sel := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1373).take 4 = CODE_rep_sel := by decide +kernel
  exact h ▸ List.take_prefix 4 (verifyImage.code.drop 1373)

theorem codeAt_VF_rep_body : CodeAt verifyImage 0x2584#64 CODE_rep_nodem_e1_body := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1377).take 19 = CODE_rep_nodem_e1_body := by decide +kernel
  exact h ▸ List.take_prefix 19 (verifyImage.code.drop 1377)

theorem codeAt_VF_rep_jmp : CodeAt verifyImage 0x25d0#64 [0x4b40006f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1396).take 1 = [0x4b40006f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1396)

def CODE_bv_top2 : List (BitVec 32) := [
  0x001bdb93#32, 0x980d10e3#32, 0x96048ee3#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078c93#32, 0x00080d13#32,
  0x00088d93#32, 0x9b1ff06f#32
]
theorem codeAt_VF_bv_top2 : CodeAt verifyImage 0x25d8#64 CODE_bv_top2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1398).take 10 = CODE_bv_top2 := by decide +kernel
  exact h ▸ List.take_prefix 10 (verifyImage.code.drop 1398)

def CODE_wots_mitm_split_c2 : List (BitVec 32) := [
  0x00200293#32, 0x02550063#32, 0x00fff3b7#32, 0x58038393#32, 0x01000313#32, 0x01a00f93#32, 0x00b00513#32, 0x03700f13#32,
  0x01c0006f#32, 0x00fff3b7#32, 0x68038393#32, 0x00800313#32, 0x04200f93#32, 0x00a00513#32, 0x02d00f13#32, 0x00000293#32,
  0x00100693#32, 0x40530e33#32, 0x02de0c63#32, 0x00628e33#32, 0x001e5e13#32, 0x004e1e93#32, 0x01d38eb3#32, 0x000eb703#32,
  0x008eb783#32, 0x00f66a63#32, 0x00f61463#32, 0x00e5e663#32, 0x000e0293#32, 0xfd1ff06f#32, 0x000e0313#32, 0xfc9ff06f#32,
  0x00429e93#32, 0x01d38eb3#32, 0x000eb703#32, 0x008eb783#32, 0x00e5be33#32, 0x40e585b3#32, 0x40f60633#32, 0x41c60633#32,
  0x03f28bb3#32, 0x00da1e13#32, 0x01c98e33#32, 0x400e0e13#32, 0x003b9293#32, 0x005e02b3#32, 0x41790333#32, 0x00331313#32,
  0x006e0333#32, 0x000023b7#32, 0x003b1e13#32, 0x01c383b3#32, 0x00033683#32, 0x40730e33#32, 0x000e3e83#32, 0x02ae8eb3#32,
  0x01d68733#32, 0x407e0e33#32, 0x000e3e83#32, 0x03ee8eb3#32, 0x01d707b3#32, 0x0002be83#32, 0x02fe8833#32, 0x02feb8b3#32,
  0x09166663#32, 0x01161463#32, 0x0905e263#32, 0x0105bfb3#32, 0x410585b3#32, 0x41160633#32, 0x41f60633#32, 0x40728e33#32,
  0x000e3e83#32, 0x02ae8eb3#32, 0x02ee8833#32, 0x02eeb8b3#32, 0x07166863#32, 0x01161463#32, 0x0705e463#32, 0x0105bfb3#32,
  0x410585b3#32, 0x41160633#32, 0x41f60633#32, 0x407e0e33#32, 0x000e3e83#32, 0x03ee8eb3#32, 0x02de8833#32, 0x02deb8b3#32,
  0x05166a63#32, 0x01161463#32, 0x0505e663#32, 0x0105bfb3#32, 0x410585b3#32, 0x41160633#32, 0x41f60633#32, 0x001b8b93#32,
  0x00828293#32, 0xff830313#32, 0xf49ff06f#32, 0x00000c13#32, 0x00058513#32, 0x00060593#32, 0x00078613#32, 0x00008067#32,
  0x00100c13#32, 0x00058513#32, 0x00060593#32, 0x00070613#32, 0x00008067#32, 0x00200c13#32, 0x00058513#32, 0x00060593#32,
  0x00068613#32, 0x00008067#32
]
theorem codeAt_VF_wots_mitm_split_c2 : CodeAt verifyImage 0x2674#64 CODE_wots_mitm_split_c2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1437).take 114 = CODE_wots_mitm_split_c2 := by decide +kernel
  exact h ▸ List.take_prefix 114 (verifyImage.code.drop 1437)

def CODE_wots_unrank_left_c2 : List (BitVec 32) := [
  0x000b8513#32, 0x000c0593#32, 0x00000613#32, 0x000028b7#32, 0x003b1f93#32, 0x01f888b3#32, 0x40ca06b3#32, 0xfff68693#32,
  0x00d69293#32, 0x005982b3#32, 0x40028293#32, 0x00351313#32, 0x006282b3#32, 0x41128333#32, 0x411303b3#32, 0xfff68813#32,
  0x03068833#32, 0x00185813#32, 0x00000713#32, 0x00058793#32, 0x01671663#32, 0x04058263#32, 0xfff58793#32, 0x00079663#32,
  0x0002be03#32, 0x02c0006f#32, 0x00000e13#32, 0x00100f93#32, 0x01f79a63#32, 0x00068e63#32, 0x00033e03#32, 0x02de0e33#32,
  0x0100006f#32, 0x00080663#32, 0x0003be03#32, 0x030e0e33#32, 0x01ccee63#32, 0x41cc8cb3#32, 0x00170713#32, 0xff828293#32,
  0xff830313#32, 0xff838393#32, 0xfa5ff06f#32, 0x00078593#32, 0x00361e93#32, 0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32,
  0x00160613#32, 0xf5466ae3#32, 0x00008067#32
]
theorem codeAt_VF_wots_unrank_left_c2 : CodeAt verifyImage 0x283c#64 CODE_wots_unrank_left_c2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1551).take 51 = CODE_wots_unrank_left_c2 := by decide +kernel
  exact h ▸ List.take_prefix 51 (verifyImage.code.drop 1551)

def CODE_wots_unrank_right_c2 : List (BitVec 32) := [
  0x41790533#32, 0x00200293#32, 0x418285b3#32, 0x00000613#32, 0x000028b7#32, 0x003b1f93#32, 0x01f888b3#32, 0x40ca86b3#32,
  0xfff68693#32, 0x00d69293#32, 0x005982b3#32, 0x40028293#32, 0x00351313#32, 0x006282b3#32, 0x41128333#32, 0x411303b3#32,
  0xfff68813#32, 0x03068833#32, 0x00185813#32, 0x00000713#32, 0x00058793#32, 0x01671663#32, 0x04058063#32, 0xfff58793#32,
  0x0002be03#32, 0x02078663#32, 0x02068463#32, 0x00033e83#32, 0x02de8eb3#32, 0x01de0e33#32, 0x00100f93#32, 0x01f78a63#32,
  0x00080863#32, 0x0003bf03#32, 0x030f0f33#32, 0x01ee0e33#32, 0x01cd6e63#32, 0x41cd0d33#32, 0x00170713#32, 0xff828293#32,
  0xff830313#32, 0xff838393#32, 0xfa9ff06f#32, 0x00078593#32, 0x00ca0eb3#32, 0x003e9e93#32, 0x01dd8eb3#32, 0x00eeb023#32,
  0x40e50533#32, 0x00160613#32, 0xf5566ae3#32, 0x00008067#32
]
theorem codeAt_VF_wots_unrank_right_c2 : CodeAt verifyImage 0x2908#64 CODE_wots_unrank_right_c2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1602).take 52 = CODE_wots_unrank_right_c2 := by decide +kernel
  exact h ▸ List.take_prefix 52 (verifyImage.code.drop 1602)

def CODE_wots_s1_idxs : List (BitVec 32) := [
  0x00000293#32, 0xfff00313#32, 0xfff00393#32, 0x00329e13#32, 0x01cd8e33#32, 0x000e3e83#32, 0x016e9a63#32, 0x00035663#32,
  0x00028313#32, 0x0080006f#32, 0x00028393#32, 0x00128293#32, 0xfc82eee3#32, 0x00035863#32, 0x00000313#32, 0x00100393#32,
  0x01c0006f#32, 0x0003dc63#32, 0x00031663#32, 0x00100393#32, 0x00c0006f#32, 0x00030393#32, 0x00000313#32, 0x0a6db823#32,
  0x0a7dbc23#32, 0x00008067#32
]
theorem codeAt_VF_wots_s1_idxs : CodeAt verifyImage 0x29d8#64 CODE_wots_s1_idxs := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1654).take 26 = CODE_wots_s1_idxs := by decide +kernel
  exact h ▸ List.take_prefix 26 (verifyImage.code.drop 1654)

def CODE_ht_vf_slot_c2_VF : List (BitVec 32) := [
  0x016c9863#32, 0x00141293#32, 0x00128293#32, 0x00008067#32, 0x000012b7#32, 0x26028293#32, 0x0b82b303#32, 0x006c9863#32,
  0x00141293#32, 0x00228293#32, 0x00008067#32, 0x000b8293#32, 0x001b8b93#32, 0x00008067#32
]
theorem codeAt_VF_ht_vf_slot_c2 : CodeAt verifyImage 0x2a40#64 CODE_ht_vf_slot_c2_VF := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1680).take 14 = CODE_ht_vf_slot_c2_VF := by decide +kernel
  exact h ▸ List.take_prefix 14 (verifyImage.code.drop 1680)

def CODE_vf_hout_e0 : List (BitVec 32) := [
  0x000083b7#32, 0x70038393#32, 0xf24fe06f#32
]
theorem codeAt_VF_hout_e0 : CodeAt verifyImage 0x2a78#64 CODE_vf_hout_e0 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1694).take 3 = CODE_vf_hout_e0 := by decide +kernel
  exact h ▸ List.take_prefix 3 (verifyImage.code.drop 1694)

def CODE_vf_e1_fin : List (BitVec 32) := [
  0x000043b7#32, 0x38038393#32, 0xf18fe06f#32
]
theorem codeAt_VF_e1_fin : CodeAt verifyImage 0x2a84#64 CODE_vf_e1_fin := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1697).take 3 = CODE_vf_e1_fin := by decide +kernel
  exact h ▸ List.take_prefix 3 (verifyImage.code.drop 1697)

def CODE_vf_rep_nodem_e2 : List (BitVec 32) := [
  0x00053303#32, 0x40030313#32, 0x40030313#32, 0x01831313#32, 0x01835313#32, 0x00653023#32, 0x00063303#32, 0x00863383#32,
  0x00653823#32, 0x00753c23#32, 0x01063303#32, 0x01863383#32, 0x02653023#32, 0x02753423#32, 0x02053823#32, 0x02053c23#32,
  0x00000293#32, 0x04000593#32, 0x00000073#32, 0x00053303#32, 0x00100393#32, 0x02139393#32, 0x00730333#32, 0x00653023#32,
  0x00063303#32, 0x00863383#32, 0x00653823#32, 0x00753c23#32, 0x01063303#32, 0x01863383#32, 0x02653023#32, 0x02753423#32,
  0x00000073#32, 0x000033b7#32, 0xd0038393#32, 0xe88fe06f#32
]
theorem codeAt_VF_rep_nodem_e2 : CodeAt verifyImage 0x2a90#64 CODE_vf_rep_nodem_e2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1700).take 36 = CODE_vf_rep_nodem_e2 := by decide +kernel
  exact h ▸ List.take_prefix 36 (verifyImage.code.drop 1700)

def CODE_vf_authtop_recon : List (BitVec 32) := [
  0x03fedf93#32, 0x001e9e93#32, 0x001f1f13#32, 0x01ff6f33#32, 0x030f5f93#32, 0x00003337#32, 0xd0030313#32, 0x006fe463#32,
  0xe24fe06f#32, 0x000012b7#32, 0x34028293#32, 0x01d2b023#32, 0x01e2b423#32, 0x0002b823#32, 0xd78fe06f#32
]
theorem codeAt_VF_authtop_recon : CodeAt verifyImage 0x2b20#64 CODE_vf_authtop_recon := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1736).take 15 = CODE_vf_authtop_recon := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 1736)

def CODE_vf_us_merkle_small : List (BitVec 32) := [
  0x00010a37#32, 0x383a0a13#32, 0x00aa1a13#32, 0x207a6a13#32, 0x00aa1a13#32, 0x20ea6a13#32, 0x00004ab7#32, 0x380a8a93#32,
  0x00003b37#32, 0xd00b0b13#32, 0x00000413#32, 0x02400493#32, 0x008a52b3#32, 0x0012f293#32, 0x000a8b93#32, 0x00028463#32,
  0x000b0b93#32, 0x00140313#32, 0x006a52b3#32, 0x0012f293#32, 0x000a8393#32, 0x00028463#32, 0x000b0393#32, 0x027b8533#32,
  0x00145e13#32, 0x01300593#32, 0x41c585b3#32, 0xd21fe0ef#32, 0x03757333#32, 0x03755533#32, 0x00693023#32, 0x00a93423#32,
  0x01090913#32, 0x00240413#32, 0xfa9464e3#32, 0x000b0513#32, 0x00200593#32, 0xcf9fe0ef#32, 0x00a93023#32, 0xed5fe06f#32
]
theorem codeAt_VF_us_merkle_small : CodeAt verifyImage 0x2b5c#64 CODE_vf_us_merkle_small := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1751).take 40 = CODE_vf_us_merkle_small := by decide +kernel
  exact h ▸ List.take_prefix 40 (verifyImage.code.drop 1751)

def CODE_vf_load_le_14 : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x00a13423#32, 0x00800593#32, 0xc05fe0ef#32, 0x00813283#32, 0x00a13423#32, 0x00828513#32,
  0x00600593#32, 0xbf1fe0ef#32, 0x00050593#32, 0x00813503#32, 0x00013083#32, 0x01010113#32, 0x00008067#32
]
theorem codeAt_VF_load_le_14 : CodeAt verifyImage 0x2bfc#64 CODE_vf_load_le_14 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1791).take 15 = CODE_vf_load_le_14 := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 1791)

def CODE_vf_hv_l3_pk_check : List (BitVec 32) := [
  0x000012b7#32, 0x34028293#32, 0x0002b483#32, 0x0082b903#32, 0x0102b983#32, 0x00800d13#32, 0x01cd1d13#32, 0x000032b7#32,
  0x20028293#32, 0x005d6d33#32, 0x001cfb93#32, 0x020b9063#32, 0x000a0613#32, 0x000a8693#32, 0x000b0713#32, 0x00048793#32,
  0x00090813#32, 0x00098893#32, 0x01c0006f#32, 0x00048613#32, 0x00090693#32, 0x00098713#32, 0x000a0793#32, 0x000a8813#32,
  0x000b0893#32, 0x000d0513#32, 0x00000593#32, 0xd30fe0ef#32, 0x00063c03#32, 0x00863c83#32, 0x0014e493#32, 0x020b9063#32,
  0x000a0613#32, 0x000a8693#32, 0x000b0713#32, 0x00048793#32, 0x00090813#32, 0x00098893#32, 0x01c0006f#32, 0x00048613#32,
  0x00090693#32, 0x00098713#32, 0x000a0793#32, 0x000a8813#32, 0x000b0893#32, 0x000d0513#32, 0x00000593#32, 0xce0fe0ef#32,
  0x02003e03#32, 0x02803e83#32, 0x01cc1463#32, 0x01dc8c63#32, 0x00063303#32, 0x00863383#32, 0x01c31463#32, 0x01d38463#32,
  0xfb4ff06f#32, 0xfa8ff06f#32
]
theorem codeAt_VF_hv_l3_pk_check : CodeAt verifyImage 0x2c38#64 CODE_vf_hv_l3_pk_check := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1806).take 58 = CODE_vf_hv_l3_pk_check := by decide +kernel
  exact h ▸ List.take_prefix 58 (verifyImage.code.drop 1806)

end ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
