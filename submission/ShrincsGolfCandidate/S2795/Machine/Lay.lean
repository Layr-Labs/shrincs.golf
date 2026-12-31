import ShrincsGolfCandidate.S2795.Machine.Img
import ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Budgets
abbrev RODATA_LO : Nat := 0xfffb20
abbrev RO_HMSG : Nat := 0xfffd20
abbrev RO_HEAD : Nat := 0xfffd60
abbrev RO_RND : Nat := 0xfffdc0
abbrev RO_SW : Nat := 0xfffe38
abbrev KG_SP : Nat := 0xffff80
abbrev ADDR_HBUF : BitVec 64 := 0x1000#64
abbrev ADDR_HOUT : BitVec 64 := 0x1040#64
abbrev ADDR_R97 : BitVec 64 := 0x1060#64
abbrev ADDR_CTRS : BitVec 64 := 0x1070#64
abbrev ADDR_CARRY : BitVec 64 := 0x1090#64
abbrev ADDR_POS : BitVec 64 := 0x10e0#64
abbrev ADDR_UINIT : BitVec 64 := 0x1110#64
abbrev ADDR_BGS_DIGS : BitVec 64 := 0x1240#64
abbrev ADDR_WOTS_DIGS : BitVec 64 := 0x1260#64
abbrev ADDR_AUTH0 : BitVec 64 := 0x1360#64
abbrev ADDR_TOP_TARGET : BitVec 64 := 0x1380#64
abbrev ADDR_SINGLE : BitVec 64 := 0x13c0#64
abbrev ADDR_LEAVES : BitVec 64 := 0x1400#64
abbrev ADDR_OWNERS : BitVec 64 := 0x1480#64
abbrev ADDR_BGS_RK : BitVec 64 := 0x1500#64
abbrev ADDR_WBUF : BitVec 64 := 0x1600#64
abbrev ADDR_SMALL_LIMBS : BitVec 64 := 0x1800#64
abbrev ADDR_SMALL_DIGS : BitVec 64 := 0x1a00#64
abbrev ADDR_NARR : BitVec 64 := 0x2000#64
abbrev ADDR_MNODES : BitVec 64 := 0x30a0#64
abbrev ADDR_AUTH_TOP : BitVec 64 := 0x3520#64
abbrev ADDR_PRFBUF : BitVec 64 := 0x4000#64
abbrev ADDR_COEF_A : BitVec 64 := 0x4100#64
abbrev ADDR_COEF_B : BitVec 64 := 0x4300#64
abbrev ADDR_PRF14 : BitVec 64 := 0x4500#64
abbrev ADDR_DP43 : BitVec 64 := 0x10000#64
abbrev ADDR_DP55 : BitVec 64 := 0x28000#64
abbrev ADDR_L3_HEAP : BitVec 64 := 0x50000#64
abbrev ADDR_OW_CUR : BitVec 64 := 0x5c200#64
abbrev ADDR_OW_END : BitVec 64 := 0x5c400#64
abbrev ADDR_BAD3 : BitVec 64 := 0x60000#64
abbrev ADDR_BAD2 : BitVec 64 := 0x61000#64
abbrev ADDR_TOPS_A : BitVec 64 := 0xa0000#64
abbrev ADDR_TOPS_B : BitVec 64 := 0xa8000#64
abbrev ADDR_HT_HEAP : BitVec 64 := 0x100000#64
abbrev LB_bbo_r14_j : Nat := 58
abbrev LB_bbo_r14_full : Nat := 92
abbrev LB_bbo_r14_st : Nat := 98
abbrev LB_bbo_gl_leaves : Nat := 110
abbrev LB_bbo_gl_loop : Nat := 115
abbrev LB_bbo_climb_init : Nat := 143
abbrev LB_bbo_k_loop : Nat := 144
abbrev LB_bbo_sib_ok : Nat := 153
abbrev LB_bbo_j_loop : Nat := 154
abbrev LB_bbo_j_full : Nat := 198
abbrev LB_bbo_j_st : Nat := 203
abbrev LB_bbo_p_loop : Nat := 226
abbrev LB_bbo_p_c1 : Nat := 249
abbrev LB_bbo_p_st : Nat := 251
abbrev LB_bbo_out : Nat := 265
abbrev LB_bs_round : Nat := 14
abbrev LB_bs_n_r0 : Nat := 39
abbrev LB_bs_n_ok : Nat := 40
abbrev LB_bs_ow : Nat := 41
abbrev LB_bs_act_ok : Nat := 47
abbrev LB_bs_mk_lvl : Nat := 66
abbrev LB_bs_mk_p : Nat := 81
abbrev LB_bs_top : Nat := 106
abbrev LB_bv_round_loop : Nat := 9
abbrev LB_bv_leaf_gl : Nat := 50
abbrev LB_bv_climb_init : Nat := 68
abbrev LB_bv_climb_loop : Nat := 69
abbrev LB_bv_idx_odd : Nat := 127
abbrev LB_bv_do_merge : Nat := 133
abbrev LB_bv_node : Nat := 143
abbrev LB_bv_node_c1 : Nat := 156
abbrev LB_bv_node_done : Nat := 158
abbrev LB_bv_round_next : Nat := 163
abbrev LB_bv_mk_loop : Nat := 173
abbrev LB_bv_mk_odd : Nat := 184
abbrev LB_bv_mk_merge : Nat := 190
abbrev LB_bv_top_odd : Nat := 218
abbrev LB_bv_ret : Nat := 224
abbrev LB_dp0_k_loop : Nat := 6
abbrev LB_dp0_maxs_ok : Nat := 11
abbrev LB_dp0_s_loop : Nat := 19
abbrev LB_chm_deep : Nat := 44
abbrev LB_chm_fail : Nat := 48
abbrev LB_cf_n : Nat := 14
abbrev LB_cf_prf : Nat := 39
abbrev LB_cf_dig : Nat := 46
abbrev LB_cf_limb : Nat := 54
abbrev LB_dhf_deep : Nat := 21
abbrev LB_dhf_lf4 : Nat := 67
abbrev LB_dhf_lf3 : Nat := 76
abbrev LB_dhf_rk2 : Nat := 106
abbrev LB_dhf_rk3 : Nat := 114
abbrev LB_dm128_loop : Nat := 4
abbrev LB_dm128_skip : Nat := 12
abbrev LB_dm144_sub : Nat := 16
abbrev LB_dm144_done : Nat := 21
abbrev LB_dml_loop : Nat := 6
abbrev LB_hout_t2 : Nat := 1
abbrev LB_htl_zbuf : Nat := 23
abbrev LB_htl_chain_loop : Nat := 27
abbrev LB_htl_full : Nat := 65
abbrev LB_htl_end : Nat := 70
abbrev LB_ho_loop : Nat := 8
abbrev LB_hs_layer_loop : Nat := 21
abbrev LB_hs_auth0_leaf : Nat := 55
abbrev LB_hs_auth0_ready : Nat := 66
abbrev LB_hs_grind_loop : Nat := 108
abbrev LB_hs_grind_next : Nat := 129
abbrev LB_hs_fail : Nat := 131
abbrev LB_hs_grind_hit : Nat := 133
abbrev LB_hs_cnt : Nat := 141
abbrev LB_hs_cnt_n : Nat := 144
abbrev LB_hs_found : Nat := 152
abbrev LB_hs_do_l3 : Nat := 179
abbrev LB_hs_path : Nat := 183
abbrev LB_hs_pa_loop : Nat := 202
abbrev LB_hs_ret : Nat := 219
abbrev LB_tr_leaf : Nat := 19
abbrev LB_tr_have : Nat := 32
abbrev LB_tr_comp : Nat := 39
abbrev LB_tr_call : Nat := 42
abbrev LB_tr_store : Nat := 50
abbrev LB_tr_lvl : Nat := 76
abbrev LB_tr_node : Nat := 77
abbrev LB_tr_single : Nat := 99
abbrev LB_tr_put : Nat := 100
abbrev LB_hv_layer_loop : Nat := 9
abbrev LB_hv_zbuf : Nat := 93
abbrev LB_hv_chain_loop : Nat := 102
abbrev LB_hv_climb_n_ok : Nat := 154
abbrev LB_hv_mk_loop : Nat := 164
abbrev LB_hv_sib_dbl : Nat := 170
abbrev LB_hv_sib_ready : Nat := 172
abbrev LB_hv_mk_odd : Nat := 181
abbrev LB_hv_mk_hash : Nat := 187
abbrev LB_hv_single : Nat := 203
abbrev LB_hv_red_done : Nat := 204
abbrev LB_hv_top_odd : Nat := 223
abbrev LB_hv_next_layer : Nat := 229
abbrev LB_hv_ok : Nat := 231
abbrev LB_hv_fail : Nat := 233
abbrev LB_hv_ret : Nat := 234
abbrev LB_llb_loop : Nat := 3
abbrev LB_mal_loop : Nat := 5
abbrev LB_ps_r0c_loop : Nat := 46
abbrev LB_ps_b120_ge64 : Nat := 63
abbrev LB_ps_b120_ge128 : Nat := 69
abbrev LB_ps_b120_done : Nat := 72
abbrev LB_ps_r0m_loop : Nat := 85
abbrev LB_ps_r1_loop : Nat := 107
abbrev LB_ps_zlimbs : Nat := 147
abbrev LB_ps_tri : Nat := 152
abbrev LB_ps_tri_r : Nat := 156
abbrev LB_ps_head_loop : Nat := 172
abbrev LB_ps_store_limbs : Nat := 184
abbrev LB_pa_loop : Nat := 10
abbrev LB_restore_s8 : Nat := 3
abbrev LB_restore_s7 : Nat := 4
abbrev LB_restore_s5 : Nat := 6
abbrev LB_restore_s2 : Nat := 9
abbrev LB_rc_init_w0 : Nat := 18
abbrev LB_rc_loop : Nat := 22
abbrev LB_rc_done : Nat := 44
abbrev LB_sg_prep_hbuf : Nat := 70
abbrev LB_sg_trial_loop : Nat := 82
abbrev LB_sg_chk_tgt0 : Nat := 101
abbrev LB_sg_chk_memo : Nat := 102
abbrev LB_sg_rem0 : Nat := 136
abbrev LB_sg_rem_st : Nat := 138
abbrev LB_sg_chk_fl2 : Nat := 160
abbrev LB_sg_rej_inc : Nat := 173
abbrev LB_sg_trial_next : Nat := 179
abbrev LB_sg_fail : Nat := 181
abbrev LB_sg_success : Nat := 184
abbrev LB_slb_loop : Nat := 1
abbrev LB_us_load_limbs : Nat := 8
abbrev LB_us_head_loop : Nat := 25
abbrev LB_us_tri : Nat := 38
abbrev LB_us_tri_r : Nat := 42
abbrev LB_us_r0c_loop : Nat := 100
abbrev LB_us_b120_ge64 : Nat := 108
abbrev LB_us_b120_ge128 : Nat := 113
abbrev LB_us_b120_done : Nat := 115
abbrev LB_us_r0m_loop : Nat := 133
abbrev LB_us_r1_loop : Nat := 153
abbrev LB_us_fail : Nat := 173
abbrev LB_us_ret : Nat := 174
abbrev LB_ucw_i_loop : Nat := 10
abbrev LB_ucw_lim_ok : Nat := 14
abbrev LB_ucw_d_loop : Nat := 18
abbrev LB_ucw_pick : Nat := 25
abbrev LB_uh_digit : Nat := 1
abbrev LB_uh_scan : Nat := 3
abbrev LB_uh_pick : Nat := 8
abbrev LB_uw_split : Nat := 18
abbrev LB_uw_sub : Nat := 25
abbrev LB_uw_found : Nat := 32
abbrev LB_vf_fail : Nat := 87
private def Placed (im : Image) (xs : List (BitVec 32)) (n : Nat) : Prop :=
  xs <+: im.code ∧ xs.length = n
abbrev KG_PC_kg_start : BitVec 64 := 0x1000#64
abbrev KG_PC_hout_node_c1 : BitVec 64 := 0x1070#64
abbrev KG_PC_hout_nodem : BitVec 64 := 0x10a0#64
abbrev KG_PC_hash_merge_m : BitVec 64 := 0x10d4#64
abbrev KG_PC_run_chain : BitVec 64 := 0x1124#64
abbrev KG_PC_rep_nodem : BitVec 64 := 0x11d8#64
abbrev KG_PC_mulmod : BitVec 64 := 0x122c#64
abbrev KG_PC_coefs : BitVec 64 := 0x12f4#64
abbrev KG_PC_poly_at : BitVec 64 := 0x1434#64
abbrev KG_PC_ht_leaf : BitVec 64 := 0x1488#64
abbrev KG_PC_ht_tree : BitVec 64 := 0x163c#64
abbrev KG_PC_leaf_pos : BitVec 64 := 0x1834#64
abbrev SG_PC_sg_start : BitVec 64 := 0x1000#64
abbrev SG_PC_hout_node_c1 : BitVec 64 := 0x12f0#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x1320#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x1354#64
abbrev SG_PC_run_chain : BitVec 64 := 0x13a4#64
abbrev SG_PC_rep_nodem : BitVec 64 := 0x1458#64
abbrev SG_PC_mulmod : BitVec 64 := 0x14ac#64
abbrev SG_PC_coefs : BitVec 64 := 0x1574#64
abbrev SG_PC_poly_at : BitVec 64 := 0x16b4#64
abbrev SG_PC_leaf_pos : BitVec 64 := 0x1708#64
abbrev SG_PC_ht_leaf : BitVec 64 := 0x1724#64
abbrev SG_PC_ht_tree : BitVec 64 := 0x18d8#64
abbrev SG_PC_divmod_144_nhtx : BitVec 64 := 0x1ad0#64
abbrev SG_PC_divmod_128_64 : BitVec 64 := 0x1b34#64
abbrev SG_PC_unrank_cw : BitVec 64 := 0x1b7c#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x1bfc#64
abbrev SG_PC_decode_hmsg_fields : BitVec 64 := 0x1cc4#64
abbrev SG_PC_build_dp0_only : BitVec 64 := 0x1ea4#64
abbrev SG_PC_unrank_wots : BitVec 64 := 0x1f60#64
abbrev SG_PC_unrank_half : BitVec 64 := 0x2034#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x2070#64
abbrev SG_PC_muladd_limbs32 : BitVec 64 := 0x2088#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x20c4#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x2508#64
abbrev SG_PC_restore : BitVec 64 := 0x26d0#64
abbrev SG_PC_ht_open3 : BitVec 64 := 0x270c#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x27c0#64
abbrev SG_PC_hs_coefs : BitVec 64 := 0x2b34#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x2b50#64
abbrev VF_PC_vf_start : BitVec 64 := 0x1000#64
abbrev VF_PC_hout_node_c1 : BitVec 64 := 0x1168#64
abbrev VF_PC_hout_nodem : BitVec 64 := 0x1198#64
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x11cc#64
abbrev VF_PC_run_chain : BitVec 64 := 0x121c#64
abbrev VF_PC_rep_nodem : BitVec 64 := 0x12d0#64
abbrev VF_PC_leaf_pos : BitVec 64 := 0x1324#64
abbrev VF_PC_divmod_144_nhtx : BitVec 64 := 0x1340#64
abbrev VF_PC_divmod_128_64 : BitVec 64 := 0x13a4#64
abbrev VF_PC_unrank_cw : BitVec 64 := 0x13ec#64
abbrev VF_PC_check_hmsg : BitVec 64 := 0x146c#64
abbrev VF_PC_decode_hmsg_fields : BitVec 64 := 0x1534#64
abbrev VF_PC_build_dp0_only : BitVec 64 := 0x1714#64
abbrev VF_PC_unrank_wots : BitVec 64 := 0x17d0#64
abbrev VF_PC_unrank_half : BitVec 64 := 0x18a4#64
abbrev VF_PC_load_le_bytes : BitVec 64 := 0x18e0#64
abbrev VF_PC_load_le_15 : BitVec 64 := 0x190c#64
abbrev VF_PC_divmod_limbs32 : BitVec 64 := 0x19b8#64
abbrev VF_PC_unpack_sig : BitVec 64 := 0x19f8#64
abbrev VF_PC_bgs_verify : BitVec 64 := 0x1cbc#64
abbrev VF_PC_ht_verify : BitVec 64 := 0x2048#64
abbrev CORE_hout_nodem : BitVec 64 := 0x30#64
abbrev CORE_hash_merge_m : BitVec 64 := 0x64#64
abbrev CORE_run_chain : BitVec 64 := 0xb4#64
abbrev CORE_rep_nodem : BitVec 64 := 0x168#64
structure CoreAt (image : Image) (b : BitVec 64) : Prop where
  hout_node_c1 : CodeAt image b CODE_hout_node_c1
  hout_nodem : CodeAt image (b + CORE_hout_nodem) CODE_hout_nodem
  hash_merge_m : CodeAt image (b + CORE_hash_merge_m) CODE_hash_merge_m
  run_chain : CodeAt image (b + CORE_run_chain) CODE_run_chain
  rep_nodem : CodeAt image (b + CORE_rep_nodem) CODE_rep_nodem
abbrev FIELD_coefs : BitVec 64 := 0xc8#64
abbrev FIELD_poly_at : BitVec 64 := 0x208#64
structure FieldAt (image : Image) (b : BitVec 64) : Prop where
  mulmod : CodeAt image b CODE_mulmod
  coefs : CodeAt image (b + FIELD_coefs) CODE_coefs
  poly_at : CodeAt image (b + FIELD_poly_at) CODE_poly_at
abbrev WOTS_unrank_wots : BitVec 64 := 0x42c#64
abbrev WOTS_unrank_half : BitVec 64 := 0x500#64
structure WotsAt (image : Image) (b : BitVec 64) : Prop where
  divmod_128_64 : CodeAt image b CODE_divmod_128_64
  unrank_wots : CodeAt image (b + WOTS_unrank_wots) CODE_unrank_wots
  unrank_half : CodeAt image (b + WOTS_unrank_half) CODE_unrank_half
def CallAt (image : Image) (pc target : BitVec 64) : Prop :=
  ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x1 off)) ∧ pc + RiscvZkvm.Rv64.signExtend21 off = target
structure TreeEnt where
  core : BitVec 64
  field : BitVec 64
  leaf_pos : BitVec 64
  ht_leaf : BitVec 64
  ht_tree : BitVec 64
def CODE_ht_leaf_s0 : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05813423#32,
  0x07b13023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00080b13#32, 0x00000c13#32, 0x000012b7#32,
  0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00000d93#32, 0x00397513#32, 0x01600293#32, 0x02550533#32,
  0x01b50533#32, 0x00150513#32, 0x000b0593#32]
def CODE_ht_leaf_s1 : List (BitVec 32) := [
  0x00c41693#32, 0x01091293#32, 0x0056e6b3#32, 0x01cd9293#32, 0x0056e6b3#32, 0x06098463#32, 0x06d13423#32, 0x000012b7#32, 0x26028293#32, 0x003d9313#32,
  0x006282b3#32, 0x0002b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32, 0x00000793#32, 0x00000893#32]
def CODE_ht_leaf_s2 : List (BitVec 32) := [
  0x005d9313#32, 0x006982b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x06813683#32, 0x00048713#32, 0x07813783#32, 0x07013803#32, 0x00000893#32]
def CODE_ht_leaf_s3 : List (BitVec 32) := [
  0x0180006f#32, 0x00048713#32, 0x00000793#32, 0x000a8813#32, 0x00000893#32]
def CODE_ht_leaf_s4 : List (BitVec 32) := [
  0x004d9293#32, 0x00001337#32, 0x61030313#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf34de8e3#32,
  0x00001537#32, 0x60050513#32, 0x10000313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x028c1393#32, 0x00736333#32, 0x00653023#32,
  0x00953423#32, 0x00000293#32, 0x18000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32]
def CODE_ht_leaf_s5 : List (BitVec 32) := [
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04813c03#32, 0x06013d83#32,
  0x08010113#32, 0x00008067#32]
def CODE_ht_tree_s0 : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32,
  0x05813423#32, 0x05913823#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00000b13#32, 0x003b7293#32,
  0x02029863#32, 0x002b5613#32, 0x0029d293#32, 0x00004bb7#32, 0x300b8b93#32, 0x00560e63#32, 0xe00b8b93#32, 0x00040513#32, 0x00048593#32, 0x008ab683#32,
  0x000b8713#32]
def CODE_ht_tree_s1 : List (BitVec 32) := [
  0x013b1e63#32, 0x000012b7#32, 0x36028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0300006f#32, 0x00000693#32, 0x014b1463#32, 0x070ab683#32,
  0x00040513#32, 0x00048593#32, 0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32]
def CODE_ht_tree_s2 : List (BitVec 32) := [
  0x00050693#32, 0x00058713#32, 0x00060793#32, 0x000b0513#32, 0x068ab583#32]
def CODE_ht_tree_s3 : List (BitVec 32) := [
  0x000ab283#32, 0x40b282b3#32, 0x00100313#32, 0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32,
  0x001b0b13#32, 0x008ab283#32, 0xf25b6ee3#32, 0x068abc03#32, 0x001c5c13#32, 0x000ab283#32, 0xfff28293#32, 0x00100c93#32, 0x005c9cb3#32, 0x00000b13#32,
  0x00000b93#32, 0x017c82b3#32, 0x00629293#32, 0x005902b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32,
  0x20000513#32, 0x00c41293#32, 0x00556533#32, 0x010b9293#32, 0x00556533#32, 0x01cb1293#32, 0x00556533#32, 0x00048593#32]
def CODE_ht_tree_s4 : List (BitVec 32) := [
  0x00147293#32, 0x005b6663#32]
def CODE_ht_tree_s5 : List (BitVec 32) := [
  0x0080006f#32]
def CODE_ht_tree_s6 : List (BitVec 32) := [
  0x017c82b3#32, 0x00529293#32, 0x005902b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001b8b93#32, 0xf98be4e3#32, 0x001cdc93#32, 0x000c8c13#32,
  0x001b0b13#32, 0x00100293#32, 0xf65c98e3#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x07010113#32, 0x00008067#32]
structure TreeAt (image : Image) (E : TreeEnt) : Prop where
  core : CoreAt image E.core
  field : FieldAt image E.field
  leaf_pos : CodeAt image E.leaf_pos CODE_leaf_pos
  ht_leaf_s0 : CodeAt image (E.ht_leaf + 0x0#64) CODE_ht_leaf_s0
  ht_leaf_c0 : CallAt image (E.ht_leaf + 0x84#64) (E.field + FIELD_poly_at)  -- poly_at
  ht_leaf_s1 : CodeAt image (E.ht_leaf + 0x88#64) CODE_ht_leaf_s1
  ht_leaf_c1 : CallAt image (E.ht_leaf + 0xd0#64) (E.core + CORE_run_chain)  -- run_chain
  ht_leaf_s2 : CodeAt image (E.ht_leaf + 0xd4#64) CODE_ht_leaf_s2
  ht_leaf_c2 : CallAt image (E.ht_leaf + 0xfc#64) (E.core + CORE_run_chain)  -- run_chain
  ht_leaf_s3 : CodeAt image (E.ht_leaf + 0x100#64) CODE_ht_leaf_s3
  ht_leaf_c3 : CallAt image (E.ht_leaf + 0x114#64) (E.core + CORE_run_chain)  -- run_chain
  ht_leaf_s4 : CodeAt image (E.ht_leaf + 0x118#64) CODE_ht_leaf_s4
  ht_leaf_c4 : CallAt image (E.ht_leaf + 0x180#64) (E.core + CORE_hout_nodem)  -- hout_nodem
  ht_leaf_s5 : CodeAt image (E.ht_leaf + 0x184#64) CODE_ht_leaf_s5
  ht_tree_s0 : CodeAt image (E.ht_tree + 0x0#64) CODE_ht_tree_s0
  ht_tree_c0 : CallAt image (E.ht_tree + 0x7c#64) (E.field + FIELD_coefs)  -- coefs
  ht_tree_s1 : CodeAt image (E.ht_tree + 0x80#64) CODE_ht_tree_s1
  ht_tree_c1 : CallAt image (E.ht_tree + 0xc4#64) (E.ht_leaf)  -- ht_leaf
  ht_tree_s2 : CodeAt image (E.ht_tree + 0xc8#64) CODE_ht_tree_s2
  ht_tree_c2 : CallAt image (E.ht_tree + 0xdc#64) (E.leaf_pos)  -- leaf_pos
  ht_tree_s3 : CodeAt image (E.ht_tree + 0xe0#64) CODE_ht_tree_s3
  ht_tree_c3 : CallAt image (E.ht_tree + 0x178#64) (E.core + CORE_hash_merge_m)  -- hash_merge_m
  ht_tree_s4 : CodeAt image (E.ht_tree + 0x17c#64) CODE_ht_tree_s4
  ht_tree_c4 : CallAt image (E.ht_tree + 0x184#64) (E.core + CORE_rep_nodem)  -- rep_nodem
  ht_tree_s5 : CodeAt image (E.ht_tree + 0x188#64) CODE_ht_tree_s5
  ht_tree_c5 : CallAt image (E.ht_tree + 0x18c#64) (E.core + CORE_hout_nodem)  -- hout_nodem
  ht_tree_s6 : CodeAt image (E.ht_tree + 0x190#64) CODE_ht_tree_s6
def entKG : TreeEnt := ⟨KG_PC_hout_node_c1, KG_PC_mulmod, KG_PC_leaf_pos, KG_PC_ht_leaf, KG_PC_ht_tree⟩
def entSG : TreeEnt := ⟨SG_PC_hout_node_c1, SG_PC_mulmod, SG_PC_leaf_pos, SG_PC_ht_leaf, SG_PC_ht_tree⟩
end ShrincsGolfCandidate.S2795.Machine.Img
