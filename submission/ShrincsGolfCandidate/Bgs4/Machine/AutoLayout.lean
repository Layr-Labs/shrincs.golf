import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.Rv

/-!
# Auto-generated RV64IM layout (`Wave 9B Tier 1B`, `S = 2,888 B`, `C = 577,600`)
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.AutoLayout

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Bgs4.Machine.Images ShrincsGolfCandidate.Bgs4.Machine.Rv

/-! ## `keygenImage`: 363 words (1452 B) -/

def KG_WORDS : Nat := 363
set_option maxRecDepth 100000 in
theorem KG_WORDS_eq : keygenCode.length = KG_WORDS := by decide

def KG_PC_run_chain : BitVec 64 := 0x1050#64
def KG_PC_rc_loop : BitVec 64 := 0x1084#64
def KG_PC_rc_red : BitVec 64 := 0x10c8#64
def KG_PC_rc_done : BitVec 64 := 0x10ec#64
def KG_PC_hout_red : BitVec 64 := 0x10f0#64
def KG_PC_write_sig_node : BitVec 64 := 0x112c#64
def KG_PC_ht_build_tree : BitVec 64 := 0x1148#64
def KG_PC_hbt_leaf_loop : BitVec 64 := 0x1170#64
def KG_PC_hbt_chain_loop : BitVec 64 := 0x1190#64
def KG_PC_hbt_odd : BitVec 64 := 0x1228#64
def KG_PC_hbt_seed_ok : BitVec 64 := 0x1238#64
def KG_PC_hbt_ci_done : BitVec 64 := 0x1294#64
def KG_PC_hbt_full_chain : BitVec 64 := 0x12c4#64
def KG_PC_hbt_chain_done : BitVec 64 := 0x12d0#64
def KG_PC_hbt_wl : BitVec 64 := 0x1304#64
def KG_PC_hbt_cp : BitVec 64 := 0x133c#64
def KG_PC_hbt_zp : BitVec 64 := 0x1368#64
def KG_PC_hbt_zp_done : BitVec 64 := 0x1374#64
def KG_PC_hbt_zero_leaf : BitVec 64 := 0x1394#64
def KG_PC_hbt_leaf_ready : BitVec 64 := 0x13a0#64
def KG_PC_hbt_climb : BitVec 64 := 0x13a8#64
def KG_PC_hbt_no_auth : BitVec 64 := 0x13c4#64
def KG_PC_hbt_merge : BitVec 64 := 0x13f0#64
def KG_PC_hbt_mhash : BitVec 64 := 0x1444#64
def KG_PC_hbt_mh_go : BitVec 64 := 0x146c#64
def KG_PC_hbt_next_leaf : BitVec 64 := 0x14e4#64
def KG_PC_hbt_tree_done : BitVec 64 := 0x14ec#64
def KG_PC_hbt_pad_leaf : BitVec 64 := 0x1508#64
def KG_PC_hpl_zero : BitVec 64 := 0x1598#64

def KG_IDX_start : Nat := 0
def KG_LEN_start : Nat := 20
def KG_PC_start : BitVec 64 := 0x1000#64
def KG_CODE_start : List (BitVec 32) := (keygenCode.drop 0).take 20
set_option maxRecDepth 100000 in
theorem codeAt_KG_start : CodeAt keygenImage KG_PC_start KG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_start.toNat - 0x1000) / 4)).take KG_CODE_start.length = KG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_run_chain : Nat := 20
def KG_LEN_run_chain : Nat := 40
def KG_CODE_run_chain : List (BitVec 32) := (keygenCode.drop 20).take 40
set_option maxRecDepth 100000 in
theorem codeAt_KG_run_chain : CodeAt keygenImage KG_PC_run_chain KG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_run_chain.toNat - 0x1000) / 4)).take KG_CODE_run_chain.length = KG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_hout_red : Nat := 60
def KG_LEN_hout_red : Nat := 15
def KG_CODE_hout_red : List (BitVec 32) := (keygenCode.drop 60).take 15
set_option maxRecDepth 100000 in
theorem codeAt_KG_hout_red : CodeAt keygenImage KG_PC_hout_red KG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_hout_red.toNat - 0x1000) / 4)).take KG_CODE_hout_red.length = KG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_write_sig_node : Nat := 75
def KG_LEN_write_sig_node : Nat := 7
def KG_CODE_write_sig_node : List (BitVec 32) := (keygenCode.drop 75).take 7
set_option maxRecDepth 100000 in
theorem codeAt_KG_write_sig_node : CodeAt keygenImage KG_PC_write_sig_node KG_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_write_sig_node.toNat - 0x1000) / 4)).take KG_CODE_write_sig_node.length = KG_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_ht_build_tree : Nat := 82
def KG_LEN_ht_build_tree : Nat := 240
def KG_CODE_ht_build_tree : List (BitVec 32) := (keygenCode.drop 82).take 240
set_option maxRecDepth 100000 in
theorem codeAt_KG_ht_build_tree : CodeAt keygenImage KG_PC_ht_build_tree KG_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_ht_build_tree.toNat - 0x1000) / 4)).take KG_CODE_ht_build_tree.length = KG_CODE_ht_build_tree
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_hbt_pad_leaf : Nat := 322
def KG_LEN_hbt_pad_leaf : Nat := 41
def KG_CODE_hbt_pad_leaf : List (BitVec 32) := (keygenCode.drop 322).take 41
set_option maxRecDepth 100000 in
theorem codeAt_KG_hbt_pad_leaf : CodeAt keygenImage KG_PC_hbt_pad_leaf KG_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take KG_CODE_hbt_pad_leaf.length = KG_CODE_hbt_pad_leaf
      from rfl) ▸ List.take_prefix _ _⟩

theorem KG_PC_run_chain_eq_images : KG_PC_run_chain = Images.KG_PC_run_chain := rfl
theorem KG_PC_rc_loop_eq_images : KG_PC_rc_loop = Images.KG_PC_rc_loop := rfl
theorem KG_PC_rc_red_eq_images : KG_PC_rc_red = Images.KG_PC_rc_red := rfl
theorem KG_PC_rc_done_eq_images : KG_PC_rc_done = Images.KG_PC_rc_done := rfl
theorem KG_PC_hout_red_eq_images : KG_PC_hout_red = Images.KG_PC_hout_red := rfl
theorem KG_PC_write_sig_node_eq_images : KG_PC_write_sig_node = Images.KG_PC_write_sig_node := rfl
theorem KG_PC_ht_build_tree_eq_images : KG_PC_ht_build_tree = Images.KG_PC_ht_build_tree := rfl
theorem KG_PC_hbt_leaf_loop_eq_images : KG_PC_hbt_leaf_loop = Images.KG_PC_hbt_leaf_loop := rfl
theorem KG_PC_hbt_chain_loop_eq_images : KG_PC_hbt_chain_loop = Images.KG_PC_hbt_chain_loop := rfl
theorem KG_PC_hbt_odd_eq_images : KG_PC_hbt_odd = Images.KG_PC_hbt_odd := rfl
theorem KG_PC_hbt_seed_ok_eq_images : KG_PC_hbt_seed_ok = Images.KG_PC_hbt_seed_ok := rfl
theorem KG_PC_hbt_ci_done_eq_images : KG_PC_hbt_ci_done = Images.KG_PC_hbt_ci_done := rfl
theorem KG_PC_hbt_full_chain_eq_images : KG_PC_hbt_full_chain = Images.KG_PC_hbt_full_chain := rfl
theorem KG_PC_hbt_chain_done_eq_images : KG_PC_hbt_chain_done = Images.KG_PC_hbt_chain_done := rfl
theorem KG_PC_hbt_wl_eq_images : KG_PC_hbt_wl = Images.KG_PC_hbt_wl := rfl
theorem KG_PC_hbt_cp_eq_images : KG_PC_hbt_cp = Images.KG_PC_hbt_cp := rfl
theorem KG_PC_hbt_zp_eq_images : KG_PC_hbt_zp = Images.KG_PC_hbt_zp := rfl
theorem KG_PC_hbt_zp_done_eq_images : KG_PC_hbt_zp_done = Images.KG_PC_hbt_zp_done := rfl
theorem KG_PC_hbt_zero_leaf_eq_images : KG_PC_hbt_zero_leaf = Images.KG_PC_hbt_zero_leaf := rfl
theorem KG_PC_hbt_leaf_ready_eq_images : KG_PC_hbt_leaf_ready = Images.KG_PC_hbt_leaf_ready := rfl
theorem KG_PC_hbt_climb_eq_images : KG_PC_hbt_climb = Images.KG_PC_hbt_climb := rfl
theorem KG_PC_hbt_no_auth_eq_images : KG_PC_hbt_no_auth = Images.KG_PC_hbt_no_auth := rfl
theorem KG_PC_hbt_merge_eq_images : KG_PC_hbt_merge = Images.KG_PC_hbt_merge := rfl
theorem KG_PC_hbt_mhash_eq_images : KG_PC_hbt_mhash = Images.KG_PC_hbt_mhash := rfl
theorem KG_PC_hbt_mh_go_eq_images : KG_PC_hbt_mh_go = Images.KG_PC_hbt_mh_go := rfl
theorem KG_PC_hbt_next_leaf_eq_images : KG_PC_hbt_next_leaf = Images.KG_PC_hbt_next_leaf := rfl
theorem KG_PC_hbt_tree_done_eq_images : KG_PC_hbt_tree_done = Images.KG_PC_hbt_tree_done := rfl
theorem KG_PC_hbt_pad_leaf_eq_images : KG_PC_hbt_pad_leaf = Images.KG_PC_hbt_pad_leaf := rfl
theorem KG_PC_hpl_zero_eq_images : KG_PC_hpl_zero = Images.KG_PC_hpl_zero := rfl

/-! ## `signImage`: 2017 words (8068 B) -/

def SG_WORDS : Nat := 1998
set_option maxRecDepth 100000 in
theorem SG_WORDS_eq : signCode.length = SG_WORDS := by decide

def SG_PC_sign_hmsg_setup : BitVec 64 := 0x10f0#64
def SG_PC_sign_hmsg_loop : BitVec 64 := 0x1120#64
def SG_PC_sign_hmsg_next : BitVec 64 := 0x1150#64
def SG_PC_sign_fail : BitVec 64 := 0x116c#64
def SG_PC_sign_reject : BitVec 64 := 0x1178#64
def SG_PC_sign_hmsg_ok : BitVec 64 := 0x1194#64
def SG_PC_sign_bgs_layer : BitVec 64 := 0x11dc#64
def SG_PC_sbl_top : BitVec 64 := 0x1214#64
def SG_PC_sbl_lf : BitVec 64 := 0x1220#64
def SG_PC_sign_bgs_tau : BitVec 64 := 0x1234#64
def SG_PC_sbt_go : BitVec 64 := 0x1248#64
def SG_PC_sbl_set_cur : BitVec 64 := 0x1280#64
def SG_PC_sbl_next : BitVec 64 := 0x1284#64
def SG_PC_sign_u_level : BitVec 64 := 0x129c#64
def SG_PC_sign_u_pair : BitVec 64 := 0x12cc#64
def SG_PC_sign_u_merged : BitVec 64 := 0x1378#64
def SG_PC_sign_ht_loop : BitVec 64 := 0x13b4#64
def SG_PC_sh_l3_sib : BitVec 64 := 0x1400#64
def SG_PC_sh_got_sib : BitVec 64 := 0x1418#64
def SG_PC_sign_hwots_loop : BitVec 64 := 0x1494#64
def SG_PC_sign_hwots_next : BitVec 64 := 0x14c8#64
def SG_PC_sign_hwots_ok : BitVec 64 := 0x14d4#64
def SG_PC_sh_do_l3 : BitVec 64 := 0x1520#64
def SG_PC_sh_layer_done : BitVec 64 := 0x1524#64
def SG_PC_init_tables : BitVec 64 := 0x1544#64
def SG_PC_bgs_build_dp : BitVec 64 := 0x16e0#64
def SG_PC_bdp_z : BitVec 64 := 0x1544#64
def SG_PC_bdp_m : BitVec 64 := 0x1544#64
def SG_PC_bdp_s : BitVec 64 := 0x1544#64
def SG_PC_bdp_d : BitVec 64 := 0x1544#64
def SG_PC_bdp_d_end : BitVec 64 := 0x1544#64
def SG_PC_bgs_unrank : BitVec 64 := 0x176c#64
def SG_PC_bu_j : BitVec 64 := 0x1544#64
def SG_PC_bu_d : BitVec 64 := 0x1544#64
def SG_PC_bu_found : BitVec 64 := 0x1544#64
def SG_PC_bgs_check_hmsg : BitVec 64 := 0x17cc#64
def SG_PC_bch_fail : BitVec 64 := 0x1858#64
def SG_PC_bgs_extract_ranks : BitVec 64 := 0x1860#64
def SG_PC_ber_l0 : BitVec 64 := 0x1890#64
def SG_PC_ber_l1 : BitVec 64 := 0x18b8#64
def SG_PC_ber_m : BitVec 64 := 0x18d4#64
def SG_PC_check_hwots_carry : BitVec 64 := 0x18e8#64
def SG_PC_chc_sub1 : BitVec 64 := 0x1958#64
def SG_PC_chc_ge : BitVec 64 := 0x1980#64
def SG_PC_chc_ok : BitVec 64 := 0x1994#64
def SG_PC_chc_fail : BitVec 64 := 0x19a4#64
def SG_PC_wots_build_dp : BitVec 64 := 0x19ac#64
def SG_PC_wbd_g1 : BitVec 64 := 0x19f0#64
def SG_PC_wbd_init : BitVec 64 := 0x1a0c#64
def SG_PC_wbd_r1 : BitVec 64 := 0x1a1c#64
def SG_PC_wbd_row : BitVec 64 := 0x1a54#64
def SG_PC_wbd_lim_ok : BitVec 64 := 0x1a64#64
def SG_PC_wbd_cell : BitVec 64 := 0x1a8c#64
def SG_PC_wbd_pref : BitVec 64 := 0x1b38#64
def SG_PC_wbd_pno1 : BitVec 64 := 0x1b88#64
def SG_PC_divmod128_64 : BitVec 64 := 0x1bcc#64
def SG_PC_dm128_loop : BitVec 64 := 0x1bd4#64
def SG_PC_dm128_no : BitVec 64 := 0x1bf4#64
def SG_PC_unrank_half0 : BitVec 64 := 0x1c08#64
def SG_PC_uh0_pos : BitVec 64 := 0x1c0c#64
def SG_PC_uh0_d : BitVec 64 := 0x1c28#64
def SG_PC_uh0_skip : BitVec 64 := 0x1c38#64
def SG_PC_uh0_pick : BitVec 64 := 0x1c44#64
def SG_PC_uh0_done : BitVec 64 := 0x1c54#64
def SG_PC_unrank_half1 : BitVec 64 := 0x1c58#64
def SG_PC_uh1_sh : BitVec 64 := 0x1ca8#64
def SG_PC_uh1_ins : BitVec 64 := 0x1cc0#64
def SG_PC_wots_unrank : BitVec 64 := 0x1ce8#64
def SG_PC_wu_g1 : BitVec 64 := 0x1d5c#64
def SG_PC_wu_sym : BitVec 64 := 0x1d7c#64
def SG_PC_wu_mk_back : BitVec 64 := 0x1d9c#64
def SG_PC_wu_bs : BitVec 64 := 0x1db4#64
def SG_PC_wu_bs_loop : BitVec 64 := 0x1dbc#64
def SG_PC_wu_bs_lo : BitVec 64 := 0x1de8#64
def SG_PC_wu_bs_hi : BitVec 64 := 0x1df0#64
def SG_PC_wu_bs_done : BitVec 64 := 0x1df8#64
def SG_PC_wu_fix_back : BitVec 64 := 0x1e20#64
def SG_PC_wu_have_sa : BitVec 64 := 0x1e54#64
def SG_PC_wu_c1 : BitVec 64 := 0x1ec0#64
def SG_PC_wu_c0 : BitVec 64 := 0x1f28#64
def SG_PC_wu_c00 : BitVec 64 := 0x1f7c#64
def SG_PC_wu_ret : BitVec 64 := 0x1f88#64
def SG_PC_run_chain : BitVec 64 := 0x1fb0#64
def SG_PC_rc_loop : BitVec 64 := 0x1fe4#64
def SG_PC_rc_red : BitVec 64 := 0x2028#64
def SG_PC_rc_done : BitVec 64 := 0x204c#64
def SG_PC_hout_red : BitVec 64 := 0x2050#64
def SG_PC_write_sig_node : BitVec 64 := 0x208c#64
def SG_PC_read_sig_node : BitVec 64 := 0x20a8#64
def SG_PC_bgs_edge_guard : BitVec 64 := 0x20c4#64
def SG_PC_beg_full : BitVec 64 := 0x212c#64
def SG_PC_bgs_build_owner : BitVec 64 := 0x2140#64
def SG_PC_bbo_leaf_loop : BitVec 64 := 0x2168#64
def SG_PC_bbo_odd : BitVec 64 := 0x21f4#64
def SG_PC_bbo_seed_ok : BitVec 64 := 0x2204#64
def SG_PC_bbo_lg_go : BitVec 64 := 0x2250#64
def SG_PC_bbo_no_child : BitVec 64 := 0x22b4#64
def SG_PC_bbo_lh_go : BitVec 64 := 0x22bc#64
def SG_PC_bbo_lf_done : BitVec 64 := 0x22dc#64
def SG_PC_bbo_climb : BitVec 64 := 0x22e4#64
def SG_PC_bbo_no_st : BitVec 64 := 0x2310#64
def SG_PC_bbo_gl_go : BitVec 64 := 0x2380#64
def SG_PC_bbo_gr_go : BitVec 64 := 0x23f8#64
def SG_PC_bbo_push : BitVec 64 := 0x2494#64
def SG_PC_ht_build_tree : BitVec 64 := 0x2488#64
def SG_PC_hbt_leaf_loop : BitVec 64 := 0x24b0#64
def SG_PC_hbt_chain_loop : BitVec 64 := 0x24d0#64
def SG_PC_hbt_odd : BitVec 64 := 0x2568#64
def SG_PC_hbt_seed_ok : BitVec 64 := 0x2578#64
def SG_PC_hbt_ci_done : BitVec 64 := 0x25d4#64
def SG_PC_hbt_full_chain : BitVec 64 := 0x2604#64
def SG_PC_hbt_chain_done : BitVec 64 := 0x2610#64
def SG_PC_hbt_wl : BitVec 64 := 0x2644#64
def SG_PC_hbt_cp : BitVec 64 := 0x267c#64
def SG_PC_hbt_zp : BitVec 64 := 0x26a8#64
def SG_PC_hbt_zp_done : BitVec 64 := 0x26b4#64
def SG_PC_hbt_zero_leaf : BitVec 64 := 0x26d4#64
def SG_PC_hbt_leaf_ready : BitVec 64 := 0x26e0#64
def SG_PC_hbt_climb : BitVec 64 := 0x26e8#64
def SG_PC_hbt_no_auth : BitVec 64 := 0x2704#64
def SG_PC_hbt_no_cache : BitVec 64 := 0x2738#64
def SG_PC_hbt_merge : BitVec 64 := 0x2764#64
def SG_PC_hbt_mhash : BitVec 64 := 0x27b8#64
def SG_PC_hbt_mh_go : BitVec 64 := 0x27e0#64
def SG_PC_hbt_next_leaf : BitVec 64 := 0x2858#64
def SG_PC_hbt_tree_done : BitVec 64 := 0x2860#64
def SG_PC_muladd_limbs : BitVec 64 := 0x287c#64
def SG_PC_mal_loop : BitVec 64 := 0x2888#64
def SG_PC_put_bits : BitVec 64 := 0x28ac#64
def SG_PC_pack_sig : BitVec 64 := 0x28f4#64
def SG_PC_ps_z : BitVec 64 := 0x2908#64
def SG_PC_ps_hor : BitVec 64 := 0x291c#64
def SG_PC_ps_hor_next : BitVec 64 := 0x2984#64
def SG_PC_ps_sq : BitVec 64 := 0x29b0#64
def SG_PC_ps_ctr : BitVec 64 := 0x29f0#64
def SG_PC_ps_lcp : BitVec 64 := 0x2a34#64
def SG_PC_ps_walk : BitVec 64 := 0x2a58#64
def SG_PC_ps_r : BitVec 64 := 0x2ab4#64
def SG_PC_ps_c37 : BitVec 64 := 0x2abc#64
def SG_PC_ps_c43 : BitVec 64 := 0x2ac4#64
def SG_PC_ps_c42 : BitVec 64 := 0x2acc#64
def SG_PC_ps_lo1 : BitVec 64 := 0x2ad0#64
def SG_PC_ps_cp : BitVec 64 := 0x2afc#64
def SG_PC_memo_hmsg : BitVec 64 := 0x2adc#64
def SG_PC_mh_tc_ok : BitVec 64 := 0x2afc#64
def SG_PC_mh_skip : BitVec 64 := 0x2b50#64
def SG_PC_mh_ret : BitVec 64 := 0x2b54#64
def SG_PC_memo_reject : BitVec 64 := 0x2b5c#64
def SG_PC_mr_set : BitVec 64 := 0x2b70#64
def SG_PC_mr_done : BitVec 64 := 0x2b90#64
def SG_PC_rej_cap : BitVec 64 := 0x2b90#64
def SG_PC_rc_inc : BitVec 64 := 0x2ba4#64
def SG_PC_hbt_pad_leaf : BitVec 64 := 0x2bb0#64
def SG_PC_hpl_zero : BitVec 64 := 0x2c40#64
def SG_PC_ht_build_one_leaf : BitVec 64 := 0x2c54#64
def SG_PC_hbol_chain_loop : BitVec 64 := 0x2c70#64
def SG_PC_hbol_odd : BitVec 64 := 0x2d08#64
def SG_PC_hbol_seed_ok : BitVec 64 := 0x2d18#64
def SG_PC_hbol_cp : BitVec 64 := 0x2da0#64
def SG_PC_hbol_zp : BitVec 64 := 0x2dcc#64
def SG_PC_hbol_zp_done : BitVec 64 := 0x2dd8#64
def SG_PC_ht_sign_l3_leaf : BitVec 64 := 0x2d80#64
def SG_PC_hsl3_chain : BitVec 64 := 0x2da0#64
def SG_PC_hsl3_odd : BitVec 64 := 0x2e34#64
def SG_PC_hsl3_seed_ok : BitVec 64 := 0x2e44#64
def SG_PC_hsl3_put : BitVec 64 := 0x2e9c#64
def SG_PC_hsl3_auth : BitVec 64 := 0x2eb0#64
def SG_PC_leaf_prf_pair : BitVec 64 := 0x2e68#64
def SG_PC_gamma_select_body : BitVec 64 := 0x2eec#64
def SG_PC_gs_gap : BitVec 64 := 0x2eec#64
def SG_PC_gs_bit : BitVec 64 := 0x2f40#64
def SG_PC_gs_nz : BitVec 64 := 0x2f6c#64
def SG_PC_gs_ret : BitVec 64 := 0x2f80#64

def SG_IDX_start : Nat := 0
def SG_LEN_start : Nat := 337
def SG_PC_start : BitVec 64 := 0x1000#64
def SG_CODE_start : List (BitVec 32) := (signCode.drop 0).take 337
set_option maxRecDepth 100000 in
theorem codeAt_SG_start : CodeAt signImage SG_PC_start SG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_start.toNat - 0x1000) / 4)).take SG_CODE_start.length = SG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_init_tables : Nat := 337
def SG_LEN_init_tables : Nat := 103
def SG_CODE_init_tables : List (BitVec 32) := (signCode.drop 337).take 103
set_option maxRecDepth 100000 in
theorem codeAt_SG_init_tables : CodeAt signImage SG_PC_init_tables SG_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_init_tables.toNat - 0x1000) / 4)).take SG_CODE_init_tables.length = SG_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_dp : Nat := 440
def SG_LEN_bgs_build_dp : Nat := 35
def SG_CODE_bgs_build_dp : List (BitVec 32) := (signCode.drop 440).take 35
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_dp : CodeAt signImage SG_PC_bgs_build_dp SG_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_dp.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_dp.length = SG_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_unrank : Nat := 475
def SG_LEN_bgs_unrank : Nat := 24
def SG_CODE_bgs_unrank : List (BitVec 32) := (signCode.drop 475).take 24
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_unrank : CodeAt signImage SG_PC_bgs_unrank SG_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_unrank.toNat - 0x1000) / 4)).take SG_CODE_bgs_unrank.length = SG_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_check_hmsg : Nat := 499
def SG_LEN_bgs_check_hmsg : Nat := 37
def SG_CODE_bgs_check_hmsg : List (BitVec 32) := (signCode.drop 499).take 37
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_check_hmsg : CodeAt signImage SG_PC_bgs_check_hmsg SG_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take SG_CODE_bgs_check_hmsg.length = SG_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_extract_ranks : Nat := 536
def SG_LEN_bgs_extract_ranks : Nat := 34
def SG_CODE_bgs_extract_ranks : List (BitVec 32) := (signCode.drop 536).take 34
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_extract_ranks : CodeAt signImage SG_PC_bgs_extract_ranks SG_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take SG_CODE_bgs_extract_ranks.length = SG_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_check_hwots_carry : Nat := 570
def SG_LEN_check_hwots_carry : Nat := 49
def SG_CODE_check_hwots_carry : List (BitVec 32) := (signCode.drop 570).take 49
set_option maxRecDepth 100000 in
theorem codeAt_SG_check_hwots_carry : CodeAt signImage SG_PC_check_hwots_carry SG_CODE_check_hwots_carry :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_check_hwots_carry.toNat - 0x1000) / 4)).take SG_CODE_check_hwots_carry.length = SG_CODE_check_hwots_carry
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_wots_build_dp : Nat := 619
def SG_LEN_wots_build_dp : Nat := 136
def SG_CODE_wots_build_dp : List (BitVec 32) := (signCode.drop 619).take 136
set_option maxRecDepth 100000 in
theorem codeAt_SG_wots_build_dp : CodeAt signImage SG_PC_wots_build_dp SG_CODE_wots_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_wots_build_dp.toNat - 0x1000) / 4)).take SG_CODE_wots_build_dp.length = SG_CODE_wots_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_divmod128_64 : Nat := 755
def SG_LEN_divmod128_64 : Nat := 15
def SG_CODE_divmod128_64 : List (BitVec 32) := (signCode.drop 755).take 15
set_option maxRecDepth 100000 in
theorem codeAt_SG_divmod128_64 : CodeAt signImage SG_PC_divmod128_64 SG_CODE_divmod128_64 :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_divmod128_64.toNat - 0x1000) / 4)).take SG_CODE_divmod128_64.length = SG_CODE_divmod128_64
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_unrank_half0 : Nat := 770
def SG_LEN_unrank_half0 : Nat := 20
def SG_CODE_unrank_half0 : List (BitVec 32) := (signCode.drop 770).take 20
set_option maxRecDepth 100000 in
theorem codeAt_SG_unrank_half0 : CodeAt signImage SG_PC_unrank_half0 SG_CODE_unrank_half0 :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_unrank_half0.toNat - 0x1000) / 4)).take SG_CODE_unrank_half0.length = SG_CODE_unrank_half0
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_unrank_half1 : Nat := 790
def SG_LEN_unrank_half1 : Nat := 36
def SG_CODE_unrank_half1 : List (BitVec 32) := (signCode.drop 790).take 36
set_option maxRecDepth 100000 in
theorem codeAt_SG_unrank_half1 : CodeAt signImage SG_PC_unrank_half1 SG_CODE_unrank_half1 :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_unrank_half1.toNat - 0x1000) / 4)).take SG_CODE_unrank_half1.length = SG_CODE_unrank_half1
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_wots_unrank : Nat := 826
def SG_LEN_wots_unrank : Nat := 178
def SG_CODE_wots_unrank : List (BitVec 32) := (signCode.drop 826).take 178
set_option maxRecDepth 100000 in
theorem codeAt_SG_wots_unrank : CodeAt signImage SG_PC_wots_unrank SG_CODE_wots_unrank :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_wots_unrank.toNat - 0x1000) / 4)).take SG_CODE_wots_unrank.length = SG_CODE_wots_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_run_chain : Nat := 1004
def SG_LEN_run_chain : Nat := 40
def SG_CODE_run_chain : List (BitVec 32) := (signCode.drop 1004).take 40
set_option maxRecDepth 100000 in
theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain SG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_run_chain.toNat - 0x1000) / 4)).take SG_CODE_run_chain.length = SG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hout_red : Nat := 1044
def SG_LEN_hout_red : Nat := 15
def SG_CODE_hout_red : List (BitVec 32) := (signCode.drop 1044).take 15
set_option maxRecDepth 100000 in
theorem codeAt_SG_hout_red : CodeAt signImage SG_PC_hout_red SG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hout_red.toNat - 0x1000) / 4)).take SG_CODE_hout_red.length = SG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_write_sig_node : Nat := 1059
def SG_LEN_write_sig_node : Nat := 7
def SG_CODE_write_sig_node : List (BitVec 32) := (signCode.drop 1059).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_write_sig_node : CodeAt signImage SG_PC_write_sig_node SG_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_write_sig_node.toNat - 0x1000) / 4)).take SG_CODE_write_sig_node.length = SG_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_read_sig_node : Nat := 1066
def SG_LEN_read_sig_node : Nat := 7
def SG_CODE_read_sig_node : List (BitVec 32) := (signCode.drop 1066).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_read_sig_node : CodeAt signImage SG_PC_read_sig_node SG_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_read_sig_node.toNat - 0x1000) / 4)).take SG_CODE_read_sig_node.length = SG_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_edge_guard : Nat := 1073
def SG_LEN_bgs_edge_guard : Nat := 31
def SG_CODE_bgs_edge_guard : List (BitVec 32) := (signCode.drop 1073).take 31
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_edge_guard : CodeAt signImage SG_PC_bgs_edge_guard SG_CODE_bgs_edge_guard :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_edge_guard.toNat - 0x1000) / 4)).take SG_CODE_bgs_edge_guard.length = SG_CODE_bgs_edge_guard
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_owner : Nat := 1104
def SG_LEN_bgs_build_owner : Nat := 210
def SG_CODE_bgs_build_owner : List (BitVec 32) := (signCode.drop 1104).take 210
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_owner : CodeAt signImage SG_PC_bgs_build_owner SG_CODE_bgs_build_owner :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_owner.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_owner.length = SG_CODE_bgs_build_owner
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_tree : Nat := 1314
def SG_LEN_ht_build_tree : Nat := 253
def SG_CODE_ht_build_tree : List (BitVec 32) := (signCode.drop 1314).take 253
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_build_tree : CodeAt signImage SG_PC_ht_build_tree SG_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_tree.toNat - 0x1000) / 4)).take SG_CODE_ht_build_tree.length = SG_CODE_ht_build_tree
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_muladd_limbs : Nat := 1567
def SG_LEN_muladd_limbs : Nat := 12
def SG_CODE_muladd_limbs : List (BitVec 32) := (signCode.drop 1567).take 12
set_option maxRecDepth 100000 in
theorem codeAt_SG_muladd_limbs : CodeAt signImage SG_PC_muladd_limbs SG_CODE_muladd_limbs :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_muladd_limbs.toNat - 0x1000) / 4)).take SG_CODE_muladd_limbs.length = SG_CODE_muladd_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_put_bits : Nat := 1579
def SG_LEN_put_bits : Nat := 18
def SG_CODE_put_bits : List (BitVec 32) := (signCode.drop 1579).take 18
set_option maxRecDepth 100000 in
theorem codeAt_SG_put_bits : CodeAt signImage SG_PC_put_bits SG_CODE_put_bits :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_put_bits.toNat - 0x1000) / 4)).take SG_CODE_put_bits.length = SG_CODE_put_bits
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_pack_sig : Nat := 1597
def SG_LEN_pack_sig : Nat := 122
def SG_CODE_pack_sig : List (BitVec 32) := (signCode.drop 1597).take 122
set_option maxRecDepth 100000 in
theorem codeAt_SG_pack_sig : CodeAt signImage SG_PC_pack_sig SG_CODE_pack_sig :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_pack_sig.toNat - 0x1000) / 4)).take SG_CODE_pack_sig.length = SG_CODE_pack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_memo_hmsg : Nat := 1719
def SG_LEN_memo_hmsg : Nat := 53
def SG_CODE_memo_hmsg : List (BitVec 32) := (signCode.drop 1719).take 53
set_option maxRecDepth 100000 in
theorem codeAt_SG_memo_hmsg : CodeAt signImage SG_PC_memo_hmsg SG_CODE_memo_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_memo_hmsg.toNat - 0x1000) / 4)).take SG_CODE_memo_hmsg.length = SG_CODE_memo_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hbt_pad_leaf : Nat := 1772
def SG_LEN_hbt_pad_leaf : Nat := 41
def SG_CODE_hbt_pad_leaf : List (BitVec 32) := (signCode.drop 1772).take 41
set_option maxRecDepth 100000 in
theorem codeAt_SG_hbt_pad_leaf : CodeAt signImage SG_PC_hbt_pad_leaf SG_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take SG_CODE_hbt_pad_leaf.length = SG_CODE_hbt_pad_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_one_leaf : Nat := 1813
def SG_LEN_ht_build_one_leaf : Nat := 75
def SG_CODE_ht_build_one_leaf : List (BitVec 32) := (signCode.drop 1813).take 75
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_build_one_leaf : CodeAt signImage SG_PC_ht_build_one_leaf SG_CODE_ht_build_one_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_one_leaf.toNat - 0x1000) / 4)).take SG_CODE_ht_build_one_leaf.length = SG_CODE_ht_build_one_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_sign_l3_leaf : Nat := 1888
def SG_LEN_ht_sign_l3_leaf : Nat := 58
def SG_CODE_ht_sign_l3_leaf : List (BitVec 32) := (signCode.drop 1888).take 58
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_sign_l3_leaf : CodeAt signImage SG_PC_ht_sign_l3_leaf SG_CODE_ht_sign_l3_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_sign_l3_leaf.toNat - 0x1000) / 4)).take SG_CODE_ht_sign_l3_leaf.length = SG_CODE_ht_sign_l3_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_leaf_prf_pair : Nat := 1946
def SG_LEN_leaf_prf_pair : Nat := 33
def SG_CODE_leaf_prf_pair : List (BitVec 32) := (signCode.drop 1946).take 33
set_option maxRecDepth 100000 in
theorem codeAt_SG_leaf_prf_pair : CodeAt signImage SG_PC_leaf_prf_pair SG_CODE_leaf_prf_pair :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_leaf_prf_pair.toNat - 0x1000) / 4)).take SG_CODE_leaf_prf_pair.length = SG_CODE_leaf_prf_pair
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_gamma_select_body : Nat := 1979
def SG_LEN_gamma_select_body : Nat := 19
def SG_CODE_gamma_select_body : List (BitVec 32) := (signCode.drop 1979).take 19
set_option maxRecDepth 100000 in
theorem codeAt_SG_gamma_select_body : CodeAt signImage SG_PC_gamma_select_body SG_CODE_gamma_select_body :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_gamma_select_body.toNat - 0x1000) / 4)).take SG_CODE_gamma_select_body.length = SG_CODE_gamma_select_body
      from rfl) ▸ List.take_prefix _ _⟩

theorem SG_PC_sign_hmsg_setup_eq_images : SG_PC_sign_hmsg_setup = Images.SG_PC_sign_hmsg_setup := rfl
theorem SG_PC_sign_hmsg_loop_eq_images : SG_PC_sign_hmsg_loop = Images.SG_PC_sign_hmsg_loop := rfl
theorem SG_PC_sign_hmsg_next_eq_images : SG_PC_sign_hmsg_next = Images.SG_PC_sign_hmsg_next := rfl
theorem SG_PC_sign_fail_eq_images : SG_PC_sign_fail = Images.SG_PC_sign_fail := rfl
theorem SG_PC_sign_reject_eq_images : SG_PC_sign_reject = Images.SG_PC_sign_reject := rfl
theorem SG_PC_sign_hmsg_ok_eq_images : SG_PC_sign_hmsg_ok = Images.SG_PC_sign_hmsg_ok := rfl
theorem SG_PC_sign_bgs_layer_eq_images : SG_PC_sign_bgs_layer = Images.SG_PC_sign_bgs_layer := rfl
theorem SG_PC_sbl_top_eq_images : SG_PC_sbl_top = Images.SG_PC_sbl_top := rfl
theorem SG_PC_sbl_lf_eq_images : SG_PC_sbl_lf = Images.SG_PC_sbl_lf := rfl
theorem SG_PC_sign_bgs_tau_eq_images : SG_PC_sign_bgs_tau = Images.SG_PC_sign_bgs_tau := rfl
theorem SG_PC_sbt_go_eq_images : SG_PC_sbt_go = Images.SG_PC_sbt_go := rfl
theorem SG_PC_sbl_set_cur_eq_images : SG_PC_sbl_set_cur = Images.SG_PC_sbl_set_cur := rfl
theorem SG_PC_sbl_next_eq_images : SG_PC_sbl_next = Images.SG_PC_sbl_next := rfl
theorem SG_PC_sign_u_level_eq_images : SG_PC_sign_u_level = Images.SG_PC_sign_u_level := rfl
theorem SG_PC_sign_u_pair_eq_images : SG_PC_sign_u_pair = Images.SG_PC_sign_u_pair := rfl
theorem SG_PC_sign_u_merged_eq_images : SG_PC_sign_u_merged = Images.SG_PC_sign_u_merged := rfl
theorem SG_PC_sign_ht_loop_eq_images : SG_PC_sign_ht_loop = Images.SG_PC_sign_ht_loop := rfl
theorem SG_PC_sh_l3_sib_eq_images : SG_PC_sh_l3_sib = Images.SG_PC_sh_l3_sib := rfl
theorem SG_PC_sh_got_sib_eq_images : SG_PC_sh_got_sib = Images.SG_PC_sh_got_sib := rfl
theorem SG_PC_sign_hwots_loop_eq_images : SG_PC_sign_hwots_loop = Images.SG_PC_sign_hwots_loop := rfl
theorem SG_PC_sign_hwots_next_eq_images : SG_PC_sign_hwots_next = Images.SG_PC_sign_hwots_next := rfl
theorem SG_PC_sign_hwots_ok_eq_images : SG_PC_sign_hwots_ok = Images.SG_PC_sign_hwots_ok := rfl
theorem SG_PC_sh_do_l3_eq_images : SG_PC_sh_do_l3 = Images.SG_PC_sh_do_l3 := rfl
theorem SG_PC_sh_layer_done_eq_images : SG_PC_sh_layer_done = Images.SG_PC_sh_layer_done := rfl
theorem SG_PC_init_tables_eq_images : SG_PC_init_tables = Images.SG_PC_init_tables := rfl
theorem SG_PC_bgs_build_dp_eq_images : SG_PC_bgs_build_dp = Images.SG_PC_bgs_build_dp := rfl
theorem SG_PC_bdp_z_eq_images : SG_PC_bdp_z = Images.SG_PC_bdp_z := rfl
theorem SG_PC_bdp_m_eq_images : SG_PC_bdp_m = Images.SG_PC_bdp_m := rfl
theorem SG_PC_bdp_s_eq_images : SG_PC_bdp_s = Images.SG_PC_bdp_s := rfl
theorem SG_PC_bdp_d_eq_images : SG_PC_bdp_d = Images.SG_PC_bdp_d := rfl
theorem SG_PC_bdp_d_end_eq_images : SG_PC_bdp_d_end = Images.SG_PC_bdp_d_end := rfl
theorem SG_PC_bgs_unrank_eq_images : SG_PC_bgs_unrank = Images.SG_PC_bgs_unrank := rfl
theorem SG_PC_bu_j_eq_images : SG_PC_bu_j = Images.SG_PC_bu_j := rfl
theorem SG_PC_bu_d_eq_images : SG_PC_bu_d = Images.SG_PC_bu_d := rfl
theorem SG_PC_bu_found_eq_images : SG_PC_bu_found = Images.SG_PC_bu_found := rfl
theorem SG_PC_bgs_check_hmsg_eq_images : SG_PC_bgs_check_hmsg = Images.SG_PC_bgs_check_hmsg := rfl
theorem SG_PC_bch_fail_eq_images : SG_PC_bch_fail = Images.SG_PC_bch_fail := rfl
theorem SG_PC_bgs_extract_ranks_eq_images : SG_PC_bgs_extract_ranks = Images.SG_PC_bgs_extract_ranks := rfl
theorem SG_PC_ber_l0_eq_images : SG_PC_ber_l0 = Images.SG_PC_ber_l0 := rfl
theorem SG_PC_ber_l1_eq_images : SG_PC_ber_l1 = Images.SG_PC_ber_l1 := rfl
theorem SG_PC_ber_m_eq_images : SG_PC_ber_m = Images.SG_PC_ber_m := rfl
theorem SG_PC_check_hwots_carry_eq_images : SG_PC_check_hwots_carry = Images.SG_PC_check_hwots_carry := rfl
theorem SG_PC_chc_sub1_eq_images : SG_PC_chc_sub1 = Images.SG_PC_chc_sub1 := rfl
theorem SG_PC_chc_ge_eq_images : SG_PC_chc_ge = Images.SG_PC_chc_ge := rfl
theorem SG_PC_chc_ok_eq_images : SG_PC_chc_ok = Images.SG_PC_chc_ok := rfl
theorem SG_PC_chc_fail_eq_images : SG_PC_chc_fail = Images.SG_PC_chc_fail := rfl
theorem SG_PC_wots_build_dp_eq_images : SG_PC_wots_build_dp = Images.SG_PC_wots_build_dp := rfl
theorem SG_PC_wbd_g1_eq_images : SG_PC_wbd_g1 = Images.SG_PC_wbd_g1 := rfl
theorem SG_PC_wbd_init_eq_images : SG_PC_wbd_init = Images.SG_PC_wbd_init := rfl
theorem SG_PC_wbd_r1_eq_images : SG_PC_wbd_r1 = Images.SG_PC_wbd_r1 := rfl
theorem SG_PC_wbd_row_eq_images : SG_PC_wbd_row = Images.SG_PC_wbd_row := rfl
theorem SG_PC_wbd_lim_ok_eq_images : SG_PC_wbd_lim_ok = Images.SG_PC_wbd_lim_ok := rfl
theorem SG_PC_wbd_cell_eq_images : SG_PC_wbd_cell = Images.SG_PC_wbd_cell := rfl
theorem SG_PC_wbd_pref_eq_images : SG_PC_wbd_pref = Images.SG_PC_wbd_pref := rfl
theorem SG_PC_wbd_pno1_eq_images : SG_PC_wbd_pno1 = Images.SG_PC_wbd_pno1 := rfl
theorem SG_PC_divmod128_64_eq_images : SG_PC_divmod128_64 = Images.SG_PC_divmod128_64 := rfl
theorem SG_PC_dm128_loop_eq_images : SG_PC_dm128_loop = Images.SG_PC_dm128_loop := rfl
theorem SG_PC_dm128_no_eq_images : SG_PC_dm128_no = Images.SG_PC_dm128_no := rfl
theorem SG_PC_unrank_half0_eq_images : SG_PC_unrank_half0 = Images.SG_PC_unrank_half0 := rfl
theorem SG_PC_uh0_pos_eq_images : SG_PC_uh0_pos = Images.SG_PC_uh0_pos := rfl
theorem SG_PC_uh0_d_eq_images : SG_PC_uh0_d = Images.SG_PC_uh0_d := rfl
theorem SG_PC_uh0_skip_eq_images : SG_PC_uh0_skip = Images.SG_PC_uh0_skip := rfl
theorem SG_PC_uh0_pick_eq_images : SG_PC_uh0_pick = Images.SG_PC_uh0_pick := rfl
theorem SG_PC_uh0_done_eq_images : SG_PC_uh0_done = Images.SG_PC_uh0_done := rfl
theorem SG_PC_unrank_half1_eq_images : SG_PC_unrank_half1 = Images.SG_PC_unrank_half1 := rfl
theorem SG_PC_uh1_sh_eq_images : SG_PC_uh1_sh = Images.SG_PC_uh1_sh := rfl
theorem SG_PC_uh1_ins_eq_images : SG_PC_uh1_ins = Images.SG_PC_uh1_ins := rfl
theorem SG_PC_wots_unrank_eq_images : SG_PC_wots_unrank = Images.SG_PC_wots_unrank := rfl
theorem SG_PC_wu_g1_eq_images : SG_PC_wu_g1 = Images.SG_PC_wu_g1 := rfl
theorem SG_PC_wu_sym_eq_images : SG_PC_wu_sym = Images.SG_PC_wu_sym := rfl
theorem SG_PC_wu_mk_back_eq_images : SG_PC_wu_mk_back = Images.SG_PC_wu_mk_back := rfl
theorem SG_PC_wu_bs_eq_images : SG_PC_wu_bs = Images.SG_PC_wu_bs := rfl
theorem SG_PC_wu_bs_loop_eq_images : SG_PC_wu_bs_loop = Images.SG_PC_wu_bs_loop := rfl
theorem SG_PC_wu_bs_lo_eq_images : SG_PC_wu_bs_lo = Images.SG_PC_wu_bs_lo := rfl
theorem SG_PC_wu_bs_hi_eq_images : SG_PC_wu_bs_hi = Images.SG_PC_wu_bs_hi := rfl
theorem SG_PC_wu_bs_done_eq_images : SG_PC_wu_bs_done = Images.SG_PC_wu_bs_done := rfl
theorem SG_PC_wu_fix_back_eq_images : SG_PC_wu_fix_back = Images.SG_PC_wu_fix_back := rfl
theorem SG_PC_wu_have_sa_eq_images : SG_PC_wu_have_sa = Images.SG_PC_wu_have_sa := rfl
theorem SG_PC_wu_c1_eq_images : SG_PC_wu_c1 = Images.SG_PC_wu_c1 := rfl
theorem SG_PC_wu_c0_eq_images : SG_PC_wu_c0 = Images.SG_PC_wu_c0 := rfl
theorem SG_PC_wu_c00_eq_images : SG_PC_wu_c00 = Images.SG_PC_wu_c00 := rfl
theorem SG_PC_wu_ret_eq_images : SG_PC_wu_ret = Images.SG_PC_wu_ret := rfl
theorem SG_PC_run_chain_eq_images : SG_PC_run_chain = Images.SG_PC_run_chain := rfl
theorem SG_PC_rc_loop_eq_images : SG_PC_rc_loop = Images.SG_PC_rc_loop := rfl
theorem SG_PC_rc_red_eq_images : SG_PC_rc_red = Images.SG_PC_rc_red := rfl
theorem SG_PC_rc_done_eq_images : SG_PC_rc_done = Images.SG_PC_rc_done := rfl
theorem SG_PC_hout_red_eq_images : SG_PC_hout_red = Images.SG_PC_hout_red := rfl
theorem SG_PC_write_sig_node_eq_images : SG_PC_write_sig_node = Images.SG_PC_write_sig_node := rfl
theorem SG_PC_read_sig_node_eq_images : SG_PC_read_sig_node = Images.SG_PC_read_sig_node := rfl
theorem SG_PC_bgs_edge_guard_eq_images : SG_PC_bgs_edge_guard = Images.SG_PC_bgs_edge_guard := rfl
theorem SG_PC_beg_full_eq_images : SG_PC_beg_full = Images.SG_PC_beg_full := rfl
theorem SG_PC_bgs_build_owner_eq_images : SG_PC_bgs_build_owner = Images.SG_PC_bgs_build_owner := rfl
theorem SG_PC_bbo_leaf_loop_eq_images : SG_PC_bbo_leaf_loop = Images.SG_PC_bbo_leaf_loop := rfl
theorem SG_PC_bbo_odd_eq_images : SG_PC_bbo_odd = Images.SG_PC_bbo_odd := rfl
theorem SG_PC_bbo_seed_ok_eq_images : SG_PC_bbo_seed_ok = Images.SG_PC_bbo_seed_ok := rfl
theorem SG_PC_bbo_lg_go_eq_images : SG_PC_bbo_lg_go = Images.SG_PC_bbo_lg_go := rfl
theorem SG_PC_bbo_no_child_eq_images : SG_PC_bbo_no_child = Images.SG_PC_bbo_no_child := rfl
theorem SG_PC_bbo_lh_go_eq_images : SG_PC_bbo_lh_go = Images.SG_PC_bbo_lh_go := rfl
theorem SG_PC_bbo_lf_done_eq_images : SG_PC_bbo_lf_done = Images.SG_PC_bbo_lf_done := rfl
theorem SG_PC_bbo_climb_eq_images : SG_PC_bbo_climb = Images.SG_PC_bbo_climb := rfl
theorem SG_PC_bbo_no_st_eq_images : SG_PC_bbo_no_st = Images.SG_PC_bbo_no_st := rfl
theorem SG_PC_bbo_gl_go_eq_images : SG_PC_bbo_gl_go = Images.SG_PC_bbo_gl_go := rfl
theorem SG_PC_bbo_gr_go_eq_images : SG_PC_bbo_gr_go = Images.SG_PC_bbo_gr_go := rfl
theorem SG_PC_bbo_push_eq_images : SG_PC_bbo_push = Images.SG_PC_bbo_push := rfl
theorem SG_PC_ht_build_tree_eq_images : SG_PC_ht_build_tree = Images.SG_PC_ht_build_tree := rfl
theorem SG_PC_hbt_leaf_loop_eq_images : SG_PC_hbt_leaf_loop = Images.SG_PC_hbt_leaf_loop := rfl
theorem SG_PC_hbt_chain_loop_eq_images : SG_PC_hbt_chain_loop = Images.SG_PC_hbt_chain_loop := rfl
theorem SG_PC_hbt_odd_eq_images : SG_PC_hbt_odd = Images.SG_PC_hbt_odd := rfl
theorem SG_PC_hbt_seed_ok_eq_images : SG_PC_hbt_seed_ok = Images.SG_PC_hbt_seed_ok := rfl
theorem SG_PC_hbt_ci_done_eq_images : SG_PC_hbt_ci_done = Images.SG_PC_hbt_ci_done := rfl
theorem SG_PC_hbt_full_chain_eq_images : SG_PC_hbt_full_chain = Images.SG_PC_hbt_full_chain := rfl
theorem SG_PC_hbt_chain_done_eq_images : SG_PC_hbt_chain_done = Images.SG_PC_hbt_chain_done := rfl
theorem SG_PC_hbt_wl_eq_images : SG_PC_hbt_wl = Images.SG_PC_hbt_wl := rfl
theorem SG_PC_hbt_cp_eq_images : SG_PC_hbt_cp = Images.SG_PC_hbt_cp := rfl
theorem SG_PC_hbt_zp_eq_images : SG_PC_hbt_zp = Images.SG_PC_hbt_zp := rfl
theorem SG_PC_hbt_zp_done_eq_images : SG_PC_hbt_zp_done = Images.SG_PC_hbt_zp_done := rfl
theorem SG_PC_hbt_zero_leaf_eq_images : SG_PC_hbt_zero_leaf = Images.SG_PC_hbt_zero_leaf := rfl
theorem SG_PC_hbt_leaf_ready_eq_images : SG_PC_hbt_leaf_ready = Images.SG_PC_hbt_leaf_ready := rfl
theorem SG_PC_hbt_climb_eq_images : SG_PC_hbt_climb = Images.SG_PC_hbt_climb := rfl
theorem SG_PC_hbt_no_auth_eq_images : SG_PC_hbt_no_auth = Images.SG_PC_hbt_no_auth := rfl
theorem SG_PC_hbt_no_cache_eq_images : SG_PC_hbt_no_cache = Images.SG_PC_hbt_no_cache := rfl
theorem SG_PC_hbt_merge_eq_images : SG_PC_hbt_merge = Images.SG_PC_hbt_merge := rfl
theorem SG_PC_hbt_mhash_eq_images : SG_PC_hbt_mhash = Images.SG_PC_hbt_mhash := rfl
theorem SG_PC_hbt_mh_go_eq_images : SG_PC_hbt_mh_go = Images.SG_PC_hbt_mh_go := rfl
theorem SG_PC_hbt_next_leaf_eq_images : SG_PC_hbt_next_leaf = Images.SG_PC_hbt_next_leaf := rfl
theorem SG_PC_hbt_tree_done_eq_images : SG_PC_hbt_tree_done = Images.SG_PC_hbt_tree_done := rfl
theorem SG_PC_muladd_limbs_eq_images : SG_PC_muladd_limbs = Images.SG_PC_muladd_limbs := rfl
theorem SG_PC_mal_loop_eq_images : SG_PC_mal_loop = Images.SG_PC_mal_loop := rfl
theorem SG_PC_put_bits_eq_images : SG_PC_put_bits = Images.SG_PC_put_bits := rfl
theorem SG_PC_pack_sig_eq_images : SG_PC_pack_sig = Images.SG_PC_pack_sig := rfl
theorem SG_PC_ps_z_eq_images : SG_PC_ps_z = Images.SG_PC_ps_z := rfl
theorem SG_PC_ps_hor_eq_images : SG_PC_ps_hor = Images.SG_PC_ps_hor := rfl
theorem SG_PC_ps_hor_next_eq_images : SG_PC_ps_hor_next = Images.SG_PC_ps_hor_next := rfl
theorem SG_PC_ps_sq_eq_images : SG_PC_ps_sq = Images.SG_PC_ps_sq := rfl
theorem SG_PC_ps_ctr_eq_images : SG_PC_ps_ctr = Images.SG_PC_ps_ctr := rfl
theorem SG_PC_ps_lcp_eq_images : SG_PC_ps_lcp = Images.SG_PC_ps_lcp := rfl
theorem SG_PC_ps_walk_eq_images : SG_PC_ps_walk = Images.SG_PC_ps_walk := rfl
theorem SG_PC_ps_r_eq_images : SG_PC_ps_r = Images.SG_PC_ps_r := rfl
theorem SG_PC_ps_c37_eq_images : SG_PC_ps_c37 = Images.SG_PC_ps_c37 := rfl
theorem SG_PC_ps_c43_eq_images : SG_PC_ps_c43 = Images.SG_PC_ps_c43 := rfl
theorem SG_PC_ps_c42_eq_images : SG_PC_ps_c42 = Images.SG_PC_ps_c42 := rfl
theorem SG_PC_ps_lo1_eq_images : SG_PC_ps_lo1 = Images.SG_PC_ps_lo1 := rfl
theorem SG_PC_ps_cp_eq_images : SG_PC_ps_cp = Images.SG_PC_ps_cp := rfl
theorem SG_PC_memo_hmsg_eq_images : SG_PC_memo_hmsg = Images.SG_PC_memo_hmsg := rfl
theorem SG_PC_mh_tc_ok_eq_images : SG_PC_mh_tc_ok = Images.SG_PC_mh_tc_ok := rfl
theorem SG_PC_mh_skip_eq_images : SG_PC_mh_skip = Images.SG_PC_mh_skip := rfl
theorem SG_PC_mh_ret_eq_images : SG_PC_mh_ret = Images.SG_PC_mh_ret := rfl
theorem SG_PC_memo_reject_eq_images : SG_PC_memo_reject = Images.SG_PC_memo_reject := rfl
theorem SG_PC_mr_set_eq_images : SG_PC_mr_set = Images.SG_PC_mr_set := rfl
theorem SG_PC_mr_done_eq_images : SG_PC_mr_done = Images.SG_PC_mr_done := rfl
theorem SG_PC_rej_cap_eq_images : SG_PC_rej_cap = Images.SG_PC_rej_cap := rfl
theorem SG_PC_rc_inc_eq_images : SG_PC_rc_inc = Images.SG_PC_rc_inc := rfl
theorem SG_PC_hbt_pad_leaf_eq_images : SG_PC_hbt_pad_leaf = Images.SG_PC_hbt_pad_leaf := rfl
theorem SG_PC_hpl_zero_eq_images : SG_PC_hpl_zero = Images.SG_PC_hpl_zero := rfl
theorem SG_PC_ht_build_one_leaf_eq_images : SG_PC_ht_build_one_leaf = Images.SG_PC_ht_build_one_leaf := rfl
theorem SG_PC_hbol_chain_loop_eq_images : SG_PC_hbol_chain_loop = Images.SG_PC_hbol_chain_loop := rfl
theorem SG_PC_hbol_odd_eq_images : SG_PC_hbol_odd = Images.SG_PC_hbol_odd := rfl
theorem SG_PC_hbol_seed_ok_eq_images : SG_PC_hbol_seed_ok = Images.SG_PC_hbol_seed_ok := rfl
theorem SG_PC_hbol_cp_eq_images : SG_PC_hbol_cp = Images.SG_PC_hbol_cp := rfl
theorem SG_PC_hbol_zp_eq_images : SG_PC_hbol_zp = Images.SG_PC_hbol_zp := rfl
theorem SG_PC_hbol_zp_done_eq_images : SG_PC_hbol_zp_done = Images.SG_PC_hbol_zp_done := rfl
theorem SG_PC_ht_sign_l3_leaf_eq_images : SG_PC_ht_sign_l3_leaf = Images.SG_PC_ht_sign_l3_leaf := rfl
theorem SG_PC_hsl3_chain_eq_images : SG_PC_hsl3_chain = Images.SG_PC_hsl3_chain := rfl
theorem SG_PC_hsl3_odd_eq_images : SG_PC_hsl3_odd = Images.SG_PC_hsl3_odd := rfl
theorem SG_PC_hsl3_seed_ok_eq_images : SG_PC_hsl3_seed_ok = Images.SG_PC_hsl3_seed_ok := rfl
theorem SG_PC_hsl3_put_eq_images : SG_PC_hsl3_put = Images.SG_PC_hsl3_put := rfl
theorem SG_PC_hsl3_auth_eq_images : SG_PC_hsl3_auth = Images.SG_PC_hsl3_auth := rfl
theorem SG_PC_leaf_prf_pair_eq_images : SG_PC_leaf_prf_pair = Images.SG_PC_leaf_prf_pair := rfl
theorem SG_PC_gamma_select_body_eq_images : SG_PC_gamma_select_body = Images.SG_PC_gamma_select_body := rfl
theorem SG_PC_gs_gap_eq_images : SG_PC_gs_gap = Images.SG_PC_gs_gap := rfl
theorem SG_PC_gs_bit_eq_images : SG_PC_gs_bit = Images.SG_PC_gs_bit := rfl
theorem SG_PC_gs_nz_eq_images : SG_PC_gs_nz = Images.SG_PC_gs_nz := rfl
theorem SG_PC_gs_ret_eq_images : SG_PC_gs_ret = Images.SG_PC_gs_ret := rfl

/-! ## `verifyImage`: 1534 words (6136 B) -/

def VR_WORDS : Nat := 1534
set_option maxRecDepth 100000 in
theorem VR_WORDS_eq : verifyCode.length = VR_WORDS := by decide

def VR_PC_ver_bgs_layer : BitVec 64 := 0x10e8#64
def VR_PC_vbl_top : BitVec 64 := 0x111c#64
def VR_PC_vbl_lf : BitVec 64 := 0x1124#64
def VR_PC_vbl_lh_done : BitVec 64 := 0x11f0#64
def VR_PC_ver_bgs_climb : BitVec 64 := 0x11f8#64
def VR_PC_vbc_right : BitVec 64 := 0x12c4#64
def VR_PC_vbc_hdr : BitVec 64 := 0x12dc#64
def VR_PC_ver_u_loop : BitVec 64 := 0x1360#64
def VR_PC_vu_go : BitVec 64 := 0x1388#64
def VR_PC_vu_right : BitVec 64 := 0x13b0#64
def VR_PC_vu_hdr : BitVec 64 := 0x13c8#64
def VR_PC_vu_done : BitVec 64 := 0x1428#64
def VR_PC_ver_ht_loop : BitVec 64 := 0x142c#64
def VR_PC_ver_fail : BitVec 64 := 0x15a8#64
def VR_PC_init_tables : BitVec 64 := 0x15b4#64
def VR_PC_bgs_build_dp : BitVec 64 := 0x1794#64
def VR_PC_bdp_z : BitVec 64 := 0x15b4#64
def VR_PC_bdp_m : BitVec 64 := 0x15b4#64
def VR_PC_bdp_s : BitVec 64 := 0x15b4#64
def VR_PC_bdp_d : BitVec 64 := 0x15b4#64
def VR_PC_bdp_d_end : BitVec 64 := 0x15b4#64
def VR_PC_bgs_unrank : BitVec 64 := 0x1820#64
def VR_PC_bu_j : BitVec 64 := 0x15b4#64
def VR_PC_bu_d : BitVec 64 := 0x15b4#64
def VR_PC_bu_found : BitVec 64 := 0x15b4#64
def VR_PC_bgs_check_hmsg : BitVec 64 := 0x1880#64
def VR_PC_bch_fail : BitVec 64 := 0x190c#64
def VR_PC_bgs_extract_ranks : BitVec 64 := 0x1914#64
def VR_PC_ber_l0 : BitVec 64 := 0x1944#64
def VR_PC_ber_l1 : BitVec 64 := 0x196c#64
def VR_PC_ber_m : BitVec 64 := 0x1988#64
def VR_PC_check_hwots_carry : BitVec 64 := 0x199c#64
def VR_PC_chc_sub1 : BitVec 64 := 0x1a14#64
def VR_PC_chc_ge : BitVec 64 := 0x1a3c#64
def VR_PC_chc_ok : BitVec 64 := 0x1a50#64
def VR_PC_chc_fail : BitVec 64 := 0x1a60#64
def VR_PC_wots_build_dp : BitVec 64 := 0x1a68#64
def VR_PC_wbd_g1 : BitVec 64 := 0x1aac#64
def VR_PC_wbd_init : BitVec 64 := 0x1ac8#64
def VR_PC_wbd_r1 : BitVec 64 := 0x1ad8#64
def VR_PC_wbd_row : BitVec 64 := 0x1b10#64
def VR_PC_wbd_lim_ok : BitVec 64 := 0x1b20#64
def VR_PC_wbd_cell : BitVec 64 := 0x1b48#64
def VR_PC_wbd_pref : BitVec 64 := 0x1bf4#64
def VR_PC_wbd_pno1 : BitVec 64 := 0x1c44#64
def VR_PC_divmod128_64 : BitVec 64 := 0x1c88#64
def VR_PC_dm128_loop : BitVec 64 := 0x1c90#64
def VR_PC_dm128_no : BitVec 64 := 0x1cb0#64
def VR_PC_unrank_half0 : BitVec 64 := 0x1cc4#64
def VR_PC_uh0_pos : BitVec 64 := 0x1cc8#64
def VR_PC_uh0_d : BitVec 64 := 0x1ce4#64
def VR_PC_uh0_skip : BitVec 64 := 0x1cf4#64
def VR_PC_uh0_pick : BitVec 64 := 0x1d00#64
def VR_PC_uh0_done : BitVec 64 := 0x1d10#64
def VR_PC_unrank_half1 : BitVec 64 := 0x1d14#64
def VR_PC_uh1_sh : BitVec 64 := 0x1d64#64
def VR_PC_uh1_ins : BitVec 64 := 0x1d7c#64
def VR_PC_wots_unrank : BitVec 64 := 0x1da4#64
def VR_PC_wu_g1 : BitVec 64 := 0x1e18#64
def VR_PC_wu_sym : BitVec 64 := 0x1e38#64
def VR_PC_wu_mk_back : BitVec 64 := 0x1e58#64
def VR_PC_wu_bs : BitVec 64 := 0x1e70#64
def VR_PC_wu_bs_loop : BitVec 64 := 0x1e78#64
def VR_PC_wu_bs_lo : BitVec 64 := 0x1ea4#64
def VR_PC_wu_bs_hi : BitVec 64 := 0x1eac#64
def VR_PC_wu_bs_done : BitVec 64 := 0x1eb4#64
def VR_PC_wu_fix_back : BitVec 64 := 0x1edc#64
def VR_PC_wu_have_sa : BitVec 64 := 0x1f10#64
def VR_PC_wu_c1 : BitVec 64 := 0x1f7c#64
def VR_PC_wu_c0 : BitVec 64 := 0x1fe4#64
def VR_PC_wu_c00 : BitVec 64 := 0x2038#64
def VR_PC_wu_ret : BitVec 64 := 0x2044#64
def VR_PC_run_chain : BitVec 64 := 0x206c#64
def VR_PC_rc_loop : BitVec 64 := 0x20a0#64
def VR_PC_rc_red : BitVec 64 := 0x20e4#64
def VR_PC_rc_done : BitVec 64 := 0x2108#64
def VR_PC_hout_red : BitVec 64 := 0x210c#64
def VR_PC_write_sig_node : BitVec 64 := 0x2148#64
def VR_PC_read_sig_node : BitVec 64 := 0x2164#64
def VR_PC_ht_ver_tree : BitVec 64 := 0x2180#64
def VR_PC_hvt_chain_loop : BitVec 64 := 0x219c#64
def VR_PC_hvt_ci_done : BitVec 64 := 0x21b8#64
def VR_PC_hvt_cp : BitVec 64 := 0x224c#64
def VR_PC_hvt_zp : BitVec 64 := 0x2278#64
def VR_PC_hvt_zp_done : BitVec 64 := 0x2284#64
def VR_PC_hvt_auth_loop : BitVec 64 := 0x22a4#64
def VR_PC_hvt_go : BitVec 64 := 0x22d4#64
def VR_PC_hvt_cur_right : BitVec 64 := 0x22fc#64
def VR_PC_hvt_hdr : BitVec 64 := 0x2314#64
def VR_PC_hvt_done : BitVec 64 := 0x2370#64
def VR_PC_store_child : BitVec 64 := 0x2384#64
def VR_PC_sc_right : BitVec 64 := 0x23ac#64
def VR_PC_get_bits : BitVec 64 := 0x23b0#64
def VR_PC_divmod_limbs : BitVec 64 := 0x23ec#64
def VR_PC_dml_loop : BitVec 64 := 0x2408#64
def VR_PC_check_zero_limbs : BitVec 64 := 0x2434#64
def VR_PC_czl_loop : BitVec 64 := 0x2448#64
def VR_PC_unpack_66_5_stage : BitVec 64 := 0x2460#64
def VR_PC_u66_ch : BitVec 64 := 0x2470#64
def VR_PC_u66_sp : BitVec 64 := 0x2484#64
def VR_PC_unpack_sig : BitVec 64 := 0x24b4#64
def VR_PC_us_lcp : BitVec 64 := 0x24e0#64
def VR_PC_us_ctr : BitVec 64 := 0x2504#64
def VR_PC_us_chunk0 : BitVec 64 := 0x259c#64
def VR_PC_us_split0 : BitVec 64 := 0x25b0#64
def VR_PC_us_sp3 : BitVec 64 := 0x263c#64
def VR_PC_us_walk : BitVec 64 := 0x2678#64
def VR_PC_us_c0 : BitVec 64 := 0x26fc#64
def VR_PC_us_c1 : BitVec 64 := 0x2708#64
def VR_PC_us_c2 : BitVec 64 := 0x2714#64
def VR_PC_us_c3 : BitVec 64 := 0x2720#64
def VR_PC_us_c38 : BitVec 64 := 0x272c#64
def VR_PC_us_carry : BitVec 64 := 0x2734#64
def VR_PC_us_r : BitVec 64 := 0x2760#64
def VR_PC_us_put : BitVec 64 := 0x2778#64
def VR_PC_us_fail : BitVec 64 := 0x2790#64
def VR_PC_us_ret : BitVec 64 := 0x2794#64
def VR_PC_gamma_select_body : BitVec 64 := 0x27a0#64
def VR_PC_gs_gap : BitVec 64 := 0x27ac#64
def VR_PC_gs_bit : BitVec 64 := 0x27b4#64
def VR_PC_gs_nz : BitVec 64 := 0x27e0#64
def VR_PC_gs_ret : BitVec 64 := 0x27f4#64

def VR_IDX_start : Nat := 0
def VR_LEN_start : Nat := 365
def VR_PC_start : BitVec 64 := 0x1000#64
def VR_CODE_start : List (BitVec 32) := (verifyCode.drop 0).take 365
set_option maxRecDepth 100000 in
theorem codeAt_VR_start : CodeAt verifyImage VR_PC_start VR_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_start.toNat - 0x1000) / 4)).take VR_CODE_start.length = VR_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_init_tables : Nat := 365
def VR_LEN_init_tables : Nat := 120
def VR_CODE_init_tables : List (BitVec 32) := (verifyCode.drop 365).take 120
set_option maxRecDepth 100000 in
theorem codeAt_VR_init_tables : CodeAt verifyImage VR_PC_init_tables VR_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_init_tables.toNat - 0x1000) / 4)).take VR_CODE_init_tables.length = VR_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_build_dp : Nat := 485
def VR_LEN_bgs_build_dp : Nat := 35
def VR_CODE_bgs_build_dp : List (BitVec 32) := (verifyCode.drop 485).take 35
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_build_dp : CodeAt verifyImage VR_PC_bgs_build_dp VR_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_build_dp.toNat - 0x1000) / 4)).take VR_CODE_bgs_build_dp.length = VR_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_unrank : Nat := 520
def VR_LEN_bgs_unrank : Nat := 24
def VR_CODE_bgs_unrank : List (BitVec 32) := (verifyCode.drop 520).take 24
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_unrank : CodeAt verifyImage VR_PC_bgs_unrank VR_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_unrank.toNat - 0x1000) / 4)).take VR_CODE_bgs_unrank.length = VR_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_check_hmsg : Nat := 544
def VR_LEN_bgs_check_hmsg : Nat := 37
def VR_CODE_bgs_check_hmsg : List (BitVec 32) := (verifyCode.drop 544).take 37
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_check_hmsg : CodeAt verifyImage VR_PC_bgs_check_hmsg VR_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take VR_CODE_bgs_check_hmsg.length = VR_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_extract_ranks : Nat := 581
def VR_LEN_bgs_extract_ranks : Nat := 34
def VR_CODE_bgs_extract_ranks : List (BitVec 32) := (verifyCode.drop 581).take 34
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_extract_ranks : CodeAt verifyImage VR_PC_bgs_extract_ranks VR_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take VR_CODE_bgs_extract_ranks.length = VR_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_check_hwots_carry : Nat := 615
def VR_LEN_check_hwots_carry : Nat := 51
def VR_CODE_check_hwots_carry : List (BitVec 32) := (verifyCode.drop 615).take 51
set_option maxRecDepth 100000 in
theorem codeAt_VR_check_hwots_carry : CodeAt verifyImage VR_PC_check_hwots_carry VR_CODE_check_hwots_carry :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_check_hwots_carry.toNat - 0x1000) / 4)).take VR_CODE_check_hwots_carry.length = VR_CODE_check_hwots_carry
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_wots_build_dp : Nat := 666
def VR_LEN_wots_build_dp : Nat := 136
def VR_CODE_wots_build_dp : List (BitVec 32) := (verifyCode.drop 666).take 136
set_option maxRecDepth 100000 in
theorem codeAt_VR_wots_build_dp : CodeAt verifyImage VR_PC_wots_build_dp VR_CODE_wots_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_wots_build_dp.toNat - 0x1000) / 4)).take VR_CODE_wots_build_dp.length = VR_CODE_wots_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod128_64 : Nat := 802
def VR_LEN_divmod128_64 : Nat := 15
def VR_CODE_divmod128_64 : List (BitVec 32) := (verifyCode.drop 802).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod128_64 : CodeAt verifyImage VR_PC_divmod128_64 VR_CODE_divmod128_64 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod128_64.toNat - 0x1000) / 4)).take VR_CODE_divmod128_64.length = VR_CODE_divmod128_64
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unrank_half0 : Nat := 817
def VR_LEN_unrank_half0 : Nat := 20
def VR_CODE_unrank_half0 : List (BitVec 32) := (verifyCode.drop 817).take 20
set_option maxRecDepth 100000 in
theorem codeAt_VR_unrank_half0 : CodeAt verifyImage VR_PC_unrank_half0 VR_CODE_unrank_half0 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unrank_half0.toNat - 0x1000) / 4)).take VR_CODE_unrank_half0.length = VR_CODE_unrank_half0
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unrank_half1 : Nat := 837
def VR_LEN_unrank_half1 : Nat := 36
def VR_CODE_unrank_half1 : List (BitVec 32) := (verifyCode.drop 837).take 36
set_option maxRecDepth 100000 in
theorem codeAt_VR_unrank_half1 : CodeAt verifyImage VR_PC_unrank_half1 VR_CODE_unrank_half1 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unrank_half1.toNat - 0x1000) / 4)).take VR_CODE_unrank_half1.length = VR_CODE_unrank_half1
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_wots_unrank : Nat := 873
def VR_LEN_wots_unrank : Nat := 178
def VR_CODE_wots_unrank : List (BitVec 32) := (verifyCode.drop 873).take 178
set_option maxRecDepth 100000 in
theorem codeAt_VR_wots_unrank : CodeAt verifyImage VR_PC_wots_unrank VR_CODE_wots_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_wots_unrank.toNat - 0x1000) / 4)).take VR_CODE_wots_unrank.length = VR_CODE_wots_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_run_chain : Nat := 1051
def VR_LEN_run_chain : Nat := 40
def VR_CODE_run_chain : List (BitVec 32) := (verifyCode.drop 1051).take 40
set_option maxRecDepth 100000 in
theorem codeAt_VR_run_chain : CodeAt verifyImage VR_PC_run_chain VR_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_run_chain.toNat - 0x1000) / 4)).take VR_CODE_run_chain.length = VR_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hout_red : Nat := 1091
def VR_LEN_hout_red : Nat := 15
def VR_CODE_hout_red : List (BitVec 32) := (verifyCode.drop 1091).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_hout_red : CodeAt verifyImage VR_PC_hout_red VR_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hout_red.toNat - 0x1000) / 4)).take VR_CODE_hout_red.length = VR_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_write_sig_node : Nat := 1106
def VR_LEN_write_sig_node : Nat := 7
def VR_CODE_write_sig_node : List (BitVec 32) := (verifyCode.drop 1106).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_write_sig_node : CodeAt verifyImage VR_PC_write_sig_node VR_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_write_sig_node.toNat - 0x1000) / 4)).take VR_CODE_write_sig_node.length = VR_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_read_sig_node : Nat := 1113
def VR_LEN_read_sig_node : Nat := 7
def VR_CODE_read_sig_node : List (BitVec 32) := (verifyCode.drop 1113).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_read_sig_node : CodeAt verifyImage VR_PC_read_sig_node VR_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_read_sig_node.toNat - 0x1000) / 4)).take VR_CODE_read_sig_node.length = VR_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_ht_ver_tree : Nat := 1120
def VR_LEN_ht_ver_tree : Nat := 129
def VR_CODE_ht_ver_tree : List (BitVec 32) := (verifyCode.drop 1120).take 129
set_option maxRecDepth 100000 in
theorem codeAt_VR_ht_ver_tree : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_ht_ver_tree.toNat - 0x1000) / 4)).take VR_CODE_ht_ver_tree.length = VR_CODE_ht_ver_tree
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_store_child : Nat := 1249
def VR_LEN_store_child : Nat := 11
def VR_CODE_store_child : List (BitVec 32) := (verifyCode.drop 1249).take 11
set_option maxRecDepth 100000 in
theorem codeAt_VR_store_child : CodeAt verifyImage VR_PC_store_child VR_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_store_child.toNat - 0x1000) / 4)).take VR_CODE_store_child.length = VR_CODE_store_child
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_get_bits : Nat := 1260
def VR_LEN_get_bits : Nat := 15
def VR_CODE_get_bits : List (BitVec 32) := (verifyCode.drop 1260).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_get_bits : CodeAt verifyImage VR_PC_get_bits VR_CODE_get_bits :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_get_bits.toNat - 0x1000) / 4)).take VR_CODE_get_bits.length = VR_CODE_get_bits
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod_limbs : Nat := 1275
def VR_LEN_divmod_limbs : Nat := 18
def VR_CODE_divmod_limbs : List (BitVec 32) := (verifyCode.drop 1275).take 18
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod_limbs : CodeAt verifyImage VR_PC_divmod_limbs VR_CODE_divmod_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod_limbs.toNat - 0x1000) / 4)).take VR_CODE_divmod_limbs.length = VR_CODE_divmod_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_check_zero_limbs : Nat := 1293
def VR_LEN_check_zero_limbs : Nat := 11
def VR_CODE_check_zero_limbs : List (BitVec 32) := (verifyCode.drop 1293).take 11
set_option maxRecDepth 100000 in
theorem codeAt_VR_check_zero_limbs : CodeAt verifyImage VR_PC_check_zero_limbs VR_CODE_check_zero_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_check_zero_limbs.toNat - 0x1000) / 4)).take VR_CODE_check_zero_limbs.length = VR_CODE_check_zero_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_66_5_stage : Nat := 1304
def VR_LEN_unpack_66_5_stage : Nat := 21
def VR_CODE_unpack_66_5_stage : List (BitVec 32) := (verifyCode.drop 1304).take 21
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_66_5_stage : CodeAt verifyImage VR_PC_unpack_66_5_stage VR_CODE_unpack_66_5_stage :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_66_5_stage.toNat - 0x1000) / 4)).take VR_CODE_unpack_66_5_stage.length = VR_CODE_unpack_66_5_stage
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_sig : Nat := 1325
def VR_LEN_unpack_sig : Nat := 187
def VR_CODE_unpack_sig : List (BitVec 32) := (verifyCode.drop 1325).take 187
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_sig : CodeAt verifyImage VR_PC_unpack_sig VR_CODE_unpack_sig :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_sig.toNat - 0x1000) / 4)).take VR_CODE_unpack_sig.length = VR_CODE_unpack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_gamma_select_body : Nat := 1512
def VR_LEN_gamma_select_body : Nat := 22
def VR_CODE_gamma_select_body : List (BitVec 32) := (verifyCode.drop 1512).take 22
set_option maxRecDepth 100000 in
theorem codeAt_VR_gamma_select_body : CodeAt verifyImage VR_PC_gamma_select_body VR_CODE_gamma_select_body :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_gamma_select_body.toNat - 0x1000) / 4)).take VR_CODE_gamma_select_body.length = VR_CODE_gamma_select_body
      from rfl) ▸ List.take_prefix _ _⟩

theorem VR_PC_ver_bgs_layer_eq_images : VR_PC_ver_bgs_layer = Images.VR_PC_ver_bgs_layer := rfl
theorem VR_PC_vbl_top_eq_images : VR_PC_vbl_top = Images.VR_PC_vbl_top := rfl
theorem VR_PC_vbl_lf_eq_images : VR_PC_vbl_lf = Images.VR_PC_vbl_lf := rfl
theorem VR_PC_vbl_lh_done_eq_images : VR_PC_vbl_lh_done = Images.VR_PC_vbl_lh_done := rfl
theorem VR_PC_ver_bgs_climb_eq_images : VR_PC_ver_bgs_climb = Images.VR_PC_ver_bgs_climb := rfl
theorem VR_PC_vbc_right_eq_images : VR_PC_vbc_right = Images.VR_PC_vbc_right := rfl
theorem VR_PC_vbc_hdr_eq_images : VR_PC_vbc_hdr = Images.VR_PC_vbc_hdr := rfl
theorem VR_PC_ver_u_loop_eq_images : VR_PC_ver_u_loop = Images.VR_PC_ver_u_loop := rfl
theorem VR_PC_vu_go_eq_images : VR_PC_vu_go = Images.VR_PC_vu_go := rfl
theorem VR_PC_vu_right_eq_images : VR_PC_vu_right = Images.VR_PC_vu_right := rfl
theorem VR_PC_vu_hdr_eq_images : VR_PC_vu_hdr = Images.VR_PC_vu_hdr := rfl
theorem VR_PC_vu_done_eq_images : VR_PC_vu_done = Images.VR_PC_vu_done := rfl
theorem VR_PC_ver_ht_loop_eq_images : VR_PC_ver_ht_loop = Images.VR_PC_ver_ht_loop := rfl
theorem VR_PC_ver_fail_eq_images : VR_PC_ver_fail = Images.VR_PC_ver_fail := rfl
theorem VR_PC_init_tables_eq_images : VR_PC_init_tables = Images.VR_PC_init_tables := rfl
theorem VR_PC_bgs_build_dp_eq_images : VR_PC_bgs_build_dp = Images.VR_PC_bgs_build_dp := rfl
theorem VR_PC_bdp_z_eq_images : VR_PC_bdp_z = Images.VR_PC_bdp_z := rfl
theorem VR_PC_bdp_m_eq_images : VR_PC_bdp_m = Images.VR_PC_bdp_m := rfl
theorem VR_PC_bdp_s_eq_images : VR_PC_bdp_s = Images.VR_PC_bdp_s := rfl
theorem VR_PC_bdp_d_eq_images : VR_PC_bdp_d = Images.VR_PC_bdp_d := rfl
theorem VR_PC_bdp_d_end_eq_images : VR_PC_bdp_d_end = Images.VR_PC_bdp_d_end := rfl
theorem VR_PC_bgs_unrank_eq_images : VR_PC_bgs_unrank = Images.VR_PC_bgs_unrank := rfl
theorem VR_PC_bu_j_eq_images : VR_PC_bu_j = Images.VR_PC_bu_j := rfl
theorem VR_PC_bu_d_eq_images : VR_PC_bu_d = Images.VR_PC_bu_d := rfl
theorem VR_PC_bu_found_eq_images : VR_PC_bu_found = Images.VR_PC_bu_found := rfl
theorem VR_PC_bgs_check_hmsg_eq_images : VR_PC_bgs_check_hmsg = Images.VR_PC_bgs_check_hmsg := rfl
theorem VR_PC_bch_fail_eq_images : VR_PC_bch_fail = Images.VR_PC_bch_fail := rfl
theorem VR_PC_bgs_extract_ranks_eq_images : VR_PC_bgs_extract_ranks = Images.VR_PC_bgs_extract_ranks := rfl
theorem VR_PC_ber_l0_eq_images : VR_PC_ber_l0 = Images.VR_PC_ber_l0 := rfl
theorem VR_PC_ber_l1_eq_images : VR_PC_ber_l1 = Images.VR_PC_ber_l1 := rfl
theorem VR_PC_ber_m_eq_images : VR_PC_ber_m = Images.VR_PC_ber_m := rfl
theorem VR_PC_check_hwots_carry_eq_images : VR_PC_check_hwots_carry = Images.VR_PC_check_hwots_carry := rfl
theorem VR_PC_chc_sub1_eq_images : VR_PC_chc_sub1 = Images.VR_PC_chc_sub1 := rfl
theorem VR_PC_chc_ge_eq_images : VR_PC_chc_ge = Images.VR_PC_chc_ge := rfl
theorem VR_PC_chc_ok_eq_images : VR_PC_chc_ok = Images.VR_PC_chc_ok := rfl
theorem VR_PC_chc_fail_eq_images : VR_PC_chc_fail = Images.VR_PC_chc_fail := rfl
theorem VR_PC_wots_build_dp_eq_images : VR_PC_wots_build_dp = Images.VR_PC_wots_build_dp := rfl
theorem VR_PC_wbd_g1_eq_images : VR_PC_wbd_g1 = Images.VR_PC_wbd_g1 := rfl
theorem VR_PC_wbd_init_eq_images : VR_PC_wbd_init = Images.VR_PC_wbd_init := rfl
theorem VR_PC_wbd_r1_eq_images : VR_PC_wbd_r1 = Images.VR_PC_wbd_r1 := rfl
theorem VR_PC_wbd_row_eq_images : VR_PC_wbd_row = Images.VR_PC_wbd_row := rfl
theorem VR_PC_wbd_lim_ok_eq_images : VR_PC_wbd_lim_ok = Images.VR_PC_wbd_lim_ok := rfl
theorem VR_PC_wbd_cell_eq_images : VR_PC_wbd_cell = Images.VR_PC_wbd_cell := rfl
theorem VR_PC_wbd_pref_eq_images : VR_PC_wbd_pref = Images.VR_PC_wbd_pref := rfl
theorem VR_PC_wbd_pno1_eq_images : VR_PC_wbd_pno1 = Images.VR_PC_wbd_pno1 := rfl
theorem VR_PC_divmod128_64_eq_images : VR_PC_divmod128_64 = Images.VR_PC_divmod128_64 := rfl
theorem VR_PC_dm128_loop_eq_images : VR_PC_dm128_loop = Images.VR_PC_dm128_loop := rfl
theorem VR_PC_dm128_no_eq_images : VR_PC_dm128_no = Images.VR_PC_dm128_no := rfl
theorem VR_PC_unrank_half0_eq_images : VR_PC_unrank_half0 = Images.VR_PC_unrank_half0 := rfl
theorem VR_PC_uh0_pos_eq_images : VR_PC_uh0_pos = Images.VR_PC_uh0_pos := rfl
theorem VR_PC_uh0_d_eq_images : VR_PC_uh0_d = Images.VR_PC_uh0_d := rfl
theorem VR_PC_uh0_skip_eq_images : VR_PC_uh0_skip = Images.VR_PC_uh0_skip := rfl
theorem VR_PC_uh0_pick_eq_images : VR_PC_uh0_pick = Images.VR_PC_uh0_pick := rfl
theorem VR_PC_uh0_done_eq_images : VR_PC_uh0_done = Images.VR_PC_uh0_done := rfl
theorem VR_PC_unrank_half1_eq_images : VR_PC_unrank_half1 = Images.VR_PC_unrank_half1 := rfl
theorem VR_PC_uh1_sh_eq_images : VR_PC_uh1_sh = Images.VR_PC_uh1_sh := rfl
theorem VR_PC_uh1_ins_eq_images : VR_PC_uh1_ins = Images.VR_PC_uh1_ins := rfl
theorem VR_PC_wots_unrank_eq_images : VR_PC_wots_unrank = Images.VR_PC_wots_unrank := rfl
theorem VR_PC_wu_g1_eq_images : VR_PC_wu_g1 = Images.VR_PC_wu_g1 := rfl
theorem VR_PC_wu_sym_eq_images : VR_PC_wu_sym = Images.VR_PC_wu_sym := rfl
theorem VR_PC_wu_mk_back_eq_images : VR_PC_wu_mk_back = Images.VR_PC_wu_mk_back := rfl
theorem VR_PC_wu_bs_eq_images : VR_PC_wu_bs = Images.VR_PC_wu_bs := rfl
theorem VR_PC_wu_bs_loop_eq_images : VR_PC_wu_bs_loop = Images.VR_PC_wu_bs_loop := rfl
theorem VR_PC_wu_bs_lo_eq_images : VR_PC_wu_bs_lo = Images.VR_PC_wu_bs_lo := rfl
theorem VR_PC_wu_bs_hi_eq_images : VR_PC_wu_bs_hi = Images.VR_PC_wu_bs_hi := rfl
theorem VR_PC_wu_bs_done_eq_images : VR_PC_wu_bs_done = Images.VR_PC_wu_bs_done := rfl
theorem VR_PC_wu_fix_back_eq_images : VR_PC_wu_fix_back = Images.VR_PC_wu_fix_back := rfl
theorem VR_PC_wu_have_sa_eq_images : VR_PC_wu_have_sa = Images.VR_PC_wu_have_sa := rfl
theorem VR_PC_wu_c1_eq_images : VR_PC_wu_c1 = Images.VR_PC_wu_c1 := rfl
theorem VR_PC_wu_c0_eq_images : VR_PC_wu_c0 = Images.VR_PC_wu_c0 := rfl
theorem VR_PC_wu_c00_eq_images : VR_PC_wu_c00 = Images.VR_PC_wu_c00 := rfl
theorem VR_PC_wu_ret_eq_images : VR_PC_wu_ret = Images.VR_PC_wu_ret := rfl
theorem VR_PC_run_chain_eq_images : VR_PC_run_chain = Images.VR_PC_run_chain := rfl
theorem VR_PC_rc_loop_eq_images : VR_PC_rc_loop = Images.VR_PC_rc_loop := rfl
theorem VR_PC_rc_red_eq_images : VR_PC_rc_red = Images.VR_PC_rc_red := rfl
theorem VR_PC_rc_done_eq_images : VR_PC_rc_done = Images.VR_PC_rc_done := rfl
theorem VR_PC_hout_red_eq_images : VR_PC_hout_red = Images.VR_PC_hout_red := rfl
theorem VR_PC_write_sig_node_eq_images : VR_PC_write_sig_node = Images.VR_PC_write_sig_node := rfl
theorem VR_PC_read_sig_node_eq_images : VR_PC_read_sig_node = Images.VR_PC_read_sig_node := rfl
theorem VR_PC_ht_ver_tree_eq_images : VR_PC_ht_ver_tree = Images.VR_PC_ht_ver_tree := rfl
theorem VR_PC_hvt_chain_loop_eq_images : VR_PC_hvt_chain_loop = Images.VR_PC_hvt_chain_loop := rfl
theorem VR_PC_hvt_ci_done_eq_images : VR_PC_hvt_ci_done = Images.VR_PC_hvt_ci_done := rfl
theorem VR_PC_hvt_cp_eq_images : VR_PC_hvt_cp = Images.VR_PC_hvt_cp := rfl
theorem VR_PC_hvt_zp_eq_images : VR_PC_hvt_zp = Images.VR_PC_hvt_zp := rfl
theorem VR_PC_hvt_zp_done_eq_images : VR_PC_hvt_zp_done = Images.VR_PC_hvt_zp_done := rfl
theorem VR_PC_hvt_auth_loop_eq_images : VR_PC_hvt_auth_loop = Images.VR_PC_hvt_auth_loop := rfl
theorem VR_PC_hvt_go_eq_images : VR_PC_hvt_go = Images.VR_PC_hvt_go := rfl
theorem VR_PC_hvt_cur_right_eq_images : VR_PC_hvt_cur_right = Images.VR_PC_hvt_cur_right := rfl
theorem VR_PC_hvt_hdr_eq_images : VR_PC_hvt_hdr = Images.VR_PC_hvt_hdr := rfl
theorem VR_PC_hvt_done_eq_images : VR_PC_hvt_done = Images.VR_PC_hvt_done := rfl
theorem VR_PC_store_child_eq_images : VR_PC_store_child = Images.VR_PC_store_child := rfl
theorem VR_PC_sc_right_eq_images : VR_PC_sc_right = Images.VR_PC_sc_right := rfl
theorem VR_PC_get_bits_eq_images : VR_PC_get_bits = Images.VR_PC_get_bits := rfl
theorem VR_PC_divmod_limbs_eq_images : VR_PC_divmod_limbs = Images.VR_PC_divmod_limbs := rfl
theorem VR_PC_dml_loop_eq_images : VR_PC_dml_loop = Images.VR_PC_dml_loop := rfl
theorem VR_PC_check_zero_limbs_eq_images : VR_PC_check_zero_limbs = Images.VR_PC_check_zero_limbs := rfl
theorem VR_PC_czl_loop_eq_images : VR_PC_czl_loop = Images.VR_PC_czl_loop := rfl
theorem VR_PC_unpack_66_5_stage_eq_images : VR_PC_unpack_66_5_stage = Images.VR_PC_unpack_66_5_stage := rfl
theorem VR_PC_u66_ch_eq_images : VR_PC_u66_ch = Images.VR_PC_u66_ch := rfl
theorem VR_PC_u66_sp_eq_images : VR_PC_u66_sp = Images.VR_PC_u66_sp := rfl
theorem VR_PC_unpack_sig_eq_images : VR_PC_unpack_sig = Images.VR_PC_unpack_sig := rfl
theorem VR_PC_us_lcp_eq_images : VR_PC_us_lcp = Images.VR_PC_us_lcp := rfl
theorem VR_PC_us_ctr_eq_images : VR_PC_us_ctr = Images.VR_PC_us_ctr := rfl
theorem VR_PC_us_chunk0_eq_images : VR_PC_us_chunk0 = Images.VR_PC_us_chunk0 := rfl
theorem VR_PC_us_split0_eq_images : VR_PC_us_split0 = Images.VR_PC_us_split0 := rfl
theorem VR_PC_us_sp3_eq_images : VR_PC_us_sp3 = Images.VR_PC_us_sp3 := rfl
theorem VR_PC_us_walk_eq_images : VR_PC_us_walk = Images.VR_PC_us_walk := rfl
theorem VR_PC_us_c0_eq_images : VR_PC_us_c0 = Images.VR_PC_us_c0 := rfl
theorem VR_PC_us_c1_eq_images : VR_PC_us_c1 = Images.VR_PC_us_c1 := rfl
theorem VR_PC_us_c2_eq_images : VR_PC_us_c2 = Images.VR_PC_us_c2 := rfl
theorem VR_PC_us_c3_eq_images : VR_PC_us_c3 = Images.VR_PC_us_c3 := rfl
theorem VR_PC_us_c38_eq_images : VR_PC_us_c38 = Images.VR_PC_us_c38 := rfl
theorem VR_PC_us_carry_eq_images : VR_PC_us_carry = Images.VR_PC_us_carry := rfl
theorem VR_PC_us_r_eq_images : VR_PC_us_r = Images.VR_PC_us_r := rfl
theorem VR_PC_us_put_eq_images : VR_PC_us_put = Images.VR_PC_us_put := rfl
theorem VR_PC_us_fail_eq_images : VR_PC_us_fail = Images.VR_PC_us_fail := rfl
theorem VR_PC_us_ret_eq_images : VR_PC_us_ret = Images.VR_PC_us_ret := rfl
theorem VR_PC_gamma_select_body_eq_images : VR_PC_gamma_select_body = Images.VR_PC_gamma_select_body := rfl
theorem VR_PC_gs_gap_eq_images : VR_PC_gs_gap = Images.VR_PC_gs_gap := rfl
theorem VR_PC_gs_bit_eq_images : VR_PC_gs_bit = Images.VR_PC_gs_bit := rfl
theorem VR_PC_gs_nz_eq_images : VR_PC_gs_nz = Images.VR_PC_gs_nz := rfl
theorem VR_PC_gs_ret_eq_images : VR_PC_gs_ret = Images.VR_PC_gs_ret := rfl

end ShrincsGolfCandidate.Bgs4.Machine.AutoLayout
