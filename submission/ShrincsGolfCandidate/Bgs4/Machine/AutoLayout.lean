import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.Rv

/-!
# Auto-generated RV64IM layout (`W9A-2892` Path 1B)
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

/-! ## `signImage`: 1664 words (6656 B) -/

def SG_WORDS : Nat := 1664
set_option maxRecDepth 100000 in
theorem SG_WORDS_eq : signCode.length = SG_WORDS := by decide

def SG_PC_sign_hmsg_setup : BitVec 64 := 0x1074#64
def SG_PC_sign_hmsg_loop : BitVec 64 := 0x10a4#64
def SG_PC_sign_hmsg_next : BitVec 64 := 0x10d0#64
def SG_PC_sign_fail : BitVec 64 := 0x10ec#64
def SG_PC_sign_reject : BitVec 64 := 0x10f8#64
def SG_PC_sign_hmsg_ok : BitVec 64 := 0x1118#64
def SG_PC_sign_bgs_layer : BitVec 64 := 0x116c#64
def SG_PC_sbl_top : BitVec 64 := 0x11a4#64
def SG_PC_sbl_lf : BitVec 64 := 0x11b0#64
def SG_PC_sign_bgs_tau : BitVec 64 := 0x11c4#64
def SG_PC_sbt_go : BitVec 64 := 0x11d8#64
def SG_PC_sbl_set_cur : BitVec 64 := 0x1210#64
def SG_PC_sbl_next : BitVec 64 := 0x1214#64
def SG_PC_sign_u_level : BitVec 64 := 0x122c#64
def SG_PC_sign_u_pair : BitVec 64 := 0x125c#64
def SG_PC_sign_u_merged : BitVec 64 := 0x1308#64
def SG_PC_sign_ht_loop : BitVec 64 := 0x1340#64
def SG_PC_sign_hwots_loop : BitVec 64 := 0x1400#64
def SG_PC_sign_hwots_next : BitVec 64 := 0x1430#64
def SG_PC_sign_hwots_ok : BitVec 64 := 0x143c#64
def SG_PC_init_tables : BitVec 64 := 0x1494#64
def SG_PC_bgs_build_dp : BitVec 64 := 0x15c4#64
def SG_PC_bdp_m : BitVec 64 := 0x15e4#64
def SG_PC_bdp_s : BitVec 64 := 0x15f4#64
def SG_PC_bdp_d : BitVec 64 := 0x15fc#64
def SG_PC_bdp_d_end : BitVec 64 := 0x1628#64
def SG_PC_bgs_unrank : BitVec 64 := 0x1650#64
def SG_PC_bu_j : BitVec 64 := 0x1660#64
def SG_PC_bu_d : BitVec 64 := 0x1664#64
def SG_PC_bu_found : BitVec 64 := 0x1694#64
def SG_PC_bgs_check_hmsg : BitVec 64 := 0x16b0#64
def SG_PC_bch_fail : BitVec 64 := 0x171c#64
def SG_PC_bgs_extract_ranks : BitVec 64 := 0x1724#64
def SG_PC_ber_l0 : BitVec 64 := 0x173c#64
def SG_PC_ber_l1 : BitVec 64 := 0x1760#64
def SG_PC_ber_m : BitVec 64 := 0x1784#64
def SG_PC_decode_wots : BitVec 64 := 0x17ac#64
def SG_PC_dw_lim_ok : BitVec 64 := 0x17fc#64
def SG_PC_dw_red : BitVec 64 := 0x1820#64
def SG_PC_dw_red_done : BitVec 64 := 0x1858#64
def SG_PC_dw_loop0 : BitVec 64 := 0x1898#64
def SG_PC_dw_n0 : BitVec 64 := 0x18b4#64
def SG_PC_dw_loop1 : BitVec 64 := 0x18c0#64
def SG_PC_dw_n1 : BitVec 64 := 0x18dc#64
def SG_PC_dw_nlast : BitVec 64 := 0x1908#64
def SG_PC_dw_fail : BitVec 64 := 0x1920#64
def SG_PC_run_chain : BitVec 64 := 0x1928#64
def SG_PC_rc_loop : BitVec 64 := 0x195c#64
def SG_PC_rc_red : BitVec 64 := 0x19a0#64
def SG_PC_rc_done : BitVec 64 := 0x19c4#64
def SG_PC_hout_red : BitVec 64 := 0x19c8#64
def SG_PC_write_sig_node : BitVec 64 := 0x1a04#64
def SG_PC_read_sig_node : BitVec 64 := 0x1a20#64
def SG_PC_bgs_edge_guard : BitVec 64 := 0x1a3c#64
def SG_PC_beg_full : BitVec 64 := 0x1aa4#64
def SG_PC_bgs_build_owner : BitVec 64 := 0x1ab8#64
def SG_PC_bbo_leaf_loop : BitVec 64 := 0x1ae0#64
def SG_PC_bbo_odd : BitVec 64 := 0x1b60#64
def SG_PC_bbo_seed_ok : BitVec 64 := 0x1b6c#64
def SG_PC_bbo_lg_go : BitVec 64 := 0x1ba4#64
def SG_PC_bbo_lf_done : BitVec 64 := 0x1c24#64
def SG_PC_bbo_climb : BitVec 64 := 0x1c2c#64
def SG_PC_bbo_no_st : BitVec 64 := 0x1c58#64
def SG_PC_bbo_gl_go : BitVec 64 := 0x1cb4#64
def SG_PC_bbo_gr_go : BitVec 64 := 0x1d18#64
def SG_PC_bbo_push : BitVec 64 := 0x1db0#64
def SG_PC_ht_build_tree : BitVec 64 := 0x1df4#64
def SG_PC_hbt_leaf_loop : BitVec 64 := 0x1e1c#64
def SG_PC_hbt_chain_loop : BitVec 64 := 0x1e3c#64
def SG_PC_hbt_odd : BitVec 64 := 0x1ed4#64
def SG_PC_hbt_seed_ok : BitVec 64 := 0x1ee4#64
def SG_PC_hbt_ci_done : BitVec 64 := 0x1f40#64
def SG_PC_hbt_full_chain : BitVec 64 := 0x1f70#64
def SG_PC_hbt_chain_done : BitVec 64 := 0x1f7c#64
def SG_PC_hbt_wl : BitVec 64 := 0x1fb0#64
def SG_PC_hbt_cp : BitVec 64 := 0x1fe8#64
def SG_PC_hbt_zp : BitVec 64 := 0x2014#64
def SG_PC_hbt_zp_done : BitVec 64 := 0x2020#64
def SG_PC_hbt_zero_leaf : BitVec 64 := 0x2040#64
def SG_PC_hbt_leaf_ready : BitVec 64 := 0x204c#64
def SG_PC_hbt_climb : BitVec 64 := 0x2054#64
def SG_PC_hbt_no_auth : BitVec 64 := 0x2070#64
def SG_PC_hbt_merge : BitVec 64 := 0x209c#64
def SG_PC_hbt_mhash : BitVec 64 := 0x20f0#64
def SG_PC_hbt_mh_go : BitVec 64 := 0x2118#64
def SG_PC_hbt_next_leaf : BitVec 64 := 0x2190#64
def SG_PC_hbt_tree_done : BitVec 64 := 0x2198#64
def SG_PC_muladd_limbs : BitVec 64 := 0x21b4#64
def SG_PC_mal_loop : BitVec 64 := 0x21c0#64
def SG_PC_put_bits : BitVec 64 := 0x21e4#64
def SG_PC_pack_sig : BitVec 64 := 0x2228#64
def SG_PC_ps_hor : BitVec 64 := 0x2234#64
def SG_PC_ps_hor_next : BitVec 64 := 0x229c#64
def SG_PC_ps_sq : BitVec 64 := 0x22a8#64
def SG_PC_ps_sq_ma : BitVec 64 := 0x22e0#64
def SG_PC_ps_ctr : BitVec 64 := 0x22f0#64
def SG_PC_ps_lcp : BitVec 64 := 0x2330#64
def SG_PC_ps_walk : BitVec 64 := 0x2354#64
def SG_PC_ps_r : BitVec 64 := 0x23a8#64
def SG_PC_ps_c45 : BitVec 64 := 0x23b0#64
def SG_PC_ps_c44 : BitVec 64 := 0x23b8#64
def SG_PC_ps_lo1 : BitVec 64 := 0x23bc#64
def SG_PC_memo_hmsg : BitVec 64 := 0x23e8#64
def SG_PC_mh_skip : BitVec 64 := 0x2448#64
def SG_PC_mh_ret : BitVec 64 := 0x244c#64
def SG_PC_memo_reject : BitVec 64 := 0x2454#64
def SG_PC_mr_set : BitVec 64 := 0x2468#64
def SG_PC_mr_done : BitVec 64 := 0x2488#64
def SG_PC_rej_cap : BitVec 64 := 0x248c#64
def SG_PC_rc_inc : BitVec 64 := 0x24a0#64
def SG_PC_hbt_pad_leaf : BitVec 64 := 0x24ac#64
def SG_PC_hpl_zero : BitVec 64 := 0x253c#64
def SG_PC_ht_build_one_leaf : BitVec 64 := 0x2550#64
def SG_PC_hbol_chain_loop : BitVec 64 := 0x256c#64
def SG_PC_hbol_odd : BitVec 64 := 0x2604#64
def SG_PC_hbol_seed_ok : BitVec 64 := 0x2614#64
def SG_PC_hbol_cp : BitVec 64 := 0x269c#64
def SG_PC_hbol_zp : BitVec 64 := 0x26c8#64
def SG_PC_hbol_zp_done : BitVec 64 := 0x26d4#64

def SG_IDX_start : Nat := 0
def SG_LEN_start : Nat := 293
def SG_PC_start : BitVec 64 := 0x1000#64
def SG_CODE_start : List (BitVec 32) := (signCode.drop 0).take 293
set_option maxRecDepth 100000 in
theorem codeAt_SG_start : CodeAt signImage SG_PC_start SG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_start.toNat - 0x1000) / 4)).take SG_CODE_start.length = SG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_init_tables : Nat := 293
def SG_LEN_init_tables : Nat := 76
def SG_CODE_init_tables : List (BitVec 32) := (signCode.drop 293).take 76
set_option maxRecDepth 100000 in
theorem codeAt_SG_init_tables : CodeAt signImage SG_PC_init_tables SG_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_init_tables.toNat - 0x1000) / 4)).take SG_CODE_init_tables.length = SG_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_dp : Nat := 369
def SG_LEN_bgs_build_dp : Nat := 35
/-- The DP initializer words used by the verifier refinement. -/
def SG_CODE_bgs_build_dp : List (BitVec 32) := [
  0x000012b7#32, 0x40028293#32, 0x20000313#32, 0xff830313#32, 0x006283b3#32, 0x0003b023#32,
  0xfe031ae3#32, 0x00100313#32, 0x00629023#32, 0x00100313#32, 0x00700513#32, 0x01100593#32,
  0x000016b7#32, 0x32068693#32, 0x406503b3#32, 0x007683b3#32, 0x0003c603#32, 0x00000393#32,
  0x00000e13#32, 0x00000e93#32, 0xfff30f13#32, 0x006f1f13#32, 0x41d38fb3#32, 0x001f9f93#32,
  0x01ff0f33#32, 0x01e28f33#32, 0x000f5f03#32, 0x01ee0e33#32, 0x001e8e93#32, 0x01d64463#32,
  0xfdd3dce3#32, 0x00631f13#32, 0x00139f93#32, 0x01ff0f33#32, 0x01e28f33#32, 0x01cf1023#32,
  0x00138393#32, 0xfab3cae3#32, 0x00130313#32, 0xf8655ee3#32, 0x00008067#32
]
def SG_CODE_bgs_build_dp_compact : List (BitVec 32) := (signCode.drop 369).take 35
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_dp : CodeAt signImage SG_PC_bgs_build_dp SG_CODE_bgs_build_dp_compact :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_dp.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_dp_compact.length = SG_CODE_bgs_build_dp_compact
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_unrank : Nat := 404
def SG_LEN_bgs_unrank : Nat := 24
/-- The unrank words used by the verifier refinement. -/
def SG_CODE_bgs_unrank : List (BitVec 32) := [
  0x000012b7#32, 0x40028293#32, 0x00001337#32, 0x30030313#32, 0x000016b7#32, 0x32068693#32,
  0x01000393#32, 0x00000e13#32, 0x00600593#32, 0x01c68eb3#32, 0x000ec603#32, 0x00000e93#32,
  0x00600f13#32, 0x41cf0f33#32, 0x006f1f13#32, 0x41d38fb3#32, 0x001f9f93#32, 0x01ff0f33#32,
  0x01e28f33#32, 0x000f5f03#32, 0x01e56863#32, 0x41e50533#32, 0x001e8e93#32, 0xfd5ff06f#32,
  0x01c30f33#32, 0x01df0023#32, 0x41d383b3#32, 0x001e0e13#32, 0xfabe4ae3#32, 0x00730323#32,
  0x00008067#32
]
def SG_CODE_bgs_unrank_compact : List (BitVec 32) := (signCode.drop 404).take 24
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_unrank : CodeAt signImage SG_PC_bgs_unrank SG_CODE_bgs_unrank_compact :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_unrank.toNat - 0x1000) / 4)).take SG_CODE_bgs_unrank_compact.length = SG_CODE_bgs_unrank_compact
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_check_hmsg : Nat := 428
def SG_LEN_bgs_check_hmsg : Nat := 29
/-- The gate words used by the verifier refinement. -/
def SG_CODE_bgs_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x24028293#32, 0x0002b303#32, 0x02531313#32, 0x02535313#32, 0x0082b383#32,
  0x0333d393#32, 0x01b39393#32, 0x00736333#32, 0x00eba3b7#32, 0xfaa38393#32, 0x06737e63#32,
  0x0002b303#32, 0x03735313#32, 0x1a000393#32, 0x06737663#32, 0x0102b303#32, 0x0ff00393#32,
  0x00b39393#32, 0x7fe38393#32, 0x00b39393#32, 0x5ed38393#32, 0x00b39393#32, 0x2ec38393#32,
  0x00b39393#32, 0x74338393#32, 0x00c39393#32, 0x02737e63#32, 0x0182b303#32, 0x0ff00393#32,
  0x00b39393#32, 0x7fe38393#32, 0x00b39393#32, 0x5ed38393#32, 0x00b39393#32, 0x2ec38393#32,
  0x00b39393#32, 0x74338393#32, 0x00c39393#32, 0x00737663#32, 0x00100513#32, 0x00008067#32,
  0x00000513#32, 0x00008067#32
]
def SG_CODE_bgs_check_hmsg_compact : List (BitVec 32) := (signCode.drop 428).take 33
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_check_hmsg : CodeAt signImage SG_PC_bgs_check_hmsg SG_CODE_bgs_check_hmsg_compact :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take SG_CODE_bgs_check_hmsg_compact.length = SG_CODE_bgs_check_hmsg_compact
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_extract_ranks : Nat := 457
def SG_LEN_bgs_extract_ranks : Nat := 34
def SG_CODE_bgs_extract_ranks : List (BitVec 32) := (signCode.drop 457).take 34
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_extract_ranks : CodeAt signImage SG_PC_bgs_extract_ranks SG_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take SG_CODE_bgs_extract_ranks.length = SG_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_decode_wots : Nat := 491
def SG_LEN_decode_wots : Nat := 95
def SG_CODE_decode_wots : List (BitVec 32) := (signCode.drop 491).take 95
set_option maxRecDepth 100000 in
theorem codeAt_SG_decode_wots : CodeAt signImage SG_PC_decode_wots SG_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_decode_wots.toNat - 0x1000) / 4)).take SG_CODE_decode_wots.length = SG_CODE_decode_wots
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_run_chain : Nat := 586
def SG_LEN_run_chain : Nat := 40
def SG_CODE_run_chain : List (BitVec 32) := (signCode.drop 586).take 40
set_option maxRecDepth 100000 in
theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain SG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_run_chain.toNat - 0x1000) / 4)).take SG_CODE_run_chain.length = SG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hout_red : Nat := 626
def SG_LEN_hout_red : Nat := 15
def SG_CODE_hout_red : List (BitVec 32) := (signCode.drop 626).take 15
set_option maxRecDepth 100000 in
theorem codeAt_SG_hout_red : CodeAt signImage SG_PC_hout_red SG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hout_red.toNat - 0x1000) / 4)).take SG_CODE_hout_red.length = SG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_write_sig_node : Nat := 641
def SG_LEN_write_sig_node : Nat := 7
def SG_CODE_write_sig_node : List (BitVec 32) := (signCode.drop 641).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_write_sig_node : CodeAt signImage SG_PC_write_sig_node SG_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_write_sig_node.toNat - 0x1000) / 4)).take SG_CODE_write_sig_node.length = SG_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_read_sig_node : Nat := 648
def SG_LEN_read_sig_node : Nat := 7
def SG_CODE_read_sig_node : List (BitVec 32) := (signCode.drop 648).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_read_sig_node : CodeAt signImage SG_PC_read_sig_node SG_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_read_sig_node.toNat - 0x1000) / 4)).take SG_CODE_read_sig_node.length = SG_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_edge_guard : Nat := 655
def SG_LEN_bgs_edge_guard : Nat := 31
def SG_CODE_bgs_edge_guard : List (BitVec 32) := (signCode.drop 655).take 31
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_edge_guard : CodeAt signImage SG_PC_bgs_edge_guard SG_CODE_bgs_edge_guard :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_edge_guard.toNat - 0x1000) / 4)).take SG_CODE_bgs_edge_guard.length = SG_CODE_bgs_edge_guard
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_owner : Nat := 686
def SG_LEN_bgs_build_owner : Nat := 207
def SG_CODE_bgs_build_owner : List (BitVec 32) := (signCode.drop 686).take 207
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_owner : CodeAt signImage SG_PC_bgs_build_owner SG_CODE_bgs_build_owner :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_owner.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_owner.length = SG_CODE_bgs_build_owner
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_tree : Nat := 893
def SG_LEN_ht_build_tree : Nat := 240
def SG_CODE_ht_build_tree : List (BitVec 32) := (signCode.drop 893).take 240
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_build_tree : CodeAt signImage SG_PC_ht_build_tree SG_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_tree.toNat - 0x1000) / 4)).take SG_CODE_ht_build_tree.length = SG_CODE_ht_build_tree
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_muladd_limbs : Nat := 1133
def SG_LEN_muladd_limbs : Nat := 12
def SG_CODE_muladd_limbs : List (BitVec 32) := (signCode.drop 1133).take 12
set_option maxRecDepth 100000 in
theorem codeAt_SG_muladd_limbs : CodeAt signImage SG_PC_muladd_limbs SG_CODE_muladd_limbs :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_muladd_limbs.toNat - 0x1000) / 4)).take SG_CODE_muladd_limbs.length = SG_CODE_muladd_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_put_bits : Nat := 1145
def SG_LEN_put_bits : Nat := 17
def SG_CODE_put_bits : List (BitVec 32) := (signCode.drop 1145).take 17
set_option maxRecDepth 100000 in
theorem codeAt_SG_put_bits : CodeAt signImage SG_PC_put_bits SG_CODE_put_bits :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_put_bits.toNat - 0x1000) / 4)).take SG_CODE_put_bits.length = SG_CODE_put_bits
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_pack_sig : Nat := 1162
def SG_LEN_pack_sig : Nat := 112
def SG_CODE_pack_sig : List (BitVec 32) := (signCode.drop 1162).take 112
set_option maxRecDepth 100000 in
theorem codeAt_SG_pack_sig : CodeAt signImage SG_PC_pack_sig SG_CODE_pack_sig :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_pack_sig.toNat - 0x1000) / 4)).take SG_CODE_pack_sig.length = SG_CODE_pack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_memo_hmsg : Nat := 1274
def SG_LEN_memo_hmsg : Nat := 49
def SG_CODE_memo_hmsg : List (BitVec 32) := (signCode.drop 1274).take 49
set_option maxRecDepth 100000 in
theorem codeAt_SG_memo_hmsg : CodeAt signImage SG_PC_memo_hmsg SG_CODE_memo_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_memo_hmsg.toNat - 0x1000) / 4)).take SG_CODE_memo_hmsg.length = SG_CODE_memo_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hbt_pad_leaf : Nat := 1323
def SG_LEN_hbt_pad_leaf : Nat := 41
def SG_CODE_hbt_pad_leaf : List (BitVec 32) := (signCode.drop 1323).take 41
set_option maxRecDepth 100000 in
theorem codeAt_SG_hbt_pad_leaf : CodeAt signImage SG_PC_hbt_pad_leaf SG_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take SG_CODE_hbt_pad_leaf.length = SG_CODE_hbt_pad_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_one_leaf : Nat := 1364
def SG_LEN_ht_build_one_leaf : Nat := 109
def SG_CODE_ht_build_one_leaf : List (BitVec 32) := (signCode.drop 1364).take 109
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_build_one_leaf : CodeAt signImage SG_PC_ht_build_one_leaf SG_CODE_ht_build_one_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_one_leaf.toNat - 0x1000) / 4)).take SG_CODE_ht_build_one_leaf.length = SG_CODE_ht_build_one_leaf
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
theorem SG_PC_sign_hwots_loop_eq_images : SG_PC_sign_hwots_loop = Images.SG_PC_sign_hwots_loop := rfl
theorem SG_PC_sign_hwots_next_eq_images : SG_PC_sign_hwots_next = Images.SG_PC_sign_hwots_next := rfl
theorem SG_PC_sign_hwots_ok_eq_images : SG_PC_sign_hwots_ok = Images.SG_PC_sign_hwots_ok := rfl
theorem SG_PC_init_tables_eq_images : SG_PC_init_tables = Images.SG_PC_init_tables := rfl
theorem SG_PC_bgs_build_dp_eq_images : SG_PC_bgs_build_dp = Images.SG_PC_bgs_build_dp := rfl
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
theorem SG_PC_decode_wots_eq_images : SG_PC_decode_wots = Images.SG_PC_decode_wots := rfl
theorem SG_PC_dw_lim_ok_eq_images : SG_PC_dw_lim_ok = Images.SG_PC_dw_lim_ok := rfl
theorem SG_PC_dw_red_eq_images : SG_PC_dw_red = Images.SG_PC_dw_red := rfl
theorem SG_PC_dw_red_done_eq_images : SG_PC_dw_red_done = Images.SG_PC_dw_red_done := rfl
theorem SG_PC_dw_loop0_eq_images : SG_PC_dw_loop0 = Images.SG_PC_dw_loop0 := rfl
theorem SG_PC_dw_n0_eq_images : SG_PC_dw_n0 = Images.SG_PC_dw_n0 := rfl
theorem SG_PC_dw_loop1_eq_images : SG_PC_dw_loop1 = Images.SG_PC_dw_loop1 := rfl
theorem SG_PC_dw_n1_eq_images : SG_PC_dw_n1 = Images.SG_PC_dw_n1 := rfl
theorem SG_PC_dw_nlast_eq_images : SG_PC_dw_nlast = Images.SG_PC_dw_nlast := rfl
theorem SG_PC_dw_fail_eq_images : SG_PC_dw_fail = Images.SG_PC_dw_fail := rfl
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
theorem SG_PC_hbt_merge_eq_images : SG_PC_hbt_merge = Images.SG_PC_hbt_merge := rfl
theorem SG_PC_hbt_mhash_eq_images : SG_PC_hbt_mhash = Images.SG_PC_hbt_mhash := rfl
theorem SG_PC_hbt_mh_go_eq_images : SG_PC_hbt_mh_go = Images.SG_PC_hbt_mh_go := rfl
theorem SG_PC_hbt_next_leaf_eq_images : SG_PC_hbt_next_leaf = Images.SG_PC_hbt_next_leaf := rfl
theorem SG_PC_hbt_tree_done_eq_images : SG_PC_hbt_tree_done = Images.SG_PC_hbt_tree_done := rfl
theorem SG_PC_muladd_limbs_eq_images : SG_PC_muladd_limbs = Images.SG_PC_muladd_limbs := rfl
theorem SG_PC_mal_loop_eq_images : SG_PC_mal_loop = Images.SG_PC_mal_loop := rfl
theorem SG_PC_put_bits_eq_images : SG_PC_put_bits = Images.SG_PC_put_bits := rfl
theorem SG_PC_pack_sig_eq_images : SG_PC_pack_sig = Images.SG_PC_pack_sig := rfl
theorem SG_PC_ps_hor_eq_images : SG_PC_ps_hor = Images.SG_PC_ps_hor := rfl
theorem SG_PC_ps_hor_next_eq_images : SG_PC_ps_hor_next = Images.SG_PC_ps_hor_next := rfl
theorem SG_PC_ps_sq_eq_images : SG_PC_ps_sq = Images.SG_PC_ps_sq := rfl
theorem SG_PC_ps_sq_ma_eq_images : SG_PC_ps_sq_ma = Images.SG_PC_ps_sq_ma := rfl
theorem SG_PC_ps_ctr_eq_images : SG_PC_ps_ctr = Images.SG_PC_ps_ctr := rfl
theorem SG_PC_ps_lcp_eq_images : SG_PC_ps_lcp = Images.SG_PC_ps_lcp := rfl
theorem SG_PC_ps_walk_eq_images : SG_PC_ps_walk = Images.SG_PC_ps_walk := rfl
theorem SG_PC_ps_r_eq_images : SG_PC_ps_r = Images.SG_PC_ps_r := rfl
theorem SG_PC_ps_c45_eq_images : SG_PC_ps_c45 = Images.SG_PC_ps_c45 := rfl
theorem SG_PC_ps_c44_eq_images : SG_PC_ps_c44 = Images.SG_PC_ps_c44 := rfl
theorem SG_PC_ps_lo1_eq_images : SG_PC_ps_lo1 = Images.SG_PC_ps_lo1 := rfl
theorem SG_PC_memo_hmsg_eq_images : SG_PC_memo_hmsg = Images.SG_PC_memo_hmsg := rfl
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

def SG_PC_gx : BitVec 64 := 0x2750#64
def SG_PC_groot : BitVec 64 := 0x2790#64
def SG_PC_gcopy : BitVec 64 := 0x27b4#64
def SG_PC_gcopy_loop : BitVec 64 := 0x27c4#64
def SG_PC_gskip : BitVec 64 := 0x2968#64
def SG_PC_gpack : BitVec 64 := 0x2828#64
def SG_PC_ttab : BitVec 64 := 0x2854#64
def SG_PC_gleaft : BitVec 64 := 0x2968#64

def SG_PC_hwots_none : BitVec 64 := 0x2990#64
def SG_PC_hwots_wrong : BitVec 64 := 0x29b8#64
def SG_PC_hwots_loop_jmp : BitVec 64 := 0x29d0#64
def SG_PC_hwots_fail_jmp : BitVec 64 := 0x29d4#64
def SG_PC_hwots_store : BitVec 64 := 0x29d8#64
def SG_PC_compact : BitVec 64 := 0x29e8#64

set_option maxRecDepth 100000 in
theorem codeAt_SG_stubs : CodeAt signImage SG_PC_hwots_none signStubs :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hwots_none.toNat - 0x1000) / 4)).take signStubs.length = signStubs
      from rfl) ▸ List.take_prefix _ _⟩

/-! ## `verifyImage`: 1263 words (5052 B) -/

def VR_WORDS : Nat := 1013
set_option maxRecDepth 100000 in
theorem VR_WORDS_eq : verifyCode.length = VR_WORDS := by decide

def VR_PC_ver_bgs_layer : BitVec 64 := 0x108c#64
def VR_PC_vbl_top : BitVec 64 := 0x10bc#64
def VR_PC_vbl_lf : BitVec 64 := 0x10c4#64
def VR_PC_vbl_lh_done : BitVec 64 := 0x1174#64
def VR_PC_ver_bgs_climb : BitVec 64 := 0x117c#64
def VR_PC_vbc_right : BitVec 64 := 0x122c#64
def VR_PC_vbc_hdr : BitVec 64 := 0x1244#64
def VR_PC_ver_u_loop : BitVec 64 := 0x12c4#64
def VR_PC_vu_go : BitVec 64 := 0x12ec#64
def VR_PC_vu_right : BitVec 64 := 0x1314#64
def VR_PC_vu_hdr : BitVec 64 := 0x1320#64
def VR_PC_vu_done : BitVec 64 := 0x1334#64
def VR_PC_ver_ht_loop : BitVec 64 := 0x1338#64
def VR_PC_ver_fail : BitVec 64 := 0x148c#64
def VR_PC_init_tables : BitVec 64 := 0x14a4#64
def VR_PC_bgs_build_dp : BitVec 64 := 0x15d0#64
def VR_PC_bdp_z : BitVec 64 := 0x15d8#64
def VR_PC_bdp_m : BitVec 64 := 0x15f0#64
def VR_PC_bdp_s : BitVec 64 := 0x1600#64
def VR_PC_bdp_d : BitVec 64 := 0x1608#64
def VR_PC_bdp_d_end : BitVec 64 := 0x1634#64
def VR_PC_bgs_unrank : BitVec 64 := 0x165c#64
def VR_PC_bu_j : BitVec 64 := 0x166c#64
def VR_PC_bu_d : BitVec 64 := 0x1670#64
def VR_PC_bu_found : BitVec 64 := 0x16a0#64
def VR_PC_bgs_check_hmsg : BitVec 64 := 0x16e8#64
def VR_PC_bch_fail : BitVec 64 := 0x1714#64
def VR_PC_bgs_extract_ranks : BitVec 64 := 0x173c#64
def VR_PC_ber_l0 : BitVec 64 := 0x177c#64
def VR_PC_ber_l1 : BitVec 64 := 0x177c#64
def VR_PC_ber_m : BitVec 64 := 0x1784#64
def VR_PC_decode_wots : BitVec 64 := 0x17ac#64
def VR_PC_dw_lim_ok : BitVec 64 := 0x17f0#64
def VR_PC_dw_red : BitVec 64 := 0x1814#64
def VR_PC_dw_red_done : BitVec 64 := 0x184c#64
def VR_PC_dw_loop0 : BitVec 64 := 0x188c#64
def VR_PC_dw_n0 : BitVec 64 := 0x18a8#64
def VR_PC_dw_loop1 : BitVec 64 := 0x18b4#64
def VR_PC_dw_n1 : BitVec 64 := 0x18d0#64
def VR_PC_dw_nlast : BitVec 64 := 0x18fc#64
def VR_PC_dw_fail : BitVec 64 := 0x1914#64
def VR_PC_run_chain : BitVec 64 := 0x191c#64
def VR_PC_rc_loop : BitVec 64 := 0x1954#64
def VR_PC_rc_red : BitVec 64 := 0x198c#64
def VR_PC_rc_done : BitVec 64 := 0x19b0#64
def VR_PC_hout_red : BitVec 64 := 0x19b4#64
def VR_PC_write_sig_node : BitVec 64 := 0x19e8#64
def VR_PC_read_sig_node : BitVec 64 := 0x1a04#64
def VR_PC_ht_ver_tree : BitVec 64 := 0x1a20#64
def VR_PC_hvt_chain_loop : BitVec 64 := 0x1a3c#64
def VR_PC_hvt_ci_done : BitVec 64 := 0x1a58#64
def VR_PC_hvt_cp : BitVec 64 := 0x1ae4#64
def VR_PC_hvt_zp : BitVec 64 := 0x1b0c#64
def VR_PC_hvt_zp_done : BitVec 64 := 0x1b18#64
def VR_PC_hvt_auth_loop : BitVec 64 := 0x1b38#64
def VR_PC_hvt_go : BitVec 64 := 0x1b68#64
def VR_PC_hvt_cur_right : BitVec 64 := 0x1b90#64
def VR_PC_hvt_hdr : BitVec 64 := 0x1b94#64
def VR_PC_hvt_done : BitVec 64 := 0x1b9c#64
def VR_PC_store_child : BitVec 64 := 0x1bb0#64
def VR_PC_sc_right : BitVec 64 := 0x1bd8#64
def VR_PC_get_bits : BitVec 64 := 0x1bdc#64
def VR_PC_divmod_limbs : BitVec 64 := 0x1c14#64
def VR_PC_dml_loop : BitVec 64 := 0x1c24#64
def VR_PC_unpack_sig : BitVec 64 := 0x1c50#64
def VR_PC_us_lcp : BitVec 64 := 0x1c68#64
def VR_PC_us_ctr : BitVec 64 := 0x1c88#64
def VR_PC_us_chunk0 : BitVec 64 := 0x1d08#64
def VR_PC_us_split0 : BitVec 64 := 0x1d1c#64
def VR_PC_us_chunk1 : BitVec 64 := 0x1d40#64
def VR_PC_us_split1 : BitVec 64 := 0x1d54#64
def VR_PC_us_zq : BitVec 64 := 0x1d70#64
def VR_PC_us_walk : BitVec 64 := 0x1d9c#64
def VR_PC_us_c0 : BitVec 64 := 0x1e18#64
def VR_PC_us_c1 : BitVec 64 := 0x1e24#64
def VR_PC_us_c2 : BitVec 64 := 0x1e30#64
def VR_PC_us_c3 : BitVec 64 := 0x1e3c#64
def VR_PC_us_carry : BitVec 64 := 0x1e44#64
def VR_PC_us_r : BitVec 64 := 0x1e70#64
def VR_PC_us_put : BitVec 64 := 0x1e88#64
def VR_PC_us_fail : BitVec 64 := 0x1e9c#64
def VR_PC_us_ret : BitVec 64 := 0x1ea0#64

def VR_IDX_start : Nat := 0
def VR_LEN_start : Nat := 293
def VR_PC_start : BitVec 64 := 0x1000#64
def VR_CODE_start : List (BitVec 32) := (verifyCode.drop 0).take 293
set_option maxRecDepth 100000 in
theorem codeAt_VR_start : CodeAt verifyImage VR_PC_start VR_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_start.toNat - 0x1000) / 4)).take VR_CODE_start.length = VR_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_init_tables : Nat := 297
def VR_LEN_init_tables : Nat := 75
def VR_CODE_init_tables : List (BitVec 32) := (verifyCode.drop 297).take 75
set_option maxRecDepth 100000 in
theorem codeAt_VR_init_tables : CodeAt verifyImage VR_PC_init_tables VR_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_init_tables.toNat - 0x1000) / 4)).take VR_CODE_init_tables.length = VR_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_build_dp : Nat := 372
def VR_LEN_bgs_build_dp : Nat := 35
def VR_CODE_bgs_build_dp : List (BitVec 32) := (verifyCode.drop 372).take 35
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_build_dp : CodeAt verifyImage VR_PC_bgs_build_dp VR_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_build_dp.toNat - 0x1000) / 4)).take VR_CODE_bgs_build_dp.length = VR_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_unrank : Nat := 407
def VR_LEN_bgs_unrank : Nat := 24
def VR_CODE_bgs_unrank : List (BitVec 32) := (verifyCode.drop 407).take 24
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_unrank : CodeAt verifyImage VR_PC_bgs_unrank VR_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_unrank.toNat - 0x1000) / 4)).take VR_CODE_bgs_unrank.length = VR_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_check_hmsg : Nat := 442
def VR_LEN_bgs_check_hmsg : Nat := 21
def VR_CODE_bgs_check_hmsg : List (BitVec 32) := (verifyCode.drop 442).take 21
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_check_hmsg : CodeAt verifyImage VR_PC_bgs_check_hmsg VR_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take VR_CODE_bgs_check_hmsg.length = VR_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_extract_ranks : Nat := 463
def VR_LEN_bgs_extract_ranks : Nat := 28
def VR_CODE_bgs_extract_ranks : List (BitVec 32) := (verifyCode.drop 463).take 28
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_extract_ranks : CodeAt verifyImage VR_PC_bgs_extract_ranks VR_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take VR_CODE_bgs_extract_ranks.length = VR_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_decode_wots : Nat := 491
def VR_LEN_decode_wots : Nat := 92
def VR_CODE_decode_wots : List (BitVec 32) := (verifyCode.drop 491).take 92
set_option maxRecDepth 100000 in
theorem codeAt_VR_decode_wots : CodeAt verifyImage VR_PC_decode_wots VR_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_decode_wots.toNat - 0x1000) / 4)).take VR_CODE_decode_wots.length = VR_CODE_decode_wots
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_run_chain : Nat := 583
def VR_LEN_run_chain : Nat := 38
def VR_CODE_run_chain : List (BitVec 32) := (verifyCode.drop 583).take 38
set_option maxRecDepth 100000 in
theorem codeAt_VR_run_chain : CodeAt verifyImage VR_PC_run_chain VR_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_run_chain.toNat - 0x1000) / 4)).take VR_CODE_run_chain.length = VR_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hout_red : Nat := 621
def VR_LEN_hout_red : Nat := 13
def VR_CODE_hout_red : List (BitVec 32) := (verifyCode.drop 621).take 13
set_option maxRecDepth 100000 in
theorem codeAt_VR_hout_red : CodeAt verifyImage VR_PC_hout_red VR_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hout_red.toNat - 0x1000) / 4)).take VR_CODE_hout_red.length = VR_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_write_sig_node : Nat := 634
def VR_LEN_write_sig_node : Nat := 7
def VR_CODE_write_sig_node : List (BitVec 32) := (verifyCode.drop 634).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_write_sig_node : CodeAt verifyImage VR_PC_write_sig_node VR_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_write_sig_node.toNat - 0x1000) / 4)).take VR_CODE_write_sig_node.length = VR_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_read_sig_node : Nat := 641
def VR_LEN_read_sig_node : Nat := 7
def VR_CODE_read_sig_node : List (BitVec 32) := (verifyCode.drop 641).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_read_sig_node : CodeAt verifyImage VR_PC_read_sig_node VR_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_read_sig_node.toNat - 0x1000) / 4)).take VR_CODE_read_sig_node.length = VR_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_ht_ver_tree : Nat := 648
def VR_LEN_ht_ver_tree : Nat := 100
def VR_CODE_ht_ver_tree : List (BitVec 32) := (verifyCode.drop 648).take 100
set_option maxRecDepth 100000 in
theorem codeAt_VR_ht_ver_tree : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_ht_ver_tree.toNat - 0x1000) / 4)).take VR_CODE_ht_ver_tree.length = VR_CODE_ht_ver_tree
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_store_child : Nat := 748
def VR_LEN_store_child : Nat := 11
def VR_CODE_store_child : List (BitVec 32) := (verifyCode.drop 748).take 11
set_option maxRecDepth 100000 in
theorem codeAt_VR_store_child : CodeAt verifyImage VR_PC_store_child VR_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_store_child.toNat - 0x1000) / 4)).take VR_CODE_store_child.length = VR_CODE_store_child
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_get_bits : Nat := 759
def VR_LEN_get_bits : Nat := 14
def VR_CODE_get_bits : List (BitVec 32) := (verifyCode.drop 759).take 14
set_option maxRecDepth 100000 in
theorem codeAt_VR_get_bits : CodeAt verifyImage VR_PC_get_bits VR_CODE_get_bits :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_get_bits.toNat - 0x1000) / 4)).take VR_CODE_get_bits.length = VR_CODE_get_bits
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod_limbs : Nat := 773
def VR_LEN_divmod_limbs : Nat := 15
def VR_CODE_divmod_limbs : List (BitVec 32) := (verifyCode.drop 773).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod_limbs : CodeAt verifyImage VR_PC_divmod_limbs VR_CODE_divmod_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod_limbs.toNat - 0x1000) / 4)).take VR_CODE_divmod_limbs.length = VR_CODE_divmod_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_sig : Nat := 788
def VR_LEN_unpack_sig : Nat := 151
def VR_CODE_unpack_sig : List (BitVec 32) := (verifyCode.drop 788).take 151
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_sig : CodeAt verifyImage VR_PC_unpack_sig VR_CODE_unpack_sig :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_sig.toNat - 0x1000) / 4)).take VR_CODE_unpack_sig.length = VR_CODE_unpack_sig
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
theorem VR_PC_decode_wots_eq_images : VR_PC_decode_wots = Images.VR_PC_decode_wots := rfl
theorem VR_PC_dw_lim_ok_eq_images : VR_PC_dw_lim_ok = Images.VR_PC_dw_lim_ok := rfl
theorem VR_PC_dw_red_eq_images : VR_PC_dw_red = Images.VR_PC_dw_red := rfl
theorem VR_PC_dw_red_done_eq_images : VR_PC_dw_red_done = Images.VR_PC_dw_red_done := rfl
theorem VR_PC_dw_loop0_eq_images : VR_PC_dw_loop0 = Images.VR_PC_dw_loop0 := rfl
theorem VR_PC_dw_n0_eq_images : VR_PC_dw_n0 = Images.VR_PC_dw_n0 := rfl
theorem VR_PC_dw_loop1_eq_images : VR_PC_dw_loop1 = Images.VR_PC_dw_loop1 := rfl
theorem VR_PC_dw_n1_eq_images : VR_PC_dw_n1 = Images.VR_PC_dw_n1 := rfl
theorem VR_PC_dw_nlast_eq_images : VR_PC_dw_nlast = Images.VR_PC_dw_nlast := rfl
theorem VR_PC_dw_fail_eq_images : VR_PC_dw_fail = Images.VR_PC_dw_fail := rfl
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
theorem VR_PC_unpack_sig_eq_images : VR_PC_unpack_sig = Images.VR_PC_unpack_sig := rfl
theorem VR_PC_us_lcp_eq_images : VR_PC_us_lcp = Images.VR_PC_us_lcp := rfl
theorem VR_PC_us_ctr_eq_images : VR_PC_us_ctr = Images.VR_PC_us_ctr := rfl
theorem VR_PC_us_chunk0_eq_images : VR_PC_us_chunk0 = Images.VR_PC_us_chunk0 := rfl
theorem VR_PC_us_split0_eq_images : VR_PC_us_split0 = Images.VR_PC_us_split0 := rfl
theorem VR_PC_us_chunk1_eq_images : VR_PC_us_chunk1 = Images.VR_PC_us_chunk1 := rfl
theorem VR_PC_us_split1_eq_images : VR_PC_us_split1 = Images.VR_PC_us_split1 := rfl
theorem VR_PC_us_zq_eq_images : VR_PC_us_zq = Images.VR_PC_us_zq := rfl
theorem VR_PC_us_walk_eq_images : VR_PC_us_walk = Images.VR_PC_us_walk := rfl
theorem VR_PC_us_c0_eq_images : VR_PC_us_c0 = Images.VR_PC_us_c0 := rfl
theorem VR_PC_us_c1_eq_images : VR_PC_us_c1 = Images.VR_PC_us_c1 := rfl
theorem VR_PC_us_c2_eq_images : VR_PC_us_c2 = Images.VR_PC_us_c2 := rfl
theorem VR_PC_us_c3_eq_images : VR_PC_us_c3 = Images.VR_PC_us_c3 := rfl
theorem VR_PC_us_carry_eq_images : VR_PC_us_carry = Images.VR_PC_us_carry := rfl
theorem VR_PC_us_r_eq_images : VR_PC_us_r = Images.VR_PC_us_r := rfl
theorem VR_PC_us_put_eq_images : VR_PC_us_put = Images.VR_PC_us_put := rfl
theorem VR_PC_us_fail_eq_images : VR_PC_us_fail = Images.VR_PC_us_fail := rfl
theorem VR_PC_us_ret_eq_images : VR_PC_us_ret = Images.VR_PC_us_ret := rfl

/-- The prologue reconstructs the internal signature before initializing tables. -/
def VR_PC_widen : Word := 0x1494#64
def VR_CODE_widen : List (BitVec 32) := (verifyCode.drop 293).take 4

set_option maxRecDepth 100000 in
theorem codeAt_VR_widen : CodeAt verifyImage VR_PC_widen VR_CODE_widen :=
  ⟨by decide, by decide, by decide,
    (show (verifyCode.drop ((VR_PC_widen.toNat - 0x1000) / 4)).take VR_CODE_widen.length = VR_CODE_widen
      from rfl) ▸ List.take_prefix _ _⟩

/-- The candidate retry entry, store-and-resume tail, and exhaustion exit. -/
def VR_PC_ht_retry : Word := 0x1f48#64
def VR_PC_ht_retry_store : Word := 0x1f70#64
def VR_PC_ht_retry_fail : Word := 0x1f78#64
def verifyRetryCode : List (BitVec 32) := (verifyCode.drop 978).take 13

set_option maxRecDepth 100000 in
theorem codeAt_VR_retry : CodeAt verifyImage VR_PC_ht_retry verifyRetryCode :=
  ⟨by decide, by decide, by decide,
    (show (verifyCode.drop ((VR_PC_ht_retry.toNat - 0x1000) / 4)).take verifyRetryCode.length = verifyRetryCode
      from rfl) ▸ List.take_prefix _ _⟩

end ShrincsGolfCandidate.Bgs4.Machine.AutoLayout
