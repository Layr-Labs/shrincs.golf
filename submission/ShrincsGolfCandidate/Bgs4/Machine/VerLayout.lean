import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.Rv

/-!
# Auto-generated RV64IM layout (`Wave 9B Tier 1B`, `S = 2,888 B`, `C = 577,600`)
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerLayout

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Bgs4.Machine.Images ShrincsGolfCandidate.Bgs4.Machine.Rv

/-! ## Verifier instruction layout -/

def VR_WORDS : Nat := 1443
set_option maxRecDepth 100000 in
theorem VR_WORDS_eq : verifyCode.length = VR_WORDS := by decide

def VR_PC_ver_bgs_layer : BitVec 64 := 0x10e0#64
def VR_PC_vbl_top : BitVec 64 := 0x1114#64
def VR_PC_vbl_lf : BitVec 64 := 0x111c#64
def VR_PC_vbl_lh_done : BitVec 64 := 0x11dc#64
def VR_PC_ver_bgs_climb : BitVec 64 := 0x11e4#64
def VR_PC_vbc_right : BitVec 64 := 0x1294#64
def VR_PC_vbc_hdr : BitVec 64 := 0x1294#64
def VR_PC_ver_u_loop : BitVec 64 := 0x1308#64
def VR_PC_vu_go : BitVec 64 := 0x1330#64
def VR_PC_vu_right : BitVec 64 := 0x133c#64
def VR_PC_vu_hdr : BitVec 64 := 0x133c#64
def VR_PC_vu_done : BitVec 64 := 0x138c#64
def VR_PC_ver_ht_loop : BitVec 64 := 0x1390#64
def VR_PC_ver_fail : BitVec 64 := 0x14f4#64
def VR_PC_init_tables : BitVec 64 := 0x1500#64
def VR_PC_bgs_build_dp : BitVec 64 := 0x1628#64
def VR_PC_bdp_z : BitVec 64 := 0x1634#64
def VR_PC_bdp_m : BitVec 64 := 0x1660#64
def VR_PC_bdp_s : BitVec 64 := 0x1670#64
def VR_PC_bdp_d : BitVec 64 := 0x1678#64
def VR_PC_bdp_d_end : BitVec 64 := 0x16a4#64
def VR_PC_bgs_unrank : BitVec 64 := 0x16b4#64
def VR_PC_bu_j : BitVec 64 := 0x16d8#64
def VR_PC_bu_d : BitVec 64 := 0x16e4#64
def VR_PC_bu_found : BitVec 64 := 0x1714#64
def VR_PC_bgs_check_hmsg : BitVec 64 := 0x1714#64
def VR_PC_bch_fail : BitVec 64 := 0x179c#64
def VR_PC_bgs_extract_ranks : BitVec 64 := 0x17a4#64
def VR_PC_ber_l0 : BitVec 64 := 0x17ec#64
def VR_PC_ber_l1 : BitVec 64 := 0x1814#64
def VR_PC_ber_m : BitVec 64 := 0x1814#64
def VR_PC_check_hwots_carry : BitVec 64 := 0x1814#64
def VR_PC_chc_sub1 : BitVec 64 := 0x187c#64
def VR_PC_chc_ge : BitVec 64 := 0x18a4#64
def VR_PC_chc_ok : BitVec 64 := 0x18b8#64
def VR_PC_chc_fail : BitVec 64 := 0x18c8#64
def VR_PC_wots_build_dp : BitVec 64 := 0x18d0#64
def VR_PC_wbd_g1 : BitVec 64 := 0x1914#64
def VR_PC_wbd_init : BitVec 64 := 0x1930#64
def VR_PC_wbd_r1 : BitVec 64 := 0x1940#64
def VR_PC_wbd_row : BitVec 64 := 0x1978#64
def VR_PC_wbd_lim_ok : BitVec 64 := 0x1988#64
def VR_PC_wbd_cell : BitVec 64 := 0x19b0#64
def VR_PC_wbd_pref : BitVec 64 := 0x1a5c#64
def VR_PC_wbd_pno1 : BitVec 64 := 0x1aac#64
def VR_PC_divmod128_64 : BitVec 64 := 0x1af0#64
def VR_PC_dm128_loop : BitVec 64 := 0x1af8#64
def VR_PC_dm128_no : BitVec 64 := 0x1b18#64
def VR_PC_unrank_half0 : BitVec 64 := 0x1b2c#64
def VR_PC_uh0_pos : BitVec 64 := 0x1b30#64
def VR_PC_uh0_d : BitVec 64 := 0x1b4c#64
def VR_PC_uh0_skip : BitVec 64 := 0x1b5c#64
def VR_PC_uh0_pick : BitVec 64 := 0x1b68#64
def VR_PC_uh0_done : BitVec 64 := 0x1b78#64
def VR_PC_unrank_half1 : BitVec 64 := 0x1b7c#64
def VR_PC_uh1_sh : BitVec 64 := 0x1bcc#64
def VR_PC_uh1_ins : BitVec 64 := 0x1be4#64
def VR_PC_wots_unrank : BitVec 64 := 0x1c0c#64
def VR_PC_wu_g1 : BitVec 64 := 0x1c70#64
def VR_PC_wu_sym : BitVec 64 := 0x1c90#64
def VR_PC_wu_mk_back : BitVec 64 := 0x1cb0#64
def VR_PC_wu_bs : BitVec 64 := 0x1cc8#64
def VR_PC_wu_bs_loop : BitVec 64 := 0x1cd0#64
def VR_PC_wu_bs_lo : BitVec 64 := 0x1cfc#64
def VR_PC_wu_bs_hi : BitVec 64 := 0x1d04#64
def VR_PC_wu_bs_done : BitVec 64 := 0x1d0c#64
def VR_PC_wu_fix_back : BitVec 64 := 0x1d34#64
def VR_PC_wu_have_sa : BitVec 64 := 0x1d68#64
def VR_PC_wu_c1 : BitVec 64 := 0x1dd4#64
def VR_PC_wu_c0 : BitVec 64 := 0x1e3c#64
def VR_PC_wu_c00 : BitVec 64 := 0x1e90#64
def VR_PC_wu_ret : BitVec 64 := 0x1e9c#64
def VR_PC_run_chain : BitVec 64 := 0x1ec4#64
def VR_PC_rc_loop : BitVec 64 := 0x1ef8#64
def VR_PC_rc_red : BitVec 64 := 0x1f3c#64
def VR_PC_rc_done : BitVec 64 := 0x1f5c#64
def VR_PC_hout_red : BitVec 64 := 0x1f5c#64
def VR_PC_write_sig_node : BitVec 64 := 0x1f90#64
def VR_PC_read_sig_node : BitVec 64 := 0x1fac#64
def VR_PC_ht_ver_tree : BitVec 64 := 0x1fc8#64
def VR_PC_hvt_chain_loop : BitVec 64 := 0x1fd4#64
def VR_PC_hvt_ci_done : BitVec 64 := 0x1ff0#64
def VR_PC_hvt_cp : BitVec 64 := 0x2084#64
def VR_PC_hvt_zp : BitVec 64 := 0x20b0#64
def VR_PC_hvt_zp_done : BitVec 64 := 0x20bc#64
def VR_PC_hvt_auth_loop : BitVec 64 := 0x20d4#64
def VR_PC_hvt_go : BitVec 64 := 0x2104#64
def VR_PC_hvt_cur_right : BitVec 64 := 0x212c#64
def VR_PC_hvt_hdr : BitVec 64 := 0x2144#64
def VR_PC_hvt_done : BitVec 64 := 0x2194#64
def VR_PC_store_child : BitVec 64 := 0x2198#64
def VR_PC_sc_right : BitVec 64 := 0x21c0#64
def VR_PC_get_bits : BitVec 64 := 0x21c4#64
def VR_PC_divmod_limbs : BitVec 64 := 0x21fc#64
def VR_PC_dml_loop : BitVec 64 := 0x2218#64
def VR_PC_check_zero_limbs : BitVec 64 := 0x223c#64
def VR_PC_czl_loop : BitVec 64 := 0x2250#64
def VR_PC_unpack_66_5_stage : BitVec 64 := 0x2268#64
def VR_PC_u66_ch : BitVec 64 := 0x2278#64
def VR_PC_u66_sp : BitVec 64 := 0x228c#64
def VR_PC_unpack_sig : BitVec 64 := 0x22a8#64
def VR_PC_us_lcp : BitVec 64 := 0x22c0#64
def VR_PC_us_ctr : BitVec 64 := 0x22f0#64
def VR_PC_us_chunk0 : BitVec 64 := 0x2388#64
def VR_PC_us_split0 : BitVec 64 := 0x239c#64
def VR_PC_us_sp3 : BitVec 64 := 0x2414#64
def VR_PC_us_walk : BitVec 64 := 0x243c#64
def VR_PC_us_c0 : BitVec 64 := 0x24c0#64
def VR_PC_us_c1 : BitVec 64 := 0x24cc#64
def VR_PC_us_c2 : BitVec 64 := 0x24d8#64
def VR_PC_us_c3 : BitVec 64 := 0x24e4#64
def VR_PC_us_c38 : BitVec 64 := 0x24f0#64
def VR_PC_us_carry : BitVec 64 := 0x24f8#64
def VR_PC_us_r : BitVec 64 := 0x2524#64
def VR_PC_us_put : BitVec 64 := 0x253c#64
def VR_PC_us_fail : BitVec 64 := 0x2554#64
def VR_PC_us_ret : BitVec 64 := 0x2558#64
def VR_PC_gamma_select_body : BitVec 64 := 0x25c8#64

def VR_IDX_start : Nat := 0
def VR_LEN_start : Nat := 320
def VR_PC_start : BitVec 64 := 0x1000#64
def VR_CODE_start : List (BitVec 32) := (verifyCode.drop 0).take 320
set_option maxRecDepth 100000 in
theorem codeAt_VR_start : CodeAt verifyImage VR_PC_start VR_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_start.toNat - 0x1000) / 4)).take VR_CODE_start.length = VR_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_init_tables : Nat := 320
def VR_LEN_init_tables : Nat := 74
def VR_CODE_init_tables : List (BitVec 32) := (verifyCode.drop 320).take 74
set_option maxRecDepth 100000 in
theorem codeAt_VR_init_tables : CodeAt verifyImage VR_PC_init_tables VR_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_init_tables.toNat - 0x1000) / 4)).take VR_CODE_init_tables.length = VR_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_build_dp : Nat := 394
def VR_LEN_bgs_build_dp : Nat := 35
def VR_CODE_bgs_build_dp : List (BitVec 32) := (verifyCode.drop 394).take 35
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_build_dp : CodeAt verifyImage VR_PC_bgs_build_dp VR_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_build_dp.toNat - 0x1000) / 4)).take VR_CODE_bgs_build_dp.length = VR_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_unrank : Nat := 429
def VR_LEN_bgs_unrank : Nat := 24
def VR_CODE_bgs_unrank : List (BitVec 32) := (verifyCode.drop 429).take 24
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_unrank : CodeAt verifyImage VR_PC_bgs_unrank VR_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_unrank.toNat - 0x1000) / 4)).take VR_CODE_bgs_unrank.length = VR_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_check_hmsg : Nat := 453
def VR_LEN_bgs_check_hmsg : Nat := 36
def VR_CODE_bgs_check_hmsg : List (BitVec 32) := (verifyCode.drop 453).take 36
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_check_hmsg : CodeAt verifyImage VR_PC_bgs_check_hmsg VR_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take VR_CODE_bgs_check_hmsg.length = VR_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_extract_ranks : Nat := 489
def VR_LEN_bgs_extract_ranks : Nat := 28
def VR_CODE_bgs_extract_ranks : List (BitVec 32) := (verifyCode.drop 489).take 28
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_extract_ranks : CodeAt verifyImage VR_PC_bgs_extract_ranks VR_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take VR_CODE_bgs_extract_ranks.length = VR_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_check_hwots_carry : Nat := 517
def VR_LEN_check_hwots_carry : Nat := 47
def VR_CODE_check_hwots_carry : List (BitVec 32) := (verifyCode.drop 517).take 47
set_option maxRecDepth 100000 in
theorem codeAt_VR_check_hwots_carry : CodeAt verifyImage VR_PC_check_hwots_carry VR_CODE_check_hwots_carry :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_check_hwots_carry.toNat - 0x1000) / 4)).take VR_CODE_check_hwots_carry.length = VR_CODE_check_hwots_carry
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_wots_build_dp : Nat := 564
def VR_LEN_wots_build_dp : Nat := 136
def VR_CODE_wots_build_dp : List (BitVec 32) := (verifyCode.drop 564).take 136
set_option maxRecDepth 100000 in
theorem codeAt_VR_wots_build_dp : CodeAt verifyImage VR_PC_wots_build_dp VR_CODE_wots_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_wots_build_dp.toNat - 0x1000) / 4)).take VR_CODE_wots_build_dp.length = VR_CODE_wots_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod128_64 : Nat := 700
def VR_LEN_divmod128_64 : Nat := 15
def VR_CODE_divmod128_64 : List (BitVec 32) := (verifyCode.drop 700).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod128_64 : CodeAt verifyImage VR_PC_divmod128_64 VR_CODE_divmod128_64 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod128_64.toNat - 0x1000) / 4)).take VR_CODE_divmod128_64.length = VR_CODE_divmod128_64
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unrank_half0 : Nat := 715
def VR_LEN_unrank_half0 : Nat := 20
def VR_CODE_unrank_half0 : List (BitVec 32) := (verifyCode.drop 715).take 20
set_option maxRecDepth 100000 in
theorem codeAt_VR_unrank_half0 : CodeAt verifyImage VR_PC_unrank_half0 VR_CODE_unrank_half0 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unrank_half0.toNat - 0x1000) / 4)).take VR_CODE_unrank_half0.length = VR_CODE_unrank_half0
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unrank_half1 : Nat := 735
def VR_LEN_unrank_half1 : Nat := 36
def VR_CODE_unrank_half1 : List (BitVec 32) := (verifyCode.drop 735).take 36
set_option maxRecDepth 100000 in
theorem codeAt_VR_unrank_half1 : CodeAt verifyImage VR_PC_unrank_half1 VR_CODE_unrank_half1 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unrank_half1.toNat - 0x1000) / 4)).take VR_CODE_unrank_half1.length = VR_CODE_unrank_half1
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_wots_unrank : Nat := 771
def VR_LEN_wots_unrank : Nat := 174
def VR_CODE_wots_unrank : List (BitVec 32) := (verifyCode.drop 771).take 174
set_option maxRecDepth 100000 in
theorem codeAt_VR_wots_unrank : CodeAt verifyImage VR_PC_wots_unrank VR_CODE_wots_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_wots_unrank.toNat - 0x1000) / 4)).take VR_CODE_wots_unrank.length = VR_CODE_wots_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_run_chain : Nat := 945
def VR_LEN_run_chain : Nat := 38
def VR_CODE_run_chain : List (BitVec 32) := (verifyCode.drop 945).take 38
set_option maxRecDepth 100000 in
theorem codeAt_VR_run_chain : CodeAt verifyImage VR_PC_run_chain VR_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_run_chain.toNat - 0x1000) / 4)).take VR_CODE_run_chain.length = VR_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hout_red : Nat := 983
def VR_LEN_hout_red : Nat := 13
def VR_CODE_hout_red : List (BitVec 32) := (verifyCode.drop 983).take 13
set_option maxRecDepth 100000 in
theorem codeAt_VR_hout_red : CodeAt verifyImage VR_PC_hout_red VR_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hout_red.toNat - 0x1000) / 4)).take VR_CODE_hout_red.length = VR_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_write_sig_node : Nat := 996
def VR_LEN_write_sig_node : Nat := 7
def VR_CODE_write_sig_node : List (BitVec 32) := (verifyCode.drop 996).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_write_sig_node : CodeAt verifyImage VR_PC_write_sig_node VR_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_write_sig_node.toNat - 0x1000) / 4)).take VR_CODE_write_sig_node.length = VR_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_read_sig_node : Nat := 1003
def VR_LEN_read_sig_node : Nat := 7
def VR_CODE_read_sig_node : List (BitVec 32) := (verifyCode.drop 1003).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_read_sig_node : CodeAt verifyImage VR_PC_read_sig_node VR_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_read_sig_node.toNat - 0x1000) / 4)).take VR_CODE_read_sig_node.length = VR_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_ht_ver_tree : Nat := 1010
def VR_LEN_ht_ver_tree : Nat := 116
def VR_CODE_ht_ver_tree : List (BitVec 32) := (verifyCode.drop 1010).take 116
set_option maxRecDepth 100000 in
theorem codeAt_VR_ht_ver_tree : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_ht_ver_tree.toNat - 0x1000) / 4)).take VR_CODE_ht_ver_tree.length = VR_CODE_ht_ver_tree
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_store_child : Nat := 1126
def VR_LEN_store_child : Nat := 11
def VR_CODE_store_child : List (BitVec 32) := (verifyCode.drop 1126).take 11
set_option maxRecDepth 100000 in
theorem codeAt_VR_store_child : CodeAt verifyImage VR_PC_store_child VR_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_store_child.toNat - 0x1000) / 4)).take VR_CODE_store_child.length = VR_CODE_store_child
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_get_bits : Nat := 1137
def VR_LEN_get_bits : Nat := 14
def VR_CODE_get_bits : List (BitVec 32) := (verifyCode.drop 1137).take 14
set_option maxRecDepth 100000 in
theorem codeAt_VR_get_bits : CodeAt verifyImage VR_PC_get_bits VR_CODE_get_bits :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_get_bits.toNat - 0x1000) / 4)).take VR_CODE_get_bits.length = VR_CODE_get_bits
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod_limbs : Nat := 1151
def VR_LEN_divmod_limbs : Nat := 16
def VR_CODE_divmod_limbs : List (BitVec 32) := (verifyCode.drop 1151).take 16
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod_limbs : CodeAt verifyImage VR_PC_divmod_limbs VR_CODE_divmod_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod_limbs.toNat - 0x1000) / 4)).take VR_CODE_divmod_limbs.length = VR_CODE_divmod_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_check_zero_limbs : Nat := 1167
def VR_LEN_check_zero_limbs : Nat := 11
def VR_CODE_check_zero_limbs : List (BitVec 32) := (verifyCode.drop 1167).take 11
set_option maxRecDepth 100000 in
theorem codeAt_VR_check_zero_limbs : CodeAt verifyImage VR_PC_check_zero_limbs VR_CODE_check_zero_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_check_zero_limbs.toNat - 0x1000) / 4)).take VR_CODE_check_zero_limbs.length = VR_CODE_check_zero_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_66_5_stage : Nat := 1178
def VR_LEN_unpack_66_5_stage : Nat := 16
def VR_CODE_unpack_66_5_stage : List (BitVec 32) := (verifyCode.drop 1178).take 16
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_66_5_stage : CodeAt verifyImage VR_PC_unpack_66_5_stage VR_CODE_unpack_66_5_stage :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_66_5_stage.toNat - 0x1000) / 4)).take VR_CODE_unpack_66_5_stage.length = VR_CODE_unpack_66_5_stage
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_sig : Nat := 1194
def VR_LEN_unpack_sig : Nat := 175
def VR_CODE_unpack_sig : List (BitVec 32) := (verifyCode.drop 1194).take 175
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_sig : CodeAt verifyImage VR_PC_unpack_sig VR_CODE_unpack_sig :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_sig.toNat - 0x1000) / 4)).take VR_CODE_unpack_sig.length = VR_CODE_unpack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_gamma_select_body : Nat := 1394
def VR_LEN_gamma_select_body : Nat := 49
def VR_CODE_gamma_select_body : List (BitVec 32) := (verifyCode.drop 1394).take 49
set_option maxRecDepth 100000 in
theorem codeAt_VR_gamma_select_body : CodeAt verifyImage VR_PC_gamma_select_body VR_CODE_gamma_select_body :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_gamma_select_body.toNat - 0x1000) / 4)).take VR_CODE_gamma_select_body.length = VR_CODE_gamma_select_body
      from rfl) ▸ List.take_prefix _ _⟩

/-- The common verifier radix digit loop. -/
def VR_IDX_split_digits : Nat := 1374
def VR_PC_split_digits : BitVec 64 := 0x2578#64
def VR_LEN_split_digits : Nat := 7
def VR_CODE_split_digits : List (BitVec 32) := (verifyCode.drop 1374).take 7

end ShrincsGolfCandidate.Bgs4.Machine.VerLayout
