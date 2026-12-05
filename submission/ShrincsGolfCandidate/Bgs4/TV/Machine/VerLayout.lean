import ShrincsGolfCandidate.Bgs4.TV.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.Rv

/-!
# Auto-generated RV64IM layout (`Wave 9B Tier 1B`, `S = 2,888 B`, `C = 577,600`)
-/

namespace ShrincsGolfCandidate.Bgs4.TV.Machine.VerLayout

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Bgs4.TV.Machine.Images ShrincsGolfCandidate.Bgs4.Machine.Rv

/-! ## Verifier instruction layout -/

def VR_WORDS : Nat := 1550
set_option maxRecDepth 100000 in
theorem VR_WORDS_eq : verifyCode.length = VR_WORDS := by decide

def VR_PC_ver_bgs_layer : BitVec 64 := 0x10ec#64
def VR_PC_vbl_top : BitVec 64 := 0x1120#64
def VR_PC_vbl_lf : BitVec 64 := 0x1128#64
def VR_PC_vbl_lh_done : BitVec 64 := 0x11f8#64
def VR_PC_ver_bgs_climb : BitVec 64 := 0x1200#64
def VR_PC_vbc_right : BitVec 64 := 0x12cc#64
def VR_PC_vbc_hdr : BitVec 64 := 0x12e4#64
def VR_PC_ver_u_loop : BitVec 64 := 0x136c#64
def VR_PC_vu_go : BitVec 64 := 0x1394#64
def VR_PC_vu_right : BitVec 64 := 0x13bc#64
def VR_PC_vu_hdr : BitVec 64 := 0x13d4#64
def VR_PC_vu_done : BitVec 64 := 0x1438#64
def VR_PC_ver_ht_loop : BitVec 64 := 0x143c#64
def VR_PC_ver_fail : BitVec 64 := 0x15bc#64
def VR_PC_init_tables : BitVec 64 := 0x15c8#64
def VR_PC_bgs_build_dp : BitVec 64 := 0x177c#64
def VR_PC_bdp_z : BitVec 64 := 0x1788#64
def VR_PC_bdp_m : BitVec 64 := 0x17b4#64
def VR_PC_bdp_s : BitVec 64 := 0x17c4#64
def VR_PC_bdp_d : BitVec 64 := 0x17cc#64
def VR_PC_bdp_d_end : BitVec 64 := 0x17f8#64
def VR_PC_bgs_unrank : BitVec 64 := 0x1808#64
def VR_PC_bu_j : BitVec 64 := 0x182c#64
def VR_PC_bu_d : BitVec 64 := 0x1838#64
def VR_PC_bu_found : BitVec 64 := 0x1868#64
def VR_PC_bgs_check_hmsg : BitVec 64 := 0x1868#64
def VR_PC_bch_fail : BitVec 64 := 0x1920#64
def VR_PC_bgs_extract_ranks : BitVec 64 := 0x1928#64
def VR_PC_ber_l0 : BitVec 64 := 0x1970#64
def VR_PC_ber_l1 : BitVec 64 := 0x1998#64
def VR_PC_ber_m : BitVec 64 := 0x1998#64
def VR_PC_check_hwots_carry : BitVec 64 := 0x1998#64
def VR_PC_chc_sub1 : BitVec 64 := 0x1a10#64
def VR_PC_chc_ge : BitVec 64 := 0x1a38#64
def VR_PC_chc_ok : BitVec 64 := 0x1a4c#64
def VR_PC_chc_fail : BitVec 64 := 0x1a5c#64
def VR_PC_wots_build_dp : BitVec 64 := 0x1a64#64
def VR_PC_wbd_g1 : BitVec 64 := 0x1aa8#64
def VR_PC_wbd_init : BitVec 64 := 0x1ac4#64
def VR_PC_wbd_r1 : BitVec 64 := 0x1ad4#64
def VR_PC_wbd_row : BitVec 64 := 0x1b0c#64
def VR_PC_wbd_lim_ok : BitVec 64 := 0x1b1c#64
def VR_PC_wbd_cell : BitVec 64 := 0x1b44#64
def VR_PC_wbd_pref : BitVec 64 := 0x1bf0#64
def VR_PC_wbd_pno1 : BitVec 64 := 0x1c40#64
def VR_PC_divmod128_64 : BitVec 64 := 0x1c84#64
def VR_PC_dm128_loop : BitVec 64 := 0x1c8c#64
def VR_PC_dm128_no : BitVec 64 := 0x1cac#64
def VR_PC_unrank_half0 : BitVec 64 := 0x1cc0#64
def VR_PC_uh0_pos : BitVec 64 := 0x1cc4#64
def VR_PC_uh0_d : BitVec 64 := 0x1ce0#64
def VR_PC_uh0_skip : BitVec 64 := 0x1cf0#64
def VR_PC_uh0_pick : BitVec 64 := 0x1cfc#64
def VR_PC_uh0_done : BitVec 64 := 0x1d0c#64
def VR_PC_unrank_half1 : BitVec 64 := 0x1d10#64
def VR_PC_uh1_sh : BitVec 64 := 0x1d60#64
def VR_PC_uh1_ins : BitVec 64 := 0x1d78#64
def VR_PC_wots_unrank : BitVec 64 := 0x1da0#64
def VR_PC_wu_g1 : BitVec 64 := 0x1e14#64
def VR_PC_wu_sym : BitVec 64 := 0x1e34#64
def VR_PC_wu_mk_back : BitVec 64 := 0x1e54#64
def VR_PC_wu_bs : BitVec 64 := 0x1e6c#64
def VR_PC_wu_bs_loop : BitVec 64 := 0x1e74#64
def VR_PC_wu_bs_lo : BitVec 64 := 0x1ea0#64
def VR_PC_wu_bs_hi : BitVec 64 := 0x1ea8#64
def VR_PC_wu_bs_done : BitVec 64 := 0x1eb0#64
def VR_PC_wu_fix_back : BitVec 64 := 0x1ed8#64
def VR_PC_wu_have_sa : BitVec 64 := 0x1f0c#64
def VR_PC_wu_c1 : BitVec 64 := 0x1f78#64
def VR_PC_wu_c0 : BitVec 64 := 0x1fe0#64
def VR_PC_wu_c00 : BitVec 64 := 0x2034#64
def VR_PC_wu_ret : BitVec 64 := 0x2040#64
def VR_PC_run_chain : BitVec 64 := 0x2068#64
def VR_PC_rc_loop : BitVec 64 := 0x209c#64
def VR_PC_rc_red : BitVec 64 := 0x20e0#64
def VR_PC_rc_done : BitVec 64 := 0x2104#64
def VR_PC_hout_red : BitVec 64 := 0x2108#64
def VR_PC_write_sig_node : BitVec 64 := 0x2144#64
def VR_PC_read_sig_node : BitVec 64 := 0x2160#64
def VR_PC_ht_ver_tree : BitVec 64 := 0x217c#64
def VR_PC_hvt_chain_loop : BitVec 64 := 0x2198#64
def VR_PC_hvt_ci_done : BitVec 64 := 0x21b4#64
def VR_PC_hvt_cp : BitVec 64 := 0x2248#64
def VR_PC_hvt_zp : BitVec 64 := 0x2274#64
def VR_PC_hvt_zp_done : BitVec 64 := 0x2280#64
def VR_PC_hvt_auth_loop : BitVec 64 := 0x22a4#64
def VR_PC_hvt_go : BitVec 64 := 0x22d4#64
def VR_PC_hvt_cur_right : BitVec 64 := 0x22fc#64
def VR_PC_hvt_hdr : BitVec 64 := 0x2314#64
def VR_PC_hvt_done : BitVec 64 := 0x2374#64
def VR_PC_store_child : BitVec 64 := 0x2388#64
def VR_PC_sc_right : BitVec 64 := 0x23b0#64
def VR_PC_get_bits : BitVec 64 := 0x23b4#64
def VR_PC_divmod_limbs : BitVec 64 := 0x23f0#64
def VR_PC_dml_loop : BitVec 64 := 0x240c#64
def VR_PC_check_zero_limbs : BitVec 64 := 0x2438#64
def VR_PC_czl_loop : BitVec 64 := 0x244c#64
def VR_PC_unpack_66_5_stage : BitVec 64 := 0x2464#64
def VR_PC_u66_ch : BitVec 64 := 0x2474#64
def VR_PC_u66_sp : BitVec 64 := 0x2488#64
def VR_PC_unpack_sig : BitVec 64 := 0x24b8#64
def VR_PC_us_lcp : BitVec 64 := 0x24e4#64
def VR_PC_us_ctr : BitVec 64 := 0x2508#64
def VR_PC_us_chunk0 : BitVec 64 := 0x25a0#64
def VR_PC_us_split0 : BitVec 64 := 0x25b4#64
def VR_PC_us_sp3 : BitVec 64 := 0x2640#64
def VR_PC_us_walk : BitVec 64 := 0x267c#64
def VR_PC_us_c0 : BitVec 64 := 0x2700#64
def VR_PC_us_c1 : BitVec 64 := 0x270c#64
def VR_PC_us_c2 : BitVec 64 := 0x2718#64
def VR_PC_us_c3 : BitVec 64 := 0x2724#64
def VR_PC_us_c38 : BitVec 64 := 0x2730#64
def VR_PC_us_carry : BitVec 64 := 0x2738#64
def VR_PC_us_r : BitVec 64 := 0x2764#64
def VR_PC_us_put : BitVec 64 := 0x277c#64
def VR_PC_us_fail : BitVec 64 := 0x2794#64
def VR_PC_us_ret : BitVec 64 := 0x2798#64
def VR_PC_gamma_select_body : BitVec 64 := 0x27a4#64
def VR_PC_gs_gap : BitVec 64 := 0x27b0#64
def VR_PC_gs_bit : BitVec 64 := 0x27b8#64
def VR_PC_gs_nz : BitVec 64 := 0x27e4#64
def VR_PC_gs_ret : BitVec 64 := 0x27f8#64

def VR_IDX_start : Nat := 0
def VR_LEN_start : Nat := 370
def VR_PC_start : BitVec 64 := 0x1000#64
def VR_CODE_start : List (BitVec 32) := (verifyCode.drop 0).take 370
set_option maxRecDepth 100000 in
theorem codeAt_VR_start : CodeAt verifyImage VR_PC_start VR_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_start.toNat - 0x1000) / 4)).take VR_CODE_start.length = VR_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_init_tables : Nat := 370
def VR_LEN_init_tables : Nat := 109
def VR_CODE_init_tables : List (BitVec 32) := (verifyCode.drop 370).take 109
set_option maxRecDepth 100000 in
theorem codeAt_VR_init_tables : CodeAt verifyImage VR_PC_init_tables VR_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_init_tables.toNat - 0x1000) / 4)).take VR_CODE_init_tables.length = VR_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_build_dp : Nat := 479
def VR_LEN_bgs_build_dp : Nat := 35
def VR_CODE_bgs_build_dp : List (BitVec 32) := (verifyCode.drop 479).take 35
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_build_dp : CodeAt verifyImage VR_PC_bgs_build_dp VR_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_build_dp.toNat - 0x1000) / 4)).take VR_CODE_bgs_build_dp.length = VR_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_unrank : Nat := 514
def VR_LEN_bgs_unrank : Nat := 24
def VR_CODE_bgs_unrank : List (BitVec 32) := (verifyCode.drop 514).take 24
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_unrank : CodeAt verifyImage VR_PC_bgs_unrank VR_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_unrank.toNat - 0x1000) / 4)).take VR_CODE_bgs_unrank.length = VR_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_check_hmsg : Nat := 538
def VR_LEN_bgs_check_hmsg : Nat := 48
def VR_CODE_bgs_check_hmsg : List (BitVec 32) := (verifyCode.drop 538).take 48
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_check_hmsg : CodeAt verifyImage VR_PC_bgs_check_hmsg VR_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take VR_CODE_bgs_check_hmsg.length = VR_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_extract_ranks : Nat := 586
def VR_LEN_bgs_extract_ranks : Nat := 28
def VR_CODE_bgs_extract_ranks : List (BitVec 32) := (verifyCode.drop 586).take 28
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_extract_ranks : CodeAt verifyImage VR_PC_bgs_extract_ranks VR_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take VR_CODE_bgs_extract_ranks.length = VR_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_check_hwots_carry : Nat := 614
def VR_LEN_check_hwots_carry : Nat := 51
def VR_CODE_check_hwots_carry : List (BitVec 32) := (verifyCode.drop 614).take 51
set_option maxRecDepth 100000 in
theorem codeAt_VR_check_hwots_carry : CodeAt verifyImage VR_PC_check_hwots_carry VR_CODE_check_hwots_carry :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_check_hwots_carry.toNat - 0x1000) / 4)).take VR_CODE_check_hwots_carry.length = VR_CODE_check_hwots_carry
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_wots_build_dp : Nat := 665
def VR_LEN_wots_build_dp : Nat := 136
def VR_CODE_wots_build_dp : List (BitVec 32) := (verifyCode.drop 665).take 136
set_option maxRecDepth 100000 in
theorem codeAt_VR_wots_build_dp : CodeAt verifyImage VR_PC_wots_build_dp VR_CODE_wots_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_wots_build_dp.toNat - 0x1000) / 4)).take VR_CODE_wots_build_dp.length = VR_CODE_wots_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod128_64 : Nat := 801
def VR_LEN_divmod128_64 : Nat := 15
def VR_CODE_divmod128_64 : List (BitVec 32) := (verifyCode.drop 801).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod128_64 : CodeAt verifyImage VR_PC_divmod128_64 VR_CODE_divmod128_64 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod128_64.toNat - 0x1000) / 4)).take VR_CODE_divmod128_64.length = VR_CODE_divmod128_64
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unrank_half0 : Nat := 816
def VR_LEN_unrank_half0 : Nat := 20
def VR_CODE_unrank_half0 : List (BitVec 32) := (verifyCode.drop 816).take 20
set_option maxRecDepth 100000 in
theorem codeAt_VR_unrank_half0 : CodeAt verifyImage VR_PC_unrank_half0 VR_CODE_unrank_half0 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unrank_half0.toNat - 0x1000) / 4)).take VR_CODE_unrank_half0.length = VR_CODE_unrank_half0
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unrank_half1 : Nat := 836
def VR_LEN_unrank_half1 : Nat := 36
def VR_CODE_unrank_half1 : List (BitVec 32) := (verifyCode.drop 836).take 36
set_option maxRecDepth 100000 in
theorem codeAt_VR_unrank_half1 : CodeAt verifyImage VR_PC_unrank_half1 VR_CODE_unrank_half1 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unrank_half1.toNat - 0x1000) / 4)).take VR_CODE_unrank_half1.length = VR_CODE_unrank_half1
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_wots_unrank : Nat := 872
def VR_LEN_wots_unrank : Nat := 178
def VR_CODE_wots_unrank : List (BitVec 32) := (verifyCode.drop 872).take 178
set_option maxRecDepth 100000 in
theorem codeAt_VR_wots_unrank : CodeAt verifyImage VR_PC_wots_unrank VR_CODE_wots_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_wots_unrank.toNat - 0x1000) / 4)).take VR_CODE_wots_unrank.length = VR_CODE_wots_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_run_chain : Nat := 1050
def VR_LEN_run_chain : Nat := 40
def VR_CODE_run_chain : List (BitVec 32) := (verifyCode.drop 1050).take 40
set_option maxRecDepth 100000 in
theorem codeAt_VR_run_chain : CodeAt verifyImage VR_PC_run_chain VR_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_run_chain.toNat - 0x1000) / 4)).take VR_CODE_run_chain.length = VR_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hout_red : Nat := 1090
def VR_LEN_hout_red : Nat := 15
def VR_CODE_hout_red : List (BitVec 32) := (verifyCode.drop 1090).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_hout_red : CodeAt verifyImage VR_PC_hout_red VR_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hout_red.toNat - 0x1000) / 4)).take VR_CODE_hout_red.length = VR_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_write_sig_node : Nat := 1105
def VR_LEN_write_sig_node : Nat := 7
def VR_CODE_write_sig_node : List (BitVec 32) := (verifyCode.drop 1105).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_write_sig_node : CodeAt verifyImage VR_PC_write_sig_node VR_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_write_sig_node.toNat - 0x1000) / 4)).take VR_CODE_write_sig_node.length = VR_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_read_sig_node : Nat := 1112
def VR_LEN_read_sig_node : Nat := 7
def VR_CODE_read_sig_node : List (BitVec 32) := (verifyCode.drop 1112).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_read_sig_node : CodeAt verifyImage VR_PC_read_sig_node VR_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_read_sig_node.toNat - 0x1000) / 4)).take VR_CODE_read_sig_node.length = VR_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_ht_ver_tree : Nat := 1119
def VR_LEN_ht_ver_tree : Nat := 131
def VR_CODE_ht_ver_tree : List (BitVec 32) := (verifyCode.drop 1119).take 131
set_option maxRecDepth 100000 in
theorem codeAt_VR_ht_ver_tree : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_ht_ver_tree.toNat - 0x1000) / 4)).take VR_CODE_ht_ver_tree.length = VR_CODE_ht_ver_tree
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_store_child : Nat := 1250
def VR_LEN_store_child : Nat := 11
def VR_CODE_store_child : List (BitVec 32) := (verifyCode.drop 1250).take 11
set_option maxRecDepth 100000 in
theorem codeAt_VR_store_child : CodeAt verifyImage VR_PC_store_child VR_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_store_child.toNat - 0x1000) / 4)).take VR_CODE_store_child.length = VR_CODE_store_child
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_get_bits : Nat := 1261
def VR_LEN_get_bits : Nat := 15
def VR_CODE_get_bits : List (BitVec 32) := (verifyCode.drop 1261).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_get_bits : CodeAt verifyImage VR_PC_get_bits VR_CODE_get_bits :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_get_bits.toNat - 0x1000) / 4)).take VR_CODE_get_bits.length = VR_CODE_get_bits
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod_limbs : Nat := 1276
def VR_LEN_divmod_limbs : Nat := 18
def VR_CODE_divmod_limbs : List (BitVec 32) := (verifyCode.drop 1276).take 18
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod_limbs : CodeAt verifyImage VR_PC_divmod_limbs VR_CODE_divmod_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod_limbs.toNat - 0x1000) / 4)).take VR_CODE_divmod_limbs.length = VR_CODE_divmod_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_check_zero_limbs : Nat := 1294
def VR_LEN_check_zero_limbs : Nat := 11
def VR_CODE_check_zero_limbs : List (BitVec 32) := (verifyCode.drop 1294).take 11
set_option maxRecDepth 100000 in
theorem codeAt_VR_check_zero_limbs : CodeAt verifyImage VR_PC_check_zero_limbs VR_CODE_check_zero_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_check_zero_limbs.toNat - 0x1000) / 4)).take VR_CODE_check_zero_limbs.length = VR_CODE_check_zero_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_66_5_stage : Nat := 1305
def VR_LEN_unpack_66_5_stage : Nat := 21
def VR_CODE_unpack_66_5_stage : List (BitVec 32) := (verifyCode.drop 1305).take 21
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_66_5_stage : CodeAt verifyImage VR_PC_unpack_66_5_stage VR_CODE_unpack_66_5_stage :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_66_5_stage.toNat - 0x1000) / 4)).take VR_CODE_unpack_66_5_stage.length = VR_CODE_unpack_66_5_stage
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_sig : Nat := 1326
def VR_LEN_unpack_sig : Nat := 187
def VR_CODE_unpack_sig : List (BitVec 32) := (verifyCode.drop 1326).take 187
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_sig : CodeAt verifyImage VR_PC_unpack_sig VR_CODE_unpack_sig :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_sig.toNat - 0x1000) / 4)).take VR_CODE_unpack_sig.length = VR_CODE_unpack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_gamma_select_body : Nat := 1513
def VR_LEN_gamma_select_body : Nat := 37
def VR_CODE_gamma_select_body : List (BitVec 32) := (verifyCode.drop 1513).take 37
set_option maxRecDepth 100000 in
theorem codeAt_VR_gamma_select_body : CodeAt verifyImage VR_PC_gamma_select_body VR_CODE_gamma_select_body :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_gamma_select_body.toNat - 0x1000) / 4)).take VR_CODE_gamma_select_body.length = VR_CODE_gamma_select_body
      from rfl) ▸ List.take_prefix _ _⟩

end ShrincsGolfCandidate.Bgs4.TV.Machine.VerLayout
