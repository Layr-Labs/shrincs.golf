import ShrincsGolfCandidate.Cubic3S.Machine.Images
import ShrincsGolfCandidate.Lib.Rv

/-! Auto-generated label PC constants and `CodeAt` slices for `Cubic3S` images. -/

namespace ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S.Machine.Images

/-! ## `keygenImage` -/

def KG_PC_start : BitVec 64 := 0x1000#64
def KG_PC_hout_red : BitVec 64 := 0x105c#64
def KG_PC_run_chain : BitVec 64 := 0x1098#64
def KG_PC_rc_loop : BitVec 64 := 0x10c4#64
def KG_PC_rc_step1 : BitVec 64 := 0x1128#64
def KG_PC_rc_next : BitVec 64 := 0x1144#64
def KG_PC_rc_done : BitVec 64 := 0x1150#64
def KG_PC_hash_pair : BitVec 64 := 0x1154#64
def KG_PC_ht_build_leaf : BitVec 64 := 0x11a4#64
def KG_PC_hbl_loop : BitVec 64 := 0x11c4#64
def KG_PC_hbl_cached : BitVec 64 := 0x1264#64
def KG_PC_hbl_have_seed : BitVec 64 := 0x1278#64
def KG_PC_hbl_nontgt : BitVec 64 := 0x12b0#64
def KG_PC_hbl_store_ep : BitVec 64 := 0x12bc#64
def KG_PC_hbl_next : BitVec 64 := 0x12e8#64
def KG_PC_hbl_do_pk : BitVec 64 := 0x12f8#64
def KG_PC_hbl_pk : BitVec 64 := 0x12f8#64
def KG_PC_hbl_cp : BitVec 64 := 0x133c#64
def KG_PC_hbl_zpad : BitVec 64 := 0x1358#64
def KG_PC_hbl_hash_pk : BitVec 64 := 0x1364#64
def KG_PC_hbl_ret : BitVec 64 := 0x1388#64
def KG_PC_ht_sub : BitVec 64 := 0x1398#64
def KG_PC_hts_real_leaf : BitVec 64 := 0x1468#64
def KG_PC_hts_rec : BitVec 64 := 0x1474#64
def KG_PC_hts_merge : BitVec 64 := 0x14d4#64
def KG_PC_hts_ret : BitVec 64 := 0x1508#64

def KG_IDX_start : Nat := 0
def KG_LEN_start : Nat := 23
def KG_CODE_start : List (BitVec 32) := (keygenCode.drop 0).take 23
set_option maxRecDepth 100000 in
theorem codeAt_KG_start : CodeAt keygenImage KG_PC_start KG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_start.toNat - 0x1000) / 4)).take KG_CODE_start.length = KG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_hout_red : Nat := 23
def KG_LEN_hout_red : Nat := 15
def KG_CODE_hout_red : List (BitVec 32) := (keygenCode.drop 23).take 15
set_option maxRecDepth 100000 in
theorem codeAt_KG_hout_red : CodeAt keygenImage KG_PC_hout_red KG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_hout_red.toNat - 0x1000) / 4)).take KG_CODE_hout_red.length = KG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_run_chain : Nat := 38
def KG_LEN_run_chain : Nat := 47
def KG_CODE_run_chain : List (BitVec 32) := (keygenCode.drop 38).take 47
set_option maxRecDepth 100000 in
theorem codeAt_KG_run_chain : CodeAt keygenImage KG_PC_run_chain KG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_run_chain.toNat - 0x1000) / 4)).take KG_CODE_run_chain.length = KG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_hash_pair : Nat := 85
def KG_LEN_hash_pair : Nat := 20
def KG_CODE_hash_pair : List (BitVec 32) := (keygenCode.drop 85).take 20
set_option maxRecDepth 100000 in
theorem codeAt_KG_hash_pair : CodeAt keygenImage KG_PC_hash_pair KG_CODE_hash_pair :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_hash_pair.toNat - 0x1000) / 4)).take KG_CODE_hash_pair.length = KG_CODE_hash_pair
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_ht_build_leaf : Nat := 105
def KG_LEN_ht_build_leaf : Nat := 125
def KG_CODE_ht_build_leaf : List (BitVec 32) := (keygenCode.drop 105).take 125
set_option maxRecDepth 100000 in
theorem codeAt_KG_ht_build_leaf : CodeAt keygenImage KG_PC_ht_build_leaf KG_CODE_ht_build_leaf :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_ht_build_leaf.toNat - 0x1000) / 4)).take KG_CODE_ht_build_leaf.length = KG_CODE_ht_build_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_ht_sub : Nat := 230
def KG_LEN_ht_sub : Nat := 95
def KG_CODE_ht_sub : List (BitVec 32) := (keygenCode.drop 230).take 95
set_option maxRecDepth 100000 in
theorem codeAt_KG_ht_sub : CodeAt keygenImage KG_PC_ht_sub KG_CODE_ht_sub :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_ht_sub.toNat - 0x1000) / 4)).take KG_CODE_ht_sub.length = KG_CODE_ht_sub
      from rfl) ▸ List.take_prefix _ _⟩

/-! ## `verifyImage` -/

def VR_PC_start : BitVec 64 := 0x1000#64
def VR_PC_ver_ht_loop : BitVec 64 := 0x1074#64
def VR_PC_ver_fail : BitVec 64 := 0x1184#64
def VR_PC_hout_red : BitVec 64 := 0x1190#64
def VR_PC_run_chain : BitVec 64 := 0x11cc#64
def VR_PC_rc_loop : BitVec 64 := 0x11f8#64
def VR_PC_rc_step1 : BitVec 64 := 0x125c#64
def VR_PC_rc_next : BitVec 64 := 0x1278#64
def VR_PC_rc_done : BitVec 64 := 0x1284#64
def VR_PC_hash_pair : BitVec 64 := 0x1288#64
def VR_PC_read_narr : BitVec 64 := 0x12d8#64
def VR_PC_write_narr : BitVec 64 := 0x12f4#64
def VR_PC_store_child : BitVec 64 := 0x1314#64
def VR_PC_sc_right : BitVec 64 := 0x133c#64
def VR_PC_divmod_limbs : BitVec 64 := 0x1358#64
def VR_PC_dml_loop : BitVec 64 := 0x136c#64
def VR_PC_get_bits : BitVec 64 := 0x1394#64
def VR_PC_gb_mask : BitVec 64 := 0x13c4#64
def VR_PC_unpack_sig : BitVec 64 := 0x13d8#64
def VR_PC_us_rlimbs : BitVec 64 := 0x1404#64
def VR_PC_us_ctr : BitVec 64 := 0x1454#64
def VR_PC_us_s1c : BitVec 64 := 0x14a4#64
def VR_PC_us_s1rem : BitVec 64 := 0x14d8#64
def VR_PC_us_fchunk : BitVec 64 := 0x1500#64
def VR_PC_us_fin : BitVec 64 := 0x1514#64
def VR_PC_us_frem : BitVec 64 := 0x155c#64
def VR_PC_us_zchk : BitVec 64 := 0x158c#64
def VR_PC_us_rlo : BitVec 64 := 0x15e4#64
def VR_PC_us_rlo_s1 : BitVec 64 := 0x1620#64
def VR_PC_us_rlo_ch : BitVec 64 := 0x162c#64
def VR_PC_us_rlo_hi : BitVec 64 := 0x1634#64
def VR_PC_us_fail : BitVec 64 := 0x1680#64
def VR_PC_us_ret : BitVec 64 := 0x1684#64
def VR_PC_check_hmsg : BitVec 64 := 0x16a8#64
def VR_PC_chm_fail : BitVec 64 := 0x1714#64
def VR_PC_extract_ranks : BitVec 64 := 0x171c#64
def VR_PC_er_l1 : BitVec 64 := 0x1748#64
def VR_PC_er_l0 : BitVec 64 := 0x1774#64
def VR_PC_decode_wots : BitVec 64 := 0x1790#64
def VR_PC_dw_wloop : BitVec 64 := 0x17f8#64
def VR_PC_dw_dloop : BitVec 64 := 0x180c#64
def VR_PC_dw_ns1 : BitVec 64 := 0x182c#64
def VR_PC_dw_fail : BitVec 64 := 0x187c#64
def VR_PC_fts_ver_all : BitVec 64 := 0x1884#64
def VR_PC_fv_term_j : BitVec 64 := 0x1990#64
def VR_PC_fv_term_r : BitVec 64 := 0x1a44#64
def VR_PC_fv_term_m : BitVec 64 := 0x1a50#64
def VR_PC_fv_term_root : BitVec 64 := 0x1a94#64
def VR_PC_fv_row_loop : BitVec 64 := 0x1a9c#64
def VR_PC_fv_mid_j : BitVec 64 := 0x1ad0#64
def VR_PC_fv_mid_r : BitVec 64 := 0x1b8c#64
def VR_PC_fv_mid_m : BitVec 64 := 0x1b98#64
def VR_PC_fv_mid_root : BitVec 64 := 0x1be0#64
def VR_PC_fv_mid_rgo : BitVec 64 := 0x1bec#64
def VR_PC_fv_u_loop : BitVec 64 := 0x1bfc#64
def VR_PC_fv_u_r : BitVec 64 := 0x1c34#64
def VR_PC_fv_u_m : BitVec 64 := 0x1c40#64
def VR_PC_ht_ver_tree : BitVec 64 := 0x1cd4#64
def VR_PC_hvt_ch : BitVec 64 := 0x1d28#64
def VR_PC_cs_1d2c_lt : BitVec 64 := 0x1d40#64
def VR_PC_cs_1d2c_eq : BitVec 64 := 0x1d48#64
def VR_PC_cs_1d2c_done : BitVec 64 := 0x1d4c#64
def VR_PC_hvt_pk : BitVec 64 := 0x1dc0#64
def VR_PC_hvt_cp : BitVec 64 := 0x1dfc#64
def VR_PC_hvt_zp : BitVec 64 := 0x1e18#64
def VR_PC_hvt_hpk : BitVec 64 := 0x1e24#64
def VR_PC_hvt_auth : BitVec 64 := 0x1e58#64
def VR_PC_hvt_merge : BitVec 64 := 0x1ea0#64
def VR_PC_hvt_r : BitVec 64 := 0x1ec4#64
def VR_PC_hvt_go : BitVec 64 := 0x1ed0#64
def VR_PC_hvt_done : BitVec 64 := 0x1f10#64

def VR_IDX_start : Nat := 0
def VR_LEN_start : Nat := 100
def VR_CODE_start : List (BitVec 32) := (verifyCode.drop 0).take 100
set_option maxRecDepth 100000 in
theorem codeAt_VR_start : CodeAt verifyImage VR_PC_start VR_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_start.toNat - 0x1000) / 4)).take VR_CODE_start.length = VR_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hout_red : Nat := 100
def VR_LEN_hout_red : Nat := 15
def VR_CODE_hout_red : List (BitVec 32) := (verifyCode.drop 100).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_hout_red : CodeAt verifyImage VR_PC_hout_red VR_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hout_red.toNat - 0x1000) / 4)).take VR_CODE_hout_red.length = VR_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_run_chain : Nat := 115
def VR_LEN_run_chain : Nat := 47
def VR_CODE_run_chain : List (BitVec 32) := (verifyCode.drop 115).take 47
set_option maxRecDepth 100000 in
theorem codeAt_VR_run_chain : CodeAt verifyImage VR_PC_run_chain VR_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_run_chain.toNat - 0x1000) / 4)).take VR_CODE_run_chain.length = VR_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hash_pair : Nat := 162
def VR_LEN_hash_pair : Nat := 20
def VR_CODE_hash_pair : List (BitVec 32) := (verifyCode.drop 162).take 20
set_option maxRecDepth 100000 in
theorem codeAt_VR_hash_pair : CodeAt verifyImage VR_PC_hash_pair VR_CODE_hash_pair :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hash_pair.toNat - 0x1000) / 4)).take VR_CODE_hash_pair.length = VR_CODE_hash_pair
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_read_narr : Nat := 182
def VR_LEN_read_narr : Nat := 7
def VR_CODE_read_narr : List (BitVec 32) := (verifyCode.drop 182).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_read_narr : CodeAt verifyImage VR_PC_read_narr VR_CODE_read_narr :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_read_narr.toNat - 0x1000) / 4)).take VR_CODE_read_narr.length = VR_CODE_read_narr
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_write_narr : Nat := 189
def VR_LEN_write_narr : Nat := 8
def VR_CODE_write_narr : List (BitVec 32) := (verifyCode.drop 189).take 8
set_option maxRecDepth 100000 in
theorem codeAt_VR_write_narr : CodeAt verifyImage VR_PC_write_narr VR_CODE_write_narr :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_write_narr.toNat - 0x1000) / 4)).take VR_CODE_write_narr.length = VR_CODE_write_narr
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_store_child : Nat := 197
def VR_LEN_store_child : Nat := 17
def VR_CODE_store_child : List (BitVec 32) := (verifyCode.drop 197).take 17
set_option maxRecDepth 100000 in
theorem codeAt_VR_store_child : CodeAt verifyImage VR_PC_store_child VR_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_store_child.toNat - 0x1000) / 4)).take VR_CODE_store_child.length = VR_CODE_store_child
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod_limbs : Nat := 214
def VR_LEN_divmod_limbs : Nat := 15
def VR_CODE_divmod_limbs : List (BitVec 32) := (verifyCode.drop 214).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod_limbs : CodeAt verifyImage VR_PC_divmod_limbs VR_CODE_divmod_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod_limbs.toNat - 0x1000) / 4)).take VR_CODE_divmod_limbs.length = VR_CODE_divmod_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_get_bits : Nat := 229
def VR_LEN_get_bits : Nat := 17
def VR_CODE_get_bits : List (BitVec 32) := (verifyCode.drop 229).take 17
set_option maxRecDepth 100000 in
theorem codeAt_VR_get_bits : CodeAt verifyImage VR_PC_get_bits VR_CODE_get_bits :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_get_bits.toNat - 0x1000) / 4)).take VR_CODE_get_bits.length = VR_CODE_get_bits
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_sig : Nat := 246
def VR_LEN_unpack_sig : Nat := 180
def VR_CODE_unpack_sig : List (BitVec 32) := (verifyCode.drop 246).take 180
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_sig : CodeAt verifyImage VR_PC_unpack_sig VR_CODE_unpack_sig :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_sig.toNat - 0x1000) / 4)).take VR_CODE_unpack_sig.length = VR_CODE_unpack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_check_hmsg : Nat := 426
def VR_LEN_check_hmsg : Nat := 29
def VR_CODE_check_hmsg : List (BitVec 32) := (verifyCode.drop 426).take 29
set_option maxRecDepth 100000 in
theorem codeAt_VR_check_hmsg : CodeAt verifyImage VR_PC_check_hmsg VR_CODE_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_check_hmsg.toNat - 0x1000) / 4)).take VR_CODE_check_hmsg.length = VR_CODE_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_extract_ranks : Nat := 455
def VR_LEN_extract_ranks : Nat := 29
def VR_CODE_extract_ranks : List (BitVec 32) := (verifyCode.drop 455).take 29
set_option maxRecDepth 100000 in
theorem codeAt_VR_extract_ranks : CodeAt verifyImage VR_PC_extract_ranks VR_CODE_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_extract_ranks.toNat - 0x1000) / 4)).take VR_CODE_extract_ranks.length = VR_CODE_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_decode_wots : Nat := 484
def VR_LEN_decode_wots : Nat := 61
def VR_CODE_decode_wots : List (BitVec 32) := (verifyCode.drop 484).take 61
set_option maxRecDepth 100000 in
theorem codeAt_VR_decode_wots : CodeAt verifyImage VR_PC_decode_wots VR_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_decode_wots.toNat - 0x1000) / 4)).take VR_CODE_decode_wots.length = VR_CODE_decode_wots
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_fts_ver_all : Nat := 545
def VR_LEN_fts_ver_all : Nat := 276
def VR_CODE_fts_ver_all : List (BitVec 32) := (verifyCode.drop 545).take 276
set_option maxRecDepth 100000 in
theorem codeAt_VR_fts_ver_all : CodeAt verifyImage VR_PC_fts_ver_all VR_CODE_fts_ver_all :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_fts_ver_all.toNat - 0x1000) / 4)).take VR_CODE_fts_ver_all.length = VR_CODE_fts_ver_all
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_ht_ver_tree : Nat := 821
def VR_LEN_ht_ver_tree : Nat := 152
def VR_CODE_ht_ver_tree : List (BitVec 32) := (verifyCode.drop 821).take 152
set_option maxRecDepth 100000 in
theorem codeAt_VR_ht_ver_tree : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_ht_ver_tree.toNat - 0x1000) / 4)).take VR_CODE_ht_ver_tree.length = VR_CODE_ht_ver_tree
      from rfl) ▸ List.take_prefix _ _⟩

/-! ## `signImage` -/

def SG_PC_start : BitVec 64 := 0x1000#64
def SG_PC_sg_hmsg_setup : BitVec 64 := 0x1080#64
def SG_PC_sg_hmsg_loop : BitVec 64 := 0x10b4#64
def SG_PC_sg_bad_chk : BitVec 64 := 0x1114#64
def SG_PC_sg_hmsg_next : BitVec 64 := 0x1130#64
def SG_PC_sg_hmsg_ok : BitVec 64 := 0x114c#64
def SG_PC_sg_ht_loop : BitVec 64 := 0x116c#64
def SG_PC_sg_ctr_loop : BitVec 64 := 0x1228#64
def SG_PC_sg_ctr_ok : BitVec 64 := 0x1278#64
def SG_PC_sg_ht_rej : BitVec 64 := 0x12dc#64
def SG_PC_sg_sh_ok : BitVec 64 := 0x1320#64
def SG_PC_sg_fail : BitVec 64 := 0x1374#64
def SG_PC_hout_red : BitVec 64 := 0x1380#64
def SG_PC_run_chain : BitVec 64 := 0x13bc#64
def SG_PC_rc_loop : BitVec 64 := 0x13e8#64
def SG_PC_rc_step1 : BitVec 64 := 0x144c#64
def SG_PC_rc_next : BitVec 64 := 0x1468#64
def SG_PC_rc_done : BitVec 64 := 0x1474#64
def SG_PC_hash_pair : BitVec 64 := 0x1478#64
def SG_PC_read_narr : BitVec 64 := 0x14c8#64
def SG_PC_write_narr : BitVec 64 := 0x14e4#64
def SG_PC_store_child : BitVec 64 := 0x1504#64
def SG_PC_sc_right : BitVec 64 := 0x152c#64
def SG_PC_muladd_limbs : BitVec 64 := 0x1548#64
def SG_PC_mal_loop : BitVec 64 := 0x1558#64
def SG_PC_put_bits : BitVec 64 := 0x1578#64
def SG_PC_pb_done : BitVec 64 := 0x15c8#64
def SG_PC_pack_sig : BitVec 64 := 0x15cc#64
def SG_PC_ps_zlimbs : BitVec 64 := 0x15fc#64
def SG_PC_ps_frem : BitVec 64 := 0x1610#64
def SG_PC_ps_fchunk : BitVec 64 := 0x1644#64
def SG_PC_ps_fin : BitVec 64 := 0x164c#64
def SG_PC_ps_fin_ch : BitVec 64 := 0x1688#64
def SG_PC_ps_fin_acc : BitVec 64 := 0x16a8#64
def SG_PC_ps_s1rem : BitVec 64 := 0x16e0#64
def SG_PC_ps_s1c : BitVec 64 := 0x1728#64
def SG_PC_ps_ctr : BitVec 64 := 0x1770#64
def SG_PC_ps_wlimbs : BitVec 64 := 0x17b0#64
def SG_PC_ps_wlo : BitVec 64 := 0x1838#64
def SG_PC_ps_wlo_s1 : BitVec 64 := 0x1870#64
def SG_PC_ps_wlo_ch : BitVec 64 := 0x1878#64
def SG_PC_ps_wlo_hi : BitVec 64 := 0x187c#64
def SG_PC_check_hmsg : BitVec 64 := 0x18bc#64
def SG_PC_chm_fail : BitVec 64 := 0x1928#64
def SG_PC_extract_ranks : BitVec 64 := 0x1930#64
def SG_PC_er_l1 : BitVec 64 := 0x195c#64
def SG_PC_er_l0 : BitVec 64 := 0x1988#64
def SG_PC_decode_wots : BitVec 64 := 0x19a4#64
def SG_PC_dw_wloop : BitVec 64 := 0x1a0c#64
def SG_PC_dw_dloop : BitVec 64 := 0x1a20#64
def SG_PC_dw_ns1 : BitVec 64 := 0x1a40#64
def SG_PC_dw_fail : BitVec 64 := 0x1a90#64
def SG_PC_fts_guard_opt : BitVec 64 := 0x1a98#64
def SG_PC_fgo_save : BitVec 64 := 0x1aa8#64
def SG_PC_fts_sign_all : BitVec 64 := 0x1afc#64
def SG_PC_fs_term_who : BitVec 64 := 0x1b7c#64
def SG_PC_fs_term_lf : BitVec 64 := 0x1b80#64
def SG_PC_fs_term_c : BitVec 64 := 0x1c0c#64
def SG_PC_fs_term_g : BitVec 64 := 0x1c20#64
def SG_PC_fs_term_j1 : BitVec 64 := 0x1cf4#64
def SG_PC_fs_row_loop : BitVec 64 := 0x1f74#64
def SG_PC_fs_ws_ok : BitVec 64 := 0x1f90#64
def SG_PC_fs_mid_who : BitVec 64 := 0x1fc8#64
def SG_PC_fs_mid_j2 : BitVec 64 := 0x1fcc#64
def SG_PC_fs_mid_j1 : BitVec 64 := 0x2140#64
def SG_PC_fs_mid_rgo : BitVec 64 := 0x23b4#64
def SG_PC_fs_u_lvl : BitVec 64 := 0x2414#64
def SG_PC_fs_u_pair : BitVec 64 := 0x243c#64
def SG_PC_ht_build_leaf : BitVec 64 := 0x253c#64
def SG_PC_hbl_loop : BitVec 64 := 0x256c#64
def SG_PC_hbl_cached : BitVec 64 := 0x260c#64
def SG_PC_hbl_have_seed : BitVec 64 := 0x2620#64
def SG_PC_cs_2680_lt : BitVec 64 := 0x2694#64
def SG_PC_cs_2680_eq : BitVec 64 := 0x269c#64
def SG_PC_cs_2680_done : BitVec 64 := 0x26a0#64
def SG_PC_hbl_nontgt : BitVec 64 := 0x2700#64
def SG_PC_hbl_store_ep : BitVec 64 := 0x270c#64
def SG_PC_hbl_next : BitVec 64 := 0x2738#64
def SG_PC_hbl_pk : BitVec 64 := 0x2748#64
def SG_PC_hbl_do_pk : BitVec 64 := 0x2768#64
def SG_PC_hbl_cp : BitVec 64 := 0x27ac#64
def SG_PC_hbl_zpad : BitVec 64 := 0x27c8#64
def SG_PC_hbl_hash_pk : BitVec 64 := 0x27d4#64
def SG_PC_hbl_ret : BitVec 64 := 0x27f8#64
def SG_PC_ht_sub : BitVec 64 := 0x2808#64
def SG_PC_hts_real_leaf : BitVec 64 := 0x28d8#64
def SG_PC_hts_rec : BitVec 64 := 0x28e8#64
def SG_PC_hts_chk_r : BitVec 64 := 0x297c#64
def SG_PC_hts_after_auth : BitVec 64 := 0x298c#64
def SG_PC_hts_chk_skip : BitVec 64 := 0x29b8#64
def SG_PC_hts_merge : BitVec 64 := 0x29d8#64
def SG_PC_hts_ret : BitVec 64 := 0x2a0c#64

def SG_IDX_start : Nat := 0
def SG_LEN_start : Nat := 224
def SG_CODE_start : List (BitVec 32) := (signCode.drop 0).take 224
set_option maxRecDepth 100000 in
theorem codeAt_SG_start : CodeAt signImage SG_PC_start SG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_start.toNat - 0x1000) / 4)).take SG_CODE_start.length = SG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hout_red : Nat := 224
def SG_LEN_hout_red : Nat := 15
def SG_CODE_hout_red : List (BitVec 32) := (signCode.drop 224).take 15
set_option maxRecDepth 100000 in
theorem codeAt_SG_hout_red : CodeAt signImage SG_PC_hout_red SG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hout_red.toNat - 0x1000) / 4)).take SG_CODE_hout_red.length = SG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_run_chain : Nat := 239
def SG_LEN_run_chain : Nat := 47
def SG_CODE_run_chain : List (BitVec 32) := (signCode.drop 239).take 47
set_option maxRecDepth 100000 in
theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain SG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_run_chain.toNat - 0x1000) / 4)).take SG_CODE_run_chain.length = SG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hash_pair : Nat := 286
def SG_LEN_hash_pair : Nat := 20
def SG_CODE_hash_pair : List (BitVec 32) := (signCode.drop 286).take 20
set_option maxRecDepth 100000 in
theorem codeAt_SG_hash_pair : CodeAt signImage SG_PC_hash_pair SG_CODE_hash_pair :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hash_pair.toNat - 0x1000) / 4)).take SG_CODE_hash_pair.length = SG_CODE_hash_pair
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_read_narr : Nat := 306
def SG_LEN_read_narr : Nat := 7
def SG_CODE_read_narr : List (BitVec 32) := (signCode.drop 306).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_read_narr : CodeAt signImage SG_PC_read_narr SG_CODE_read_narr :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_read_narr.toNat - 0x1000) / 4)).take SG_CODE_read_narr.length = SG_CODE_read_narr
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_write_narr : Nat := 313
def SG_LEN_write_narr : Nat := 8
def SG_CODE_write_narr : List (BitVec 32) := (signCode.drop 313).take 8
set_option maxRecDepth 100000 in
theorem codeAt_SG_write_narr : CodeAt signImage SG_PC_write_narr SG_CODE_write_narr :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_write_narr.toNat - 0x1000) / 4)).take SG_CODE_write_narr.length = SG_CODE_write_narr
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_store_child : Nat := 321
def SG_LEN_store_child : Nat := 17
def SG_CODE_store_child : List (BitVec 32) := (signCode.drop 321).take 17
set_option maxRecDepth 100000 in
theorem codeAt_SG_store_child : CodeAt signImage SG_PC_store_child SG_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_store_child.toNat - 0x1000) / 4)).take SG_CODE_store_child.length = SG_CODE_store_child
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_muladd_limbs : Nat := 338
def SG_LEN_muladd_limbs : Nat := 12
def SG_CODE_muladd_limbs : List (BitVec 32) := (signCode.drop 338).take 12
set_option maxRecDepth 100000 in
theorem codeAt_SG_muladd_limbs : CodeAt signImage SG_PC_muladd_limbs SG_CODE_muladd_limbs :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_muladd_limbs.toNat - 0x1000) / 4)).take SG_CODE_muladd_limbs.length = SG_CODE_muladd_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_put_bits : Nat := 350
def SG_LEN_put_bits : Nat := 21
def SG_CODE_put_bits : List (BitVec 32) := (signCode.drop 350).take 21
set_option maxRecDepth 100000 in
theorem codeAt_SG_put_bits : CodeAt signImage SG_PC_put_bits SG_CODE_put_bits :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_put_bits.toNat - 0x1000) / 4)).take SG_CODE_put_bits.length = SG_CODE_put_bits
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_pack_sig : Nat := 371
def SG_LEN_pack_sig : Nat := 188
def SG_CODE_pack_sig : List (BitVec 32) := (signCode.drop 371).take 188
set_option maxRecDepth 100000 in
theorem codeAt_SG_pack_sig : CodeAt signImage SG_PC_pack_sig SG_CODE_pack_sig :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_pack_sig.toNat - 0x1000) / 4)).take SG_CODE_pack_sig.length = SG_CODE_pack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_check_hmsg : Nat := 559
def SG_LEN_check_hmsg : Nat := 29
def SG_CODE_check_hmsg : List (BitVec 32) := (signCode.drop 559).take 29
set_option maxRecDepth 100000 in
theorem codeAt_SG_check_hmsg : CodeAt signImage SG_PC_check_hmsg SG_CODE_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_check_hmsg.toNat - 0x1000) / 4)).take SG_CODE_check_hmsg.length = SG_CODE_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_extract_ranks : Nat := 588
def SG_LEN_extract_ranks : Nat := 29
def SG_CODE_extract_ranks : List (BitVec 32) := (signCode.drop 588).take 29
set_option maxRecDepth 100000 in
theorem codeAt_SG_extract_ranks : CodeAt signImage SG_PC_extract_ranks SG_CODE_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_extract_ranks.toNat - 0x1000) / 4)).take SG_CODE_extract_ranks.length = SG_CODE_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_decode_wots : Nat := 617
def SG_LEN_decode_wots : Nat := 61
def SG_CODE_decode_wots : List (BitVec 32) := (signCode.drop 617).take 61
set_option maxRecDepth 100000 in
theorem codeAt_SG_decode_wots : CodeAt signImage SG_PC_decode_wots SG_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_decode_wots.toNat - 0x1000) / 4)).take SG_CODE_decode_wots.length = SG_CODE_decode_wots
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_fts_guard_opt : Nat := 678
def SG_LEN_fts_guard_opt : Nat := 25
def SG_CODE_fts_guard_opt : List (BitVec 32) := (signCode.drop 678).take 25
set_option maxRecDepth 100000 in
theorem codeAt_SG_fts_guard_opt : CodeAt signImage SG_PC_fts_guard_opt SG_CODE_fts_guard_opt :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_fts_guard_opt.toNat - 0x1000) / 4)).take SG_CODE_fts_guard_opt.length = SG_CODE_fts_guard_opt
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_fts_sign_all : Nat := 703
def SG_LEN_fts_sign_all : Nat := 656
def SG_CODE_fts_sign_all : List (BitVec 32) := (signCode.drop 703).take 656
set_option maxRecDepth 100000 in
theorem codeAt_SG_fts_sign_all : CodeAt signImage SG_PC_fts_sign_all SG_CODE_fts_sign_all :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_fts_sign_all.toNat - 0x1000) / 4)).take SG_CODE_fts_sign_all.length = SG_CODE_fts_sign_all
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_leaf : Nat := 1359
def SG_LEN_ht_build_leaf : Nat := 179
def SG_CODE_ht_build_leaf : List (BitVec 32) := (signCode.drop 1359).take 179
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_build_leaf : CodeAt signImage SG_PC_ht_build_leaf SG_CODE_ht_build_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_leaf.toNat - 0x1000) / 4)).take SG_CODE_ht_build_leaf.length = SG_CODE_ht_build_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_sub : Nat := 1538
def SG_LEN_ht_sub : Nat := 132
def SG_CODE_ht_sub : List (BitVec 32) := (signCode.drop 1538).take 132
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_sub : CodeAt signImage SG_PC_ht_sub SG_CODE_ht_sub :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_sub.toNat - 0x1000) / 4)).take SG_CODE_ht_sub.length = SG_CODE_ht_sub
      from rfl) ▸ List.take_prefix _ _⟩

/-! ## Word-for-word shared subroutine identities across images -/

set_option maxRecDepth 100000 in
theorem VR_CODE_hout_red_eq_KG : VR_CODE_hout_red = KG_CODE_hout_red := by decide
set_option maxRecDepth 100000 in
theorem SG_CODE_hout_red_eq_KG : SG_CODE_hout_red = KG_CODE_hout_red := by decide
set_option maxRecDepth 100000 in
theorem VR_CODE_run_chain_eq_KG : VR_CODE_run_chain = KG_CODE_run_chain := by decide
set_option maxRecDepth 100000 in
theorem SG_CODE_run_chain_eq_KG : SG_CODE_run_chain = KG_CODE_run_chain := by decide
set_option maxRecDepth 100000 in
theorem VR_CODE_hash_pair_eq_KG : VR_CODE_hash_pair = KG_CODE_hash_pair := by decide
set_option maxRecDepth 100000 in
theorem SG_CODE_hash_pair_eq_KG : SG_CODE_hash_pair = KG_CODE_hash_pair := by decide
set_option maxRecDepth 100000 in
theorem SG_CODE_read_narr_eq_VR : SG_CODE_read_narr = VR_CODE_read_narr := by decide
set_option maxRecDepth 100000 in
theorem SG_CODE_write_narr_eq_VR : SG_CODE_write_narr = VR_CODE_write_narr := by decide
set_option maxRecDepth 100000 in
theorem SG_CODE_store_child_eq_VR : SG_CODE_store_child = VR_CODE_store_child := by decide
set_option maxRecDepth 100000 in
theorem SG_CODE_check_hmsg_eq_VR : SG_CODE_check_hmsg = VR_CODE_check_hmsg := by decide
set_option maxRecDepth 100000 in
theorem SG_CODE_extract_ranks_eq_VR : SG_CODE_extract_ranks = VR_CODE_extract_ranks := by decide
set_option maxRecDepth 100000 in
theorem SG_CODE_decode_wots_eq_VR : SG_CODE_decode_wots = VR_CODE_decode_wots := by decide

end ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
