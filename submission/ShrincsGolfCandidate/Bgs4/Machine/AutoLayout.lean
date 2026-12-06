import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.Rv

/-!
# Auto-generated 9L5 Layout, Basic Blocks, and Call Sites
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.AutoLayout

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Bgs4.Machine.Images ShrincsGolfCandidate.Bgs4.Machine.Rv

def KG_WORDS : Nat := 363
set_option maxRecDepth 100000 in
theorem KG_WORDS_eq : keygenCode.length = KG_WORDS := by decide
def KG_PC_start : BitVec 64 := 0x1000#64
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

def KG_BB_start_0 : Nat × Nat := (0, 11)  -- straight @ +0
def KG_BB_start_1 : Nat × Nat := (11, 1)  -- call @ +11
def KG_BB_start_2 : Nat × Nat := (12, 7)  -- straight @ +12
def KG_BB_start_3 : Nat × Nat := (19, 1)  -- ecall @ +19
def KG_BB_run_chain_0 : Nat × Nat := (20, 1)  -- branch-terminated @ +0
def KG_BB_run_chain_1 : Nat × Nat := (21, 12)  -- straight @ +1
def KG_BB_run_chain_2 : Nat × Nat := (33, 10)  -- straight @ +13
def KG_BB_run_chain_3 : Nat × Nat := (43, 1)  -- ecall @ +23
def KG_BB_run_chain_4 : Nat × Nat := (44, 5)  -- branch-terminated @ +24
def KG_BB_run_chain_5 : Nat × Nat := (49, 1)  -- straight @ +29
def KG_BB_run_chain_6 : Nat × Nat := (50, 9)  -- branch-terminated @ +30
def KG_BB_run_chain_7 : Nat × Nat := (59, 1)  -- ret @ +39
def KG_BB_hout_red_0 : Nat × Nat := (60, 14)  -- straight @ +0
def KG_BB_hout_red_1 : Nat × Nat := (74, 1)  -- ret @ +14
def KG_BB_write_sig_node_0 : Nat × Nat := (75, 6)  -- straight @ +0
def KG_BB_write_sig_node_1 : Nat × Nat := (81, 1)  -- ret @ +6
def KG_BB_ht_build_tree_0 : Nat × Nat := (82, 10)  -- straight @ +0
def KG_BB_ht_build_tree_1 : Nat × Nat := (92, 6)  -- branch-terminated @ +10
def KG_BB_ht_build_tree_2 : Nat × Nat := (98, 2)  -- straight @ +16
def KG_BB_ht_build_tree_3 : Nat × Nat := (100, 2)  -- branch-terminated @ +18
def KG_BB_ht_build_tree_4 : Nat × Nat := (102, 24)  -- straight @ +20
def KG_BB_ht_build_tree_5 : Nat × Nat := (126, 1)  -- ecall @ +44
def KG_BB_ht_build_tree_6 : Nat × Nat := (127, 10)  -- straight @ +45
def KG_BB_ht_build_tree_7 : Nat × Nat := (137, 1)  -- j @ +55
def KG_BB_ht_build_tree_8 : Nat × Nat := (138, 4)  -- straight @ +56
def KG_BB_ht_build_tree_9 : Nat × Nat := (142, 8)  -- branch-terminated @ +60
def KG_BB_ht_build_tree_10 : Nat × Nat := (150, 7)  -- straight @ +68
def KG_BB_ht_build_tree_11 : Nat × Nat := (157, 1)  -- call @ +75
def KG_BB_ht_build_tree_12 : Nat × Nat := (158, 4)  -- branch-terminated @ +76
def KG_BB_ht_build_tree_13 : Nat × Nat := (162, 3)  -- straight @ +80
def KG_BB_ht_build_tree_14 : Nat × Nat := (165, 1)  -- call @ +83
def KG_BB_ht_build_tree_15 : Nat × Nat := (166, 2)  -- branch-terminated @ +84
def KG_BB_ht_build_tree_16 : Nat × Nat := (168, 7)  -- straight @ +86
def KG_BB_ht_build_tree_17 : Nat × Nat := (175, 1)  -- call @ +93
def KG_BB_ht_build_tree_18 : Nat × Nat := (176, 1)  -- j @ +94
def KG_BB_ht_build_tree_19 : Nat × Nat := (177, 2)  -- straight @ +95
def KG_BB_ht_build_tree_20 : Nat × Nat := (179, 1)  -- call @ +97
def KG_BB_ht_build_tree_21 : Nat × Nat := (180, 10)  -- branch-terminated @ +98
def KG_BB_ht_build_tree_22 : Nat × Nat := (190, 1)  -- branch-terminated @ +108
def KG_BB_ht_build_tree_23 : Nat × Nat := (191, 2)  -- branch-terminated @ +109
def KG_BB_ht_build_tree_24 : Nat × Nat := (193, 14)  -- straight @ +111
def KG_BB_ht_build_tree_25 : Nat × Nat := (207, 6)  -- branch-terminated @ +125
def KG_BB_ht_build_tree_26 : Nat × Nat := (213, 5)  -- branch-terminated @ +131
def KG_BB_ht_build_tree_27 : Nat × Nat := (218, 3)  -- branch-terminated @ +136
def KG_BB_ht_build_tree_28 : Nat × Nat := (221, 4)  -- straight @ +139
def KG_BB_ht_build_tree_29 : Nat × Nat := (225, 1)  -- ecall @ +143
def KG_BB_ht_build_tree_30 : Nat × Nat := (226, 1)  -- straight @ +144
def KG_BB_ht_build_tree_31 : Nat × Nat := (227, 1)  -- call @ +145
def KG_BB_ht_build_tree_32 : Nat × Nat := (228, 1)  -- j @ +146
def KG_BB_ht_build_tree_33 : Nat × Nat := (229, 3)  -- straight @ +147
def KG_BB_ht_build_tree_34 : Nat × Nat := (232, 2)  -- straight @ +150
def KG_BB_ht_build_tree_35 : Nat × Nat := (234, 1)  -- branch-terminated @ +152
def KG_BB_ht_build_tree_36 : Nat × Nat := (235, 1)  -- branch-terminated @ +153
def KG_BB_ht_build_tree_37 : Nat × Nat := (236, 3)  -- branch-terminated @ +154
def KG_BB_ht_build_tree_38 : Nat × Nat := (239, 1)  -- straight @ +157
def KG_BB_ht_build_tree_39 : Nat × Nat := (240, 1)  -- call @ +158
def KG_BB_ht_build_tree_40 : Nat × Nat := (241, 1)  -- branch-terminated @ +159
def KG_BB_ht_build_tree_41 : Nat × Nat := (242, 2)  -- branch-terminated @ +160
def KG_BB_ht_build_tree_42 : Nat × Nat := (244, 7)  -- straight @ +162
def KG_BB_ht_build_tree_43 : Nat × Nat := (251, 1)  -- j @ +169
def KG_BB_ht_build_tree_44 : Nat × Nat := (252, 10)  -- branch-terminated @ +170
def KG_BB_ht_build_tree_45 : Nat × Nat := (262, 2)  -- branch-terminated @ +180
def KG_BB_ht_build_tree_46 : Nat × Nat := (264, 8)  -- straight @ +182
def KG_BB_ht_build_tree_47 : Nat × Nat := (272, 1)  -- j @ +190
def KG_BB_ht_build_tree_48 : Nat × Nat := (273, 2)  -- branch-terminated @ +191
def KG_BB_ht_build_tree_49 : Nat × Nat := (275, 3)  -- branch-terminated @ +193
def KG_BB_ht_build_tree_50 : Nat × Nat := (278, 4)  -- straight @ +196
def KG_BB_ht_build_tree_51 : Nat × Nat := (282, 1)  -- j @ +200
def KG_BB_ht_build_tree_52 : Nat × Nat := (283, 25)  -- straight @ +201
def KG_BB_ht_build_tree_53 : Nat × Nat := (308, 1)  -- ecall @ +226
def KG_BB_ht_build_tree_54 : Nat × Nat := (309, 1)  -- straight @ +227
def KG_BB_ht_build_tree_55 : Nat × Nat := (310, 1)  -- call @ +228
def KG_BB_ht_build_tree_56 : Nat × Nat := (311, 1)  -- straight @ +229
def KG_BB_ht_build_tree_57 : Nat × Nat := (312, 1)  -- j @ +230
def KG_BB_ht_build_tree_58 : Nat × Nat := (313, 2)  -- branch-terminated @ +231
def KG_BB_ht_build_tree_59 : Nat × Nat := (315, 6)  -- straight @ +233
def KG_BB_ht_build_tree_60 : Nat × Nat := (321, 1)  -- ret @ +239
def KG_BB_hbt_pad_leaf_0 : Nat × Nat := (322, 21)  -- straight @ +0
def KG_BB_hbt_pad_leaf_1 : Nat × Nat := (343, 1)  -- ecall @ +21
def KG_BB_hbt_pad_leaf_2 : Nat × Nat := (344, 14)  -- straight @ +22
def KG_BB_hbt_pad_leaf_3 : Nat × Nat := (358, 3)  -- branch-terminated @ +36
def KG_BB_hbt_pad_leaf_4 : Nat × Nat := (361, 1)  -- straight @ +39
def KG_BB_hbt_pad_leaf_5 : Nat × Nat := (362, 1)  -- j @ +40

def KG_CALL_start_ht_build_tree : Nat := 11
def KG_CALLPC_start_ht_build_tree : BitVec 64 := 0x102c#64
def KG_CALL_ht_build_tree_run_chain_1 : Nat := 157
def KG_CALLPC_ht_build_tree_run_chain_1 : BitVec 64 := 0x1274#64
def KG_CALL_ht_build_tree_write_sig_node_1 : Nat := 165
def KG_CALLPC_ht_build_tree_write_sig_node_1 : BitVec 64 := 0x1294#64
def KG_CALL_ht_build_tree_run_chain_2 : Nat := 175
def KG_CALLPC_ht_build_tree_run_chain_2 : BitVec 64 := 0x12bc#64
def KG_CALL_ht_build_tree_run_chain_3 : Nat := 179
def KG_CALLPC_ht_build_tree_run_chain_3 : BitVec 64 := 0x12cc#64
def KG_CALL_ht_build_tree_hout_red_1 : Nat := 227
def KG_CALLPC_ht_build_tree_hout_red_1 : BitVec 64 := 0x138c#64
def KG_CALL_ht_build_tree_write_sig_node_2 : Nat := 240
def KG_CALLPC_ht_build_tree_write_sig_node_2 : BitVec 64 := 0x13c0#64
def KG_CALL_ht_build_tree_hout_red_2 : Nat := 310
def KG_CALLPC_ht_build_tree_hout_red_2 : BitVec 64 := 0x14d8#64

theorem KG_PC_start_eq_images : KG_PC_start = Images.KG_PC_start := rfl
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

def SG_WORDS : Nat := 1499
set_option maxRecDepth 100000 in
theorem SG_WORDS_eq : signCode.length = SG_WORDS := by decide
def SG_PC_start : BitVec 64 := 0x1000#64
def SG_PC_sign_hmsg_setup : BitVec 64 := 0x1070#64
def SG_PC_sign_hmsg_loop : BitVec 64 := 0x10a0#64
def SG_PC_sign_hmsg_next : BitVec 64 := 0x10d0#64
def SG_PC_sign_fail : BitVec 64 := 0x10ec#64
def SG_PC_sign_reject : BitVec 64 := 0x10f8#64
def SG_PC_sign_hmsg_ok : BitVec 64 := 0x1118#64
def SG_PC_sign_bgs_layer : BitVec 64 := 0x116c#64
def SG_PC_bo_l1 : BitVec 64 := 0x11c0#64
def SG_PC_bo_top : BitVec 64 := 0x11dc#64
def SG_PC_bo_leaf : BitVec 64 := 0x11e4#64
def SG_PC_sign_bgs_tau : BitVec 64 := 0x11fc#64
def SG_PC_sbt_not_open : BitVec 64 := 0x1210#64
def SG_PC_sbl_swap_rcur : BitVec 64 := 0x1244#64
def SG_PC_sbl_next : BitVec 64 := 0x1248#64
def SG_PC_sign_u_level : BitVec 64 := 0x1260#64
def SG_PC_sign_u_pair : BitVec 64 := 0x1290#64
def SG_PC_sign_u_merged : BitVec 64 := 0x1320#64
def SG_PC_sign_ht_loop : BitVec 64 := 0x135c#64
def SG_PC_sign_hwots_loop : BitVec 64 := 0x13f8#64
def SG_PC_sign_hwots_ok : BitVec 64 := 0x1424#64
def SG_PC_init_tables : BitVec 64 := 0x1488#64
def SG_PC_bgs_build_dp : BitVec 64 := 0x1580#64
def SG_PC_bdp_z : BitVec 64 := 0x158c#64
def SG_PC_bdp_m : BitVec 64 := 0x15b8#64
def SG_PC_bdp_s : BitVec 64 := 0x15c8#64
def SG_PC_bdp_d : BitVec 64 := 0x15d0#64
def SG_PC_bdp_d_end : BitVec 64 := 0x15fc#64
def SG_PC_bgs_unrank : BitVec 64 := 0x1624#64
def SG_PC_bu_j : BitVec 64 := 0x1648#64
def SG_PC_bu_d : BitVec 64 := 0x1654#64
def SG_PC_bu_found : BitVec 64 := 0x1684#64
def SG_PC_bgs_check_hmsg : BitVec 64 := 0x16a0#64
def SG_PC_bch_fail : BitVec 64 := 0x1730#64
def SG_PC_bgs_extract_ranks : BitVec 64 := 0x1738#64
def SG_PC_ber_m : BitVec 64 := 0x17a8#64
def SG_PC_decode_wots : BitVec 64 := 0x17d0#64
def SG_PC_dw_lim_ok : BitVec 64 := 0x1814#64
def SG_PC_dw_red : BitVec 64 := 0x1828#64
def SG_PC_dw_red_ns : BitVec 64 := 0x1834#64
def SG_PC_dw_red_done : BitVec 64 := 0x183c#64
def SG_PC_dw_fail : BitVec 64 := 0x18c0#64
def SG_PC_run_chain : BitVec 64 := 0x18cc#64
def SG_PC_rc_loop : BitVec 64 := 0x1900#64
def SG_PC_rc_red : BitVec 64 := 0x1944#64
def SG_PC_rc_done : BitVec 64 := 0x1968#64
def SG_PC_hout_red : BitVec 64 := 0x1998#64
def SG_PC_write_sig_node : BitVec 64 := 0x19d4#64
def SG_PC_read_sig_node : BitVec 64 := 0x19f0#64
def SG_PC_bgs_edge_guard : BitVec 64 := 0x1a58#64
def SG_PC_beg_full : BitVec 64 := 0x1ac0#64
def SG_PC_bgs_build_owner : BitVec 64 := 0x1adc#64
def SG_PC_bbo_leaf : BitVec 64 := 0x1b04#64
def SG_PC_bbo_odd : BitVec 64 := 0x1b78#64
def SG_PC_bbo_seed_ok : BitVec 64 := 0x1b88#64
def SG_PC_bbo_lg_call : BitVec 64 := 0x1bd4#64
def SG_PC_bbo_lf_done : BitVec 64 := 0x1c48#64
def SG_PC_bbo_climb : BitVec 64 := 0x1c50#64
def SG_PC_bbo_no_sib : BitVec 64 := 0x1c7c#64
def SG_PC_bbo_push : BitVec 64 := 0x1d4c#64
def SG_PC_ht_build_tree : BitVec 64 := 0x1d94#64
def SG_PC_hbt_leaf_loop : BitVec 64 := 0x1dbc#64
def SG_PC_hbt_chain_loop : BitVec 64 := 0x1ddc#64
def SG_PC_hbt_odd : BitVec 64 := 0x1e74#64
def SG_PC_hbt_seed_ok : BitVec 64 := 0x1e84#64
def SG_PC_hbt_ci_done : BitVec 64 := 0x1ee0#64
def SG_PC_hbt_full_chain : BitVec 64 := 0x1f10#64
def SG_PC_hbt_chain_done : BitVec 64 := 0x1f1c#64
def SG_PC_hbt_wl : BitVec 64 := 0x1f50#64
def SG_PC_hbt_cp : BitVec 64 := 0x1f88#64
def SG_PC_hbt_zp : BitVec 64 := 0x1fb4#64
def SG_PC_hbt_zp_done : BitVec 64 := 0x1fc0#64
def SG_PC_hbt_zero_leaf : BitVec 64 := 0x1fe0#64
def SG_PC_hbt_leaf_ready : BitVec 64 := 0x1fec#64
def SG_PC_hbt_climb : BitVec 64 := 0x1ff4#64
def SG_PC_hbt_no_auth : BitVec 64 := 0x2010#64
def SG_PC_hbt_merge : BitVec 64 := 0x203c#64
def SG_PC_hbt_mhash : BitVec 64 := 0x2090#64
def SG_PC_hbt_mh_go : BitVec 64 := 0x20b8#64
def SG_PC_hbt_next_leaf : BitVec 64 := 0x2130#64
def SG_PC_hbt_tree_done : BitVec 64 := 0x2138#64
def SG_PC_muladd_limbs : BitVec 64 := 0x2154#64
def SG_PC_mal_loop : BitVec 64 := 0x2160#64
def SG_PC_put_bits : BitVec 64 := 0x2184#64
def SG_PC_pack_sig : BitVec 64 := 0x21d4#64
def SG_PC_ps_z : BitVec 64 := 0x21e8#64
def SG_PC_ps_hor : BitVec 64 := 0x21fc#64
def SG_PC_ps_hor_next : BitVec 64 := 0x2244#64
def SG_PC_ps_ctr : BitVec 64 := 0x2250#64
def SG_PC_ps_cp_l : BitVec 64 := 0x2284#64
def SG_PC_ps_raw : BitVec 64 := 0x22b0#64
def SG_PC_ps_raw_r : BitVec 64 := 0x22f8#64
def SG_PC_ps_raw_next : BitVec 64 := 0x230c#64
def SG_PC_ps_out : BitVec 64 := 0x2324#64
def SG_PC_memo_hmsg : BitVec 64 := 0x2348#64
def SG_PC_mh_bad : BitVec 64 := 0x23a8#64
def SG_PC_mh_ret : BitVec 64 := 0x23ac#64
def SG_PC_memo_reject : BitVec 64 := 0x23b4#64
def SG_PC_mr_do_mark : BitVec 64 := 0x23c8#64
def SG_PC_mr_no_mark : BitVec 64 := 0x23e8#64
def SG_PC_mr_inc : BitVec 64 := 0x23fc#64
def SG_PC_hbt_pad_leaf : BitVec 64 := 0x2408#64
def SG_PC_hpl_zero : BitVec 64 := 0x2498#64
def SG_PC_ecall_hash_zero : BitVec 64 := 0x196c#64
def SG_PC_ecall_hash_nozero : BitVec 64 := 0x1974#64
def SG_PC_ecall_hash_red : BitVec 64 := 0x1990#64
def SG_PC_bbo_call_edge : BitVec 64 := 0x1a0c#64
def SG_PC_sel_decode : BitVec 64 := 0x24ac#64
def SG_PC_gx : BitVec 64 := 0x2528#64
def SG_PC_gtree : BitVec 64 := 0x2570#64
def SG_PC_gcp : BitVec 64 := 0x2580#64
def SG_PC_gl3 : BitVec 64 := 0x25e0#64
def SG_PC_gcpk : BitVec 64 := 0x2608#64
def SG_PC_ttab : BitVec 64 := 0x2638#64
def SG_PC_gleaft : BitVec 64 := 0x2748#64

def SG_IDX_start : Nat := 0
def SG_LEN_start : Nat := 290
def SG_CODE_start : List (BitVec 32) := (signCode.drop 0).take 290
set_option maxRecDepth 100000 in
theorem codeAt_SG_start : CodeAt signImage SG_PC_start SG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_start.toNat - 0x1000) / 4)).take SG_CODE_start.length = SG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_init_tables : Nat := 290
def SG_LEN_init_tables : Nat := 62
def SG_CODE_init_tables : List (BitVec 32) := (signCode.drop 290).take 62
set_option maxRecDepth 100000 in
theorem codeAt_SG_init_tables : CodeAt signImage SG_PC_init_tables SG_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_init_tables.toNat - 0x1000) / 4)).take SG_CODE_init_tables.length = SG_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_dp : Nat := 352
def SG_LEN_bgs_build_dp : Nat := 41
def SG_CODE_bgs_build_dp : List (BitVec 32) := (signCode.drop 352).take 41
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_dp : CodeAt signImage SG_PC_bgs_build_dp SG_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_dp.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_dp.length = SG_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_unrank : Nat := 393
def SG_LEN_bgs_unrank : Nat := 31
def SG_CODE_bgs_unrank : List (BitVec 32) := (signCode.drop 393).take 31
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_unrank : CodeAt signImage SG_PC_bgs_unrank SG_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_unrank.toNat - 0x1000) / 4)).take SG_CODE_bgs_unrank.length = SG_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_check_hmsg : Nat := 424
def SG_LEN_bgs_check_hmsg : Nat := 38
def SG_CODE_bgs_check_hmsg : List (BitVec 32) := (signCode.drop 424).take 38
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_check_hmsg : CodeAt signImage SG_PC_bgs_check_hmsg SG_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take SG_CODE_bgs_check_hmsg.length = SG_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_extract_ranks : Nat := 462
def SG_LEN_bgs_extract_ranks : Nat := 38
def SG_CODE_bgs_extract_ranks : List (BitVec 32) := (signCode.drop 462).take 38
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_extract_ranks : CodeAt signImage SG_PC_bgs_extract_ranks SG_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take SG_CODE_bgs_extract_ranks.length = SG_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_decode_wots : Nat := 500
def SG_LEN_decode_wots : Nat := 63
def SG_CODE_decode_wots : List (BitVec 32) := (signCode.drop 500).take 63
set_option maxRecDepth 100000 in
theorem codeAt_SG_decode_wots : CodeAt signImage SG_PC_decode_wots SG_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_decode_wots.toNat - 0x1000) / 4)).take SG_CODE_decode_wots.length = SG_CODE_decode_wots
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_run_chain : Nat := 563
def SG_LEN_run_chain : Nat := 40
def SG_CODE_run_chain : List (BitVec 32) := (signCode.drop 563).take 40
set_option maxRecDepth 100000 in
theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain SG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_run_chain.toNat - 0x1000) / 4)).take SG_CODE_run_chain.length = SG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ecall_hash_zero : Nat := 603
def SG_LEN_ecall_hash_zero : Nat := 11
def SG_CODE_ecall_hash_zero : List (BitVec 32) := (signCode.drop 603).take 11
set_option maxRecDepth 100000 in
theorem codeAt_SG_ecall_hash_zero : CodeAt signImage SG_PC_ecall_hash_zero SG_CODE_ecall_hash_zero :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ecall_hash_zero.toNat - 0x1000) / 4)).take SG_CODE_ecall_hash_zero.length = SG_CODE_ecall_hash_zero
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hout_red : Nat := 614
def SG_LEN_hout_red : Nat := 15
def SG_CODE_hout_red : List (BitVec 32) := (signCode.drop 614).take 15
set_option maxRecDepth 100000 in
theorem codeAt_SG_hout_red : CodeAt signImage SG_PC_hout_red SG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hout_red.toNat - 0x1000) / 4)).take SG_CODE_hout_red.length = SG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_write_sig_node : Nat := 629
def SG_LEN_write_sig_node : Nat := 7
def SG_CODE_write_sig_node : List (BitVec 32) := (signCode.drop 629).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_write_sig_node : CodeAt signImage SG_PC_write_sig_node SG_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_write_sig_node.toNat - 0x1000) / 4)).take SG_CODE_write_sig_node.length = SG_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_read_sig_node : Nat := 636
def SG_LEN_read_sig_node : Nat := 7
def SG_CODE_read_sig_node : List (BitVec 32) := (signCode.drop 636).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_read_sig_node : CodeAt signImage SG_PC_read_sig_node SG_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_read_sig_node.toNat - 0x1000) / 4)).take SG_CODE_read_sig_node.length = SG_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bbo_call_edge : Nat := 643
def SG_LEN_bbo_call_edge : Nat := 19
def SG_CODE_bbo_call_edge : List (BitVec 32) := (signCode.drop 643).take 19
set_option maxRecDepth 100000 in
theorem codeAt_SG_bbo_call_edge : CodeAt signImage SG_PC_bbo_call_edge SG_CODE_bbo_call_edge :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bbo_call_edge.toNat - 0x1000) / 4)).take SG_CODE_bbo_call_edge.length = SG_CODE_bbo_call_edge
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_edge_guard : Nat := 662
def SG_LEN_bgs_edge_guard : Nat := 33
def SG_CODE_bgs_edge_guard : List (BitVec 32) := (signCode.drop 662).take 33
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_edge_guard : CodeAt signImage SG_PC_bgs_edge_guard SG_CODE_bgs_edge_guard :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_edge_guard.toNat - 0x1000) / 4)).take SG_CODE_bgs_edge_guard.length = SG_CODE_bgs_edge_guard
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_owner : Nat := 695
def SG_LEN_bgs_build_owner : Nat := 174
def SG_CODE_bgs_build_owner : List (BitVec 32) := (signCode.drop 695).take 174
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_owner : CodeAt signImage SG_PC_bgs_build_owner SG_CODE_bgs_build_owner :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_owner.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_owner.length = SG_CODE_bgs_build_owner
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_tree : Nat := 869
def SG_LEN_ht_build_tree : Nat := 240
def SG_CODE_ht_build_tree : List (BitVec 32) := (signCode.drop 869).take 240
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_build_tree : CodeAt signImage SG_PC_ht_build_tree SG_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_tree.toNat - 0x1000) / 4)).take SG_CODE_ht_build_tree.length = SG_CODE_ht_build_tree
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_muladd_limbs : Nat := 1109
def SG_LEN_muladd_limbs : Nat := 12
def SG_CODE_muladd_limbs : List (BitVec 32) := (signCode.drop 1109).take 12
set_option maxRecDepth 100000 in
theorem codeAt_SG_muladd_limbs : CodeAt signImage SG_PC_muladd_limbs SG_CODE_muladd_limbs :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_muladd_limbs.toNat - 0x1000) / 4)).take SG_CODE_muladd_limbs.length = SG_CODE_muladd_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_put_bits : Nat := 1121
def SG_LEN_put_bits : Nat := 20
def SG_CODE_put_bits : List (BitVec 32) := (signCode.drop 1121).take 20
set_option maxRecDepth 100000 in
theorem codeAt_SG_put_bits : CodeAt signImage SG_PC_put_bits SG_CODE_put_bits :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_put_bits.toNat - 0x1000) / 4)).take SG_CODE_put_bits.length = SG_CODE_put_bits
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_pack_sig : Nat := 1141
def SG_LEN_pack_sig : Nat := 93
def SG_CODE_pack_sig : List (BitVec 32) := (signCode.drop 1141).take 93
set_option maxRecDepth 100000 in
theorem codeAt_SG_pack_sig : CodeAt signImage SG_PC_pack_sig SG_CODE_pack_sig :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_pack_sig.toNat - 0x1000) / 4)).take SG_CODE_pack_sig.length = SG_CODE_pack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_memo_hmsg : Nat := 1234
def SG_LEN_memo_hmsg : Nat := 27
def SG_CODE_memo_hmsg : List (BitVec 32) := (signCode.drop 1234).take 27
set_option maxRecDepth 100000 in
theorem codeAt_SG_memo_hmsg : CodeAt signImage SG_PC_memo_hmsg SG_CODE_memo_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_memo_hmsg.toNat - 0x1000) / 4)).take SG_CODE_memo_hmsg.length = SG_CODE_memo_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_memo_reject : Nat := 1261
def SG_LEN_memo_reject : Nat := 21
def SG_CODE_memo_reject : List (BitVec 32) := (signCode.drop 1261).take 21
set_option maxRecDepth 100000 in
theorem codeAt_SG_memo_reject : CodeAt signImage SG_PC_memo_reject SG_CODE_memo_reject :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_memo_reject.toNat - 0x1000) / 4)).take SG_CODE_memo_reject.length = SG_CODE_memo_reject
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hbt_pad_leaf : Nat := 1282
def SG_LEN_hbt_pad_leaf : Nat := 41
def SG_CODE_hbt_pad_leaf : List (BitVec 32) := (signCode.drop 1282).take 41
set_option maxRecDepth 100000 in
theorem codeAt_SG_hbt_pad_leaf : CodeAt signImage SG_PC_hbt_pad_leaf SG_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take SG_CODE_hbt_pad_leaf.length = SG_CODE_hbt_pad_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_sel_decode : Nat := 1323
def SG_LEN_sel_decode : Nat := 31
def SG_CODE_sel_decode : List (BitVec 32) := (signCode.drop 1323).take 31
set_option maxRecDepth 100000 in
theorem codeAt_SG_sel_decode : CodeAt signImage SG_PC_sel_decode SG_CODE_sel_decode :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_sel_decode.toNat - 0x1000) / 4)).take SG_CODE_sel_decode.length = SG_CODE_sel_decode
      from rfl) ▸ List.take_prefix _ _⟩

theorem SG_PC_start_eq_images : SG_PC_start = Images.SG_PC_start := rfl
theorem SG_PC_sign_hmsg_setup_eq_images : SG_PC_sign_hmsg_setup = Images.SG_PC_sign_hmsg_setup := rfl
theorem SG_PC_sign_hmsg_loop_eq_images : SG_PC_sign_hmsg_loop = Images.SG_PC_sign_hmsg_loop := rfl
theorem SG_PC_sign_hmsg_next_eq_images : SG_PC_sign_hmsg_next = Images.SG_PC_sign_hmsg_next := rfl
theorem SG_PC_sign_fail_eq_images : SG_PC_sign_fail = Images.SG_PC_sign_fail := rfl
theorem SG_PC_sign_reject_eq_images : SG_PC_sign_reject = Images.SG_PC_sign_reject := rfl
theorem SG_PC_sign_hmsg_ok_eq_images : SG_PC_sign_hmsg_ok = Images.SG_PC_sign_hmsg_ok := rfl
theorem SG_PC_sign_bgs_layer_eq_images : SG_PC_sign_bgs_layer = Images.SG_PC_sign_bgs_layer := rfl
theorem SG_PC_bo_l1_eq_images : SG_PC_bo_l1 = Images.SG_PC_bo_l1 := rfl
theorem SG_PC_bo_top_eq_images : SG_PC_bo_top = Images.SG_PC_bo_top := rfl
theorem SG_PC_bo_leaf_eq_images : SG_PC_bo_leaf = Images.SG_PC_bo_leaf := rfl
theorem SG_PC_sign_bgs_tau_eq_images : SG_PC_sign_bgs_tau = Images.SG_PC_sign_bgs_tau := rfl
theorem SG_PC_sbt_not_open_eq_images : SG_PC_sbt_not_open = Images.SG_PC_sbt_not_open := rfl
theorem SG_PC_sbl_swap_rcur_eq_images : SG_PC_sbl_swap_rcur = Images.SG_PC_sbl_swap_rcur := rfl
theorem SG_PC_sbl_next_eq_images : SG_PC_sbl_next = Images.SG_PC_sbl_next := rfl
theorem SG_PC_sign_u_level_eq_images : SG_PC_sign_u_level = Images.SG_PC_sign_u_level := rfl
theorem SG_PC_sign_u_pair_eq_images : SG_PC_sign_u_pair = Images.SG_PC_sign_u_pair := rfl
theorem SG_PC_sign_u_merged_eq_images : SG_PC_sign_u_merged = Images.SG_PC_sign_u_merged := rfl
theorem SG_PC_sign_ht_loop_eq_images : SG_PC_sign_ht_loop = Images.SG_PC_sign_ht_loop := rfl
theorem SG_PC_sign_hwots_loop_eq_images : SG_PC_sign_hwots_loop = Images.SG_PC_sign_hwots_loop := rfl
theorem SG_PC_sign_hwots_ok_eq_images : SG_PC_sign_hwots_ok = Images.SG_PC_sign_hwots_ok := rfl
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
theorem SG_PC_ber_m_eq_images : SG_PC_ber_m = Images.SG_PC_ber_m := rfl
theorem SG_PC_decode_wots_eq_images : SG_PC_decode_wots = Images.SG_PC_decode_wots := rfl
theorem SG_PC_dw_lim_ok_eq_images : SG_PC_dw_lim_ok = Images.SG_PC_dw_lim_ok := rfl
theorem SG_PC_dw_red_eq_images : SG_PC_dw_red = Images.SG_PC_dw_red := rfl
theorem SG_PC_dw_red_ns_eq_images : SG_PC_dw_red_ns = Images.SG_PC_dw_red_ns := rfl
theorem SG_PC_dw_red_done_eq_images : SG_PC_dw_red_done = Images.SG_PC_dw_red_done := rfl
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
theorem SG_PC_bbo_leaf_eq_images : SG_PC_bbo_leaf = Images.SG_PC_bbo_leaf := rfl
theorem SG_PC_bbo_odd_eq_images : SG_PC_bbo_odd = Images.SG_PC_bbo_odd := rfl
theorem SG_PC_bbo_seed_ok_eq_images : SG_PC_bbo_seed_ok = Images.SG_PC_bbo_seed_ok := rfl
theorem SG_PC_bbo_lg_call_eq_images : SG_PC_bbo_lg_call = Images.SG_PC_bbo_lg_call := rfl
theorem SG_PC_bbo_lf_done_eq_images : SG_PC_bbo_lf_done = Images.SG_PC_bbo_lf_done := rfl
theorem SG_PC_bbo_climb_eq_images : SG_PC_bbo_climb = Images.SG_PC_bbo_climb := rfl
theorem SG_PC_bbo_no_sib_eq_images : SG_PC_bbo_no_sib = Images.SG_PC_bbo_no_sib := rfl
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
theorem SG_PC_ps_z_eq_images : SG_PC_ps_z = Images.SG_PC_ps_z := rfl
theorem SG_PC_ps_hor_eq_images : SG_PC_ps_hor = Images.SG_PC_ps_hor := rfl
theorem SG_PC_ps_hor_next_eq_images : SG_PC_ps_hor_next = Images.SG_PC_ps_hor_next := rfl
theorem SG_PC_ps_ctr_eq_images : SG_PC_ps_ctr = Images.SG_PC_ps_ctr := rfl
theorem SG_PC_ps_cp_l_eq_images : SG_PC_ps_cp_l = Images.SG_PC_ps_cp_l := rfl
theorem SG_PC_ps_raw_eq_images : SG_PC_ps_raw = Images.SG_PC_ps_raw := rfl
theorem SG_PC_ps_raw_r_eq_images : SG_PC_ps_raw_r = Images.SG_PC_ps_raw_r := rfl
theorem SG_PC_ps_raw_next_eq_images : SG_PC_ps_raw_next = Images.SG_PC_ps_raw_next := rfl
theorem SG_PC_ps_out_eq_images : SG_PC_ps_out = Images.SG_PC_ps_out := rfl
theorem SG_PC_memo_hmsg_eq_images : SG_PC_memo_hmsg = Images.SG_PC_memo_hmsg := rfl
theorem SG_PC_mh_bad_eq_images : SG_PC_mh_bad = Images.SG_PC_mh_bad := rfl
theorem SG_PC_mh_ret_eq_images : SG_PC_mh_ret = Images.SG_PC_mh_ret := rfl
theorem SG_PC_memo_reject_eq_images : SG_PC_memo_reject = Images.SG_PC_memo_reject := rfl
theorem SG_PC_mr_do_mark_eq_images : SG_PC_mr_do_mark = Images.SG_PC_mr_do_mark := rfl
theorem SG_PC_mr_no_mark_eq_images : SG_PC_mr_no_mark = Images.SG_PC_mr_no_mark := rfl
theorem SG_PC_mr_inc_eq_images : SG_PC_mr_inc = Images.SG_PC_mr_inc := rfl
theorem SG_PC_hbt_pad_leaf_eq_images : SG_PC_hbt_pad_leaf = Images.SG_PC_hbt_pad_leaf := rfl
theorem SG_PC_hpl_zero_eq_images : SG_PC_hpl_zero = Images.SG_PC_hpl_zero := rfl
theorem SG_PC_ecall_hash_zero_eq_images : SG_PC_ecall_hash_zero = Images.SG_PC_ecall_hash_zero := rfl
theorem SG_PC_ecall_hash_nozero_eq_images : SG_PC_ecall_hash_nozero = Images.SG_PC_ecall_hash_nozero := rfl
theorem SG_PC_ecall_hash_red_eq_images : SG_PC_ecall_hash_red = Images.SG_PC_ecall_hash_red := rfl
theorem SG_PC_bbo_call_edge_eq_images : SG_PC_bbo_call_edge = Images.SG_PC_bbo_call_edge := rfl
theorem SG_PC_sel_decode_eq_images : SG_PC_sel_decode = Images.SG_PC_sel_decode := rfl

def VR_WORDS : Nat := 1006
set_option maxRecDepth 100000 in
theorem VR_WORDS_eq : verifyCode.length = VR_WORDS := by decide
def VR_PC_start : BitVec 64 := 0x1000#64
def VR_PC_ver_bgs_layer : BitVec 64 := 0x1094#64
def VR_PC_bo_l1 : BitVec 64 := 0x10e4#64
def VR_PC_bo_top : BitVec 64 := 0x10fc#64
def VR_PC_bo_leaf : BitVec 64 := 0x1100#64
def VR_PC_ver_bgs_climb_init : BitVec 64 := 0x11bc#64
def VR_PC_ver_bgs_climb : BitVec 64 := 0x11c4#64
def VR_PC_ver_u_loop : BitVec 64 := 0x12d8#64
def VR_PC_vu_do_h : BitVec 64 := 0x1300#64
def VR_PC_ver_ht_init : BitVec 64 := 0x1348#64
def VR_PC_ver_ht_loop : BitVec 64 := 0x134c#64
def VR_PC_ver_ht_retry : BitVec 64 := 0x1478#64
def VR_PC_ver_fail : BitVec 64 := 0x14a0#64
def VR_PC_init_tables : BitVec 64 := 0x14ac#64
def VR_PC_bgs_build_dp : BitVec 64 := 0x15a4#64
def VR_PC_bdp_z : BitVec 64 := 0x15b0#64
def VR_PC_bdp_m : BitVec 64 := 0x15dc#64
def VR_PC_bdp_s : BitVec 64 := 0x15ec#64
def VR_PC_bdp_d : BitVec 64 := 0x15f4#64
def VR_PC_bdp_d_end : BitVec 64 := 0x1620#64
def VR_PC_bgs_unrank : BitVec 64 := 0x1648#64
def VR_PC_bu_j : BitVec 64 := 0x166c#64
def VR_PC_bu_d : BitVec 64 := 0x1678#64
def VR_PC_bu_found : BitVec 64 := 0x16a8#64
def VR_PC_bgs_check_hmsg : BitVec 64 := 0x16c4#64
def VR_PC_bch_fail : BitVec 64 := 0x1754#64
def VR_PC_bgs_extract_ranks : BitVec 64 := 0x175c#64
def VR_PC_ber_m : BitVec 64 := 0x17cc#64
def VR_PC_decode_wots : BitVec 64 := 0x17f4#64
def VR_PC_dw_lim_ok : BitVec 64 := 0x1838#64
def VR_PC_dw_red : BitVec 64 := 0x184c#64
def VR_PC_dw_red_ns : BitVec 64 := 0x1858#64
def VR_PC_dw_red_done : BitVec 64 := 0x1860#64
def VR_PC_dw_fail : BitVec 64 := 0x18e4#64
def VR_PC_run_chain : BitVec 64 := 0x18f0#64
def VR_PC_rc_loop : BitVec 64 := 0x1924#64
def VR_PC_rc_red : BitVec 64 := 0x1968#64
def VR_PC_rc_done : BitVec 64 := 0x198c#64
def VR_PC_hout_red : BitVec 64 := 0x1a00#64
def VR_PC_write_sig_node : BitVec 64 := 0x1a3c#64
def VR_PC_read_sig_node : BitVec 64 := 0x1a58#64
def VR_PC_ht_ver_tree : BitVec 64 := 0x1a74#64
def VR_PC_hvt_chain : BitVec 64 := 0x1a90#64
def VR_PC_hvt_rsn_ok : BitVec 64 := 0x1aac#64
def VR_PC_hvt_cp : BitVec 64 := 0x1b40#64
def VR_PC_hvt_z : BitVec 64 := 0x1b6c#64
def VR_PC_hvt_z_done : BitVec 64 := 0x1b78#64
def VR_PC_hvt_auth : BitVec 64 := 0x1b9c#64
def VR_PC_hvt_do_h : BitVec 64 := 0x1bcc#64
def VR_PC_hvt_done : BitVec 64 := 0x1c04#64
def VR_PC_store_child : BitVec 64 := 0x1c18#64
def VR_PC_sc_odd : BitVec 64 := 0x1c40#64
def VR_PC_get_bits : BitVec 64 := 0x1c5c#64
def VR_PC_divmod_limbs : BitVec 64 := 0x1c98#64
def VR_PC_dml_loop : BitVec 64 := 0x1ca8#64
def VR_PC_unpack_sig : BitVec 64 := 0x1cd4#64
def VR_PC_us_cp_l : BitVec 64 := 0x1d00#64
def VR_PC_us_ctr : BitVec 64 := 0x1d34#64
def VR_PC_us_zchk : BitVec 64 := 0x1de4#64
def VR_PC_us_raw : BitVec 64 := 0x1e10#64
def VR_PC_us_raw_r : BitVec 64 := 0x1e6c#64
def VR_PC_us_raw_write : BitVec 64 := 0x1e84#64
def VR_PC_us_fail : BitVec 64 := 0x1e9c#64
def VR_PC_us_ret : BitVec 64 := 0x1ea0#64
def VR_PC_hash_merkle_pair : BitVec 64 := 0x1990#64
def VR_PC_ecall_hash_red : BitVec 64 := 0x19dc#64
def VR_PC_sel_decode : BitVec 64 := 0x1eb0#64
def VR_PC_vgate : BitVec 64 := 0x1f2c#64
def VR_PC_vf179 : BitVec 64 := 0x1f7c#64

def VR_IDX_start : Nat := 0
def VR_LEN_start : Nat := 299
def VR_CODE_start : List (BitVec 32) := (verifyCode.drop 0).take 299
set_option maxRecDepth 100000 in
theorem codeAt_VR_start : CodeAt verifyImage VR_PC_start VR_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_start.toNat - 0x1000) / 4)).take VR_CODE_start.length = VR_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_init_tables : Nat := 299
def VR_LEN_init_tables : Nat := 62
def VR_CODE_init_tables : List (BitVec 32) := (verifyCode.drop 299).take 62
set_option maxRecDepth 100000 in
theorem codeAt_VR_init_tables : CodeAt verifyImage VR_PC_init_tables VR_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_init_tables.toNat - 0x1000) / 4)).take VR_CODE_init_tables.length = VR_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_build_dp : Nat := 361
def VR_LEN_bgs_build_dp : Nat := 41
def VR_CODE_bgs_build_dp : List (BitVec 32) := (verifyCode.drop 361).take 41
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_build_dp : CodeAt verifyImage VR_PC_bgs_build_dp VR_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_build_dp.toNat - 0x1000) / 4)).take VR_CODE_bgs_build_dp.length = VR_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_unrank : Nat := 402
def VR_LEN_bgs_unrank : Nat := 31
def VR_CODE_bgs_unrank : List (BitVec 32) := (verifyCode.drop 402).take 31
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_unrank : CodeAt verifyImage VR_PC_bgs_unrank VR_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_unrank.toNat - 0x1000) / 4)).take VR_CODE_bgs_unrank.length = VR_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_check_hmsg : Nat := 433
def VR_LEN_bgs_check_hmsg : Nat := 38
def VR_CODE_bgs_check_hmsg : List (BitVec 32) := (verifyCode.drop 433).take 38
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_check_hmsg : CodeAt verifyImage VR_PC_bgs_check_hmsg VR_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take VR_CODE_bgs_check_hmsg.length = VR_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_extract_ranks : Nat := 471
def VR_LEN_bgs_extract_ranks : Nat := 38
def VR_CODE_bgs_extract_ranks : List (BitVec 32) := (verifyCode.drop 471).take 38
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_extract_ranks : CodeAt verifyImage VR_PC_bgs_extract_ranks VR_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take VR_CODE_bgs_extract_ranks.length = VR_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_decode_wots : Nat := 509
def VR_LEN_decode_wots : Nat := 63
def VR_CODE_decode_wots : List (BitVec 32) := (verifyCode.drop 509).take 63
set_option maxRecDepth 100000 in
theorem codeAt_VR_decode_wots : CodeAt verifyImage VR_PC_decode_wots VR_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_decode_wots.toNat - 0x1000) / 4)).take VR_CODE_decode_wots.length = VR_CODE_decode_wots
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_run_chain : Nat := 572
def VR_LEN_run_chain : Nat := 40
def VR_CODE_run_chain : List (BitVec 32) := (verifyCode.drop 572).take 40
set_option maxRecDepth 100000 in
theorem codeAt_VR_run_chain : CodeAt verifyImage VR_PC_run_chain VR_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_run_chain.toNat - 0x1000) / 4)).take VR_CODE_run_chain.length = VR_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hash_merkle_pair : Nat := 612
def VR_LEN_hash_merkle_pair : Nat := 28
def VR_CODE_hash_merkle_pair : List (BitVec 32) := (verifyCode.drop 612).take 28
set_option maxRecDepth 100000 in
theorem codeAt_VR_hash_merkle_pair : CodeAt verifyImage VR_PC_hash_merkle_pair VR_CODE_hash_merkle_pair :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hash_merkle_pair.toNat - 0x1000) / 4)).take VR_CODE_hash_merkle_pair.length = VR_CODE_hash_merkle_pair
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hout_red : Nat := 640
def VR_LEN_hout_red : Nat := 15
def VR_CODE_hout_red : List (BitVec 32) := (verifyCode.drop 640).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_hout_red : CodeAt verifyImage VR_PC_hout_red VR_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hout_red.toNat - 0x1000) / 4)).take VR_CODE_hout_red.length = VR_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_write_sig_node : Nat := 655
def VR_LEN_write_sig_node : Nat := 7
def VR_CODE_write_sig_node : List (BitVec 32) := (verifyCode.drop 655).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_write_sig_node : CodeAt verifyImage VR_PC_write_sig_node VR_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_write_sig_node.toNat - 0x1000) / 4)).take VR_CODE_write_sig_node.length = VR_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_read_sig_node : Nat := 662
def VR_LEN_read_sig_node : Nat := 7
def VR_CODE_read_sig_node : List (BitVec 32) := (verifyCode.drop 662).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_read_sig_node : CodeAt verifyImage VR_PC_read_sig_node VR_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_read_sig_node.toNat - 0x1000) / 4)).take VR_CODE_read_sig_node.length = VR_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_ht_ver_tree : Nat := 669
def VR_LEN_ht_ver_tree : Nat := 105
def VR_CODE_ht_ver_tree : List (BitVec 32) := (verifyCode.drop 669).take 105
set_option maxRecDepth 100000 in
theorem codeAt_VR_ht_ver_tree : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_ht_ver_tree.toNat - 0x1000) / 4)).take VR_CODE_ht_ver_tree.length = VR_CODE_ht_ver_tree
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_store_child : Nat := 774
def VR_LEN_store_child : Nat := 17
def VR_CODE_store_child : List (BitVec 32) := (verifyCode.drop 774).take 17
set_option maxRecDepth 100000 in
theorem codeAt_VR_store_child : CodeAt verifyImage VR_PC_store_child VR_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_store_child.toNat - 0x1000) / 4)).take VR_CODE_store_child.length = VR_CODE_store_child
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_get_bits : Nat := 791
def VR_LEN_get_bits : Nat := 15
def VR_CODE_get_bits : List (BitVec 32) := (verifyCode.drop 791).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_get_bits : CodeAt verifyImage VR_PC_get_bits VR_CODE_get_bits :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_get_bits.toNat - 0x1000) / 4)).take VR_CODE_get_bits.length = VR_CODE_get_bits
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod_limbs : Nat := 806
def VR_LEN_divmod_limbs : Nat := 15
def VR_CODE_divmod_limbs : List (BitVec 32) := (verifyCode.drop 806).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod_limbs : CodeAt verifyImage VR_PC_divmod_limbs VR_CODE_divmod_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod_limbs.toNat - 0x1000) / 4)).take VR_CODE_divmod_limbs.length = VR_CODE_divmod_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_sig : Nat := 821
def VR_LEN_unpack_sig : Nat := 119
def VR_CODE_unpack_sig : List (BitVec 32) := (verifyCode.drop 821).take 119
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_sig : CodeAt verifyImage VR_PC_unpack_sig VR_CODE_unpack_sig :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_sig.toNat - 0x1000) / 4)).take VR_CODE_unpack_sig.length = VR_CODE_unpack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_sel_decode : Nat := 940
def VR_LEN_sel_decode : Nat := 31
def VR_CODE_sel_decode : List (BitVec 32) := (verifyCode.drop 940).take 31
set_option maxRecDepth 100000 in
theorem codeAt_VR_sel_decode : CodeAt verifyImage VR_PC_sel_decode VR_CODE_sel_decode :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_sel_decode.toNat - 0x1000) / 4)).take VR_CODE_sel_decode.length = VR_CODE_sel_decode
      from rfl) ▸ List.take_prefix _ _⟩

theorem VR_PC_start_eq_images : VR_PC_start = Images.VR_PC_start := rfl
theorem VR_PC_ver_bgs_layer_eq_images : VR_PC_ver_bgs_layer = Images.VR_PC_ver_bgs_layer := rfl
theorem VR_PC_bo_l1_eq_images : VR_PC_bo_l1 = Images.VR_PC_bo_l1 := rfl
theorem VR_PC_bo_top_eq_images : VR_PC_bo_top = Images.VR_PC_bo_top := rfl
theorem VR_PC_bo_leaf_eq_images : VR_PC_bo_leaf = Images.VR_PC_bo_leaf := rfl
theorem VR_PC_ver_bgs_climb_init_eq_images : VR_PC_ver_bgs_climb_init = Images.VR_PC_ver_bgs_climb_init := rfl
theorem VR_PC_ver_bgs_climb_eq_images : VR_PC_ver_bgs_climb = Images.VR_PC_ver_bgs_climb := rfl
theorem VR_PC_ver_u_loop_eq_images : VR_PC_ver_u_loop = Images.VR_PC_ver_u_loop := rfl
theorem VR_PC_vu_do_h_eq_images : VR_PC_vu_do_h = Images.VR_PC_vu_do_h := rfl
theorem VR_PC_ver_ht_init_eq_images : VR_PC_ver_ht_init = Images.VR_PC_ver_ht_init := rfl
theorem VR_PC_ver_ht_loop_eq_images : VR_PC_ver_ht_loop = Images.VR_PC_ver_ht_loop := rfl
theorem VR_PC_ver_ht_retry_eq_images : VR_PC_ver_ht_retry = Images.VR_PC_ver_ht_retry := rfl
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
theorem VR_PC_ber_m_eq_images : VR_PC_ber_m = Images.VR_PC_ber_m := rfl
theorem VR_PC_decode_wots_eq_images : VR_PC_decode_wots = Images.VR_PC_decode_wots := rfl
theorem VR_PC_dw_lim_ok_eq_images : VR_PC_dw_lim_ok = Images.VR_PC_dw_lim_ok := rfl
theorem VR_PC_dw_red_eq_images : VR_PC_dw_red = Images.VR_PC_dw_red := rfl
theorem VR_PC_dw_red_ns_eq_images : VR_PC_dw_red_ns = Images.VR_PC_dw_red_ns := rfl
theorem VR_PC_dw_red_done_eq_images : VR_PC_dw_red_done = Images.VR_PC_dw_red_done := rfl
theorem VR_PC_dw_fail_eq_images : VR_PC_dw_fail = Images.VR_PC_dw_fail := rfl
theorem VR_PC_run_chain_eq_images : VR_PC_run_chain = Images.VR_PC_run_chain := rfl
theorem VR_PC_rc_loop_eq_images : VR_PC_rc_loop = Images.VR_PC_rc_loop := rfl
theorem VR_PC_rc_red_eq_images : VR_PC_rc_red = Images.VR_PC_rc_red := rfl
theorem VR_PC_rc_done_eq_images : VR_PC_rc_done = Images.VR_PC_rc_done := rfl
theorem VR_PC_hout_red_eq_images : VR_PC_hout_red = Images.VR_PC_hout_red := rfl
theorem VR_PC_write_sig_node_eq_images : VR_PC_write_sig_node = Images.VR_PC_write_sig_node := rfl
theorem VR_PC_read_sig_node_eq_images : VR_PC_read_sig_node = Images.VR_PC_read_sig_node := rfl
theorem VR_PC_ht_ver_tree_eq_images : VR_PC_ht_ver_tree = Images.VR_PC_ht_ver_tree := rfl
theorem VR_PC_hvt_chain_eq_images : VR_PC_hvt_chain = Images.VR_PC_hvt_chain := rfl
theorem VR_PC_hvt_rsn_ok_eq_images : VR_PC_hvt_rsn_ok = Images.VR_PC_hvt_rsn_ok := rfl
theorem VR_PC_hvt_cp_eq_images : VR_PC_hvt_cp = Images.VR_PC_hvt_cp := rfl
theorem VR_PC_hvt_z_eq_images : VR_PC_hvt_z = Images.VR_PC_hvt_z := rfl
theorem VR_PC_hvt_z_done_eq_images : VR_PC_hvt_z_done = Images.VR_PC_hvt_z_done := rfl
theorem VR_PC_hvt_auth_eq_images : VR_PC_hvt_auth = Images.VR_PC_hvt_auth := rfl
theorem VR_PC_hvt_do_h_eq_images : VR_PC_hvt_do_h = Images.VR_PC_hvt_do_h := rfl
theorem VR_PC_hvt_done_eq_images : VR_PC_hvt_done = Images.VR_PC_hvt_done := rfl
theorem VR_PC_store_child_eq_images : VR_PC_store_child = Images.VR_PC_store_child := rfl
theorem VR_PC_sc_odd_eq_images : VR_PC_sc_odd = Images.VR_PC_sc_odd := rfl
theorem VR_PC_get_bits_eq_images : VR_PC_get_bits = Images.VR_PC_get_bits := rfl
theorem VR_PC_divmod_limbs_eq_images : VR_PC_divmod_limbs = Images.VR_PC_divmod_limbs := rfl
theorem VR_PC_dml_loop_eq_images : VR_PC_dml_loop = Images.VR_PC_dml_loop := rfl
theorem VR_PC_unpack_sig_eq_images : VR_PC_unpack_sig = Images.VR_PC_unpack_sig := rfl
theorem VR_PC_us_cp_l_eq_images : VR_PC_us_cp_l = Images.VR_PC_us_cp_l := rfl
theorem VR_PC_us_ctr_eq_images : VR_PC_us_ctr = Images.VR_PC_us_ctr := rfl
theorem VR_PC_us_zchk_eq_images : VR_PC_us_zchk = Images.VR_PC_us_zchk := rfl
theorem VR_PC_us_raw_eq_images : VR_PC_us_raw = Images.VR_PC_us_raw := rfl
theorem VR_PC_us_raw_r_eq_images : VR_PC_us_raw_r = Images.VR_PC_us_raw_r := rfl
theorem VR_PC_us_raw_write_eq_images : VR_PC_us_raw_write = Images.VR_PC_us_raw_write := rfl
theorem VR_PC_us_fail_eq_images : VR_PC_us_fail = Images.VR_PC_us_fail := rfl
theorem VR_PC_us_ret_eq_images : VR_PC_us_ret = Images.VR_PC_us_ret := rfl
theorem VR_PC_hash_merkle_pair_eq_images : VR_PC_hash_merkle_pair = Images.VR_PC_hash_merkle_pair := rfl
theorem VR_PC_ecall_hash_red_eq_images : VR_PC_ecall_hash_red = Images.VR_PC_ecall_hash_red := rfl
theorem VR_PC_sel_decode_eq_images : VR_PC_sel_decode = Images.VR_PC_sel_decode := rfl

end ShrincsGolfCandidate.Bgs4.Machine.AutoLayout
